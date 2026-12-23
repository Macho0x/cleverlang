// The rust rival of bench/net: server.clvr's protocol on tokio, one thread, a task per
// connection. netbench-tokio PORT TARGET CLOSE
use std::{cell::Cell, rc::Rc};
use tokio::{io::{AsyncWriteExt}, net::TcpListener, sync::Notify};
const ONE: &[u8] = b"HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\nok";
struct Shared { held: Cell<u64>, released: Cell<bool>, open: Cell<u64>, peak: Cell<u64>, done: Cell<u64>, go: Notify }
#[tokio::main(flavor = "current_thread")]
async fn main() {
    let a: Vec<u64> = std::env::args().skip(1).map(|x| x.parse().unwrap()).collect();
    let (target, close) = (a[1], a[2] == 1);
    let s = tokio::net::TcpSocket::new_v4().unwrap();
    s.set_reuseaddr(true).unwrap();
    s.set_nodelay(true).unwrap();
    s.bind(([0, 0, 0, 0], a[0] as u16).into()).unwrap();
    let l: TcpListener = s.listen(4096).unwrap();
    let many: Rc<Vec<u8>> = Rc::new(ONE.repeat(64));
    let sh = Rc::new(Shared { held: Cell::new(0), released: Cell::new(target == 0), open: Cell::new(0), peak: Cell::new(0), done: Cell::new(0), go: Notify::new() });
    let local = tokio::task::LocalSet::new();
    let sh2 = sh.clone();
    local.run_until(async move {
        let mut term = tokio::signal::unix::signal(tokio::signal::unix::SignalKind::terminate()).unwrap();
        loop {
            let mut c = tokio::select! { r = l.accept() => match r { Ok((c, _)) => c, Err(_) => continue }, _ = term.recv() => break };
            let (sh, many) = (sh2.clone(), many.clone());
            tokio::task::spawn_local(async move {
                sh.open.set(sh.open.get() + 1);
                sh.peak.set(sh.peak.get().max(sh.open.get()));
                let mut st = 0u8;
                'conn: loop {
                    if c.readable().await.is_err() { break }
                    // the buffer lives for one read, so an idle connection does not hold it
                    let mut k = 0usize;
                    {
                        let mut b = [0u8; 4096];
                        match c.try_read(&mut b) {
                            Ok(0) => break 'conn,
                            Ok(n) => for &x in &b[..n] {
                                st = match (x, st) { (b'\r', 2) => 3, (b'\r', _) => 1, (b'\n', 3) => { k += 1; 0 } (b'\n', 1) => 2, _ => 0 };
                            },
                            Err(e) if e.kind() == std::io::ErrorKind::WouldBlock => continue,
                            Err(_) => break 'conn,
                        }
                    }
                    if k == 0 { continue }
                    if !sh.released.get() {
                        let wait = sh.go.notified();
                        sh.held.set(sh.held.get() + 1);
                        if sh.held.get() >= target { sh.released.set(true); sh.go.notify_waiters() } else { wait.await }
                    }
                    sh.done.set(sh.done.get() + k as u64);
                    while k > 0 { let n = k.min(64); if c.write_all(&many[..n * ONE.len()]).await.is_err() { break 'conn } k -= n; }
                    if close { break }
                }
                sh.open.set(sh.open.get() - 1);
            });
        }
    }).await;
    println!("peak {}\nanswered {}", sh.peak.get(), sh.done.get());
}
