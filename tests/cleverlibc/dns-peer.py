"""A hosts hit sends nothing. Force the AAAA response through TCP."""
import os
import socket
import struct
import subprocess
import sys

with socket.socket() as tcp, socket.socket(type=socket.SOCK_DGRAM) as udp:
    tcp.bind(("127.0.0.1", 0))
    tcp.listen()
    udp.bind(tcp.getsockname())
    udp.settimeout(8)
    tcp.settimeout(8)
    env = dict(os.environ, CLEVER_DNS="127.0.0.1", CLEVER_DNS_PORT=str(tcp.getsockname()[1]))
    with subprocess.Popen(sys.argv[1:], env=env) as client:
        try:
            for typ in (1, 28):
                q, addr = udp.recvfrom(512)
                assert q[12:] == b"\x09truncated\x04test\0" + struct.pack("!HH", typ, 1), q
                udp.sendto(q[:2] + (b"\x81" if typ == 1 else b"\x83") + q[3:], addr)
            conn, _ = tcp.accept()
            with conn:
                conn.settimeout(4)
                request = conn.makefile("rb")
                assert request.read(2) == struct.pack("!H", len(q))
                assert request.read(len(q)) == q
                answer = q[:2] + b"\x81\x80\0\1\0\1" + q[8:]
                answer += struct.pack("!HHHIH", 0xc00c, 28, 1, 60, 16) + bytes(15) + b"\1"
                for fragment in (struct.pack("!H", len(answer)), answer[:7], answer[7:]):
                    conn.sendall(fragment)
            assert client.wait(timeout=5) == 0
        finally:
            if client.poll() is None:
                client.kill()
