// Checks the grammar's word lists against the compiler's lexer and parser, so a contextual
// keyword or operator added there fails here until the grammar knows it. The compiler's words
// come from scripts/compiler-words.mjs; skips with a note when Clever/Syntax is not there.
//
// Then tokenizes one probe line per word, and `@name` per attribute, with the real grammar and
// checks each gets a keyword-like (attribute) scope, not `variable.other.readwrite`.

import { readFileSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import * as g from "./grammar.mjs";
import * as compiler from "./compiler-words.mjs";

const require = createRequire(import.meta.url);
const root = join(dirname(fileURLToPath(import.meta.url)), "..");
if (!compiler.haveCompiler) {
  console.log("lexer coverage: Clever/Syntax not found next to editors/vscode, skipped");
  process.exit(0);
}
const { lexer, parser, packages } = compiler;

const problems = [];
const need = (what, have, list) => {
  for (const w of list) if (!have.includes(w)) problems.push(`${what} \`${w}\` is not in scripts/grammar.mjs`);
};

// a grouped word the lexer no longer reserves (new ones are generated into the grammar)
for (const w of g.allKeywords) if (!compiler.keywords.includes(w)) problems.push(`\`${w}\` in scripts/grammar.mjs is not a keyword of Token.lean`);
need("operator", [...Object.values(g.operators).flat(), ...g.punctuation], compiler.operators);

// contextual keywords: identifiers the parser matches by spelling (`.ident "w"`), less type
// names and operator method names, which are not keywords
const notKeywords = new Set(["Array", "Vec", "Buf", "_", "get", "set", "plus", "minus", "times",
  "div", "rem", "unaryMinus", "chunks", "chunksExact", "elements", "records", "rolled", "sym",
  "strict", "name"]);
const ctx = new Set();
for (const src of [parser, packages]) for (const m of src.matchAll(/\.ident "([A-Za-z_]+)"/g)) ctx.add(m[1]);
for (const m of parser.matchAll(/\["decreases"[^\]]*\]/g)) for (const w of m[0].matchAll(/"([a-z]+)"/g)) ctx.add(w[1]);
for (const m of lexer.matchAll(/w == "([a-z]+)"/g)) ctx.add(m[1]);
const haveCtx = [...Object.values(g.contextual).flat(), ...g.allKeywords];
need("contextual keyword", haveCtx, [...ctx].filter((w) => !notKeywords.has(w)));
// type names the parser knows by spelling must be built-in types in the grammar
need("built-in type", g.builtinTypes, ["Array", "Vec", "Buf"]);

// ---- the words as the grammar colors them ----
const vsctm = require("vscode-textmate");
const onig = require("vscode-oniguruma");
await onig.loadWASM(readFileSync(join(dirname(require.resolve("vscode-oniguruma")), "onig.wasm")).buffer);
const reg = new vsctm.Registry({
  onigLib: Promise.resolve({ createOnigScanner: (p) => new onig.OnigScanner(p), createOnigString: (s) => new onig.OnigString(s) }),
  loadGrammar: async (s) => s === "source.clever"
    ? vsctm.parseRawGrammar(readFileSync(join(root, "syntaxes", "clever.tmLanguage.json"), "utf8"), "x.json") : null,
});
const grammar = await reg.loadGrammar("source.clever");
const scopeOf = (line, word) => {
  const { tokens } = grammar.tokenizeLine(line, vsctm.INITIAL);
  const at = line.indexOf(word);
  const t = tokens.find((t) => t.startIndex <= at && at < t.endIndex);
  return t ? t.scopes.join(" ") : "";
};
// one probe per contextual word, in the position the parser reads it as a keyword
const probes = {
  partial: "partial fun f() {}", inline: "inline fun f() {}", pure: "pure extern fun f(): U64",
  kernel: "kernel fun f() {}", comptime: "comptime fun f() {}", macro: "macro fun f() {}",
  operator: "operator fun H.plus(this, o: H): H", suspend: "suspend fun f() {}",
  unsafe: "unsafe fun f() {}",
  actor: "actor class A(var n: U64) {", locked: "locked class L(var n: U64) {", value: "value class V(val v: U32)", cap: "cap class C models M {",
  class: "value class V(val v: U32)", models: "cap class C models M {",
  module: "module M(N: U64) {", instance: "instance X = M(4)", trait: "trait T {", impl: "impl T for H {",
  type: "type E = U64", package: "package crypto", import: "import crypto.sha256",
  test: 'test "identity" {', public: "public import crypto.sha256", as: "import crypto.{digest as hash}",
  private: "private fun f() {}", internal: "internal fun f() {}", transparent: "transparent fun f() {}",
  requires: "  requires a < b", ensures: "  ensures result > a", decreases: "while (c) decreases (n) {", invariant: "  invariant (i <= n)",
  par: "par for (i in 0u64 until n) {", reduce: "par reduce for (i, c in xs.chunks(4)) {",
  gpu: "par(gpu) for (i in 0u64 until n) {", grain: "par reduce(grain = 64) for (i in xs) {",
  lanes: "lanes for (l in 0u32 until 4) {", scope: "scope {", spawn: "  spawn { f() }",
  proof: "  proof by bv", exists: "    exists by", by: "  proof by bv",
  this: "fun H.f(this): U64 = this.x", it: "xs.map { it + 1 }", result: "  ensures result > 0",
  where: "fun maxOf<T>(a: T, b: T): T where T: Ord {",
  once: "fun f(g: once () -> U64): U64", heap: "@limits(heap = 64 MiB)", stack: "@limits(stack = 1 MiB)",
  code: "@budget(code = 200 KiB)",
};
const plain = /variable\.other\.readwrite|^source\.clever$/;
for (const w of [...ctx].filter((w) => !notKeywords.has(w))) {
  const line = probes[w];
  if (!line) { problems.push(`no probe line for contextual keyword \`${w}\` in scripts/lexer-coverage.mjs`); continue; }
  const s = scopeOf(line, w);
  if (plain.test(s)) problems.push(`\`${w}\` in \`${line}\` is colored as a plain identifier (${s})`);
}
for (const w of g.allKeywords) {
  const s = scopeOf(`${w} `, w);
  if (plain.test(s)) problems.push(`keyword \`${w}\` is colored as a plain identifier (${s})`);
}
for (const a of compiler.attributes) {
  const s = scopeOf(`@${a} `, a);
  if (!s.includes("storage.type.annotation.clever")) problems.push(`attribute \`@${a}\` is not colored as one (${s})`);
}

if (problems.length) {
  for (const p of problems) console.log("FAIL " + p);
  process.exit(1);
}
console.log(`lexer coverage: ${g.allKeywords.length} keywords, ${ctx.size} contextual words, operators, suffixes and ${compiler.attributes.length} attributes all in the grammar`);
