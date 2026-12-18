// Checks the grammar's word lists against the compiler's lexer and parser, so a keyword,
// contextual keyword, operator, literal suffix or attribute added there fails here until the
// grammar knows it. Reads the Lean sources of the repository this directory sits in
// (editors/vscode → ../../Clever/Syntax); skips with a note when they are not there.
//
// Then tokenizes one probe line per word with the real grammar and checks each word gets a
// keyword-like scope (not `variable.other.readwrite`).

import { readFileSync, existsSync } from "node:fs";
import { createRequire } from "node:module";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import * as g from "./grammar.mjs";

const require = createRequire(import.meta.url);
const root = join(dirname(fileURLToPath(import.meta.url)), "..");
const syntax = join(root, "..", "..", "Clever", "Syntax");
if (!existsSync(join(syntax, "Token.lean"))) {
  console.log("lexer coverage: Clever/Syntax not found next to editors/vscode, skipped");
  process.exit(0);
}
const token = readFileSync(join(syntax, "Token.lean"), "utf8");
const lexer = readFileSync(join(syntax, "Lexer.lean"), "utf8");
const parser = readFileSync(join(syntax, "Parser.lean"), "utf8");
const packages = readFileSync(join(syntax, "Parse", "Packages.lean"), "utf8");

const problems = [];
const need = (what, have, list) => {
  for (const w of list) if (!have.includes(w)) problems.push(`${what} \`${w}\` is not in scripts/grammar.mjs`);
};

// reserved words: `Keyword.all`
const kwAll = /def Keyword\.all : List Keyword :=\s*\[([^\]]*)\]/.exec(token);
if (!kwAll) problems.push("cannot find Keyword.all in Token.lean");
else need("keyword", g.allKeywords, kwAll[1].split(",").map((s) => s.trim().replace(/^\./, "")).filter(Boolean));

// operators: Lexer.lean `operators`
const ops = /def operators : List \(String × Tok\) :=([\s\S]*?)\n\n/.exec(lexer);
if (!ops) problems.push("cannot find `operators` in Lexer.lean");
else {
  const have = [...Object.values(g.operators).flat(), ...g.punctuation];
  need("operator", have, [...ops[1].matchAll(/\("([^"]+)",/g)].map((m) => m[1]));
}

// integer suffixes: `suffixOf?`; float suffixes: `floatAt?`
const sufs = /def suffixOf\? : String → Option IntSuffix([\s\S]*?)\| _ => none/.exec(lexer);
if (!sufs) problems.push("cannot find suffixOf? in Lexer.lean");
else need("integer suffix", g.intSuffixes, [...sufs[1].matchAll(/\| "([a-z0-9]+)"/g)].map((m) => m[1]));
need("float suffix", g.floatSuffixes, [...lexer.matchAll(/suf == "(f\d+)"/g)].map((m) => m[1]));

// attributes the parser accepts: `.attr "name"` and `lexAttr`'s special names
const attrs = new Set([...parser.matchAll(/\.attr "([a-z]+)"/g)].map((m) => m[1]));
for (const m of lexer.matchAll(/name == "([a-z]+)"/g)) attrs.add(m[1]);
for (const m of parser.matchAll(/a != "([a-z]+)"/g)) attrs.add(m[1]);
need("attribute", g.attributes, [...attrs]);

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

if (problems.length) {
  for (const p of problems) console.log("FAIL " + p);
  process.exit(1);
}
console.log(`lexer coverage: ${g.allKeywords.length} keywords, ${ctx.size} contextual words, operators, suffixes and ${attrs.size} attributes all in the grammar`);
