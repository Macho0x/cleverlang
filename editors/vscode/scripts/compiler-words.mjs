// The words the compiler's lexer and parser know, read from the Lean sources of the repository
// this directory sits in (editors/vscode → ../../Clever/Syntax). grammar.mjs generates from
// them and lexer-coverage.mjs checks against them, so neither keeps its own copy.

import { existsSync, readdirSync, readFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";

const syntax = join(dirname(fileURLToPath(import.meta.url)), "..", "..", "..", "Clever", "Syntax");
export const haveCompiler = existsSync(join(syntax, "Token.lean"));

const read = (...p) => haveCompiler ? readFileSync(join(syntax, ...p), "utf8") : "";
export const token = read("Token.lean");
export const lexer = read("Lexer.lean");
export const parser = read("Parser.lean");
export const packages = read("Parse", "Packages.lean");

const all = (src, re) => [...src.matchAll(re)].map((m) => m[1]);
// `re`'s first group in `src`; a source that no longer has it is an error, not an empty list
const section = (what, src, re) => {
  if (!haveCompiler) return "";
  const m = re.exec(src);
  if (!m) throw new Error(`cannot find ${what} in Clever/Syntax: update scripts/compiler-words.mjs`);
  return m[1];
};
const nonempty = (what, ws) => {
  if (haveCompiler && !ws.length) throw new Error(`no ${what} found in Clever/Syntax: update scripts/compiler-words.mjs`);
  return [...new Set(ws)];
};

// reserved words: `Keyword.all`
export const keywords = nonempty("keywords", all(
  section("Keyword.all", token, /def Keyword\.all : List Keyword :=\s*\[([^\]]*)\]/), /\.«?(\w+)»?/g));

// operators and punctuation: `operators`
export const operators = nonempty("operators", all(
  section("operators", lexer, /def operators : List \(String × Tok\) :=([\s\S]*?)\n\n/), /\("([^"]+)",/g));

// literal suffixes: `suffixOf?`, `floatAt?`
export const intSuffixes = nonempty("integer suffixes", all(
  section("suffixOf?", lexer, /def suffixOf\? : String → Option IntSuffix([\s\S]*?)\| _ => none/), /\| "(\w+)"/g));
export const floatSuffixes = nonempty("float suffixes", all(lexer, /suf == "(f\d+)"/g)).sort();

// attributes: `.attr "name"` in the parser, and the names `lexAttr` and the parser compare
const parse = haveCompiler
  ? readdirSync(join(syntax, "Parse")).filter((f) => f.endsWith(".lean")).map((f) => read("Parse", f)) : [];
const lexAttr = section("lexAttr", lexer, /\ndef lexAttr ([\s\S]*?)\n\n/);
export const attributes = nonempty("attributes", [
  ...[parser, ...parse].flatMap((src) => [...all(src, /\.attr "(\w+)"/g), ...all(src, /\ba [!=]= "(\w+)"/g)]),
  ...all(lexAttr, /name == "(\w+)"/g),
  ...all(lexAttr, /\[([^\]]*)\]\.contains name/g).flatMap((l) => all(l, /"(\w+)"/g)),
]);
