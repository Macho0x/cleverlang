// The TextMate grammar of Clever, generated from the compiler's sources and the lists below.
//
//   node scripts/grammar.mjs [--sync] write syntaxes/clever.tmLanguage.json
//   node scripts/grammar.mjs --check  exit 1 if the committed file is out of date
//
// Reserved words and literal suffixes come from Clever/Syntax (scripts/compiler-words.mjs), and
// any `@name` is an attribute, so a new one needs at most a `--sync`. The other lists mirror the
// lexer and parser; scripts/lexer-coverage.mjs fails when a contextual keyword or operator is
// missing here.

import { readFileSync, writeFileSync } from "node:fs";
import { dirname, join } from "node:path";
import { fileURLToPath } from "node:url";
import * as compiler from "./compiler-words.mjs";

const here = dirname(fileURLToPath(import.meta.url));
const out = join(here, "..", "syntaxes", "clever.tmLanguage.json");

// ---- the lexer's reserved words (Token.lean `Keyword.all`) ---------------------------------
// Grouped by color; a reserved word in no group is colored `keyword.other`.
const grouped = {
  control: ["if", "else", "when", "for", "in", "until", "return", "while", "break"],
  constant: ["true", "false", "null"],
  declaration: ["fun", "data", "enum", "law", "const"],
  binding: ["val", "var"],
  modifier: ["export", "extern", "mut"],
  operator: ["is"],
};
const groupedWords = Object.values(grouped).flat();
export const keywords = { ...grouped, other: compiler.keywords.filter((w) => !groupedWords.includes(w)) };
export const allKeywords = Object.values(keywords).flat();

// ---- contextual keywords: identifiers the parser treats as keywords in one position --------
// Each entry: the word and the context (a lookahead) in which the grammar colors it.
export const contextual = {
  // declaration modifiers before `fun` / `extern` / `partial` (Parser.lean `startsDecl`)
  funModifier: ["partial", "inline", "pure", "kernel", "comptime", "macro", "operator", "suspend", "unsafe"],
  // `actor class`, `locked class`, `value class`, `cap class C models M`
  classKind: ["actor", "locked", "value", "cap"],
  classWord: ["class", "models"],
  // top-level declarations named by a contextual word
  declWord: ["module", "instance", "trait", "impl", "type", "test"],
  // packages (Parse/Packages.lean)
  packageWord: ["package", "import", "public", "as"],
  visibility: ["private", "internal", "transparent"],
  // contracts and loop measures (v1 §6, v2 §5)
  contract: ["requires", "ensures", "decreases", "invariant"],
  // parallel and structured concurrency forms (v1 §10, v2 §6.3, v3 §5.4, §10.1)
  parallel: ["par", "reduce", "gpu", "grain", "lanes", "scope", "spawn"],
  // `proof by ...` (law proofs), `exists by ...` (v3 §4.7)
  proof: ["proof", "exists", "by"],
  // implicit names
  language: ["this", "it", "result"],
  // `once (..) -> R` function types (v3 §3.5)
  typeWord: ["once"],
  // `where T: Share, K: Eq + Hash` after a `fun` or `impl` header (v3 §3.2)
  boundWord: ["where"],
  // `@limits(heap = 64 MiB, stack = 1 MiB)`, `@budget(code = 200 KiB)`, `@sandbox(connect = [443])`
  limitsWord: ["heap", "stack", "code", "B", "KiB", "MiB"],
};

// ---- literal suffixes (Lexer.lean `suffixOf?`, `floatAt?`) --------------------------------
export const { intSuffixes, floatSuffixes } = compiler;

// ---- built-in type names (contextual: they lex as identifiers) -----------------------------
export const builtinTypes = ["U8", "U16", "U32", "U64", "U128", "I8", "I16", "I32", "I64", "I128",
  "Bool", "Unit", "F32", "F64", "FastF32", "Array", "Vec", "Slice", "Buf", "Bytes", "String",
  "Map", "Set", "Option", "Result", "Secret", "Io", "Texture2D", "Texture2DF32", "DepthTexture2D", "Sampler",
  "AccelStruct", "MotionAccelStruct", "RayQuery", "Float4x3",
  "Float2", "Float3", "Float4", "Int2", "Int3", "Int4", "UInt2", "UInt3", "UInt4"];

// ---- operators (Lexer.lean `operators`, longest first) -------------------------------------
export const operators = {
  "keyword.operator.assignment.compound.clever":
    ["+%=", "-%=", "*%=", "<<=", ">>=", "+=", "-=", "*=", "/=", "%=", "&=", "|=", "^="],
  "keyword.operator.arithmetic.wrapping.clever": ["+%", "-%", "*%"],
  "keyword.operator.optional.clever": ["?.", "?:", "!!", "?"],
  "keyword.operator.bitwise.shift.clever": ["<<", ">>"],
  "keyword.operator.comparison.clever": ["==", "!=", "<=", ">="],
  "keyword.operator.logical.clever": ["&&", "||"],
  "keyword.operator.arrow.clever": ["->"],
  "keyword.operator.relational.clever": ["<", ">"],
  "keyword.operator.arithmetic.clever": ["+", "-", "*", "/", "%"],
  "keyword.operator.bitwise.clever": ["&", "|", "^", "~"],
  "keyword.operator.logical.not.clever": ["!"],
  "keyword.operator.assignment.clever": ["="],
};
// punctuation the lexer knows besides the operators
export const punctuation = ["(", ")", "{", "}", "[", "]", ",", ":", ";", "."];

// Lean words for the fallback inside `proof by` blocks (when no Lean grammar is installed)
const leanKeywords = ["intro", "intros", "exact", "apply", "refine", "have", "show", "from",
  "by", "fun", "let", "at", "with", "simp", "simp_all", "unfold", "rw", "rewrite", "omega",
  "decide", "native_decide", "bv_decide", "bv_omega", "rfl", "cases", "rcases", "obtain",
  "induction", "constructor", "use", "exists", "calc", "first", "try", "repeat", "all_goals",
  "any_goals", "subst", "split", "contradiction", "exfalso", "trivial", "norm_num", "ring",
  "linarith", "assumption", "specialize", "generalize", "if", "then", "else", "match",
  "fun_prop", "ext", "funext", "congr", "sorry", "case", "next", "done", "only", "using"];

const esc = (s) => s.replace(/[.*+?^${}()|[\]\\]/g, "\\$&");
const alt = (ws) => ws.map(esc).join("|");
const words = (ws) => `\\b(?:${alt(ws)})\\b`;

const ID = "[A-Za-z_][A-Za-z0-9_]*";
const LOWER_ID = "[a-z_][A-Za-z0-9_]*";
const intSuf = `(?:${alt(intSuffixes)})`;
// a digit run with `_` only between digits (Lexer.lean `decodeInt`)
const DIG = "\\d(?:[\\d_]*\\d)?";
const HEXDIG = "[0-9A-Fa-f](?:[0-9A-Fa-f_]*[0-9A-Fa-f])?";

function grammar() {
  const opPatterns = Object.entries(operators).map(([name, ops]) => ({
    name,
    match: ops.map(esc).join("|"),
  }));
  return {
    $schema: "https://raw.githubusercontent.com/martinring/tmlanguage/master/tmlanguage.json",
    name: "Clever",
    scopeName: "source.clever",
    fileTypes: ["clvr", "clv", "clvs"],
    patterns: [{ include: "#toplevel" }],
    repository: {
      toplevel: {
        patterns: [
          { include: "#comments" },
          { include: "#proof" },
          { include: "#package" },
          { include: "#attribute" },
          { include: "#declaration" },
          { include: "#statement" },
        ],
      },
      statement: {
        patterns: [
          { include: "#comments" },
          { include: "#proof" },
          { include: "#attribute" },
          { include: "#declaration" },
          { include: "#binding" },
          { include: "#lambda" },
          { include: "#contextual" },
          { include: "#keywords" },
          { include: "#literals" },
          { include: "#types" },
          { include: "#calls" },
          { include: "#member" },
          { include: "#parameter" },
          { include: "#operators" },
          { include: "#braces" },
          { include: "#identifier" },
        ],
      },

      // ---- comments: `//` and nestable `/* */`; `///` and `/** */` are documentation by
      // convention (the lexer skips them like any comment) ----
      comments: {
        patterns: [
          {
            name: "comment.block.documentation.clever",
            begin: "/\\*\\*(?!/)",
            end: "\\*/",
            beginCaptures: { 0: { name: "punctuation.definition.comment.begin.clever" } },
            endCaptures: { 0: { name: "punctuation.definition.comment.end.clever" } },
            patterns: [{ include: "#blockCommentNest" }],
          },
          { include: "#blockCommentNest" },
          {
            name: "comment.line.documentation.clever",
            begin: "///",
            end: "$",
            beginCaptures: { 0: { name: "punctuation.definition.comment.clever" } },
          },
          {
            name: "comment.line.double-slash.clever",
            begin: "//",
            end: "$",
            beginCaptures: { 0: { name: "punctuation.definition.comment.clever" } },
            patterns: [{ match: "\\b(?:TODO|FIXME|XXX|NOTE)\\b", name: "keyword.other.todo.clever" }],
          },
        ],
      },
      blockCommentNest: {
        name: "comment.block.clever",
        begin: "/\\*",
        end: "\\*/",
        beginCaptures: { 0: { name: "punctuation.definition.comment.begin.clever" } },
        endCaptures: { 0: { name: "punctuation.definition.comment.end.clever" } },
        patterns: [{ include: "#blockCommentNest" }],
      },

      // ---- `proof by <rest>` / `exists by <rest>`: the rest of the line and every following
      // line indented more than the line holding `proof` (Lexer.lean `lexProof`) ----
      proof: {
        patterns: [
          {
            // at the start of a line: the block ends at the first non-blank line indented no
            // more than this one
            name: "meta.proof.clever",
            begin: "^([ \\t]*)\\b(proof|exists)[ \\t]+(by)\\b(?:[ \\t]+(lean)(:)|[ \\t]+(bv)\\b)?",
            beginCaptures: {
              2: { name: "keyword.other.proof.clever" },
              3: { name: "keyword.other.proof.by.clever" },
              4: { name: "entity.name.tag.prover.clever" },
              5: { name: "punctuation.separator.clever" },
              6: { name: "entity.name.tag.prover.clever" },
            },
            end: "^(?=[ \\t]*\\S)(?!\\1[ \\t])",
            contentName: "meta.embedded.block.lean4",
            patterns: [{ include: "#lean" }],
          },
          {
            // after other text on the line (`law l(..): e proof by bv`): to the end of the line
            name: "meta.proof.clever",
            begin: "\\b(proof|exists)[ \\t]+(by)\\b(?:[ \\t]+(lean)(:)|[ \\t]+(bv)\\b)?",
            beginCaptures: {
              1: { name: "keyword.other.proof.clever" },
              2: { name: "keyword.other.proof.by.clever" },
              3: { name: "entity.name.tag.prover.clever" },
              4: { name: "punctuation.separator.clever" },
              5: { name: "entity.name.tag.prover.clever" },
            },
            end: "$",
            contentName: "meta.embedded.line.lean4",
            patterns: [{ include: "#lean" }],
          },
        ],
      },
      // Lean text: the installed Lean 4 grammar when there is one, else a small fallback
      lean: {
        patterns: [{ include: "source.lean4" }, { include: "#leanFallback" }],
      },
      leanFallback: {
        patterns: [
          { name: "comment.line.double-dash.lean4", match: "--.*$" },
          { name: "comment.block.lean4", begin: "/-", end: "-/" },
          { name: "keyword.other.tactic.lean4", match: `\\b(?:${alt(leanKeywords)})\\b` },
          { name: "keyword.operator.lean4", match: "[∀∃→↔¬∧∨≠≤≥⟨⟩←↦∘·]|:=|=>|<;>" },
          { name: "constant.numeric.lean4", match: "\\b\\d+\\b" },
          { name: "string.quoted.double.lean4", begin: "\"", end: "\"" },
        ],
      },

      // ---- `package a.b`, `import a.b.c` (SPEC-v3 §8) ----
      package: {
        patterns: [
          {
            match: `^\\s*(package)\\s+(${ID}(?:\\.${ID})*)`,
            captures: {
              1: { name: "keyword.other.package.clever" },
              2: { name: "entity.name.namespace.clever" },
            },
          },
          {
            begin: `^\\s*(?:(public)\\s+)?(import)\\s+(${ID}(?:\\.${ID})*)`,
            beginCaptures: {
              1: { name: "storage.modifier.visibility.clever" },
              2: { name: "keyword.other.package.clever" },
              3: { name: "entity.name.namespace.clever" },
            },
            end: "$",
            patterns: [
              { match: `(?<=\\s)as\\b(?=\\s+${ID})`, name: "keyword.other.package.clever" },
              { include: "#statement" },
            ],
          },
        ],
      },

      // ---- `@name`, `@name(word)`, `@name("text")`, `@derive(Eq, Ord)` ----
      attribute: {
        patterns: [
          {
            match: "(@)(derive)(\\()([^)\\n]*)(\\))",
            captures: {
              0: { name: "meta.annotation.clever" },
              1: { name: "punctuation.definition.annotation.clever" },
              2: { name: "storage.type.annotation.clever" },
              3: { name: "punctuation.section.parens.begin.clever" },
              4: { patterns: [{ match: ID, name: "entity.name.type.trait.clever" }, { match: ",", name: "punctuation.separator.comma.clever" }, { match: "[<>]", name: "punctuation.definition.typeparameters.clever" }] },
              5: { name: "punctuation.section.parens.end.clever" },
            },
          },
          {
            match: `(@)(${ID})(?:(\\()(?:(")([^"\\n]*)(")|(${ID}))(\\)))?`,
            captures: {
              0: { name: "meta.annotation.clever" },
              1: { name: "punctuation.definition.annotation.clever" },
              2: { name: "storage.type.annotation.clever" },
              3: { name: "punctuation.section.parens.begin.clever" },
              4: { name: "string.quoted.double.clever punctuation.definition.string.begin.clever" },
              5: { name: "string.quoted.double.clever" },
              6: { name: "string.quoted.double.clever punctuation.definition.string.end.clever" },
              7: { name: "variable.parameter.annotation.clever" },
              8: { name: "punctuation.section.parens.end.clever" },
            },
          },
        ],
      },

      // ---- declaration heads ----
      declaration: {
        patterns: [
          {
            // visibility (packages)
            match: `\\b(${alt(contextual.visibility)})\\b(?=\\s+(?:${ID}))`,
            name: "storage.modifier.visibility.clever",
          },
          {
            // `partial fun`, `inline fun`, `pure extern fun`, `kernel fun`, `operator fun` ...
            match: `\\b(${alt(contextual.funModifier)})\\b(?=\\s+(?:fun|extern|partial|export)\\b)`,
            name: "storage.modifier.clever",
          },
          {
            // `fun name`, `fun T.name` (extension / operator), `fun <T> name`
            match: `\\b(fun)\\b\\s*(?:(<)([^>]*)(>)\\s*)?(?:(${ID})(\\.))?(${ID})?`,
            captures: {
              1: { name: "storage.type.function.clever keyword.declaration.function.clever" },
              2: { name: "punctuation.definition.typeparameters.begin.clever" },
              3: { patterns: [{ include: "#types" }] },
              4: { name: "punctuation.definition.typeparameters.end.clever" },
              5: { name: "entity.name.type.clever" },
              6: { name: "punctuation.accessor.clever" },
              7: { name: "entity.name.function.clever" },
            },
          },
          {
            match: `\\b(law)\\b\\s+(${ID})`,
            captures: {
              1: { name: "keyword.other.law.clever keyword.declaration.law.clever" },
              2: { name: "entity.name.function.law.clever" },
            },
          },
          {
            match: '^\\s*(test)\\b(?=\\s+")',
            captures: { 1: { name: "keyword.declaration.test.clever" } },
          },
          {
            match: `\\b(?:(${alt(contextual.classKind)})\\s+)(class)\\s+(${ID})`,
            captures: {
              1: { name: "storage.modifier.clever" },
              2: { name: "storage.type.class.clever keyword.declaration.class.clever" },
              3: { name: "entity.name.type.class.clever" },
            },
          },
          {
            match: `\\b(models)\\s+(${ID})`,
            captures: {
              1: { name: "keyword.other.models.clever" },
              2: { name: "entity.name.type.clever" },
            },
          },
          {
            match: `\\b(data|enum)\\b\\s+(${ID})`,
            captures: {
              1: { name: "storage.type.clever keyword.declaration.type.clever" },
              2: { name: "entity.name.type.clever" },
            },
          },
          {
            // `module M`, `trait T`, `type E =`, `instance X = M(..)`: contextual, so only at the
            // start of a line
            match: `^\\s*(module|trait|type|instance)\\s+(${ID})`,
            captures: {
              1: { name: "storage.type.clever keyword.declaration.clever" },
              2: { name: "entity.name.type.clever" },
            },
          },
          {
            // `impl Trait for Head`, `impl<T: B> Tr for H<T>`
            match: `^\\s*(impl)\\b\\s*(?:(<)([^>]*)(>))?\\s*(${ID})?`,
            captures: {
              1: { name: "storage.type.impl.clever keyword.declaration.impl.clever" },
              2: { name: "punctuation.definition.typeparameters.begin.clever" },
              3: { patterns: [{ include: "#types" }] },
              4: { name: "punctuation.definition.typeparameters.end.clever" },
              5: { name: "entity.name.type.trait.clever" },
            },
          },
          {
            match: `\\b(const)\\s+(?!fun\\b)(${ID})`,
            captures: {
              1: { name: "storage.type.const.clever" },
              2: { name: "variable.other.constant.clever" },
            },
          },
        ],
      },

      // ---- `val x`, `var x`, `val (a, b)` ----
      binding: {
        patterns: [
          {
            match: `\\b(val)\\s+(${ID})`,
            captures: {
              1: { name: "storage.type.val.clever" },
              2: { name: "variable.other.readonly.clever" },
            },
          },
          {
            match: `\\b(var)\\s+(${ID})`,
            captures: {
              1: { name: "storage.type.var.clever" },
              2: { name: "variable.other.mutable.clever" },
            },
          },
        ],
      },

      // ---- `{ x -> ... }`, `{ a, b -> ... }`, `{ (k, v) -> ... }` ----
      lambda: {
        patterns: [
          {
            match: `(?<=\\{)\\s*(?!else\\b)(\\(?\\s*${LOWER_ID}(?:\\s*,\\s*${LOWER_ID})*\\s*\\)?)\\s*(->)`,
            captures: {
              1: { patterns: [{ match: LOWER_ID, name: "variable.parameter.lambda.clever" }, { match: ",", name: "punctuation.separator.comma.clever" }] },
              2: { name: "keyword.operator.arrow.lambda.clever" },
            },
          },
        ],
      },

      // ---- contextual keywords, each only where the parser reads it as one ----
      contextual: {
        patterns: [
          {
            // contract clauses and loop measures
            match: `(?:^|(?<=[\\s)]))(${alt(contextual.contract)})\\b`,
            name: "keyword.other.contract.clever",
          },
          {
            // `par for`, `par(gpu) for`, `par reduce`, `par(gpu) reduce(grain = G)`
            match: "\\b(par)\\b(?:(\\()(gpu)(\\)))?(?=\\s*(?:for|reduce)\\b)",
            captures: {
              1: { name: "keyword.control.parallel.clever" },
              2: { name: "punctuation.section.parens.begin.clever" },
              3: { name: "keyword.control.parallel.clever" },
              4: { name: "punctuation.section.parens.end.clever" },
            },
          },
          {
            match: "(?<=\\bpar\\b|\\))\\s*\\b(reduce)\\b",
            captures: { 1: { name: "keyword.control.parallel.clever" } },
          },
          {
            match: "\\b(grain)\\s*(?==)",
            captures: { 1: { name: "variable.parameter.clever" } },
          },
          {
            match: "\\b(lanes)\\b(?=\\s+for\\b)",
            name: "keyword.control.parallel.clever",
          },
          {
            match: "\\b(scope|spawn)\\b(?=\\s*\\{)",
            name: "keyword.control.concurrency.clever",
          },
          {
            // `where T: Share`, or `where` at the end of a line with the bounds on the next
            match: "\\b(where)\\b(?=\\s+[A-Z][A-Za-z0-9_]*\\s*:|\\s*$)",
            name: "keyword.other.where.clever",
          },
          {
            match: "\\b(once)\\b(?=\\s*\\()",
            name: "storage.modifier.once.clever",
          },
          {
            match: `\\b(${alt(contextual.language)})\\b`,
            name: "variable.language.clever",
          },
          {
            // `@limits(heap = 64 MiB)` units
            match: "(?<=\\d)\\s+(B|KiB|MiB)\\b",
            captures: { 1: { name: "keyword.other.unit.clever" } },
          },
        ],
      },

      keywords: {
        patterns: [
          { match: words(keywords.control), name: "keyword.control.clever" },
          { match: words(keywords.constant), name: "constant.language.clever" },
          { match: words(["fun"]), name: "storage.type.function.clever" },
          { match: words(["data", "enum"]), name: "storage.type.clever" },
          { match: words(["law"]), name: "keyword.other.law.clever" },
          { match: words(["const"]), name: "storage.type.const.clever" },
          { match: words(keywords.binding), name: "storage.type.clever" },
          { match: words(keywords.modifier), name: "storage.modifier.clever" },
          { match: words(keywords.operator), name: "keyword.operator.word.clever" },
          ...(keywords.other.length ? [{ match: words(keywords.other), name: "keyword.other.clever" }] : []),
        ],
      },

      // ---- literals ----
      literals: {
        patterns: [
          { include: "#bytes" },
          { include: "#string" },
          { include: "#numbers" },
        ],
      },
      numbers: {
        patterns: [
          {
            // hex, with an optional integer suffix (`0xFFu8`)
            match: `\\b(0[xX])(${HEXDIG})(${intSuf})?\\b`,
            captures: {
              0: { name: "constant.numeric.integer.hexadecimal.clever" },
              1: { name: "punctuation.definition.numeric.base.clever" },
              3: { name: "storage.type.numeric.suffix.clever" },
            },
          },
          {
            match: `\\b(0[bB])([01](?:[01_]*[01])?)(${intSuf})?\\b`,
            captures: {
              0: { name: "constant.numeric.integer.binary.clever" },
              1: { name: "punctuation.definition.numeric.base.clever" },
              3: { name: "storage.type.numeric.suffix.clever" },
            },
          },
          {
            // floats (SPEC-v3 §5.7): digits with `.digits`, an exponent or an `f32`/`f64` suffix
            // (one at least); never right after a `.` (`t.0.1` is two tuple fields)
            match: `(?<![.\\w])${DIG}(?:(\\.)${DIG})?(?:[eE][+-]?${DIG})?(${alt(floatSuffixes)})\\b`,
            name: "constant.numeric.float.clever",
            captures: {
              1: { name: "punctuation.separator.decimal.clever" },
              2: { name: "storage.type.numeric.suffix.clever" },
            },
          },
          {
            match: `(?<![.\\w])${DIG}(\\.)${DIG}(?:[eE][+-]?${DIG})?\\b`,
            name: "constant.numeric.float.clever",
            captures: { 1: { name: "punctuation.separator.decimal.clever" } },
          },
          {
            match: `(?<![.\\w])${DIG}[eE][+-]?${DIG}\\b`,
            name: "constant.numeric.float.clever",
          },
          {
            // decimal integers, with an optional suffix (`5u64`, `1_000i32`)
            match: `(?<![.\\w])${DIG}(${intSuf})?\\b`,
            name: "constant.numeric.integer.decimal.clever",
            captures: { 1: { name: "storage.type.numeric.suffix.clever" } },
          },
          {
            // tuple fields `t.0`
            match: "(?<=\\.)\\d+\\b",
            name: "variable.other.property.tuple.clever",
          },
          {
            // anything else starting with a digit is a lexer error (`12abc`, `5u7`)
            match: "\\b\\d\\w*",
            name: "invalid.illegal.numeric.clever",
          },
        ],
      },
      string: {
        name: "string.quoted.double.clever",
        begin: "\"",
        end: "\"|$",
        beginCaptures: { 0: { name: "punctuation.definition.string.begin.clever" } },
        endCaptures: { 0: { name: "punctuation.definition.string.end.clever" } },
        patterns: [
          { match: "\\\\(?:[ntr0\\\\\"$]|x[0-7][0-9A-Fa-f])", name: "constant.character.escape.clever" },
          { match: "\\\\.", name: "invalid.illegal.escape.clever" },
          {
            name: "meta.template.expression.clever",
            begin: "\\$\\{",
            end: "\\}",
            beginCaptures: { 0: { name: "punctuation.definition.template-expression.begin.clever" } },
            endCaptures: { 0: { name: "punctuation.definition.template-expression.end.clever" } },
            contentName: "meta.embedded.line.clever",
            patterns: [{ include: "#templateBraces" }, { include: "#statement" }],
          },
          {
            match: `(\\$)(${ID})`,
            captures: {
              0: { name: "meta.template.expression.clever" },
              1: { name: "punctuation.definition.template-expression.begin.clever" },
              2: { name: "variable.other.readwrite.clever" },
            },
          },
          { match: "\\$", name: "invalid.illegal.template.clever" },
        ],
      },
      templateBraces: {
        begin: "\\{",
        end: "\\}",
        patterns: [{ include: "#templateBraces" }, { include: "#statement" }],
      },
      bytes: {
        patterns: [
          {
            name: "string.quoted.double.bytes.clever",
            begin: "\\b(b)(\")",
            end: "\"|$",
            beginCaptures: {
              1: { name: "storage.type.string.clever" },
              2: { name: "punctuation.definition.string.begin.clever" },
            },
            endCaptures: { 0: { name: "punctuation.definition.string.end.clever" } },
            patterns: [
              { match: "\\\\(?:[ntr0\\\\\"]|x[0-9A-Fa-f]{2})", name: "constant.character.escape.clever" },
              { match: "\\\\.", name: "invalid.illegal.escape.clever" },
            ],
          },
          {
            name: "string.quoted.double.hex.clever",
            begin: "\\b(x)(\")",
            end: "\"|$",
            beginCaptures: {
              1: { name: "storage.type.string.clever" },
              2: { name: "punctuation.definition.string.begin.clever" },
            },
            endCaptures: { 0: { name: "punctuation.definition.string.end.clever" } },
            patterns: [
              { match: "[0-9A-Fa-f]{2}", name: "constant.numeric.integer.hexadecimal.clever" },
              { match: "_", name: "punctuation.separator.clever" },
              { match: "[^\"]", name: "invalid.illegal.hex.clever" },
            ],
          },
        ],
      },

      // ---- types: built-in names, then any capitalized name; ALL_CAPS names are constants ----
      types: {
        patterns: [
          { match: words(builtinTypes), name: "support.type.builtin.clever" },
          { match: "\\b[A-Z][A-Z0-9_]+\\b", name: "variable.other.constant.clever" },
          { match: "\\b[A-Z][A-Za-z0-9_]*\\b", name: "entity.name.type.clever" },
        ],
      },

      // ---- `f(`, `x.f(`, `.field`, `name:` ----
      calls: {
        patterns: [
          {
            match: `\\b(${LOWER_ID})(?=\\s*(?:<[^<>()]*>)?\\()`,
            name: "entity.name.function.call.clever",
          },
          {
            // trailing-lambda call `xs.update(k) { .. }` is covered by the `(` form; a call with
            // only a trailing lambda: `m.forEach { .. }`
            match: `(?<=\\.)(${LOWER_ID})(?=\\s*\\{)`,
            name: "entity.name.function.call.clever",
          },
        ],
      },
      member: {
        patterns: [
          {
            match: `(?:(\\?\\.)|(\\.))(${LOWER_ID})\\b(?!\\s*(?:<[^<>()]*>)?\\(|\\s*\\{)`,
            captures: {
              1: { name: "keyword.operator.optional.clever" },
              2: { name: "punctuation.accessor.clever" },
              3: { name: "variable.other.property.clever" },
            },
          },
          { match: "\\?\\.", name: "keyword.operator.optional.clever" },
        ],
      },
      parameter: {
        patterns: [
          {
            // `name: T` in parameter lists and record fields (a type follows the colon)
            match: `\\b(${LOWER_ID})\\s*(:)(?=\\s*(?:&|mut\\b|[A-Z(]|once\\b))`,
            captures: {
              1: { name: "variable.parameter.clever" },
              2: { name: "punctuation.separator.type.clever" },
            },
          },
        ],
      },
      operators: {
        patterns: [
          ...opPatterns,
          { match: ",", name: "punctuation.separator.comma.clever" },
          { match: ";", name: "punctuation.terminator.statement.clever" },
          { match: ":", name: "punctuation.separator.colon.clever" },
          { match: "\\.", name: "punctuation.accessor.clever" },
        ],
      },
      braces: {
        patterns: [
          { match: "[{}]", name: "punctuation.section.braces.clever" },
          { match: "[()]", name: "punctuation.section.parens.clever" },
          { match: "[\\[\\]]", name: "punctuation.section.brackets.clever" },
        ],
      },
      identifier: {
        patterns: [{ match: LOWER_ID, name: "variable.other.readwrite.clever" }],
      },
    },
  };
}

export function render() {
  return JSON.stringify(grammar(), null, 2) + "\n";
}

if (process.argv[1] === fileURLToPath(import.meta.url)) {
  if (!compiler.haveCompiler) {
    console.log("grammar: Clever/Syntax not found next to editors/vscode, skipped");
    process.exit(0);
  }
  const text = render();
  if (process.argv.includes("--check")) {
    let cur = "";
    try { cur = readFileSync(out, "utf8"); } catch {}
    if (cur !== text) {
      console.error("syntaxes/clever.tmLanguage.json is out of date with Clever/Syntax or scripts/grammar.mjs: run `npm run grammar` in editors/vscode");
      process.exit(1);
    }
    console.log("grammar: syntaxes/clever.tmLanguage.json is up to date");
  } else {
    writeFileSync(out, text);
    console.log("wrote syntaxes/clever.tmLanguage.json");
  }
}
