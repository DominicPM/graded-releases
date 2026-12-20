/* A small grammar for the generator's golden test. It has tokens with and
   without values, keywords and symbols, a parameterised nonterminal from
   Menhir's library and one of its own, an %inline nonterminal, precedence
   declarations that resolve the conflicts of an ambiguous expression
   grammar, the error token, and two entry points. */

%token <string> IDENT "x"
%token <string * char option> INT "42"
%token <string * Location.t> TEXT "\"text\""
%token LET "let"
%token IN "in"
%token PLUS "+"
%token STAR "*"
%token LPAREN "("
%token RPAREN ")"
%token COMMA ","
%token EQUAL "="
%token EOF ""

%nonassoc IN
%left PLUS
%left STAR

%start <unit> program
%start <unit> expression

%%

program:
  | bindings = list(binding) EOF { ignore bindings }

expression:
  | e = expr EOF { e }

binding:
  | LET IDENT EQUAL expr { () }
  | LET error { () }

expr:
  | IDENT { () }
  | INT { () }
  | TEXT { () }
  | expr operator expr { () }
  | LPAREN separated_pair_list(COMMA, expr) RPAREN { () }
  | LET IDENT EQUAL expr IN expr { () }

%inline operator:
  | PLUS { () }
  | STAR { () }

separated_pair_list(separator, X):
  | X { () }
  | X separator separated_pair_list(separator, X) { () }
