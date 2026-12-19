(* An abbreviation has no index binder for an integer: a non-local
   abbreviation that uses a declared index as an integer is rejected on
   section close (see indexed-section-generalize.ec for the
   abbreviations that are generalized). *)

require import AllCore.

section.
declare index {n}.

abbrev a = n + 1.
local abbrev b = n + 2.

lemma L : a = n + 1 by done.
lemma Lb : b = n + 2 by done.

expect fail "the abbreviation a cannot use the declared index n as an integer"
end section.
