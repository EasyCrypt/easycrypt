(* Simple type *)
type 'a list = [ Nil | Cons of 'a & 'a list ].

type 'a tree = [
  | Leaf
    (* Recursive occurrence within a pre-existing type constructor *)
  | Node of 'a tree list
    (* Positive occurrence in a function *)
  | Fun of (bool -> 'a tree)
].

(* Non-regular datatypes are rejected *)
fail type ('a, 'b) permlist = [
 | N
 | C of 'a & ('a, 'b) permlist
 | P of ('b, 'a) permlist list
].

type ('a, 'b) permlist = [
 | N of ('a -> 'b)
 | C of 'a & ('a, 'b) permlist
].

fail type posrej = [ A | B of (posrej, bool) permlist ].
type posacc = [ A | B of (bool, posacc) permlist ].

type ('a, 'b) arr = 'a -> 'b.
type ('a, 'b) orr = ('a, 'b) arr.
fail type 'a u = [ S | U of ('a u, bool) orr ].

type 'a t.
fail type tt = [ N | T of tt t ].
fail type 'a tt = [ N | T of 'a tt tt]. 
