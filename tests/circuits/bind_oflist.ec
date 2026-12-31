(* "oflist" bindings: a bitstring built from a list of bitstrings (first
   element in the low bits), zero-padded or truncated to the target size. *)

require import AllCore List QFABV.

(* -------------------------------------------------------------------- *)
type W8.

op to_bits8   : W8 -> bool list.
op from_bits8 : bool list -> W8.
op of_int8    : int -> W8.
op to_uint8   : W8 -> int.
op to_sint8   : W8 -> int.

bind bitstring to_bits8 from_bits8 to_uint8 to_sint8 of_int8 W8 8.

realize gt0_size by admit.
realize tolistP by admit.
realize oflistP by admit.
realize touintP by admit.
realize tosintP by admit.
realize ofintP by admit.
realize size_tolist by admit.

(* -------------------------------------------------------------------- *)
type W32.

op to_bits32   : W32 -> bool list.
op from_bits32 : bool list -> W32.
op of_int32    : int -> W32.
op to_uint32   : W32 -> int.
op to_sint32   : W32 -> int.

bind bitstring to_bits32 from_bits32 to_uint32 to_sint32 of_int32 W32 32.

realize gt0_size by admit.
realize tolistP by admit.
realize oflistP by admit.
realize touintP by admit.
realize tosintP by admit.
realize ofintP by admit.
realize size_tolist by admit.

(* -------------------------------------------------------------------- *)
op pack   : W8 list -> W32.
op byteof : W32 -> int -> W8.

bind op [W32 & W8] pack "oflist".
realize bvoflistP by admit.

bind op [W32 & W8] byteof "aextract".
realize dvd_size by auto.
realize bvaextractP by admit.

(* -------------------------------------------------------------------- *)
(* Elements in order, first element in the low bits. *)
lemma oflist_get (a b c d : W8) : byteof (pack [a; b; c; d]) 2 = c.
proof. by circuit. qed.

lemma oflist_get0 (a b c d : W8) : byteof (pack [a; b; c; d]) 0 = a.
proof. by circuit. qed.

(* Short lists are zero-padded. *)
lemma oflist_pad (a b : W8) : byteof (pack [a; b]) 3 = of_int8 0.
proof. by circuit. qed.

(* Long lists are truncated. *)
lemma oflist_trunc (a b c d e : W8) : pack [a; b; c; d; e] = pack [a; b; c; d].
proof. by circuit. qed.

(* The order matters. *)
lemma oflist_bad (a b c d : W8) : byteof (pack [a; b; c; d]) 2 = b.
proof. fail circuit. abort.
