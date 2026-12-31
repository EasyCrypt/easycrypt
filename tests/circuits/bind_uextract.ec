(* Unit-scaled extract/insert bindings ("uextract" / "uinsert"): the
   integer offset is counted in units of the width of a third bitstring
   type (here: bytes). Also exercises the bit-indexed "extract"/"insert"
   and the aligned "aextract" they generalize. *)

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
type W64.

op to_bits64   : W64 -> bool list.
op from_bits64 : bool list -> W64.
op of_int64    : int -> W64.
op to_uint64   : W64 -> int.
op to_sint64   : W64 -> int.

bind bitstring to_bits64 from_bits64 to_uint64 to_sint64 of_int64 W64 64.

realize gt0_size by admit.
realize tolistP by admit.
realize oflistP by admit.
realize touintP by admit.
realize tosintP by admit.
realize ofintP by admit.
realize size_tolist by admit.

(* -------------------------------------------------------------------- *)
op get32  : W64 -> int -> W32.         (* 32-bit read at a byte offset  *)
op set32  : W64 -> int -> W32 -> W64.  (* 32-bit write at a byte offset *)
op ext32  : W64 -> int -> W32.         (* 32-bit read at a bit offset   *)
op ins32  : W64 -> int -> W32 -> W64.  (* 32-bit write at a bit offset  *)
op aext32 : W64 -> int -> W32.         (* 32-bit aligned read           *)

bind op [W64 & W32 & W8] get32 "uextract".
realize le_size by auto.
realize bvuextractP by admit.

bind op [W64 & W32 & W8] set32 "uinsert".
realize le_size by auto.
realize bvuinsertP by admit.

bind op [W64 & W32] ext32 "extract".
realize le_size by auto.
realize bvextractP by admit.

bind op [W64 & W32] ins32 "insert".
realize le_size by auto.
realize bvinsertP by admit.

bind op [W64 & W32] aext32 "aextract".
realize dvd_size by auto.
realize bvaextractP by admit.

(* -------------------------------------------------------------------- *)
(* Byte offset 1 is bit offset 8. *)
lemma uextract_scale (w : W64) : get32 w 1 = ext32 w 8.
proof. by circuit. qed.

(* Aligned offset 1 is byte offset 4. *)
lemma uextract_aligned (w : W64) : get32 w 4 = aext32 w 1.
proof. by circuit. qed.

(* Unaligned byte offsets are allowed. *)
lemma uextract_unaligned (w : W64) : get32 w 3 = ext32 w 24.
proof. by circuit. qed.

lemma uinsert_scale (w : W64) (v : W32) : set32 w 1 v = ins32 w 8 v.
proof. by circuit. qed.

lemma uinsert_get (w : W64) (v : W32) : get32 (set32 w 3 v) 3 = v.
proof. by circuit. qed.

lemma uinsert_other (w : W64) (v : W32) : get32 (set32 w 4 v) 0 = get32 w 0.
proof. by circuit. qed.

(* -------------------------------------------------------------------- *)
(* The unit type is mandatory for the unit-scaled variants. *)
fail bind op [W64 & W32] get32 "uextract".
fail bind op [W64 & W32] set32 "uinsert".
