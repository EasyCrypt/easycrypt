require import AllCore List IntDiv BitEncoding QFABV.
require BitWord.
import BS2Int.

clone BitWord as W4 with op n <- 4 proof gt0_n by done.
import W4.

op to_uint (w : word) : int = bs2int (ofword w).
op to_sint (w : word) : int =
  if nth false (ofword w) 3 then to_uint w - 2^4 else to_uint w.
op of_int (i : int) : word = mkword (int2bs 4 i).

bind bitstring ofword mkword to_uint to_sint of_int word 4.
realize gt0_size by done.
realize size_tolist by move=> w; rewrite size_word.
realize tolistP by move=> w; rewrite mkwordK.
realize oflistP by move=> s hs; rewrite ofwordK.
realize touintP by done.
realize tosintP.
proof.
move=> w; try right; rewrite /= /msb /to_sint /to_uint /=.
by case: (nth false (ofword w) 3).
qed.
realize ofintP by done.

lemma pow2_3 : 2^3 = 8.
proof. by rewrite (_ : 3 = 1 + 1 + 1) // !exprS // expr1. qed.

lemma pow2_4 : 2^4 = 16.
proof. by rewrite (_ : 4 = 1 + 1 + 1 + 1) // !exprS // expr1. qed.

lemma to_sint_of_int (i : int) :
  to_sint (of_int i) = if 8 <= i %% 16 then i %% 16 - 16 else i %% 16.
proof.
rewrite /to_sint /to_uint /of_int ofwordK 1:size_int2bs //.
rewrite -(int2bs_mod 4 i) int2bsK //; 1: smt(pow2_4).
rewrite nth_mkseq //= pow2_3 pow2_4; smt().
qed.

lemma of_int_to_uint (w : word) : of_int (to_uint w) = w.
proof. by rewrite /of_int /to_uint -(size_word w) bs2intK mkwordK. qed.

lemma to_sint_small (i : int) : -8 <= i < 8 => to_sint (of_int i) = i.
proof. by rewrite to_sint_of_int /#. qed.

lemma to_sint_rg (w : word) : -8 <= to_sint w < 8.
proof. by rewrite -of_int_to_uint to_sint_of_int /#. qed.

op sdivz (i1 i2 : int) =
  let s = if (i1 < 0) = (i2 < 0) then 1 else -1 in
  let q = s * (`|i1| %/ `|i2|) in
  if 2 ^ (4 - 1) <= q then q - 2^4 else q.

op sdivw (a b : word) : word = of_int (sdivz (to_sint a) (to_sint b)).

bind op word sdivw "sdiv".
realize bvsdivP.
proof.
move=> a b; rewrite /sdivw /sdiv /sdivz /= pow2_3 pow2_4 /= to_sint_small //.
have := to_sint_rg a; have := to_sint_rg b.
have := leq_div `|to_sint a| `|to_sint b|.
have := divz_ge0 `|to_sint a| `|to_sint b|.
smt(divz0).
qed.

(* Truncation toward zero *)
lemma sdiv_pp : sdivw (of_int 7) (of_int 2) = of_int 3 by circuit.
lemma sdiv_np : sdivw (of_int (-7)) (of_int 2) = of_int (-3) by circuit.
lemma sdiv_pn : sdivw (of_int 7) (of_int (-2)) = of_int (-3) by circuit.
lemma sdiv_nn : sdivw (of_int (-7)) (of_int (-2)) = of_int 3 by circuit.

lemma sdiv0 (a : word) : sdivw a (of_int 0) = of_int 0 by circuit.

(* The only overflow wraps around *)
lemma sdiv_min : sdivw (of_int (-8)) (of_int (-1)) = of_int (-8) by circuit.

(* Every pair of 4-bit words *)
lemma sdiv_all_0_0 : sdivw (of_int 0) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_0_1 : sdivw (of_int 0) (of_int 1) = of_int 0 by circuit.
lemma sdiv_all_0_2 : sdivw (of_int 0) (of_int 2) = of_int 0 by circuit.
lemma sdiv_all_0_3 : sdivw (of_int 0) (of_int 3) = of_int 0 by circuit.
lemma sdiv_all_0_4 : sdivw (of_int 0) (of_int 4) = of_int 0 by circuit.
lemma sdiv_all_0_5 : sdivw (of_int 0) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_0_6 : sdivw (of_int 0) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_0_7 : sdivw (of_int 0) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_0_8 : sdivw (of_int 0) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_0_9 : sdivw (of_int 0) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_0_10 : sdivw (of_int 0) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_0_11 : sdivw (of_int 0) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_0_12 : sdivw (of_int 0) (of_int 12) = of_int 0 by circuit.
lemma sdiv_all_0_13 : sdivw (of_int 0) (of_int 13) = of_int 0 by circuit.
lemma sdiv_all_0_14 : sdivw (of_int 0) (of_int 14) = of_int 0 by circuit.
lemma sdiv_all_0_15 : sdivw (of_int 0) (of_int 15) = of_int 0 by circuit.
lemma sdiv_all_1_0 : sdivw (of_int 1) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_1_1 : sdivw (of_int 1) (of_int 1) = of_int 1 by circuit.
lemma sdiv_all_1_2 : sdivw (of_int 1) (of_int 2) = of_int 0 by circuit.
lemma sdiv_all_1_3 : sdivw (of_int 1) (of_int 3) = of_int 0 by circuit.
lemma sdiv_all_1_4 : sdivw (of_int 1) (of_int 4) = of_int 0 by circuit.
lemma sdiv_all_1_5 : sdivw (of_int 1) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_1_6 : sdivw (of_int 1) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_1_7 : sdivw (of_int 1) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_1_8 : sdivw (of_int 1) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_1_9 : sdivw (of_int 1) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_1_10 : sdivw (of_int 1) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_1_11 : sdivw (of_int 1) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_1_12 : sdivw (of_int 1) (of_int 12) = of_int 0 by circuit.
lemma sdiv_all_1_13 : sdivw (of_int 1) (of_int 13) = of_int 0 by circuit.
lemma sdiv_all_1_14 : sdivw (of_int 1) (of_int 14) = of_int 0 by circuit.
lemma sdiv_all_1_15 : sdivw (of_int 1) (of_int 15) = of_int 15 by circuit.
lemma sdiv_all_2_0 : sdivw (of_int 2) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_2_1 : sdivw (of_int 2) (of_int 1) = of_int 2 by circuit.
lemma sdiv_all_2_2 : sdivw (of_int 2) (of_int 2) = of_int 1 by circuit.
lemma sdiv_all_2_3 : sdivw (of_int 2) (of_int 3) = of_int 0 by circuit.
lemma sdiv_all_2_4 : sdivw (of_int 2) (of_int 4) = of_int 0 by circuit.
lemma sdiv_all_2_5 : sdivw (of_int 2) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_2_6 : sdivw (of_int 2) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_2_7 : sdivw (of_int 2) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_2_8 : sdivw (of_int 2) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_2_9 : sdivw (of_int 2) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_2_10 : sdivw (of_int 2) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_2_11 : sdivw (of_int 2) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_2_12 : sdivw (of_int 2) (of_int 12) = of_int 0 by circuit.
lemma sdiv_all_2_13 : sdivw (of_int 2) (of_int 13) = of_int 0 by circuit.
lemma sdiv_all_2_14 : sdivw (of_int 2) (of_int 14) = of_int 15 by circuit.
lemma sdiv_all_2_15 : sdivw (of_int 2) (of_int 15) = of_int 14 by circuit.
lemma sdiv_all_3_0 : sdivw (of_int 3) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_3_1 : sdivw (of_int 3) (of_int 1) = of_int 3 by circuit.
lemma sdiv_all_3_2 : sdivw (of_int 3) (of_int 2) = of_int 1 by circuit.
lemma sdiv_all_3_3 : sdivw (of_int 3) (of_int 3) = of_int 1 by circuit.
lemma sdiv_all_3_4 : sdivw (of_int 3) (of_int 4) = of_int 0 by circuit.
lemma sdiv_all_3_5 : sdivw (of_int 3) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_3_6 : sdivw (of_int 3) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_3_7 : sdivw (of_int 3) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_3_8 : sdivw (of_int 3) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_3_9 : sdivw (of_int 3) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_3_10 : sdivw (of_int 3) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_3_11 : sdivw (of_int 3) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_3_12 : sdivw (of_int 3) (of_int 12) = of_int 0 by circuit.
lemma sdiv_all_3_13 : sdivw (of_int 3) (of_int 13) = of_int 15 by circuit.
lemma sdiv_all_3_14 : sdivw (of_int 3) (of_int 14) = of_int 15 by circuit.
lemma sdiv_all_3_15 : sdivw (of_int 3) (of_int 15) = of_int 13 by circuit.
lemma sdiv_all_4_0 : sdivw (of_int 4) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_4_1 : sdivw (of_int 4) (of_int 1) = of_int 4 by circuit.
lemma sdiv_all_4_2 : sdivw (of_int 4) (of_int 2) = of_int 2 by circuit.
lemma sdiv_all_4_3 : sdivw (of_int 4) (of_int 3) = of_int 1 by circuit.
lemma sdiv_all_4_4 : sdivw (of_int 4) (of_int 4) = of_int 1 by circuit.
lemma sdiv_all_4_5 : sdivw (of_int 4) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_4_6 : sdivw (of_int 4) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_4_7 : sdivw (of_int 4) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_4_8 : sdivw (of_int 4) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_4_9 : sdivw (of_int 4) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_4_10 : sdivw (of_int 4) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_4_11 : sdivw (of_int 4) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_4_12 : sdivw (of_int 4) (of_int 12) = of_int 15 by circuit.
lemma sdiv_all_4_13 : sdivw (of_int 4) (of_int 13) = of_int 15 by circuit.
lemma sdiv_all_4_14 : sdivw (of_int 4) (of_int 14) = of_int 14 by circuit.
lemma sdiv_all_4_15 : sdivw (of_int 4) (of_int 15) = of_int 12 by circuit.
lemma sdiv_all_5_0 : sdivw (of_int 5) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_5_1 : sdivw (of_int 5) (of_int 1) = of_int 5 by circuit.
lemma sdiv_all_5_2 : sdivw (of_int 5) (of_int 2) = of_int 2 by circuit.
lemma sdiv_all_5_3 : sdivw (of_int 5) (of_int 3) = of_int 1 by circuit.
lemma sdiv_all_5_4 : sdivw (of_int 5) (of_int 4) = of_int 1 by circuit.
lemma sdiv_all_5_5 : sdivw (of_int 5) (of_int 5) = of_int 1 by circuit.
lemma sdiv_all_5_6 : sdivw (of_int 5) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_5_7 : sdivw (of_int 5) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_5_8 : sdivw (of_int 5) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_5_9 : sdivw (of_int 5) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_5_10 : sdivw (of_int 5) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_5_11 : sdivw (of_int 5) (of_int 11) = of_int 15 by circuit.
lemma sdiv_all_5_12 : sdivw (of_int 5) (of_int 12) = of_int 15 by circuit.
lemma sdiv_all_5_13 : sdivw (of_int 5) (of_int 13) = of_int 15 by circuit.
lemma sdiv_all_5_14 : sdivw (of_int 5) (of_int 14) = of_int 14 by circuit.
lemma sdiv_all_5_15 : sdivw (of_int 5) (of_int 15) = of_int 11 by circuit.
lemma sdiv_all_6_0 : sdivw (of_int 6) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_6_1 : sdivw (of_int 6) (of_int 1) = of_int 6 by circuit.
lemma sdiv_all_6_2 : sdivw (of_int 6) (of_int 2) = of_int 3 by circuit.
lemma sdiv_all_6_3 : sdivw (of_int 6) (of_int 3) = of_int 2 by circuit.
lemma sdiv_all_6_4 : sdivw (of_int 6) (of_int 4) = of_int 1 by circuit.
lemma sdiv_all_6_5 : sdivw (of_int 6) (of_int 5) = of_int 1 by circuit.
lemma sdiv_all_6_6 : sdivw (of_int 6) (of_int 6) = of_int 1 by circuit.
lemma sdiv_all_6_7 : sdivw (of_int 6) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_6_8 : sdivw (of_int 6) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_6_9 : sdivw (of_int 6) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_6_10 : sdivw (of_int 6) (of_int 10) = of_int 15 by circuit.
lemma sdiv_all_6_11 : sdivw (of_int 6) (of_int 11) = of_int 15 by circuit.
lemma sdiv_all_6_12 : sdivw (of_int 6) (of_int 12) = of_int 15 by circuit.
lemma sdiv_all_6_13 : sdivw (of_int 6) (of_int 13) = of_int 14 by circuit.
lemma sdiv_all_6_14 : sdivw (of_int 6) (of_int 14) = of_int 13 by circuit.
lemma sdiv_all_6_15 : sdivw (of_int 6) (of_int 15) = of_int 10 by circuit.
lemma sdiv_all_7_0 : sdivw (of_int 7) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_7_1 : sdivw (of_int 7) (of_int 1) = of_int 7 by circuit.
lemma sdiv_all_7_2 : sdivw (of_int 7) (of_int 2) = of_int 3 by circuit.
lemma sdiv_all_7_3 : sdivw (of_int 7) (of_int 3) = of_int 2 by circuit.
lemma sdiv_all_7_4 : sdivw (of_int 7) (of_int 4) = of_int 1 by circuit.
lemma sdiv_all_7_5 : sdivw (of_int 7) (of_int 5) = of_int 1 by circuit.
lemma sdiv_all_7_6 : sdivw (of_int 7) (of_int 6) = of_int 1 by circuit.
lemma sdiv_all_7_7 : sdivw (of_int 7) (of_int 7) = of_int 1 by circuit.
lemma sdiv_all_7_8 : sdivw (of_int 7) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_7_9 : sdivw (of_int 7) (of_int 9) = of_int 15 by circuit.
lemma sdiv_all_7_10 : sdivw (of_int 7) (of_int 10) = of_int 15 by circuit.
lemma sdiv_all_7_11 : sdivw (of_int 7) (of_int 11) = of_int 15 by circuit.
lemma sdiv_all_7_12 : sdivw (of_int 7) (of_int 12) = of_int 15 by circuit.
lemma sdiv_all_7_13 : sdivw (of_int 7) (of_int 13) = of_int 14 by circuit.
lemma sdiv_all_7_14 : sdivw (of_int 7) (of_int 14) = of_int 13 by circuit.
lemma sdiv_all_7_15 : sdivw (of_int 7) (of_int 15) = of_int 9 by circuit.
lemma sdiv_all_8_0 : sdivw (of_int 8) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_8_1 : sdivw (of_int 8) (of_int 1) = of_int 8 by circuit.
lemma sdiv_all_8_2 : sdivw (of_int 8) (of_int 2) = of_int 12 by circuit.
lemma sdiv_all_8_3 : sdivw (of_int 8) (of_int 3) = of_int 14 by circuit.
lemma sdiv_all_8_4 : sdivw (of_int 8) (of_int 4) = of_int 14 by circuit.
lemma sdiv_all_8_5 : sdivw (of_int 8) (of_int 5) = of_int 15 by circuit.
lemma sdiv_all_8_6 : sdivw (of_int 8) (of_int 6) = of_int 15 by circuit.
lemma sdiv_all_8_7 : sdivw (of_int 8) (of_int 7) = of_int 15 by circuit.
lemma sdiv_all_8_8 : sdivw (of_int 8) (of_int 8) = of_int 1 by circuit.
lemma sdiv_all_8_9 : sdivw (of_int 8) (of_int 9) = of_int 1 by circuit.
lemma sdiv_all_8_10 : sdivw (of_int 8) (of_int 10) = of_int 1 by circuit.
lemma sdiv_all_8_11 : sdivw (of_int 8) (of_int 11) = of_int 1 by circuit.
lemma sdiv_all_8_12 : sdivw (of_int 8) (of_int 12) = of_int 2 by circuit.
lemma sdiv_all_8_13 : sdivw (of_int 8) (of_int 13) = of_int 2 by circuit.
lemma sdiv_all_8_14 : sdivw (of_int 8) (of_int 14) = of_int 4 by circuit.
lemma sdiv_all_8_15 : sdivw (of_int 8) (of_int 15) = of_int 8 by circuit.
lemma sdiv_all_9_0 : sdivw (of_int 9) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_9_1 : sdivw (of_int 9) (of_int 1) = of_int 9 by circuit.
lemma sdiv_all_9_2 : sdivw (of_int 9) (of_int 2) = of_int 13 by circuit.
lemma sdiv_all_9_3 : sdivw (of_int 9) (of_int 3) = of_int 14 by circuit.
lemma sdiv_all_9_4 : sdivw (of_int 9) (of_int 4) = of_int 15 by circuit.
lemma sdiv_all_9_5 : sdivw (of_int 9) (of_int 5) = of_int 15 by circuit.
lemma sdiv_all_9_6 : sdivw (of_int 9) (of_int 6) = of_int 15 by circuit.
lemma sdiv_all_9_7 : sdivw (of_int 9) (of_int 7) = of_int 15 by circuit.
lemma sdiv_all_9_8 : sdivw (of_int 9) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_9_9 : sdivw (of_int 9) (of_int 9) = of_int 1 by circuit.
lemma sdiv_all_9_10 : sdivw (of_int 9) (of_int 10) = of_int 1 by circuit.
lemma sdiv_all_9_11 : sdivw (of_int 9) (of_int 11) = of_int 1 by circuit.
lemma sdiv_all_9_12 : sdivw (of_int 9) (of_int 12) = of_int 1 by circuit.
lemma sdiv_all_9_13 : sdivw (of_int 9) (of_int 13) = of_int 2 by circuit.
lemma sdiv_all_9_14 : sdivw (of_int 9) (of_int 14) = of_int 3 by circuit.
lemma sdiv_all_9_15 : sdivw (of_int 9) (of_int 15) = of_int 7 by circuit.
lemma sdiv_all_10_0 : sdivw (of_int 10) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_10_1 : sdivw (of_int 10) (of_int 1) = of_int 10 by circuit.
lemma sdiv_all_10_2 : sdivw (of_int 10) (of_int 2) = of_int 13 by circuit.
lemma sdiv_all_10_3 : sdivw (of_int 10) (of_int 3) = of_int 14 by circuit.
lemma sdiv_all_10_4 : sdivw (of_int 10) (of_int 4) = of_int 15 by circuit.
lemma sdiv_all_10_5 : sdivw (of_int 10) (of_int 5) = of_int 15 by circuit.
lemma sdiv_all_10_6 : sdivw (of_int 10) (of_int 6) = of_int 15 by circuit.
lemma sdiv_all_10_7 : sdivw (of_int 10) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_10_8 : sdivw (of_int 10) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_10_9 : sdivw (of_int 10) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_10_10 : sdivw (of_int 10) (of_int 10) = of_int 1 by circuit.
lemma sdiv_all_10_11 : sdivw (of_int 10) (of_int 11) = of_int 1 by circuit.
lemma sdiv_all_10_12 : sdivw (of_int 10) (of_int 12) = of_int 1 by circuit.
lemma sdiv_all_10_13 : sdivw (of_int 10) (of_int 13) = of_int 2 by circuit.
lemma sdiv_all_10_14 : sdivw (of_int 10) (of_int 14) = of_int 3 by circuit.
lemma sdiv_all_10_15 : sdivw (of_int 10) (of_int 15) = of_int 6 by circuit.
lemma sdiv_all_11_0 : sdivw (of_int 11) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_11_1 : sdivw (of_int 11) (of_int 1) = of_int 11 by circuit.
lemma sdiv_all_11_2 : sdivw (of_int 11) (of_int 2) = of_int 14 by circuit.
lemma sdiv_all_11_3 : sdivw (of_int 11) (of_int 3) = of_int 15 by circuit.
lemma sdiv_all_11_4 : sdivw (of_int 11) (of_int 4) = of_int 15 by circuit.
lemma sdiv_all_11_5 : sdivw (of_int 11) (of_int 5) = of_int 15 by circuit.
lemma sdiv_all_11_6 : sdivw (of_int 11) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_11_7 : sdivw (of_int 11) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_11_8 : sdivw (of_int 11) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_11_9 : sdivw (of_int 11) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_11_10 : sdivw (of_int 11) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_11_11 : sdivw (of_int 11) (of_int 11) = of_int 1 by circuit.
lemma sdiv_all_11_12 : sdivw (of_int 11) (of_int 12) = of_int 1 by circuit.
lemma sdiv_all_11_13 : sdivw (of_int 11) (of_int 13) = of_int 1 by circuit.
lemma sdiv_all_11_14 : sdivw (of_int 11) (of_int 14) = of_int 2 by circuit.
lemma sdiv_all_11_15 : sdivw (of_int 11) (of_int 15) = of_int 5 by circuit.
lemma sdiv_all_12_0 : sdivw (of_int 12) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_12_1 : sdivw (of_int 12) (of_int 1) = of_int 12 by circuit.
lemma sdiv_all_12_2 : sdivw (of_int 12) (of_int 2) = of_int 14 by circuit.
lemma sdiv_all_12_3 : sdivw (of_int 12) (of_int 3) = of_int 15 by circuit.
lemma sdiv_all_12_4 : sdivw (of_int 12) (of_int 4) = of_int 15 by circuit.
lemma sdiv_all_12_5 : sdivw (of_int 12) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_12_6 : sdivw (of_int 12) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_12_7 : sdivw (of_int 12) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_12_8 : sdivw (of_int 12) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_12_9 : sdivw (of_int 12) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_12_10 : sdivw (of_int 12) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_12_11 : sdivw (of_int 12) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_12_12 : sdivw (of_int 12) (of_int 12) = of_int 1 by circuit.
lemma sdiv_all_12_13 : sdivw (of_int 12) (of_int 13) = of_int 1 by circuit.
lemma sdiv_all_12_14 : sdivw (of_int 12) (of_int 14) = of_int 2 by circuit.
lemma sdiv_all_12_15 : sdivw (of_int 12) (of_int 15) = of_int 4 by circuit.
lemma sdiv_all_13_0 : sdivw (of_int 13) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_13_1 : sdivw (of_int 13) (of_int 1) = of_int 13 by circuit.
lemma sdiv_all_13_2 : sdivw (of_int 13) (of_int 2) = of_int 15 by circuit.
lemma sdiv_all_13_3 : sdivw (of_int 13) (of_int 3) = of_int 15 by circuit.
lemma sdiv_all_13_4 : sdivw (of_int 13) (of_int 4) = of_int 0 by circuit.
lemma sdiv_all_13_5 : sdivw (of_int 13) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_13_6 : sdivw (of_int 13) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_13_7 : sdivw (of_int 13) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_13_8 : sdivw (of_int 13) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_13_9 : sdivw (of_int 13) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_13_10 : sdivw (of_int 13) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_13_11 : sdivw (of_int 13) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_13_12 : sdivw (of_int 13) (of_int 12) = of_int 0 by circuit.
lemma sdiv_all_13_13 : sdivw (of_int 13) (of_int 13) = of_int 1 by circuit.
lemma sdiv_all_13_14 : sdivw (of_int 13) (of_int 14) = of_int 1 by circuit.
lemma sdiv_all_13_15 : sdivw (of_int 13) (of_int 15) = of_int 3 by circuit.
lemma sdiv_all_14_0 : sdivw (of_int 14) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_14_1 : sdivw (of_int 14) (of_int 1) = of_int 14 by circuit.
lemma sdiv_all_14_2 : sdivw (of_int 14) (of_int 2) = of_int 15 by circuit.
lemma sdiv_all_14_3 : sdivw (of_int 14) (of_int 3) = of_int 0 by circuit.
lemma sdiv_all_14_4 : sdivw (of_int 14) (of_int 4) = of_int 0 by circuit.
lemma sdiv_all_14_5 : sdivw (of_int 14) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_14_6 : sdivw (of_int 14) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_14_7 : sdivw (of_int 14) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_14_8 : sdivw (of_int 14) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_14_9 : sdivw (of_int 14) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_14_10 : sdivw (of_int 14) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_14_11 : sdivw (of_int 14) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_14_12 : sdivw (of_int 14) (of_int 12) = of_int 0 by circuit.
lemma sdiv_all_14_13 : sdivw (of_int 14) (of_int 13) = of_int 0 by circuit.
lemma sdiv_all_14_14 : sdivw (of_int 14) (of_int 14) = of_int 1 by circuit.
lemma sdiv_all_14_15 : sdivw (of_int 14) (of_int 15) = of_int 2 by circuit.
lemma sdiv_all_15_0 : sdivw (of_int 15) (of_int 0) = of_int 0 by circuit.
lemma sdiv_all_15_1 : sdivw (of_int 15) (of_int 1) = of_int 15 by circuit.
lemma sdiv_all_15_2 : sdivw (of_int 15) (of_int 2) = of_int 0 by circuit.
lemma sdiv_all_15_3 : sdivw (of_int 15) (of_int 3) = of_int 0 by circuit.
lemma sdiv_all_15_4 : sdivw (of_int 15) (of_int 4) = of_int 0 by circuit.
lemma sdiv_all_15_5 : sdivw (of_int 15) (of_int 5) = of_int 0 by circuit.
lemma sdiv_all_15_6 : sdivw (of_int 15) (of_int 6) = of_int 0 by circuit.
lemma sdiv_all_15_7 : sdivw (of_int 15) (of_int 7) = of_int 0 by circuit.
lemma sdiv_all_15_8 : sdivw (of_int 15) (of_int 8) = of_int 0 by circuit.
lemma sdiv_all_15_9 : sdivw (of_int 15) (of_int 9) = of_int 0 by circuit.
lemma sdiv_all_15_10 : sdivw (of_int 15) (of_int 10) = of_int 0 by circuit.
lemma sdiv_all_15_11 : sdivw (of_int 15) (of_int 11) = of_int 0 by circuit.
lemma sdiv_all_15_12 : sdivw (of_int 15) (of_int 12) = of_int 0 by circuit.
lemma sdiv_all_15_13 : sdivw (of_int 15) (of_int 13) = of_int 0 by circuit.
lemma sdiv_all_15_14 : sdivw (of_int 15) (of_int 14) = of_int 0 by circuit.
lemma sdiv_all_15_15 : sdivw (of_int 15) (of_int 15) = of_int 1 by circuit.
