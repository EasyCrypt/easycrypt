(* A 1-bit type is read as a signed integer in two's complement: the
   set bit is -1, as in the circuits of the signed operators. *)

require import AllCore List Int IntDiv BitEncoding QFABV.
import BS2Int.

op bool2bits (b : bool) : bool list = [b].
op bits2bool (b : bool list) : bool = List.nth false b 0.
op i2b (i : int) : bool = bits2bool (int2bs 1 i).
op b2si (b : bool) = if b then -1 else 0.

bind bitstring bool2bits bits2bool b2i b2si i2b bool 1.
realize gt0_size by done.
realize size_tolist by done.
realize tolistP by done.
realize oflistP by rewrite /bool2bits /bits2bool; smt(size_eq1).
realize touintP by move=> b; rewrite /bool2bits bs2int_cons bs2int_nil.
realize tosintP by case=> @/msb @/b2si @/bool2bits /=; rewrite bs2int_cons bs2int_nil /= /b2i ?expr1.
realize ofintP by done.

op myslt (a b : bool) : bool = b2si a < b2si b.

bind op [bool & bool] myslt "slt".
realize bvsltP by move=> a b @/myslt; case: (b2si a < b2si b).

lemma myslt_circuit (a b : bool) : myslt a b <=> (a /\ !b).
proof. circuit. qed.

lemma myslt_unsigned (a b : bool) : !a => b => myslt a b.
proof. fail circuit. abort.

(* Reading the set bit as 0 does not realize [tosintP]. *)
abstract theory Unsigned.
  clone QFABV.BV as B with
    op size <- 1, type bv <- bool,
    op tolist <- bool2bits, op oflist <- bits2bool,
    op touint <- b2i, op tosint <- (fun _ => 0), op ofint <- i2b.

  lemma tosintP_unrealizable : false.
  proof.
  have := B.tosintP true.
  by rewrite /B.msb /bool2bits /= bs2int_cons bs2int_nil /b2i expr1.
  qed.
end Unsigned.
