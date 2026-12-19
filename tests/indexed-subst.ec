(* An index variable is not an hypothesis of the goal.  An equation on
   an index variable must not make [subst], [/>] or [progress] look it
   up in the hypotheses, nor substitute it away. *)

require import AllCore.

lemma L1 {n} (r : int) : r = n => r + 1 = n + 1.
proof. by move=> ->. qed.

lemma L2 {n} (r : int) : n = r => r + 1 = n + 1.
proof. by move=> h; subst. qed.

lemma L3 {n} (r : int) : r = n => r + 1 = n + 1.
proof. by move=> />. qed.

lemma L4 {n} (r : int) : n = 3 => r = n => r + 1 = 4.
proof. by move=> /> ->. qed.

lemma L5 {n} (r : int) : n = 3 => r = n => r + 1 = 4.
proof. by progress; smt(). qed.
