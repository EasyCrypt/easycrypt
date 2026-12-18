========================================================================
Procedures parameterised by indices
========================================================================

Types can be parameterised by integer indices: ``int array<:n>``
(theory ``IArray``) is the type of the arrays of integers of length
``n``. A procedure can in turn be parameterised by indices, so that one
definition covers all the sizes, and a lemma can state a property of
all its instances at once.

The file ``examples/IndexedProcs.ec`` is a complete development using
the features described here.

.. contents::
   :local:

------------------------------------------------------------------------
Declaration
------------------------------------------------------------------------

.. admonition:: Syntax

  ``proc`` *name* ``{`` *n₁* … *nₖ* ``}`` ``(`` *params* ``)`` ``:`` *type* ``=`` ``{`` … ``}``

The index parameters are written between braces after the name of the
procedure. They are bound in the types of the parameters, of the result
and of the local variables, and they can be used as integers in the
body. They are not program variables (they cannot be assigned), and
they are local to their procedure. The type of a global variable cannot
mention an index.

A procedure alias (``proc g = M.f``) has the index parameters of the
procedure it aliases.

------------------------------------------------------------------------
Calls and inference
------------------------------------------------------------------------

Each instance ``M.f[:e₁, …, eₖ]`` of a procedure, where the ``eᵢ`` are
index expressions (such as ``3``, ``n + 1`` or ``2 * n``), is a
procedure of its own. At a call site the indices are inferred from the
types of the arguments; they can also be given explicitly, by position
(``f[:n + 1](t)``) or by name (``f[:n = 2 * k]()``). An index that the
arguments do not determine must be given explicitly.

.. ecproof::
   :title: Declaration and calls

   require import AllCore IArray.

   module M = {
     proc copy {n} (t : int array<:n>) : int array<:n> = {
       var r : int array<:n>;
       var i : int;

       r <- offun (fun _ => 0);
       i <- 0;
       while (i < n) {
         r.[i] <- t.[i];
         i <- i + 1;
       }
       return r;
     }

     proc size {n} () : int = {
       return n;
     }

     proc pair {n m} (t : int array<:n>, u : int array<:m>) : int = {
       var t', u', k;

       t' <@ copy(t);          (* copy[:n], inferred *)
       u' <@ copy[:m](u);      (* explicit *)
       k  <@ size[:n + m]();   (* not inferable: mandatory *)
       return k;
     }
   }.

   (*$*) print M.

------------------------------------------------------------------------
Module types
------------------------------------------------------------------------

A procedure of a module type can have index parameters:

.. code-block:: easycrypt

   module type Copier = {
     proc copy {n} (t : int array<:n>) : int array<:n>
   }.

A module has a module type only if each procedure has *the same number*
of index parameters as the corresponding procedure of the module type.
The index parameters are matched by position (their names do not
matter), and the signatures must agree once they are identified. A
procedure without
index parameter at a fixed size (``t : int array<:8>``) does not
implement ``proc copy {n}``. The same rule applies to the module types
and modules given when cloning a theory.

------------------------------------------------------------------------
Judgments and lemmas
------------------------------------------------------------------------

A judgment (``hoare``, ``ehoare``, ``phoare``, ``islossless``,
``equiv``, ``Pr[...]``) is about one instance of the procedure, which it
names with its indices: the indices are mandatory, nothing determines
them. In an ``equiv``, the two sides have their own indices.

A statement about every instance is a lemma with index binders, written
between braces after the name of the lemma. Indices are bound in prenex
position, by the lemma only: they cannot be quantified by ``forall``.

.. code-block:: easycrypt

   lemma copyP {n} (t0 : int array<:n>) :
     hoare [M.copy[:n] : t = t0 ==> res = t0].

   lemma size_eq {n m} :
     equiv [M.size[:n] ~ M.size[:m] : n = m ==> ={res}].

In the proof, the index is an integer: it can be used in invariants and
variants, and ``ge0_index`` states that it is non-negative.

A lemma with index binders is used at an instance by giving the indices
explicitly (``copyP[:16]``), or by letting them be inferred from the
goal or from its other arguments. This is how ``call``, ``ecall``,
``conseq``, ``exact``, ``byphoare`` and ``byequiv`` instantiate it: with
``call``, at the indices of the call.

.. ecproof::
   :title: Lemmas over all sizes

   require import AllCore IArray.

   module M = {
     proc size {n} () : int = {
       return n;
     }

     proc two {n} () : int = {
       var x, y;

       x <@ size[:n]();
       y <@ size[:n + 1]();
       return x + y;
     }
   }.

   lemma sizeP {n} : hoare [M.size[:n] : true ==> res = n].
   proof. by proc. qed.

   lemma size_ph {n} : phoare [M.size[:n] : true ==> res = n] = 1%r.
   proof. by proc; auto. qed.

   (* [call] instantiates [sizeP] at [n + 1], then at [n] *)
   lemma twoP {n} : hoare [M.two[:n] : true ==> res = 2 * n + 1].
   proof. by proc; call sizeP; call (sizeP[:n]); auto => /#. qed.

   lemma size8 : hoare [M.size[:8] : true ==> res = 8].
   proof. exact (sizeP[:8]). qed.

   lemma size_pr {n} &m : Pr[M.size[:n]() @ &m : res = n] = 1%r.
   proof. by byphoare size_ph. qed.

   lemma size_eq {n} : equiv [M.size[:n] ~ M.size[:n] : true ==> ={res}].
   proof.
     (*$*) proc; auto.
   qed.

------------------------------------------------------------------------
Abstract procedures
------------------------------------------------------------------------

An abstract procedure may call its oracles at any index. The rules for
abstract procedures (``proc`` with an invariant, and ``call`` with an
invariant) therefore state the judgment on an oracle *for a fresh index
variable*, added to the index variables of the subgoal: it must hold at
every size. The fresh variables are named after the index parameters of
the oracle, renamed if the name is already used (by an index variable,
a local, or an index declared by the enclosing sections); they can be
referred to by name.

In an ``equiv``, both sides must be the same abstract procedure at the
same indices, and the two oracles of a pair are called at the same
indices.

.. ecproof::
   :title: Fresh index in the oracle subgoal

   require import AllCore IArray.

   module type OT = {
     proc o {n} (t : int array<:n>) : int array<:n>
   }.

   module type AT (O : OT) = {
     proc a {k} (t : int array<:k>) : bool
   }.

   module O : OT = {
     var c : int

     proc o {n} (t : int array<:n>) : int array<:n> = {
       c <- c + 1;
       return t;
     }
   }.

   lemma o_inv {n} : hoare [O.o[:n] : 0 <= O.c ==> 0 <= O.c].
   proof. by proc; auto => /#. qed.

   lemma A_inv {k} (A <: AT {-O}) :
     hoare [A(O).a[:k] : 0 <= O.c ==> 0 <= O.c].
   proof.
     (*$*) proc (0 <= O.c) => //.
     by conseq (o_inv[:n]).
   qed.

The rules that derive the losslessness of the abstract procedure from
that of its oracles (``proc`` on a ``phoare`` or ``islossless`` goal,
and the up-to-bad rule ``proc bad P Q`` and the corresponding ``call``)
are not available when an oracle has index parameters: the hypothesis
on the abstract procedure would quantify over the indices of the
oracle under an implication. The up-to-bad variants that take the
losslessness of the abstract procedure as an assumption (``@[ll]``)
are available.

------------------------------------------------------------------------
The ``sim`` tactic
------------------------------------------------------------------------

``sim`` relates instances of procedures: a call ``f[:e₁] ~ g[:e₂]`` is
analysed on the bodies of ``f`` and ``g`` instantiated at ``e₁`` and at
``e₂``, independently on each side. The two instances may differ when
the analysis succeeds on the instantiated bodies (``M.incr[:n] ~
M.incr[:m]`` for a body that does not use its index), but ``M.size[:3]
~ M.size[:5]``, whose bodies return ``3`` and ``5``, is not related.
Equal indices may be written differently (``n + 1`` and ``1 + n``).

An abstract procedure is related to itself at the same indices. Its
oracles, which it may call at any index, are analysed for fresh index
variables, the same ones on both sides.

A specification given to ``sim`` names a procedure with indices
(``M.f[:n]``), for this instance only, or without indices, for all its
instances. In both cases the subgoal is the needed instance; for an
oracle of an abstract procedure, it is stated for a fresh index
variable, added to the index variables of the subgoal, as for ``proc``.

.. ecproof::
   :title: sim with an indexed oracle

   require import AllCore IArray.

   module type OT = {
     proc o {n} (t : int array<:n>) : int array<:n>
   }.

   module type AT (O : OT) = {
     proc a {k} (t : int array<:k>) : bool
   }.

   module O : OT = {
     var c : int

     proc o {n} (t : int array<:n>) : int array<:n> = {
       c <- c + n;
       return t;
     }
   }.

   module O' : OT = {
     var c : int

     proc o {n} (t : int array<:n>) : int array<:n> = {
       c <- n + c;
       return t;
     }
   }.

   lemma A_sim {k} (A <: AT {-O}) :
     equiv [A(O).a[:k] ~ A(O).a[:k] : ={t, glob A, O.c} ==> ={res, O.c}].
   proof. sim. qed.

   lemma A_sim' {k} (A <: AT {-O, -O'}) :
     equiv [A(O).a[:k] ~ A(O').a[:k] :
       ={t, glob A} /\ O.c{1} = O'.c{2} ==> ={res} /\ O.c{1} = O'.c{2}].
   proof.
     (*$*) sim (O.o ~ O'.o : O.c{1} = O'.c{2}).
     by proc; auto => /#.
   qed.

------------------------------------------------------------------------
The ``eager`` tactics
------------------------------------------------------------------------

An eager judgment ``eager [S, f[:e₁] ~ g[:e₂], S' : P ==> Q]`` names
its two procedures with their indices, like an ``equiv``. ``eager
proc`` on concrete procedures works on their bodies instantiated at
these indices, and ``eager call`` instantiates a lemma with index
binders at the indices of the two calls. ``exact`` and ``apply`` infer
the indices of such a lemma from the eager goal, as for an ``equiv``.

``eager proc I`` on an abstract procedure requires both sides to be the
same abstract procedure at the same indices. The subgoals on an oracle
(the eager judgment and the two equivalences) are stated, as for
``proc``, for fresh index variables, the same on both sides, added to
the index variables of the subgoal. The swapping statement ``S`` is
the same in all the subgoals: it may use the index variables of the
goal, not the fresh ones.

.. ecproof::
   :title: eager with an indexed oracle

   require import AllCore IArray.

   module type OT = {
     proc o {n} (t : int array<:n>) : int array<:n>
   }.

   module type AT (O : OT) = {
     proc a {k} (t : int array<:k>) : int array<:k>
   }.

   module O : OT = {
     var c : int
     var d : int

     proc o {n} (t : int array<:n>) : int array<:n> = {
       c <- c + n;
       return t;
     }
   }.

   lemma o_eager {n} :
     eager [O.d <- 0;, O.o[:n] ~ O.o[:n], O.d <- 0; :
       ={t, O.c, O.d} ==> ={res, O.c, O.d}].
   proof. by eager proc; inline *; auto. qed.

   lemma A_eager {k} (A <: AT {-O}) :
     eager [O.d <- 0;, A(O).a[:k] ~ A(O).a[:k], O.d <- 0; :
       ={t, glob A, O.c, O.d} ==> ={res, O.c, O.d}].
   proof.
     (*$*) eager proc (={O.c, O.d}) => //; try by sim.
     exact (o_eager[:n]).
   qed.

------------------------------------------------------------------------
The ``outline`` tactic
------------------------------------------------------------------------

``outline {i} r M.f[:e₁, …, eₖ]`` (and its alias variant ``~
M.f[:…]``) replaces a fragment of code by a call to the instance
``M.f[:e₁, …, eₖ]``: the fragment is matched against the body of
``M.f`` instantiated at these indices, and the call names this
instance. The indices are mandatory: they are not inferred from the
code. A fragment that differs from the instantiated body, even only
through an index, is rejected; a call of the body matches a call of the
fragment to the same instance, whose indices may be written differently
(``n + 1`` and ``1 + n``). The variant ``outline {i} r by { … }``
accepts calls to instances in the given statement.

.. ecproof::
   :title: outline to an instance

   require import AllCore IArray.

   module M = {
     var c : int

     proc f {n} (t : int array<:n>) : int array<:n> = {
       var r;

       r <- t;
       c <- c + n;
       return r;
     }

     proc g {k} (t : int array<:k + 1>) : int array<:k + 1> = {
       var r;

       r <- t;
       c <- c + (k + 1);
       t <- r;
       return t;
     }
   }.

   lemma g_eq {k} : equiv [M.g[:k] ~ M.g[:k] : ={t, M.c} ==> ={res, M.c}].
   proof.
     proc.
     (*$*) outline {1} [1 .. 3] M.f[:k + 1].
     by inline *; auto.
   qed.

------------------------------------------------------------------------
Sections
------------------------------------------------------------------------

.. admonition:: Syntax

  ``declare index {`` *n* ``}.``

Inside a section, ``declare index {n}`` declares an index ``n`` that the
types, operators, module types, procedures and lemmas of the section use
without binding it. In the proofs of the section, the declared indices
are index variables of the goals.

At ``end section``, everything that depends on ``n`` is generalised over
it:

- types, operators (recursive or abstract ones included), abbreviations
  and lemmas get ``n`` as an index binder;
- a procedure (of a module or of a module type) that depends on ``n``
  gets it as an index parameter. A procedure depends on ``n`` when
  ``n`` occurs in the types of its parameters, result or local
  variables, or in its body (as an integer, in an index, through a
  generalised operator, or through a call to a generalised procedure:
  the dependency is transitive);
- the calls to a generalised procedure, and the judgments and
  probabilities that name it, get the extra index; a lemma whose
  statement names a generalised procedure is generalised, even if it
  does not mention ``n`` otherwise.

The declared indices come first, in declaration order, before the own
index parameters of the procedure, as for operators (``proc f {k}``
becomes ``proc f {n k}``). An own index parameter (of a procedure, an
operator, a type or a lemma) named as a declared index is renamed.

The following are rejected:

- a global variable whose type depends on a declared index;
- a module type with a parameter whose module type depends on a
  declared index (``module type Adv (O : OT)``, where a procedure of
  ``OT`` depends on ``n``). Once the section closed, a module of type
  ``Adv``, e.g. an adversary, could call ``O`` at any index, whereas,
  in the section, it can only call it at ``n``: the facts proved about
  it, such as the oracle invariants of a ``call``, only hold at ``n``,
  and generalising them would not be sound. Such a module type may be
  local;
- a declared module (``declare module A <: T``) whose module type
  depends on a declared index;
- a non-local abbreviation that uses a declared index as an integer
  (``abbrev m = 2 ^ n``): the indices of an abbreviation are inferred
  at its use sites, where an integer has no counterpart. Such an
  abbreviation may be local;
- the application of a functor to a module whose procedure depends on
  a declared index when the corresponding procedure of the module type
  of the parameter does not (once the section is closed, the two would
  not have the same number of index parameters); for a quantified or
  declared functor, whose parameters are not known, no procedure of the
  argument may depend on a declared index through its body only.

.. ecproof::
   :title: Generalisation at the end of a section

   require import AllCore IArray.

   section.
   declare index {n}.

   module R = {
     proc size () : int = {
       return n;
     }

     proc id {k} (t : int array<:k>) : int = {
       var r;

       r <@ size();
       return r + k;
     }
   }.

   lemma idP : hoare [R.id[:3] : true ==> res = n + 3].
   proof. by proc; inline *; auto. qed.
   end section.

   print R.
   print idP.

   (*$*) lemma id16 : hoare [R.id[:16, 3] : true ==> res = 19].
   proof. exact (idP[:16]). qed.

------------------------------------------------------------------------
Cloning
------------------------------------------------------------------------

Cloning a theory instantiates the procedures with index parameters like
the other objects: an operator or a type overridden with index binders
(``op sz {n} <- n + 1``) is instantiated at the indices of its use
sites, in the procedures and in the lemmas. Module types and modules
given as overrides must have the same number of index parameters,
procedure by procedure. A clone inside a section with a declared index
is generalised at the end of the section.

------------------------------------------------------------------------
Limitations
------------------------------------------------------------------------

- The tactic ``fel`` does not handle procedures with index parameters.
- ``outline`` does not infer the indices of the procedure: they are
  given explicitly.
- ``sim`` compares the instantiated bodies syntactically: two instances
  at different indices are only related when their bodies are, and an
  abstract procedure only to itself at the same indices.
- The losslessness of an abstract procedure cannot be derived when one
  of its oracles has index parameters (see above).
- An equivalence between two instances of an abstract procedure is
  only supported at the same indices.
- ``smt`` skips some goals about arrays of symbolic size (warning
  "skipped goal containing constructs not yet exported to Why3 (e.g.
  indexed types)"); the facts on such arrays are proved with the lemmas
  of ``IArray`` (``get_set``, ``eq_from_get``, ``offunE``, …).
