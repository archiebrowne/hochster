import Hochster.SectionThree


section
/- Natural language: Let $X$ be a spectral space. Define
   $$\sigma(X):=\{(y,x)\in X\times X\mid x\in\overline{\{y\}}\},$$
   where $\overline{\{y\}}$ denotes the closure of $\{y\}$ in the original topology on $X$.
   Equivalently, $(y,x)\in\sigma(X)$ if and only if $y$ specialises to $x$ in the original topology
   on $X$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a topological space `X`, the specialisation relation as a set of pairs:
`σ(X) := {(y, x) ∈ X × X | x ∈ closure {y}} = {(y, x) | y ⤳ x}`. -/
def SigmaSpec (X : Type*) [TopologicalSpace X] : Set (X × X) :=
  { p : X × X | Specializes p.1 p.2 }


end

section
/- Natural language: The dyadic-image side condition on a multiplicative valuation $v : F \to
   \mathbb{Q}_{\geq 0}$: for every nonzero $u \in F$, there exists an integer $n \in \mathbb{Z}$
   such that $v(u) = (1/2)^n$. This is the leaf predicate corresponding to the source's Z-valuedness
   of the additive valuation, since by the exchange $v_{\mathrm{mult}}(a) =
   (1/2)^{v_{\mathrm{add}}(a)}$ the integer image is exactly the dyadic image. It is not part of
   Mathlib's generic \texttt{Valuation} structure and must be carried as a separate hypothesis on
   the valuation. In Lean: \texttt{def DyadicImage \{F : Type*\} [Field F] (v : Valuation F NNRat) :
   Prop := $\forall$ u : F, u $\neq$ 0 $\to$ $\exists$ n : $\mathbb{Z}$, v u = (1/2 : NNRat)\^{}n}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The dyadic-image side condition on a multiplicative valuation
`v : F → ℚ≥0` (with `F` a field): every nonzero value of `v` is an
integer power of `1/2`. This is the leaf predicate corresponding to
the source's Z-valuedness of the additive valuation, since by the
exchange `v_mult(a) = (1/2)^(v_add(a))` the integer image is exactly
the dyadic image. -/
def DyadicImage {F : Type*} [Field F] (v : Valuation F NNRat) : Prop :=
  ∀ u : F, u ≠ 0 → ∃ n : ℤ, v u = (1/2 : NNRat) ^ n


end

section
/- Natural language: Let $F$ be a field. A \underline{multiplicative dyadic valuation} from $F$ to
   $\mathbb{Q}_{\geq 0}$ is a function $v:F\rightarrow\mathbb{Q}_{\geq 0}$ such that for any $a,b\in
   F$,
   \begin{enumerate}
   \item $v(a)=0\Leftrightarrow a=0$, and
   \item $v(ab)=v(a)\cdot v(b)$, and
   \item $v(a+b)\leq\max(v(a),v(b))$, and
   \item for every nonzero $u\in F$, there exists an integer $n\in\mathbb{Z}$ such that
   $v(u)=(1/2)^n$.
   \end{enumerate}
   The first three axioms are exactly Mathlib's \texttt{Valuation $F$ NNRat} (i.e.\ a
   monoid-with-zero homomorphism $F\to\mathbb{Q}_{\geq 0}$ satisfying the ultrametric inequality).
   The fourth axiom is the dyadic-image side condition recording that the source valuation was
   integer-valued. It is not part of Mathlib's general \texttt{Valuation} structure; in Lean it
   should be a separate predicate attached to the valuation used in an index.

   Source-additive valuations $v_{\mathrm{add}}:F\rightarrow\mathbb{Z}\cup\{\infty\}$ correspond
   bijectively to these multiplicative dyadic valuations via the order-reversing exchange
   $$v_{\mathrm{mult}}(a):=(1/2)^{v_{\mathrm{add}}(a)},$$
   with the convention $(1/2)^{\infty}=0$. Under this exchange, the source-side condition
   ``$v_{\mathrm{add}}(a)\geq 0$'' becomes ``$v_{\mathrm{mult}}(a)\leq 1$'',
   ``$v_{\mathrm{add}}(a)=0$'' becomes ``$v_{\mathrm{mult}}(a)=1$'', and ``$v_{\mathrm{add}}(a)\leq
   N$ uniformly'' becomes ``$v_{\mathrm{mult}}(a)\geq(1/2)^N$ uniformly''.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- A **multiplicative dyadic valuation** from a field `F` to `ℚ≥0`:
a `Valuation F NNRat` (which packages axioms 1–3 — `v 0 = 0`,
`v 1 = 1`, multiplicativity, and the ultrametric inequality
`v (a+b) ≤ max (v a) (v b)`) together with the dyadic-image side
condition (axiom 4): every nonzero value is an integer power of
`1/2`. The first three axioms are exactly Mathlib's `Valuation F NNRat`;
the fourth records that the source additive valuation was integer-valued. -/
structure MultiplicativeValuation (F : Type*) [Field F] where
  /-- The underlying `Valuation F NNRat` (axioms 1–3). -/
  toValuation : Valuation F NNRat
  /-- The dyadic-image side condition (axiom 4): every nonzero value of
  `toValuation` is an integer power of `1/2`. -/
  dyadicImage : DyadicImage toValuation


end

section
/- Natural language: An \underline{index} on a spring $(X,\{A_x\},A)$ is a collection $\{v_p\mid
   p\in\sigma(X)\}$ such that:
   \begin{enumerate}
   \item for any $p=(y,x)\in\sigma(X)$, $v_p$ is a multiplicative dyadic valuation from $A_y^*$ to
   $\mathbb{Q}_{\geq 0}$ (in the sense of \autoref{def:MultiplicativeValuation});
   \item for any $p=(y,x)\in\sigma(X)$ and any $a\in{A}$ with $a(y)\neq 0$, we have $v_p(a(y))\leq
   1$, with equality if and only if $x\in{d(a)}$;
   \item for any $a\in{A}$, there exists some $N\in\mathbb{N}_{>0}$ such that for any
   $p=(y,x)\in\sigma(X)$ with $a(y)\neq 0$, $v_p(a(y))\geq(1/2)^N$.
   \end{enumerate}
   Once $p=(y,x)\in\sigma(X)$ is specified, the domain of $v_p$ is $A_y^*$, not $A_x^*$ for $x\neq
   y$; from now on we abbreviate $v_p(a(y))$ as $v_p(a)$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- An **index** on a spring `t : SpringTriple X A Ax` (each `Ax x` an integral
domain). An index is a family
`v : (p : X × X) → p ∈ SigmaSpec X → MultiplicativeValuation (FractionRing (Ax p.1))`
attaching to each specialization pair `p = (y, x) ∈ σ(X)` a multiplicative
dyadic valuation `v p hp` on the field of fractions `A_y^* := FractionRing (Ax y)`,
subject to the two compatibility axioms 2 and 3 of the source definition
(axiom 1, that each `v p hp` is a multiplicative dyadic valuation, is
already part of the family's type).

In axioms 2 and 3 below, `a ∈ A` is evaluated at the first coordinate `y = p.1`
via `t.incl a y : Ax y`, then lifted into `FractionRing (Ax y)` via the
canonical algebra map. The condition `(t.incl a y) ≠ 0` (in `Ax y`) is the
source's `a(y) ≠ 0`; equivalently the lifted value in the field of fractions
is nonzero. -/
structure Index {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) where
  /-- The family of multiplicative dyadic valuations on
  `FractionRing (Ax p.1) = A_{p.1}^*`, indexed by `σ(X)`. -/
  v : ∀ p : X × X, p ∈ SigmaSpec X → MultiplicativeValuation (FractionRing (Ax p.1))
  /-- Axiom 2: for every `p = (y, x) ∈ σ(X)` and every `a ∈ A` with
  `(t.incl a) y ≠ 0`, the value of `v p` on the lift of `t.incl a y` into the
  field of fractions is `≤ 1`, with equality iff `(t.incl a) x ≠ 0`. -/
  axiom2 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (a : A), t.incl a p.1 ≠ 0 →
    (v p hp).toValuation (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (t.incl a p.1)) ≤ 1 ∧
    ((v p hp).toValuation (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (t.incl a p.1)) = 1
      ↔ t.incl a p.2 ≠ 0)
  /-- Axiom 3: for every `a ∈ A` there is a positive integer `N` such that
  `v p (a(y)) ≥ (1/2)^N` for every `p = (y, x) ∈ σ(X)` with `(t.incl a) y ≠ 0`. -/
  axiom3 : ∀ a : A, ∃ N : ℕ, 0 < N ∧
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X), t.incl a p.1 ≠ 0 →
      (1/2 : NNRat) ^ N ≤
        (v p hp).toValuation (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (t.incl a p.1))


end

section
/- Natural language: A spring $\mathbf{A}$ together with an index $v$ on it is called an
   \underline{indexed spring}, denoted $\mathbf{A},v$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- An **indexed spring** `(A, v)` is a spring `toSpring : SpringTriple X A Ax`
together with an index `index : Index toSpring` on it. -/
structure IndexedSpring (X A : Type*) (Ax : X → Type*)
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)] where
  /-- The underlying spring triple `(X, {Ax x}, A)`. -/
  toSpring : SpringTriple X A Ax
  /-- The index on the spring. -/
  index : Index toSpring


end

section
/- Natural language: Let $(X,\{A_x\},A)$ and $(X,\{B_x\},B)$ be springs that have the same
   underlying spectral space $X$. For any integral domain $R$, we write the field of fractions of
   $R$ as $R^*$. If for any $x\in{X}$, $A_x\subseteq{B_x}\subseteq{A_{x}^*}$, then we say
   \underline{$\mathbf{B}$ extends $\mathbf{A}$}, or that \underline{$\mathbf{B}$ is an extension of
   $\mathbf{A}$}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- A spring `(X, {Bx}, B)` **extends** a spring `(X, {Ax}, A)` over the same
spectral space `X` if for every `x : X` the source's pointwise chain
`A_x ⊆ B_x ⊆ A_x^*` holds, where `A_x^* := FractionRing (Ax x)` is the
field of fractions of the integral domain `A_x = Ax x`.

Concretely, the two inclusions are witnessed by ring homomorphisms:
* `incl_AB x : Ax x →+* Bx x` is injective (so `A_x ⊆ B_x`);
* `incl_BFrac x : Bx x →+* FractionRing (Ax x)` is injective (so
  `B_x ⊆ A_x^*`);
* compatibly: the composition `incl_BFrac x ∘ incl_AB x` equals the canonical
  algebra map `Ax x → FractionRing (Ax x)` (so the inclusion `A_x ⊆ B_x`
  followed by `B_x ⊆ A_x^*` recovers `A_x ⊆ A_x^*`). -/
def Extension {X A B : Type*} {Ax Bx : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [CommRing B]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    [∀ x, CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (_tA : SpringTriple X A Ax) (_tB : SpringTriple X B Bx) : Prop :=
  ∃ (inclAB : ∀ x : X, Ax x →+* Bx x)
    (inclBFrac : ∀ x : X, Bx x →+* FractionRing (Ax x)),
    (∀ x : X, Function.Injective (inclAB x)) ∧
    (∀ x : X, Function.Injective (inclBFrac x)) ∧
    (∀ x : X, (inclBFrac x).comp (inclAB x) = algebraMap (Ax x) (FractionRing (Ax x)))


end

section
/- Natural language: Suppose $\mathbf{A}$ and $\mathbf{B}$ are springs such that $\mathbf{B}$
   extends $\mathbf{A}$ (in the sense of \autoref{def:Extension}), and $v$ is an index on
   $\mathbf{A}$. If $v$ is also an index on $\mathbf{B}$ (the same family $\{v_p\mid
   p\in\sigma(X)\}$, now viewed as valuations of the extended pointwise field-of-fractions
   structure), then $\mathbf{B}$ is called a \underline{$v$-extension} of $\mathbf{A}$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Given an indexed spring `iA : IndexedSpring X A Ax` and another spring
`tB : SpringTriple X B Bx`, we say `tB` is a **v-extension** of `iA` if:

1. `tB` extends `iA.toSpring` as springs (`Extension`), so we have a witness
   family `inclAB : ∀ x, Ax x →+* Bx x`, `inclBFrac : ∀ x, Bx x →+* FractionRing (Ax x)`
   (with the compatibility from `Extension`); and

2. The same family of multiplicative dyadic valuations `iA.index.v` (which
   are valuations on `FractionRing (Ax p.1) = A_y^*`) satisfies the
   `Index`-axioms 2 and 3 for `tB` as well — interpreting `b ∈ B` at
   coordinate `y` via the embedding `inclBFrac y ∘ tB.incl b`-style chain into
   `FractionRing (Ax y)`. Concretely: there exist embeddings
   `embB : ∀ x : X, Bx x →+* FractionRing (Ax x)` (witnessing `B_x ⊆ A_x^*`) such that
   for every `p = (y, x) ∈ σ(X)` and every `b ∈ B`,

   * axiom 2: if `embB y (tB.incl b y) ≠ 0`, then
     `iA.index.v p hp ((embB y) (tB.incl b y)) ≤ 1`, with equality iff
     `embB x (tB.incl b x) ≠ 0`;
   * axiom 3: there exists `N > 0` such that for every `p = (y, x) ∈ σ(X)`
     with `embB y (tB.incl b y) ≠ 0`,
     `(1/2 : NNRat)^N ≤ iA.index.v p hp ((embB y) (tB.incl b y))`. -/
def VExtension {X A B : Type*} {Ax Bx : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [CommRing B]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    [∀ x, CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (iA : IndexedSpring X A Ax) (tB : SpringTriple X B Bx) : Prop :=
  Extension iA.toSpring tB ∧
  ∃ embB : ∀ x : X, Bx x →+* FractionRing (Ax x),
    (∀ x : X, Function.Injective (embB x)) ∧
    (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B), embB p.1 (tB.incl b p.1) ≠ 0 →
      (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
      ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1
        ↔ embB p.2 (tB.incl b p.2) ≠ 0)) ∧
    (∀ b : B, ∃ N : ℕ, 0 < N ∧
      ∀ (p : X × X) (hp : p ∈ SigmaSpec X), embB p.1 (tB.incl b p.1) ≠ 0 →
        (1/2 : NNRat) ^ N ≤
          (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)))


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a spring and let $B$ be a subset of
   $\Pi_{x\in{X}}A_x^*$. We let $A[B]$ denote the subring of $\Pi_{x\in{X}}A_x^{*}$ generated by
   $A\cup{B}$. Then $\{c(x)\mid c\in{A}[B]\}$ is an integral domain for any $x\in{X}$, being the
   subring of the field $A_x^*$ generated by $A_x\cup\{c(x)\mid c\in B\}$. In Lean, $A[B]$ is
   $\operatorname{Subring.closure}(A\cup B)$ inside the product ring $\Pi_{x\in{X}}A_x^*$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring `t : SpringTriple X A Ax` (each `Ax x` an integral domain) and a
subset `B ⊆ ∀ x, FractionRing (Ax x)` of the ambient product of fields of
fractions, define `A[B] := AdjoinSubring t B` as the subring of
`∀ x, FractionRing (Ax x)` generated by the image of `A` (lifted into the
product of fields of fractions via `algebraMap` at each coordinate) together
with `B`. -/
def AdjoinSubring {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (B : Set (∀ x, FractionRing (Ax x))) :
    Subring (∀ x, FractionRing (Ax x)) :=
  Subring.closure
    (Set.range (fun a : A => fun x : X => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl a x)) ∪ B)


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a spring and $B\subseteq\Pi_{x\in{X}}A_x^*$. If the
   triple $(X,\{\{c(x)\mid c\in{A[B]}\}\mid x\in{X}\},A[B])$ is a spring (in the sense of
   \autoref{def:SpringTriple}), then we say that \underline{$B$ induces the extension
   $(X,\{\{c(x)\mid c\in{A[B]}\}\mid x\in{X}\},A[B])$}. Equivalently, $B$ induces such an extension
   if and only if for every $c\in{A[B]}$ the set $d(c)$ is compact and open in the original topology
   on $X$: the first condition of \autoref{SpringConditions} holds by construction of $A[B]$ as a
   subring of $\Pi_{x\in{X}}A_x^*$ (so $\{c(x)\mid c\in A[B]\}$ is automatically a subring of
   $A_x^*$ containing $A_x$, and in fact equals $A_x[\{c(x)\mid c\in B\}]$ which is an integral
   domain); the third (basis property) follows from $d(a)\in\{d(c)\mid c\in A[B]\}$ for every $a\in
   A$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring `t : SpringTriple X A Ax` (each `Ax x` an integral domain) and
a subset `B ⊆ ∀ x, FractionRing (Ax x)` of the ambient product of fields of
fractions, we say `B` **induces** an extension of `t` if the triple
`(X, {c(x) | c ∈ A[B]}_{x : X}, A[B])`
is a spring. By the source's equivalent characterization (which uses
SpringConditions), this is equivalent to: for every `c ∈ A[B]` the set
`d(c) := {x ∈ X | c x ≠ 0}` is open and compact in the original topology
on `X`. We adopt the latter (equivalent) form as the Lean definition. -/
def Induces {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (B : Set (∀ x, FractionRing (Ax x))) : Prop :=
  ∀ c : ∀ x, FractionRing (Ax x), c ∈ AdjoinSubring t B →
    IsOpen { x : X | c x ≠ 0 } ∧ IsCompact { x : X | c x ≠ 0 }


end

section
/- Natural language: Let $a,b \in \prod_x A_x^*$. For any $x \in X$, if $b(x) = 0$ then $(a/b)(x) =
   0$. (Where $a/b$ denotes the pointwise quotient $\mathrm{fun}\,x \mapsto a(x)/b(x)$ in $\prod_x
   A_x^*$, with the standard convention $r/0 = 0$ in a field.)
   By definition of the Pi-type division, $(a/b)(x) = a(x)/b(x)$. Substituting $b(x) = 0$ gives
   $a(x)/0 = 0$ by the Mathlib convention \texttt{div\_zero} for division rings/fields. (Automation
   hint: \texttt{simp [Pi.div\_apply, div\_zero]}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Pointwise quotient in `∀ x, FractionRing (Ax x)`: if `b x = 0` then
`(a / b) x = 0` (using the field convention `r / 0 = 0`). -/
lemma pointwiseQuotient_eq_zero_of_zeroLocus
    {X : Type*} {Ax : X → Type*}
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (a b : ∀ x, FractionRing (Ax x)) (x : X) (hb : b x = 0) :
    (a / b) x = 0 := by
  simp [Pi.div_apply, hb, div_zero]


end

section
/- Natural language: Let $a,b$ be elements of a spring's ambient product $\prod_x A_x^*$
   (equivalently, both viewed as elements of the product field) with $z(b) \subseteq z(a)$. Then $a
   = (a/b) \cdot b$ in $\prod_x A_x^*$, where $a/b$ denotes the pointwise quotient.
   It suffices to verify the equality componentwise: for each $x \in X$, $a(x) = (a(x)/b(x)) \cdot
   b(x)$. Case on $b(x)$:
   \begin{itemize}
   \item If $b(x) \neq 0$, then $(a(x)/b(x)) \cdot b(x) = a(x)$ by the field axiom
   \texttt{div\_mul\_cancel\_of\_imp} (in fact \texttt{div\_mul\_cancel$_0$} since $b(x) \neq 0$).
   \item If $b(x) = 0$, then $x \in z(b) \subseteq z(a)$, so $a(x) = 0$. Also $(a(x)/0) \cdot 0 = 0
   \cdot 0 = 0 = a(x)$ by the conventions $r/0 = 0$ and $0 \cdot 0 = 0$.
   \end{itemize}
   Tactic outline: \texttt{ext x; by\_cases hb : b x = 0; \textbackslash{}cdot simp [hb,
   h\_zb\_sub\_za hb]; \textbackslash{}cdot field\_simp [hb]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For elements `a, b : ∀ x, FractionRing (Ax x)` of the ambient product
field with `z(b) ⊆ z(a)` (i.e., `b x = 0 → a x = 0` pointwise), the
identity `a = (a / b) * b` holds in `∀ x, FractionRing (Ax x)`. -/
lemma pointwiseQuotient_mul_eq
    {X : Type*} {Ax : X → Type*}
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (a b : ∀ x, FractionRing (Ax x))
    (h_zb_sub_za : ∀ x : X, b x = 0 → a x = 0) :
    a = (a / b) * b := by
  funext x
  simp only [Pi.mul_apply, Pi.div_apply]
  by_cases hb : b x = 0
  · have ha : a x = 0 := h_zb_sub_za x hb
    simp [hb, ha]
  · rw [div_mul_cancel₀ _ hb]


end

section
/- Natural language: Let $(X,\{A_x\},A),v$ be an indexed spring. Let $a,b\in A$ with $z(b)\subseteq
   z(a)$. If $\{a/b\}$ induces a $v$-extension of $\mathbf{A}$, then for every $p=(y,x)\in\sigma(X)$
   with $a(y)\neq 0$:
   \begin{enumerate}
   \item $v_p(b)\geq v_p(a)$;
   \item if $v_p(b)=v_p(a)$, then $b(x)\neq 0$.
   \end{enumerate}
   Assume $\{a/b\}$ induces a $v$-extension. Fix $p=(y,x)\in\sigma(X)$ with $a(y)\neq 0$.

   **Step 1: $v_p(b)\geq v_p(a)$.** By the second axiom of an index (\autoref{def:Index}) applied to
   the extended index, $v_p(a/b)\leq 1$. By \autoref{aux:pointwiseQuotient_mul_eq}, the hypothesis
   $z(b)\subseteq z(a)$ gives the pointwise identity $a=(a/b)\cdot b$ in $\Pi_{x}A_x^*$.
   Multiplicativity of $v_p$ (axiom 2 of \autoref{def:MultiplicativeValuation}) then yields
   $$v_p(a)=v_p((a/b)\cdot b)=v_p(a/b)\cdot v_p(b)\leq 1\cdot v_p(b)=v_p(b).$$

   **Step 2: equality forces $b(x)\neq 0$.** Suppose $v_p(a)=v_p(b)$ and, for contradiction,
   $b(x)=0$. Then by \autoref{aux:pointwiseQuotient_eq_zero_of_zeroLocus}, $(a/b)(x)=0$. Hence
   $x\notin d(a/b)$, so by the equality clause of the second axiom of an index applied to $a/b\in
   C=A[\{a/b\}]$ at $p$, $v_p(a/b)<1$ strictly. (The hypothesis $a(y)\neq 0$ together with
   $a=(a/b)\cdot b$ and $b(y)\neq 0$ — which holds because $y\in d(a)\subseteq d(b)$ since
   $z(b)\subseteq z(a)$ — gives $(a/b)(y)\neq 0$, so the second axiom indeed applies at $p$.)
   Therefore $v_p(a)=v_p(a/b)\cdot v_p(b)<v_p(b)$, contradicting $v_p(a)=v_p(b)$.

   Tactic outline: \texttt{intro h\_induces p hp\_sigma ha\_y\_ne\_zero}; case-split using the
   second axiom of the index on $C$ to extract $v_p(a/b)\leq 1$; multiplicativity via
   \texttt{map\_mul v\_p}; rewrite $a=(a/b)\cdot b$ via \texttt{aux:pointwiseQuotient\_mul\_eq}. For
   Step 2, derive contradiction via \texttt{lt\_irrefl} from $v_p(a) < v_p(b)$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- **Forward direction of InduceExt.** Let `iA : IndexedSpring X A Ax` and `a, b : A`
with `z(b) ⊆ z(a)`. Set `aOverB := a / b` in the product field. Assume
`{aOverB}` induces a v-extension of `iA`: (i) `Induces iA.toSpring {aOverB}`
and (ii) there is a v-extension spring `tB` with a single embedding family
`embB` carrying both the v-extension's axiom-2/axiom-3 data and the
realization `embB x (tB.incl b₀ x) = aOverB x` for some `b₀ ∈ B`. Then for
every `p = (y, x) ∈ σ(X)` with `iA.toSpring.incl a p.1 ≠ 0`:
(1) `v_p(a) ≤ v_p(b)`, and
(2) if `v_p(a) = v_p(b)` then `iA.toSpring.incl b p.2 ≠ 0`. -/
lemma induceExt_forward
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0)
    (h_induces :
      Induces iA.toSpring
        ({(fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
          (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))}
          : Set (∀ x, FractionRing (Ax x))))
    (h_vext :
      ∃ (B : Type*) (Bx : X → Type*)
        (_ : CommRing B) (_ : ∀ x, CommRing (Bx x)) (_ : ∀ x, IsDomain (Bx x))
        (tB : SpringTriple X B Bx)
        (_ : Extension iA.toSpring tB)
        (embB : ∀ x : X, Bx x →+* FractionRing (Ax x))
        (_ : ∀ x, Function.Injective (embB x))
        (_ : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b' : B),
              embB p.1 (tB.incl b' p.1) ≠ 0 →
              (iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1)) ≤ 1 ∧
              ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1)) = 1
                ↔ embB p.2 (tB.incl b' p.2) ≠ 0))
        (_ : ∀ b' : B, ∃ N : ℕ, 0 < N ∧
              ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
                embB p.1 (tB.incl b' p.1) ≠ 0 →
                (1/2 : NNRat) ^ N ≤
                  (iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1))),
        ∃ b₀ : B, ∀ x : X, embB x (tB.incl b₀ x) =
          ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
            (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))) x) :
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) ≤
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) ∧
      ((iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) =
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) →
      iA.toSpring.incl b p.2 ≠ 0) := by

  intro p hp ha_y
  -- Destructure the merged v-extension hypothesis. With the merged binder
  -- the SAME embB carries both axiom-2/3 and the b₀ realization.
  obtain ⟨B, Bx, instCR_B, instCR_Bx, instID_Bx, tB, h_ext, embB, h_inj, h_ax2, h_ax3,
    b₀, hb₀⟩ := h_vext
  -- Short names
  set aMap_a : ∀ x, FractionRing (Ax x) :=
    fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x) with haMap_a_def
  set aMap_b : ∀ x, FractionRing (Ax x) :=
    fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x) with haMap_b_def
  set vp := (iA.index.v p hp).toValuation with hvp_def
  -- aMap_a p.1 ≠ 0 from ha_y via algebraMap injectivity
  have h_aMap_a_y : aMap_a p.1 ≠ 0 := by
    show algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1) ≠ 0
    exact fun hzero => ha_y (IsFractionRing.injective (Ax p.1) (FractionRing (Ax p.1))
      (by simpa using hzero))
  -- incl b p.1 ≠ 0 from contrapositive of h_zb_sub_za
  have h_b_y : iA.toSpring.incl b p.1 ≠ 0 := fun hb => ha_y (h_zb_sub_za p.1 hb)
  have h_aMap_b_y : aMap_b p.1 ≠ 0 := by
    show algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1) ≠ 0
    exact fun hzero => h_b_y (IsFractionRing.injective (Ax p.1) (FractionRing (Ax p.1))
      (by simpa using hzero))
  -- (aMap_a / aMap_b) p.1 ≠ 0
  have h_aOverB_y : (aMap_a / aMap_b) p.1 ≠ 0 := by
    show aMap_a p.1 / aMap_b p.1 ≠ 0
    exact div_ne_zero h_aMap_a_y h_aMap_b_y
  -- Pointwise: z(aMap_b) ⊆ z(aMap_a) (lifted from z(b) ⊆ z(a))
  have h_lift_zb_za : ∀ x : X, aMap_b x = 0 → aMap_a x = 0 := by
    intro x hbx
    have hb : iA.toSpring.incl b x = 0 :=
      IsFractionRing.injective (Ax x) (FractionRing (Ax x))
        (by simpa [haMap_b_def] using hbx)
    have ha : iA.toSpring.incl a x = 0 := h_zb_sub_za x hb
    simp [haMap_a_def, ha]
  -- aMap_a = (aMap_a / aMap_b) * aMap_b
  have h_mul_eq : aMap_a = (aMap_a / aMap_b) * aMap_b :=
    pointwiseQuotient_mul_eq aMap_a aMap_b h_lift_zb_za
  have h_mul_eq_y : aMap_a p.1 = (aMap_a / aMap_b) p.1 * aMap_b p.1 := by
    have := congrFun h_mul_eq p.1
    simpa [Pi.mul_apply] using this
  -- hb₀ at y: embB p.1 (tB.incl b₀ p.1) = (aMap_a / aMap_b) p.1
  have hb₀_y : embB p.1 (tB.incl b₀ p.1) = (aMap_a / aMap_b) p.1 := hb₀ p.1
  -- embB p.1 (tB.incl b₀ p.1) ≠ 0
  have h_embB_y_ne : embB p.1 (tB.incl b₀ p.1) ≠ 0 := by
    rw [hb₀_y]
    exact h_aOverB_y
  -- V-extension axiom 2 applied to b₀: v_p(embB p.1 (tB.incl b₀ p.1)) ≤ 1
  -- and equality iff embB p.2 (tB.incl b₀ p.2) ≠ 0.
  have h_ax2_b₀ := h_ax2 p hp b₀ h_embB_y_ne
  obtain ⟨h_v_aOverB_le, h_v_aOverB_eq_iff⟩ := h_ax2_b₀
  -- Rewrite axiom 2 conclusion using hb₀_y
  have h_v_aOverB_le' : vp ((aMap_a / aMap_b) p.1) ≤ 1 := by
    rw [← hb₀_y]; exact h_v_aOverB_le
  -- Multiplicativity
  have h_v_mul : vp (aMap_a p.1) = vp ((aMap_a / aMap_b) p.1) * vp (aMap_b p.1) := by
    rw [h_mul_eq_y, Valuation.map_mul]
  -- v_p(aMap_b p.1) > 0 because aMap_b p.1 ≠ 0
  have h_v_b_pos : vp (aMap_b p.1) ≠ 0 := by
    intro hz
    exact h_aMap_b_y (((Valuation.zero_iff vp).mp hz))
  -- Step 1: v_p(a) ≤ v_p(b)
  have step1 : vp (aMap_a p.1) ≤ vp (aMap_b p.1) := by
    rw [h_v_mul]
    -- v_p((a/b) p.1) * v_p(b p.1) ≤ 1 * v_p(b p.1) = v_p(b p.1)
    calc vp ((aMap_a / aMap_b) p.1) * vp (aMap_b p.1)
        ≤ 1 * vp (aMap_b p.1) := by
          exact mul_le_mul_right' h_v_aOverB_le' _
      _ = vp (aMap_b p.1) := one_mul _
  refine ⟨step1, ?_⟩
  -- Step 2: equality forces incl b p.2 ≠ 0
  intro h_eq
  -- From h_eq: vp(a p.1) = vp(b p.1); from multiplicativity:
  -- vp((a/b) p.1) * vp(b p.1) = vp(b p.1), and vp(b p.1) ≠ 0, so vp((a/b) p.1) = 1.
  have h_v_aOverB_eq_one : vp ((aMap_a / aMap_b) p.1) = 1 := by
    have hprod : vp ((aMap_a / aMap_b) p.1) * vp (aMap_b p.1) = vp (aMap_b p.1) := by
      rw [← h_v_mul]; exact h_eq
    -- Rewrite RHS as 1 * vp(aMap_b p.1), then cancel
    have hprod' : vp ((aMap_a / aMap_b) p.1) * vp (aMap_b p.1)
        = 1 * vp (aMap_b p.1) := by rw [hprod, one_mul]
    exact mul_right_cancel₀ h_v_b_pos hprod'
  -- Apply axiom-2 equality-clause: embB p.2 (tB.incl b₀ p.2) ≠ 0
  have h_embB_x_ne : embB p.2 (tB.incl b₀ p.2) ≠ 0 := by
    rw [← hb₀_y] at h_v_aOverB_eq_one
    exact h_v_aOverB_eq_iff.mp h_v_aOverB_eq_one
  -- From hb₀ p.2: embB p.2 (tB.incl b₀ p.2) = (aMap_a / aMap_b) p.2 ≠ 0
  have h_aOverB_x_ne : (aMap_a / aMap_b) p.2 ≠ 0 := by
    rw [← hb₀ p.2]; exact h_embB_x_ne
  -- (aMap_a / aMap_b) p.2 ≠ 0 implies aMap_b p.2 ≠ 0 (since 0/0 = 0 convention)
  -- and aMap_b p.2 ≠ 0 implies iA.toSpring.incl b p.2 ≠ 0 via algebraMap injectivity.
  by_contra h_b_x_zero
  -- If incl b p.2 = 0, then aMap_b p.2 = 0
  have h_aMap_b_x : aMap_b p.2 = 0 := by
    show algebraMap (Ax p.2) (FractionRing (Ax p.2)) (iA.toSpring.incl b p.2) = 0
    rw [h_b_x_zero, map_zero]
  -- Then (aMap_a / aMap_b) p.2 = 0 via the zero-locus lemma
  have h_aOverB_x_zero : (aMap_a / aMap_b) p.2 = 0 :=
    pointwiseQuotient_eq_zero_of_zeroLocus aMap_a aMap_b p.2 h_aMap_b_x
  exact h_aOverB_x_ne h_aOverB_x_zero


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a spring (\autoref{aux:SpringTriple}) and let $w \in
   \prod_x A_x^*$. Every $r \in A[\{w\}]$ (the subring generated by $A \cup \{w\}$,
   \autoref{def:AdjoinSubring}) can be written as a finite sum $r = \sum_{i=0}^{n} a_i \cdot w^i$
   for some $n \in \mathbb{N}$ and $a_0,\ldots,a_n \in A$.
   Apply Mathlib's characterization of the subring generated by adjoining a single element to a
   commutative subring: \texttt{Algebra.adjoin\_singleton\_eq\_range\_aeval} or its
   \texttt{Subring}-flavored variant. Concretely, $A[\{w\}]$ equals the image of $A[X]$ (the
   univariate polynomial ring over $A$) under the evaluation map $X \mapsto w$, so every element is
   the evaluation of some polynomial $p \in A[X]$, which has the form $\sum a_i X^i$. Tactic
   outline: use \texttt{Subring.mem\_closure\_iff} or \texttt{Algebra.adjoin.range\_aeval}; for an
   inductive route, use induction on the closure (\texttt{Subring.closure\_induction}) with the four
   cases generators/one/add/mul, maintaining the polynomial-form invariant. (Library hints:
   \texttt{Subring.closure}, \texttt{Polynomial.aeval},
   \texttt{Algebra.adjoin\_singleton\_eq\_range\_aeval}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring `t : SpringTriple X A Ax` and `w : ∀ x, FractionRing (Ax x)`,
every element of `A[{w}] = AdjoinSubring t {w}` can be written as a finite
sum `∑ i ∈ Finset.range (n+1), (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a i) x)) * w^i`
for some `n : ℕ` and `a : ℕ → A`. -/
lemma adjoinSubring_polynomial_form
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (w : ∀ x, FractionRing (Ax x))
    (r : ∀ x, FractionRing (Ax x)) (hr : r ∈ AdjoinSubring t {w}) :
    ∃ (n : ℕ) (a : ℕ → A),
      r = ∑ i ∈ Finset.range (n + 1),
        (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a i) x)) * w ^ i := by

  unfold AdjoinSubring at hr
  -- Predicate: r has polynomial form
  let P : (r : ∀ x, FractionRing (Ax x)) → Prop := fun r =>
    ∃ (n : ℕ) (a : ℕ → A),
      r = ∑ i ∈ Finset.range (n + 1),
        (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a i) x)) * w ^ i
  show P r
  refine Subring.closure_induction ?gen ?zero ?one ?add ?neg ?mul hr
  case gen =>
    rintro x (⟨a, rfl⟩ | hxw)
    · refine ⟨0, fun _ => a, ?_⟩
      simp
    · rw [Set.mem_singleton_iff] at hxw
      subst hxw
      refine ⟨1, fun i => if i = 0 then 0 else 1, ?_⟩
      simp [Finset.sum_range_succ, Finset.sum_range_zero, pow_zero, pow_one]
      ext y
      simp
  case zero =>
    refine ⟨0, fun _ => 0, ?_⟩
    simp
    rfl
  case one =>
    refine ⟨0, fun _ => 1, ?_⟩
    simp
    rfl
  case add =>
    rintro x y _ _ ⟨n₁, a₁, hxa⟩ ⟨n₂, a₂, hya⟩
    let m := max n₁ n₂
    refine ⟨m, fun i =>
      (if i ≤ n₁ then a₁ i else 0) + (if i ≤ n₂ then a₂ i else 0), ?_⟩
    subst hxa hya
    have hn₁_le_m : n₁ ≤ m := le_max_left _ _
    have hn₂_le_m : n₂ ≤ m := le_max_right _ _
    -- Pad sum 1: ∑ i ∈ range (n₁+1), f a₁ i * w^i = ∑ i ∈ range (m+1), f (if i ≤ n₁ then a₁ i else 0) * w^i
    have h₁ : ∑ i ∈ Finset.range (n₁ + 1),
        (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a₁ i) x)) * w ^ i =
      ∑ i ∈ Finset.range (m + 1),
        (fun x => algebraMap (Ax x) (FractionRing (Ax x))
          (t.incl (if i ≤ n₁ then a₁ i else 0) x)) * w ^ i := by
      rw [show ∑ i ∈ Finset.range (n₁ + 1),
            (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a₁ i) x)) * w ^ i
          = ∑ i ∈ Finset.range (n₁ + 1),
            (fun x => algebraMap (Ax x) (FractionRing (Ax x))
              (t.incl (if i ≤ n₁ then a₁ i else 0) x)) * w ^ i from ?_]
      · refine Finset.sum_subset
          (Finset.range_subset_range.mpr (Nat.succ_le_succ hn₁_le_m)) (fun i hi hi' => ?_)
        rw [Finset.mem_range] at hi hi'
        have hi_not_le : ¬ i ≤ n₁ := by omega
        simp [hi_not_le, map_zero]
        ext y
        simp
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        have : i ≤ n₁ := by omega
        simp [this]
    -- Pad sum 2 similarly
    have h₂ : ∑ i ∈ Finset.range (n₂ + 1),
        (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a₂ i) x)) * w ^ i =
      ∑ i ∈ Finset.range (m + 1),
        (fun x => algebraMap (Ax x) (FractionRing (Ax x))
          (t.incl (if i ≤ n₂ then a₂ i else 0) x)) * w ^ i := by
      rw [show ∑ i ∈ Finset.range (n₂ + 1),
            (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a₂ i) x)) * w ^ i
          = ∑ i ∈ Finset.range (n₂ + 1),
            (fun x => algebraMap (Ax x) (FractionRing (Ax x))
              (t.incl (if i ≤ n₂ then a₂ i else 0) x)) * w ^ i from ?_]
      · refine Finset.sum_subset
          (Finset.range_subset_range.mpr (Nat.succ_le_succ hn₂_le_m)) (fun i hi hi' => ?_)
        rw [Finset.mem_range] at hi hi'
        have hi_not_le : ¬ i ≤ n₂ := by omega
        simp [hi_not_le, map_zero]
        ext y
        simp
      · refine Finset.sum_congr rfl (fun i hi => ?_)
        rw [Finset.mem_range] at hi
        have : i ≤ n₂ := by omega
        simp [this]
    rw [h₁, h₂, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← add_mul]
    congr 1
    ext y
    simp [map_add]
  case neg =>
    rintro x _ ⟨n, a, hxa⟩
    refine ⟨n, fun i => -(a i), ?_⟩
    subst hxa
    rw [← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl (fun i _ => ?_)
    rw [← neg_mul, map_neg]
    congr 1
    ext y
    simp [map_neg]
  case mul =>
    rintro x y _ _ ⟨n₁, a₁, hxa⟩ ⟨n₂, a₂, hya⟩
    refine ⟨n₁ + n₂, fun k =>
      ∑ ij ∈ Finset.antidiagonal k,
        (if ij.1 ≤ n₁ then a₁ ij.1 else 0) * (if ij.2 ≤ n₂ then a₂ ij.2 else 0), ?_⟩
    subst hxa hya
    -- Abbreviate the "monomial" coefficient function (independent of first arg, kept for legibility)
    set f : A → (∀ x, FractionRing (Ax x)) := fun a =>
      fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl a x) with hf
    have hf_zero : f 0 = 0 := by simp [hf]; ext y; simp
    have hf_mul : ∀ a b, f (a * b) = f a * f b := by
      intro a b; simp [hf]; ext y; simp [map_mul]
    have hf_add : ∀ a b, f (a + b) = f a + f b := by
      intro a b; simp [hf]; ext y; simp [map_add]
    have hf_sum : ∀ (s : Finset (ℕ × ℕ)) (g : ℕ × ℕ → A), f (∑ ij ∈ s, g ij) = ∑ ij ∈ s, f (g ij) := by
      intro s g
      induction s using Finset.induction_on with
      | empty => simp [hf_zero]
      | @insert b s hbs ih =>
        rw [Finset.sum_insert hbs, Finset.sum_insert hbs, hf_add, ih]
    -- Rewrite LHS via sum_mul_sum
    rw [Finset.sum_mul_sum]
    -- Now both sides should be expressible as sums of (f _) * (f _) * w^(i+j) / w^k.
    -- We transform the LHS and RHS to a common form.
    -- LHS form: ∑ i ∈ range (n₁+1), ∑ j ∈ range (n₂+1), (f (a₁ i) * w^i) * (f (a₂ j) * w^j)
    -- RHS form: ∑ k ∈ range (n₁+n₂+1), (fun x => ... t.incl (∑ ij, ...) x) * w^k
    -- We'll transform RHS to: ∑ k, ∑ ij ∈ antidiag k, f(padded a₁ ij.1) * f(padded a₂ ij.2) * w^k
    -- and then reindex to match LHS.
    have rhs_eq : ∀ k : ℕ,
        (fun x => algebraMap (Ax x) (FractionRing (Ax x))
          (t.incl ((fun k' =>
            ∑ ij ∈ Finset.antidiagonal k',
              (if ij.1 ≤ n₁ then a₁ ij.1 else 0) *
                (if ij.2 ≤ n₂ then a₂ ij.2 else 0)) k) x)) * w ^ k =
        ∑ ij ∈ Finset.antidiagonal k,
          (f (if ij.1 ≤ n₁ then a₁ ij.1 else 0)
            * f (if ij.2 ≤ n₂ then a₂ ij.2 else 0)) * w ^ k := by
      intro k
      simp only
      -- Step A: the (fun x => ...) factor equals f (∑ ij, ...)
      have hA : (fun x => algebraMap (Ax x) (FractionRing (Ax x))
          (t.incl (∑ ij ∈ Finset.antidiagonal k,
            (if ij.1 ≤ n₁ then a₁ ij.1 else 0) *
              (if ij.2 ≤ n₂ then a₂ ij.2 else 0)) x))
          = f (∑ ij ∈ Finset.antidiagonal k,
              (if ij.1 ≤ n₁ then a₁ ij.1 else 0) *
                (if ij.2 ≤ n₂ then a₂ ij.2 else 0)) := by
        simp [hf]
      rw [hA, hf_sum]
      -- Goal: (∑ ij, f((if...) * (if...))) * w^k = ∑ ij, f(if...) * f(if...) * w^k
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl (fun ij _ => ?_)
      rw [hf_mul]
    rw [Finset.sum_congr (rfl : Finset.range (n₁ + n₂ + 1) = Finset.range (n₁ + n₂ + 1))
        (fun k _ => rhs_eq k)]
    -- Now we want:
    --   ∑ i ∈ range (n₁+1), ∑ j ∈ range (n₂+1),
    --     (fun x => alg(t.incl(a₁ i) x)) * w^i * ((fun x => alg(t.incl(a₂ j) x)) * w^j)
    -- = ∑ k ∈ range (n₁+n₂+1), ∑ ij ∈ antidiag k,
    --     f (padded a₁ ij.1) * f (padded a₂ ij.2) * w^k
    -- The LHS (fun x => alg(t.incl(a₁ i) x)) is defeq to f (a₁ i).
    -- Strategy: convert LHS to ∑ ij ∈ range(n₁+1) ×ˢ range(n₂+1), f(a₁ ij.1) * f(a₂ ij.2) * w^(ij.1+ij.2)
    -- Convert RHS to ∑ p ∈ (range(N+1)).sigma antidiag, d(p.2) * w^p.1 = d(p.2) * w^(p.2.1+p.2.2)
    -- Then use a bijection / sum_subset.
    -- Reorder LHS summand to f(a₁ i) * f(a₂ j) * w^(i+j)
    have lhs_summand : ∀ i j : ℕ,
        (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a₁ i) x)) * w ^ i *
          ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a₂ j) x)) * w ^ j)
        = f (a₁ i) * f (a₂ j) * w ^ (i + j) := by
      intro i j
      rw [show f (a₁ i) = (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a₁ i) x))
          from rfl]
      rw [show f (a₂ j) = (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (a₂ j) x))
          from rfl]
      rw [pow_add]
      ring
    rw [Finset.sum_congr rfl (fun i _ =>
        Finset.sum_congr rfl (fun j _ => lhs_summand i j))]
    -- LHS: ∑ i ∈ range(n₁+1), ∑ j ∈ range(n₂+1), f(a₁ i) * f(a₂ j) * w^(i+j)
    rw [← Finset.sum_product' (s := Finset.range (n₁ + 1)) (t := Finset.range (n₂ + 1))
        (f := fun i j => f (a₁ i) * f (a₂ j) * w ^ (i + j))]
    -- RHS: convert via sum_sigma
    rw [show ∑ k ∈ Finset.range (n₁ + n₂ + 1),
          ∑ ij ∈ Finset.antidiagonal k,
            f (if ij.1 ≤ n₁ then a₁ ij.1 else 0) * f (if ij.2 ≤ n₂ then a₂ ij.2 else 0) * w ^ k =
        ∑ p ∈ ((Finset.range (n₁ + n₂ + 1)).sigma (fun k => Finset.antidiagonal k)),
          f (if p.2.1 ≤ n₁ then a₁ p.2.1 else 0) * f (if p.2.2 ≤ n₂ then a₂ p.2.2 else 0) *
            w ^ p.1 from ?_]
    swap
    · rw [Finset.sum_sigma]
    -- Goal: ∑ ij ∈ range(n₁+1) ×ˢ range(n₂+1), f(a₁ ij.1) * f(a₂ ij.2) * w^(ij.1+ij.2)
    --     = ∑ p ∈ Sigma, f(padded a₁ p.2.1) * f(padded a₂ p.2.2) * w^p.1
    -- Reformulate LHS as a sum over Sigma using the image of (i,j) ↦ ⟨i+j, (i,j)⟩.
    -- The image is exactly { ⟨k, (i,j)⟩ : i ≤ n₁, j ≤ n₂, k = i+j }.
    -- This is a subset of Sigma; the complement has padded contribution = 0.
    -- First: rewrite LHS as a sum over Sigma via the bijection (i,j) ↔ ⟨i+j, (i,j)⟩
    -- where rectangle → image-in-Sigma.
    rw [show ∑ ij ∈ Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1),
            f (a₁ ij.1) * f (a₂ ij.2) * w ^ (ij.1 + ij.2)
          = ∑ p ∈ (Finset.range (n₁ + 1) ×ˢ Finset.range (n₂ + 1)).image
              (fun ij : ℕ × ℕ => (⟨ij.1 + ij.2, ij⟩ : Σ _ : ℕ, ℕ × ℕ)),
            f (if p.2.1 ≤ n₁ then a₁ p.2.1 else 0) * f (if p.2.2 ≤ n₂ then a₂ p.2.2 else 0) *
              w ^ p.1 from ?_]
    swap
    · rw [Finset.sum_image]
      · refine Finset.sum_congr rfl (fun ij hij => ?_)
        simp only [Finset.mem_product, Finset.mem_range] at hij
        have h1 : ij.1 ≤ n₁ := by omega
        have h2 : ij.2 ≤ n₂ := by omega
        simp [h1, h2]
      · intro a _ b _ h
        have : (⟨a.1 + a.2, a⟩ : Σ _ : ℕ, ℕ × ℕ).2 = (⟨b.1 + b.2, b⟩ : Σ _ : ℕ, ℕ × ℕ).2 :=
          congrArg Sigma.snd h
        exact this
    -- Now use sum_subset to show image ⊆ Sigma and complement contributes 0.
    refine (Finset.sum_subset ?image_subset ?complement_zero)
    · -- image ⊆ Sigma
      intro p hp
      simp only [Finset.mem_image] at hp
      obtain ⟨ij, hij, rfl⟩ := hp
      simp only [Finset.mem_product, Finset.mem_range] at hij
      rw [Finset.mem_sigma]
      refine ⟨?_, ?_⟩
      · rw [Finset.mem_range]; show ij.1 + ij.2 < n₁ + n₂ + 1; omega
      · rw [Finset.mem_antidiagonal]
    · -- complement contributes 0
      intro p hp hp_not
      simp only [Finset.mem_sigma, Finset.mem_range, Finset.mem_antidiagonal] at hp
      simp only [Finset.mem_image, Finset.mem_product, Finset.mem_range, not_exists] at hp_not
      -- p.2.1 + p.2.2 = p.1, p.1 < n₁+n₂+1.
      -- If both p.2.1 ≤ n₁ and p.2.2 ≤ n₂, then p.2 ∈ rectangle and image-of-p.2 = ⟨p.1, p.2⟩ = p,
      -- contradicting hp_not.
      have h_alt : ¬ (p.2.1 ≤ n₁ ∧ p.2.2 ≤ n₂) := by
        intro ⟨h1, h2⟩
        have hh1 : p.2.1 < n₁ + 1 := by omega
        have hh2 : p.2.2 < n₂ + 1 := by omega
        apply hp_not p.2
        refine ⟨⟨hh1, hh2⟩, ?_⟩
        rcases p with ⟨k, ij⟩
        obtain ⟨_, hsum⟩ := hp
        simp only at hsum
        subst hsum
        rfl
      -- So either p.2.1 > n₁ or p.2.2 > n₂; in either case the padded coefficient is 0.
      by_cases h1 : p.2.1 ≤ n₁
      · have h2 : ¬ p.2.2 ≤ n₂ := fun h => h_alt ⟨h1, h⟩
        simp [h2, hf_zero]
      · simp [h1, hf_zero]


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a spring and $a,b \in A$ with $z(b) \subseteq z(a)$. Let
   $r = \sum_{i=0}^n a_i (a/b)^i$ for some $a_0,\ldots,a_n \in A$, and set $c := b^n \cdot r =
   \sum_{i=0}^n a_i a^i b^{n-i} \in A$. Then
   $$d(r) = (d(a_0) \cap z(a)) \cup (d(c) \cap d(a)).$$
   Pointwise: fix $x \in X$ and case on $a(x)$.

   \textbf{Case $x \in z(a)$ (i.e.\ $a(x)=0$).} Then $(a/b)(x) = 0$:
   \begin{itemize}
   \item If $x \in z(b)$, then by \autoref{aux:pointwiseQuotient_eq_zero_of_zeroLocus} $(a/b)(x) =
   0$.
   \item If $x \in d(b)$, then $(a/b)(x) = a(x)/b(x) = 0/b(x) = 0$.
   \end{itemize}
   Hence $r(x) = \sum_i a_i(x) \cdot 0^i = a_0(x)$ (only the $i=0$ term survives). So $x \in d(r)
   \iff a_0(x) \neq 0 \iff x \in d(a_0) \cap z(a)$.

   \textbf{Case $x \in d(a)$ (i.e.\ $a(x) \neq 0$).} Since $z(b) \subseteq z(a)$, taking complements
   gives $d(a) \subseteq d(b)$, so $b(x) \neq 0$, hence $b^n(x) \neq 0$. Then $c(x) = b^n(x) \cdot
   r(x)$, and $b^n(x) \neq 0$ implies $c(x) \neq 0 \iff r(x) \neq 0$. So $x \in d(r) \iff x \in d(c)
   \iff x \in d(c) \cap d(a)$.

   In both cases, $x \in d(r) \iff x \in (d(a_0) \cap z(a)) \cup (d(c) \cap d(a))$.

   Tactic outline: \texttt{ext x; by\_cases ha : a x = 0; \textbackslash{}cdot ...;
   \textbackslash{}cdot ...}; use \texttt{aux:pointwiseQuotient\_eq\_zero\_of\_zeroLocus},
   \texttt{Finset.sum\_eq\_single 0}, \texttt{pow\_ne\_zero}, \texttt{mul\_ne\_zero\_iff}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Setup for the InduceExt proof: let `a, b ∈ A` with `z(b) ⊆ z(a)` (pointwise:
`t.incl b x = 0 → t.incl a x = 0`), let `coeff : ℕ → A` and `n : ℕ`, and define
`r := ∑ i ∈ range (n+1), (algebraMap (coeff i)) * (a/b)^i ∈ ∏ x, FractionRing (Ax x)`,
`c := ∑ i ∈ range (n+1), (coeff i) * a^i * b^(n-i) ∈ A`. Then
`d(r) = (d(coeff 0) ∩ z(a)) ∪ (d(c) ∩ d(a))` in `X`. -/
lemma induceExt_dOfR_eq
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, t.incl b x = 0 → t.incl a x = 0)
    (n : ℕ) (coeff : ℕ → A)
    (r : ∀ x, FractionRing (Ax x))
    (hr : r = ∑ i ∈ Finset.range (n + 1),
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (coeff i) x)) *
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl a x)) /
         (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl b x))) ^ i)
    (c : A)
    (hc : t.incl c = ∑ i ∈ Finset.range (n + 1),
      t.incl (coeff i) * t.incl a ^ i * t.incl b ^ (n - i)) :
    { x : X | r x ≠ 0 } =
      ({ x : X | t.incl (coeff 0) x ≠ 0 } ∩ { x : X | t.incl a x = 0 }) ∪
      ({ x : X | t.incl c x ≠ 0 } ∩ { x : X | t.incl a x ≠ 0 }) := by

  -- Abbreviations for clarity
  set φ : ∀ x : X, Ax x →+* FractionRing (Ax x) :=
    fun x => algebraMap (Ax x) (FractionRing (Ax x)) with hφ
  -- Pointwise formula for r at every point.
  have hrx : ∀ x : X, r x = ∑ i ∈ Finset.range (n + 1),
      φ x (t.incl (coeff i) x) * (φ x (t.incl a x) / φ x (t.incl b x)) ^ i := by
    intro x
    rw [hr]
    simp [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply, hφ]
  -- Injectivity of φ x.
  have hφ_inj : ∀ x : X, Function.Injective (φ x) := by
    intro x; exact IsFractionRing.injective (Ax x) (FractionRing (Ax x))
  -- φ x sends 0 to 0 / nonzero to nonzero.
  have hφ_eq_zero : ∀ x : X, ∀ y : Ax x, φ x y = 0 ↔ y = 0 := by
    intro x y
    constructor
    · intro h; exact hφ_inj x (h.trans (map_zero _).symm)
    · intro h; rw [h, map_zero]
  -- Now do the extensionality.
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]
  by_cases ha : t.incl a x = 0
  · -- Case: t.incl a x = 0.
    have hax_zero : φ x (t.incl a x) = 0 := by rw [ha, map_zero]
    -- The sum simplifies: only i = 0 contributes.
    have hrx_eq : r x = φ x (t.incl (coeff 0) x) := by
      rw [hrx x]
      have h_only_zero : ∀ i ∈ Finset.range (n + 1), i ≠ 0 →
          φ x (t.incl (coeff i) x) *
            (φ x (t.incl a x) / φ x (t.incl b x)) ^ i = 0 := by
        intro i _ hi
        rw [hax_zero, zero_div, zero_pow hi, mul_zero]
      rw [Finset.sum_eq_single 0 h_only_zero (by intro h; simp at h)]
      simp [hax_zero]
    constructor
    · -- r x ≠ 0 → (coeff 0 ≠ 0 ∧ a x = 0) ∨ (c x ≠ 0 ∧ a x ≠ 0)
      intro hr_ne
      left
      refine ⟨?_, ha⟩
      rw [hrx_eq] at hr_ne
      intro hc0
      apply hr_ne
      rw [hc0, map_zero]
    · -- Reverse direction.
      rintro (⟨hcoeff0, _⟩ | ⟨_, ha'⟩)
      · rw [hrx_eq]
        intro hcontra
        apply hcoeff0
        exact (hφ_eq_zero x _).mp hcontra
      · exact absurd ha ha'
  · -- Case: t.incl a x ≠ 0.
    -- Then t.incl b x ≠ 0 (contrapositive of h_zb_sub_za).
    have hb : t.incl b x ≠ 0 := fun hbz => ha (h_zb_sub_za x hbz)
    have hφb_ne : φ x (t.incl b x) ≠ 0 := fun h => hb ((hφ_eq_zero x _).mp h)
    have hφb_pow_ne : (φ x (t.incl b x)) ^ n ≠ 0 := pow_ne_zero n hφb_ne
    -- The key identity: r x * (φ x (t.incl b x))^n = φ x (t.incl c x).
    have hkey : r x * (φ x (t.incl b x)) ^ n = φ x (t.incl c x) := by
      rw [hrx x]
      rw [Finset.sum_mul]
      have hcx : t.incl c x = ∑ i ∈ Finset.range (n + 1),
          t.incl (coeff i) x * (t.incl a x) ^ i * (t.incl b x) ^ (n - i) := by
        rw [hc]
        simp [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
      rw [hcx, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
      rw [map_mul, map_mul, map_pow, map_pow]
      -- Goal: φ x (t.incl (coeff i) x) * (φ x (t.incl a x) / φ x (t.incl b x))^i *
      --        (φ x (t.incl b x))^n = φ x (t.incl (coeff i) x) *
      --        (φ x (t.incl a x))^i * (φ x (t.incl b x))^(n - i)
      rw [div_pow]
      have : (φ x (t.incl b x)) ^ n =
          (φ x (t.incl b x)) ^ i * (φ x (t.incl b x)) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      rw [this]
      field_simp
    -- Now: r x ≠ 0 ↔ φ x (t.incl c x) ≠ 0 ↔ t.incl c x ≠ 0.
    constructor
    · intro hr_ne
      right
      refine ⟨?_, ha⟩
      intro hcz
      apply hr_ne
      have : φ x (t.incl c x) = 0 := by rw [hcz, map_zero]
      rw [← hkey] at this
      exact (mul_eq_zero.mp this).resolve_right hφb_pow_ne
    · rintro (⟨_, ha'⟩ | ⟨hc_ne, _⟩)
      · exact absurd ha' ha
      · intro hr_zero
        apply hc_ne
        have : r x * (φ x (t.incl b x)) ^ n = 0 := by rw [hr_zero, zero_mul]
        rw [hkey] at this
        exact (hφ_eq_zero x _).mp this


end

section
/- Natural language: In the setting of \autoref{aux:induceExt_dOfR_eq}, $z(r) = (z(a_0) \cap z(a))
   \cup (z(c) \cap d(a))$.
   This is the negation of the decomposition in \autoref{aux:induceExt_dOfR_eq}, computed by the
   same pointwise case-split on $a(x)$.

   \textbf{Case $x \in z(a)$.} Then $r(x) = a_0(x)$ (see proof of \autoref{aux:induceExt_dOfR_eq}).
   So $x \in z(r) \iff a_0(x) = 0 \iff x \in z(a_0) \cap z(a)$.

   \textbf{Case $x \in d(a)$.} Then $b^n(x) \neq 0$ and $c(x) = b^n(x) r(x)$, so $r(x) = 0 \iff c(x)
   = 0$. Hence $x \in z(r) \iff x \in z(c) \cap d(a)$.

   Combine: $x \in z(r) \iff x \in (z(a_0) \cap z(a)) \cup (z(c) \cap d(a))$.

   Tactic outline: same as \autoref{aux:induceExt_dOfR_eq} but with $=0$ in place of $\neq 0$.
   Alternative: derive directly from \autoref{aux:induceExt_dOfR_eq} via \texttt{compl\_eq} on both
   sides (using $z(r) = d(r)^c$, $z(a_0) = d(a_0)^c$, etc.).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Companion of `induceExt_dOfR_eq`: in the same setup,
`z(r) = (z(coeff 0) ∩ z(a)) ∪ (z(c) ∩ d(a))`. -/
lemma induceExt_zOfR_eq_a
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, t.incl b x = 0 → t.incl a x = 0)
    (n : ℕ) (coeff : ℕ → A)
    (r : ∀ x, FractionRing (Ax x))
    (hr : r = ∑ i ∈ Finset.range (n + 1),
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (coeff i) x)) *
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl a x)) /
         (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl b x))) ^ i)
    (c : A)
    (hc : t.incl c = ∑ i ∈ Finset.range (n + 1),
      t.incl (coeff i) * t.incl a ^ i * t.incl b ^ (n - i)) :
    { x : X | r x = 0 } =
      ({ x : X | t.incl (coeff 0) x = 0 } ∩ { x : X | t.incl a x = 0 }) ∪
      ({ x : X | t.incl c x = 0 } ∩ { x : X | t.incl a x ≠ 0 }) := by

  -- Abbreviations for clarity
  set φ : ∀ x : X, Ax x →+* FractionRing (Ax x) :=
    fun x => algebraMap (Ax x) (FractionRing (Ax x)) with hφ
  -- Pointwise formula for r at every point.
  have hrx : ∀ x : X, r x = ∑ i ∈ Finset.range (n + 1),
      φ x (t.incl (coeff i) x) * (φ x (t.incl a x) / φ x (t.incl b x)) ^ i := by
    intro x
    rw [hr]
    simp [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply, hφ]
  -- Injectivity of φ x.
  have hφ_inj : ∀ x : X, Function.Injective (φ x) := by
    intro x; exact IsFractionRing.injective (Ax x) (FractionRing (Ax x))
  -- φ x sends 0 to 0 / nonzero to nonzero.
  have hφ_eq_zero : ∀ x : X, ∀ y : Ax x, φ x y = 0 ↔ y = 0 := by
    intro x y
    constructor
    · intro h; exact hφ_inj x (h.trans (map_zero _).symm)
    · intro h; rw [h, map_zero]
  -- Now do the extensionality.
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]
  by_cases ha : t.incl a x = 0
  · -- Case: t.incl a x = 0.
    have hax_zero : φ x (t.incl a x) = 0 := by rw [ha, map_zero]
    -- The sum simplifies: only i = 0 contributes.
    have hrx_eq : r x = φ x (t.incl (coeff 0) x) := by
      rw [hrx x]
      have h_only_zero : ∀ i ∈ Finset.range (n + 1), i ≠ 0 →
          φ x (t.incl (coeff i) x) *
            (φ x (t.incl a x) / φ x (t.incl b x)) ^ i = 0 := by
        intro i _ hi
        rw [hax_zero, zero_div, zero_pow hi, mul_zero]
      rw [Finset.sum_eq_single 0 h_only_zero (by intro h; simp at h)]
      simp [hax_zero]
    constructor
    · -- r x = 0 → (coeff 0 = 0 ∧ a x = 0) ∨ (c x = 0 ∧ a x ≠ 0)
      intro hr_zero
      left
      refine ⟨?_, ha⟩
      rw [hrx_eq] at hr_zero
      exact (hφ_eq_zero x _).mp hr_zero
    · -- Reverse direction.
      rintro (⟨hcoeff0, _⟩ | ⟨_, ha'⟩)
      · rw [hrx_eq, hcoeff0, map_zero]
      · exact absurd ha ha'
  · -- Case: t.incl a x ≠ 0.
    -- Then t.incl b x ≠ 0 (contrapositive of h_zb_sub_za).
    have hb : t.incl b x ≠ 0 := fun hbz => ha (h_zb_sub_za x hbz)
    have hφb_ne : φ x (t.incl b x) ≠ 0 := fun h => hb ((hφ_eq_zero x _).mp h)
    have hφb_pow_ne : (φ x (t.incl b x)) ^ n ≠ 0 := pow_ne_zero n hφb_ne
    -- The key identity: r x * (φ x (t.incl b x))^n = φ x (t.incl c x).
    have hkey : r x * (φ x (t.incl b x)) ^ n = φ x (t.incl c x) := by
      rw [hrx x]
      rw [Finset.sum_mul]
      have hcx : t.incl c x = ∑ i ∈ Finset.range (n + 1),
          t.incl (coeff i) x * (t.incl a x) ^ i * (t.incl b x) ^ (n - i) := by
        rw [hc]
        simp [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
      rw [hcx, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
      rw [map_mul, map_mul, map_pow, map_pow]
      rw [div_pow]
      have : (φ x (t.incl b x)) ^ n =
          (φ x (t.incl b x)) ^ i * (φ x (t.incl b x)) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      rw [this]
      field_simp
    -- Now: r x = 0 ↔ φ x (t.incl c x) = 0 ↔ t.incl c x = 0.
    constructor
    · intro hr_zero
      right
      refine ⟨?_, ha⟩
      have : r x * (φ x (t.incl b x)) ^ n = 0 := by rw [hr_zero, zero_mul]
      rw [hkey] at this
      exact (hφ_eq_zero x _).mp this
    · rintro (⟨_, ha'⟩ | ⟨hc_zero, _⟩)
      · exact absurd ha' ha
      · -- c x = 0, want r x = 0
        have hφc : φ x (t.incl c x) = 0 := by rw [hc_zero, map_zero]
        rw [← hkey] at hφc
        exact (mul_eq_zero.mp hφc).resolve_right hφb_pow_ne


end

section
/- Natural language: In the setting of \autoref{aux:induceExt_dOfR_eq}, $z(r) = (z(a_0) \cap z(b))
   \cup (z(c) \cap d(b))$.
   Pointwise case-split on $b(x)$.

   \textbf{Case $x \in z(b)$.} Then by $z(b) \subseteq z(a)$, $a(x) = 0$, so $(a/b)(x) = 0$
   (\autoref{aux:pointwiseQuotient_eq_zero_of_zeroLocus}). Hence $r(x) = a_0(x)$ and $c(x) = b^n(x)
   r(x) = 0 \cdot r(x) = 0$. So $x \in z(c)$ automatically; $x \in z(r) \iff a_0(x) = 0 \iff x \in
   z(a_0) \cap z(b)$.

   \textbf{Case $x \in d(b)$.} Then $b^n(x) \neq 0$ and $c(x) = b^n(x) r(x)$, so $r(x) = 0 \iff c(x)
   = 0$. Hence $x \in z(r) \iff x \in z(c) \cap d(b)$.

   Combine: $x \in z(r) \iff x \in (z(a_0) \cap z(b)) \cup (z(c) \cap d(b))$.

   Tactic outline: \texttt{ext x; by\_cases hb : b x = 0; \textbackslash{}cdot ...;
   \textbackslash{}cdot ...}; use \texttt{aux:pointwiseQuotient\_eq\_zero\_of\_zeroLocus}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Companion of `induceExt_dOfR_eq`: in the same setup,
`z(r) = (z(coeff 0) ∩ z(b)) ∪ (z(c) ∩ d(b))`. -/
lemma induceExt_zOfR_eq_b
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, t.incl b x = 0 → t.incl a x = 0)
    (n : ℕ) (coeff : ℕ → A)
    (r : ∀ x, FractionRing (Ax x))
    (hr : r = ∑ i ∈ Finset.range (n + 1),
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (coeff i) x)) *
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl a x)) /
         (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (t.incl b x))) ^ i)
    (c : A)
    (hc : t.incl c = ∑ i ∈ Finset.range (n + 1),
      t.incl (coeff i) * t.incl a ^ i * t.incl b ^ (n - i)) :
    { x : X | r x = 0 } =
      ({ x : X | t.incl (coeff 0) x = 0 } ∩ { x : X | t.incl b x = 0 }) ∪
      ({ x : X | t.incl c x = 0 } ∩ { x : X | t.incl b x ≠ 0 }) := by

  -- Abbreviations for clarity
  set φ : ∀ x : X, Ax x →+* FractionRing (Ax x) :=
    fun x => algebraMap (Ax x) (FractionRing (Ax x)) with hφ
  -- Pointwise formula for r at every point.
  have hrx : ∀ x : X, r x = ∑ i ∈ Finset.range (n + 1),
      φ x (t.incl (coeff i) x) * (φ x (t.incl a x) / φ x (t.incl b x)) ^ i := by
    intro x
    rw [hr]
    simp [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, Pi.div_apply, hφ]
  -- Injectivity of φ x.
  have hφ_inj : ∀ x : X, Function.Injective (φ x) := by
    intro x; exact IsFractionRing.injective (Ax x) (FractionRing (Ax x))
  -- φ x sends 0 to 0 / nonzero to nonzero.
  have hφ_eq_zero : ∀ x : X, ∀ y : Ax x, φ x y = 0 ↔ y = 0 := by
    intro x y
    constructor
    · intro h; exact hφ_inj x (h.trans (map_zero _).symm)
    · intro h; rw [h, map_zero]
  -- Now do the extensionality.
  ext x
  simp only [Set.mem_setOf_eq, Set.mem_union, Set.mem_inter_iff]
  by_cases hb : t.incl b x = 0
  · -- Case: t.incl b x = 0. Then also t.incl a x = 0.
    have ha : t.incl a x = 0 := h_zb_sub_za x hb
    have hax_zero : φ x (t.incl a x) = 0 := by rw [ha, map_zero]
    -- The sum simplifies: only i = 0 contributes.
    have hrx_eq : r x = φ x (t.incl (coeff 0) x) := by
      rw [hrx x]
      have h_only_zero : ∀ i ∈ Finset.range (n + 1), i ≠ 0 →
          φ x (t.incl (coeff i) x) *
            (φ x (t.incl a x) / φ x (t.incl b x)) ^ i = 0 := by
        intro i _ hi
        rw [hax_zero, zero_div, zero_pow hi, mul_zero]
      rw [Finset.sum_eq_single 0 h_only_zero (by intro h; simp at h)]
      simp [hax_zero]
    constructor
    · -- r x = 0 → (coeff 0 = 0 ∧ b x = 0) ∨ (c x = 0 ∧ b x ≠ 0)
      intro hr_zero
      left
      refine ⟨?_, hb⟩
      rw [hrx_eq] at hr_zero
      exact (hφ_eq_zero x _).mp hr_zero
    · -- Reverse direction.
      rintro (⟨hcoeff0, _⟩ | ⟨_, hb'⟩)
      · rw [hrx_eq, hcoeff0, map_zero]
      · exact absurd hb hb'
  · -- Case: t.incl b x ≠ 0.
    have hφb_ne : φ x (t.incl b x) ≠ 0 := fun h => hb ((hφ_eq_zero x _).mp h)
    have hφb_pow_ne : (φ x (t.incl b x)) ^ n ≠ 0 := pow_ne_zero n hφb_ne
    -- The key identity: r x * (φ x (t.incl b x))^n = φ x (t.incl c x).
    have hkey : r x * (φ x (t.incl b x)) ^ n = φ x (t.incl c x) := by
      rw [hrx x]
      rw [Finset.sum_mul]
      have hcx : t.incl c x = ∑ i ∈ Finset.range (n + 1),
          t.incl (coeff i) x * (t.incl a x) ^ i * (t.incl b x) ^ (n - i) := by
        rw [hc]
        simp [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply]
      rw [hcx, map_sum]
      apply Finset.sum_congr rfl
      intro i hi
      simp only [Finset.mem_range] at hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp hi
      rw [map_mul, map_mul, map_pow, map_pow]
      rw [div_pow]
      have : (φ x (t.incl b x)) ^ n =
          (φ x (t.incl b x)) ^ i * (φ x (t.incl b x)) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      rw [this]
      field_simp
    -- Now: r x = 0 ↔ φ x (t.incl c x) = 0 ↔ t.incl c x = 0.
    constructor
    · intro hr_zero
      right
      refine ⟨?_, hb⟩
      have : r x * (φ x (t.incl b x)) ^ n = 0 := by rw [hr_zero, zero_mul]
      rw [hkey] at this
      exact (hφ_eq_zero x _).mp this
    · rintro (⟨_, hb'⟩ | ⟨hc_zero, _⟩)
      · exact absurd hb' hb
      · -- c x = 0, want r x = 0
        have hφc : φ x (t.incl c x) = 0 := by rw [hc_zero, map_zero]
        rw [← hkey] at hφc
        exact (mul_eq_zero.mp hφc).resolve_right hφb_pow_ne


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a spring. For every $a \in A$, the set $d(a) = \{x \in X
   \mid a(x) \neq 0\}$ is closed in the patch topology on $X$.
   By the second SpringCondition, $d(a)$ is open and compact in $X$'s original topology. By the
   construction of the patch topology (\autoref{aux:patchTopology}: smallest topology making every
   compact-open set and its complement open), $d(a)$ is open in the patch topology AND its
   complement $z(a)$ is open in the patch topology. Hence $d(a)$ is clopen in the patch topology, in
   particular closed. (Automation hint: this is direct from the patch subbasis; cf.\ SectionOne's
   \texttt{aux:isOpen\_patchTopology\_of\_isCompact\_isOpen} applied to both $d(a)$ and its
   complement.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring `t : SpringTriple X A Ax`, the set `d(a) = {x | t.incl a x ≠ 0}`
is closed in the patch topology on `X`, for every `a : A`. -/
lemma patchTopology_dOfA_isClosed
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (a : A) :
    @IsClosed X (patchTopology X) { x : X | t.incl a x ≠ 0 } := by
  obtain ⟨hOpen, hCompact⟩ := t.d_isOpen_isCompact a
  exact @IsClosed.mk X (patchTopology X) _
    (isOpen_patchTopology_of_compl_isCompact_isOpen hOpen hCompact)


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a spring. For every $a \in A$, the set $z(a) = \{x \in X
   \mid a(x) = 0\}$ is closed in the patch topology on $X$.
   By \autoref{aux:patchTopology_dOfA_isClosed}, $d(a)$ is patch-closed. Hence $z(a) = d(a)^c$ is
   patch-open. But $d(a)$ is also patch-open (compact-open in original $\Rightarrow$ patch-open by
   SectionOne's \texttt{aux:isOpen\_patchTopology\_of\_isCompact\_isOpen}), so $z(a) = d(a)^c$ is
   also patch-closed.

   Equivalently: $z(a)$ is the complement of $d(a)$, which is compact and open in the original
   topology; by the patch-subbasis construction, the complement of a compact-open set is patch-open,
   and the set itself is also patch-open, so both are patch-clopen. (Automation hint: \texttt{exact
   (aux:patchTopology\_dOfA\_isClosed a).isOpen\_compl.isClosed\_compl} or directly via SectionOne
   aux items.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring `t : SpringTriple X A Ax`, the set `z(a) = {x | t.incl a x = 0}`
is closed in the patch topology on `X`, for every `a : A`. -/
lemma patchTopology_zOfA_isClosed
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (a : A) :
    @IsClosed X (patchTopology X) { x : X | t.incl a x = 0 } := by
  obtain ⟨hOpen, hCompact⟩ := t.d_isOpen_isCompact a
  -- z(a)ᶜ = d(a), and d(a) is patch-open since it is compact-open in original.
  have hCompl :
      ({ x : X | t.incl a x = 0 })ᶜ = { x : X | t.incl a x ≠ 0 } := by
    ext x; simp [Set.mem_compl_iff, Set.mem_setOf_eq]
  refine @IsClosed.mk X (patchTopology X) _ ?_
  rw [hCompl]
  exact isOpen_patchTopology_of_isCompact_isOpen hOpen hCompact


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\ X\ A\ A_x$ and $a \in A$, the
   set $z(a) = \{x \mid t.\mathrm{incl}\ a\ x = 0\}$ is closed in the original topology on $X$.
   $z(a) = d(a)^c$ and $d(a)$ is open in the original topology by SpringConditions axiom 2
   (\texttt{SpringTriple.d\_isOpen\_isCompact}). The complement of an open set is closed.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring triple `t : SpringTriple X A Ax`, the set
`z(a) = {x | t.incl a x = 0}` is closed in the original topology on `X`. -/
lemma deep_induceExt_zOfR_specClosed_zOfA_isClosed
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (a : A) :
    IsClosed { x : X | t.incl a x = 0 } := by

  -- z(a) is the complement of d(a), which is open in the original topology.
  have hOpen : IsOpen { x : X | t.incl a x ≠ 0 } := (t.d_isOpen_isCompact a).1
  have hCompl :
      ({ x : X | t.incl a x = 0 }) = { x : X | t.incl a x ≠ 0 }ᶜ := by
    ext x; simp [Set.mem_compl_iff, Set.mem_setOf_eq]
  rw [hCompl]
  exact hOpen.isClosed_compl


end

section
/- Natural language: Let $(X,\{A_x\},A),v$ be an indexed spring and $a,b \in A$ with $z(b) \subseteq
   z(a)$, satisfying for every $p=(y,x) \in \sigma(X)$ with $a(y) \neq 0$:
   \begin{enumerate}
   \item $v_p(b) \geq v_p(a)$;
   \item if $v_p(b) = v_p(a)$ then $b(x) \neq 0$.
   \end{enumerate}
   Let $r = \sum_{i=0}^n a_i (a/b)^i$ for $a_0,\ldots,a_n \in A$, and $c = b^n r \in A$. Then $z(r)$
   is closed under specialisation in the original topology on $X$: for any $y,x \in X$ with $y \in
   z(r)$ and $y \rightsquigarrow x$ (i.e.\ $x \in \overline{\{y\}}$), we have $x \in z(r)$.
   Fix $y, x$ with $y \in z(r)$ and $y \rightsquigarrow x$. By \autoref{aux:induceExt_zOfR_eq_a}, $y
   \in (z(a_0) \cap z(a)) \cup (z(c) \cap d(a))$.

   \textbf{Case A: $y \in z(a_0) \cap z(a)$.} Each of $z(a_0)$ and $z(a)$ is closed in the original
   topology (as the complement of the open set $d(\cdot)$ by SpringConditions axiom 2). Since $y
   \rightsquigarrow x$ and $z(a_0) \cap z(a)$ is closed, $x \in z(a_0) \cap z(a) \subseteq z(r)$ by
   \autoref{aux:induceExt_zOfR_eq_a} (taking the first branch).

   \textbf{Case B: $y \in z(c) \cap d(a)$.} If $x \in d(b)$ then $\overline{\{y\}} \cap d(b)$ — but
   $z(c)$ is closed in the original topology, so $x \in \overline{\{y\}} \subseteq z(c)$, giving $x
   \in z(c) \cap d(b) \subseteq z(r)$ by \autoref{aux:induceExt_zOfR_eq_b}.

   So we may assume $x \in z(b)$. Since $z(b) \subseteq z(a)$, also $x \in z(a)$. Set $p := (y,x)
   \in \sigma(X)$ (by definition of $\sigma$, since $y \rightsquigarrow x$). The hypothesis $y \in
   d(a)$ means $a(y) \neq 0$, so the two assumed conditions apply at $p$. Combining (1) $v_p(b) \geq
   v_p(a)$ and (2): condition (2) read contrapositively says "if $b(x) = 0$ then $v_p(b) \neq
   v_p(a)$, so strict inequality". Since $x \in z(b)$ we have $b(x) = 0$, hence $v_p(b) > v_p(a)$
   strictly.

   We now show $x \in z(a_0)$, which (combined with $x \in z(b)$) places $x \in z(a_0) \cap z(b)
   \subseteq z(r)$ by \autoref{aux:induceExt_zOfR_eq_b}.

   \textbf{Step B.1: $v_p(\sum_{i=1}^n a_i a^i b^{n-i}) < v_p(b)^n$.} For each $i \in
   \{1,\ldots,n\}$, applying axiom 2 of the index to $a_i \in A$ with the case $a_i(y) \neq 0$ (the
   only case where the term contributes) gives $v_p(a_i) \leq 1$. Also $v_p(b) > 0$ because $b(y)
   \neq 0$ (since $y \in d(a) \subseteq d(b)$ as $z(b) \subseteq z(a)$). Hence multiplicativity
   (\autoref{def:MultiplicativeValuation} axiom 2):
   $$v_p(a_i a^i b^{n-i}) = v_p(a_i) \cdot v_p(a)^i \cdot v_p(b)^{n-i} \leq v_p(a)^i \cdot
   v_p(b)^{n-i} < v_p(b)^n,$$
   where the strict final inequality uses $v_p(a) < v_p(b)$ and $i \geq 1$ (so at least one $v_p(b)$
   has been replaced by the strictly smaller $v_p(a)$, with the remaining factors $\leq v_p(b)$).
   The ultrametric (\autoref{def:MultiplicativeValuation} axiom 3) on the sum gives
   $v_p(\sum_{i=1}^n a_i a^i b^{n-i}) \leq \max_i v_p(\ldots) < v_p(b)^n$.

   \textbf{Step B.2: $v_p(a_0) < 1$.} Since $y \in z(r)$ implies $c(y) = b^n(y) r(y) = 0$ (as $r(y)
   = 0$), and $c = a_0 b^n + \sum_{i=1}^n a_i a^i b^{n-i}$, we get $a_0(y) b^n(y) = -\sum_{i=1}^n
   a_i(y) a^i(y) b^{n-i}(y)$. By multiplicativity (axiom 2) and $v_p(-1) = 1$,
   $$v_p(a_0 b^n) = v_p\left(\sum_{i=1}^n a_i a^i b^{n-i}\right) < v_p(b)^n,$$
   i.e.\ $v_p(a_0) \cdot v_p(b)^n < v_p(b)^n$. Dividing by $v_p(b)^n > 0$ gives $v_p(a_0) < 1$.

   \textbf{Step B.3: $x \in z(a_0)$.} Case on $y$:
   \begin{itemize}
   \item If $y \in z(a_0)$: then $x \in \overline{\{y\}} \subseteq z(a_0)$ (closed in original
   topology).
   \item If $y \notin z(a_0)$ (i.e.\ $a_0(y) \neq 0$): axiom 2 of the index applied to $a_0$ at $p$
   gives $v_p(a_0) \leq 1$, with equality iff $x \in d(a_0)$. Since $v_p(a_0) < 1$ strictly, the
   equality case fails, so $x \notin d(a_0)$, i.e.\ $x \in z(a_0)$.
   \end{itemize}

   Therefore $x \in z(a_0) \cap z(b) \subseteq z(r)$ by \autoref{aux:induceExt_zOfR_eq_b}.

   Tactic outline: \texttt{rcases (aux:induceExt\_zOfR\_eq\_a).mp hy with hCaseA | hCaseB}; for Case
   A use \texttt{IsClosed.mem\_of\_specializes}; for Case B further \texttt{by\_cases hxb : x $\in$
   z(b)} and use \texttt{aux:Specializes} together with the two index axioms to derive $v_p(a_0) <
   1$ via a careful ultrametric calculation.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- In the setting of `induceExt_dOfR_eq` and assuming the two `InduceExt`
hypotheses on `(a, b)` (condition (1): `v_p(b) ≥ v_p(a)` for `p = (y, x) ∈ σ(X)`
with `a(y) ≠ 0`; condition (2): if `v_p(b) = v_p(a)` then `b(x) ≠ 0`), the set
`z(r)` is closed under specialisation in the original topology: for any
`y, x : X` with `y ∈ z(r)` and `y ⤳ x`, also `x ∈ z(r)`. -/
lemma induceExt_zOfR_specClosed
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0)
    (h_cond1 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) ≤
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)))
    (h_cond2 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) =
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) →
      iA.toSpring.incl b p.2 ≠ 0)
    (n : ℕ) (coeff : ℕ → A)
    (r : ∀ x, FractionRing (Ax x))
    (hr : r = ∑ i ∈ Finset.range (n + 1),
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl (coeff i) x)) *
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
         (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))) ^ i)
    (c : A)
    (hc : iA.toSpring.incl c = ∑ i ∈ Finset.range (n + 1),
      iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i)) :
    ∀ y x : X, r y = 0 → y ⤳ x → r x = 0 := by

  -- Strategy: use induceExt_zOfR_eq_a to start. Cases on which branch y lies in.
  -- Case A: y ∈ z(coeff 0) ∩ z(a). Intersection is original-closed; x lies in it
  --         by Specializes.mem_closed; then x ∈ z(r) via the same equation.
  -- Case B: y ∈ z(c) ∩ d(a). z(c) is original-closed so x ∈ z(c). Sub-case on b x:
  --   B.i  (b x ≠ 0):  use induceExt_zOfR_eq_b to conclude x ∈ z(c) ∩ d(b) ⊆ z(r).
  --   B.ii (b x = 0):  use a valuation argument with h_cond1/h_cond2 to derive
  --                    x ∈ z(coeff 0), then conclude via induceExt_zOfR_eq_b.
  intro y x hry hyx
  -- Abbreviations
  set t : SpringTriple X A Ax := iA.toSpring with ht
  -- z(a'), z(coeff 0), z(c), z(b) are all original-closed.
  have hz_a_closed : IsClosed { x : X | t.incl a x = 0 } :=
    deep_induceExt_zOfR_specClosed_zOfA_isClosed t a
  have hz_b_closed : IsClosed { x : X | t.incl b x = 0 } :=
    deep_induceExt_zOfR_specClosed_zOfA_isClosed t b
  have hz_c_closed : IsClosed { x : X | t.incl c x = 0 } :=
    deep_induceExt_zOfR_specClosed_zOfA_isClosed t c
  have hz_coeff0_closed : IsClosed { x : X | t.incl (coeff 0) x = 0 } :=
    deep_induceExt_zOfR_specClosed_zOfA_isClosed t (coeff 0)
  -- Apply induceExt_zOfR_eq_a to characterize y ∈ z(r).
  have h_eq_a :
      { x : X | r x = 0 } =
        ({ x : X | t.incl (coeff 0) x = 0 } ∩ { x : X | t.incl a x = 0 }) ∪
        ({ x : X | t.incl c x = 0 } ∩ { x : X | t.incl a x ≠ 0 }) :=
    induceExt_zOfR_eq_a t a b h_zb_sub_za n coeff r hr c hc
  have h_eq_b :
      { x : X | r x = 0 } =
        ({ x : X | t.incl (coeff 0) x = 0 } ∩ { x : X | t.incl b x = 0 }) ∪
        ({ x : X | t.incl c x = 0 } ∩ { x : X | t.incl b x ≠ 0 }) :=
    induceExt_zOfR_eq_b t a b h_zb_sub_za n coeff r hr c hc
  -- We want to show x ∈ z(r). Convert via h_eq_a or h_eq_b.
  have hy_mem : y ∈ { x : X | r x = 0 } := hry
  rw [h_eq_a] at hy_mem
  -- Split on the two branches.
  rcases hy_mem with ⟨hy_coeff0, hy_a⟩ | ⟨hy_c, hy_da⟩
  · -- Case A: y ∈ z(coeff 0) ∩ z(a). Both closed → x in both.
    have hx_coeff0 : x ∈ { x : X | t.incl (coeff 0) x = 0 } :=
      hyx.mem_closed hz_coeff0_closed hy_coeff0
    have hx_a : x ∈ { x : X | t.incl a x = 0 } :=
      hyx.mem_closed hz_a_closed hy_a
    -- Conclude x ∈ z(r) using h_eq_a.
    show r x = 0
    have : x ∈ { x : X | r x = 0 } := by
      rw [h_eq_a]; left; exact ⟨hx_coeff0, hx_a⟩
    exact this
  · -- Case B: y ∈ z(c) ∩ d(a). z(c) closed → x ∈ z(c).
    have hx_c : x ∈ { x : X | t.incl c x = 0 } :=
      hyx.mem_closed hz_c_closed hy_c
    -- Sub-case on b x.
    by_cases hxb : t.incl b x = 0
    · -- Sub-case B.ii: x ∈ z(b). Need x ∈ z(coeff 0).
      -- This is the hard case requiring h_cond1 and h_cond2.
      have hxa : t.incl a x = 0 := h_zb_sub_za x hxb
      -- Set up p = (y, x), σ(X) membership.
      have hp : (y, x) ∈ SigmaSpec X := hyx
      -- We have y ∈ d(a), i.e. a(y) ≠ 0.
      have hay : t.incl a y ≠ 0 := hy_da
      -- Since z(b) ⊆ z(a) (contrapositive: d(a) ⊆ d(b)), b(y) ≠ 0.
      have hby : t.incl b y ≠ 0 := by
        intro hbz; exact hay (h_zb_sub_za y hbz)
      -- Apply h_cond1 at p: v_p(a) ≤ v_p(b).
      have h1 := h_cond1 (y, x) hp hay
      -- Apply h_cond2 at p: if v_p(a) = v_p(b), then b(x) ≠ 0. Contrapositive:
      -- b(x) = 0 → v_p(a) ≠ v_p(b). Combined with v_p(a) ≤ v_p(b), strict.
      have h2_ne : (iA.index.v (y, x) hp).toValuation
          (algebraMap (Ax y) (FractionRing (Ax y)) (t.incl a y)) ≠
          (iA.index.v (y, x) hp).toValuation
          (algebraMap (Ax y) (FractionRing (Ax y)) (t.incl b y)) := by
        intro heq
        exact (h_cond2 (y, x) hp hay heq) hxb
      have h_strict : (iA.index.v (y, x) hp).toValuation
          (algebraMap (Ax y) (FractionRing (Ax y)) (t.incl a y)) <
          (iA.index.v (y, x) hp).toValuation
          (algebraMap (Ax y) (FractionRing (Ax y)) (t.incl b y)) :=
        lt_of_le_of_ne h1 h2_ne
      -- Now derive v_p(coeff 0) < 1 from c(y) = 0, leading to x ∈ z(coeff 0).
      -- This is the valuation argument (Steps B.1, B.2, B.3 of proof_text).
      -- Abbreviations.
      set V : Valuation (FractionRing (Ax y)) NNRat := (iA.index.v (y, x) hp).toValuation
        with hV_def
      set φ : Ax y →+* FractionRing (Ax y) := algebraMap (Ax y) (FractionRing (Ax y))
        with hφ_def
      -- c(y) = 0.
      have hcy : t.incl c y = 0 := hy_c
      -- Expand using hc.
      have hcy_expand : (0 : Ax y) =
          ∑ i ∈ Finset.range (n + 1),
            t.incl (coeff i) y * t.incl a y ^ i * t.incl b y ^ (n - i) := by
        have := congrArg (fun f => f y) hc
        simp [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply] at this
        rw [← this, hcy]
      -- Split sum at i = 0.
      have hcy_split :
          t.incl (coeff 0) y * t.incl b y ^ n =
          -∑ i ∈ Finset.range n,
            t.incl (coeff (i + 1)) y * t.incl a y ^ (i + 1) * t.incl b y ^ (n - (i + 1)) := by
        have hsplit : (0 : Ax y) =
            (∑ i ∈ Finset.range n,
              t.incl (coeff (i + 1)) y * t.incl a y ^ (i + 1) *
                t.incl b y ^ (n - (i + 1))) +
            t.incl (coeff 0) y * t.incl a y ^ 0 * t.incl b y ^ (n - 0) := by
          rw [hcy_expand, Finset.sum_range_succ' _ n]
        simp only [pow_zero, mul_one, Nat.sub_zero] at hsplit
        linear_combination -hsplit
      -- Now derive coeff 0 x = 0. Case on coeff 0 y.
      have hx_coeff0 : t.incl (coeff 0) x = 0 := by
        by_cases hcoeff0_y : t.incl (coeff 0) y = 0
        · -- y ∈ z(coeff 0). By spec-closure, x ∈ z(coeff 0).
          exact hyx.mem_closed hz_coeff0_closed hcoeff0_y
        · -- t.incl (coeff 0) y ≠ 0. Use valuation argument.
          -- Apply axiom2 to coeff 0: V(φ coeff(0)y) ≤ 1, with = iff coeff(0)x ≠ 0.
          have hax2_c0 := iA.index.axiom2 (y, x) hp (coeff 0) hcoeff0_y
          -- Useful facts: V (φ b y) > 0, V (φ coeff 0 y) > 0 (since b y ≠ 0, coeff 0 y ≠ 0).
          have hφ_inj : Function.Injective φ :=
            IsFractionRing.injective (Ax y) (FractionRing (Ax y))
          have hφby_ne : φ (t.incl b y) ≠ 0 := fun h => hby (hφ_inj (by rw [h, map_zero]))
          have hφc0y_ne : φ (t.incl (coeff 0) y) ≠ 0 :=
            fun h => hcoeff0_y (hφ_inj (by rw [h, map_zero]))
          have hVby_pos : 0 < V (φ (t.incl b y)) :=
            pos_iff_ne_zero.mpr ((V.ne_zero_iff).mpr hφby_ne)
          have hVby_pow_pos : 0 < V (φ (t.incl b y)) ^ n := pow_pos hVby_pos n
          -- Set the bound g := V(φ a y) * V(φ b y)^(n-1) when n ≥ 1, else 0.
          -- For each term in range n: V(φ term_i) ≤ V(φ a y) * V(φ b y)^(n-1).
          -- And V(φ a y) * V(φ b y)^(n-1) < V(φ b y)^n  (since V_a < V_b, n ≥ 1).
          have hV_c0_lt : V (φ (t.incl (coeff 0) y)) < 1 := by
            -- Step 1: V(φ (coeff 0 y * b y^n)) < V(φ b y)^n.
            -- LHS = V(φ S) where S = ∑ i, coeff(i+1) y * a(y)^(i+1) * b(y)^(n-i-1).
            -- RHS: bound each term by g := V_a * V_b^(n-1).
            -- Case on n.
            rcases Nat.eq_zero_or_pos n with hn0 | hn_pos
            · -- n = 0. Then sum is empty, hcy_split gives coeff(0) y * 1 = 0, contradiction.
              subst hn0
              simp at hcy_split
              exact absurd hcy_split hcoeff0_y
            -- n ≥ 1.
            -- Bound: g := V(φ a y) * V(φ b y)^(n-1).
            set g : NNRat := V (φ (t.incl a y)) * V (φ (t.incl b y)) ^ (n - 1) with hg_def
            -- For each i in range n: V(φ term_i) ≤ g.
            have hterm_bound : ∀ i ∈ Finset.range n,
                V (φ (t.incl (coeff (i + 1)) y * t.incl a y ^ (i + 1) *
                  t.incl b y ^ (n - (i + 1)))) ≤ g := by
              intro i hi
              simp only [Finset.mem_range] at hi
              -- Case on whether coeff(i+1) y = 0.
              by_cases hci_z : t.incl (coeff (i + 1)) y = 0
              · -- Term is 0.
                simp [hci_z]
              · -- coeff(i+1) y ≠ 0. Apply axiom2 to get V(φ coeff(i+1) y) ≤ 1.
                have hax2 := iA.index.axiom2 (y, x) hp (coeff (i + 1)) hci_z
                have hVci_le : V (φ (t.incl (coeff (i + 1)) y)) ≤ 1 := hax2.1
                -- Compute V of the whole term.
                simp only [map_mul, map_pow, V.map_mul, V.map_pow]
                -- Need: V(φ coeff(i+1)y) * V(φ a y)^(i+1) * V(φ b y)^(n-(i+1)) ≤ g.
                -- = V(φ coeff(i+1)y) * V(φ a y)^(i+1) * V(φ b y)^(n-(i+1))
                -- ≤ 1 * V(φ a y) * V(φ a y)^i * V(φ b y)^(n-i-1)   (since V_a ≤ V_b)
                -- ≤ V(φ a y) * V(φ b y)^(n-1)
                -- The trick: V_a^(i+1) * V_b^(n-i-1) ≤ V_a * V_b^(n-1) since V_a ≤ V_b.
                -- Write V_a^(i+1) * V_b^(n-i-1) = V_a * (V_a^i * V_b^(n-1-i)) and
                --       V_a * V_b^(n-1) = V_a * (V_b^i * V_b^(n-1-i)).
                have hi_le : i + 1 ≤ n := hi
                have h_a_le_b : V (φ (t.incl a y)) ≤ V (φ (t.incl b y)) := h_strict.le
                have h_pow_le : V (φ (t.incl a y)) ^ i ≤ V (φ (t.incl b y)) ^ i :=
                  pow_le_pow_left' h_a_le_b i
                -- V(φ a y)^(i+1) = V(φ a y) * V(φ a y)^i
                rw [pow_succ]
                -- Now: V(φ coeff(i+1)y) * (V_a^i * V_a) * V_b^(n-(i+1)) ≤ g.
                -- Wait pow_succ gives V_a^(i+1) = V_a^i * V_a, so the expression after rw is:
                -- V(φ coeff(i+1) y) * (V_a^i * V_a) * V_b^(n - (i+1))
                -- We want g = V_a * V_b^(n-1).
                -- Bound V_a^i ≤ V_b^i.
                calc V (φ (t.incl (coeff (i + 1)) y)) *
                      (V (φ (t.incl a y)) ^ i * V (φ (t.incl a y))) *
                      V (φ (t.incl b y)) ^ (n - (i + 1))
                    ≤ 1 * (V (φ (t.incl a y)) ^ i * V (φ (t.incl a y))) *
                        V (φ (t.incl b y)) ^ (n - (i + 1)) := by
                      gcongr
                  _ = V (φ (t.incl a y)) * V (φ (t.incl a y)) ^ i *
                        V (φ (t.incl b y)) ^ (n - (i + 1)) := by ring
                  _ ≤ V (φ (t.incl a y)) * V (φ (t.incl b y)) ^ i *
                        V (φ (t.incl b y)) ^ (n - (i + 1)) := by
                      gcongr
                  _ = V (φ (t.incl a y)) *
                        (V (φ (t.incl b y)) ^ i * V (φ (t.incl b y)) ^ (n - (i + 1))) := by ring
                  _ = V (φ (t.incl a y)) * V (φ (t.incl b y)) ^ (i + (n - (i + 1))) := by
                      rw [pow_add]
                  _ = V (φ (t.incl a y)) * V (φ (t.incl b y)) ^ (n - 1) := by
                      have : i + (n - (i + 1)) = n - 1 := by omega
                      rw [this]
                  _ = g := rfl
            -- g < V(φ b y)^n.
            have hg_lt : g < V (φ (t.incl b y)) ^ n := by
              rw [hg_def]
              -- = V_a * V_b^(n-1) < V_b * V_b^(n-1) = V_b^n.
              have : V (φ (t.incl b y)) ^ n =
                  V (φ (t.incl b y)) * V (φ (t.incl b y)) ^ (n - 1) := by
                conv_lhs => rw [show n = 1 + (n - 1) by omega, pow_add, pow_one]
              rw [this]
              have hVb_pow_pos : 0 < V (φ (t.incl b y)) ^ (n - 1) := pow_pos hVby_pos _
              exact (mul_lt_mul_iff_of_pos_right hVb_pow_pos).mpr h_strict
            -- V(φ S) ≤ g where S = sum, so V(φ S) < V_b^n.
            have hS_bound :
                V (φ (∑ i ∈ Finset.range n,
                  t.incl (coeff (i + 1)) y * t.incl a y ^ (i + 1) *
                    t.incl b y ^ (n - (i + 1)))) ≤ g := by
              rw [map_sum]
              exact V.map_sum_le hterm_bound
            -- From hcy_split: coeff(0) y * b(y)^n = -S, so V(φ (coeff(0) y * b(y)^n)) = V(φ S).
            have hV_eq : V (φ (t.incl (coeff 0) y * t.incl b y ^ n)) =
                V (φ (∑ i ∈ Finset.range n,
                  t.incl (coeff (i + 1)) y * t.incl a y ^ (i + 1) *
                    t.incl b y ^ (n - (i + 1)))) := by
              rw [hcy_split, map_neg, Valuation.map_neg]
            -- LHS = V(φ coeff(0) y) * V(φ b y)^n.
            have hV_lhs : V (φ (t.incl (coeff 0) y * t.incl b y ^ n)) =
                V (φ (t.incl (coeff 0) y)) * V (φ (t.incl b y)) ^ n := by
              rw [map_mul, map_pow, V.map_mul, V.map_pow]
            -- Combine: V(φ coeff(0) y) * V(φ b y)^n ≤ g < V(φ b y)^n.
            have h_final : V (φ (t.incl (coeff 0) y)) * V (φ (t.incl b y)) ^ n <
                V (φ (t.incl b y)) ^ n := by
              calc V (φ (t.incl (coeff 0) y)) * V (φ (t.incl b y)) ^ n
                  = V (φ (t.incl (coeff 0) y * t.incl b y ^ n)) := hV_lhs.symm
                _ = V (φ (∑ i ∈ Finset.range n,
                    t.incl (coeff (i + 1)) y * t.incl a y ^ (i + 1) *
                      t.incl b y ^ (n - (i + 1)))) := hV_eq
                _ ≤ g := hS_bound
                _ < V (φ (t.incl b y)) ^ n := hg_lt
            -- Divide by V(φ b y)^n > 0.
            exact (mul_lt_iff_lt_one_left hVby_pow_pos).mp h_final
          -- From axiom2, V (φ coeff(0)y) = 1 ↔ coeff(0)x ≠ 0.
          -- We have V (φ coeff(0)y) < 1, so V (φ coeff(0)y) ≠ 1.
          have hV_ne_one : V (φ (t.incl (coeff 0) y)) ≠ 1 := ne_of_lt hV_c0_lt
          -- So ¬(coeff(0)x ≠ 0), i.e., coeff(0)x = 0.
          have : ¬ (t.incl (coeff 0) x ≠ 0) := by
            intro hne
            exact hV_ne_one (hax2_c0.2.mpr hne)
          exact Classical.byContradiction this
      -- Conclude x ∈ z(coeff 0) ∩ z(b) ⊆ z(r) via h_eq_b.
      show r x = 0
      have : x ∈ { x : X | r x = 0 } := by
        rw [h_eq_b]; left; exact ⟨hx_coeff0, hxb⟩
      exact this
    · -- Sub-case B.i: x ∈ d(b). x ∈ z(c) ∩ d(b) ⊆ z(r) via h_eq_b.
      show r x = 0
      have : x ∈ { x : X | r x = 0 } := by
        rw [h_eq_b]; right; exact ⟨hx_c, hxb⟩
      exact this


end

section
/- Natural language: In the setting of \autoref{aux:induceExt_backward}: for $r = \sum_{i=0}^n a_i
   (a/b)^i \in C := A[\{a/b\}]$, the set $d(r) \subseteq X$ is open and compact in the original
   topology on $X$.
   \textbf{Compactness.} By \autoref{aux:induceExt_dOfR_eq}, $d(r) = (d(a_0) \cap z(a)) \cup (d(c)
   \cap d(a))$ where $c = b^n r \in A$. Each of $d(a_0), z(a), d(c), d(a)$ is patch-closed
   (\autoref{aux:patchTopology_dOfA_isClosed}, \autoref{aux:patchTopology_zOfA_isClosed}), so finite
   intersections and unions of these are patch-closed. Hence $d(r)$ is patch-closed in $X$. By
   \autoref{aux:patch_topology_compact}, $X$'s patch topology is compact, so $d(r)$ — being
   patch-closed in a patch-compact space — is patch-compact. Since the original topology is coarser
   than the patch topology (\autoref{aux:patchTopology_le_original}), every original-open cover of
   $d(r)$ is a patch-open cover, which has a finite subcover, which is also a finite original-open
   subcover.

   \textbf{Openness.} Equivalent to $z(r)$ being closed in the original topology. We use
   \autoref{aux:MemPatCl} (specialisation characterisation of original-closure for patch-closed
   sets): by \autoref{aux:induceExt_zOfR_eq_a} (and the four-set patch-closure of $d(a_0), z(a),
   z(c), d(a)$), $z(r)$ is patch-closed in $X$. So to show $z(r)$ is original-closed, it suffices to
   show that the original closure of $z(r)$ is $\subseteq z(r)$, i.e.\ $z(r)$ is closed under
   specialisation. This is exactly \autoref{aux:induceExt_zOfR_specClosed}.

   Tactic outline: \texttt{refine \textbackslash{}langle ?\_open, ?\_compact\textbackslash{}rangle};
   for openness, \texttt{rw [<-isClosed\_compl\_iff]}, reduce to $z(r)$ closed via
   \autoref{aux:MemPatCl}; for compactness, transfer patch-compactness via
   \autoref{aux:patchTopology\_le\_original}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- In the setting of `induceExt_backward` (with the two `InduceExt` hypotheses on
`(a, b)`): for the polynomial-form `r = ∑ coeff i · (a/b)^i ∈ A[{a/b}]`, the set
`d(r) = { x : X | r x ≠ 0 }` is open and compact in the original topology on `X`. -/
lemma induceExt_C_dOfR_isCompactOpen
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0)
    (h_cond1 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) ≤
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)))
    (h_cond2 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) =
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) →
      iA.toSpring.incl b p.2 ≠ 0)
    (n : ℕ) (coeff : ℕ → A)
    (r : ∀ x, FractionRing (Ax x))
    (hr : r = ∑ i ∈ Finset.range (n + 1),
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl (coeff i) x)) *
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
         (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))) ^ i)
    (c : A)
    (hc : iA.toSpring.incl c = ∑ i ∈ Finset.range (n + 1),
      iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i)) :
    IsOpen { x : X | r x ≠ 0 } ∧ IsCompact { x : X | r x ≠ 0 } := by

  -- Set t := iA.toSpring.
  set t : SpringTriple X A Ax := iA.toSpring with ht_def
  -- Abbreviate the four patch-closed building blocks.
  -- D(a₀), Z(a), D(c), D(a), Z(a₀), Z(c) are all patch-closed.
  have hDa0_pc : @IsClosed X (patchTopology X) { x : X | t.incl (coeff 0) x ≠ 0 } :=
    patchTopology_dOfA_isClosed t (coeff 0)
  have hZa_pc  : @IsClosed X (patchTopology X) { x : X | t.incl a x = 0 } :=
    patchTopology_zOfA_isClosed t a
  have hDc_pc  : @IsClosed X (patchTopology X) { x : X | t.incl c x ≠ 0 } :=
    patchTopology_dOfA_isClosed t c
  have hDa_pc  : @IsClosed X (patchTopology X) { x : X | t.incl a x ≠ 0 } :=
    patchTopology_dOfA_isClosed t a
  have hZa0_pc : @IsClosed X (patchTopology X) { x : X | t.incl (coeff 0) x = 0 } :=
    patchTopology_zOfA_isClosed t (coeff 0)
  have hZc_pc  : @IsClosed X (patchTopology X) { x : X | t.incl c x = 0 } :=
    patchTopology_zOfA_isClosed t c
  -- Decompositions from the helpers.
  have hdR_eq : { x : X | r x ≠ 0 } =
      ({ x : X | t.incl (coeff 0) x ≠ 0 } ∩ { x : X | t.incl a x = 0 }) ∪
      ({ x : X | t.incl c x ≠ 0 } ∩ { x : X | t.incl a x ≠ 0 }) :=
    induceExt_dOfR_eq t a b h_zb_sub_za n coeff r hr c hc
  have hzR_eq : { x : X | r x = 0 } =
      ({ x : X | t.incl (coeff 0) x = 0 } ∩ { x : X | t.incl a x = 0 }) ∪
      ({ x : X | t.incl c x = 0 } ∩ { x : X | t.incl a x ≠ 0 }) :=
    induceExt_zOfR_eq_a t a b h_zb_sub_za n coeff r hr c hc
  -- {x | r x ≠ 0} is patch-closed.
  have hdR_pc : @IsClosed X (patchTopology X) { x : X | r x ≠ 0 } := by
    rw [hdR_eq]
    exact @IsClosed.union X _ _ (patchTopology X)
      (@IsClosed.inter X _ _ (patchTopology X) hDa0_pc hZa_pc)
      (@IsClosed.inter X _ _ (patchTopology X) hDc_pc hDa_pc)
  -- {x | r x = 0} is patch-closed.
  have hzR_pc : @IsClosed X (patchTopology X) { x : X | r x = 0 } := by
    rw [hzR_eq]
    exact @IsClosed.union X _ _ (patchTopology X)
      (@IsClosed.inter X _ _ (patchTopology X) hZa0_pc hZa_pc)
      (@IsClosed.inter X _ _ (patchTopology X) hZc_pc hDa_pc)
  -- Patch topology is finer than original.
  have hle : patchTopology X ≤ (inferInstance : TopologicalSpace X) :=
    patchTopology_le_original X
  -- id : (X, patch) → (X, original) is continuous.
  have hcont : @Continuous X X (patchTopology X) _ id := continuous_id_of_le hle
  refine ⟨?_open, ?_compact⟩
  · -- Openness: show complement is closed in original topology.
    rw [← isClosed_compl_iff]
    have hcompl : { x : X | r x ≠ 0 }ᶜ = { x : X | r x = 0 } := by
      ext x; simp
    rw [hcompl]
    -- Use MemPatCl + induceExt_zOfR_specClosed.
    -- A set Y is closed iff closure Y ⊆ Y.
    rw [← closure_subset_iff_isClosed]
    intro x hx
    -- hx : x ∈ closure {x | r x = 0}
    obtain ⟨y, hyR, hxy⟩ := (MemPatCl x { x : X | r x = 0 } hzR_pc).mp hx
    -- hxy : x ∈ closure {y}, equivalently y ⤳ x.
    have hspec : y ⤳ x := specializes_iff_mem_closure.mpr hxy
    -- Apply spec-closure lemma.
    exact induceExt_zOfR_specClosed iA a b h_zb_sub_za h_cond1 h_cond2 n coeff r hr c hc y x hyR hspec
  · -- Compactness: transfer via id.
    -- X is patch-compact.
    have hX_pc : @CompactSpace X (patchTopology X) := patch_topology_compact X
    -- {x | r x ≠ 0} is patch-compact.
    have hdR_cpt_patch : @IsCompact X (patchTopology X) { x : X | r x ≠ 0 } :=
      @IsClosed.isCompact X (patchTopology X) _ hX_pc hdR_pc
    -- Transfer via continuous id.
    have h_img : (id '' { x : X | r x ≠ 0 }) = { x : X | r x ≠ 0 } := Set.image_id _
    have := @IsCompact.image X X (patchTopology X) _ { x : X | r x ≠ 0 } id hdR_cpt_patch hcont
    rw [h_img] at this
    exact this


end

section
/- Natural language: In the setting of \autoref{aux:induceExt_backward}: for $r = \sum_{i=0}^n a_i
   (a/b)^i \in C$, for any $p=(y,x) \in \sigma(X)$ with $y \in d(r)$, $v_p(r) \leq 1$.
   By \autoref{aux:induceExt_dOfR_eq}, $y \in (d(a_0) \cap z(a)) \cup (d(c) \cap d(a))$.

   \textbf{Case $y \in d(a_0) \cap z(a)$.} Then $r(y) = a_0(y)$ (Case $z(a)$ in
   \autoref{aux:induceExt_dOfR_eq}'s proof), so $v_p(r) = v_p(a_0) \leq 1$ by axiom 2 of the index
   on $A$ (with $a_0(y) \neq 0$).

   \textbf{Case $y \in d(c) \cap d(a)$.} It suffices to show $v_p(a_i (a/b)^i) \leq 1$ for every $i
   \in \{0,\ldots,n\}$ and combine via the ultrametric (\autoref{def:MultiplicativeValuation} axiom
   3): $v_p(r) \leq \max_i v_p(a_i (a/b)^i)$.
   \begin{itemize}
   \item If $a_i(y) = 0$: then $a_i(y) \cdot (a/b)^i(y) = 0$, so $v_p(a_i (a/b)^i) = 0 \leq 1$
   (\autoref{def:MultiplicativeValuation} axiom 1).
   \item If $a_i(y) \neq 0$: axiom 2 of the index on $A$ gives $v_p(a_i) \leq 1$. By
   multiplicativity, $v_p(a_i (a/b)^i) = v_p(a_i) \cdot v_p(a)^i \cdot v_p(b)^{-i}$. The hypothesis
   $y \in d(c) \cap d(a)$ gives $a(y) \neq 0$ and (since $z(b) \subseteq z(a)$) $b(y) \neq 0$.
   Condition (1) of the theorem at $p$ gives $v_p(b) \geq v_p(a)$, hence $v_p(a)/v_p(b) \leq 1$, so
   $v_p(a)^i v_p(b)^{-i} \leq 1$. Combining: $v_p(a_i (a/b)^i) \leq v_p(a_i) \leq 1$.
   \end{itemize}

   Tactic outline: \texttt{rcases ... with hy1 | hy2}; for hy1, rewrite $r(y) = a_0(y)$ via
   \autoref{aux:induceExt_dOfR_eq}'s case analysis; for hy2, use \texttt{Valuation.map\_sum\_le} or
   unfold the sum and apply the ultrametric inductively, then bound each summand using the condition
   (1) and \texttt{Valuation.map\_mul}, \texttt{Valuation.map\_pow}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- In the setting of `induceExt_backward` (with the two `InduceExt` hypotheses on
`(a, b)`): for the polynomial-form `r = ∑ coeff i · (a/b)^i ∈ A[{a/b}]`, for any
`p = (y, x) ∈ σ(X)` with `r y ≠ 0` (i.e., `y ∈ d(r)`), the valuation
`v_p(r) ≤ 1`. -/
lemma induceExt_C_index_axiom2_le_one
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0)
    (h_cond1 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) ≤
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)))
    (h_cond2 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) =
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) →
      iA.toSpring.incl b p.2 ≠ 0)
    (n : ℕ) (coeff : ℕ → A)
    (r : ∀ x, FractionRing (Ax x))
    (hr : r = ∑ i ∈ Finset.range (n + 1),
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl (coeff i) x)) *
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
         (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))) ^ i)
    (c : A)
    (hc : iA.toSpring.incl c = ∑ i ∈ Finset.range (n + 1),
      iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i)) :
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X), r p.1 ≠ 0 →
      (iA.index.v p hp).toValuation (r p.1) ≤ 1 := by

  intro p hp hry
  -- Rewrite r p.1 using hr and unfold the Pi-algebraic operations componentwise.
  rw [hr]
  simp only [Finset.sum_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  -- Goal now (with y := p.1, V := (iA.index.v p hp).toValuation, f := algebraMap):
  --   V (∑ i ∈ range (n+1), f (incl (coeff i) y) * (f (incl a y) / f (incl b y))^i) ≤ 1
  -- We bound each summand by 1 in V and combine via the ultrametric sum lemma.
  refine Valuation.map_sum_le _ ?_
  intro i _hi
  -- Split on whether the coefficient vanishes at p.1.
  by_cases hcoeff : iA.toSpring.incl (coeff i) p.1 = 0
  · -- Coefficient zero ⇒ whole summand is zero ⇒ valuation 0 ≤ 1.
    have hsum_zero :
        (algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl (coeff i) p.1) = 0 := by
      simp [hcoeff]
    rw [hsum_zero, zero_mul, Valuation.map_zero]
    exact zero_le'
  · -- Coefficient nonzero. Factor: v(coeff factor) ≤ 1, v(quotient)^i ≤ 1.
    rw [Valuation.map_mul, Valuation.map_pow]
    have hv_coeff :
        (iA.index.v p hp).toValuation
          ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl (coeff i) p.1)) ≤ 1 :=
      (iA.index.axiom2 p hp (coeff i) hcoeff).1
    -- Quotient bound, by case on incl a p.1.
    have hv_quot_le_one :
        (iA.index.v p hp).toValuation
            ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a p.1) /
             (algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl b p.1)) ≤ 1 := by
      by_cases ha : iA.toSpring.incl a p.1 = 0
      · have h_eq :
            (algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a p.1) = 0 := by
          simp [ha]
        rw [h_eq, zero_div, Valuation.map_zero]
        exact zero_le'
      · -- a(y) ≠ 0; combined with z(b) ⊆ z(a), b(y) ≠ 0 in Ax y.
        have hb : iA.toSpring.incl b p.1 ≠ 0 := fun hb_zero =>
          ha (h_zb_sub_za p.1 hb_zero)
        rw [Valuation.map_div]
        have hv_a_le_b :
            (iA.index.v p hp).toValuation
              ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a p.1)) ≤
            (iA.index.v p hp).toValuation
              ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl b p.1)) :=
          h_cond1 p hp ha
        exact div_le_one_of_le₀ hv_a_le_b zero_le'
    have hv_quot_pow :
        (iA.index.v p hp).toValuation
            ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a p.1) /
             (algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl b p.1)) ^ i ≤ 1 :=
      pow_le_one₀ zero_le' hv_quot_le_one
    exact mul_le_one₀ hv_coeff zero_le' hv_quot_pow


end

section
/- Natural language: In the setting of \autoref{aux:induceExt_backward}: for $r = \sum_{i=0}^n a_i
   (a/b)^i \in C$, for any $p=(y,x) \in \sigma(X)$ with $y \in d(r)$, $v_p(r) = 1$ if and only if
   $r(x) \neq 0$.
   Case-split on the same decomposition $d(r) = (d(a_0) \cap z(a)) \cup (d(c) \cap d(a))$ from
   \autoref{aux:induceExt_dOfR_eq}.

   \textbf{Case $y \in d(a_0) \cap z(a)$.} Then $r(y) = a_0(y)$, so $v_p(r) = v_p(a_0)$. Since $y
   \in z(a)$ and $z(a)$ is closed in the original topology, $x \in \overline{\{y\}} \subseteq z(a)$;
   hence $a(x) = 0$, so $r(x) = a_0(x)$ (by the $x \in z(a)$ branch of the pointwise computation).
   Axiom 2 of the index on $A$ applied to $a_0$ at $p$ with $a_0(y) \neq 0$ gives $v_p(a_0) = 1 \iff
   x \in d(a_0) \iff a_0(x) \neq 0 \iff r(x) \neq 0$.

   \textbf{Case $y \in d(c) \cap d(a)$.} Then $b(y) \neq 0$. Sub-case on whether $v_p(a) = v_p(b)$
   or $v_p(a) < v_p(b)$ (using condition (1) of the theorem, $v_p(b) \geq v_p(a)$).

   \textbf{Sub-case (i): $v_p(a) = v_p(b)$.} By condition (2) of the theorem, $b(x) \neq 0$. Axiom 2
   of the index on $A$ applied to $b$ gives $v_p(b) = 1$. From $v_p(c) = v_p(b)^n \cdot v_p(r) =
   v_p(r)$, we get $v_p(r) = 1 \iff v_p(c) = 1$. Axiom 2 for $c \in A$ at $p$ (with $c(y) \neq 0$)
   gives $v_p(c) = 1 \iff x \in d(c) \iff c(x) \neq 0$. Since $b^n(x) \neq 0$, $c(x) = b^n(x) r(x)
   \neq 0 \iff r(x) \neq 0$.

   \textbf{Sub-case (ii): $v_p(a) < v_p(b) \leq 1$.} Then by axiom 2 of the index on $A$ applied to
   $a$, the equality $v_p(a) = 1$ fails, so $x \notin d(a)$, i.e.\ $x \in z(a)$, so $a(x) = 0$,
   hence $r(x) = a_0(x)$.

   (forward, $v_p(r)=1 \Rightarrow r(x) \neq 0$): For contradiction assume $r(x) = 0$, i.e.\ $a_0(x)
   = 0$. We claim $v_p(a_0) \neq 1$, contradicting $v_p(r) = v_p(a_0) = 1$. For each $i \in
   \{1,\ldots,n\}$ with $(a_i (a/b)^i)(y) \neq 0$, axiom 2 gives $v_p(a_i) \leq 1$, and
   $v_p((a/b)^i) = v_p(a)^i v_p(b)^{-i} < 1$ strictly (since $v_p(a)<v_p(b)$ and $i \geq 1$). So
   $v_p(a_i (a/b)^i) < 1$ for $i \geq 1$. By axiom 2 applied to $a_0$ with $a_0(y) \neq 0$ (true
   since $y \in d(r)$ and the case puts $y$ outside $d(a_0)\cap z(a)$, so we're using the inner
   argument carefully — when $a_0(y) = 0$ this sub-case is subsumed by the $i=0$ term being zero),
   $v_p(a_0) \leq 1$ with equality iff $x \in d(a_0)$; but $a_0(x) = 0$ means $x \notin d(a_0)$, so
   $v_p(a_0) < 1$. Then by the ultrametric, $v_p(r) = v_p(\sum_i a_i (a/b)^i) \leq \max_i v_p(a_i
   (a/b)^i) < 1$, contradicting $v_p(r) = 1$.

   (backward, $r(x) \neq 0 \Rightarrow v_p(r) = 1$): Since $r(x) = a_0(x) \neq 0$, $a_0(x) \neq 0$.
   We claim $a_0(y) \neq 0$ (so that axiom 2 of the index applied to $a_0$ then forces $v_p(a_0) =
   1$). For contradiction assume $a_0(y) = 0$. Consider $e := a_0 + b^n(r - a_0) = a_0 + (c - a_0
   b^n) \in A$ (since $b^n(r-a_0) = b^n r - a_0 b^n = c - a_0 b^n \in A$). Compute: $e(y) = a_0(y) +
   b^n(y)(r(y) - a_0(y)) = 0 + b^n(y) r(y) \neq 0$ (using $y \in d(c)$ and $b(y) \neq 0$). Yet
   $$v_p(e) = v_p(b^n r) = v_p(b)^n \cdot v_p(r) \leq v_p(r) \leq \max_i v_p(a_i (a/b)^i) < 1,$$
   where the strict final inequality uses: $v_p(a_0) = 0 < 1$ at $i=0$ (under the
   contradiction-hypothesis $a_0(y) = 0$, axiom 1 of \autoref{def:MultiplicativeValuation} gives
   $v_p(a_0) = 0$), and the same strict-ultrametric argument as above for $i \geq 1$. Also $e(x) =
   a_0(x) + b^n(x)(r(x) - a_0(x)) = a_0(x) \neq 0$ (since $r(x) = a_0(x)$ in this sub-case). Now
   apply axiom 2 of the index on $A$ to $e$ at $p$ with $e(y) \neq 0$: it gives $v_p(e) \leq 1$ with
   equality iff $x \in d(e)$. We have $v_p(e) < 1$ strictly, so $x \notin d(e)$, but $e(x) \neq 0$
   shows $x \in d(e)$ — contradiction. Hence $a_0(y) \neq 0$. Axiom 2 backward then forces $v_p(a_0)
   = 1$ (since $a_0(x) \neq 0$). For $i \geq 1$, $v_p(a_i (a/b)^i) \leq v_p(a_i) \cdot v_p(a)^i
   \cdot v_p(b)^{-i} < 1 = v_p(a_0)$ (using $v_p(a_i) \leq 1$ and $v_p(a)^i v_p(b)^{-i} < 1$). By
   the strict ultrametric, the maximum is uniquely attained at $i = 0$, so $v_p(r) = v_p(a_0) = 1$.

   Tactic outline: \texttt{rcases (aux:induceExt\_dOfR\_eq) with hy1 | hy2}; \texttt{$\cdot$} hy1 —
   rewrite $r(y) = a_0(y)$, use \texttt{IsClosed.mem\_of\_specializes} and axiom 2; \texttt{$\cdot$}
   hy2 — \texttt{rcases lt\_or\_eq\_of\_le (cond1\_at\_p)} into Sub-case (i)/(ii). Inline the
   ultrametric calculation via \texttt{Valuation.map\_sum\_le} or unfold to a Finset.sum; for the
   contradiction-step in (ii), construct the element $e \in A$ and apply axiom 2 to derive
   contradiction.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- In the setting of `induceExt_backward` (with the two `InduceExt` hypotheses on
`(a, b)`): for the polynomial-form `r = ∑ coeff i · (a/b)^i ∈ A[{a/b}]`, for any
`p = (y, x) ∈ σ(X)` with `r y ≠ 0` (i.e., `y ∈ d(r)`),
`v_p(r) = 1 ↔ r x ≠ 0`. -/
lemma induceExt_C_index_axiom2_eq_one
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0)
    (h_cond1 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) ≤
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)))
    (h_cond2 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) =
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) →
      iA.toSpring.incl b p.2 ≠ 0)
    (n : ℕ) (coeff : ℕ → A)
    (r : ∀ x, FractionRing (Ax x))
    (hr : r = ∑ i ∈ Finset.range (n + 1),
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl (coeff i) x)) *
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
         (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))) ^ i)
    (c : A)
    (hc : iA.toSpring.incl c = ∑ i ∈ Finset.range (n + 1),
      iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i)) :
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X), r p.1 ≠ 0 →
      ((iA.index.v p hp).toValuation (r p.1) = 1 ↔ r p.2 ≠ 0) := by

  intro p hp hry
  -- Notation
  set y := p.1 with hy_def
  set x := p.2 with hx_def
  set V := (iA.index.v p hp).toValuation with hV_def
  -- Specialization
  have hspec : y ⤳ x := hp
  -- r y as a sum
  have hry_eq : r y = ∑ i ∈ Finset.range (n + 1),
      (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff i) y) *
        ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y) /
         (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ i := by
    rw [hr]
    simp [Finset.sum_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  -- Apply induceExt_dOfR_eq to get y ∈ (d a₀ ∩ z a) ∪ (d c ∩ d a).
  have hdOfR := induceExt_dOfR_eq iA.toSpring a b h_zb_sub_za n coeff r hr c hc
  have hy_mem : y ∈ ({ x : X | iA.toSpring.incl (coeff 0) x ≠ 0 } ∩
      { x : X | iA.toSpring.incl a x = 0 }) ∪
      ({ x : X | iA.toSpring.incl c x ≠ 0 } ∩
       { x : X | iA.toSpring.incl a x ≠ 0 }) := by
    have : y ∈ { x : X | r x ≠ 0 } := hry
    rw [hdOfR] at this
    exact this
  -- z(a) is closed in the original topology (d(a) is open, z = compl).
  have hza_open : IsOpen { x : X | iA.toSpring.incl a x ≠ 0 } :=
    (iA.toSpring.d_isOpen_isCompact a).1
  have hza_closed : IsClosed { x : X | iA.toSpring.incl a x = 0 } := by
    have : { x : X | iA.toSpring.incl a x = 0 } = { x : X | iA.toSpring.incl a x ≠ 0 }ᶜ := by
      ext z; simp [not_not]
    rw [this]
    exact hza_open.isClosed_compl
  rcases hy_mem with ⟨hya0, hya⟩ | ⟨hyc, hya⟩
  · -- Case 1: y ∈ d(coeff 0) ∩ z(a). a(y) = 0.
    simp only [Set.mem_setOf_eq] at hya0 hya
    -- a(y) = 0, so algebraMap a y = 0 in the field.
    have ha_F0 : (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y) = 0 := by
      rw [hya]; exact map_zero _
    -- r y = algebraMap (coeff 0) y (only i=0 term survives).
    have hry_c0 : r y = (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff 0) y) := by
      rw [hry_eq]
      rw [Finset.sum_eq_single 0]
      · simp [ha_F0]
      · intro i _hi hine
        rw [ha_F0, zero_div, zero_pow hine, mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    -- a(x) = 0 too, by closure of z(a) under specialization.
    have hxa : iA.toSpring.incl a x = 0 := by
      have hx_mem : x ∈ { x : X | iA.toSpring.incl a x = 0 } :=
        Specializes.mem_closed hspec hza_closed hya
      exact hx_mem
    -- Therefore r x = algebraMap (coeff 0) x (same i=0 argument at x).
    have hrx_c0 : r x = (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl (coeff 0) x) := by
      have hrx_eq : r x = ∑ i ∈ Finset.range (n + 1),
          (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl (coeff i) x) *
            ((algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) /
             (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x)) ^ i := by
        rw [hr]
        simp [Finset.sum_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      have hax_F0 : (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) = 0 := by
        rw [hxa]; exact map_zero _
      rw [hrx_eq, Finset.sum_eq_single 0]
      · simp [hax_F0]
      · intro i _hi hine
        rw [hax_F0, zero_div, zero_pow hine, mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    -- coeff(0)(y) ≠ 0 (from hya0).
    have hc0_y_ne : iA.toSpring.incl (coeff 0) y ≠ 0 := hya0
    -- Apply axiom 2 to coeff 0 at p.
    have hax2 := iA.index.axiom2 p hp (coeff 0) hc0_y_ne
    have hax2_iff := hax2.2
    -- V (r y) = V (algebraMap (coeff 0) y).
    have hV_eq : V (r y) = V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff 0) y)) := by
      rw [hry_c0]
    -- Goal: V (r p.1) = 1 ↔ r x ≠ 0.
    -- Rewrite both sides.
    show V (r p.1) = 1 ↔ r x ≠ 0
    rw [show r p.1 = r y from rfl, hV_eq, hax2_iff]
    rw [hrx_c0]
    constructor
    · intro hc0xne hrxz
      apply hc0xne
      have : (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl (coeff 0) x) = 0 := hrxz
      exact (IsFractionRing.to_map_eq_zero_iff).mp this
    · intro hrxne hc0xz
      apply hrxne
      rw [hc0xz, map_zero]
  · -- Case 2: y ∈ d(c) ∩ d(a). a(y) ≠ 0, so b(y) ≠ 0 (since z(b) ⊆ z(a)).
    simp only [Set.mem_setOf_eq] at hyc hya
    -- b(y) ≠ 0.
    have hby : iA.toSpring.incl b y ≠ 0 := fun hbz => hya (h_zb_sub_za _ hbz)
    -- Lifts
    have hay_F : (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y) ≠ 0 := by
      intro h; exact hya ((IsFractionRing.to_map_eq_zero_iff).mp h)
    have hby_F : (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y) ≠ 0 := by
      intro h; exact hby ((IsFractionRing.to_map_eq_zero_iff).mp h)
    -- Helper identity at y: b(y)^n * r(y) = c(y) lifted.
    have h_bn_r_eq_c_y :
        (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y) ^ n * r y =
          (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl c y) := by
      rw [hry_eq, hc]
      simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, map_sum, map_mul, map_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      rw [div_pow]
      have h_bn_split :
          (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y) ^ n =
            (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y) ^ i *
              (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      rw [h_bn_split]
      field_simp
    -- v(a) ≤ v(b) at p.
    have hv_a_le_b := h_cond1 p hp hya
    -- Sub-case on equality vs strict.
    rcases lt_or_eq_of_le hv_a_le_b with hv_lt | hv_eq
    · -- Sub-case (ii): V(a) < V(b). Then V(a) < V(b) ≤ 1, hence V(a) < 1, and axiom 2 gives a(x) = 0.
      have hax2_b := iA.index.axiom2 p hp b hby
      have hVb_le_one : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ≤ 1 := by
        rw [hV_def]; exact hax2_b.1
      have hVa_lt_one : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y)) < 1 := by
        rw [hV_def]
        exact lt_of_lt_of_le hv_lt hax2_b.1
      -- Apply axiom 2 to a: V(a) = 1 fails, so a(x) = 0.
      have hax2_a := iA.index.axiom2 p hp a hya
      have hVa_ne_one : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y)) ≠ 1 :=
        ne_of_lt hVa_lt_one
      have hxa : iA.toSpring.incl a x = 0 := by
        by_contra h
        rw [hV_def] at hVa_ne_one
        exact hVa_ne_one (hax2_a.2.mpr h)
      have hax_F0 : (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) = 0 := by
        rw [hxa]; exact map_zero _
      -- r(x) = coeff(0)(x) lifted (same i=0 reduction).
      have hrx_c0 : r x = (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl (coeff 0) x) := by
        have hrx_eq : r x = ∑ i ∈ Finset.range (n + 1),
            (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl (coeff i) x) *
              ((algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) /
               (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x)) ^ i := by
          rw [hr]
          simp [Finset.sum_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
        rw [hrx_eq, Finset.sum_eq_single 0]
        · simp [hax_F0]
        · intro i _hi hine
          rw [hax_F0, zero_div, zero_pow hine, mul_zero]
        · intro h0
          exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
      -- Key: V(term_i) < 1 for i ≥ 1. First, V(a y)_F / V(b y)_F < 1.
      set Vab : ℚ≥0 := V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y) /
                          (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y))
        with hVab_def
      have hVab_lt_one : Vab < 1 := by
        rw [hVab_def, Valuation.map_div]
        rw [hV_def]
        rw [div_lt_one (lt_of_le_of_ne zero_le' (Ne.symm ((Valuation.ne_zero_iff _).mpr hby_F)))]
        exact hv_lt
      -- V(coeff i y) ≤ 1 for any i (axiom 2 or zero).
      have hV_coeff_le_one : ∀ i,
          V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff i) y)) ≤ 1 := by
        intro i
        by_cases hcoeff : iA.toSpring.incl (coeff i) y = 0
        · have : (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff i) y) = 0 := by
            rw [hcoeff]; exact map_zero _
          rw [this, Valuation.map_zero]; exact zero_le'
        · rw [hV_def]; exact (iA.index.axiom2 p hp (coeff i) hcoeff).1
      -- Sum = T + T0 split.
      set T0 : FractionRing (Ax y) :=
        (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff 0) y) with hT0_def
      set T : FractionRing (Ax y) := ∑ i ∈ Finset.range n,
          (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff (i + 1)) y) *
            ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y) /
             (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ (i + 1)
        with hT_def
      have hry_split : r y = T + T0 := by
        rw [hry_eq]
        rw [Finset.sum_range_succ' (fun i =>
          (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff i) y) *
            ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y) /
             (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ i) n]
        rw [pow_zero, mul_one]
      have hVT_lt : V T < 1 := by
        rw [hT_def]
        refine Valuation.map_sum_lt _ one_ne_zero ?_
        intro i _hi
        rw [Valuation.map_mul, Valuation.map_pow]
        have hVab_pow_lt : Vab ^ (i + 1) < 1 :=
          pow_lt_one₀ zero_le' hVab_lt_one (Nat.succ_ne_zero _)
        calc V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl (coeff (i + 1)) y)) *
            V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl a y) /
               (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ (i + 1)
            ≤ 1 * Vab ^ (i + 1) := by
              exact mul_le_mul' (hV_coeff_le_one _) le_rfl
          _ = Vab ^ (i + 1) := one_mul _
          _ < 1 := hVab_pow_lt
      -- r x ≠ 0 ↔ coeff(0)(x) ≠ 0.
      have hrx_iff_c0x :
          r x ≠ 0 ↔ iA.toSpring.incl (coeff 0) x ≠ 0 := by
        rw [hrx_c0]
        constructor
        · intro hf hc0
          apply hf
          rw [hc0]; exact map_zero _
        · intro hc0 hf
          exact hc0 ((IsFractionRing.to_map_eq_zero_iff).mp hf)
      -- Final goal.
      show V (r p.1) = 1 ↔ r x ≠ 0
      rw [show r p.1 = r y from rfl, hry_split, hrx_iff_c0x]
      constructor
      · -- Forward: V(T + T0) = 1 → coeff(0)(x) ≠ 0.
        intro hVrone
        -- V(T) < 1, so V(T0) = 1 (else V(T + T0) < 1).
        have hVT0_eq_one : V T0 = 1 := by
          by_contra hVT0_ne
          have hVT0_lt_one : V T0 < 1 := by
            have hVT0_le : V T0 ≤ V T0 := le_rfl
            -- We need V T0 ≤ ? but we don't know V T0 ≤ 1 yet directly.
            -- Actually V T0 = V(coeff(0)(y)_F) ≤ 1 by axiom 2 / hV_coeff_le_one (since 0-th coeff).
            have : V T0 ≤ 1 := hV_coeff_le_one 0
            exact lt_of_le_of_ne this hVT0_ne
          have : V (T + T0) ≤ max (V T) (V T0) := V.map_add T T0
          have hmax_lt : max (V T) (V T0) < 1 := max_lt hVT_lt hVT0_lt_one
          exact absurd hVrone (ne_of_lt (lt_of_le_of_lt this hmax_lt))
        -- V T0 = 1 → coeff(0)(y) ≠ 0.
        have hc0y_ne : iA.toSpring.incl (coeff 0) y ≠ 0 := by
          intro hc0y
          rw [hT0_def] at hVT0_eq_one
          rw [hc0y, map_zero, Valuation.map_zero] at hVT0_eq_one
          exact zero_ne_one hVT0_eq_one
        -- Apply axiom 2 to coeff 0 to get coeff(0)(x) ≠ 0.
        have hax2_c0 := iA.index.axiom2 p hp (coeff 0) hc0y_ne
        rw [hV_def, hT0_def] at hVT0_eq_one
        exact hax2_c0.2.mp hVT0_eq_one
      · -- Backward: coeff(0)(x) ≠ 0 → V(T + T0) = 1.
        intro hc0x_ne
        -- Split on whether coeff(0)(y) = 0.
        by_cases hc0y : iA.toSpring.incl (coeff 0) y = 0
        · -- Case (b): coeff(0)(y) = 0 → use e := coeff 0 + c - coeff 0 * b^n.
          -- e(y) = coeff(0)(y) + (c(y) - coeff(0)(y) · b(y)^n) = 0 + c(y) ≠ 0.
          -- e(x) = coeff(0)(x) + (c(x) - coeff(0)(x) · b(x)^n).
          -- With a(x) = 0: c(x) = coeff(0)(x) · b(x)^n (other terms have a(x)^i = 0 for i ≥ 1).
          -- So e(x) = coeff(0)(x) + (coeff(0)(x) · b(x)^n - coeff(0)(x) · b(x)^n) = coeff(0)(x) ≠ 0.
          -- Axiom 2 on e at p: V(e_y_F) = 1 ↔ e(x) ≠ 0. We have e(x) ≠ 0.
          -- e_y_F = b(y)^n_F · r y_F (since coeff(0)(y) = 0 → e(y)_F = b(y)^n · r y).
          -- So V(e_y) = V(b)^n · V(r y) = 1. Since V(b) ≤ 1, V(b)^n ≤ 1, V(r y) ≤ 1.
          -- For product = 1: V(r y) = 1.
          set e : A := coeff 0 + c - coeff 0 * b ^ n with he_def
          -- Compute incl e y.
          have hincl_e_y :
              (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl e y) =
                (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y) ^ n * r y := by
            simp only [he_def, map_add, map_sub, map_mul, map_pow, Pi.add_apply, Pi.sub_apply,
              Pi.mul_apply, Pi.pow_apply, RingHom.map_add, RingHom.map_sub, RingHom.map_mul,
              RingHom.map_pow]
            rw [hc0y, map_zero]
            rw [← h_bn_r_eq_c_y]
            ring
          have hincl_e_y_ne : iA.toSpring.incl e y ≠ 0 := by
            intro hez
            have : (algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl e y) = 0 := by
              rw [hez]; exact map_zero _
            rw [hincl_e_y] at this
            exact hry ((mul_eq_zero.mp this).resolve_left (pow_ne_zero _ hby_F))
          -- Compute incl e x.
          have hincl_e_x :
              iA.toSpring.incl e x = iA.toSpring.incl (coeff 0) x := by
            simp only [he_def, map_add, map_sub, map_mul, map_pow, Pi.add_apply, Pi.sub_apply,
              Pi.mul_apply, Pi.pow_apply, RingHom.map_add, RingHom.map_sub, RingHom.map_mul,
              RingHom.map_pow]
            -- Need: coeff(0)(x) + (c(x) - coeff(0)(x) * b(x)^n) = coeff(0)(x).
            -- Reduces to: c(x) = coeff(0)(x) * b(x)^n.
            have hcx_eq : iA.toSpring.incl c x = iA.toSpring.incl (coeff 0) x * iA.toSpring.incl b x ^ n := by
              have := congrFun hc x
              simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply] at this
              rw [this]
              rw [Finset.sum_eq_single 0]
              · simp
              · intro i _hi hine
                rw [hxa, zero_pow hine, mul_zero, zero_mul]
              · intro h0
                exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
            rw [hcx_eq]; ring
          have hincl_e_x_ne : iA.toSpring.incl e x ≠ 0 := by
            rw [hincl_e_x]; exact hc0x_ne
          -- Axiom 2 on e at p.
          have hax2_e := iA.index.axiom2 p hp e hincl_e_y_ne
          -- V(e_y_F) = 1.
          have hV_e_one :
              V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl e y)) = 1 := by
            rw [hV_def]; exact hax2_e.2.mpr hincl_e_x_ne
          -- V(e_y_F) = V(b)^n · V(r y).
          have hV_e_eq : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl e y)) =
              V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n * V (r y) := by
            rw [hincl_e_y, Valuation.map_mul, Valuation.map_pow]
          rw [hV_e_eq] at hV_e_one
          -- V(b y)^n ≤ 1 and V(r y) ≤ ... actually let me show V(r y) = 1 directly.
          -- We have V(b y)^n * V(r y) = 1. With V(b y) ≤ 1, V(b y)^n ≤ 1.
          -- Then V(r y) ≥ 1. But V(r y) ≤ max(V T, V T0) ≤ max(< 1, ≤ 1) ≤ 1.
          -- Need V(r y) ≤ 1.
          have hVr_le_one : V (r y) ≤ 1 := by
            rw [hry_split]
            have hVT0_le : V T0 ≤ 1 := hV_coeff_le_one 0
            calc V (T + T0) ≤ max (V T) (V T0) := V.map_add T T0
              _ ≤ max 1 1 := max_le_max (le_of_lt hVT_lt) hVT0_le
              _ = 1 := max_self _
          have hVbn_le_one :
              V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n ≤ 1 :=
            pow_le_one₀ zero_le' hVb_le_one
          -- From a * b = 1 with a ≤ 1 and b ≤ 1, we get a = 1 and b = 1.
          rw [show V (T + T0) = V (r y) from hry_split ▸ rfl]
          -- Switch to proving V (r y) = 1.
          have : V (r y) = 1 := by
            have h_prod := hV_e_one
            -- V(b)^n * V(r y) = 1; both factors ≤ 1, so each = 1.
            have hV_bn_eq : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n = 1 ∧
                V (r y) = 1 := by
              constructor
              · -- V(b)^n = 1 since V(b)^n ≤ 1, V(r y) ≤ 1, and product = 1.
                by_contra h_ne
                have : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n < 1 :=
                  lt_of_le_of_ne hVbn_le_one h_ne
                have h_lt :
                    V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n * V (r y) < 1 := by
                  calc V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n * V (r y)
                      ≤ V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n * 1 := by
                        exact mul_le_mul' le_rfl hVr_le_one
                    _ = V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n := mul_one _
                    _ < 1 := this
                exact absurd h_prod (ne_of_lt h_lt)
              · -- V(r y) = 1: similarly.
                by_contra h_ne
                have : V (r y) < 1 := lt_of_le_of_ne hVr_le_one h_ne
                have h_lt :
                    V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n * V (r y) < 1 := by
                  calc V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n * V (r y)
                      ≤ 1 * V (r y) := by exact mul_le_mul' hVbn_le_one le_rfl
                    _ = V (r y) := one_mul _
                    _ < 1 := this
                exact absurd h_prod (ne_of_lt h_lt)
            exact hV_bn_eq.2
          exact this
        · -- Case (a): coeff(0)(y) ≠ 0. Axiom 2 gives V(T0) = 1.
          have hax2_c0 := iA.index.axiom2 p hp (coeff 0) hc0y
          have hVT0_eq_one : V T0 = 1 := by
            rw [hT0_def, hV_def]; exact hax2_c0.2.mpr hc0x_ne
          -- V T0 ≠ V T (1 vs <1).
          have hVT0_ne_VT : V T0 ≠ V T := by
            rw [hVT0_eq_one]; exact (ne_of_lt hVT_lt).symm
          -- V(T + T0) = max V T V T0 = max <1, 1 = 1.
          have h_add : V (T + T0) = max (V T) (V T0) :=
            Valuation.map_add_of_distinct_val V hVT0_ne_VT.symm
          rw [h_add, hVT0_eq_one, max_eq_right (le_of_lt hVT_lt)]
    · -- Sub-case (i): V(a) = V(b). From h_cond2: b(x) ≠ 0. Hence V(b) = 1.
      have hbx : iA.toSpring.incl b x = 0 → False := by
        intro hbx_z
        exact h_cond2 p hp hya hv_eq hbx_z
      have hbx_ne : iA.toSpring.incl b x ≠ 0 := hbx
      -- Axiom 2 on b at p (with b y ≠ 0): V(b) ≤ 1 and V(b) = 1 ↔ b(x) ≠ 0.
      have hax2_b := iA.index.axiom2 p hp b hby
      have hVb_eq_one : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) = 1 := by
        rw [hV_def]
        exact hax2_b.2.mpr hbx_ne
      -- Axiom 2 on c at p (with c y ≠ 0): V(c) ≤ 1 and V(c) = 1 ↔ c(x) ≠ 0.
      have hax2_c := iA.index.axiom2 p hp c hyc
      -- V(r y) = V(c y) / V(b y)^n = V(c y) (since V(b y) = 1).
      have hV_r_eq_c : V (r y) = V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl c y)) := by
        have hVbpow : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y)) ^ n = 1 := by
          rw [hVb_eq_one]; exact one_pow _
        have : V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl b y) ^ n * r y) =
            V ((algebraMap (Ax y) (FractionRing (Ax y))) (iA.toSpring.incl c y)) := by
          rw [h_bn_r_eq_c_y]
        rw [Valuation.map_mul, Valuation.map_pow] at this
        rw [hVb_eq_one, one_pow, one_mul] at this
        exact this
      -- Helper identity at x: b(x)^n * r(x) = c(x) lifted.
      have hax_F :
          (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) ≠ 0 ∨
          (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) = 0 := by
        by_cases h : iA.toSpring.incl a x = 0
        · right; rw [h]; exact map_zero _
        · left; intro h'; exact h ((IsFractionRing.to_map_eq_zero_iff).mp h')
      have hbx_F : (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x) ≠ 0 := by
        intro h; exact hbx_ne ((IsFractionRing.to_map_eq_zero_iff).mp h)
      -- The same identity computation at x.
      have hrx_eq : r x = ∑ i ∈ Finset.range (n + 1),
          (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl (coeff i) x) *
            ((algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) /
             (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x)) ^ i := by
        rw [hr]
        simp [Finset.sum_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
      have h_bn_r_eq_c_x :
          (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x) ^ n * r x =
            (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl c x) := by
        rw [hrx_eq, hc]
        simp only [Finset.sum_apply, Pi.mul_apply, Pi.pow_apply, map_sum, map_mul, map_pow]
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl ?_
        intro i hi
        have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
        rw [div_pow]
        have h_bn_split :
            (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x) ^ n =
              (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x) ^ i *
                (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x) ^ (n - i) := by
          rw [← pow_add, Nat.add_sub_cancel' hi_le]
        rw [h_bn_split]
        field_simp
      -- r x = 0 iff c x = 0 (in Ax x).
      have hrx_iff_cx : r x = 0 ↔ iA.toSpring.incl c x = 0 := by
        constructor
        · intro hrx0
          have : (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl c x) = 0 := by
            rw [← h_bn_r_eq_c_x, hrx0, mul_zero]
          exact (IsFractionRing.to_map_eq_zero_iff).mp this
        · intro hcx0
          have hcx_F : (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl c x) = 0 := by
            rw [hcx0]; exact map_zero _
          have h_bn_ne : (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x) ^ n ≠ 0 :=
            pow_ne_zero _ hbx_F
          have : (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x) ^ n * r x = 0 := by
            rw [h_bn_r_eq_c_x, hcx_F]
          exact (mul_eq_zero.mp this).resolve_left h_bn_ne
      -- Goal.
      show V (r p.1) = 1 ↔ r x ≠ 0
      rw [show r p.1 = r y from rfl, hV_r_eq_c, hax2_c.2]
      constructor
      · intro hcx_ne hrx0
        exact hcx_ne (hrx_iff_cx.mp hrx0)
      · intro hrx_ne hcx0
        exact hrx_ne (hrx_iff_cx.mpr hcx0)


end

section
/- Natural language: In the setting of \autoref{aux:induceExt_backward}: for $r = \sum_{i=0}^n a_i
   (a/b)^i \in C$, there exists $N \in \mathbb{N}_{>0}$ such that for any $q=(w,z) \in \sigma(X)$
   with $r(w) \neq 0$, $v_q(r) \geq (1/2)^N$.
   By axiom 3 of the index on $A$ applied to $a_0 \in A$, get $N_1 \in \mathbb{N}_{>0}$ with: for
   all $q=(w,z) \in \sigma(X)$ with $a_0(w) \neq 0$, $v_q(a_0) \geq (1/2)^{N_1}$.

   By axiom 3 applied to $c := b^n r \in A$, get $N_2 \in \mathbb{N}_{>0}$ with: for all $q=(w,z)
   \in \sigma(X)$ with $c(w) \neq 0$, $v_q(c) \geq (1/2)^{N_2}$.

   Set $N := \max(N_1, N_2)$. Let $q=(w,z) \in \sigma(X)$ with $r(w) \neq 0$. Case on $b(w)$:

   \textbf{Case $b(w) = 0$.} Then $(a/b)(w) = 0$
   (\autoref{aux:pointwiseQuotient_eq_zero_of_zeroLocus}), so $r(w) = \sum_i a_i(w) \cdot 0^i =
   a_0(w)$. Hence $a_0(w) = r(w) \neq 0$, and $v_q(r) = v_q(a_0) \geq (1/2)^{N_1} \geq (1/2)^N$
   (since $N \geq N_1$).

   \textbf{Case $b(w) \neq 0$.} Then $c(w) = b^n(w) r(w) \neq 0$. By multiplicativity, $v_q(r) =
   v_q(c) \cdot v_q(b)^{-n}$. Axiom 2 applied to $b$ at $q$ gives $v_q(b) \leq 1$, so $v_q(b)^{-n}
   \geq 1$, hence $v_q(r) \geq v_q(c) \geq (1/2)^{N_2} \geq (1/2)^N$.

   In both cases $v_q(r) \geq (1/2)^N$.

   Tactic outline: \texttt{obtain $\langle$N1, hN1$\rangle$ := index\_axiom3 a$_0$}; \texttt{obtain
   $\langle$N2, hN2$\rangle$ := index\_axiom3 c}; \texttt{refine $\langle$max N1 N2, ?\_$\rangle$;
   intro q hq hr; by\_cases hbw : b w = 0; \textbackslash{}cdot ...; \textbackslash{}cdot ...}; use
   \texttt{pow\_le\_pow\_right\_of\_le\_one},
   \texttt{aux:pointwiseQuotient\_eq\_zero\_of\_zeroLocus}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- In the setting of `induceExt_backward`: for the polynomial-form element
`r = ∑ coeff i · (a/b)^i ∈ A[{a/b}]` (with `c = ∑ coeff i · a^i · b^(n-i) ∈ A`
the witness), there exists `N > 0` such that for every `q = (w, z) ∈ σ(X)` with
`r w ≠ 0`, the valuation `v_q` of `r` (viewed at the first coordinate) is at
least `(1/2)^N`. -/
lemma induceExt_C_index_axiom3
    {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0)
    (n : ℕ) (coeff : ℕ → A)
    (r : ∀ x, FractionRing (Ax x))
    (hr : r = ∑ i ∈ Finset.range (n + 1),
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl (coeff i) x)) *
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
         (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))) ^ i)
    (c : A)
    (hc : iA.toSpring.incl c = ∑ i ∈ Finset.range (n + 1),
      iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i)) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (q : X × X) (hq : q ∈ SigmaSpec X), r q.1 ≠ 0 →
        (1/2 : NNRat) ^ N ≤ (iA.index.v q hq).toValuation (r q.1) := by

  -- Get N₁ from axiom3 applied to coeff 0
  obtain ⟨N1, hN1_pos, hN1⟩ := iA.index.axiom3 (coeff 0)
  -- Get N₂ from axiom3 applied to c
  obtain ⟨N2, hN2_pos, hN2⟩ := iA.index.axiom3 c
  refine ⟨max N1 N2, lt_of_lt_of_le hN1_pos (le_max_left _ _), ?_⟩
  intro q hq hrne
  -- Notation: w := q.1, V := the valuation at q, F := algebraMap
  set w := q.1 with hw_def
  set V := (iA.index.v q hq).toValuation with hV_def
  -- We want to show (1/2)^(max N1 N2) ≤ V (r w).
  -- Rewrite r w using hr.
  have hrw_eq : r w = ∑ i ∈ Finset.range (n + 1),
      (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl (coeff i) w) *
        ((algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl a w) /
         (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl b w)) ^ i := by
    rw [hr]
    simp [Finset.sum_apply, Pi.mul_apply, Pi.div_apply, Pi.pow_apply]
  -- A helper: (1/2 : NNRat) ≤ 1.
  have h_half_le_one : (1/2 : NNRat) ≤ 1 := by
    norm_num
  have h_half_nn : (0 : NNRat) ≤ 1/2 := zero_le'
  -- Case split on whether incl b w = 0.
  by_cases hbw : iA.toSpring.incl b w = 0
  · -- Case b w = 0. Then (a/b) w = 0 in the field of fractions, and r w = coeff 0 w lift.
    have hbw_F : (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl b w) = 0 := by
      rw [hbw]; exact map_zero _
    -- The quotient is 0: a/0 = 0 in the field.
    have h_quot_zero :
        (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl a w) /
          (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl b w) = 0 := by
      rw [hbw_F, div_zero]
    -- Compute the sum: only the i=0 term survives. For i ≥ 1, (a/b w)^i = 0.
    have hr_eq_c0 :
        r w = (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl (coeff 0) w) := by
      rw [hrw_eq]
      rw [Finset.sum_eq_single 0]
      · simp [h_quot_zero]
      · intro i _hi hine
        rw [h_quot_zero, zero_pow hine, mul_zero]
      · intro h0
        exact absurd (Finset.mem_range.mpr (Nat.succ_pos n)) h0
    -- Apply axiom3 to coeff 0 at q.
    have h_coeff0_ne : iA.toSpring.incl (coeff 0) w ≠ 0 := by
      intro h0
      apply hrne
      rw [hr_eq_c0, h0, map_zero]
    have h_bound := hN1 q hq h_coeff0_ne
    -- Bridge from (1/2)^(max N1 N2) ≤ (1/2)^N1.
    have h_le : (1/2 : NNRat) ^ (max N1 N2) ≤ (1/2 : NNRat) ^ N1 :=
      pow_le_pow_of_le_one h_half_nn h_half_le_one (le_max_left _ _)
    -- Show V (r q.1) = V (algebraMap (incl (coeff 0) w)) via hr_eq_c0.
    have h_v_eq : V (r q.1) =
        V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl (coeff 0) q.1)) := by
      show V (r w) = _
      rw [hr_eq_c0]
    rw [h_v_eq]
    exact h_le.trans h_bound
  · -- Case b w ≠ 0. Then c w = b^n w · r w, so r w = (c w) / (b w)^n in the field.
    -- First: lift incl b w ≠ 0 to the field (it's still nonzero under algebraMap).
    have hbw_F_ne :
        (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl b w) ≠ 0 := by
      intro h
      apply hbw
      exact (IsFractionRing.to_map_eq_zero_iff).mp h
    -- Key identity: (algebraMap (incl b w))^n * r w = algebraMap (incl c w) in the field.
    have h_bn_r_eq_c : (algebraMap (Ax w) (FractionRing (Ax w)) (iA.toSpring.incl b w))^n * r w =
        (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl c w) := by
      rw [hrw_eq, hc]
      simp only [Pi.add_apply, Finset.sum_apply, Pi.mul_apply, Pi.pow_apply,
        map_sum, map_mul, map_pow]
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl ?_
      intro i hi
      have hi_le : i ≤ n := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
      -- Goal at each summand: b^n * (coeff i * (a/b)^i) = coeff i * a^i * b^(n-i).
      -- Rewrite (a/b)^i = a^i / b^i, then b^n * (coeff i * a^i / b^i)
      --                                  = coeff i * a^i * b^n / b^i
      --                                  = coeff i * a^i * b^(n-i) (using b ≠ 0).
      have hb_ne : (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl b w) ≠ 0 :=
        hbw_F_ne
      rw [div_pow]
      -- LHS: b^n * (coeff i * (a^i / b^i)) ; RHS: coeff i * a^i * b^(n-i)
      have h_bn_split : (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl b w) ^ n =
          (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl b w) ^ i *
          (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl b w) ^ (n - i) := by
        rw [← pow_add, Nat.add_sub_cancel' hi_le]
      rw [h_bn_split]
      field_simp
    -- Therefore r w = algebraMap(c w) / (algebraMap(b w))^n.
    have h_bn_ne : (algebraMap (Ax w) (FractionRing (Ax w)) (iA.toSpring.incl b w))^n ≠ 0 :=
      pow_ne_zero _ hbw_F_ne
    have h_r_eq : r w =
        (algebraMap (Ax w) (FractionRing (Ax w))) (iA.toSpring.incl c w) /
          (algebraMap (Ax w) (FractionRing (Ax w)) (iA.toSpring.incl b w))^n := by
      rw [← h_bn_r_eq_c]
      field_simp
    -- c w must be nonzero (else r w = 0, contradiction).
    have hcw_ne : iA.toSpring.incl c w ≠ 0 := by
      intro hcw_zero
      apply hrne
      rw [h_r_eq, hcw_zero, map_zero, zero_div]
    -- Apply axiom 3 to c at q.
    have h_bound_c := hN2 q hq hcw_ne
    -- Apply axiom 2 to b at q (b w ≠ 0): v(b w) ≤ 1.
    have h_vbw_le_one := (iA.index.axiom2 q hq b hbw).1
    -- Compute V(r w).
    have h_V_b_ne : V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl b w)) ≠ 0 := by
      rw [hV_def]
      exact (Valuation.ne_zero_iff _).mpr hbw_F_ne
    have h_V_b_pow_ne : V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl b w))^n ≠ 0 :=
      pow_ne_zero _ h_V_b_ne
    -- V (r w) = V (c w lift) / V (b w lift) ^ n.
    have h_V_r : V (r q.1) =
        V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl c q.1)) /
          V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl b q.1))^n := by
      show V (r w) = _
      rw [h_r_eq, map_div₀, map_pow]
    rw [h_V_r]
    -- Now: (1/2)^max ≤ V(c) / V(b)^n. Since V(b)^n ≤ 1, V(c)/V(b)^n ≥ V(c).
    have h_Vbpow_le : V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl b q.1))^n ≤ 1 :=
      pow_le_one₀ zero_le' h_vbw_le_one
    have h_Vc_le_div :
        V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl c q.1)) ≤
        V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl c q.1)) /
          V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl b q.1))^n := by
      rw [le_div_iff₀ (lt_of_le_of_ne zero_le' (Ne.symm h_V_b_pow_ne))]
      calc V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl c q.1)) *
              V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl b q.1)) ^ n
          ≤ V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl c q.1)) * 1 := by
            exact mul_le_mul_of_nonneg_left h_Vbpow_le zero_le'
        _ = V ((algebraMap (Ax q.1) (FractionRing (Ax q.1))) (iA.toSpring.incl c q.1)) := mul_one _
    have h_le2 : (1/2 : NNRat) ^ (max N1 N2) ≤ (1/2 : NNRat) ^ N2 :=
      pow_le_pow_of_le_one h_half_nn h_half_le_one (le_max_right _ _)
    exact h_le2.trans (h_bound_c.trans h_Vc_le_div)


end

section
/- Natural language: Let $(X,\{A_x\},A),v$ be an indexed spring. Let $a,b\in A$ with $z(b)\subseteq
   z(a)$. Assume that for every $p=(y,x)\in\sigma(X)$ with $a(y)\neq 0$:
   \begin{enumerate}
   \item $v_p(b)\geq v_p(a)$;
   \item if $v_p(b)=v_p(a)$, then $b(x)\neq 0$.
   \end{enumerate}
   Then $\{a/b\}$ induces a $v$-extension of $\mathbf{A}$.
   Set $C := A[\{a/b\}]$ (the subring of $\Pi_x A_x^*$ generated by $A\cup\{a/b\}$,
   \autoref{def:AdjoinSubring}). We must show: (I) $(X,\{c(x)\mid c\in C\}_{x\in X}, C)$ is a
   spring, i.e.\ $d(r)$ is compact open in the original topology for every $r\in C$; (II) the family
   $\{v_p\}$ remains an index on this new spring (\autoref{def:VExtension}, \autoref{def:Index}).

   \textbf{Reduction to polynomials in $a/b$.} Every $r\in C$ can be written
   $r=\sum_{i=0}^{n}a_i(a/b)^{i}$ with $a_0,\ldots,a_n\in A$
   (\autoref{aux:adjoinSubring_polynomial_form}). Fix such $r,n,(a_i)$; set $c:=b^n\cdot
   r=\sum_{i=0}^n a_i a^i b^{n-i}\in A$. Three observations:
   \begin{itemize}
   \item \autoref{aux:induceExt_dOfR_eq}: $d(r) = (d(a_0) \cap z(a)) \cup (d(c) \cap d(a))$.
   \item \autoref{aux:induceExt_zOfR_eq_a} and \autoref{aux:induceExt_zOfR_eq_b}: $z(r)$ has two
   equivalent decompositions in terms of $(z(a),d(a))$ and $(z(b),d(b))$ respectively.
   \end{itemize}

   \textbf{Part (I): $d(r)$ is open and compact in the original topology.} This is exactly
   \autoref{aux:induceExt_C_dOfR_isCompactOpen}, whose proof uses patch-compactness
   (\autoref{aux:patch_topology_compact}) and \autoref{aux:MemPatCl} (specialisation
   characterisation of original-closure for patch-closed sets), together with the
   specialisation-closure of $z(r)$ (\autoref{aux:induceExt_zOfR_specClosed}, the only place where
   condition (2) of the theorem enters).

   The remaining SpringTriple conditions (pointwise surjectivity onto $\{c(x)\mid c\in C\}$ and
   $d$-sets forming a basis) hold automatically: $\{c(x)\mid c\in C\} = A_x[\{(a/b)(x)\}]$ is a
   subring of $A_x^*$ containing $A_x$ (so it's an integral domain); the basis property follows from
   $d(a) = d(\mathrm{incl}_C(a))$ for every $a \in A \subseteq C$, since $\{d(a)\mid a \in A\}$ is
   already a basis for $X$.

   \textbf{Part (II): $v$ is an index on $C$.}
   \begin{itemize}
   \item \emph{Axiom 1 (each $v_p$ is a multiplicative dyadic valuation from $\{c(y)\mid c\in C\}^*
   = A_y^*$ to $\mathbb{Q}_{\geq 0}$).} Since $A_y \subseteq \{c(y)\mid c\in C\} \subseteq A_y^*$
   and $A_y^*$ is a field, the field of fractions is unchanged: $\{c(y)\mid c\in C\}^* = A_y^*$. The
   valuation $v_p$ is the very same dyadic multiplicative valuation as on $(X,\{A_x\},A)$; axiom 1
   of the original index transfers verbatim.
   \item \emph{Axiom 2 ($v_p(r) \leq 1$ with equality iff $r(x) \neq 0$, for $y \in d(r)$).} The
   inequality is \autoref{aux:induceExt_C_index_axiom2_le_one}; the equality characterization is
   \autoref{aux:induceExt_C_index_axiom2_eq_one}.
   \item \emph{Axiom 3 (uniform lower bound).} \autoref{aux:induceExt_C_index_axiom3}.
   \end{itemize}

   Tactic outline: \texttt{refine $\langle$?spring, ?index$\rangle$}; for \texttt{?spring},
   construct the SpringTriple via the constructive \texttt{SpringOfTriple} (SectionThree) — fields
   filled by \autoref{aux:induceExt_C_dOfR_isCompactOpen} plus trivial subring inclusion; for
   \texttt{?index}, refine into the three axioms and discharge with the three lemmas above.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
universe u₁ u₃

/-- **Backward direction of InduceExt.** Let `iA : IndexedSpring X A Ax` and
`a, b : A` with `z(b) ⊆ z(a)`. Assume that for every `p = (y, x) ∈ σ(X)` with
`iA.toSpring.incl a p.1 ≠ 0`:
(1) `v_p(a) ≤ v_p(b)`, and
(2) if `v_p(a) = v_p(b)` then `iA.toSpring.incl b p.2 ≠ 0`.
Then `{aOverB}` (with `aOverB := a / b` in the product field) induces a
v-extension of `iA`: (i) `Induces iA.toSpring {aOverB}`, and (ii) there is a
v-extension spring `tB` with a *single* embedding family `embB` carrying
both the v-extension's axiom-2/axiom-3 data and the realization
`embB x (tB.incl b₀ x) = aOverB x` for some `b₀ ∈ B`.

Universe note: `X`, `Ax` are bound to named universe variables `u₁`, `u₃` so
that the existential witnesses `B : Type (max u₁ u₃)` and
`Bx : X → Type (max u₁ u₃)` on the output side can be discharged with the
natural witness `↥(AdjoinSubring iA.toSpring {aOverB}) : Type (max u₁ u₃)`
and the constant family `fun _ : X => ↥(AdjoinSubring iA.toSpring {aOverB})`.
Using `Type _` / `Type*` here would introduce a fresh abstract universe
variable disjoint from `max u₁ u₃`, blocking that elaboration. -/
lemma induceExt_backward
    {X : Type u₁} {A : Type*} {Ax : X → Type u₃}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0)
    (h_cond1 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) ≤
      (iA.index.v p hp).toValuation
        (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)))
    (h_cond2 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) =
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) →
      iA.toSpring.incl b p.2 ≠ 0) :
    Induces iA.toSpring
        ({(fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
          (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))}
          : Set (∀ x, FractionRing (Ax x))) ∧
    ∃ (B : Type (max u₁ u₃)) (Bx : X → Type (max u₁ u₃))
      (_ : CommRing B) (_ : ∀ x, CommRing (Bx x)) (_ : ∀ x, IsDomain (Bx x))
      (tB : SpringTriple X B Bx)
      (_ : Extension iA.toSpring tB)
      (embB : ∀ x : X, Bx x →+* FractionRing (Ax x))
      (_ : ∀ x, Function.Injective (embB x))
      (_ : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b' : B),
            embB p.1 (tB.incl b' p.1) ≠ 0 →
            (iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1)) ≤ 1 ∧
            ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1)) = 1
              ↔ embB p.2 (tB.incl b' p.2) ≠ 0))
      (_ : ∀ b' : B, ∃ N : ℕ, 0 < N ∧
            ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
              embB p.1 (tB.incl b' p.1) ≠ 0 →
              (1/2 : NNRat) ^ N ≤
                (iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1))),
      ∃ b₀ : B, ∀ x : X, embB x (tB.incl b₀ x) =
        ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
          (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))) x := by

  -- Notation: aOverB is the pointwise quotient a/b in the product field.
  set aOverB : ∀ x, FractionRing (Ax x) :=
    (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))
    with haOverB_def
  -- The big subring C = A[{aOverB}] in the product field.
  set Csub : Subring (∀ x, FractionRing (Ax x)) := AdjoinSubring iA.toSpring {aOverB}
    with hCsub_def
  -- The pointwise-evaluation ring hom and the image subring at each x.
  let evalAt : (x : X) → (∀ y, FractionRing (Ax y)) →+* FractionRing (Ax x) :=
    fun x => Pi.evalRingHom (fun y => FractionRing (Ax y)) x
  let imgSub : (x : X) → Subring (FractionRing (Ax x)) :=
    fun x => Csub.map (evalAt x)
  -- IsDomain instance for ULift (↥(imgSub x)) via the ringEquiv.
  haveI hImgIsDom : ∀ x, IsDomain (ULift.{u₁} (↥(imgSub x))) := fun x =>
    MulEquiv.isDomain (↥(imgSub x)) (ULift.ringEquiv (R := ↥(imgSub x))).toMulEquiv
  -- The inclusion of a (subring) element of Csub evaluated at x lands in imgSub x.
  have hMemImg : ∀ (b' : ↥Csub) (x : X), b'.val x ∈ imgSub x := fun b' x =>
    ⟨b'.val, b'.prop, rfl⟩
  -- A is contained in Csub via algebraMap ∘ iA.toSpring.incl, pointwise.
  have hAMemCsub : ∀ a' : A,
      (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a' x)) ∈ Csub := by
    intro a'
    rw [hCsub_def, AdjoinSubring]
    exact Subring.subset_closure (Or.inl ⟨a', rfl⟩)
  -- Every element of Ax x is the image of some element of A under iA.toSpring.incl at x.
  -- Therefore algebraMap (Ax x) _ c ∈ imgSub x for all c : Ax x.
  have hAxInImg : ∀ (x : X) (c : Ax x),
      algebraMap (Ax x) (FractionRing (Ax x)) c ∈ imgSub x := by
    intro x c
    obtain ⟨a', ha'⟩ := iA.toSpring.eval_surjective x c
    refine ⟨fun y => algebraMap (Ax y) (FractionRing (Ax y)) (iA.toSpring.incl a' y),
      hAMemCsub a', ?_⟩
    show algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a' x) =
      algebraMap (Ax x) (FractionRing (Ax x)) c
    exact congrArg (algebraMap (Ax x) (FractionRing (Ax x))) ha'
  -- The spring triple's incl ring hom.
  let tBincl : (↥Csub) →+* (∀ x, ULift.{u₁} ↥(imgSub x)) :=
    { toFun := fun b' x => ULift.up ⟨b'.val x, hMemImg b' x⟩
      map_one' := by
        funext x
        apply ULift.ext
        apply Subtype.ext
        simp
      map_mul' := by
        intro x y
        funext z
        apply ULift.ext
        apply Subtype.ext
        simp
      map_zero' := by
        funext x
        apply ULift.ext
        apply Subtype.ext
        simp
      map_add' := by
        intro x y
        funext z
        apply ULift.ext
        apply Subtype.ext
        simp }
  -- The embedding family Bx x ↪ FractionRing (Ax x).
  let embB : ∀ x : X, ULift.{u₁} ↥(imgSub x) →+* FractionRing (Ax x) :=
    fun x => (Subring.subtype (imgSub x)).comp
      (ULift.ringEquiv.{u₃, u₁} (R := ↥(imgSub x))).toRingHom
  -- Injectivity of embB at each x: composition of two injections.
  have embB_inj : ∀ x, Function.Injective (embB x) := by
    intro x p q hpq
    -- embB x p = embB x q means (p.down.val) = (q.down.val) in FractionRing.
    have h1 : p.down.val = q.down.val := hpq
    have h2 : p.down = q.down := Subtype.ext h1
    exact ULift.ext _ _ h2
  -- Compactness for any r ∈ Csub: the set {x | r x ≠ 0} is open + compact.
  have hCsub_dOfR : ∀ (r : ∀ x, FractionRing (Ax x)), r ∈ Csub →
      IsOpen { x : X | r x ≠ 0 } ∧ IsCompact { x : X | r x ≠ 0 } := by
    intro r hr
    obtain ⟨n, coeff, hr_poly⟩ := adjoinSubring_polynomial_form iA.toSpring aOverB r hr
    set cA : A := ∑ i ∈ Finset.range (n + 1), coeff i * a ^ i * b ^ (n - i) with hcA_def
    have hcA : iA.toSpring.incl cA = ∑ i ∈ Finset.range (n + 1),
        iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i) := by
      simp [hcA_def, map_sum, map_mul, map_pow]
    exact induceExt_C_dOfR_isCompactOpen iA a b h_zb_sub_za h_cond1 h_cond2
      n coeff r hr_poly cA hcA
  -- The spring triple structure on Csub.
  let tB : SpringTriple X ↥Csub (fun x => ULift.{u₁} ↥(imgSub x)) :=
  { incl := tBincl
    incl_injective := by
      intro p q hpq
      apply Subtype.ext
      funext x
      have hx : (ULift.up (α := ↥(imgSub x)) ⟨p.val x, hMemImg p x⟩) =
                (ULift.up (α := ↥(imgSub x)) ⟨q.val x, hMemImg q x⟩) := congrFun hpq x
      have h1 := congrArg ULift.down hx
      exact congrArg Subtype.val h1
    eval_surjective := by
      intro x c
      obtain ⟨r, hrC, hrEq⟩ := (Subring.mem_map).1 c.down.prop
      refine ⟨⟨r, hrC⟩, ?_⟩
      apply ULift.ext
      apply Subtype.ext
      exact hrEq
    d_isOpen_isCompact := by
      intro b'
      have heq : { x : X | tBincl b' x ≠ 0 } = { x : X | b'.val x ≠ 0 } := by
        ext x
        constructor
        · intro hne hzero
          apply hne
          show (ULift.up (α := ↥(imgSub x)) ⟨b'.val x, hMemImg b' x⟩) = 0
          apply ULift.ext
          apply Subtype.ext
          exact hzero
        · intro hne (hzero : (ULift.up (α := ↥(imgSub x))
              ⟨b'.val x, hMemImg b' x⟩) = 0)
          apply hne
          have h0 := congrArg ULift.down hzero
          exact congrArg Subtype.val h0
      rw [heq]
      exact hCsub_dOfR b'.val b'.prop
    d_isTopologicalBasis := by
      refine TopologicalSpace.IsTopologicalBasis.of_isOpen_of_subset
        ?_ iA.toSpring.d_isTopologicalBasis ?_
      · rintro U ⟨b', rfl⟩
        have heq : { x : X | tBincl b' x ≠ 0 } = { x : X | b'.val x ≠ 0 } := by
          ext x
          constructor
          · intro hne hzero
            apply hne
            show (ULift.up (α := ↥(imgSub x)) ⟨b'.val x, hMemImg b' x⟩) = 0
            apply ULift.ext; apply Subtype.ext; exact hzero
          · intro hne (hzero : (ULift.up (α := ↥(imgSub x))
                ⟨b'.val x, hMemImg b' x⟩) = 0)
            apply hne
            have h0 := congrArg ULift.down hzero
            exact congrArg Subtype.val h0
        rw [heq]
        exact (hCsub_dOfR b'.val b'.prop).1
      · rintro U ⟨a', rfl⟩
        let aCsub : ∀ x, FractionRing (Ax x) :=
          fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a' x)
        have haMem : aCsub ∈ Csub := hAMemCsub a'
        refine ⟨⟨aCsub, haMem⟩, ?_⟩
        ext x
        simp only [Set.mem_setOf_eq]
        constructor
        -- mp: iA.toSpring.incl a' x ≠ 0 → tBincl ≠ 0
        · intro hne (habs : (ULift.up (α := ↥(imgSub x))
              ⟨aCsub x, hMemImg ⟨aCsub, haMem⟩ x⟩) = 0)
          apply hne
          have h0 := congrArg ULift.down habs
          have h1 : aCsub x = 0 := congrArg Subtype.val h0
          have h2 : algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a' x) = 0 := h1
          exact (IsFractionRing.injective (Ax x) (FractionRing (Ax x))) (by simpa using h2)
        -- mpr: tBincl ≠ 0 → iA.toSpring.incl a' x ≠ 0
        · intro hne (habs : iA.toSpring.incl a' x = 0)
          apply hne
          show (ULift.up (α := ↥(imgSub x))
              ⟨aCsub x, hMemImg ⟨aCsub, haMem⟩ x⟩) = 0
          apply ULift.ext; apply Subtype.ext
          show aCsub x = 0
          show algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a' x) = 0
          rw [habs]; simp }
  -- The inclusion Ax x →+* imgSub x via algebraMap and the membership proof.
  let inclAxImg : ∀ x : X, Ax x →+* ↥(imgSub x) := fun x =>
    (algebraMap (Ax x) (FractionRing (Ax x))).codRestrict (imgSub x) (hAxInImg x)
  -- The full inclAB x : Ax x →+* ULift (↥(imgSub x)).
  let inclAB : ∀ x : X, Ax x →+* ULift.{u₁} ↥(imgSub x) := fun x =>
    ((ULift.ringEquiv.{u₃, u₁} (R := ↥(imgSub x))).symm.toRingHom).comp (inclAxImg x)
  refine ⟨?_induces, ?_vext⟩
  · -- Induces.
    intro r hr
    exact hCsub_dOfR r hr
  · -- V-extension witness construction.
    refine ⟨↥Csub, fun x => ULift.{u₁} (↥(imgSub x)), inferInstance, inferInstance,
      hImgIsDom, tB, ?ext, embB, embB_inj, ?ax2, ?ax3, ?b0⟩
    · -- Extension.
      refine ⟨inclAB, embB, ?_, embB_inj, ?_⟩
      · -- inclAB injective at each x.
        intro x
        intro p q hpq
        have h1 : inclAxImg x p = inclAxImg x q :=
          (ULift.ringEquiv.{u₃, u₁} (R := ↥(imgSub x))).symm.injective hpq
        have h2 : algebraMap (Ax x) (FractionRing (Ax x)) p =
                  algebraMap (Ax x) (FractionRing (Ax x)) q := by
          have := congrArg Subtype.val h1
          exact this
        exact (IsFractionRing.injective (Ax x) (FractionRing (Ax x))) h2
      · -- Compatibility: (embB x).comp (inclAB x) = algebraMap.
        intro x
        ext c
        show (Subring.subtype (imgSub x))
          ((ULift.ringEquiv.{u₃, u₁} (R := ↥(imgSub x)))
            (((ULift.ringEquiv.{u₃, u₁} (R := ↥(imgSub x))).symm) (inclAxImg x c))) =
          algebraMap (Ax x) (FractionRing (Ax x)) c
        rw [RingEquiv.apply_symm_apply]
        rfl
    · -- Axiom 2.
      intro p hp b' hne
      obtain ⟨n, coeff, hr_poly⟩ :=
        adjoinSubring_polynomial_form iA.toSpring aOverB b'.val b'.prop
      set cA : A := ∑ i ∈ Finset.range (n + 1), coeff i * a ^ i * b ^ (n - i) with hcA_def
      have hcA : iA.toSpring.incl cA = ∑ i ∈ Finset.range (n + 1),
          iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i) := by
        simp [hcA_def, map_sum, map_mul, map_pow]
      have hEmbVal : ∀ x, embB x (tB.incl b' x) = b'.val x := fun _ => rfl
      have hne' : b'.val p.1 ≠ 0 := by rw [← hEmbVal]; exact hne
      refine ⟨?_, ?_⟩
      · rw [hEmbVal]
        exact induceExt_C_index_axiom2_le_one iA a b h_zb_sub_za h_cond1 h_cond2
          n coeff b'.val hr_poly cA hcA p hp hne'
      · rw [hEmbVal, hEmbVal]
        exact induceExt_C_index_axiom2_eq_one iA a b h_zb_sub_za h_cond1 h_cond2
          n coeff b'.val hr_poly cA hcA p hp hne'
    · -- Axiom 3.
      intro b'
      obtain ⟨n, coeff, hr_poly⟩ :=
        adjoinSubring_polynomial_form iA.toSpring aOverB b'.val b'.prop
      set cA : A := ∑ i ∈ Finset.range (n + 1), coeff i * a ^ i * b ^ (n - i) with hcA_def
      have hcA : iA.toSpring.incl cA = ∑ i ∈ Finset.range (n + 1),
          iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i) := by
        simp [hcA_def, map_sum, map_mul, map_pow]
      obtain ⟨N, hN_pos, hN⟩ :=
        induceExt_C_index_axiom3 iA a b h_zb_sub_za n coeff b'.val hr_poly cA hcA
      refine ⟨N, hN_pos, ?_⟩
      intro p hp hne
      have hEmbVal : ∀ x, embB x (tB.incl b' x) = b'.val x := fun _ => rfl
      have hne' : b'.val p.1 ≠ 0 := by rw [← hEmbVal]; exact hne
      rw [hEmbVal]
      exact hN p hp hne'
    · -- Realization b₀ = aOverB.
      have haOverB_mem : aOverB ∈ Csub := by
        rw [hCsub_def, AdjoinSubring]
        exact Subring.subset_closure (Or.inr rfl)
      refine ⟨⟨aOverB, haOverB_mem⟩, ?_⟩
      intro x
      rfl


end

section
/- Natural language: Let $(X,\{A_x\},A),v$ be an indexed spring (in the sense of
   \autoref{def:IndexedSpring}). Let $a$ and $b$ be elements of $A$ such that $z(b)\subseteq{z}(a)$,
   and let $a/b\in\Pi_{x\in{X}}A_x^*$ denote the pointwise quotient (with the convention $a(x)/0=0$
   on $z(b)$, exploiting that each $A_x^*$ is a field). Then $\{a/b\}$ induces a $v$-extension of
   $\mathbf{A}$ (in the sense of \autoref{def:Induces} and \autoref{def:VExtension}) if and only if
   for any $p=(y,x)\in\sigma(X)$ with $a(y)\neq 0$, the following hold:
   \begin{enumerate}
   \item $v_p(b)\geq v_p(a)$;
   \item if $v_p(b)=v_p(a)$, then $b(x)\neq 0$.
   \end{enumerate}
   We prove the two implications separately.

   **Forward direction ($\Rightarrow$).** See \autoref{aux:induceExt_forward}: assuming $\{a/b\}$
   induces a $v$-extension, both conditions are extracted from $v_p(a/b)\leq 1$ (axiom 2 of indices
   applied to the extended index) using the pointwise identity $a=(a/b)\cdot b$ (which holds because
   $z(b)\subseteq z(a)$) and multiplicativity of $v_p$.

   **Backward direction ($\Leftarrow$).** See \autoref{aux:induceExt_backward}: assuming both
   conditions, we construct the extended spring $C=A[\{a/b\}]$ and verify the three axioms of an
   index on it, with the bulk of the work being closure of $z(r)$ under specialisation, which is
   exactly where condition (2) is used.

   Tactic outline: `exact ⟨aux:induceExt_forward …, aux:induceExt_backward …⟩` (the parent statement
   is the iff `induces ↔ conditions`).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
universe u₁ u₃

/-- **InduceExt (root theorem).** Let `iA : IndexedSpring X A Ax` (so $(X, \{A_x\}, A)$
is a spring with an index $v$). Let $a, b \in A$ with $z(b) \subseteq z(a)$. Then
`{aOverB}` (with `aOverB := a / b` in the product field) induces a v-extension
of `iA` if and only if for every `p = (y, x) ∈ σ(X)` with
`iA.toSpring.incl a p.1 ≠ 0`:
(1) `v_p(b) ≥ v_p(a)`, and
(2) if `v_p(b) = v_p(a)` then `iA.toSpring.incl b p.2 ≠ 0`.

The Lean encoding of "induces a v-extension" inlines `VExtension`'s data so
that its embedding family `embB` is the *same* binder that witnesses the
b₀-realization `embB x (tB.incl b₀ x) = (a/b) x` — this identification is
essential for the forward direction to use the v-extension's valuation
bounds on `a/b` itself. The `def:VExtension` bundle is retained for use
elsewhere; the merged form below is the encoding the InduceExt iff uses.

Universe note: `X`, `Ax` are bound to named universe variables `u₁`, `u₃` so
that the LHS existential's witnesses `B : Type (max u₁ u₃)` and
`Bx : X → Type (max u₁ u₃)` agree, in the backward (mpr) direction, with the
output universes of `aux:induceExt_backward`. Using `Type _` / `Type*` here
would introduce a fresh abstract universe variable disjoint from
`max u₁ u₃`, blocking that composition. -/
theorem InduceExt
    {X : Type u₁} {A : Type*} {Ax : X → Type u₃}
    [TopologicalSpace X] [SpectralSpace X]
    [CommRing A] [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (h_zb_sub_za : ∀ x : X, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0) :
    (Induces iA.toSpring
        ({(fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
          (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))}
          : Set (∀ x, FractionRing (Ax x))) ∧
      ∃ (B : Type (max u₁ u₃)) (Bx : X → Type (max u₁ u₃))
        (_ : CommRing B) (_ : ∀ x, CommRing (Bx x)) (_ : ∀ x, IsDomain (Bx x))
        (tB : SpringTriple X B Bx)
        (_ : Extension iA.toSpring tB)
        (embB : ∀ x : X, Bx x →+* FractionRing (Ax x))
        (_ : ∀ x, Function.Injective (embB x))
        (_ : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b' : B),
              embB p.1 (tB.incl b' p.1) ≠ 0 →
              (iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1)) ≤ 1 ∧
              ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1)) = 1
                ↔ embB p.2 (tB.incl b' p.2) ≠ 0))
        (_ : ∀ b' : B, ∃ N : ℕ, 0 < N ∧
              ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
                embB p.1 (tB.incl b' p.1) ≠ 0 →
                (1/2 : NNRat) ^ N ≤
                  (iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1))),
        ∃ b₀ : B, ∀ x : X, embB x (tB.incl b₀ x) =
          ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x)) /
            (fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl b x))) x)
    ↔
    (∀ (p : X × X) (hp : p ∈ SigmaSpec X), iA.toSpring.incl a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) ≤
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) ∧
      ((iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a p.1)) =
        (iA.index.v p hp).toValuation
          (algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl b p.1)) →
      iA.toSpring.incl b p.2 ≠ 0)) := by

  constructor
  · rintro ⟨h_induces, h_vext⟩
    exact induceExt_forward iA a b h_zb_sub_za h_induces h_vext
  · intro h
    exact induceExt_backward iA a b h_zb_sub_za
      (fun p hp ha => (h p hp ha).1) (fun p hp ha => (h p hp ha).2)


end
