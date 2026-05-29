import Hochster.SectionFour

section
/- Natural language: Let $(X, \{A_x\}, A)$ be a spring (in the sense of \autoref{def:SpringTriple}).
   We say $(X, \{A_x\}, A)$ is \underline{simple} if there exists an integral domain $R$ such that
   \begin{enumerate}
   \item $A_x$ is a subring of $R$ for every $x \in X$;
   \item the set $\{a(x) \mid x \in X\} \subseteq R$ is finite (in the sense of
   $\operatorname{Set.Finite}$) for every $a \in A$.
   \end{enumerate}
   An indexed spring $(X, \{A_x\}, A), v$ is \underline{simple} if its underlying spring $(X,
   \{A_x\}, A)$ is simple in the above sense.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
def Simple.{w₁, w₂, w₃} {X : Type w₁} {A : Type w₂} {Ax : X → Type w₃}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) : Prop :=
  ∃ (R : Type (max w₁ w₃)) (_ : CommRing R) (_ : IsDomain R)
    (f : ∀ x, Ax x →+* R),
    (∀ x, Function.Injective (f x)) ∧
    ∀ a : A, Set.Finite (Set.range fun x => f x (t.incl a x))


end

section
/- Natural language: Let $\mathbf{A},v$ be an indexed spring (in the sense of
   \autoref{def:IndexedSpring}). We define
   \[
   G(\mathbf{A},v) \;:=\; \bigl\{ (a,b) \in A \times A \;\bigm|\; z(b) \subseteq z(a) \text{ and }
   \{a/b\} \text{ induces a } v\text{-extension of } \mathbf{A} \bigr\},
   \]
   where $a/b \in \Pi_{x \in X} A_x^*$ denotes the pointwise quotient $x \mapsto a(x)/b(x)$ in the
   product field $\Pi_x A_x^*$ (using the convention $a(x)/0 = 0$ on $z(b)$, exploiting that each
   $A_x^*$ is a field). By \autoref{InduceExt}, $(a,b) \in G(\mathbf{A},v)$ if and only if $z(b)
   \subseteq z(a)$ and the two numerical valuation conditions of \autoref{InduceExt} hold at every
   $p = (y,x) \in \sigma(X)$ with $a(y) \neq 0$. Moreover, if $(a,b) \in G(\mathbf{A},v)$, then
   $(a,b) \in G(\mathbf{A}',v)$ for any $v$-extension $\mathbf{A}'$ of $\mathbf{A}$ (the numerical
   conditions of \autoref{InduceExt} are stated in terms of $\sigma(X)$ and $v$, both of which are
   unchanged under $v$-extension). Hence, for any finite $B \subseteq G(\mathbf{A},v)$, the set
   $\{a/b \mid (a,b) \in B\}$ induces a $v$-extension of $\mathbf{A}$ (apply \autoref{InduceExt}
   iteratively).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
def GofIndexedSpring {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) :
    Set ((∀ x, FractionRing (Ax x)) × (∀ x, FractionRing (Ax x))) :=
  { p | (∀ x, p.2 x = 0 → p.1 x = 0) ∧
    ∀ (q : X × X) (hq : q ∈ SigmaSpec X), p.1 q.1 ≠ 0 →
      (iA.index.v q hq).toValuation (p.1 q.1) ≤
          (iA.index.v q hq).toValuation (p.2 q.1) ∧
      ((iA.index.v q hq).toValuation (p.1 q.1) =
            (iA.index.v q hq).toValuation (p.2 q.1) →
         p.2 q.2 ≠ 0) }


end

section
/- Natural language: Let $\mathbf{A},v$ be an indexed spring. We define a chain of indexed springs
   $\mathbf{A}^0, \mathbf{A}^1, \mathbf{A}^2, \ldots$ by recursion on $n \in \mathbb{N}$. Set
   $\mathbf{A}^0 := \mathbf{A}$. Given $\mathbf{A}^n,v$, set
   \[
   S^n \;:=\; \bigl\{ a/b \;\bigm|\; (a,b) \in G(\mathbf{A}^n, v) \bigr\} \;\subseteq\; \Pi_{x \in
   X} A_x^*,
   \]
   and let $\mathbf{A}^{n+1}$ be the $v$-extension of $\mathbf{A}^n$ induced by $S^n$, i.e.\ the
   spring $(X, \{ \{c(x) \mid c \in A^n[S^n]\} \mid x \in X\}, A^n[S^n])$ together with the index
   $v$ inherited unchanged (using \autoref{def:Induces} and \autoref{def:VExtension}). To see that
   $S^n$ does induce a $v$-extension of $\mathbf{A}^n$, observe that for any $c \in A^n[S^n]$, $c$
   belongs to $A^n[B]$ for some finite $B \subseteq S^n$ (by the construction of
   $\operatorname{Subring.closure}$ as a directed union over finite subsets), so $d(c)$ is compact
   and open in the original topology on $X$ by iterated application of \autoref{InduceExt} to the
   finitely many quotients in $B$; the equivalent characterisation in \autoref{def:Induces}
   (``$d(c)$ is compact open for every $c \in A^n[S^n]$'') then yields that $S^n$ induces an
   extension, and that this extension is in fact a $v$-extension follows from the same iterated
   application of \autoref{InduceExt} (which preserves the index $v$ at each step). We write $A^n$
   for the underlying ring of $\mathbf{A}^n$; thus $A^0 = A$ and $A^{n+1} = A^n[S^n] \subseteq
   \Pi_{x \in X} A_x^*$ for every $n \in \mathbb{N}$, and the chain is monotone: $A^n \subseteq
   A^{n+1}$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The chain $A^0 \subseteq A^1 \subseteq \cdots$ of subrings of $\prod_x \operatorname{FractionRing}(A_x)$,
    where $A^0$ is the image of $A$ under `iA.toSpring.incl` (composed with the algebra map into
    fraction rings) and $A^{n+1} = A^n[S^n]$ with $S^n = \{a/b \mid (a,b) \in G(A^n, v)\}$.

    Note: as observed in the source text, $G(\mathbf{A}^n, v) = G(\mathbf{A}, v)$ at each step,
    because the numerical conditions defining $G$ depend only on $\sigma(X)$ and the index $v$
    of the original indexed spring, both of which are unchanged under $v$-extension. We therefore
    select pairs from `GofIndexedSpring iA` that lie in $A^n \times A^n$. -/
noncomputable def IteratedExtension {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) : ℕ → Subring (∀ x, FractionRing (Ax x))
  | 0 => AdjoinSubring iA.toSpring ∅
  | n + 1 =>
      Subring.closure
        ((IteratedExtension iA n : Set (∀ x, FractionRing (Ax x))) ∪
          { q : ∀ x, FractionRing (Ax x) |
              ∃ a b : ∀ x, FractionRing (Ax x),
                a ∈ IteratedExtension iA n ∧
                b ∈ IteratedExtension iA n ∧
                (a, b) ∈ GofIndexedSpring iA ∧ q = a / b })


end

section
/- Natural language: For a directed family of subrings $(S_n)_{n \in \mathbb{N}}$ of $R$,
   $\bigsqcup_n S_n = \bigcup_n S_n$ as subsets of $R$. Mathlib's
   $\operatorname{Subring.iSup\_eq\_iUnion\_of\_directed}$ (alternatively
   $\operatorname{Subring.coe\_iSup\_of\_directed}$).
   Standard Mathlib lemma identifying a directed supremum of subrings with the set-theoretic union.
   (cf. Subring.iSup_eq_iUnion_of_directed.) Automation hint: \texttt{exact
   Subring.iSup\_eq\_iUnion\_of\_directed h\_directed}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma Subring_iSup_eq_iUnion_of_directed {R : Type*} [Ring R]
    {S : ℕ → Subring R} (hS : Directed (· ≤ ·) S) :
    ((⨆ i, S i : Subring R) : Set R) = ⋃ i, (S i : Set R) := by
                                                               exact Subring.coe_iSup_of_directed hS


end

section
/- Natural language: Let $\mathbf{A},v$ be an indexed spring and let $(A^n)_{n \in \mathbb{N}}$ be
   the chain of underlying rings from \autoref{def:IteratedExtension}, each $A^n$ regarded as a
   subring of $\Pi_{x \in X} A_x^*$. We define $M(\mathbf{A},v)$ (or simply $M(\mathbf{A})$ when $v$
   is clear from context) as the $v$-extension of $\mathbf{A}$ whose underlying subring of $\Pi_{x
   \in X} A_x^*$ is the supremum (in the complete lattice of subrings) of the chain:
   \[
   M(\mathbf{A},v).A \;:=\; \bigsqcup_{n \in \mathbb{N}} A^n \;=\; \bigcup_{n \in \mathbb{N}} A^n
   \;\subseteq\; \Pi_{x \in X} A_x^*.
   \]
   The equality $\bigsqcup_n A^n = \bigcup_n A^n$ holds because the chain $(A^n)$ is directed (in
   fact monotone), via Mathlib's $\operatorname{Subring.iSup\_eq\_iUnion\_of\_directed}$. The fibre
   rings of $M(\mathbf{A})$ at each $x \in X$ are $\{c(x) \mid c \in M(\mathbf{A}).A\}$, and the
   index $v$ extends to $M(\mathbf{A})$ because every element of $M(\mathbf{A}).A$ lies in some
   $A^n$ on which $v$ already serves as an index. That $M(\mathbf{A},v)$ is indeed a $v$-extension
   of $\mathbf{A}$ -- not merely an extension -- is the directed-union form of the iterated
   $v$-extension property of \autoref{def:IteratedExtension}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
noncomputable def M {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) : Subring (∀ x, FractionRing (Ax x)) :=
  ⨆ n : ℕ, IteratedExtension iA n


end

section
/- Natural language: Let $\mathbf{A}, v$ be an indexed spring. For every $n \in \mathbb{N}$, $A^n
   \subseteq A^{n+1}$ as subrings of $\prod_x A_x^*$.
   By construction in \autoref{def:IteratedExtension}: $A^{n+1} = A^n[S^n] =
   \operatorname{Subring.closure}(A^n \cup S^n)$, which contains $A^n$ via
   \texttt{Subring.subset\_closure} composed with \texttt{Set.subset\_union\_left}. Automation hint:
   \texttt{exact Subring.le\_closure\_of\_subset (Set.subset\_union\_left \_ \_)}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_monotone {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ) :
    IteratedExtension iA n ≤ IteratedExtension iA (n + 1) := by
                                                               intro x hx
                                                               exact Subring.subset_closure (Set.mem_union_left _ hx)


end

section
/- Natural language: Let $\mathbf{A}, v$ be an indexed spring. For $c \in \prod_x A_x^*$, $c \in
   M(\mathbf{A}, v).A$ iff there exists $n \in \mathbb{N}$ such that $c \in A^n$.
   By \autoref{def:M}, $M(\mathbf{A}, v).A = \bigsqcup_n A^n$. The chain $(A^n)$ is directed
   (monotone, by \autoref{aux:iteratedExtension_monotone}), so by
   \autoref{aux:Subring_iSup_eq_iUnion_of_directed} this supremum equals $\bigcup_n A^n$. Membership
   in the union is exactly $\exists n, c \in A^n$. Automation hint: \texttt{rw [M,
   Subring.iSup\_eq\_iUnion\_of\_directed]; simp [Set.mem\_iUnion]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma M_mem_iff_exists_n {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (c : ∀ x, FractionRing (Ax x)) :
    c ∈ M iA ↔ ∃ n : ℕ, c ∈ IteratedExtension iA n := by
                                                        have hmono := iteratedExtension_monotone iA
                                                        have hdir : Directed (· ≤ ·) (fun n => IteratedExtension iA n) := by
                                                          intro m n
                                                          refine ⟨m + n, ?_, ?_⟩
                                                          · -- m ≤ m + n
                                                            have : ∀ k, IteratedExtension iA m ≤ IteratedExtension iA (m + k) := by
                                                              intro k
                                                              induction k with
                                                              | zero => exact le_refl _
                                                              | succ k ih => exact ih.trans (hmono (m + k))
                                                            exact this n
                                                          · have : ∀ k, IteratedExtension iA n ≤ IteratedExtension iA (n + k) := by
                                                              intro k
                                                              induction k with
                                                              | zero => exact le_refl _
                                                              | succ k ih => exact ih.trans (hmono (n + k))
                                                            have h2 := this m
                                                            rw [Nat.add_comm n m] at h2
                                                            exact h2
                                                        constructor
                                                        · intro hc
                                                          have hset := Subring_iSup_eq_iUnion_of_directed hdir
                                                          have hm : c ∈ ((M iA : Subring _) : Set _) := hc
                                                          show ∃ n, c ∈ IteratedExtension iA n
                                                          have : c ∈ ⋃ i, ((IteratedExtension iA i : Subring _) : Set _) := hset ▸ hm
                                                          simpa [Set.mem_iUnion] using this
                                                        · rintro ⟨n, hn⟩
                                                          have hle : IteratedExtension iA n ≤ M iA := le_iSup (fun i => IteratedExtension iA i) n
                                                          exact hle hn


end

section
/- Natural language: Given $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$ and $x \in X$, the fibre
   $\mathrm{MFibre}_{iA}\,x$ is the subring of $\mathrm{FractionRing}(A_x)$ given by the image of
   $M(\mathbf{A})$ under the $x$-coordinate evaluation: $\mathrm{MFibre}_{iA}\,x :=
   ((\mathrm{Pi.evalRingHom}\,\_\,x).\mathrm{comp}\,(M\,iA).\mathrm{subtype}).\mathrm{range}$. Pure
   data; no proof obligation.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
noncomputable def MFibre {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (x : X) : Subring (FractionRing (Ax x)) :=
  ((Pi.evalRingHom (fun y => FractionRing (Ax y)) x).comp (M iA).subtype).range


end

section
/- Natural language: Given $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$, the structure ring homomorphism
   $\mathrm{MSpringTriple\_incl}\,iA : \uparrow(M\,iA) \to \prod_x
   \uparrow(\mathrm{MFibre}_{iA}\,x)$ sending $m$ to the tuple of coordinate values with the obvious
   range witness. Built as $\mathrm{Pi.ringHom}\,(\lambda x.\
   ((\mathrm{Pi.evalRingHom}\,\_\,x).\mathrm{comp}\,(M\,iA).\mathrm{subtype}).\mathrm{rangeRestrict})$.
   No proof obligation; the definition is \texttt{noncomputable} because it depends on the
   \texttt{noncomputable} definition of $M$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
noncomputable def MSpringTriple_incl {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) :
    (M iA) →+* ∀ x, (MFibre iA x) :=
  Pi.ringHom (fun x =>
    ((Pi.evalRingHom (fun y => FractionRing (Ax y)) x).comp (M iA).subtype).rangeRestrict)


end

section
/- Natural language: Given $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$, the ring homomorphism
   $\mathrm{MSpringTriple\_incl}\,iA$ is injective as a function.
   Unfold $\mathrm{MSpringTriple\_incl}$ as $\mathrm{Pi.ringHom}\,(\lambda x.\
   (\ldots).\mathrm{rangeRestrict})$. Two elements $m, m' \in \uparrow(M\,iA)$ are mapped to equal
   tuples iff for every $x$, $(m : \forall y, \mathrm{FractionRing}(A_y))\,x = (m' : \ldots)\,x$
   (passing through $\mathrm{Subtype.ext}$ on the codomain fibres, since the subtype map is
   injective). By function extensionality the underlying tuples are equal, then
   $\mathrm{Subtype.ext}$ on the domain gives $m = m'$. Automation hint: \texttt{intro m m' h; ext
   x; have := congrArg Subtype.val (congrFun h x); simpa [MSpringTriple\_incl, Pi.ringHom,
   RingHom.rangeRestrict] using this}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma MSpringTriple_incl_injective {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) :
    Function.Injective (MSpringTriple_incl iA) := by
                                                    intro m m' h
                                                    apply Subtype.ext
                                                    funext x
                                                    have hx : (MSpringTriple_incl iA m) x = (MSpringTriple_incl iA m') x := by rw [h]
                                                    have hv : ((MSpringTriple_incl iA m) x).val = ((MSpringTriple_incl iA m') x).val :=
                                                      congrArg Subtype.val hx
                                                    simp only [MSpringTriple_incl, Pi.ringHom_apply, RingHom.coe_rangeRestrict,
                                                      RingHom.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype] at hv
                                                    exact hv


end

section
/- Natural language: Given $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$, for every $x \in X$ the
   composition $(\mathrm{Pi.evalRingHom}\,\_\,x).\mathrm{comp}\,(\mathrm{MSpringTriple\_incl}\,iA)$
   is surjective onto $\mathrm{MFibre}_{iA}\,x$, i.e.\ for every $c \in \mathrm{MFibre}_{iA}\,x$
   there exists $m \in \uparrow(M\,iA)$ with $(\mathrm{MSpringTriple\_incl}\,iA)\,m\,x = c$.
   Immediate from the definition of $\mathrm{MFibre}$ as a $.\mathrm{range}$: every $c \in
   \mathrm{MFibre}_{iA}\,x$ is by definition
   $((\mathrm{Pi.evalRingHom}\,\_\,x).\mathrm{comp}\,(M\,iA).\mathrm{subtype})\,m$ for some $m \in
   \uparrow(M\,iA)$. The composed map agrees with $(\mathrm{MSpringTriple\_incl}\,iA)\,m\,x$ at the
   level of $\mathrm{FractionRing}(A_x)$-values (both unwrap to $(m : \forall y, \ldots)\,x$); the
   subtype witness is the same by construction. Automation hint: \texttt{intro x c; obtain
   $\langle$m, hm$\rangle$ := c.2; exact $\langle$m, Subtype.ext hm$\rangle$}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma MSpringTriple_eval_surjective {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (x : X) :
    Function.Surjective (fun m : M iA => MSpringTriple_incl iA m x) := by
                                                                         intro c
                                                                         obtain ⟨m, hm⟩ := c.2
                                                                         exact ⟨m, Subtype.ext hm⟩


end

section
/- Natural language: For any spring triple $t : \mathrm{SpringTriple}\ X\ A\ Ax$, $\mathrm{Induces}\
   t\ \emptyset$ holds: the empty set induces (the trivial) extension of $t$.
   Unfold $\mathrm{Induces}$. The relevant ring is $\mathrm{AdjoinSubring}\ t\ \emptyset$, whose
   underlying set is the range of $\varphi : A \to \prod_x \mathrm{FractionRing}(A_x)$,
   $\varphi\,a_0 := \mathrm{algebraMap} \circ t.\mathrm{incl}\,a_0$ — the image of $A$ under the
   canonical embedding into the fraction-ring product. For every $c \in \mathrm{AdjoinSubring}\ t\
   \emptyset$, write $c = \varphi\,a_0$ for some $a_0 \in A$ (via $\mathrm{Subring.closure\_le}$
   applied to the trivial generating set $\mathrm{Set.range}\ \varphi \cup \emptyset =
   \mathrm{Set.range}\ \varphi$ — exactly mirroring the witness-extraction step from the verified
   proof of $\mathrm{aux:iteratedExtension\_axiom3\_zero}$). Then $d(c) = \{x \mid c\,x \neq 0\} =
   \{x \mid t.\mathrm{incl}\,a_0\,x \neq 0\} = d(a_0)$, which is open and compact by
   $t.d\_\mathrm{isOpen}\_\mathrm{isCompact}\,a_0$. Automation hint: \texttt{intro c hc; have : c
   $\in$ $\varphi$.range := \ldots; rcases this with $\langle$a0, rfl$\rangle$; exact
   t.d\_isOpen\_isCompact a0}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma Induces_empty {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) :
    Induces t ∅ := by
                     intro c hc
                     -- AdjoinSubring t ∅ = Subring.closure (Set.range φ ∪ ∅) = Subring.closure (Set.range φ)
                     -- where φ a x = algebraMap _ _ (t.incl a x).  φ is a ring hom (composition of t.incl
                     -- with the pointwise algebraMap), so Subring.closure of its range equals its range.
                     -- Define φ as a RingHom:
                     let φ : A →+* (∀ x, FractionRing (Ax x)) :=
                       (Pi.ringHom fun x => (algebraMap (Ax x) (FractionRing (Ax x))).comp
                         ((Pi.evalRingHom Ax x).comp t.incl))
                     have hφ : ∀ a x, φ a x = algebraMap (Ax x) (FractionRing (Ax x)) (t.incl a x) := by
                       intro a x; rfl
                     have hrange : (Set.range fun (a : A) x => algebraMap (Ax x) (FractionRing (Ax x))
                         (t.incl a x)) = Set.range (φ : A → _) := by
                       rfl
                     -- AdjoinSubring t ∅ ⊆ φ.range
                     have hsub : AdjoinSubring t ∅ ≤ φ.range := by
                       unfold AdjoinSubring
                       rw [Set.union_empty]
                       rw [hrange]
                       rw [← RingHom.coe_range]
                       exact Subring.closure_le.mpr (by intro x hx; exact hx)
                     obtain ⟨a, rfl⟩ := hsub hc
                     -- Now goal: IsOpen {x | φ a x ≠ 0} ∧ IsCompact {x | φ a x ≠ 0}
                     have hne : ∀ x, (φ a x ≠ 0) ↔ (t.incl a x ≠ 0) := by
                       intro x
                       rw [hφ a x]
                       constructor
                       · intro h hz; apply h; rw [hz]; exact (algebraMap _ _).map_zero
                       · intro h hz; apply h
                         exact (FaithfulSMul.algebraMap_injective (Ax x) (FractionRing (Ax x)))
                           (by rw [hz, (algebraMap _ _).map_zero])
                     have hset : {x | φ a x ≠ 0} = {x | t.incl a x ≠ 0} := by
                       ext x; exact hne x
                     rw [hset]
                     exact t.d_isOpen_isCompact a


end

section
/- Natural language: Let $t : \mathrm{SpringTriple}\ X\ A\ Ax$ be a spring triple on a spectral
   space $X$. Define the predicate $P : A \to \mathrm{Prop}$ by $P(m) := \mathrm{IsOpen}\ d(m)
   \wedge \mathrm{IsCompact}\ d(m) \wedge \mathrm{IsClosed}\ z(m)$ in the patch topology
   $\mathrm{patchTopology}\ X$, where $d(m) = \{x \mid t.\mathrm{incl}\ m\ x \neq 0\}$ and $z(m) =
   d(m)^c$. Then: $P(0)$, $P(1)$, and for all $m_1, m_2 \in A$, $P(m_1) \wedge P(m_2)$ implies
   $P(m_1 + m_2)$, $P(m_1 \cdot m_2)$, $P(-m_1)$.
   Each case reduces to the underlying $A$-element via $t.d\_\mathrm{isOpen}\_\mathrm{isCompact}$
   for open+compactness, and to $\mathrm{aux:patchTopology\_zOfA\_isClosed}$ (SectionFour, pinned)
   for patch-closedness of $z(\cdot)$. Constants: $d(0) = \emptyset$, $d(1) = X$ (both open+compact
   in the spectral space, $z(\cdot)$ patch-closed). Product: $d(m_1 m_2) = d(m_1) \cap d(m_2)$ since
   each $A_x$ is a domain; openness from $\mathrm{IsOpen.inter}$, compactness from
   $\mathrm{IsCompact.inter}$ under $[\mathrm{QuasiSeparatedSpace}\ X]$ (spectral $\Rightarrow$
   quasi-separated). Alternatively for $d(m_1 m_2)$ use $t.d\_\mathrm{isOpen}\_\mathrm{isCompact}\
   (m_1 m_2)$ directly; $z(m_1 m_2) = z(m_1) \cup z(m_2)$, patch-closed via
   $\mathrm{IsClosed.union}$. Negation: $d(-m) = d(m)$, $z(-m) = z(m)$ — verbatim transfer. Sum: use
   $t.d\_\mathrm{isOpen}\_\mathrm{isCompact}\ (m_1 + m_2)$ directly for open+compactness of
   $d(m_1+m_2)$; patch-closedness of $z(m_1+m_2)$ via $\mathrm{aux:patchTopology\_zOfA\_isClosed}$
   applied to $m_1+m_2 \in A$. (The set-algebraic inclusion $d(m_1+m_2) \subseteq d(m_1) \cup
   d(m_2)$ is not needed when the SpringTriple axiom gives open+compactness directly; mention only
   as a sanity-check.) Automation hint: \texttt{refine $\langle$?\_, ?\_, ?\_, ?\_, ?\_$\rangle$ <;>
   [\ldots simp [\ldots], exact t.d\_isOpen\_isCompact \_, exact patchTopology\_zOfA\_isClosed \_,
   \ldots]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma dSet_pset_closedUnderRingOps {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) :
    let P : A → Prop := fun m =>
      IsOpen {x | t.incl m x ≠ 0} ∧
      IsCompact {x | t.incl m x ≠ 0} ∧
      @IsClosed X (patchTopology X) {x | t.incl m x = 0}
    P 0 ∧ P 1 ∧
      (∀ m₁ m₂ : A, P m₁ → P m₂ → P (m₁ + m₂)) ∧
      (∀ m₁ m₂ : A, P m₁ → P m₂ → P (m₁ * m₂)) ∧
      (∀ m : A, P m → P (-m)) := by
                                   intro P
                                   refine ⟨?_, ?_, ?_, ?_, ?_⟩
                                   · exact ⟨(t.d_isOpen_isCompact 0).1, (t.d_isOpen_isCompact 0).2,
                                       patchTopology_zOfA_isClosed t 0⟩
                                   · exact ⟨(t.d_isOpen_isCompact 1).1, (t.d_isOpen_isCompact 1).2,
                                       patchTopology_zOfA_isClosed t 1⟩
                                   · intro m₁ m₂ _ _
                                     exact ⟨(t.d_isOpen_isCompact (m₁ + m₂)).1, (t.d_isOpen_isCompact (m₁ + m₂)).2,
                                       patchTopology_zOfA_isClosed t (m₁ + m₂)⟩
                                   · intro m₁ m₂ _ _
                                     exact ⟨(t.d_isOpen_isCompact (m₁ * m₂)).1, (t.d_isOpen_isCompact (m₁ * m₂)).2,
                                       patchTopology_zOfA_isClosed t (m₁ * m₂)⟩
                                   · intro m _
                                     exact ⟨(t.d_isOpen_isCompact (-m)).1, (t.d_isOpen_isCompact (-m)).2,
                                       patchTopology_zOfA_isClosed t (-m)⟩


end

section
/- Natural language: Let $\mathbf{A}, v$ be an indexed spring. Then $A^0 = A$ as subrings of
   $\prod_x A_x^*$.
   By definition of $\mathbf{A}^0 := \mathbf{A}$ in \autoref{def:IteratedExtension}. Automation
   hint: \texttt{rfl} or \texttt{simp [IteratedExtension]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_zero {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) :
    IteratedExtension iA 0 = AdjoinSubring iA.toSpring ∅ := by rfl


end

section
/- Natural language: Transitivity of $\mathrm{Extension}$ along a v-extension tower. Let $iA :
   \mathrm{IndexedSpring}\,X\,A\,Ax$ and let $tB : \mathrm{SpringTriple}\,X\,B\,Bx$, $tC :
   \mathrm{SpringTriple}\,X\,C\,Cx$ be spring triples. If $h_{\mathrm{ext}1} :
   \mathrm{Extension}\,iA.\mathrm{toSpring}\,tB$ and $h_{\mathrm{ext}2} :
   \mathrm{Extension}\,tB\,tC$, then $\mathrm{Extension}\,iA.\mathrm{toSpring}\,tC$ holds. This is
   the structural lemma needed to combine two successive v-extensions into a v-extension of $iA$ —
   the embedding-family and axiom-2/axiom-3 data transfer trivially once the underlying extension
   chain is established.
   The extension data is pointwise: an extension witnesses $A_x \subseteq B_x \subseteq A_x^*$ via
   two injective ring homs whose composite is the algebra map. Given extensions $iA \to tB$ and $tB
   \to tC$, define the inclusion $Ax\,x \to Cx\,x$ as the composite of the two inclusions, and the
   inclusion $Cx\,x \to \mathrm{FractionRing}(Ax\,x)$ via the existing $Bx\,x \to
   \mathrm{FractionRing}(Ax\,x)$ post-composed appropriately. Both injective by composition of
   injective maps; the composite-with-algebraMap identity holds by associativity. Automation hint:
   \texttt{unfold Extension; obtain $\langle$..., h1$\rangle$ := hExt1; obtain $\langle$...,
   h2$\rangle$ := hExt2; refine $\langle$..., ?_$\rangle$; ext; simp [RingHom.comp\_apply,
   *]}.</proof_text>
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_transitive {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {B : Type*} {Bx : X → Type*}
    [CommRing B] [(x : X) → CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (tB : SpringTriple X B Bx) (_hExt1 : Extension iA.toSpring tB)
    {C : Type*} {Cx : X → Type*}
    [CommRing C] [(x : X) → CommRing (Cx x)] [∀ x, IsDomain (Cx x)]
    (tC : SpringTriple X C Cx) (_hExt2 : Extension tB tC) :
    Extension iA.toSpring tC := by
                                  obtain ⟨inclAB, inclBFracA, hAB_inj, hBFracA_inj, hAB_comp⟩ := _hExt1
                                  obtain ⟨inclBC, inclCFracB, hBC_inj, hCFracB_inj, hBC_comp⟩ := _hExt2
                                  refine ⟨fun x => (inclBC x).comp (inclAB x),
                                          fun x => (IsFractionRing.lift (hBFracA_inj x)).comp (inclCFracB x),
                                          fun x => (hBC_inj x).comp (hAB_inj x),
                                          ?_, ?_⟩
                                  · intro x
                                    simp only [RingHom.coe_comp]
                                    exact ((IsFractionRing.lift (hBFracA_inj x)).injective).comp (hCFracB_inj x)
                                  intro x
                                  ext a
                                  have h2 := congrArg (fun (f : Bx x →+* FractionRing (Bx x)) => f (inclAB x a)) (hBC_comp x)
                                  simp only [RingHom.comp_apply] at h2 ⊢
                                  rw [h2, IsFractionRing.lift_algebraMap]
                                  have h1 := congrArg (fun (f : Ax x →+* FractionRing (Ax x)) => f a) (hAB_comp x)
                                  simp only [RingHom.comp_apply] at h1
                                  exact h1


end

section
/- Natural language: Lifting the V-embedding to fraction rings. Let $iA :
   \mathrm{IndexedSpring}\,X\,A\,Ax$ and let $V = \langle B, Bx, tB, h_{\mathrm{ext}}, embB,
   h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3}\rangle$ be a v-extension of $iA$. For each
   $x \in X$, the injective ring hom $embB\,x : Bx\,x \to \mathrm{FractionRing}(Ax\,x)$ extends
   uniquely to an injective ring hom $\widehat{embB}\,x : \mathrm{FractionRing}(Bx\,x) \to
   \mathrm{FractionRing}(Ax\,x)$ such that $\widehat{embB}\,x \circ
   \mathrm{algebraMap}\,(Bx\,x)\,(\mathrm{FractionRing}\,(Bx\,x)) = embB\,x$ on $Bx\,x$.
   Apply $\mathrm{IsFractionRing.lift}$ to $embB\,x : Bx\,x \to \mathrm{FractionRing}(Ax\,x)$
   together with the injectivity hypothesis $h_{\mathrm{inj}}\,x$; the target
   $\mathrm{FractionRing}(Ax\,x)$ is a field and $Bx\,x$ is a domain, so the universal property of
   localisation produces a unique ring hom $\widehat{embB}\,x$ with the required compatibility.
   Injectivity of $\widehat{embB}\,x$ follows from $\mathrm{RingHom.injective}$ applied to a lift of
   an injective ring hom into a field. Automation hint: \texttt{refine $\langle$fun x =>
   IsFractionRing.lift (\_hembB\_inj x), fun x => (IsFractionRing.lift (\_hembB\_inj x)).injective,
   fun x b => IsFractionRing.lift\_algebraMap (\_hembB\_inj x) b$\rangle$}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_lift_embB_to_fracRing.{u, v}
    {X : Type u} {A : Type*} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (_iA : IndexedSpring X A Ax)
    {B : Type (max u v)} {Bx : X → Type (max u v)}
    [CommRing B] [(x : X) → CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (_tB : SpringTriple X B Bx)
    (embB : ∀ x, Bx x →+* FractionRing (Ax x))
    (_hembB_inj : ∀ x, Function.Injective (embB x)) :
    ∃ embBhat : ∀ x, FractionRing (Bx x) →+* FractionRing (Ax x),
      (∀ x, Function.Injective (embBhat x)) ∧
      (∀ x (b : Bx x),
        embBhat x (algebraMap (Bx x) (FractionRing (Bx x)) b) = embB x b) := by
                                                                               refine ⟨fun x => IsFractionRing.lift (_hembB_inj x), ?_, ?_⟩
                                                                               · intro x
                                                                                 exact RingHom.injective _
                                                                               · intro x b
                                                                                 exact IsFractionRing.lift_algebraMap (_hembB_inj x) b


end

section
/- Natural language: A v-extension yields an indexed spring on the same $X$ with valuation
   compatibility. Let $iA$ be an indexed spring and $V$ a v-extension of $iA$ with data $(B, Bx, tB,
   embB, h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3})$. Then there exists $iB :
   \mathrm{IndexedSpring}\,X\,B\,Bx$ with $iB.\mathrm{toSpring} = tB$ such that the valuation family
   of $iB$ is compatible with $iA$ via $embB$: for every $(p, hp) \in \sigma(X)$ and $b : Bx\,p.1$,
   $(iA.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(embB\,p.1\,b) =
   (iB.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(\mathrm{algebraMap}\,(Bx\,p.1)\,(\mathrm{FractionRing}(Bx\,p.1))\,b)$.
   (Literal equality $iB.\mathrm{index} = iA.\mathrm{index}$ is not type-correct because
   $\mathrm{Index}.v$ depends on $Ax$ vs $Bx$; the compatibility statement is the precise way to
   ``share'' the valuation.) The interpretation of $v_p$ on $\mathrm{FractionRing}(Bx\,x)$ uses the
   lifted hom $\widehat{embB}\,x$ from $\mathrm{aux:vExtension\_lift\_embB\_to\_fracRing}$.
   Bundle: $tB$ is already a spring triple, $h_{\mathrm{ext}}$ provides the algebra-map
   compatibility, and $iA.\mathrm{index}$ is reused verbatim since the index $v$ depends only on $X$
   and $\sigma(X)$ — both unchanged. The valuation axioms $h_{\mathrm{ax}2}, h_{\mathrm{ax}3}$ of
   $V$ pulled along $\widehat{embB}$ exactly satisfy the IndexedSpring axioms for the new stalks
   $Bx\,x$. Automation hint: \texttt{refine $\langle$\{ toSpring := tB, index := iA.index, .. \},
   rfl, rfl$\rangle$; -- axiom transport from h\_ax2, h\_ax3 via lift\_embB}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_toIndexedSpring.{u, v}
    {X : Type u} {A : Type*} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {B : Type (max u v)} {Bx : X → Type (max u v)}
    [CommRing B] [(x : X) → CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (tB : SpringTriple X B Bx) (_hExt : Extension iA.toSpring tB)
    (embB : ∀ x, Bx x →+* FractionRing (Ax x))
    (_hembB_inj : ∀ x, Function.Injective (embB x))
    (_h_ax2 : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B),
        embB p.1 (tB.incl b p.1) ≠ 0 →
          (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
          ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
              embB p.2 (tB.incl b p.2) ≠ 0))
    (_h_ax3 : ∀ b : B, ∃ N : ℕ, 0 < N ∧
        ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
          embB p.1 (tB.incl b p.1) ≠ 0 →
            ((1 : NNRat) / 2) ^ N ≤
              (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1))) :
    ∃ iB : IndexedSpring X B Bx, iB.toSpring = tB ∧
      ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : Bx p.1),
        (iA.index.v p hp).toValuation (embB p.1 b) =
          (iB.index.v p hp).toValuation
            (algebraMap (Bx p.1) (FractionRing (Bx p.1)) b) := by
                                                                 obtain ⟨embBhat, hinj, hExt⟩ :=
                                                                   vExtension_lift_embB_to_fracRing iA tB embB _hembB_inj
                                                                 -- Helper: injectivity transports "≠ 0"
                                                                 have embB_ne_zero_iff :
                                                                     ∀ (x : X) (a : Bx x), embB x a = 0 ↔ a = 0 := by
                                                                   intro x a
                                                                   refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
                                                                   apply _hembB_inj x; rw [h, map_zero]
                                                                 have embBhat_ne_zero_iff :
                                                                     ∀ (x : X) (u : FractionRing (Bx x)), embBhat x u = 0 ↔ u = 0 := by
                                                                   intro x u
                                                                   refine ⟨fun h => ?_, fun h => by rw [h, map_zero]⟩
                                                                   apply hinj x; rw [h, map_zero]
                                                                 refine ⟨⟨tB,
                                                                   { v := fun p hp =>
                                                                       { toValuation := (iA.index.v p hp).toValuation.comap (embBhat p.1)
                                                                         dyadicImage := by
                                                                           intro u hu
                                                                           have hu' : embBhat p.1 u ≠ 0 :=
                                                                             (embBhat_ne_zero_iff p.1 u).not.mpr hu
                                                                           obtain ⟨n, hn⟩ := (iA.index.v p hp).dyadicImage (embBhat p.1 u) hu'
                                                                           exact ⟨n, by rw [Valuation.comap_apply]; exact hn⟩ }
                                                                     axiom2 := ?ax2
                                                                     axiom3 := ?ax3 }⟩, rfl, ?compat⟩
                                                                 case ax2 =>
                                                                   intro p hp b hne
                                                                   have hne' : embB p.1 (tB.incl b p.1) ≠ 0 :=
                                                                     (embB_ne_zero_iff p.1 (tB.incl b p.1)).not.mpr hne
                                                                   have hax2 := _h_ax2 p hp b hne'
                                                                   show (iA.index.v p hp).toValuation.comap (embBhat p.1)
                                                                       (algebraMap (Bx p.1) (FractionRing (Bx p.1)) (tB.incl b p.1)) ≤ 1 ∧
                                                                     ((iA.index.v p hp).toValuation.comap (embBhat p.1)
                                                                         (algebraMap (Bx p.1) (FractionRing (Bx p.1)) (tB.incl b p.1)) = 1 ↔
                                                                       tB.incl b p.2 ≠ 0)
                                                                   rw [Valuation.comap_apply, hExt]
                                                                   refine ⟨hax2.1, ?_⟩
                                                                   rw [hax2.2, not_iff_not, embB_ne_zero_iff]
                                                                 case ax3 =>
                                                                   intro b
                                                                   obtain ⟨N, hNpos, hN⟩ := _h_ax3 b
                                                                   refine ⟨N, hNpos, ?_⟩
                                                                   intro p hp hne
                                                                   have hne' : embB p.1 (tB.incl b p.1) ≠ 0 :=
                                                                     (embB_ne_zero_iff p.1 (tB.incl b p.1)).not.mpr hne
                                                                   have h := hN p hp hne'
                                                                   show ((1 : NNRat) / 2) ^ N ≤
                                                                     (iA.index.v p hp).toValuation.comap (embBhat p.1)
                                                                       (algebraMap (Bx p.1) (FractionRing (Bx p.1)) (tB.incl b p.1))
                                                                   rw [Valuation.comap_apply, hExt]
                                                                   exact h
                                                                 case compat =>
                                                                   intro p hp b
                                                                   show (iA.index.v p hp).toValuation (embB p.1 b) =
                                                                     (iA.index.v p hp).toValuation.comap (embBhat p.1)
                                                                       (algebraMap (Bx p.1) (FractionRing (Bx p.1)) b)
                                                                   rw [Valuation.comap_apply, hExt]


end

section
/- Natural language: Valuations and zero-locus agree on pullbacks through a v-extension. Let $iA$ be
   an indexed spring and let $V$ be a v-extension of $iA$ with data $(B, Bx, tB, embB, \ldots)$. Let
   $a : \forall x, \mathrm{FractionRing}(Ax\,x)$ with pullback witness $\tilde a \in B$:
   $embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) = a\,x$ for all $x$. Then for every $(p, hp) \in
   \sigma(X)$, $(iA.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(a\,p.1) =
   (iA.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(embB\,p.1\,(tB.\mathrm{incl}\,\tilde
   a\,p.1))$ and $a\,p.2 = 0 \Leftrightarrow embB\,p.2\,(tB.\mathrm{incl}\,\tilde a\,p.2) = 0$ (the
   latter governs the $p.2$ non-vanishing clause of $G(iA)$). Both conjuncts follow trivially by
   rewriting along the witness equation $a\,x = embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x)$, since
   valuation and being-zero are functions of the argument; valuation at $p.2$ is not formulated
   because $iA.\mathrm{index}.v$ produces a valuation on $\mathrm{FractionRing}(Ax\,p.1)$ only.
   Direct rewriting along the witness equation $embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) = a\,x$,
   since valuation is a function of its argument. Automation hint: \texttt{intro p hp; refine
   $\langle$?\_, ?\_$\rangle$ <;> rw [\_h\_witness]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_pullback_valuation.{u, v}
    {X : Type u} {A : Type*} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {B : Type (max u v)} {Bx : X → Type (max u v)}
    [CommRing B] [(x : X) → CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (tB : SpringTriple X B Bx)
    (embB : ∀ x, Bx x →+* FractionRing (Ax x))
    (a : ∀ x, FractionRing (Ax x)) (aTilde : B)
    (_h_witness : ∀ x, embB x (tB.incl aTilde x) = a x) :
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
      (iA.index.v p hp).toValuation (a p.1) =
          (iA.index.v p hp).toValuation (embB p.1 (tB.incl aTilde p.1)) ∧
      (a p.2 = 0 ↔ embB p.2 (tB.incl aTilde p.2) = 0) := by
                                                           intro p hp
                                                           refine ⟨?_, ?_⟩
                                                           · rw [_h_witness]
                                                           · rw [_h_witness]


end

section
/- Natural language: Valuation compatibility on the full fraction ring. Let $iA, iB, V, embB,
   \widehat{embB}$ be as in $\mathrm{aux:vExtension\_toIndexedSpring}$ and
   $\mathrm{aux:vExtension\_lift\_embB\_to\_fracRing}$, with the basic compatibility $\forall
   p\,hp\,b,\ (iA.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(embB\,p.1\,b) =
   (iB.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(\mathrm{algebraMap}\,(Bx\,p.1)\,(\mathrm{FractionRing}(Bx\,p.1))\,b)$
   holding on $Bx\,p.1$. Then for every $p \in \mathrm{SigmaSpec}\,X$ and every $y \in
   \mathrm{FractionRing}(Bx\,p.1)$,
   $(iA.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(\widehat{embB}\,p.1\,y) =
   (iB.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,y$.
   Fix $p, hp, y$. By $\mathrm{IsFractionRing.surj}$ on $Bx\,p.1$, choose $(b, s)$ with $s$ a
   non-zero element of $Bx\,p.1$ such that $y \cdot \mathrm{algebraMap}\,s = \mathrm{algebraMap}\,b$
   in $\mathrm{FractionRing}(Bx\,p.1)$. Hence $y = \mathrm{algebraMap}\,b / \mathrm{algebraMap}\,s$
   (using $\mathrm{Localization.mk\_div}$ or directly the field-of-fractions division). Apply
   $\mathrm{Valuation.map\_div}_0$ on both sides:
   $(iA.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(\widehat{embB}\,p.1\,y) =
   v_A(\widehat{embB}\,(\mathrm{algebraMap}\,b)) / v_A(\widehat{embB}\,(\mathrm{algebraMap}\,s))$,
   and $(iB.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,y = v_B(\mathrm{algebraMap}\,b) /
   v_B(\mathrm{algebraMap}\,s)$. By the lift-algebraMap compatibility
   $\widehat{embB}\,p.1\,(\mathrm{algebraMap}\,c) = embB\,p.1\,c$ from
   $\mathrm{aux:vExtension\_lift\_embB\_to\_fracRing}$, applied with $c \in \{b, s\}$, each
   numerator and denominator on the left equals $v_A(embB\,p.1\,c)$. By the assumed
   $\_hiB\_val\_compat$ at $c$, $v_A(embB\,p.1\,c) = v_B(\mathrm{algebraMap}\,c)$. The two division
   expressions therefore agree. Edge case: if $s$ maps to zero on either side the equation
   degenerates to $0 = 0$; treat by case-split on $\mathrm{algebraMap}\,s = 0$ before invoking
   $\mathrm{map\_div}_0$. Automation hint: \texttt{intro p hp y; obtain $\langle$$\langle$b, s,
   hs$\rangle$, hy$\rangle$ := IsFractionRing.surj (Bx p.1) y; -- rewrite y = mk b s; rw
   [Valuation.map\_div\_eq, Valuation.map\_div\_eq]; -- apply embBhat\_alg and \_hiB\_val\_compat
   termwise}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_iB_val_compat_fracRing.{u, w}
    {X : Type u} {A : Type*} {Ax : X → Type w}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {B : Type (max u w)} {Bx : X → Type (max u w)}
    [CommRing B] [(x : X) → CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (tB : SpringTriple X B Bx)
    (embB : ∀ x, Bx x →+* FractionRing (Ax x))
    (_hembB_inj : ∀ x, Function.Injective (embB x))
    (iB : IndexedSpring X B Bx)
    (_hiB_toSpring : iB.toSpring = tB)
    (_hiB_val_compat : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : Bx p.1),
        (iA.index.v p hp).toValuation (embB p.1 b) =
          (iB.index.v p hp).toValuation
            (algebraMap (Bx p.1) (FractionRing (Bx p.1)) b))
    (embBhat : ∀ x, FractionRing (Bx x) →+* FractionRing (Ax x))
    (_hembBhat_alg : ∀ x (b : Bx x),
        embBhat x (algebraMap (Bx x) (FractionRing (Bx x)) b) = embB x b) :
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (y : FractionRing (Bx p.1)),
      (iA.index.v p hp).toValuation (embBhat p.1 y) =
        (iB.index.v p hp).toValuation y := by
                                             intro p hp y
                                             obtain ⟨b, s, _hs, hyeq⟩ :=
                                               IsFractionRing.div_surjective (A := Bx p.1) (K := FractionRing (Bx p.1)) y
                                             subst hyeq
                                             rw [map_div₀, _hembBhat_alg, _hembBhat_alg,
                                                 Valuation.map_div, Valuation.map_div,
                                                 _hiB_val_compat, _hiB_val_compat]


end

section
/- Natural language: $G(iA)$-membership lifts through pullbacks to $G(iB)$-membership. Let $iA$,
   $V$, and $iB$ be as in $\mathrm{aux:vExtension\_toIndexedSpring}$. Let $a, b : \forall x,
   \mathrm{FractionRing}(Ax\,x)$ with pullbacks $\tilde a, \tilde b \in B$. If $(a, b) \in
   \mathrm{GofIndexedSpring}\,iA$, then $(\bar a, \bar b) \in \mathrm{GofIndexedSpring}\,iB$, where
   $\bar a\,x =
   \mathrm{algebraMap}\,(Bx\,x)\,(\mathrm{FractionRing}(Bx\,x))\,(tB.\mathrm{incl}\,\tilde a\,x)$
   and similarly $\bar b$.
   Unfold $\mathrm{GofIndexedSpring}\,iB$. The $z$-clause $\bar b\,x = 0 \Rightarrow \bar a\,x = 0$
   transfers from $G(iA)$ via injectivity of $\widehat{embB}\,x$ (from
   $\mathrm{aux:vExtension\_lift\_embB\_to\_fracRing}$): $\widehat{embB}\,x\,(\bar b\,x) = b\,x$, so
   $\bar b\,x = 0 \Leftrightarrow b\,x = 0$, then use the $z$-clause of $(a,b) \in G(iA)$. The
   valuation clauses $v_p(\bar a\,q.1) \le v_p(\bar b\,q.1)$ and the equality-implication transfer
   because $iB.\mathrm{index}.v = iA.\mathrm{index}.v$ (by
   $\mathrm{aux:vExtension\_toIndexedSpring}$) and $v_p(\bar a\,q.1) = v_p(a\,q.1)$ by
   $\mathrm{aux:vExtension\_pullback\_valuation}$. Automation hint: \texttt{rintro $\langle$hZ,
   hV$\rangle$; refine $\langle$?\_, ?\_$\rangle$; -- z-clause via injectivity of lift; -- valuation
   clauses via pullback\_valuation rewrites}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_GofIA_lifts_to_GofIB.{u, v}
    {X : Type u} {A : Type*} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {B : Type (max u v)} {Bx : X → Type (max u v)}
    [CommRing B] [(x : X) → CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (tB : SpringTriple X B Bx)
    (embB : ∀ x, Bx x →+* FractionRing (Ax x))
    (_hembB_inj : ∀ x, Function.Injective (embB x))
    (iB : IndexedSpring X B Bx)
    (_hiB_toSpring : iB.toSpring = tB)
    (_hiB_val_compat : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : Bx p.1),
        (iA.index.v p hp).toValuation (embB p.1 b) =
          (iB.index.v p hp).toValuation
            (algebraMap (Bx p.1) (FractionRing (Bx p.1)) b))
    (a b : ∀ x, FractionRing (Ax x))
    (aTilde bTilde : B)
    (_ha_witness : ∀ x, embB x (tB.incl aTilde x) = a x)
    (_hb_witness : ∀ x, embB x (tB.incl bTilde x) = b x)
    (_hab : (a, b) ∈ GofIndexedSpring iA) :
    ((fun x => algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl aTilde x)),
      (fun x => algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl bTilde x)))
        ∈ GofIndexedSpring iB := by
                                   obtain ⟨hZ, hV⟩ := _hab
                                   have algInj : ∀ x, Function.Injective (algebraMap (Bx x) (FractionRing (Bx x))) :=
                                     fun x => IsFractionRing.injective (Bx x) (FractionRing (Bx x))
                                   refine ⟨?_, ?_⟩
                                   · -- z-clause
                                     intro x hbbar
                                     change algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl bTilde x) = 0 at hbbar
                                     show algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl aTilde x) = 0
                                     have h1 : tB.incl bTilde x = 0 := by
                                       have h0 : algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl bTilde x) =
                                                 algebraMap (Bx x) (FractionRing (Bx x)) 0 := by simpa using hbbar
                                       exact algInj x h0
                                     have hbx : b x = 0 := by rw [← _hb_witness x, h1, map_zero]
                                     have hax : a x = 0 := hZ x hbx
                                     have h2 : embB x (tB.incl aTilde x) = 0 := by rw [_ha_witness x, hax]
                                     have h3 : tB.incl aTilde x = 0 := by
                                       have : embB x (tB.incl aTilde x) = embB x 0 := by simpa using h2
                                       exact _hembB_inj x this
                                     rw [h3, map_zero]
                                   · -- valuation clauses
                                     intro q hq habar_ne
                                     change algebraMap (Bx q.1) (FractionRing (Bx q.1)) (tB.incl aTilde q.1) ≠ 0 at habar_ne
                                     have hincA_ne : tB.incl aTilde q.1 ≠ 0 := by
                                       intro h; apply habar_ne; rw [h, map_zero]
                                     have hembA_ne : embB q.1 (tB.incl aTilde q.1) ≠ 0 := by
                                       intro h
                                       apply hincA_ne
                                       apply _hembB_inj q.1
                                       simpa using h
                                     have ha_ne : a q.1 ≠ 0 := by rw [← _ha_witness q.1]; exact hembA_ne
                                     obtain ⟨hle, heq_imp⟩ := hV q hq ha_ne
                                     have eqA : (iB.index.v q hq).toValuation
                                         (algebraMap (Bx q.1) (FractionRing (Bx q.1)) (tB.incl aTilde q.1)) =
                                         (iA.index.v q hq).toValuation (a q.1) := by
                                       rw [← _hiB_val_compat q hq (tB.incl aTilde q.1), _ha_witness q.1]
                                     have eqB : (iB.index.v q hq).toValuation
                                         (algebraMap (Bx q.1) (FractionRing (Bx q.1)) (tB.incl bTilde q.1)) =
                                         (iA.index.v q hq).toValuation (b q.1) := by
                                       rw [← _hiB_val_compat q hq (tB.incl bTilde q.1), _hb_witness q.1]
                                     refine ⟨?_, ?_⟩
                                     · show (iB.index.v q hq).toValuation
                                           (algebraMap (Bx q.1) (FractionRing (Bx q.1)) (tB.incl aTilde q.1)) ≤
                                           (iB.index.v q hq).toValuation
                                           (algebraMap (Bx q.1) (FractionRing (Bx q.1)) (tB.incl bTilde q.1))
                                       rw [eqA, eqB]; exact hle
                                     · intro heq
                                       change algebraMap (Bx q.2) (FractionRing (Bx q.2)) (tB.incl bTilde q.2) ≠ 0
                                       intro hbbar_q2
                                       change (iB.index.v q hq).toValuation
                                           (algebraMap (Bx q.1) (FractionRing (Bx q.1)) (tB.incl aTilde q.1)) =
                                           (iB.index.v q hq).toValuation
                                           (algebraMap (Bx q.1) (FractionRing (Bx q.1)) (tB.incl bTilde q.1)) at heq
                                       rw [eqA, eqB] at heq
                                       apply heq_imp heq
                                       show b q.2 = 0
                                       have h1 : tB.incl bTilde q.2 = 0 := by
                                         have h0 : algebraMap (Bx q.2) (FractionRing (Bx q.2)) (tB.incl bTilde q.2) =
                                                   algebraMap (Bx q.2) (FractionRing (Bx q.2)) 0 := by simpa using hbbar_q2
                                         exact algInj q.2 h0
                                       rw [← _hb_witness q.2, h1, map_zero]


end

section
/- Natural language: Backward direction of $\mathrm{InduceExt}$ with the carrier $B$, fibre family
   $Bx$, and embedding $embB$ existentially bound, additionally exposing a witness-lift map $\iota :
   A \to B$. Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$ and $a, b \in A$ with $z(b) \subseteq z(a)$
   pointwise. Under the two $\mathrm{InduceExt}$ valuation hypotheses on $(a,b)$ over $\sigma(X)$,
   there exists v-extension data $(B, Bx, tB, h_{\mathrm{ext}}, embB, h_{\mathrm{inj}},
   h_{\mathrm{ax}2}, h_{\mathrm{ax}3})$ of $iA$ together with: (i) a witness $b_0 \in B$ such that
   $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = (a/b)(x)$ for all $x \in X$, and (ii) a map $\iota : A \to
   B$ such that for every $a' \in A$ and every $x \in X$,
   $embB\,x\,(tB.\mathrm{incl}\,(\iota\,a')\,x) =
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a'\,x)$.

   \textbf{Universe shape.} The existential binds $B : \mathrm{Type}\,(\max u\,w)$ but $Bx : X \to
   \mathrm{Type}\,w$ (per-fibre — \emph{not} $\mathrm{Type}\,(\max u\,w)$). This matters: setting
   $Bx\,x := B$ (so that $tB.\mathrm{incl}\,b'\,x := b'$ is constant in $x$) fails two
   $\mathrm{SpringTriple}$ axioms whenever $|X| > 1$. The carrier $B \subseteq \prod_x
   \mathrm{FractionRing}(Ax\,x)$ admits zero divisors (characteristic functions of disjoint nonempty
   opens), so $\mathrm{IsDomain}\,(Bx\,x)$ collapses; and $tB.\mathrm{incl}\,b'\,x$ constant in $x$
   produces an indiscrete topology on $X$, incompatible with $\mathrm{SpectralSpace}\,X$. The
   per-fibre image-subtype carrier described below avoids both failure modes.

   \textbf{Intended per-fibre construction.} Take $B :=
   \mathrm{AdjoinSubring}\,iA.\mathrm{toSpring}\,\{a/b\}$ as before (subtype of the named
   $\mathrm{Subring}$ of $\prod_x \mathrm{FractionRing}(Ax\,x)$). For each $x \in X$ set
   \[ Bx\,x \;:=\; \{ y : \mathrm{FractionRing}(Ax\,x) \;\mid\; \exists c \in
   \mathrm{AdjoinSubring}\,iA.\mathrm{toSpring}\,\{a/b\},\; c\,x = y \}, \]
   i.e.\ the image of the carrier under projection at $x$, packaged as a subtype of
   $\mathrm{FractionRing}(Ax\,x)$. Then $Bx\,x$ is a subring of the field
   $\mathrm{FractionRing}(Ax\,x)$, so the $\mathrm{CommRing}\,(Bx\,x)$ and
   $\mathrm{IsDomain}\,(Bx\,x)$ instances come for free from $\mathrm{Subring.toRing}$ /
   subring-of-domain. Define $tB.\mathrm{incl} : B \to+* \prod_x Bx\,x$ by $tB.\mathrm{incl}\,c\,x
   := \langle c\,x, \langle c, c.\mathrm{prop}, \mathrm{rfl}\rangle\rangle$ (projection to the
   image-subtype at $x$), and $embB\,x : Bx\,x \to+* \mathrm{FractionRing}(Ax\,x)$ as the subtype
   projection $\langle y, \_\rangle \mapsto y$. The witness $b_0$ is the image at each fibre of the
   generator $a/b$; the witness-lift $\iota$ sends $a' \in A$ to the per-fibre image of
   $\mathrm{algebraMap} \circ iA.\mathrm{toSpring}.\mathrm{incl}\,a'$. Because $embB\,x$ is the
   subtype projection into a field, $h_{\mathrm{inj}}$ is automatic, and the indiscrete-topology
   pathology disappears: $tB.\mathrm{incl}\,b'\,x$ now varies in $x$ as a genuine projection of $b'
   \in B$.
   The construction is per-fibre rather than a constant family. The carrier $B$ is unchanged; only
   $Bx, tB.\mathrm{incl}, embB$ are reshaped to make $\mathrm{IsDomain}\,(Bx\,x)$ free and the
   topology nontrivial.

   \textbf{Step 1: build the carrier and fibre family.} Set $B :=
   \mathrm{AdjoinSubring}\,iA.\mathrm{toSpring}\,\{a/b\}$ (subtype of the named $\mathrm{Subring}$
   of $\prod_x \mathrm{FractionRing}(Ax\,x)$); $\mathrm{CommRing}\,B$ inherited from
   $\mathrm{Subring.toRing}$. For each $x$ set
   \[ S_x \;:=\; \{ y : \mathrm{FractionRing}(Ax\,x) \mid \exists c \in
   \mathrm{AdjoinSubring}\,iA.\mathrm{toSpring}\,\{a/b\},\; c\,x = y \} \]
   as a $\mathrm{Subring}\,(\mathrm{FractionRing}(Ax\,x))$ — closed under $0, 1, +, -, *$ because
   projection at $x$ is a ring homomorphism on $\prod_y \mathrm{FractionRing}(Ay)$ and the carrier
   is itself a subring. Define $Bx\,x := S_x$ (as a type, via $\mathrm{Subtype}$). Then
   $\mathrm{CommRing}\,(Bx\,x)$ comes from $\mathrm{Subring.toCommRing}$, and
   $\mathrm{IsDomain}\,(Bx\,x)$ is automatic because $Bx\,x$ is a subring of the field
   $\mathrm{FractionRing}(Ax\,x)$ (which is a domain, and subrings of domains are domains via
   $\mathrm{Subring.instIsDomain}$ / \texttt{Subring.toRing.isDomain}).

   \textbf{Step 2: build $tB, h_{\mathrm{ext}}, embB$.} Define $tB.\mathrm{incl} : B \to+* \prod_x
   Bx\,x$ at $c \in B$ and $x \in X$ by
   \[ tB.\mathrm{incl}\,c\,x \;:=\; \langle c.\mathrm{val}\,x,\;\langle c, c.\mathrm{prop},
   \mathrm{rfl}\rangle\rangle \in Bx\,x. \]
   This is a ring hom in $c$ because projection at $x$ is, and lifts through the $S_x$-subtype
   membership. Define $embB\,x : Bx\,x \to+* \mathrm{FractionRing}(Ax\,x)$ as the subring inclusion
   $\langle y, \_\rangle \mapsto y$ (i.e.\ $\mathrm{Subring.subtype}\,S_x$). Build $h_{\mathrm{ext}}
   : \mathrm{Extension}\,iA.\mathrm{toSpring}\,tB$ from the fact that $\mathrm{AdjoinSubring}$
   contains the image of $A$ under $\mathrm{algebraMap} \circ iA.\mathrm{toSpring}.\mathrm{incl}$;
   the $A$-image is sent by $tB.\mathrm{incl}$ to the per-fibre image of that family, matching the
   $\mathrm{Extension}$ data.

   \textbf{Step 3: $h_{\mathrm{inj}}$.} $embB\,x$ is the subring inclusion
   $\mathrm{Subring.subtype}\,S_x$, hence injective (this is $\mathrm{Subtype.val\_injective}$).

   \textbf{Step 4: $h_{\mathrm{ax}2}$ and $h_{\mathrm{ax}3}$.} For $b' \in B$ and $(p, hp) \in
   \sigma(X)$, observe that $embB\,p.1\,(tB.\mathrm{incl}\,b'\,p.1) = b'.\mathrm{val}\,p.1$ and
   $embB\,p.2\,(tB.\mathrm{incl}\,b'\,p.2) = b'.\mathrm{val}\,p.2$ by definition. So axioms 2 and 3
   reduce to the corresponding statements about $b'.\mathrm{val}\,p.i \in \prod_y
   \mathrm{FractionRing}(Ay)$. Write $c := b'.\mathrm{val}$; decompose $c = \sum_{i=0}^n
   (\mathrm{algebraMap} \circ \mathrm{incl})\,(\alpha_i) \cdot (a/b)^i$ via
   $\mathrm{aux:adjoinSubring\_polynomial\_form}$. Then apply
   $\mathrm{aux:induceExt\_C\_index\_axiom2\_le\_one}$,
   $\mathrm{aux:induceExt\_C\_index\_axiom2\_eq\_one}$, and
   $\mathrm{aux:induceExt\_C\_index\_axiom3}$ to the polynomial-form decomposition at $p$ to obtain
   the required $\le 1$, $= 1 \Leftrightarrow \ne 0$, and lower-bound conclusions on the valuations
   of $c\,p.i$, hence on $embB\,p.i\,(tB.\mathrm{incl}\,b'\,p.i)$.

   \textbf{Step 5: clause (i) — witness $b_0$.} Let $g := \langle a/b,
   \mathrm{Subring.subset\_closure}\,(\mathrm{Or.inr}\,\mathrm{rfl})\rangle \in B$. Take $b_0 := g$.
   Then $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = g.\mathrm{val}\,x = (a/b)(x)$ by definition.

   \textbf{Step 6: clause (ii) — witness-lift $\iota$.} For $a' \in A$, define
   \[ f_{a'}\,x \;:=\;
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a'\,x).
   \]
   By definition of $\mathrm{AdjoinSubring}$, the image of $A$ lies in the carrier (via the
   generator class), so $f_{a'} \in \mathrm{AdjoinSubring}$ through
   $\mathrm{Subring.subset\_closure}\,(\mathrm{Or.inl}\,\langle a', \mathrm{rfl}\rangle)$. Set
   $\iota\,a' := \langle f_{a'}, \mathrm{Subring.subset\_closure}\,(\mathrm{Or.inl}\,\langle a',
   \mathrm{rfl}\rangle)\rangle \in B$. Then $embB\,x\,(tB.\mathrm{incl}\,(\iota\,a')\,x) =
   (\iota\,a').\mathrm{val}\,x = f_{a'}\,x$, which is the required equation — closed by
   $\mathrm{rfl}$.

   \textbf{Step 7: assemble.} Return $\langle B, Bx, \_, \_, \_, tB, h_{\mathrm{ext}}, embB,
   h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3}, \langle b_0, hb_0\rangle, \langle \iota,
   h\iota\rangle\rangle$.

   Automation hint: \texttt{set B := AdjoinSubring iA.toSpring \{a/b\}; set Sx : X $\to$ Subring
   (FractionRing (Ax \_)) := fun x => \{ y | $\exists$ c $\in$ B, c.val x = y \} -- as Subring;
   refine $\langle$B, fun x => Sx x, inferInstance, fun x => inferInstance, fun x => inferInstance,
   ?tB, ?hExt, fun x => (Sx x).subtype, ?inj, ?ax2, ?ax3, $\langle$?b0, ?hb0$\rangle$,
   $\langle$?iota, ?hiota$\rangle$$\rangle$; ?inj := fun x => Subtype.val\_injective; ?hb0 := fun x
   => rfl; ?hiota := fun a' x => rfl; -- ?ax2, ?ax3 close via adjoinSubring\_polynomial\_form +
   induceExt\_C\_index\_axiom2\_le\_one + induceExt\_C\_index\_axiom2\_eq\_one +
   induceExt\_C\_index\_axiom3 on b'.val}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma induceExt_backward_concrete.{u, w}
    {X : Type u} {A : Type*} {Ax : X → Type w}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : A)
    (_hzba : ∀ x, iA.toSpring.incl b x = 0 → iA.toSpring.incl a x = 0)
    (_hval : ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
        iA.toSpring.incl a p.1 ≠ 0 →
          (iA.index.v p hp).toValuation
              ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                (iA.toSpring.incl a p.1)) ≤
            (iA.index.v p hp).toValuation
              ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                (iA.toSpring.incl b p.1)) ∧
            ((iA.index.v p hp).toValuation
                  ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                    (iA.toSpring.incl a p.1)) =
                (iA.index.v p hp).toValuation
                  ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                    (iA.toSpring.incl b p.1)) →
              iA.toSpring.incl b p.2 ≠ 0)) :
    ∃ (B : Type (max u w)) (Bx : X → Type w)
      (_ : CommRing B) (_ : (x : X) → CommRing (Bx x))
      (_ : ∀ x, IsDomain (Bx x))
      (tB : SpringTriple X B Bx) (_h_ext : Extension iA.toSpring tB)
      (embB : ∀ x, Bx x →+* FractionRing (Ax x)),
      (∀ x, Function.Injective (embB x)) ∧
      (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b' : B),
          embB p.1 (tB.incl b' p.1) ≠ 0 →
            (iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1)) ≤ 1 ∧
            ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1)) = 1 ↔
                embB p.2 (tB.incl b' p.2) ≠ 0)) ∧
      (∀ b' : B, ∃ N : ℕ, 0 < N ∧
          ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
            embB p.1 (tB.incl b' p.1) ≠ 0 →
              ((1 : NNRat) / 2) ^ N ≤
                (iA.index.v p hp).toValuation (embB p.1 (tB.incl b' p.1))) ∧
      (∃ b₀ : B, ∀ x, embB x (tB.incl b₀ x) =
          (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) /
          (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x)) ∧
      (∃ ι : A → B, ∀ (a' : A) (x : X),
          embB x (tB.incl (ι a') x) =
            (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a' x)) := by
                                                                                    -- Setup: q, B, Sx
                                                                                    set q : (x : X) → FractionRing (Ax x) :=
                                                                                      fun x => (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a x) /
                                                                                               (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl b x) with hq_def
                                                                                    set B : Subring ((x : X) → FractionRing (Ax x)) := AdjoinSubring iA.toSpring {q} with hB_def
                                                                                    set Sx : (x : X) → Subring (FractionRing (Ax x)) :=
                                                                                      fun x => Subring.map (Pi.evalRingHom (fun y => FractionRing (Ax y)) x) B with hSx_def
                                                                                    -- Membership lemmas
                                                                                    have hq_mem : q ∈ B := Subring.subset_closure (Or.inr rfl)
                                                                                    have hι_mem : ∀ a' : A,
                                                                                        (fun x => (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a' x)) ∈ B :=
                                                                                      fun a' => Subring.subset_closure (Or.inl ⟨a', rfl⟩)
                                                                                    -- Maps
                                                                                    let ι : A → B := fun a' => ⟨_, hι_mem a'⟩
                                                                                    let b₀ : B := ⟨q, hq_mem⟩
                                                                                    let projB : ∀ x, B →+* Sx x := fun x =>
                                                                                      RingHom.codRestrict ((Pi.evalRingHom (fun y => FractionRing (Ax y)) x).comp B.subtype) (Sx x)
                                                                                        (fun c => ⟨c.val, c.prop, rfl⟩)
                                                                                    let inclB : B →+* (∀ x, Sx x) := Pi.ringHom projB
                                                                                    let embB : ∀ x, Sx x →+* FractionRing (Ax x) := fun x => (Sx x).subtype
                                                                                    have h_alg_mem : ∀ (x : X) (α : Ax x), algebraMap (Ax x) (FractionRing (Ax x)) α ∈ Sx x := by
                                                                                      intro x α
                                                                                      obtain ⟨a', ha'⟩ := iA.toSpring.eval_surjective x α
                                                                                      refine ⟨_, hι_mem a', ?_⟩
                                                                                      show (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a' x) = _
                                                                                      exact congrArg _ ha'
                                                                                    let inclAB : ∀ x, Ax x →+* Sx x := fun x =>
                                                                                      (algebraMap (Ax x) (FractionRing (Ax x))).codRestrict (Sx x) (h_alg_mem x)
                                                                                    -- Helper facts
                                                                                    have h_supp : ∀ b' : B, {x | inclB b' x ≠ 0} = {x | b'.val x ≠ 0} := by
                                                                                      intro b'
                                                                                      ext x
                                                                                      exact ⟨fun h hz => h (Subtype.ext hz), fun h hz => h (congrArg Subtype.val hz)⟩
                                                                                    have h_cd : ∀ (n : ℕ) (coeff : ℕ → A),
                                                                                        iA.toSpring.incl (∑ i ∈ Finset.range (n + 1), coeff i * a ^ i * b ^ (n - i)) =
                                                                                        ∑ i ∈ Finset.range (n + 1),
                                                                                          iA.toSpring.incl (coeff i) * iA.toSpring.incl a ^ i * iA.toSpring.incl b ^ (n - i) := by
                                                                                      intro n coeff
                                                                                      simp [map_sum, map_mul, map_pow]
                                                                                    have h_hval_le : ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
                                                                                        iA.toSpring.incl a p.1 ≠ 0 →
                                                                                        (iA.index.v p hp).toValuation
                                                                                            ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a p.1)) ≤
                                                                                          (iA.index.v p hp).toValuation
                                                                                            ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl b p.1)) :=
                                                                                      fun p hp ha => (_hval p hp ha).1
                                                                                    have h_hval_eq : ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
                                                                                        iA.toSpring.incl a p.1 ≠ 0 →
                                                                                        (iA.index.v p hp).toValuation
                                                                                            ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a p.1)) =
                                                                                          (iA.index.v p hp).toValuation
                                                                                            ((algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl b p.1)) →
                                                                                        iA.toSpring.incl b p.2 ≠ 0 :=
                                                                                      fun p hp ha he => (_hval p hp ha).2 he
                                                                                    have h_doc : ∀ b' : B, IsOpen {x | inclB b' x ≠ 0} ∧ IsCompact {x | inclB b' x ≠ 0} := by
                                                                                      intro b'
                                                                                      rw [h_supp]
                                                                                      obtain ⟨n, coeff, hc⟩ := adjoinSubring_polynomial_form iA.toSpring q b'.val b'.prop
                                                                                      exact induceExt_C_dOfR_isCompactOpen iA a b _hzba h_hval_le h_hval_eq n coeff b'.val hc
                                                                                        (∑ i ∈ Finset.range (n + 1), coeff i * a ^ i * b ^ (n - i)) (h_cd n coeff)
                                                                                    -- Topological basis
                                                                                    have h_subset_basis :
                                                                                        {U | ∃ a' : A, U = {x | iA.toSpring.incl a' x ≠ 0}} ⊆
                                                                                          {U | ∃ b' : B, U = {x | inclB b' x ≠ 0}} := by
                                                                                      rintro U ⟨a', rfl⟩
                                                                                      refine ⟨ι a', ?_⟩
                                                                                      rw [h_supp]
                                                                                      ext x
                                                                                      show iA.toSpring.incl a' x ≠ 0 ↔
                                                                                        (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a' x) ≠ 0
                                                                                      refine ⟨fun h hz => h (FaithfulSMul.algebraMap_injective _ _ (hz.trans (map_zero _).symm)),
                                                                                             fun h hz => h (by rw [hz, map_zero])⟩
                                                                                    have h_basis :
                                                                                        TopologicalSpace.IsTopologicalBasis {U | ∃ b' : B, U = {x | inclB b' x ≠ 0}} := by
                                                                                      refine TopologicalSpace.IsTopologicalBasis.of_isOpen_of_subset ?_
                                                                                        iA.toSpring.d_isTopologicalBasis h_subset_basis
                                                                                      rintro u ⟨b', rfl⟩
                                                                                      exact (h_doc b').1
                                                                                    have h_incl_inj : Function.Injective ⇑inclB := by
                                                                                      intro c c' h
                                                                                      apply Subtype.ext
                                                                                      funext x
                                                                                      exact congrArg Subtype.val (congrFun h x)
                                                                                    have h_eval_surj : ∀ x, Function.Surjective (fun c : B => inclB c x) := by
                                                                                      intro x y
                                                                                      obtain ⟨z, hzB, hzeq⟩ := y.prop
                                                                                      exact ⟨⟨z, hzB⟩, Subtype.ext hzeq⟩
                                                                                    let tB : SpringTriple X B (fun x => ↥(Sx x)) :=
                                                                                      { incl := inclB
                                                                                        incl_injective := h_incl_inj
                                                                                        eval_surjective := h_eval_surj
                                                                                        d_isOpen_isCompact := h_doc
                                                                                        d_isTopologicalBasis := h_basis }
                                                                                    have h_ext : Extension iA.toSpring tB := by
                                                                                      refine ⟨inclAB, embB, ?_, ?_, ?_⟩
                                                                                      · intro x α β hαβ
                                                                                        exact FaithfulSMul.algebraMap_injective _ _ (congrArg Subtype.val hαβ)
                                                                                      · intro x; exact Subtype.val_injective
                                                                                      · intro x; ext α; rfl
                                                                                    refine ⟨B, fun x => ↥(Sx x), inferInstance, fun x => inferInstance, fun x => inferInstance,
                                                                                      tB, h_ext, embB, ?_, ?_, ?_, ⟨b₀, ?_⟩, ⟨ι, ?_⟩⟩
                                                                                    · intro x; exact Subtype.val_injective
                                                                                    · intro p hp b' h_ne
                                                                                      obtain ⟨n, coeff, hc⟩ := adjoinSubring_polynomial_form iA.toSpring q b'.val b'.prop
                                                                                      have h_ne' : b'.val p.1 ≠ 0 := h_ne
                                                                                      refine ⟨?_, ?_⟩
                                                                                      · exact induceExt_C_index_axiom2_le_one iA a b _hzba h_hval_le h_hval_eq n coeff b'.val hc
                                                                                          (∑ i ∈ Finset.range (n + 1), coeff i * a ^ i * b ^ (n - i)) (h_cd n coeff) p hp h_ne'
                                                                                      · exact induceExt_C_index_axiom2_eq_one iA a b _hzba h_hval_le h_hval_eq n coeff b'.val hc
                                                                                          (∑ i ∈ Finset.range (n + 1), coeff i * a ^ i * b ^ (n - i)) (h_cd n coeff) p hp h_ne'
                                                                                    · intro b'
                                                                                      obtain ⟨n, coeff, hc⟩ := adjoinSubring_polynomial_form iA.toSpring q b'.val b'.prop
                                                                                      exact induceExt_C_index_axiom3 iA a b _hzba n coeff b'.val hc
                                                                                        (∑ i ∈ Finset.range (n + 1), coeff i * a ^ i * b ^ (n - i)) (h_cd n coeff)
                                                                                    · intro x; rfl
                                                                                    · intro a' x; rfl


end

section
/- Natural language: Extending a v-extension by one generator $a/b$, with a witness-lift $B \to C$.
   Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$ and suppose $V = \langle B, Bx, tB, h_{\mathrm{ext}},
   embB, h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3}\rangle$ is a v-extension of $iA$. Let
   $\tilde a, \tilde b \in B$ with $embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) = a\,x$ and
   $embB\,x\,(tB.\mathrm{incl}\,\tilde b\,x) = b\,x$, with $(a, b) \in
   \mathrm{GofIndexedSpring}\,iA$. Then there exists a v-extension structure $V' = \langle C, Cx,
   tC, h_{\mathrm{ext}'}, embC, \ldots\rangle$ of $V$ (in the sense of the second factor of
   $\mathrm{aux:vExtension\_transitive}$, extending $tB$) such that simultaneously: (a) there exists
   $\tilde c \in C$ with $embC\,x\,(tC.\mathrm{incl}\,\tilde c\,x) = (a/b)\,x$ for all $x$, and (b)
   there exists a witness-lift map $\iota : B \to C$ satisfying
   $embC\,x\,(tC.\mathrm{incl}\,(\iota\,\tilde b)\,x) = embB\,x\,(tB.\mathrm{incl}\,\tilde b\,x)$
   for every $\tilde b \in B$ and every $x \in X$. The witness-lift $\iota$ lets downstream
   consumers transport pre-existing $B$-witnesses into $C$ without re-deriving them.
   \textbf{Step 1: lift $iA$ to $iB$ and to fraction rings.} By
   $\mathrm{aux:vExtension\_toIndexedSpring}$ applied to $V$ obtain an indexed-spring structure $iB$
   on $X$ with stalks $Bx$, $iB.\mathrm{toSpring} = tB$, and the compatibility $hiB\_val\_compat$ on
   $Bx\,p.1$. By $\mathrm{aux:vExtension\_lift\_embB\_to\_fracRing}$ obtain $\widehat{embB}\,x :
   \mathrm{FractionRing}(Bx\,x) \to \mathrm{FractionRing}(Ax\,x)$, injective, with
   $\widehat{embB}\,x\,(\mathrm{algebraMap}\,b) = embB\,x\,b$. Promote $hiB\_val\_compat$ to all of
   $\mathrm{FractionRing}(Bx\,p.1)$ via $\mathrm{aux:vExtension\_iB\_val\_compat\_fracRing}$.

   \textbf{Step 2: lift the $G$-membership to $iB$.} Set $\bar a\,x :=
   \mathrm{algebraMap}\,(tB.\mathrm{incl}\,\tilde a\,x)$ and $\bar b\,x :=
   \mathrm{algebraMap}\,(tB.\mathrm{incl}\,\tilde b\,x)$ in $\mathrm{FractionRing}(Bx\,x)$. By
   $\mathrm{aux:vExtension\_GofIA\_lifts\_to\_GofIB}$ applied with $\_ha\_witness, \_hb\_witness,
   \_hab$, $(\bar a, \bar b) \in \mathrm{GofIndexedSpring}\,iB$.

   \textbf{Step 3: apply $\mathrm{aux:induceExt\_backward\_concrete}$ to $iB, \tilde a, \tilde b$.}
   Discharge the zero-set inclusion $z(\tilde b) \subseteq z(\tilde a)$ from the first
   $\mathrm{GofIndexedSpring}$ clause of Step 2 (together with injectivity of the algebra map into
   $\mathrm{FractionRing}$). Discharge the two valuation conditions from the second
   $\mathrm{GofIndexedSpring}$ clause, rewriting through $hiB\_val\_compat$. Applying
   $\mathrm{aux:induceExt\_backward\_concrete}$ to $iB$ yields the existentially-bound v-extension
   data: a carrier $C$, family $Cx$ with $\mathrm{CommRing}\,(Cx\,x)$ and
   $\mathrm{IsDomain}\,(Cx\,x)$ instances, a $\mathrm{SpringTriple}\,X\,C\,Cx$ structure $tC$, an
   extension $h_{\mathrm{ext}}' : \mathrm{Extension}\,iB.\mathrm{toSpring}\,tC$ (equivalently
   $\mathrm{Extension}\,tB\,tC$ by Step 1), an embedding family $embC\,x : Cx\,x \to+*
   \mathrm{FractionRing}(Bx\,x)$, its injectivity and the axiom-2 / axiom-3 conditions against
   $iB.\mathrm{index}$, a witness $\tilde c \in C$ with $embC\,x\,(tC.\mathrm{incl}\,\tilde c\,x) =
   (\bar a / \bar b)(x)$, and a map $\iota : B \to C$ with
   $embC\,x\,(tC.\mathrm{incl}\,(\iota\,b')\,x) =
   \mathrm{algebraMap}\,(Bx\,x)\,(\mathrm{FractionRing}(Bx\,x))\,(tB.\mathrm{incl}\,b'\,x)$ for
   every $b' \in B$ and $x$. \emph{Crucially}, $B, Bx, embB$ are no longer pinned by the conclusion
   of $\mathrm{aux:induceExt\_backward\_concrete}$: the existential binding eliminates the
   typeclass-synthesis blow-up that previously failed.

   \textbf{Step 4: post-compose embeddings into $\mathrm{FractionRing}(Ax\,x)$.} Define $embC'\,x :
   Cx\,x \to+* \mathrm{FractionRing}(Ax\,x)$ by $embC'\,x := \widehat{embB}\,x \circ embC\,x$.
   Injectivity is composition of injections. Axiom-2 / axiom-3 against $iA.\mathrm{index}$ follow by
   transporting the corresponding conditions for $embC$ (which use $iB.\mathrm{index}$) through
   $\mathrm{aux:vExtension\_iB\_val\_compat\_fracRing}$.

   \textbf{Step 5: derive the $a/b$ witness in the $Ax$ form (clause (a)).} For the $\tilde c$ of
   Step 3 and any $x$: $embC'\,x\,(tC.\mathrm{incl}\,\tilde c\,x) =
   \widehat{embB}\,x\,(embC\,x\,(tC.\mathrm{incl}\,\tilde c\,x)) = \widehat{embB}\,x\,((\bar a /
   \bar b)(x)) = \widehat{embB}\,x\,(\bar a\,x) / \widehat{embB}\,x\,(\bar b\,x) =
   embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) / embB\,x\,(tB.\mathrm{incl}\,\tilde b\,x) = a\,x /
   b\,x$, using $\widehat{embB}\,x\,(\mathrm{algebraMap}\,b) = embB\,x\,b$ and $\_ha\_witness,
   \_hb\_witness$.

   \textbf{Step 6: derive the witness-lift in the $Ax$ form (clause (b)).} For the $\iota : B \to C$
   of Step 3 and any $b' \in B, x$: $embC'\,x\,(tC.\mathrm{incl}\,(\iota\,b')\,x) =
   \widehat{embB}\,x\,(embC\,x\,(tC.\mathrm{incl}\,(\iota\,b')\,x)) =
   \widehat{embB}\,x\,(\mathrm{algebraMap}\,(tB.\mathrm{incl}\,b'\,x)) =
   embB\,x\,(tB.\mathrm{incl}\,b'\,x)$.

   \textbf{Step 7: assemble.} Return $\langle C, Cx, \_, \_, \_, tC, h_{\mathrm{ext}}', embC',
   \mathrm{inj}', \mathrm{ax2}', \mathrm{ax3}', \langle \tilde c, h\tilde c\rangle, \langle \iota,
   h\iota\rangle\rangle$.

   Automation hint: \texttt{obtain $\langle$iB, hiB\_eq, hiB\_val$\rangle$ :=
   vExtension\_toIndexedSpring iA tB \_hExt embB \_hembB\_inj \_h\_ax2\_B \_h\_ax3\_B; obtain
   $\langle$embBhat, embBhat\_inj, embBhat\_alg$\rangle$ := vExtension\_lift\_embB\_to\_fracRing iA
   tB embB \_hembB\_inj; have hval\_fr := vExtension\_iB\_val\_compat\_fracRing iA tB embB
   \_hembB\_inj iB hiB\_eq hiB\_val embBhat embBhat\_alg; have hab\_iB :=
   vExtension\_GofIA\_lifts\_to\_GofIB iA tB embB \_hembB\_inj iB hiB\_eq hiB\_val a b aTilde bTilde
   \_ha\_witness \_hb\_witness \_hab; -- discharge hzba, hval\_AB from hab\_iB as before; -- (Step
   3) obtain $\langle$C, Cx, hCR, hCxR, hCxD, tC, hExt\_tBtC, embC, h\_inj\_C, h\_ax2\_C, h\_ax3\_C,
   $\langle$cTilde, hcTilde$\rangle$, $\langle$iota, hiota$\rangle$$\rangle$ :=
   induceExt\_backward\_concrete iB aTilde bTilde hzba hval\_AB; -- (Steps 4-6) let embC' := fun x
   => (embBhat x).comp (embC x); refine $\langle$C, Cx, hCR, hCxR, hCxD, tC, hExt\_tBtC, embC',
   ?inj, ?ax2, ?ax3, $\langle$cTilde, ?hc$\rangle$, $\langle$iota, ?hi$\rangle$$\rangle$; --
   discharge using embBhat\_inj, hval\_fr, embBhat\_alg, \_ha\_witness, \_hb\_witness, hcTilde,
   hiota.}
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_extend_one_generator.{u, w}
    {X : Type u} {A : Type*} {Ax : X → Type w}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {B : Type (max u w)} {Bx : X → Type (max u w)}
    [CommRing B] [(x : X) → CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (tB : SpringTriple X B Bx) (_hExt : Extension iA.toSpring tB)
    (embB : ∀ x, Bx x →+* FractionRing (Ax x))
    (_hembB_inj : ∀ x, Function.Injective (embB x))
    (_h_ax2_B : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B),
        embB p.1 (tB.incl b p.1) ≠ 0 →
          (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
          ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
              embB p.2 (tB.incl b p.2) ≠ 0))
    (_h_ax3_B : ∀ b : B, ∃ N : ℕ, 0 < N ∧
        ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
          embB p.1 (tB.incl b p.1) ≠ 0 →
            ((1 : NNRat) / 2) ^ N ≤
              (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)))
    (a b : ∀ x, FractionRing (Ax x))
    (aTilde bTilde : B)
    (_ha_witness : ∀ x, embB x (tB.incl aTilde x) = a x)
    (_hb_witness : ∀ x, embB x (tB.incl bTilde x) = b x)
    (_hab : (a, b) ∈ GofIndexedSpring iA) :
    ∃ (C : Type (max u w)) (Cx : X → Type (max u w))
      (_ : CommRing C) (_ : (x : X) → CommRing (Cx x))
      (_ : ∀ x, IsDomain (Cx x))
      (tC : SpringTriple X C Cx) (_h_ext : Extension tB tC)
      (embC : ∀ x, Cx x →+* FractionRing (Ax x)),
      (∀ x, Function.Injective (embC x)) ∧
      (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (c : C),
          embC p.1 (tC.incl c p.1) ≠ 0 →
            (iA.index.v p hp).toValuation (embC p.1 (tC.incl c p.1)) ≤ 1 ∧
            ((iA.index.v p hp).toValuation (embC p.1 (tC.incl c p.1)) = 1 ↔
                embC p.2 (tC.incl c p.2) ≠ 0)) ∧
      (∀ c : C, ∃ N : ℕ, 0 < N ∧
          ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
            embC p.1 (tC.incl c p.1) ≠ 0 →
              ((1 : NNRat) / 2) ^ N ≤
                (iA.index.v p hp).toValuation (embC p.1 (tC.incl c p.1))) ∧
      (∃ cTilde : C, ∀ x, embC x (tC.incl cTilde x) = a x / b x) ∧
      (∃ ι : B → C, ∀ (b' : B) (x : X),
          embC x (tC.incl (ι b') x) = embB x (tB.incl b' x)) := by
                                                                  -- Step 1: lift V's data to an IndexedSpring iB on B
                                                                  obtain ⟨iB, hiB_eq, hiB_val⟩ :=
                                                                    vExtension_toIndexedSpring iA tB _hExt embB _hembB_inj _h_ax2_B _h_ax3_B
                                                                  -- Step 1b: lift embB to fraction rings
                                                                  obtain ⟨embBhat, embBhat_inj, embBhat_alg⟩ :=
                                                                    vExtension_lift_embB_to_fracRing iA tB embB _hembB_inj
                                                                  have hval_fr :=
                                                                    vExtension_iB_val_compat_fracRing iA tB embB _hembB_inj iB hiB_eq hiB_val
                                                                      embBhat embBhat_alg
                                                                  -- Step 2: lift G-membership of (a, b) to GofIndexedSpring iB
                                                                  have hab_iB :=
                                                                    vExtension_GofIA_lifts_to_GofIB iA tB embB _hembB_inj iB hiB_eq hiB_val
                                                                      a b aTilde bTilde _ha_witness _hb_witness _hab
                                                                  -- Step 3: extract the two clauses required by induceExt_backward_witness_lift
                                                                  --   (a) zero-set inclusion z(bTilde) ⊆ z(aTilde), and
                                                                  --   (b) the two valuation conditions on σ(X).
                                                                  set abar : ∀ x, FractionRing (Bx x) :=
                                                                    fun x => algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl aTilde x) with habar
                                                                  set bbar : ∀ x, FractionRing (Bx x) :=
                                                                    fun x => algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl bTilde x) with hbbar
                                                                  -- Unfold GofIndexedSpring on iB at (abar, bbar)
                                                                  obtain ⟨hZ_iB, hVal_iB⟩ := hab_iB
                                                                  -- (a) Discharge z(bTilde) ⊆ z(aTilde) on iB via hZ_iB and injectivity of algebraMap into FractionRing
                                                                  have hzba : ∀ x, iB.toSpring.incl bTilde x = 0 → iB.toSpring.incl aTilde x = 0 := by
                                                                    intro x hx
                                                                    have hbb : bbar x = 0 := by
                                                                      simp [hbbar, ← hiB_eq, hx]
                                                                    have haa : abar x = 0 := hZ_iB x hbb
                                                                    have : algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl aTilde x) = 0 := haa
                                                                    have hinj := FaithfulSMul.algebraMap_injective (Bx x) (FractionRing (Bx x))
                                                                    have := hinj (by simpa using this)
                                                                    simpa [hiB_eq] using this
                                                                  -- (b) Discharge valuation conditions on iB at (aTilde, bTilde)
                                                                  have hval_AB : ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
                                                                      iB.toSpring.incl aTilde p.1 ≠ 0 →
                                                                        (iB.index.v p hp).toValuation
                                                                            ((algebraMap (Bx p.1) (FractionRing (Bx p.1)))
                                                                              (iB.toSpring.incl aTilde p.1)) ≤
                                                                          (iB.index.v p hp).toValuation
                                                                            ((algebraMap (Bx p.1) (FractionRing (Bx p.1)))
                                                                              (iB.toSpring.incl bTilde p.1)) ∧
                                                                          ((iB.index.v p hp).toValuation
                                                                                ((algebraMap (Bx p.1) (FractionRing (Bx p.1)))
                                                                                  (iB.toSpring.incl aTilde p.1)) =
                                                                              (iB.index.v p hp).toValuation
                                                                                ((algebraMap (Bx p.1) (FractionRing (Bx p.1)))
                                                                                  (iB.toSpring.incl bTilde p.1)) →
                                                                            iB.toSpring.incl bTilde p.2 ≠ 0) := by
                                                                    intro p hp hAne
                                                                    have habar_p1 : abar p.1 ≠ 0 := by
                                                                      simpa [habar, hiB_eq] using hAne
                                                                    have := hVal_iB p hp habar_p1
                                                                    -- this : (iB.index.v p hp).toValuation (abar p.1) ≤ (iB.index.v p hp).toValuation (bbar p.1) ∧
                                                                    --   ((... = ...) → bbar p.2 ≠ 0)
                                                                    refine ⟨?_, ?_⟩
                                                                    · simpa [habar, hbbar, hiB_eq] using this.1
                                                                    · intro heq
                                                                      have hbne : bbar p.2 ≠ 0 := this.2 (by simpa [habar, hbbar, hiB_eq] using heq)
                                                                      intro hcontra
                                                                      apply hbne
                                                                      simp [hbbar, ← hiB_eq, hcontra]
                                                                  -- Step 3 cont.: apply induceExt_backward_witness_lift to iB
                                                                  obtain ⟨C, Cx, hCR, hCxR, hCxD, tC, hExt_tBtC, embC, h_inj_C, h_ax2_C, h_ax3_C,
                                                                          ⟨cTilde, hcTilde⟩, ⟨ι, hι⟩⟩ :=
                                                                    induceExt_backward_concrete iB aTilde bTilde hzba hval_AB
                                                                  -- Step 4: post-compose embC with embBhat to land in FractionRing (Ax x)
                                                                  let embC' : ∀ x, Cx x →+* FractionRing (Ax x) := fun x => (embBhat x).comp (embC x)
                                                                  refine ⟨C, Cx, hCR, hCxR, hCxD, tC, hExt_tBtC, embC',
                                                                          ?inj, ?ax2, ?ax3, ⟨cTilde, ?hc⟩, ⟨ι, ?hi⟩⟩
                                                                  · -- injectivity of embC' = embBhat ∘ embC
                                                                    intro x
                                                                    exact (embBhat_inj x).comp (h_inj_C x)
                                                                  · -- axiom 2 for embC' against iA.index
                                                                    intro p hp c hne
                                                                    have hne_iB : embC p.1 (tC.incl c p.1) ≠ 0 := by
                                                                      intro h
                                                                      apply hne
                                                                      simp [embC', h]
                                                                    have hAxC := h_ax2_C p hp c hne_iB
                                                                    -- transport via hval_fr to switch iB.index ↔ iA.index
                                                                    have hv1 := hval_fr p hp (embC p.1 (tC.incl c p.1))
                                                                    refine ⟨?_, ?_⟩
                                                                    · -- ≤ 1
                                                                      have : (iA.index.v p hp).toValuation (embC' p.1 (tC.incl c p.1))
                                                                            = (iB.index.v p hp).toValuation (embC p.1 (tC.incl c p.1)) := by
                                                                        simpa [embC'] using hv1
                                                                      rw [this]; exact hAxC.1
                                                                    · -- =1 ↔ ≠0
                                                                      have e1 : (iA.index.v p hp).toValuation (embC' p.1 (tC.incl c p.1))
                                                                              = (iB.index.v p hp).toValuation (embC p.1 (tC.incl c p.1)) := by
                                                                        simpa [embC'] using hv1
                                                                      rw [e1]
                                                                      constructor
                                                                      · intro h
                                                                        have := hAxC.2.mp h
                                                                        intro hc2
                                                                        apply this
                                                                        have : embBhat p.2 (embC p.2 (tC.incl c p.2)) = 0 := by
                                                                          simpa [embC'] using hc2
                                                                        exact (embBhat_inj p.2) (by simpa using this)
                                                                      · intro h
                                                                        apply hAxC.2.mpr
                                                                        intro hc2
                                                                        apply h
                                                                        simp [embC', hc2]
                                                                  · -- axiom 3
                                                                    intro c
                                                                    obtain ⟨N, hN, hh⟩ := h_ax3_C c
                                                                    refine ⟨N, hN, ?_⟩
                                                                    intro p hp hne
                                                                    have hne_iB : embC p.1 (tC.incl c p.1) ≠ 0 := by
                                                                      intro h; apply hne; simp [embC', h]
                                                                    have hv := hval_fr p hp (embC p.1 (tC.incl c p.1))
                                                                    have heq : (iA.index.v p hp).toValuation (embC' p.1 (tC.incl c p.1))
                                                                            = (iB.index.v p hp).toValuation (embC p.1 (tC.incl c p.1)) := by
                                                                      simpa [embC'] using hv
                                                                    rw [heq]
                                                                    exact hh p hp hne_iB
                                                                  · -- witness clause (a): embC' x (tC.incl cTilde x) = a x / b x
                                                                    intro x
                                                                    have hc := hcTilde x
                                                                    -- hc : embC x (tC.incl cTilde x) = algebraMap _ _ (iB.toSpring.incl aTilde x) / algebraMap _ _ (iB.toSpring.incl bTilde x)
                                                                    have hquot : embBhat x (abar x / bbar x)
                                                                              = embBhat x (abar x) / embBhat x (bbar x) := by
                                                                      exact map_div₀ (embBhat x) _ _
                                                                    have ha_app : embBhat x (abar x) = embB x (tB.incl aTilde x) := by
                                                                      simpa [habar] using embBhat_alg x (tB.incl aTilde x)
                                                                    have hb_app : embBhat x (bbar x) = embB x (tB.incl bTilde x) := by
                                                                      simpa [hbbar] using embBhat_alg x (tB.incl bTilde x)
                                                                    calc embC' x (tC.incl cTilde x)
                                                                        = embBhat x (embC x (tC.incl cTilde x)) := rfl
                                                                      _ = embBhat x (abar x / bbar x) := by
                                                                          rw [hc]; simp [habar, hbbar, hiB_eq]
                                                                      _ = embBhat x (abar x) / embBhat x (bbar x) := hquot
                                                                      _ = embB x (tB.incl aTilde x) / embB x (tB.incl bTilde x) := by
                                                                          rw [ha_app, hb_app]
                                                                      _ = a x / b x := by rw [_ha_witness, _hb_witness]
                                                                  · -- witness-lift clause (b)
                                                                    intro b' x
                                                                    have hib := hι b' x
                                                                    -- hib : embC x (tC.incl (ι b') x) = algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl b' x)
                                                                    -- Rewrite hiB_eq: iB.toSpring = tB, so iB.toSpring.incl b' x = tB.incl b' x
                                                                    have hib' : embC x (tC.incl (ι b') x)
                                                                              = algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl b' x) := by
                                                                      have := hib
                                                                      simp [hiB_eq] at this
                                                                      exact this
                                                                    calc embC' x (tC.incl (ι b') x)
                                                                        = embBhat x (embC x (tC.incl (ι b') x)) := rfl
                                                                      _ = embBhat x (algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl b' x)) := by
                                                                          rw [hib']
                                                                      _ = embB x (tB.incl b' x) := embBhat_alg x (tB.incl b' x)


end

section
/- Natural language: Finite-generation structure of $\mathrm{IteratedExtension}\,iA\,(n+1)$. For
   every $a \in \mathrm{IteratedExtension}\,iA\,(n+1)$, there exists a finite set $S \subseteq
   \mathrm{IteratedExtension}\,iA\,n \times \mathrm{IteratedExtension}\,iA\,n$ with each $(u, v) \in
   S$ satisfying $(u, v) \in \mathrm{GofIndexedSpring}\,iA$, such that $a$ lies in
   $\mathrm{Subring.closure}\,(\mathrm{IteratedExtension}\,iA\,n \cup \{u/v \mid (u,v) \in S\})$.
   By definition, $\mathrm{IteratedExtension}\,iA\,(n+1) = \mathrm{Subring.closure}\,(A^n \cup S^n)$
   with $S^n = \{q \mid \exists a, b \in A^n, (a,b) \in G(iA), q = a/b\}$. Every element of a
   $\mathrm{Subring.closure}$ is expressible using only finitely many generators; specifically,
   induct on membership in $\mathrm{Subring.closure}$ using $\mathrm{Subring.closure\_induction}$
   with predicate $P(a) := \exists S \in \mathrm{Finset}\,(A^n \times A^n), \forall (u,v) \in S,
   (u,v) \in G(iA), \land a \in \mathrm{Subring.closure}\,(A^n \cup \{u/v\}_{(u,v) \in S})$. Closure
   under $0, 1, +, \cdot, -$: combine the witnessing finite sets via $S_1 \cup S_2$. Generator in
   $A^n$: take $S = \emptyset$. Generator in $S^n$: take $S = \{(a, b)\}$ for the witnessing pair.
   Automation hint: \texttt{apply Subring.closure\_induction; ...}. Purely combinatorial
   repackaging.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_succ_closure {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (a : ∀ x, FractionRing (Ax x))
    (ha : a ∈ IteratedExtension iA (n + 1)) :
    ∃ S : Finset ((∀ x, FractionRing (Ax x)) × (∀ x, FractionRing (Ax x))),
      (∀ p ∈ S, p.1 ∈ IteratedExtension iA n ∧
                 p.2 ∈ IteratedExtension iA n ∧
                 p ∈ GofIndexedSpring iA) ∧
      a ∈ Subring.closure
        ((IteratedExtension iA n : Set (∀ x, FractionRing (Ax x))) ∪
          { q : ∀ x, FractionRing (Ax x) | ∃ p ∈ S, q = p.1 / p.2 }) := by
                                                                          classical
                                                                          -- Unfold IteratedExtension iA (n+1) to its closure form.
                                                                          change a ∈ Subring.closure
                                                                              ((IteratedExtension iA n : Set (∀ x, FractionRing (Ax x))) ∪
                                                                                { q : ∀ x, FractionRing (Ax x) |
                                                                                    ∃ a b : ∀ x, FractionRing (Ax x),
                                                                                      a ∈ IteratedExtension iA n ∧
                                                                                      b ∈ IteratedExtension iA n ∧
                                                                                      (a, b) ∈ GofIndexedSpring iA ∧ q = a / b }) at ha
                                                                          -- Helper: enlarging S monotonically enlarges the closure.
                                                                          have hmono : ∀ (S T : Finset ((∀ x, FractionRing (Ax x)) × (∀ x, FractionRing (Ax x)))),
                                                                              S ⊆ T →
                                                                              Subring.closure
                                                                                  ((IteratedExtension iA n : Set _) ∪ { q | ∃ p ∈ S, q = p.1 / p.2 }) ≤
                                                                              Subring.closure
                                                                                  ((IteratedExtension iA n : Set _) ∪ { q | ∃ p ∈ T, q = p.1 / p.2 }) := by
                                                                            intro S T hST
                                                                            apply Subring.closure_mono
                                                                            rintro z (hz | ⟨p, hpS, hzq⟩)
                                                                            · exact Or.inl hz
                                                                            · exact Or.inr ⟨p, hST hpS, hzq⟩
                                                                          -- Induction on closure membership.
                                                                          induction ha using Subring.closure_induction with
                                                                          | mem x hx =>
                                                                            rcases hx with hx | hx
                                                                            · refine ⟨∅, by intro p hp; simp at hp, ?_⟩
                                                                              exact Subring.subset_closure (Or.inl hx)
                                                                            · obtain ⟨u, v, hu, hv, huv, hq⟩ := hx
                                                                              refine ⟨{(u, v)}, ?_, ?_⟩
                                                                              · intro p hp
                                                                                rw [Finset.mem_singleton] at hp
                                                                                subst hp
                                                                                exact ⟨hu, hv, huv⟩
                                                                              · subst hq
                                                                                apply Subring.subset_closure
                                                                                exact Or.inr ⟨(u, v), Finset.mem_singleton.mpr rfl, rfl⟩
                                                                          | zero => exact ⟨∅, by intro p hp; simp at hp, zero_mem _⟩
                                                                          | one => exact ⟨∅, by intro p hp; simp at hp, one_mem _⟩
                                                                          | add x y _ _ ihx ihy =>
                                                                            obtain ⟨Sx, hSx, hx⟩ := ihx
                                                                            obtain ⟨Sy, hSy, hy⟩ := ihy
                                                                            refine ⟨Sx ∪ Sy, ?_, ?_⟩
                                                                            · intro p hp
                                                                              rcases Finset.mem_union.mp hp with h | h
                                                                              · exact hSx p h
                                                                              · exact hSy p h
                                                                            · exact add_mem (hmono Sx (Sx ∪ Sy) Finset.subset_union_left hx)
                                                                                            (hmono Sy (Sx ∪ Sy) Finset.subset_union_right hy)
                                                                          | neg x _ ihx =>
                                                                            obtain ⟨S, hS, hx⟩ := ihx
                                                                            exact ⟨S, hS, neg_mem hx⟩
                                                                          | mul x y _ _ ihx ihy =>
                                                                            obtain ⟨Sx, hSx, hx⟩ := ihx
                                                                            obtain ⟨Sy, hSy, hy⟩ := ihy
                                                                            refine ⟨Sx ∪ Sy, ?_, ?_⟩
                                                                            · intro p hp
                                                                              rcases Finset.mem_union.mp hp with h | h
                                                                              · exact hSx p h
                                                                              · exact hSy p h
                                                                            · exact mul_mem (hmono Sx (Sx ∪ Sy) Finset.subset_union_left hx)
                                                                                            (hmono Sy (Sx ∪ Sy) Finset.subset_union_right hy)


end

section
/- Natural language: Let $t : \mathrm{SpringTriple}\,X\,A\,Ax$. For every $a \in \prod_x
   \mathrm{FractionRing}(Ax\,x)$, $a \in \mathrm{AdjoinSubring}\,t\,\emptyset$ if and only if there
   exists $a_0 : A$ such that $a\,x =
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))\,(t.\mathrm{incl}\,a_0\,x)$ for all
   $x$.
   By definition, $\mathrm{AdjoinSubring}\,t\,\emptyset =
   \mathrm{Subring.closure}\,((\mathrm{Pi.ringHom}\,(\lambda x,
   (\mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))).\mathrm{comp}\,(\mathrm{Pi.evalRingHom}\,Ax\,x
   \circ t.\mathrm{incl}))).\mathrm{range} \cup \emptyset)$. The union with $\emptyset$ simplifies
   away (\texttt{Set.union\_empty}). The closure of a ring-hom range is the range itself
   (\texttt{RingHom.closure\_range\_eq\_range}, or \texttt{Subring.closure\_eq} applied after
   recognising the range is already a subring). Membership in the range unfolds to the existence of
   $a_0 : A$ with $a = g\,a_0$, which is exactly the right-hand side.

   \textbf{Automation hint.} \texttt{constructor; \cdot intro ha; rw [AdjoinSubring,
   Set.union\_empty, RingHom.closure\_range\_eq\_range] at ha; obtain $\langle$a0, rfl$\rangle$ :=
   ha; exact $\langle$a0, fun x => rfl$\rangle$; \cdot rintro $\langle$a0, hpt$\rangle$; rw
   [AdjoinSubring, Set.union\_empty]; exact Subring.subset\_closure $\langle$a0, funext
   hpt$\rangle$}. If \texttt{RingHom.closure\_range\_eq\_range} is not available by that exact name,
   fall back to \texttt{Subring.closure\_eq\_of\_subring} on the underlying $\mathrm{RingHom.range}$
   subring.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma adjoinSubring_empty_eq_pi_range
    {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (a : ∀ x, FractionRing (Ax x)) :
    a ∈ AdjoinSubring t ∅ ↔
      ∃ a₀ : A, ∀ x,
        a x = (algebraMap (Ax x) (FractionRing (Ax x))) (t.incl a₀ x) := by
                                                                           -- Define the ring hom g : A →+* ∀ x, FractionRing (Ax x)
                                                                           let g : A →+* ∀ x, FractionRing (Ax x) :=
                                                                             { toFun := fun a0 x => (algebraMap (Ax x) (FractionRing (Ax x))) (t.incl a0 x)
                                                                               map_one' := by funext x; simp
                                                                               map_mul' := by intros; funext x; simp
                                                                               map_zero' := by funext x; simp
                                                                               map_add' := by intros; funext x; simp }
                                                                           have hrange : (Set.range fun a x => (algebraMap (Ax x) (FractionRing (Ax x))) (t.incl a x))
                                                                                       = (g.range : Set _) := by
                                                                             ext y
                                                                             simp [g, RingHom.mem_range]
                                                                           constructor
                                                                           · intro ha
                                                                             unfold AdjoinSubring at ha
                                                                             rw [Set.union_empty] at ha
                                                                             rw [hrange] at ha
                                                                             have hclose : Subring.closure (g.range : Set _) = g.range := by
                                                                               apply Subring.closure_eq
                                                                             rw [hclose] at ha
                                                                             obtain ⟨a0, ha0⟩ := ha
                                                                             refine ⟨a0, ?_⟩
                                                                             intro x
                                                                             have := congrFun ha0 x
                                                                             simpa [g] using this.symm
                                                                           · rintro ⟨a0, hpt⟩
                                                                             unfold AdjoinSubring
                                                                             rw [Set.union_empty]
                                                                             apply Subring.subset_closure
                                                                             refine ⟨a0, ?_⟩
                                                                             funext x
                                                                             exact (hpt x).symm


end

section
/- Natural language: Given $t : \mathrm{SpringTriple}\,X\,A\,Ax$ (with $X : \mathrm{Type}\,u$, $A :
   \mathrm{Type}\,u$, $Ax : X \to \mathrm{Type}\,v$), the universe-lifted carriers $B :=
   \mathrm{ULift}.\{v\}\,A$ and $Bx\,x := \mathrm{ULift}.\{u\}\,(Ax\,x)$ admit data: there exist
   $\mathrm{IsDomain}\,(Bx\,x)$ instances $hD$ (transported via $\mathrm{ULift.ringEquiv}$) together
   with a $\mathrm{SpringTriple}\,X\,B\,Bx$ structure $tB$ (using $hD$) such that
   $tB.\mathrm{incl}\,(\mathrm{ULift.up}\,a)\,x = \mathrm{ULift.up}\,(t.\mathrm{incl}\,a\,x)$ for
   every $a \in A$ and $x \in X$. The structure exists existentially because
   $\mathrm{IsDomain}\,(\mathrm{ULift}\,R)$ is not auto-synthesised; bundling the instance together
   with the $\mathrm{SpringTriple}$ data avoids global instance pollution.
   Build the instance $hD\,x :=
   \mathrm{MulEquiv.isDomain}\,(Ax\,x)\,\mathrm{ULift.ringEquiv}.\mathrm{toMulEquiv}$. Define
   $tB.\mathrm{incl} : \mathrm{ULift}\,A \to+* \prod_x \mathrm{ULift}\,(Ax\,x)$ as $b \mapsto
   \lambda x, \mathrm{ULift.up}\,(t.\mathrm{incl}\,(\mathrm{ULift.down}\,b)\,x)$, packaged as the
   composition $\mathrm{Pi.ringHom}\,(\lambda x,
   \mathrm{ULift.ringEquiv}.\mathrm{symm}.\mathrm{toRingHom}) \circ t.\mathrm{incl} \circ
   \mathrm{ULift.ringEquiv}.\mathrm{toRingHom}$. The remaining $\mathrm{SpringTriple}$ fields
   transport pointwise: the set $\{x \mid tB.\mathrm{incl}\,(\mathrm{ULift.up}\,a)\,x \ne 0\}$
   equals $\{x \mid t.\mathrm{incl}\,a\,x \ne 0\}$ (since $\mathrm{ULift.up}\,y = 0 \iff y = 0$), so
   injectivity, evaluation-surjectivity, $d$-set open/compact, and the topological-basis field
   follow from their $t$-counterparts.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma springTriple_ulift.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) :
    ∃ (_hD : ∀ x, IsDomain (ULift.{u} (Ax x)))
      (tB : @SpringTriple X (ULift.{v} A) (fun x => ULift.{u} (Ax x))
              inferInstance inferInstance inferInstance inferInstance _hD),
      ∀ (a : A) (x : X), tB.incl (ULift.up a) x = ULift.up (t.incl a x) := by
                                                                             have hD : ∀ x, IsDomain (ULift.{u} (Ax x)) := fun x =>
                                                                               MulEquiv.isDomain (Ax x) (ULift.ringEquiv (R := Ax x)).toMulEquiv
                                                                             -- Construct incl ring hom
                                                                             let inclRH : ULift.{v} A →+* ∀ x, ULift.{u} (Ax x) :=
                                                                               { toFun := fun b x => ⟨t.incl b.down x⟩
                                                                                 map_one' := by
                                                                                   funext x
                                                                                   show ULift.up (t.incl (1 : ULift.{v} A).down x) = (1 : ∀ x, ULift.{u} (Ax x)) x
                                                                                   simp only [Pi.one_apply, ULift.one_down, map_one]
                                                                                   rfl
                                                                                 map_mul' := by
                                                                                   intros u v; funext x
                                                                                   show ULift.up (t.incl ((u * v : ULift.{v} A).down) x) =
                                                                                        ((fun x => ULift.up (t.incl u.down x)) * (fun x => ULift.up (t.incl v.down x))) x
                                                                                   simp only [Pi.mul_apply, ULift.mul_down, map_mul]
                                                                                   rfl
                                                                                 map_zero' := by
                                                                                   funext x
                                                                                   show ULift.up (t.incl (0 : ULift.{v} A).down x) = (0 : ∀ x, ULift.{u} (Ax x)) x
                                                                                   simp only [Pi.zero_apply, ULift.zero_down, map_zero]
                                                                                   rfl
                                                                                 map_add' := by
                                                                                   intros u v; funext x
                                                                                   show ULift.up (t.incl ((u + v : ULift.{v} A).down) x) =
                                                                                        ((fun x => ULift.up (t.incl u.down x)) + (fun x => ULift.up (t.incl v.down x))) x
                                                                                   simp only [Pi.add_apply, ULift.add_down, map_add]
                                                                                   rfl }
                                                                             have hsetEq : ∀ (b : ULift.{v} A), {x | inclRH b x ≠ 0} = {x | t.incl b.down x ≠ 0} := by
                                                                               intro b; ext x
                                                                               constructor
                                                                               · intro h; intro hz; apply h; show ULift.up _ = _; rw [hz]; rfl
                                                                               · intro h; intro hz; apply h
                                                                                 have : (ULift.up (t.incl b.down x) : ULift (Ax x)).down = (0 : ULift (Ax x)).down :=
                                                                                   congrArg ULift.down hz
                                                                                 simpa using this
                                                                             refine ⟨hD, ?_, ?_⟩
                                                                             · refine
                                                                                 { incl := inclRH
                                                                                   incl_injective := ?_
                                                                                   eval_surjective := ?_
                                                                                   d_isOpen_isCompact := ?_
                                                                                   d_isTopologicalBasis := ?_ }
                                                                               · -- incl_injective
                                                                                 intro b1 b2 h
                                                                                 have h1 : ∀ x, (inclRH b1 x).down = (inclRH b2 x).down := fun x => by rw [h]
                                                                                 have h2 : ∀ x, t.incl b1.down x = t.incl b2.down x := h1
                                                                                 have h3 : t.incl b1.down = t.incl b2.down := funext h2
                                                                                 have h4 : b1.down = b2.down := t.incl_injective h3
                                                                                 cases b1; cases b2; simp_all
                                                                               · -- eval_surjective
                                                                                 intro x y
                                                                                 obtain ⟨a, ha⟩ := t.eval_surjective x y.down
                                                                                 refine ⟨ULift.up a, ?_⟩
                                                                                 show ULift.up (t.incl a x) = y
                                                                                 have : t.incl a x = y.down := ha
                                                                                 rw [this]
                                                                               · -- d_isOpen_isCompact
                                                                                 intro b
                                                                                 rw [hsetEq b]
                                                                                 exact t.d_isOpen_isCompact b.down
                                                                               · -- d_isTopologicalBasis
                                                                                 have hbasis : {U | ∃ b : ULift.{v} A, U = {x | inclRH b x ≠ 0}}
                                                                                             = {U | ∃ a : A, U = {x | t.incl a x ≠ 0}} := by
                                                                                   ext U
                                                                                   constructor
                                                                                   · rintro ⟨b, rfl⟩
                                                                                     exact ⟨b.down, hsetEq b⟩
                                                                                   · rintro ⟨a, rfl⟩
                                                                                     refine ⟨ULift.up a, ?_⟩
                                                                                     rw [hsetEq ⟨a⟩]
                                                                                 rw [hbasis]
                                                                                 exact t.d_isTopologicalBasis
                                                                             · intro a x; rfl


end

section
/- Natural language: Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$ and let $(hD, tB, htB)$ be any data
   of the shape produced by $\mathrm{aux:springTriple\_ulift}$: $hD$ supplies
   $\mathrm{IsDomain}\,(\mathrm{ULift}\,(Ax\,x))$ instances, $tB$ is a
   $\mathrm{SpringTriple}\,X\,(\mathrm{ULift}\,A)\,(\lambda x, \mathrm{ULift}\,(Ax\,x))$ using those
   instances, and $htB$ states $tB.\mathrm{incl}\,(\mathrm{ULift.up}\,a)\,x =
   \mathrm{ULift.up}\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a\,x)$. Then
   $\mathrm{Extension}\,iA.\mathrm{toSpring}\,tB$ holds.
   The $\mathrm{Extension}$ predicate unfolds to an existential producing per-fibre ring homs
   $\mathrm{inclAB}_x : Ax\,x \to+* Bx\,x$ and $\mathrm{inclBFrac}_x : Bx\,x \to+*
   \mathrm{FractionRing}(Ax\,x)$, both injective, with $\mathrm{inclBFrac}_x \circ \mathrm{inclAB}_x
   = \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))$. Take $\mathrm{inclAB}_x :=
   \mathrm{ULift.ringEquiv}.\mathrm{symm}.\mathrm{toRingHom}$ and $\mathrm{inclBFrac}_x :=
   (\mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))).\mathrm{comp}\,\mathrm{ULift.ringEquiv}.\mathrm{toRingHom}$.
   Injectivity of both follows from $\mathrm{ULift.ringEquiv}$ being a ring isomorphism (hence
   injective) and $\mathrm{algebraMap}$ to $\mathrm{FractionRing}$ being injective for a domain. The
   composition equation is a $\mathrm{rfl}$ after $\mathrm{ULift.down\_up}$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma extension_ulift.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {hD : ∀ x, IsDomain (ULift.{u} (Ax x))}
    (tB : @SpringTriple X (ULift.{v} A) (fun x => ULift.{u} (Ax x))
            inferInstance inferInstance inferInstance inferInstance hD)
    (_htB : ∀ (a : A) (x : X), tB.incl (ULift.up a) x = ULift.up (iA.toSpring.incl a x)) :
    Extension iA.toSpring tB := by
                                  refine ⟨fun x => (ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x).symm.toRingHom,
                                          fun x => (algebraMap (Ax x) (FractionRing (Ax x))).comp
                                                    (ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x).toRingHom,
                                          ?_, ?_, ?_⟩
                                  · intro x
                                    exact (ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x).symm.injective
                                  · intro x
                                    intro u v huv
                                    have h1 : (algebraMap (Ax x) (FractionRing (Ax x)))
                                                ((ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x) u) =
                                              (algebraMap (Ax x) (FractionRing (Ax x)))
                                                ((ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x) v) := huv
                                    have h2 := IsFractionRing.injective (Ax x) (FractionRing (Ax x)) h1
                                    exact (ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x).injective h2
                                  · intro x
                                    ext a
                                    show (algebraMap (Ax x) (FractionRing (Ax x)))
                                          ((ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x)
                                             ((ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x).symm a)) =
                                         (algebraMap (Ax x) (FractionRing (Ax x))) a
                                    simp


end

section
/- Natural language: Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$ and let $(hD, tB, htB)$ be any data
   of the shape produced by $\mathrm{aux:springTriple\_ulift}$: $hD$ supplies the
   $\mathrm{IsDomain}\,(\mathrm{ULift}\,(Ax\,x))$ instances, $tB :
   \mathrm{SpringTriple}\,X\,(\mathrm{ULift}\,A)\,(\lambda x, \mathrm{ULift}\,(Ax\,x))$, and $htB$
   is the compatibility $tB.\mathrm{incl}\,(\mathrm{ULift.up}\,a)\,x =
   \mathrm{ULift.up}\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a\,x)$. Then there exists an embedding
   family $embB : \forall x, \mathrm{ULift}\,(Ax\,x) \to+* \mathrm{FractionRing}(Ax\,x)$ satisfying
   the VExtension data: fibrewise injective, axiom 2 (le-one with eq-one iff non-vanishing at
   $p.2$), and axiom 3 (uniform lower bound $N$). The construction is $embB\,x\,c :=
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))\,(\mathrm{ULift.down}\,c)$; the
   axioms then reduce to those of $iA.\mathrm{index}$ on the underlying element of $A$.
   Define $embB\,x\,c :=
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}\,(Ax\,x))\,(\mathrm{ULift.down}\,c)$. For $b
   = \mathrm{ULift.up}\,a$, $embB\,x\,(tB.\mathrm{incl}\,b\,x) =
   embB\,x\,(\mathrm{ULift.up}\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a\,x)) =
   \mathrm{algebraMap}\,\ldots\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a\,x)$ (using $htB$ and
   $\mathrm{ULift.down\_up}$). The three axioms then reduce to the corresponding fields of
   $iA.\mathrm{index}$ applied at the underlying $a \in A$. Injectivity is
   $\mathrm{algebraMap}$-injective composed with $\mathrm{ULift.down}$-injective.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma index_ulift_axioms.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {hD : ∀ x, IsDomain (ULift.{u} (Ax x))}
    (tB : @SpringTriple X (ULift.{v} A) (fun x => ULift.{u} (Ax x))
            inferInstance inferInstance inferInstance inferInstance hD)
    (_htB : ∀ (a : A) (x : X), tB.incl (ULift.up a) x = ULift.up (iA.toSpring.incl a x)) :
    ∃ embB : ∀ x, ULift.{u} (Ax x) →+* FractionRing (Ax x),
      (∀ x, Function.Injective (embB x)) ∧
      (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : ULift.{v} A),
          embB p.1 (tB.incl b p.1) ≠ 0 →
            (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
            ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
                embB p.2 (tB.incl b p.2) ≠ 0)) ∧
      (∀ b : ULift.{v} A, ∃ N : ℕ, 0 < N ∧
          ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
            embB p.1 (tB.incl b p.1) ≠ 0 →
              ((1 : NNRat) / 2) ^ N ≤
                (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1))) := by
                                                                               refine ⟨fun x => (algebraMap (Ax x) (FractionRing (Ax x))).comp
                                                                                                 (ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x).toRingHom,
                                                                                       ?_, ?_, ?_⟩
                                                                               · -- injective
                                                                                 intro x u v huv
                                                                                 have h1 : (algebraMap (Ax x) (FractionRing (Ax x)))
                                                                                             ((ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x) u) =
                                                                                           (algebraMap (Ax x) (FractionRing (Ax x)))
                                                                                             ((ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x) v) := huv
                                                                                 have h2 := IsFractionRing.injective (Ax x) (FractionRing (Ax x)) h1
                                                                                 exact (ULift.ringEquiv : ULift.{u} (Ax x) ≃+* Ax x).injective h2
                                                                               · -- axiom 2
                                                                                 rintro p hp ⟨a'⟩ hne
                                                                                 have e1 : tB.incl ⟨a'⟩ p.1 = ⟨iA.toSpring.incl a' p.1⟩ := _htB a' p.1
                                                                                 have e2 : tB.incl ⟨a'⟩ p.2 = ⟨iA.toSpring.incl a' p.2⟩ := _htB a' p.2
                                                                                 show (iA.index.v p hp).toValuation
                                                                                         ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                           ((ULift.ringEquiv : ULift.{u} (Ax p.1) ≃+* Ax p.1) (tB.incl ⟨a'⟩ p.1))) ≤ 1 ∧ _
                                                                                 rw [e1, e2]
                                                                                 show (iA.index.v p hp).toValuation
                                                                                         ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                           (iA.toSpring.incl a' p.1)) ≤ 1 ∧
                                                                                      ((iA.index.v p hp).toValuation
                                                                                         ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                           (iA.toSpring.incl a' p.1)) = 1 ↔
                                                                                       (algebraMap (Ax p.2) (FractionRing (Ax p.2)))
                                                                                           (iA.toSpring.incl a' p.2) ≠ 0)
                                                                                 have hne' : iA.toSpring.incl a' p.1 ≠ 0 := by
                                                                                   intro h
                                                                                   apply hne
                                                                                   show (algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                         ((ULift.ringEquiv : ULift.{u} (Ax p.1) ≃+* Ax p.1) (tB.incl ⟨a'⟩ p.1)) = 0
                                                                                   rw [e1]
                                                                                   show (algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a' p.1) = 0
                                                                                   rw [h]; simp
                                                                                 obtain ⟨hle, hiff⟩ := iA.index.axiom2 p hp a' hne'
                                                                                 refine ⟨hle, ?_⟩
                                                                                 constructor
                                                                                 · intro heq
                                                                                   have hb2 := hiff.mp heq
                                                                                   intro hbad
                                                                                   apply hb2
                                                                                   exact (IsFractionRing.injective (Ax p.2) (FractionRing (Ax p.2)))
                                                                                     (by rw [hbad]; simp)
                                                                                 · intro hne2
                                                                                   apply hiff.mpr
                                                                                   intro hbad
                                                                                   apply hne2
                                                                                   show (algebraMap (Ax p.2) (FractionRing (Ax p.2))) (iA.toSpring.incl a' p.2) = 0
                                                                                   rw [hbad]; simp
                                                                               · -- axiom 3
                                                                                 rintro ⟨a'⟩
                                                                                 obtain ⟨N, hN, hbound⟩ := iA.index.axiom3 a'
                                                                                 refine ⟨N, hN, ?_⟩
                                                                                 intro p hp hne
                                                                                 have e1 : tB.incl ⟨a'⟩ p.1 = ⟨iA.toSpring.incl a' p.1⟩ := _htB a' p.1
                                                                                 have hne' : iA.toSpring.incl a' p.1 ≠ 0 := by
                                                                                   intro h
                                                                                   apply hne
                                                                                   show (algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                         ((ULift.ringEquiv : ULift.{u} (Ax p.1) ≃+* Ax p.1) (tB.incl ⟨a'⟩ p.1)) = 0
                                                                                   rw [e1]
                                                                                   show (algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a' p.1) = 0
                                                                                   rw [h]; simp
                                                                                 show ((1 : NNRat) / 2) ^ N ≤
                                                                                   (iA.index.v p hp).toValuation
                                                                                     ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                       ((ULift.ringEquiv : ULift.{u} (Ax p.1) ≃+* Ax p.1) (tB.incl ⟨a'⟩ p.1)))
                                                                                 rw [e1]
                                                                                 exact hbound p hp hne'


end

section
/- Natural language: The base case $n = 0$ of $\mathrm{aux:iteratedExtension\_vExtension\_struct}$.
   Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$. For every $a \in \mathrm{IteratedExtension}\,iA\,0$
   (with $a : \forall x, \mathrm{FractionRing}(Ax\,x)$), there exists a v-extension of $iA$
   containing $a$: types $B : \mathrm{Type}\,(\max u\,v)$ and $Bx : X \to \mathrm{Type}\,(\max
   u\,v)$ with $\mathrm{CommRing}$ and $\mathrm{IsDomain}$ instances, a spring triple $tB :
   \mathrm{SpringTriple}\,X\,B\,Bx$, an extension $h_{\mathrm{ext}} :
   \mathrm{Extension}\,iA.\mathrm{toSpring}\,tB$, an injective embedding family $embB : \forall x,
   Bx\,x \to+* \mathrm{FractionRing}(Ax\,x)$, VExtension axioms 2 and 3 for $embB$, a witness $b_0
   \in B$ with $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = a\,x$ for all $x$, AND additionally a ring
   homomorphism $\varphi : A \to+* B$ such that $embB\,x\,(tB.\mathrm{incl}\,(\varphi\,a_0)\,x) =
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}\,(Ax\,x))\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a_0\,x)$
   for every $a_0 \in A$ and every $x \in X$. The new $\varphi$ field lets downstream consumers
   (notably the Finset variant) recover witnesses for arbitrary $A^0$-elements inside the single
   shared $B$. Concretely, the witness construction takes $B := \mathrm{ULift}.\{v\}\,A$, $Bx\,x :=
   \mathrm{ULift}.\{u\}\,(Ax\,x)$, and $\varphi := \mathrm{ULift.up}$ as the canonical ring iso $A
   \cong B$.
   \textbf{Step 1: extract $a_0$.} By $\mathrm{aux:iteratedExtension\_zero}$,
   $\mathrm{IteratedExtension}\,iA\,0 = \mathrm{AdjoinSubring}\,iA.\mathrm{toSpring}\,\emptyset$.
   Apply $\mathrm{aux:adjoinSubring\_empty\_eq\_pi\_range}$ to the hypothesis $a \in
   \mathrm{IteratedExtension}\,iA\,0$: obtain $a_0 : A$ with $a\,x =
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a_0\,x)$
   for every $x$.

   \textbf{Step 2: carrier.} Set $B := \mathrm{ULift}.\{v\}\,A$ and $Bx\,x :=
   \mathrm{ULift}.\{u\}\,(Ax\,x)$. The $\mathrm{CommRing}$ / $\mathrm{IsDomain}$ instances are the
   canonical $\mathrm{ULift}$ transports (\texttt{inferInstance}).

   \textbf{Step 3: spring triple.} Take $tB :=
   \mathrm{aux:springTriple\_ulift}\,iA.\mathrm{toSpring}$. By construction,
   $tB.\mathrm{incl}\,(\mathrm{ULift.up}\,a')\,x =
   \mathrm{ULift.up}\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a'\,x)$.

   \textbf{Step 4: extension.} Take $h_{\mathrm{ext}} := \mathrm{aux:extension\_ulift}\,iA$.

   \textbf{Step 5: embedding.} Define $embB\,x : Bx\,x \to+* \mathrm{FractionRing}(Ax\,x)$ as
   $embB\,x\,c :=
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))\,(\mathrm{ULift.down}\,c)$. This is
   the embedding in the statement of $\mathrm{aux:index\_ulift\_axioms}$.

   \textbf{Step 6: $h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3}$.} All three are the
   conclusion of $\mathrm{aux:index\_ulift\_axioms}\,iA$. Destructure that lemma to obtain the
   injectivity, axiom-2 and axiom-3 fields.

   \textbf{Step 7: $\varphi$ and its compatibility.} Define $\varphi :=
   \mathrm{ULift.ringEquiv}.\mathrm{symm}.\mathrm{toRingHom} : A \to+* B$. For $a' : A$ and $x : X$:
   \[
   embB\,x\,(tB.\mathrm{incl}\,(\varphi\,a')\,x) =
   embB\,x\,(\mathrm{ULift.up}\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a'\,x)) =
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a'\,x),
   \]
   where the last equality is $\mathrm{ULift.down\_up}$. Closed by $\mathrm{rfl}$ (or
   $\mathrm{simp}\,[\mathrm{ULift.down\_up}, \mathrm{springTriple\_ulift}]$).

   \textbf{Step 8: witness $b_0$.} Take $b_0 := \varphi\,a_0 = \mathrm{ULift.up}\,a_0$. Then
   $embB\,x\,(tB.\mathrm{incl}\,b_0\,x)$ equals (by step 7 applied at $a_0$)
   $\mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}(Ax\,x))\,(iA.\mathrm{toSpring}.\mathrm{incl}\,a_0\,x)
   = a\,x$ (step 1).

   \textbf{Step 9: assemble.} Return $\langle \mathrm{ULift}\,A, (\lambda x,
   \mathrm{ULift}\,(Ax\,x)), \_, \_, \_, tB, h_{\mathrm{ext}}, embB, h_{\mathrm{inj}},
   h_{\mathrm{ax}2}, h_{\mathrm{ax}3}, \langle b_0, hb_0\rangle, \langle \varphi,
   h\varphi\rangle\rangle$.

   \textbf{Automation hint.} \texttt{intro a ha; rw [iteratedExtension\_zero] at ha; obtain
   $\langle$a0, hpt$\rangle$ := (adjoinSubring\_empty\_eq\_pi\_range \_ a).mp ha; obtain
   $\langle$hInj, hAx2, hAx3$\rangle$ := index\_ulift\_axioms iA; refine $\langle$ULift A, fun x =>
   ULift (Ax x), inferInstance, inferInstance, inferInstance, springTriple\_ulift iA.toSpring,
   extension\_ulift iA, fun x => (algebraMap (Ax x) (FractionRing (Ax x))).comp (ULift.ringEquiv (α
   := Ax x)).toRingHom, hInj, hAx2, hAx3, $\langle$ULift.up a0, fun x => ?\_$\rangle$,
   $\langle$ULift.ringEquiv.symm.toRingHom, fun a' x => ?\_$\rangle$$\rangle$; \cdot simpa
   [springTriple\_ulift] using (hpt x).symm; \cdot simp [springTriple\_ulift, ULift.down\_up]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_vExtension_struct_base.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) :
    ∀ (a : ∀ x, FractionRing (Ax x)), a ∈ IteratedExtension iA 0 →
      ∃ (B : Type (max u v)) (Bx : X → Type (max u v))
        (_ : CommRing B) (_ : (x : X) → CommRing (Bx x))
        (_ : ∀ x, IsDomain (Bx x))
        (tB : SpringTriple X B Bx) (_h_ext : Extension iA.toSpring tB)
        (embB : ∀ x, Bx x →+* FractionRing (Ax x)),
        (∀ x, Function.Injective (embB x)) ∧
        (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B),
            embB p.1 (tB.incl b p.1) ≠ 0 →
              (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
              ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
                  embB p.2 (tB.incl b p.2) ≠ 0)) ∧
        (∀ b : B, ∃ N : ℕ, 0 < N ∧
            ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
              embB p.1 (tB.incl b p.1) ≠ 0 →
                ((1 : NNRat) / 2) ^ N ≤
                  (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1))) ∧
        (∃ b₀ : B, ∀ x, embB x (tB.incl b₀ x) = a x) ∧
        (∃ φ : A →+* B, ∀ (a₀ : A) (x : X),
            embB x (tB.incl (φ a₀) x) =
              (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a₀ x)) := by
                                                                                      intro a ha
                                                                                      rw [iteratedExtension_zero] at ha
                                                                                      obtain ⟨a0, hpt⟩ := (adjoinSubring_empty_eq_pi_range iA.toSpring a).mp ha
                                                                                      obtain ⟨hD, tB, htB⟩ := springTriple_ulift iA.toSpring
                                                                                      have hExt := extension_ulift iA tB htB
                                                                                      refine ⟨ULift A, fun x => ULift (Ax x), inferInstance, inferInstance, hD,
                                                                                              tB, hExt,
                                                                                              fun x => (algebraMap (Ax x) (FractionRing (Ax x))).comp
                                                                                                        (ULift.ringEquiv : ULift (Ax x) ≃+* Ax x).toRingHom,
                                                                                              ?_, ?_, ?_,
                                                                                              ⟨ULift.up a0, ?_⟩,
                                                                                              ⟨(ULift.ringEquiv : ULift A ≃+* A).symm.toRingHom, ?_⟩⟩
                                                                                      · -- injective
                                                                                        intro x u v huv
                                                                                        have h1 : (algebraMap (Ax x) (FractionRing (Ax x))) (ULift.ringEquiv u) =
                                                                                                  (algebraMap (Ax x) (FractionRing (Ax x))) (ULift.ringEquiv v) := huv
                                                                                        have h2 := IsFractionRing.injective (Ax x) (FractionRing (Ax x)) h1
                                                                                        exact (ULift.ringEquiv (R := Ax x)).injective h2
                                                                                      · -- axiom 2
                                                                                        rintro p hp ⟨a'⟩ hne
                                                                                        have e1 : tB.incl ⟨a'⟩ p.1 = ⟨iA.toSpring.incl a' p.1⟩ := htB a' p.1
                                                                                        have e2 : tB.incl ⟨a'⟩ p.2 = ⟨iA.toSpring.incl a' p.2⟩ := htB a' p.2
                                                                                        show (iA.index.v p hp).toValuation
                                                                                                ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                                  (ULift.ringEquiv (tB.incl ⟨a'⟩ p.1))) ≤ 1 ∧
                                                                                             _
                                                                                        rw [e1, e2]
                                                                                        show (iA.index.v p hp).toValuation
                                                                                                ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                                  (iA.toSpring.incl a' p.1)) ≤ 1 ∧
                                                                                             ((iA.index.v p hp).toValuation
                                                                                                ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                                  (iA.toSpring.incl a' p.1)) = 1 ↔
                                                                                              (algebraMap (Ax p.2) (FractionRing (Ax p.2)))
                                                                                                  (iA.toSpring.incl a' p.2) ≠ 0)
                                                                                        have hne' : iA.toSpring.incl a' p.1 ≠ 0 := by
                                                                                          intro h
                                                                                          apply hne
                                                                                          show (algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                                (ULift.ringEquiv (tB.incl ⟨a'⟩ p.1)) = 0
                                                                                          rw [e1]
                                                                                          show (algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a' p.1) = 0
                                                                                          rw [h]; simp
                                                                                        obtain ⟨hle, hiff⟩ := iA.index.axiom2 p hp a' hne'
                                                                                        refine ⟨hle, ?_⟩
                                                                                        constructor
                                                                                        · intro heq
                                                                                          have hb2 := hiff.mp heq
                                                                                          intro hbad
                                                                                          apply hb2
                                                                                          exact (IsFractionRing.injective (Ax p.2) (FractionRing (Ax p.2)))
                                                                                            (by rw [hbad]; simp)
                                                                                        · intro hne2
                                                                                          apply hiff.mpr
                                                                                          intro hbad
                                                                                          apply hne2
                                                                                          show (algebraMap (Ax p.2) (FractionRing (Ax p.2))) (iA.toSpring.incl a' p.2) = 0
                                                                                          rw [hbad]; simp
                                                                                      · -- axiom 3
                                                                                        rintro ⟨a'⟩
                                                                                        obtain ⟨N, hN, hbound⟩ := iA.index.axiom3 a'
                                                                                        refine ⟨N, hN, ?_⟩
                                                                                        intro p hp hne
                                                                                        have e1 : tB.incl ⟨a'⟩ p.1 = ⟨iA.toSpring.incl a' p.1⟩ := htB a' p.1
                                                                                        have hne' : iA.toSpring.incl a' p.1 ≠ 0 := by
                                                                                          intro h
                                                                                          apply hne
                                                                                          show (algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                                (ULift.ringEquiv (tB.incl ⟨a'⟩ p.1)) = 0
                                                                                          rw [e1]
                                                                                          show (algebraMap (Ax p.1) (FractionRing (Ax p.1))) (iA.toSpring.incl a' p.1) = 0
                                                                                          rw [h]; simp
                                                                                        show ((1 : NNRat) / 2) ^ N ≤
                                                                                          (iA.index.v p hp).toValuation
                                                                                            ((algebraMap (Ax p.1) (FractionRing (Ax p.1)))
                                                                                              (ULift.ringEquiv (tB.incl ⟨a'⟩ p.1)))
                                                                                        rw [e1]
                                                                                        exact hbound p hp hne'
                                                                                      · -- witness: embB x (tB.incl (ULift.up a0) x) = a x
                                                                                        intro x
                                                                                        show (algebraMap (Ax x) (FractionRing (Ax x))) (ULift.ringEquiv (tB.incl ⟨a0⟩ x)) = a x
                                                                                        rw [htB a0 x]
                                                                                        show (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a0 x) = a x
                                                                                        exact (hpt x).symm
                                                                                      · -- φ compat
                                                                                        intro a' x
                                                                                        show (algebraMap (Ax x) (FractionRing (Ax x)))
                                                                                            (ULift.ringEquiv (tB.incl ((ULift.ringEquiv : ULift A ≃+* A).symm a') x)) =
                                                                                            (algebraMap (Ax x) (FractionRing (Ax x))) (iA.toSpring.incl a' x)
                                                                                        have h : (ULift.ringEquiv : ULift A ≃+* A).symm a' = ⟨a'⟩ := rfl
                                                                                        rw [h, htB a' x]
                                                                                        rfl


end

section
/- Natural language: Closure-induction transport of pullbacks against a fixed v-extension. Let $iA :
   \mathrm{IndexedSpring}\,X\,A\,Ax$ with $X : \mathrm{Type}\,u$ and $Ax : X \to \mathrm{Type}\,v$.
   Let $V = \langle B, Bx, tB, h_{\mathrm{ext}}, embB, h_{\mathrm{inj}}, h_{\mathrm{ax}2},
   h_{\mathrm{ax}3}\rangle$ be a v-extension of $iA$ with $B, Bx : \mathrm{Type}\,(\max u\,v)$. Let
   $G \subseteq \forall x, \mathrm{FractionRing}(Ax\,x)$ be a $\mathrm{Finset}$ such that every $g
   \in G$ has a pullback witness in $V$: $\tilde g \in B$ with $embB\,x\,(tB.\mathrm{incl}\,\tilde
   g\,x) = g\,x$ for all $x$. Then for every $a \in \mathrm{Subring.closure}\,G$ (as a subring of
   the product ring $\forall x, \mathrm{FractionRing}(Ax\,x)$), there exists a witness $\tilde a \in
   B$ with $embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) = a\,x$ for all $x$. The v-extension $V$ is
   fixed — no merging is needed because the ring operations of $B$ already realise the ring
   operations of the closure.
   By $\mathrm{Subring.closure\_induction}$ on $a$ with predicate $P(a) := \exists \tilde a \in B,\
   \forall x,\ embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) = a\,x$. \textbf{Generator case ($g \in
   G$):} apply the per-generator hypothesis directly to obtain $\tilde g$. \textbf{Zero:} take
   $\tilde a := 0 \in B$; both $tB.\mathrm{incl}$ and $embB\,x$ are ring homs, so they send $0$ to
   $0$, and $a\,x = 0$ in the pointwise zero. \textbf{One:} same with $\tilde a := 1 \in B$.
   \textbf{Addition / multiplication / negation:} given $a, a'$ with witnesses $\tilde a, \tilde a'
   \in B$, take $\tilde a + \tilde a'$ (resp.\ $\tilde a \cdot \tilde a'$, $-\tilde a$). The
   embedding equation follows because $embB\,x \circ tB.\mathrm{incl}(-)\,x$ is a ring hom on $B$,
   hence preserves $+, \cdot, -$, and the pointwise ring operations on $\forall x,
   \mathrm{FractionRing}(Ax\,x)$ are exactly the target. Since $\mathrm{Subring.closure}$ in a
   $\mathrm{CommRing}$ closes under $\{0, 1, +, \cdot, -\}$, these six cases exhaust the induction.
   Purely algebraic — no v-extension merging, no valuation manipulation, the fixed $V$ carries
   everything. Automation hint: \texttt{intro a ha; refine Subring.closure\_induction (s := (G : Set
   \_)) (p := fun q \_ => $\exists$ $\tilde q$ : B, $\forall$ x, embB x (tB.incl $\tilde q$ x) = q
   x) ?\_gen ?\_zero ?\_one ?\_add ?\_neg ?\_mul ha;}\\
   \texttt{\quad \textperiodcentered\ intro g hg; exact \_hG g (Finset.mem\_coe.mp hg);}\\
   \texttt{\quad \textperiodcentered\ exact $\langle$0, fun x => by simp$\rangle$;}\\
   \texttt{\quad \textperiodcentered\ exact $\langle$1, fun x => by simp$\rangle$;}\\
   \texttt{\quad \textperiodcentered\ rintro a a' \_ \_ $\langle$$\tilde a$, h$\tilde a$$\rangle$
   $\langle$$\tilde a'$, h$\tilde a'$$\rangle$; exact $\langle$$\tilde a$+$\tilde a'$, fun x => by
   simp [map\_add, h$\tilde a$, h$\tilde a'$, Pi.add\_apply]$\rangle$;}\\
   \texttt{\quad \textperiodcentered\ analogous for neg, mul}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_subring_closure_witness.{u, v}
    {X : Type u} {A : Type*} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (_iA : IndexedSpring X A Ax)
    {B : Type (max u v)} {Bx : X → Type (max u v)}
    [CommRing B] [(x : X) → CommRing (Bx x)] [∀ x, IsDomain (Bx x)]
    (tB : SpringTriple X B Bx)
    (embB : ∀ x, Bx x →+* FractionRing (Ax x))
    (G : Finset (∀ x, FractionRing (Ax x)))
    (_hG : ∀ g ∈ G, ∃ gTilde : B, ∀ x, embB x (tB.incl gTilde x) = g x) :
    ∀ a ∈ Subring.closure ((G : Set (∀ x, FractionRing (Ax x)))),
      ∃ aTilde : B, ∀ x, embB x (tB.incl aTilde x) = a x := by
                                                              intro a ha
                                                              refine Subring.closure_induction
                                                                (s := (G : Set (∀ x, FractionRing (Ax x))))
                                                                (p := fun q _ => ∃ qTilde : B, ∀ x, embB x (tB.incl qTilde x) = q x)
                                                                ?gen ?zero ?one ?add ?neg ?mul ha
                                                              · intro g hg
                                                                exact _hG g hg
                                                              · refine ⟨0, fun x => ?_⟩
                                                                simp
                                                              · refine ⟨1, fun x => ?_⟩
                                                                simp
                                                              · rintro a₁ a₂ _ _ ⟨ã₁, hã₁⟩ ⟨ã₂, hã₂⟩
                                                                refine ⟨ã₁ + ã₂, fun x => ?_⟩
                                                                simp [map_add, hã₁ x, hã₂ x, Pi.add_apply]
                                                              · rintro a₁ _ ⟨ã₁, hã₁⟩
                                                                refine ⟨-ã₁, fun x => ?_⟩
                                                                simp [map_neg, hã₁ x, Pi.neg_apply]
                                                              · rintro a₁ a₂ _ _ ⟨ã₁, hã₁⟩ ⟨ã₂, hã₂⟩
                                                                refine ⟨ã₁ * ã₂, fun x => ?_⟩
                                                                simp [map_mul, hã₁ x, hã₂ x, Pi.mul_apply]


end

section
/- Natural language: Sequential chaining of a finite family of single-generator $v$-extensions. Let
   $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$ with $X : \mathrm{Type}\,u$ and $Ax : X \to
   \mathrm{Type}\,v$. Let $V_0 = \langle B_0, Bx_0, tB_0, h_{\mathrm{ext},0}, embB_0,
   h_{\mathrm{inj},0}, h_{\mathrm{ax}2,0}, h_{\mathrm{ax}3,0}\rangle$ be a v-extension of $iA$ with
   $B_0, Bx_0 : \mathrm{Type}\,(\max u\,v)$. Let $S \subseteq (\forall x,
   \mathrm{FractionRing}(Ax\,x)) \times (\forall x, \mathrm{FractionRing}(Ax\,x))$ be a
   $\mathrm{Finset}$ of pairs $(u, v)$ such that every $(u, v) \in S$ satisfies $(u, v) \in
   \mathrm{GofIndexedSpring}\,iA$ and both $u$ and $v$ have pullback witnesses in $V_0$ (witnesses
   $\tilde u, \tilde v \in B_0$ with $embB_0\,x\,(tB_0.\mathrm{incl}\,\tilde u\,x) = u\,x$,
   similarly for $v$). Then there exists a v-extension $V' = \langle C, Cx, tC, h_{\mathrm{ext}},
   embC, \ldots\rangle$ of $iA$ with $C, Cx : \mathrm{Type}\,(\max u\,v)$, together with: (i) for
   every element $z$ already pulled back to $V_0$ (i.e.\ with witness $\tilde z \in B_0$ and
   $embB_0\,x\,(tB_0.\mathrm{incl}\,\tilde z\,x) = z\,x$), a pullback witness in $V'$; and (ii) for
   every $(u, v) \in S$, a pullback witness $\widehat{u/v} \in C$ of $u/v$. The construction
   proceeds by $\mathrm{Finset.induction}$ on $S$: each insertion applies
   $\mathrm{aux:vExtension\_extend\_one\_generator}$ once and composes with
   $\mathrm{aux:vExtension\_transitive}$.
   By $\mathrm{Finset.induction\_on}\,S$.

   \textbf{Base ($S = \emptyset$):} take $V' := V_0$ verbatim. The preservation clause (i): given
   $\tilde z \in B_0$ with $embB_0\,x\,(tB_0.\mathrm{incl}\,\tilde z\,x) = z\,x$, return $\tilde z$
   itself. Clause (ii) is vacuous: $\mathrm{Finset.not\_mem\_empty}$ discharges every $(u, v) \in
   \emptyset$.

   \textbf{Inductive step ($S = \mathrm{insert}\,(u, v)\,T$ with $(u, v) \notin T$):} Apply IH to
   $T$, obtaining a v-extension $V_T = (C_T, Cx_T, tC_T, hExt_T :
   \mathrm{Extension}\,iA.\mathrm{toSpring}\,tC_T, embC_T, \ldots)$ together with the
   witness-preservation map $hpres_T : \forall z\,\tilde z, \ldots \Rightarrow \exists \tilde z_T
   \in C_T, \ldots$ from clause (i), and pullbacks $\widehat{u'/v'} \in C_T$ from clause (ii) for
   every $(u', v') \in T$.

   \emph{Pull $u, v$'s $V_0$-witnesses into $V_T$.} By $\_hS\_witness$ at $(u, v) \in S$, obtain
   $\tilde u, \tilde v \in B_0$ with $embB_0\,x\,(tB_0.\mathrm{incl}\,\tilde u\,x) = u\,x$ and
   similarly for $v$. Feed these to $hpres_T$ at $u, \tilde u$ and at $v, \tilde v$, obtaining
   $\tilde u_T, \tilde v_T \in C_T$ with $embC_T\,x\,(tC_T.\mathrm{incl}\,\tilde u_T\,x) = u\,x$ and
   similarly for $\tilde v_T$.

   \emph{Apply $\mathrm{aux:vExtension\_extend\_one\_generator}$} to the v-extension $V_T$ of $iA$
   at the pair $(u, v)$ with witnesses $\tilde u_T, \tilde v_T$ and hypothesis $(u, v) \in
   \mathrm{GofIndexedSpring}\,iA$ (from $\_hS\_in\_G$ at $(u, v)$). This produces a v-extension $V'$
   \emph{of $V_T$} (i.e.\ $\mathrm{Extension}\,tC_T\,tC'$) together with: (a) a pullback $\tilde c
   \in C'$ of $u/v$, and crucially (b) a witness-lift map $\iota : C_T \to C'$ with
   $embC'\,x\,(tC'.\mathrm{incl}\,(\iota\,c)\,x) = embC_T\,x\,(tC_T.\mathrm{incl}\,c\,x)$ for every
   $c \in C_T$ and every $x$. \textbf{This $\iota$ is the structural bridge that closes the previous
   regression.}

   \emph{Extension to $iA$.} Compose $hExt_T$ with the new $\mathrm{Extension}\,tC_T\,tC'$ via
   $\mathrm{aux:vExtension\_transitive}$ to obtain $\mathrm{Extension}\,iA.\mathrm{toSpring}\,tC'$.

   \emph{Preservation clause (i) at the insert step.} Given $z$ and a $V_0$-witness $\tilde z \in
   B_0$, apply $hpres_T$ to obtain $\tilde z_T \in C_T$ with $embC_T\,x\,(tC_T.\mathrm{incl}\,\tilde
   z_T\,x) = z\,x$. Then transport with $\iota$: set $\tilde z' := \iota\,\tilde z_T$ and compute
   $embC'\,x\,(tC'.\mathrm{incl}\,\tilde z'\,x) = embC_T\,x\,(tC_T.\mathrm{incl}\,\tilde z_T\,x) =
   z\,x$ using clause (b) of $\mathrm{aux:vExtension\_extend\_one\_generator}$.

   \emph{Preservation clause (ii) for previously inserted pairs.} For $(u', v') \in T$, apply
   $\iota$ to the IH pullback $\widehat{u'/v'} \in C_T$: $\iota\,\widehat{u'/v'} \in C'$ satisfies
   the required equation by the same $\iota$-compatibility (b). For the new pair $(u, v)$, use the
   just-produced $\tilde c \in C'$. Union of the two cases covers all of $\mathrm{insert}\,(u,
   v)\,T$ by $\mathrm{Finset.mem\_insert}$ case-split.

   \textbf{This is the place the previous proof was stuck:} without clause (b) of
   $\mathrm{aux:vExtension\_extend\_one\_generator}$ there was no map $C_T \to C'$ to transport IH
   witnesses, and the preservation clauses could not be re-established at the insertion step.

   Automation hint: \texttt{induction S using Finset.induction\_on with | empty => refine
   $\langle$B$_0$, Bx$_0$, \_, \_, \_, tB$_0$, \_hExt$_0$, embB$_0$, \_hembB$_0$\_inj,
   \_h\_ax2\_B$_0$, \_h\_ax3\_B$_0$, ?\_, ?\_$\rangle$ <;> [(intro z $\tilde z$ h; exact
   $\langle$$\tilde z$, h$\rangle$); (intro p hp; exact absurd hp (Finset.not\_mem\_empty p))] |
   @insert uv T hT ih => obtain $\langle$C$_T$, Cx$_T$, \_, \_, \_, tC$_T$, hExt$_T$, embC$_T$,
   h\_inj$_T$, h\_ax2$_T$, h\_ax3$_T$, hpres$_T$, hwit$_T$$\rangle$ := ih (fun p hp => \_hS\_in\_G p
   (Finset.mem\_insert\_of\_mem hp)) (fun p hp => \_hS\_witness p (Finset.mem\_insert\_of\_mem hp));
   obtain $\langle$$\tilde u$, $\tilde v$, hu, hv$\rangle$ := \_hS\_witness (u, v)
   (Finset.mem\_insert\_self ..); obtain $\langle$$\tilde u_T$, hu$_T$$\rangle$ := hpres$_T$ u
   $\tilde u$ hu; obtain $\langle$$\tilde v_T$, hv$_T$$\rangle$ := hpres$_T$ v $\tilde v$ hv; obtain
   $\langle$C', Cx', \_, \_, \_, tC', hExt', embC', h\_inj', h\_ax2', h\_ax3', $\langle$$\tilde c$,
   h$\tilde c$$\rangle$, $\langle$$\iota$, h$\iota$$\rangle$$\rangle$ :=
   vExtension\_extend\_one\_generator iA tC$_T$ hExt$_T$ embC$_T$ h\_inj$_T$ h\_ax2$_T$ h\_ax3$_T$ u
   v $\tilde u_T$ $\tilde v_T$ hu$_T$ hv$_T$ (\_hS\_in\_G (u,v) (Finset.mem\_insert\_self ..));
   refine $\langle$C', Cx', \_, \_, \_, tC', vExtension\_transitive iA tC$_T$ hExt$_T$ tC' hExt',
   embC', h\_inj', h\_ax2', h\_ax3', ?pres, ?wit$\rangle$; \dots}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma vExtension_chain_finset.{u, v}
    {X : Type u} {A : Type*} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {B₀ : Type (max u v)} {Bx₀ : X → Type (max u v)}
    [CommRing B₀] [(x : X) → CommRing (Bx₀ x)] [∀ x, IsDomain (Bx₀ x)]
    (tB₀ : SpringTriple X B₀ Bx₀) (_hExt₀ : Extension iA.toSpring tB₀)
    (embB₀ : ∀ x, Bx₀ x →+* FractionRing (Ax x))
    (_hembB₀_inj : ∀ x, Function.Injective (embB₀ x))
    (_h_ax2_B₀ : ∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B₀),
        embB₀ p.1 (tB₀.incl b p.1) ≠ 0 →
          (iA.index.v p hp).toValuation (embB₀ p.1 (tB₀.incl b p.1)) ≤ 1 ∧
          ((iA.index.v p hp).toValuation (embB₀ p.1 (tB₀.incl b p.1)) = 1 ↔
              embB₀ p.2 (tB₀.incl b p.2) ≠ 0))
    (_h_ax3_B₀ : ∀ b : B₀, ∃ N : ℕ, 0 < N ∧
        ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
          embB₀ p.1 (tB₀.incl b p.1) ≠ 0 →
            ((1 : NNRat) / 2) ^ N ≤
              (iA.index.v p hp).toValuation (embB₀ p.1 (tB₀.incl b p.1)))
    (S : Finset ((∀ x, FractionRing (Ax x)) × (∀ x, FractionRing (Ax x))))
    (_hS_in_G : ∀ p ∈ S, p ∈ GofIndexedSpring iA)
    (_hS_witness : ∀ p ∈ S, ∃ uTilde vTilde : B₀,
        (∀ x, embB₀ x (tB₀.incl uTilde x) = p.1 x) ∧
        (∀ x, embB₀ x (tB₀.incl vTilde x) = p.2 x)) :
    ∃ (C : Type (max u v)) (Cx : X → Type (max u v))
      (_ : CommRing C) (_ : (x : X) → CommRing (Cx x))
      (_ : ∀ x, IsDomain (Cx x))
      (tC : SpringTriple X C Cx) (_h_ext : Extension iA.toSpring tC)
      (embC : ∀ x, Cx x →+* FractionRing (Ax x)),
      (∀ x, Function.Injective (embC x)) ∧
      (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (c : C),
          embC p.1 (tC.incl c p.1) ≠ 0 →
            (iA.index.v p hp).toValuation (embC p.1 (tC.incl c p.1)) ≤ 1 ∧
            ((iA.index.v p hp).toValuation (embC p.1 (tC.incl c p.1)) = 1 ↔
                embC p.2 (tC.incl c p.2) ≠ 0)) ∧
      (∀ c : C, ∃ N : ℕ, 0 < N ∧
          ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
            embC p.1 (tC.incl c p.1) ≠ 0 →
              ((1 : NNRat) / 2) ^ N ≤
                (iA.index.v p hp).toValuation (embC p.1 (tC.incl c p.1))) ∧
      (∀ (z : ∀ x, FractionRing (Ax x)) (zTilde : B₀),
          (∀ x, embB₀ x (tB₀.incl zTilde x) = z x) →
            ∃ zTilde' : C, ∀ x, embC x (tC.incl zTilde' x) = z x) ∧
      (∀ p ∈ S, ∃ cTilde : C, ∀ x, embC x (tC.incl cTilde x) = p.1 x / p.2 x) := by
                                                                                   classical
                                                                                   induction S using Finset.induction_on with
                                                                                   | empty =>
                                                                                       refine ⟨B₀, Bx₀, inferInstance, inferInstance, inferInstance, tB₀, _hExt₀, embB₀, _hembB₀_inj,
                                                                                               _h_ax2_B₀, _h_ax3_B₀, ?_, ?_⟩
                                                                                       · -- preservation clause (i): identity
                                                                                         intro z zTilde hz
                                                                                         exact ⟨zTilde, hz⟩
                                                                                       · -- clause (ii): vacuous on ∅
                                                                                         intro p hp
                                                                                         exact absurd hp (Finset.notMem_empty p)
                                                                                   | @insert uv T hT ih =>
                                                                                       -- IH for T using hypotheses restricted from S = insert uv T
                                                                                       have hT_in_G : ∀ p ∈ T, p ∈ GofIndexedSpring iA := fun p hp =>
                                                                                         _hS_in_G p (Finset.mem_insert_of_mem hp)
                                                                                       have hT_witness : ∀ p ∈ T, ∃ uTilde vTilde : B₀,
                                                                                           (∀ x, embB₀ x (tB₀.incl uTilde x) = p.1 x) ∧
                                                                                           (∀ x, embB₀ x (tB₀.incl vTilde x) = p.2 x) := fun p hp =>
                                                                                         _hS_witness p (Finset.mem_insert_of_mem hp)
                                                                                       obtain ⟨CT, CxT, hCTR, hCxTR, hCxTD, tCT, hExtT, embCT,
                                                                                               h_inj_T, h_ax2_T, h_ax3_T, hpresT, hwitT⟩ := ih hT_in_G hT_witness
                                                                                       -- Pull u, v witnesses from B₀ to CT
                                                                                       obtain ⟨uTilde, vTilde, hu0, hv0⟩ :=
                                                                                         _hS_witness uv (Finset.mem_insert_self uv T)
                                                                                       obtain ⟨uTildeT, huT⟩ := hpresT uv.1 uTilde hu0
                                                                                       obtain ⟨vTildeT, hvT⟩ := hpresT uv.2 vTilde hv0
                                                                                       -- Apply one-generator extension
                                                                                       obtain ⟨C', Cx', hC'R, hCx'R, hCx'D, tC', hExt', embC',
                                                                                               h_inj', h_ax2', h_ax3', ⟨cTilde, hcTilde⟩, ⟨ι, hι⟩⟩ :=
                                                                                         vExtension_extend_one_generator iA tCT hExtT embCT h_inj_T h_ax2_T h_ax3_T
                                                                                           uv.1 uv.2 uTildeT vTildeT huT hvT
                                                                                           (_hS_in_G uv (Finset.mem_insert_self uv T))
                                                                                       refine ⟨C', Cx', hC'R, hCx'R, hCx'D, tC',
                                                                                               vExtension_transitive iA tCT hExtT tC' hExt',
                                                                                               embC', h_inj', h_ax2', h_ax3', ?_, ?_⟩
                                                                                       · -- preservation clause: pull through hpresT then ι
                                                                                         intro z zTilde hz
                                                                                         obtain ⟨zT, hzT⟩ := hpresT z zTilde hz
                                                                                         exact ⟨ι zT, fun x => (hι zT x).trans (hzT x)⟩
                                                                                       · -- clause (ii): case-split on insert
                                                                                         intro p hp
                                                                                         rcases Finset.mem_insert.mp hp with hp_eq | hp_T
                                                                                         · -- p = uv: use cTilde
                                                                                           subst hp_eq
                                                                                           exact ⟨cTilde, hcTilde⟩
                                                                                         · -- p ∈ T: lift IH witness via ι
                                                                                           obtain ⟨cT, hcT⟩ := hwitT p hp_T
                                                                                           exact ⟨ι cT, fun x => (hι cT x).trans (hcT x)⟩


end

section
/- Natural language: Strengthened finite-generation structure of
   $\mathrm{IteratedExtension}\,iA\,(n+1)$. Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$. For every
   $n \in \mathbb{N}$ and every $a \in \mathrm{IteratedExtension}\,iA\,(n+1)$, there exist a
   $\mathrm{Finset}\,G_0$ of elements of $\forall x, \mathrm{FractionRing}(Ax\,x)$ and a
   $\mathrm{Finset}\,S$ of pairs in $(\forall x, \mathrm{FractionRing}(Ax\,x)) \times (\forall x,
   \mathrm{FractionRing}(Ax\,x))$ such that: (i) every $g \in G_0$ satisfies $g \in
   \mathrm{IteratedExtension}\,iA\,n$; (ii) every $(u, v) \in S$ satisfies $u, v \in
   \mathrm{IteratedExtension}\,iA\,n$ and $(u, v) \in \mathrm{GofIndexedSpring}\,iA$; and (iii) $a
   \in \mathrm{Subring.closure}\,((G_0 : \mathrm{Set}\,\_) \cup \{q \mid \exists p \in S, q = p.1 /
   p.2\})$. This strengthens $\mathrm{aux:iteratedExtension\_succ\_closure}$ by also exhibiting a
   finite subset $G_0$ of $A^n$ generators (instead of the whole $A^n$).
   Mirrors the proof of $\mathrm{aux:iteratedExtension\_succ\_closure}$ but tracks finite
   $A^n$-generators alongside $S$. Unfold $\mathrm{IteratedExtension}\,iA\,(n+1)$ to its closure
   form: $\mathrm{Subring.closure}\,(A^n \cup S^n)$, with $S^n = \{q \mid \exists u, v \in A^n, (u,
   v) \in G(iA), q = u/v\}$.

   Run $\mathrm{Subring.closure\_induction}$ on $\mathrm{ha}$ with predicate
   \[ P(a) := \exists G_0 \in \mathrm{Finset}\,\_, S \in \mathrm{Finset}\,\_,
   (\forall g \in G_0, g \in A^n) \land
   (\forall p \in S, p.1, p.2 \in A^n \land p \in G(iA)) \land
   a \in \mathrm{Subring.closure}\,((G_0 : \mathrm{Set}\,\_) \cup \{q \mid \exists p \in S, q =
   p.1/p.2\}). \]

   \textbf{Monotonicity helper.} For finsets $G_0 \subseteq G_0'$ and $S \subseteq S'$,
   $\mathrm{Subring.closure}\,((G_0 : \mathrm{Set}\,\_) \cup \{q \mid \exists p \in S, q =
   p.1/p.2\}) \le \mathrm{Subring.closure}\,((G_0' : \mathrm{Set}\,\_) \cup \{q \mid \exists p \in
   S', q = p.1/p.2\})$ by $\mathrm{Subring.closure\_mono}$ + case split. Used to combine witnesses
   across binary operations.

   \textbf{Cases of $\mathrm{Subring.closure\_induction}$.}
   \begin{itemize}
   \item $\mathrm{mem}$ with $x \in A^n \cup S^n$: if $x \in A^n$, take $G_0 := \{x\}$ and $S :=
   \emptyset$; closure-membership via $\mathrm{Subring.subset\_closure}$ on the $G_0$ side. If $x
   \in S^n$, extract $\langle u, v, hu \in A^n, hv \in A^n, h_{uv} \in G(iA), hq : x = u/v\rangle$;
   take $G_0 := \emptyset$, $S := \{(u, v)\}$; closure-membership via
   $\mathrm{Subring.subset\_closure}$ on the $S$ side using $hq$.
   \item $\mathrm{zero}$, $\mathrm{one}$: $G_0 := \emptyset$, $S := \emptyset$, conclusion by
   $\mathrm{zero\_mem}$ / $\mathrm{one\_mem}$.
   \item $\mathrm{add}$, $\mathrm{mul}$ with IH-witnesses $(G_{0,x}, S_x)$, $(G_{0,y}, S_y)$: take
   $G_0 := G_{0,x} \cup G_{0,y}$, $S := S_x \cup S_y$; (i), (ii) by $\mathrm{Finset.mem\_union}$
   split; closure-membership by $\mathrm{add\_mem}$ / $\mathrm{mul\_mem}$ after monotonically
   enlarging both $x$- and $y$-witnesses to the union via the monotonicity helper.
   \item $\mathrm{neg}$: reuse $G_0, S$ from the IH; close with $\mathrm{neg\_mem}$.
   \end{itemize}

   Automation hint: \texttt{classical; change a $\in$ Subring.closure ((IteratedExtension iA n : Set
   \_) $\cup$ \{q $\mid$ $\exists$ a b, a $\in$ A$^n$ $\land$ b $\in$ A$^n$ $\land$ (a,b) $\in$ G
   $\land$ q = a/b\}) at ha; induction ha using Subring.closure\_induction with $\mid$ mem ...
   $\mid$ zero ... $\mid$ one ... $\mid$ add ... $\mid$ neg ... $\mid$ mul ...}. The new
   $G_0$-tracking adds no real proof obligation beyond the existing $S$-tracking; it is a parallel
   finset accumulator with the same union/empty operations.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_succ_closure_finset {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (a : ∀ x, FractionRing (Ax x)) (_ha : a ∈ IteratedExtension iA (n + 1)) :
    ∃ (G₀ : Finset (∀ x, FractionRing (Ax x)))
      (S : Finset ((∀ x, FractionRing (Ax x)) × (∀ x, FractionRing (Ax x)))),
      (∀ g ∈ G₀, g ∈ IteratedExtension iA n) ∧
      (∀ p ∈ S, p.1 ∈ IteratedExtension iA n ∧ p.2 ∈ IteratedExtension iA n ∧
        p ∈ GofIndexedSpring iA) ∧
      a ∈ Subring.closure ((G₀ : Set (∀ x, FractionRing (Ax x))) ∪
          { q : ∀ x, FractionRing (Ax x) | ∃ p ∈ S, q = p.1 / p.2 }) := by
                                                                          classical
                                                                          set P : (∀ x, FractionRing (Ax x)) → Prop := fun a =>
                                                                            ∃ (G₀ : Finset (∀ x, FractionRing (Ax x)))
                                                                              (S : Finset ((∀ x, FractionRing (Ax x)) × (∀ x, FractionRing (Ax x)))),
                                                                              (∀ g ∈ G₀, g ∈ IteratedExtension iA n) ∧
                                                                              (∀ p ∈ S, p.1 ∈ IteratedExtension iA n ∧ p.2 ∈ IteratedExtension iA n ∧
                                                                                p ∈ GofIndexedSpring iA) ∧
                                                                              a ∈ Subring.closure ((G₀ : Set (∀ x, FractionRing (Ax x))) ∪
                                                                                  { q : ∀ x, FractionRing (Ax x) | ∃ p ∈ S, q = p.1 / p.2 })
                                                                          change a ∈ Subring.closure
                                                                              ((IteratedExtension iA n : Set (∀ x, FractionRing (Ax x))) ∪
                                                                                { q : ∀ x, FractionRing (Ax x) |
                                                                                    ∃ u v : ∀ x, FractionRing (Ax x),
                                                                                      u ∈ IteratedExtension iA n ∧
                                                                                      v ∈ IteratedExtension iA n ∧
                                                                                      (u, v) ∈ GofIndexedSpring iA ∧ q = u / v }) at _ha
                                                                          have mono : ∀ (G₀ G₀' : Finset (∀ x, FractionRing (Ax x)))
                                                                              (S S' : Finset ((∀ x, FractionRing (Ax x)) × (∀ x, FractionRing (Ax x)))),
                                                                              G₀ ⊆ G₀' → S ⊆ S' →
                                                                              Subring.closure ((G₀ : Set (∀ x, FractionRing (Ax x))) ∪
                                                                                  { q | ∃ p ∈ S, q = p.1 / p.2 }) ≤
                                                                              Subring.closure ((G₀' : Set (∀ x, FractionRing (Ax x))) ∪
                                                                                  { q | ∃ p ∈ S', q = p.1 / p.2 }) := by
                                                                            intro G₀ G₀' S S' hG hS
                                                                            apply Subring.closure_mono
                                                                            rintro q (hq | hq)
                                                                            · exact Or.inl (hG hq)
                                                                            · obtain ⟨p, hpS, hq⟩ := hq
                                                                              exact Or.inr ⟨p, hS hpS, hq⟩
                                                                          suffices hgoal : P a by
                                                                            rcases hgoal with ⟨G₀, S, h1, h2, h3⟩
                                                                            exact ⟨G₀, S, h1, h2, h3⟩
                                                                          induction _ha using Subring.closure_induction with
                                                                          | mem x hx =>
                                                                              rcases hx with hxA | hxS
                                                                              · refine ⟨{x}, ∅, ?_, ?_, ?_⟩
                                                                                · intro g hg
                                                                                  rw [Finset.mem_singleton] at hg; subst hg; exact hxA
                                                                                · intro p hp; exact (Finset.notMem_empty _ hp).elim
                                                                                · apply Subring.subset_closure
                                                                                  left
                                                                                  simp
                                                                              · obtain ⟨u, v, hu, hv, huv, hq⟩ := hxS
                                                                                refine ⟨∅, {(u, v)}, ?_, ?_, ?_⟩
                                                                                · intro g hg; exact (Finset.notMem_empty _ hg).elim
                                                                                · intro p hp
                                                                                  rw [Finset.mem_singleton] at hp; subst hp
                                                                                  exact ⟨hu, hv, huv⟩
                                                                                · apply Subring.subset_closure
                                                                                  right
                                                                                  refine ⟨(u, v), ?_, hq⟩
                                                                                  simp
                                                                          | zero =>
                                                                              refine ⟨∅, ∅, ?_, ?_, ?_⟩
                                                                              · intro g hg; exact (Finset.notMem_empty _ hg).elim
                                                                              · intro p hp; exact (Finset.notMem_empty _ hp).elim
                                                                              · exact zero_mem _
                                                                          | one =>
                                                                              refine ⟨∅, ∅, ?_, ?_, ?_⟩
                                                                              · intro g hg; exact (Finset.notMem_empty _ hg).elim
                                                                              · intro p hp; exact (Finset.notMem_empty _ hp).elim
                                                                              · exact one_mem _
                                                                          | add x y _ _ ihx ihy =>
                                                                              obtain ⟨Gx, Sx, hGx, hSx, hxC⟩ := ihx
                                                                              obtain ⟨Gy, Sy, hGy, hSy, hyC⟩ := ihy
                                                                              refine ⟨Gx ∪ Gy, Sx ∪ Sy, ?_, ?_, ?_⟩
                                                                              · intro g hg
                                                                                rcases Finset.mem_union.mp hg with h | h
                                                                                · exact hGx g h
                                                                                · exact hGy g h
                                                                              · intro p hp
                                                                                rcases Finset.mem_union.mp hp with h | h
                                                                                · exact hSx p h
                                                                                · exact hSy p h
                                                                              · refine add_mem ?_ ?_
                                                                                · exact mono Gx (Gx ∪ Gy) Sx (Sx ∪ Sy)
                                                                                    Finset.subset_union_left Finset.subset_union_left hxC
                                                                                · exact mono Gy (Gx ∪ Gy) Sy (Sx ∪ Sy)
                                                                                    Finset.subset_union_right Finset.subset_union_right hyC
                                                                          | neg x _ ih =>
                                                                              obtain ⟨G₀, S, h1, h2, h3⟩ := ih
                                                                              exact ⟨G₀, S, h1, h2, neg_mem h3⟩
                                                                          | mul x y _ _ ihx ihy =>
                                                                              obtain ⟨Gx, Sx, hGx, hSx, hxC⟩ := ihx
                                                                              obtain ⟨Gy, Sy, hGy, hSy, hyC⟩ := ihy
                                                                              refine ⟨Gx ∪ Gy, Sx ∪ Sy, ?_, ?_, ?_⟩
                                                                              · intro g hg
                                                                                rcases Finset.mem_union.mp hg with h | h
                                                                                · exact hGx g h
                                                                                · exact hGy g h
                                                                              · intro p hp
                                                                                rcases Finset.mem_union.mp hp with h | h
                                                                                · exact hSx p h
                                                                                · exact hSy p h
                                                                              · refine mul_mem ?_ ?_
                                                                                · exact mono Gx (Gx ∪ Gy) Sx (Sx ∪ Sy)
                                                                                    Finset.subset_union_left Finset.subset_union_left hxC
                                                                                · exact mono Gy (Gx ∪ Gy) Sy (Sx ∪ Sy)
                                                                                    Finset.subset_union_right Finset.subset_union_right hyC


end

section
/- Natural language: Finset base case of the iterated extension v-extension structure lemma. Let $iA
   : \mathrm{IndexedSpring}\,X\,A\,Ax$ with $X : \mathrm{Type}\,u$ and $Ax : X \to
   \mathrm{Type}\,v$. For every $F : \mathrm{Finset}\,(\forall x, \mathrm{FractionRing}(Ax\,x))$
   such that every $a \in F$ lies in $\mathrm{IteratedExtension}\,iA\,0$, there exists a single
   v-extension of $iA$ with simultaneous witnesses for every element of $F$: types $B :
   \mathrm{Type}\,(\max u\,v)$ (a $\mathrm{CommRing}$) and $Bx : X \to \mathrm{Type}\,(\max u\,v)$
   (each a $\mathrm{CommRing}$ and an $\mathrm{IsDomain}$), a spring triple $tB :
   \mathrm{SpringTriple}\,X\,B\,Bx$, an extension $h_{\mathrm{ext}} :
   \mathrm{Extension}\,iA.\mathrm{toSpring}\,tB$, an injective embedding family $embB : \forall x,
   Bx\,x \to+* \mathrm{FractionRing}(Ax\,x)$, VExtension axioms 2 and 3 for $embB$, and for every $a
   \in F$ a witness $\tilde a \in B$ with $embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) = a\,x$ for all
   $x \in X$.
   By $\mathrm{aux:iteratedExtension\_zero}$, every $a \in F$ has $a \in
   \mathrm{AdjoinSubring}\,iA.\mathrm{toSpring}\,\emptyset$, i.e.\ $a$ lies in the range of $g :=
   \mathrm{Pi.ringHom}\,(\lambda x, \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}\,(Ax\,x))
   \circ \mathrm{Pi.evalRingHom}\,Ax\,x \circ iA.\mathrm{toSpring}.\mathrm{incl})$.

   \textbf{Step 1: extract shared v-extension via the strengthened base lemma.} Apply
   $\mathrm{aux:iteratedExtension\_vExtension\_struct\_base}$ to $iA$ at any fixed element of
   $\mathrm{IteratedExtension}\,iA\,0$ (say $0 \in A^0$, witnessed by $g\,0 = 0$). This yields the
   v-extension data $(B, Bx, hC, hCx, hD, tB, h_{\mathrm{ext}}, embB, h_{\mathrm{inj}},
   h_{\mathrm{ax}2}, h_{\mathrm{ax}3}, b_0, hb_0, \varphi, h_\varphi)$. Discard the seed witness
   $(b_0, hb_0)$; what we need is the ring hom $\varphi : A \to+* B$ together with its compatibility
   $h_\varphi$.

   \textbf{Step 2: per-element witnesses via $\varphi$.} For each $a \in F$ with $\_hF\,a$ giving $a
   \in A^0 = \mathrm{AdjoinSubring}\,iA.\mathrm{toSpring}\,\emptyset = g.\mathrm{range}$, extract
   the $A$-preimage $a_0(a)$ via $\mathrm{RingHom.mem\_range}$ (using $\mathrm{Subring.closure\_le}$
   applied to the empty-adjoin reduction $\mathrm{AdjoinSubring}\,iA.\mathrm{toSpring}\,\emptyset
   \le g.\mathrm{range}$, exactly as in the base lemma's own proof). Define $\tilde a :=
   \varphi\,(a_0(a)) \in B$. Witness equation: $embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) =
   embB\,x\,(tB.\mathrm{incl}\,(\varphi\,(a_0(a)))\,x) =
   \mathrm{algebraMap}\,(Ax\,x)\,(\mathrm{FractionRing}\,(Ax\,x))\,(iA.\mathrm{toSpring}.\mathrm{incl}\,(a_0(a))\,x)
   = g\,(a_0(a))\,x = a\,x$, where the second equality is $h_\varphi$ applied at $a_0(a)$ and $x$,
   and the last is the choice of $a_0(a)$ as $g$-preimage of $a$.

   \textbf{Step 3: assemble.} Return $(B, Bx, hC, hCx, hD, tB, h_{\mathrm{ext}}, embB,
   h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3}, h_F\_witnesses)$ where $h_F\_witnesses :
   \forall a \in F, \exists \tilde a, \forall x, embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) = a\,x$ is
   provided per-element by Step 2.

   Automation hint: \texttt{intro F hF; obtain $\langle$B, Bx, hC, hCx, hD, tB, hExt, embB, hInj,
   hax2, hax3, \_, \_, $\varphi$, h$\varphi$$\rangle$ := iteratedExtension\_vExtension\_struct\_base
   iA 0 (by rw [iteratedExtension\_zero]; exact (AdjoinSubring iA.toSpring $\emptyset$).zero\_mem);
   refine $\langle$B, Bx, hC, hCx, hD, tB, hExt, embB, hInj, hax2, hax3, ?\_$\rangle$; intro a ha;
   have ha0 := hF a ha; rw [iteratedExtension\_zero] at ha0; -- extract a0 as g-preimage of a via
   Subring.closure\_le on AdjoinSubring-empty (same calculation as the base lemma's proof); obtain
   $\langle$a0, ha0\_eq$\rangle$ := ha0\_in\_range; refine $\langle$$\varphi$ a0, fun x =>
   ?\_$\rangle$; rw [h$\varphi$ a0 x]; exact congr\_fun ha0\_eq x}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_vExtension_struct_finset_base.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    (F : Finset (∀ x, FractionRing (Ax x)))
    (_hF : ∀ a ∈ F, a ∈ IteratedExtension iA 0) :
    ∃ (B : Type (max u v)) (Bx : X → Type (max u v))
      (_ : CommRing B) (_ : (x : X) → CommRing (Bx x))
      (_ : ∀ x, IsDomain (Bx x))
      (tB : SpringTriple X B Bx) (_h_ext : Extension iA.toSpring tB)
      (embB : ∀ x, Bx x →+* FractionRing (Ax x)),
      (∀ x, Function.Injective (embB x)) ∧
      (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B),
          embB p.1 (tB.incl b p.1) ≠ 0 →
            (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
            ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
                embB p.2 (tB.incl b p.2) ≠ 0)) ∧
      (∀ b : B, ∃ N : ℕ, 0 < N ∧
          ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
            embB p.1 (tB.incl b p.1) ≠ 0 →
              ((1 : NNRat) / 2) ^ N ≤
                (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1))) ∧
      (∀ a ∈ F, ∃ aTilde : B, ∀ x, embB x (tB.incl aTilde x) = a x) := by
                                                                         have h0 : (0 : ∀ x, FractionRing (Ax x)) ∈ IteratedExtension iA 0 :=
                                                                           (IteratedExtension iA 0).zero_mem
                                                                         obtain ⟨B, Bx, hC, hCx, hD, tB, hExt, embB, hInj, hAx2, hAx3, _, ⟨φ, hφ⟩⟩ :=
                                                                           iteratedExtension_vExtension_struct_base iA 0 h0
                                                                         refine ⟨B, Bx, hC, hCx, hD, tB, hExt, embB, hInj, hAx2, hAx3, ?_⟩
                                                                         intro a ha
                                                                         have ha0 := _hF a ha
                                                                         rw [iteratedExtension_zero] at ha0
                                                                         obtain ⟨a0, ha0_pt⟩ := (adjoinSubring_empty_eq_pi_range iA.toSpring a).mp ha0
                                                                         refine ⟨φ a0, ?_⟩
                                                                         intro x
                                                                         rw [hφ a0 x]
                                                                         exact (ha0_pt x).symm


end

section
/- Natural language: Strengthened induction: for every $n \in \mathbb{N}$ and every $F :
   \mathrm{Finset}\,(\forall x, \mathrm{FractionRing}(Ax\,x))$ such that every $a \in F$ lies in
   $\mathrm{IteratedExtension}\,iA\,n$, there exists a \emph{single} v-extension of $iA$ that
   simultaneously witnesses every element of $F$. Concretely, with $X : \mathrm{Type}\,u$ and $Ax :
   X \to \mathrm{Type}\,v$, there exist $B : \mathrm{Type}\,(\max u\,v)$, $Bx : X \to
   \mathrm{Type}\,(\max u\,v)$ with the requisite $\mathrm{CommRing}$/$\mathrm{IsDomain}$ instances,
   a spring triple $tB : \mathrm{SpringTriple}\,X\,B\,Bx$, an extension $h_{\mathrm{ext}} :
   \mathrm{Extension}\,iA.\mathrm{toSpring}\,tB$, an injective embedding family $embB : \forall x,
   Bx\,x \to+* \mathrm{FractionRing}(Ax\,x)$, VExtension axioms 2 and 3 for $embB$, and for every $a
   \in F$ a witness $\tilde a \in B$ with $embB\,x\,(tB.\mathrm{incl}\,\tilde a\,x) = a\,x$ for all
   $x \in X$. The $\forall a \in F$ lies \emph{inside} the existential $\exists B$ — one v-extension
   serves all of $F$.
   Induction on $n$ with $F$ generalised. The strengthened statement aggregates over a finite set,
   so the IH yields a single v-extension over an arbitrary finite base set inside $A^n$ — exactly
   what the $n \to n+1$ step needs.

   \textbf{Base $n = 0$.} Direct application of
   $\mathrm{aux:iteratedExtension\_vExtension\_struct\_finset\_base}$ to $F$ and the hypothesis
   $\forall a \in F, a \in \mathrm{IteratedExtension}\,iA\,0$.

   \textbf{Step $n \to n+1$.} Fix $F$ with every $a \in F$ in $A^{n+1}$. For each $a \in F$ apply
   $\mathrm{aux:iteratedExtension\_succ\_closure\_finset}$ to obtain finsets $G_{0,a} \subseteq A^n$
   and $S_a$ of $A^n$-pairs in $G(iA)$ such that $a \in \mathrm{Subring.closure}\,((G_{0,a} :
   \mathrm{Set}\,\_) \cup \{q \mid \exists p \in S_a, q = p.1/p.2\})$. Aggregate:
   \[ G_0^* := \bigcup_{a \in F} G_{0,a}, \qquad S^* := \bigcup_{a \in F} S_a, \qquad
   H^* := G_0^* \cup \pi_1(S^*) \cup \pi_2(S^*) \subseteq A^n. \]
   All three are finsets ($\mathrm{Finset.biUnion}$ over the finite $F$); $H^* \subseteq A^n$ by the
   per-element guarantees of $\mathrm{aux:iteratedExtension\_succ\_closure\_finset}$.

   \textbf{IH step.} Apply the IH (strengthened induction at level $n$) to $H^*$ to obtain a single
   v-extension $V_* = (B_*, Bx_*, tB_*, h_{\mathrm{ext},*}, embB_*, \ldots)$ of $iA$ with a witness
   $\tilde h \in B_*$ for every $h \in H^*$. In particular every $g \in G_0^*$ has a witness $\tilde
   g \in B_*$, and every $(u, v) \in S^*$ has witnesses $\tilde u, \tilde v \in B_*$.

   \textbf{Chaining the $S^*$-quotients.} Apply $\mathrm{aux:vExtension\_chain\_finset}$ to $V_*$
   with $S := S^*$. The hypothesis $\forall p \in S^*, p \in G(iA)$ holds by aggregation; the
   witness hypothesis $\forall p \in S^*, \exists \tilde u, \tilde v \in B_*, \ldots$ holds because
   $H^*$ contains every $p.1, p.2$. The output is a v-extension $V' = (C, Cx, tC, h_{\mathrm{ext}},
   embC, \ldots)$ of $iA$ (the $\mathrm{Extension}\,iA.\mathrm{toSpring}\,tC$ comes directly from
   the chain output, no extra $\mathrm{vExtension\_transitive}$ needed) with: (a) the preservation
   clause: every $z$ with a $V_*$-witness has a $V'$-witness — in particular every $g \in G_0^*$ has
   a $V'$-witness; and (b) for every $(u, v) \in S^*$ a $V'$-witness of $u/v$.

   \textbf{Closure witness.} Set $G := G_0^* \cup \{q \mid \exists p \in S^*, q = p.1/p.2\}$ as a
   finset (the second component is the image of $S^*$ under $p \mapsto p.1/p.2$, finite by
   $\mathrm{Finset.image}$). Every $g \in G$ has a $V'$-witness by the just-established (a)+(b).
   Apply $\mathrm{aux:vExtension\_subring\_closure\_witness}$ to $V'$ with generator finset $G$ to
   extend witnesses to all of $\mathrm{Subring.closure}\,(G : \mathrm{Set}\,\_)$. For each $a \in
   F$, the closure of $G_{0,a} \cup \{p.1/p.2 \mid p \in S_a\}$ contains $a$ (by
   $\mathrm{aux:iteratedExtension\_succ\_closure\_finset}$) and is contained in
   $\mathrm{Subring.closure}\,(G : \mathrm{Set}\,\_)$ by $\mathrm{Subring.closure\_mono}$ on the
   inclusion $G_{0,a} \cup \{p.1/p.2 \mid p \in S_a\} \subseteq G$. Hence $a \in
   \mathrm{Subring.closure}\,(G : \mathrm{Set}\,\_)$, so
   $\mathrm{aux:vExtension\_subring\_closure\_witness}$ delivers $\tilde a \in C$ with
   $embC\,x\,(tC.\mathrm{incl}\,\tilde a\,x) = a\,x$.

   \textbf{Returning the v-extension.} Return $V' = (C, Cx, tC, h_{\mathrm{ext}}, embC,
   h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3})$ from the chain step, together with the
   family $a \mapsto \tilde a$ just constructed. This is a \emph{single} v-extension serving every
   $a \in F$, so the chaining-gap dissolves at the $\exists / \forall$ interface.

   Automation hint:
   \texttt{induction n generalizing F with}\\
   \texttt{$\mid$ zero => intro F hF; exact iteratedExtension\_vExtension\_struct\_finset\_base iA F
   hF}\\
   \texttt{$\mid$ succ n ih => intro F hF;}\\
   \texttt{\quad classical;}\\
   \texttt{\quad -- For each a $\in$ F: extract (G$_{0,a}$, S$_a$) via
   iteratedExtension\_succ\_closure\_finset.}\\
   \texttt{\quad choose G$_0$' S' hG' hS' hcl using fun a (ha : a $\in$ F) =>
   iteratedExtension\_succ\_closure\_finset iA n a (hF a ha);}\\
   \texttt{\quad let H : Finset \_ := F.biUnion (fun a => G$_0$' a) $\cup$ F.biUnion (fun a => (S'
   a).image Prod.fst) $\cup$ F.biUnion (fun a => (S' a).image Prod.snd);}\\
   \texttt{\quad have hH : $\forall$ h $\in$ H, h $\in$ IteratedExtension iA n := by intro h hh; --
   by Finset.mem\_union / mem\_biUnion / mem\_image, falls back on hG' / hS';}\\
   \texttt{\quad obtain $\langle$B$_*$, Bx$_*$, ..., tB$_*$, hExt$_*$, embB$_*$, ...,
   hwit$_*$$\rangle$ := ih H hH;}\\
   \texttt{\quad let Sstar : Finset \_ := F.biUnion (fun a => S' a);}\\
   \texttt{\quad have hSinG : $\forall$ p $\in$ Sstar, p $\in$ GofIndexedSpring iA := by intro p hp;
   -- mem\_biUnion + hS';}\\
   \texttt{\quad have hSw : $\forall$ p $\in$ Sstar, $\exists$ $\tilde u$ $\tilde v$, ... := by
   intro p hp; -- p.1, p.2 $\in$ H, use hwit$_*$;}\\
   \texttt{\quad obtain $\langle$C, Cx, ..., tC, hExt', embC, hInj', hAx2', hAx3', hpres,
   hquot$\rangle$ := vExtension\_chain\_finset iA tB$_*$ hExt$_*$ embB$_*$ ... Sstar hSinG hSw;}\\
   \texttt{\quad let G : Finset \_ := F.biUnion (fun a => G$_0$' a) $\cup$ Sstar.image (fun p => p.1
   / p.2);}\\
   \texttt{\quad have hGwit : $\forall$ g $\in$ G, $\exists$ $\tilde g$, embC x (tC.incl $\tilde g$
   x) = g x := by intro g hg; -- mem\_union case: G$_0$ side via hpres + hwit$_*$; quotient side via
   hquot;}\\
   \texttt{\quad have hclos := vExtension\_subring\_closure\_witness iA tC embC G hGwit;}\\
   \texttt{\quad refine $\langle$C, Cx, ..., tC, hExt', embC, hInj', hAx2', hAx3', ?\_$\rangle$;}\\
   \texttt{\quad intro a ha;}\\
   \texttt{\quad have ha\_in : a $\in$ Subring.closure ((G : Set \_)) :=}\\
   \texttt{\qquad Subring.closure\_mono (by -- inclusion of per-a generators into G via mem\_union +
   mem\_biUnion + mem\_image) (hcl a ha);}\\
   \texttt{\quad exact hclos a ha\_in.}

   The argument never merges independent v-extensions: the IH delivers one v-extension over the
   \emph{aggregated} finite base $H^*$, $\mathrm{aux:vExtension\_chain\_finset}$ extends it once for
   all $S^*$-quotients, and $\mathrm{aux:vExtension\_subring\_closure\_witness}$ closes under the
   ring operations. Every step preserves the VExtension axioms by the input lemmas' guarantees.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_vExtension_struct_finset.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (F : Finset (∀ x, FractionRing (Ax x)))
    (_hF : ∀ a ∈ F, a ∈ IteratedExtension iA n) :
    ∃ (B : Type (max u v)) (Bx : X → Type (max u v))
      (_ : CommRing B) (_ : (x : X) → CommRing (Bx x))
      (_ : ∀ x, IsDomain (Bx x))
      (tB : SpringTriple X B Bx) (_h_ext : Extension iA.toSpring tB)
      (embB : ∀ x, Bx x →+* FractionRing (Ax x)),
      (∀ x, Function.Injective (embB x)) ∧
      (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B),
          embB p.1 (tB.incl b p.1) ≠ 0 →
            (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
            ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
                embB p.2 (tB.incl b p.2) ≠ 0)) ∧
      (∀ b : B, ∃ N : ℕ, 0 < N ∧
          ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
            embB p.1 (tB.incl b p.1) ≠ 0 →
              ((1 : NNRat) / 2) ^ N ≤
                (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1))) ∧
      (∀ a ∈ F, ∃ aTilde : B, ∀ x, embB x (tB.incl aTilde x) = a x) := by
                                                                         induction n generalizing F with
                                                                         | zero => exact iteratedExtension_vExtension_struct_finset_base iA F _hF
                                                                         | succ n ih =>
                                                                           classical
                                                                           choose G₀ S hG hS hcl using
                                                                             fun a (ha : a ∈ F) => iteratedExtension_succ_closure_finset iA n a (_hF a ha)
                                                                           set H : Finset (∀ x, FractionRing (Ax x)) :=
                                                                             (F.attach.biUnion (fun p => G₀ p.1 p.2)) ∪
                                                                             (F.attach.biUnion (fun p => (S p.1 p.2).image Prod.fst)) ∪
                                                                             (F.attach.biUnion (fun p => (S p.1 p.2).image Prod.snd)) with hHdef
                                                                           have hH : ∀ h ∈ H, h ∈ IteratedExtension iA n := by
                                                                             intro h hh
                                                                             simp only [hHdef, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
                                                                                        true_and, Finset.mem_image] at hh
                                                                             rcases hh with ((⟨⟨a, ha⟩, hin⟩) | ⟨⟨a, ha⟩, p, hp, rfl⟩) | ⟨⟨a, ha⟩, p, hp, rfl⟩
                                                                             · exact hG a ha _ hin
                                                                             · exact (hS a ha p hp).1
                                                                             · exact (hS a ha p hp).2.1
                                                                           obtain ⟨Bstar, Bxstar, instCB, instCBx, instIDBx, tBstar, hExtstar,
                                                                                   embBstar, hInjstar, hAx2star, hAx3star, hwitstar⟩ := ih H hH
                                                                           set Sstar : Finset _ := F.attach.biUnion (fun p => S p.1 p.2) with hSstardef
                                                                           have hSinG : ∀ p ∈ Sstar, p ∈ GofIndexedSpring iA := by
                                                                             intro p hp
                                                                             simp only [hSstardef, Finset.mem_biUnion, Finset.mem_attach, true_and] at hp
                                                                             obtain ⟨⟨a, ha⟩, hp⟩ := hp
                                                                             exact (hS a ha p hp).2.2
                                                                           have hSw : ∀ p ∈ Sstar, ∃ uTilde vTilde : Bstar,
                                                                               (∀ x, embBstar x (tBstar.incl uTilde x) = p.1 x) ∧
                                                                               (∀ x, embBstar x (tBstar.incl vTilde x) = p.2 x) := by
                                                                             intro p hp
                                                                             have hpa : ∃ a ha, p ∈ S a ha := by
                                                                               simp only [hSstardef, Finset.mem_biUnion, Finset.mem_attach, true_and] at hp
                                                                               obtain ⟨⟨a, ha⟩, hp⟩ := hp
                                                                               exact ⟨a, ha, hp⟩
                                                                             obtain ⟨a, ha, hp'⟩ := hpa
                                                                             have hp1H : p.1 ∈ H := by
                                                                               simp only [hHdef, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
                                                                                          true_and, Finset.mem_image]
                                                                               left; right
                                                                               exact ⟨⟨a, ha⟩, p, hp', rfl⟩
                                                                             have hp2H : p.2 ∈ H := by
                                                                               simp only [hHdef, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
                                                                                          true_and, Finset.mem_image]
                                                                               right
                                                                               exact ⟨⟨a, ha⟩, p, hp', rfl⟩
                                                                             obtain ⟨u, hu⟩ := hwitstar p.1 hp1H
                                                                             obtain ⟨v, hv⟩ := hwitstar p.2 hp2H
                                                                             exact ⟨u, v, hu, hv⟩
                                                                           obtain ⟨C, Cx, instCC, instCCx, instIDCx, tC, hExtC, embC, hInjC, hAx2C, hAx3C,
                                                                                   hpres, hquot⟩ :=
                                                                             vExtension_chain_finset iA tBstar hExtstar embBstar hInjstar hAx2star hAx3star
                                                                               Sstar hSinG hSw
                                                                           set G : Finset (∀ x, FractionRing (Ax x)) :=
                                                                             (F.attach.biUnion (fun p => G₀ p.1 p.2)) ∪ Sstar.image (fun p => p.1 / p.2)
                                                                             with hGdef
                                                                           have hGwit : ∀ g ∈ G, ∃ gTilde : C, ∀ x, embC x (tC.incl gTilde x) = g x := by
                                                                             intro g hg
                                                                             simp only [hGdef, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
                                                                                        true_and, Finset.mem_image] at hg
                                                                             rcases hg with ⟨⟨a, ha⟩, hin⟩ | ⟨p, hp, rfl⟩
                                                                             · have hgH : g ∈ H := by
                                                                                 simp only [hHdef, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
                                                                                            true_and, Finset.mem_image]
                                                                                 left; left; exact ⟨⟨a, ha⟩, hin⟩
                                                                               obtain ⟨gstar, hgstar⟩ := hwitstar g hgH
                                                                               exact hpres g gstar hgstar
                                                                             · exact hquot p hp
                                                                           have hclos := vExtension_subring_closure_witness iA tC embC G hGwit
                                                                           refine ⟨C, Cx, instCC, instCCx, instIDCx, tC, hExtC, embC, hInjC, hAx2C, hAx3C, ?_⟩
                                                                           intro a ha
                                                                           apply hclos
                                                                           have hsub :
                                                                               (G₀ a ha : Set (∀ x, FractionRing (Ax x))) ∪
                                                                                 { q : ∀ x, FractionRing (Ax x) | ∃ p ∈ S a ha, q = p.1 / p.2 } ⊆
                                                                               (G : Set (∀ x, FractionRing (Ax x))) := by
                                                                             rintro x (hx | ⟨p, hp, rfl⟩)
                                                                             · show x ∈ (G : Set _)
                                                                               rw [Finset.mem_coe]
                                                                               simp only [hGdef, Finset.mem_union, Finset.mem_biUnion, Finset.mem_attach,
                                                                                          true_and, Finset.mem_image]
                                                                               left; exact ⟨⟨a, ha⟩, hx⟩
                                                                             · show p.1 / p.2 ∈ (G : Set _)
                                                                               rw [Finset.mem_coe]
                                                                               simp only [hGdef, Finset.mem_union, Finset.mem_image]
                                                                               right
                                                                               refine ⟨p, ?_, rfl⟩
                                                                               simp only [hSstardef, Finset.mem_biUnion, Finset.mem_attach, true_and]
                                                                               exact ⟨⟨a, ha⟩, hp⟩
                                                                           exact Subring.closure_mono hsub (hcl a ha)


end

section
/- Natural language: Let $iA$ be an indexed spring on $X$ with base $A$ and stalks $A_x$. For every
   $n \in \mathbb{N}$ and every $a \in \mathrm{IteratedExtension}\,iA\,n$ (with $a : \forall x,
   \mathrm{FractionRing}(A_x)$), there exists a v-extension of $iA$ containing $a$ — concretely,
   types $B$ and $Bx : X \to \mathrm{Type}$ with the requisite ring and domain instances, a spring
   triple $tB : \mathrm{SpringTriple}\,X\,B\,Bx$, an extension $h_{\mathrm{ext}} :
   \mathrm{Extension}\,iA.\mathrm{toSpring}\,tB$, an embedding family $embB : \forall x, Bx\,x \to+*
   \mathrm{FractionRing}(A_x)$ with each $embB\,x$ injective, proofs of VExtension axioms 2 and 3
   for the embedded structure, and a witness $b_0 \in B$ with $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) =
   a\,x$ for all $x \in X$. Note: the v-extension may depend on $a$ — the universal $\forall a$ is
   *outside* the existential $\exists B$, so different elements may be witnessed by different
   v-extensions.
   One-line corollary of $\mathrm{aux:iteratedExtension\_vExtension\_struct\_finset}$ applied to the
   singleton finset $F := \{a\}$.

   Fix $n$, $a \in \mathrm{IteratedExtension}\,iA\,n$. Apply
   $\mathrm{aux:iteratedExtension\_vExtension\_struct\_finset}$ to $iA$, $n$, $F := \{a\}$, and the
   hypothesis $\forall a' \in F, a' \in A^n$ (immediate from $a \in A^n$ and $a' = a$ for $a' \in
   \{a\}$, by $\mathrm{Finset.mem\_singleton}$). This produces a v-extension $V' = (B, Bx, tB,
   h_{\mathrm{ext}}, embB, h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3})$ of $iA$ and, for
   every $a' \in F$, a witness $\tilde{a'} \in B$ with $embB\,x\,(tB.\mathrm{incl}\,\tilde{a'}\,x) =
   a'\,x$. Instantiate at $a' = a$ (membership in $\{a\}$ via
   $\mathrm{Finset.mem\_singleton.mpr\,rfl}$) to obtain $b_0 := \tilde a$ with
   $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = a\,x$. Return $\langle B, Bx, \ldots, tB,
   h_{\mathrm{ext}}, embB, h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3}, b_0,
   \mathrm{hb_0}\rangle$.

   Automation hint: \texttt{intro a ha; obtain $\langle$B, Bx, hC, hCx, hD, tB, hExt, embB, hInj,
   hAx2, hAx3, hF$\rangle$ := iteratedExtension\_vExtension\_struct\_finset iA n \{a\} (by intro a'
   ha'; rw [Finset.mem\_singleton] at ha'; subst ha'; exact ha); obtain $\langle$b$_0$,
   hb$_0\rangle$ := hF a (Finset.mem\_singleton.mpr rfl); exact $\langle$B, Bx, hC, hCx, hD, tB,
   hExt, embB, hInj, hAx2, hAx3, b$_0$, hb$_0\rangle$}.

   This dissolves the chaining gap that broke the earlier per-element induction: the finset
   version's IH at level $n$ delivers a single v-extension over the aggregated finite base, so the
   $n \to n+1$ step never needs to merge two independent v-extensions of $iA$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_vExtension_struct.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ) :
    ∀ (a : ∀ x, FractionRing (Ax x)), a ∈ IteratedExtension iA n →
      ∃ (B : Type (max u v)) (Bx : X → Type (max u v))
        (_ : CommRing B) (_ : (x : X) → CommRing (Bx x))
        (_ : ∀ x, IsDomain (Bx x))
        (tB : SpringTriple X B Bx) (_h_ext : Extension iA.toSpring tB)
        (embB : ∀ x, Bx x →+* FractionRing (Ax x)),
        (∀ x, Function.Injective (embB x)) ∧
        (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B),
            embB p.1 (tB.incl b p.1) ≠ 0 →
              (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
              ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
                  embB p.2 (tB.incl b p.2) ≠ 0)) ∧
        (∀ b : B, ∃ N : ℕ, 0 < N ∧
            ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
              embB p.1 (tB.incl b p.1) ≠ 0 →
                ((1 : NNRat) / 2) ^ N ≤
                  (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1))) ∧
        (∃ b₀ : B, ∀ x, embB x (tB.incl b₀ x) = a x) := by
                                                          intro a ha
                                                          obtain ⟨B, Bx, hC, hCx, hD, tB, hExt, embB, hInj, hAx2, hAx3, hF⟩ :=
                                                            iteratedExtension_vExtension_struct_finset iA n {a}
                                                              (by intro a' ha'; rw [Finset.mem_singleton] at ha'; subst ha'; exact ha)
                                                          obtain ⟨b₀, hb₀⟩ := hF a (Finset.mem_singleton.mpr rfl)
                                                          exact ⟨B, Bx, hC, hCx, hD, tB, hExt, embB, hInj, hAx2, hAx3, b₀, hb₀⟩


end

section
/- Natural language: Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$. For every $n \in \mathbb{N}$ and
   every $m \in \mathrm{IteratedExtension}\,iA\,n$ (viewed as element of $\prod_x
   \mathrm{FractionRing}(A_x)$), the nonvanishing locus $\{x \in X \mid m\,x \neq 0\}$ is both open
   and compact in $X$.
   Apply $\mathrm{aux:iteratedExtension\_vExtension\_struct}\,iA\,n$ to obtain a v-extension
   $\langle B, Bx, tB, \ldots, embB, h_{\mathrm{inj}}, \ldots, h_{\mathrm{wit}}\rangle$ of $iA$ at
   level $n$. Apply $h_{\mathrm{wit}}$ to $m, hm$ to obtain $b_0 \in B$ with
   $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = m\,x$ for every $x$. By $\mathrm{aux:Induces\_empty}$,
   $\mathrm{Induces}\,tB\,\emptyset$. Set $c\,x :=
   \mathrm{algebraMap}\,(Bx\,x)\,(\mathrm{FractionRing}\,(Bx\,x))\,(tB.\mathrm{incl}\,b_0\,x)$; then
   $c \in \mathrm{AdjoinSubring}\,tB\,\emptyset$ (it is a generator). Unfolding $\mathrm{Induces}$
   at $c$ yields $\{x \mid c\,x \neq 0\}$ open and compact in $X$. Finally, $\{x \mid m\,x \neq 0\}
   = \{x \mid c\,x \neq 0\}$ pointwise: $m\,x = embB\,x\,(tB.\mathrm{incl}\,b_0\,x)$, and $embB\,x$
   together with the algebra map into FractionRing are injective ring homs, so $m\,x \neq 0 \iff
   tB.\mathrm{incl}\,b_0\,x \neq 0 \iff c\,x \neq 0$. Rewrite the goal along this set equality.
   Automation hint: \texttt{obtain $\langle$B, Bx, ..., embB, h\_inj, ..., hwit$\rangle$ :=
   iteratedExtension\_vExtension\_struct iA n; obtain $\langle$b0, hb0$\rangle$ := hwit m hm; have
   hI := Induces\_empty tB; set c := \ldots; have hc\_mem : c $\in$ AdjoinSubring tB $\emptyset$ :=
   Subring.subset\_closure (Or.inl $\langle$b0, rfl$\rangle$); obtain $\langle$hopen, hcomp$\rangle$
   := hI c hc\_mem; have hset : \{x | m x $\ne$ 0\} = \{x | c x $\ne$ 0\} := by ext x; \ldots; rw
   [hset]; exact $\langle$hopen, hcomp$\rangle$}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma IteratedExtension_d_isOpen_isCompact.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (m : ∀ x, FractionRing (Ax x)) (hm : m ∈ IteratedExtension iA n) :
    IsOpen {x | m x ≠ 0} ∧ IsCompact {x | m x ≠ 0} := by
                                                        obtain ⟨B, Bx, _, _, _, tB, _, embB, h_inj, _, _, b0, hb0⟩ :=
                                                          iteratedExtension_vExtension_struct iA n m hm
                                                        have hI : Induces tB ∅ := Induces_empty tB
                                                        set c : ∀ x, FractionRing (Bx x) :=
                                                          fun x => algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl b0 x) with hc_def
                                                        have hc_mem : c ∈ AdjoinSubring tB ∅ := by
                                                          apply Subring.subset_closure
                                                          exact Or.inl ⟨b0, rfl⟩
                                                        obtain ⟨hopen, hcomp⟩ := hI c hc_mem
                                                        have hset : {x | m x ≠ 0} = {x | c x ≠ 0} := by
                                                          ext x
                                                          have hmx : m x = embB x (tB.incl b0 x) := (hb0 x).symm
                                                          have hcx : c x = algebraMap (Bx x) (FractionRing (Bx x)) (tB.incl b0 x) := rfl
                                                          have hinjA : Function.Injective
                                                              (algebraMap (Bx x) (FractionRing (Bx x))) :=
                                                            FaithfulSMul.algebraMap_injective (Bx x) (FractionRing (Bx x))
                                                          constructor
                                                          · intro hmne hcz
                                                            apply hmne
                                                            have htz : tB.incl b0 x = 0 := hinjA (by rw [hcx] at hcz; rw [hcz, map_zero])
                                                            rw [hmx, htz, map_zero]
                                                          · intro hcne hmz
                                                            apply hcne
                                                            have htz : tB.incl b0 x = 0 := h_inj x (by rw [hmx] at hmz; rw [hmz, map_zero])
                                                            rw [hcx, htz, map_zero]
                                                        rw [hset]
                                                        exact ⟨hopen, hcomp⟩


end

section
/- Natural language: Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$. For every $m \in \uparrow(M\,iA)$,
   the set $\{x \in X \mid (\mathrm{MSpringTriple\_incl}\,iA)\,m\,x \neq 0\}$ is open and compact in
   $X$.
   By \autoref{aux:M_mem_iff_exists_n} applied to $m.\mathrm{val}$ with $m.2$, obtain $n \in
   \mathbb{N}$ with $m.\mathrm{val} \in \mathrm{IteratedExtension}\,iA\,n$. The set $\{x \mid
   (\mathrm{MSpringTriple\_incl}\,iA)\,m\,x \neq 0\}$ equals $\{x \mid m.\mathrm{val}\,x \neq 0\}$:
   unfolding $\mathrm{MSpringTriple\_incl}$ and $\mathrm{rangeRestrict}$, the value
   $(\mathrm{MSpringTriple\_incl}\,iA)\,m\,x$ has the same underlying $\mathrm{FractionRing}(A_x)$
   representative as $m.\mathrm{val}\,x$, and zero in the subring iff zero in the ambient ring.
   Apply \autoref{aux:IteratedExtension_d_isOpen_isCompact} at level $n$ to get the conclusion.
   Automation hint: \texttt{obtain $\langle$n, hn$\rangle$ := (M\_mem\_iff\_exists\_n iA m.val).1
   m.2; convert IteratedExtension\_d\_isOpen\_isCompact iA n m.val hn using 1; ext x; simp
   [MSpringTriple\_incl, ...]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma MSpringTriple_d_isOpen_isCompact.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (m : M iA) :
    IsOpen {x | MSpringTriple_incl iA m x ≠ 0} ∧
      IsCompact {x | MSpringTriple_incl iA m x ≠ 0} := by
                                                         obtain ⟨n, hn⟩ := (M_mem_iff_exists_n iA m.val).1 m.2
                                                         have hset : {x | MSpringTriple_incl iA m x ≠ 0} = {x | m.val x ≠ 0} := by
                                                           ext x
                                                           simp only [MSpringTriple_incl, Pi.ringHom_apply, Set.mem_setOf_eq, ne_eq,
                                                             Subtype.ext_iff, RingHom.rangeRestrict, RingHom.codRestrict, RingHom.coe_mk,
                                                             MonoidHom.coe_mk, OneHom.coe_mk, RingHom.coe_comp, Function.comp_apply,
                                                             Pi.evalRingHom_apply, Subring.coe_subtype, ZeroMemClass.coe_zero]
                                                           rfl
                                                         rw [hset]
                                                         exact IteratedExtension_d_isOpen_isCompact iA n m.val hn


end

section
/- Natural language: Let $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$. The family $\{\{x \in X \mid
   (\mathrm{MSpringTriple\_incl}\,iA)\,m\,x \neq 0\} \mid m \in \uparrow(M\,iA)\}$ is a topological
   basis of $X$.
   A family of open sets is a basis iff (i) each member is open, and (ii) every open set is a union
   of members of the family. (i) holds by \autoref{aux:MSpringTriple_d_isOpen_isCompact}. (ii)
   follows from $iA.\mathrm{toSpring}.d\_isTopologicalBasis$: the family $\{d_{iA}(a) \mid a \in
   A\}$ already covers every open by unions. Each base set $d_{iA}(a)$ appears in our family by
   taking $m = (\mathrm{algebraMap}) \circ iA.\mathrm{toSpring}.\mathrm{incl}\,a$ — this $m$ lies in
   $\mathrm{IteratedExtension}\,iA\,0 \subseteq M\,iA$, and its nonvanishing locus equals
   $d_{iA}(a)$ since the algebra map to the fraction ring is injective on the integral domain $A_x$
   (nonzero stays nonzero). Therefore any open is a union of base sets of iA, hence of sets in our
   family. Automation hint: \texttt{rw [TopologicalSpace.isTopologicalBasis\_iff]; refine
   $\langle$?\_, ?\_$\rangle$; · intro U hU; exact MSpringTriple\_d\_isOpen\_isCompact iA hU.choose
   |>.1; · intro x U hU hxU; obtain $\langle$V, $\langle$a, ha$\rangle$, hxV, hVU$\rangle$ :=
   iA.toSpring.d\_isTopologicalBasis.exists\_subset\_of\_mem\_open hxU hU; ...}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma MSpringTriple_d_isTopologicalBasis.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) :
    TopologicalSpace.IsTopologicalBasis
      {U | ∃ m : M iA, U = {x | MSpringTriple_incl iA m x ≠ 0}} := by
                                                                     refine TopologicalSpace.IsTopologicalBasis.of_isOpen_of_subset
                                                                       ?_ iA.toSpring.d_isTopologicalBasis ?_
                                                                     · rintro U ⟨m, rfl⟩
                                                                       exact (MSpringTriple_d_isOpen_isCompact iA m).1
                                                                     · rintro U ⟨a, rfl⟩
                                                                       set c : ∀ x, FractionRing (Ax x) :=
                                                                         fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a x) with hc_def
                                                                       have hc0 : c ∈ IteratedExtension iA 0 := by
                                                                         show c ∈ AdjoinSubring iA.toSpring ∅
                                                                         unfold AdjoinSubring
                                                                         apply Subring.subset_closure
                                                                         exact Or.inl ⟨a, rfl⟩
                                                                       have hcM : c ∈ M iA := (le_iSup (IteratedExtension iA) 0) hc0
                                                                       refine ⟨⟨c, hcM⟩, ?_⟩
                                                                       ext x
                                                                       simp only [Set.mem_setOf_eq, ne_eq, MSpringTriple_incl,
                                                                         Pi.ringHom_apply, Subtype.ext_iff, RingHom.rangeRestrict, RingHom.codRestrict,
                                                                         RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk, RingHom.coe_comp,
                                                                         Function.comp_apply, Pi.evalRingHom_apply, Subring.coe_subtype,
                                                                         ZeroMemClass.coe_zero]
                                                                       have hinj : Function.Injective (algebraMap (Ax x) (FractionRing (Ax x))) :=
                                                                         IsFractionRing.injective (Ax x) (FractionRing (Ax x))
                                                                       have hequiv : c x = 0 ↔ iA.toSpring.incl a x = 0 := by
                                                                         refine ⟨fun h => hinj (by simpa [hc_def] using h), fun h => by simp [hc_def, h]⟩
                                                                       -- Goal after simp is: ¬ c x = 0 ↔ ¬ iA.toSpring.incl a x = 0
                                                                       -- (since ↑(_ ⟨c,_⟩) = 0 is defeq to c x = 0)
                                                                       exact not_congr hequiv.symm


end

section
/- Natural language: Given an indexed spring $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$, define the
   spring triple $\mathrm{MSpringTriple}\,iA :
   \mathrm{SpringTriple}\,X\,\uparrow(M\,iA)\,(\mathrm{MFibre}_{iA})$ as the trivial
   $\mathrm{SpringTriple.mk}$ assembly with fields: $\mathrm{incl} :=
   \mathrm{MSpringTriple\_incl}\,iA$ (\autoref{def:MSpringTriple_incl}); $\mathrm{incl\_injective}
   := $ \autoref{aux:MSpringTriple_incl_injective}; $\mathrm{eval\_surjective} := $
   \autoref{aux:MSpringTriple_eval_surjective}; $d\_isOpen\_isCompact := $
   \autoref{aux:MSpringTriple_d_isOpen_isCompact}; $d\_isTopologicalBasis := $
   \autoref{aux:MSpringTriple_d_isTopologicalBasis}. No proof obligations remain in the def body —
   all four $\mathrm{SpringConditions}$ are discharged by referencing the helper lemmas.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
noncomputable def MSpringTriple.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) :
    SpringTriple X (M iA) (fun x => MFibre iA x) where
  incl := MSpringTriple_incl iA
  incl_injective := MSpringTriple_incl_injective iA
  eval_surjective := MSpringTriple_eval_surjective iA
  d_isOpen_isCompact := MSpringTriple_d_isOpen_isCompact iA
  d_isTopologicalBasis := MSpringTriple_d_isTopologicalBasis iA


end

section
/- Natural language: For a per-coordinate family of ring homomorphisms $\varphi_x :
   \mathrm{FractionRing}(A_x) \to L$ (with $L$ a field) and a set $s$ of elements of $\prod_x
   \mathrm{FractionRing}(A_x)$ each of whose lifted image is finite, every element of the subring
   closure of $s$ also has finite lifted image.
   By \texttt{Subring.closure\_induction}. For generators apply the hypothesis. For $0, 1$ the image
   is a singleton (each $\varphi_x$ sends $0 \mapsto 0$ and $1 \mapsto 1$). For $x + y$,
   $\mathrm{range}(\fun x \mapsto \varphi_x((x+y)\,x))$ is contained in the image of
   $\mathrm{range}(\fun x \mapsto \varphi_x(x\,x)) \times \mathrm{range}(\fun x \mapsto
   \varphi_x(y\,x))$ under addition. Similarly for $-x$ and $x*y$.</proof_text>
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma closure_lift_finite_image
    {X : Type*} {Ax : X → Type*} {L : Type*}
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    [Field L]
    (φ : (x : X) → FractionRing (Ax x) →+* L)
    (s : Set (∀ x, FractionRing (Ax x)))
    (hs : ∀ q ∈ s, Set.Finite (Set.range fun x => φ x (q x)))
    (q : ∀ x, FractionRing (Ax x)) (hq : q ∈ Subring.closure s) :
    Set.Finite (Set.range fun x => φ x (q x)) := by
                                                   induction hq using Subring.closure_induction with
                                                   | mem y hy => exact hs y hy
                                                   | zero =>
                                                       apply Set.Finite.subset (Set.finite_singleton (0 : L))
                                                       intro v hv
                                                       obtain ⟨x, hx⟩ := hv
                                                       simp at hx
                                                       exact hx.symm ▸ rfl
                                                   | one =>
                                                       apply Set.Finite.subset (Set.finite_singleton (1 : L))
                                                       intro v hv
                                                       obtain ⟨x, hx⟩ := hv
                                                       simp at hx
                                                       exact hx.symm ▸ rfl
                                                   | add a b _ _ iha ihb =>
                                                       refine Set.Finite.subset (iha.image2 (· + ·) ihb) ?_
                                                       intro v hv
                                                       obtain ⟨x, hx⟩ := hv
                                                       exact ⟨φ x (a x), ⟨x, rfl⟩, φ x (b x), ⟨x, rfl⟩, by simp [← hx, map_add]⟩
                                                   | neg a _ iha =>
                                                       refine Set.Finite.subset (iha.image (Neg.neg)) ?_
                                                       intro v hv
                                                       obtain ⟨x, hx⟩ := hv
                                                       refine ⟨φ x (a x), ⟨x, rfl⟩, ?_⟩
                                                       simp [← hx, map_neg]
                                                   | mul a b _ _ iha ihb =>
                                                       refine Set.Finite.subset (iha.image2 (· * ·) ihb) ?_
                                                       intro v hv
                                                       obtain ⟨x, hx⟩ := hv
                                                       exact ⟨φ x (a x), ⟨x, rfl⟩, φ x (b x), ⟨x, rfl⟩, by simp [← hx, map_mul]⟩


end

section
/- Natural language: If $a, b \in \prod_x \mathrm{FractionRing}(A_x)$ have finite lifted image under
   a family of ring homomorphisms $\varphi_x : \mathrm{FractionRing}(A_x) \to L$, then $a/b$ also
   has finite lifted image.
   $\varphi_x((a/b)\,x) = \varphi_x(a\,x) / \varphi_x(b\,x)$ by \texttt{map\_div\textsubscript{0}},
   so the range is contained in the image of the product of the two finite ranges under division.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma div_lift_finite_image
    {X : Type*} {Ax : X → Type*} {L : Type*}
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    [Field L]
    (φ : (x : X) → FractionRing (Ax x) →+* L)
    (a b : ∀ x, FractionRing (Ax x))
    (ha : Set.Finite (Set.range fun x => φ x (a x)))
    (hb : Set.Finite (Set.range fun x => φ x (b x))) :
    Set.Finite (Set.range fun x => φ x ((a / b) x)) := by
                                                         refine Set.Finite.subset (ha.image2 (· / ·) hb) ?_
                                                         intro v hv
                                                         obtain ⟨x, hx⟩ := hv
                                                         refine ⟨φ x (a x), ⟨x, rfl⟩, φ x (b x), ⟨x, rfl⟩, ?_⟩
                                                         simp only [Pi.div_apply, map_div₀] at hx ⊢
                                                         exact hx


end

section
/- Natural language: Let $(X, \{A_x\}, A), v$ be a simple indexed spring with simpleness witness
   $D$, and let $F := \mathrm{FractionRing}(D)$. For every $n \in \mathbb{N}$ and every $a \in A^n$,
   the set $\{a(x) \mid x \in X\} \subseteq F$ is finite.
   Induction on $n$. \textbf{Base case} $n = 0$: $a \in A^0 = A$
   (\autoref{aux:iteratedExtension_zero}), and by simpleness of $\mathbf{A}$ (\autoref{def:Simple})
   the image $\{a(x) \mid x \in X\} \subseteq D \subseteq F$ is finite. \textbf{Inductive step}:
   assume the claim for $n$. Let $a \in A^{n+1} = A^n[S^n] = \operatorname{Subring.closure}(A^n \cup
   S^n)$. By the polynomial-form description of $\operatorname{Subring.closure}$, $a = \sum_{i=1}^m
   p_i(a_i/b_i)$ for some $(a_i, b_i) \in G(\mathbf{A}^n, v)$ and univariate polynomials $p_i$ with
   coefficients in $A^n$. By the IH, $\{a_i(x)\}, \{b_i(x)\}$ are finite, hence $\{(a_i/b_i)(x) \mid
   x \in X\}$ is finite (finitely many pairs, $x/0 = 0$ convention adds at most one value). A
   univariate polynomial with $A^n$-coefficients evaluated at a value with finite image has finite
   image (Set.Finite closure under finite sums and products). The finite sum of finite images is
   finite. (Automation hint: induction on $n$ with \texttt{Nat.rec}; use \texttt{Set.Finite.image},
   \texttt{Set.Finite.union}, and the polynomial-form helper.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma mSim_iteratedExtension_image_finite {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    {D : Type*} [CommRing D] [IsDomain D]
    {f : ∀ x, Ax x →+* D} (hf_inj : ∀ x, Function.Injective (f x))
    (hsim : ∀ a : A, Set.Finite (Set.range fun x => f x (iA.toSpring.incl a x)))
    (n : ℕ) (a : ∀ x, FractionRing (Ax x)) (_ha : a ∈ IteratedExtension iA n) :
    Set.Finite
      (Set.range fun x =>
        IsFractionRing.lift (A := Ax x) (K := FractionRing (Ax x)) (L := FractionRing D)
          (g := (algebraMap D (FractionRing D)).comp (f x))
          ((IsFractionRing.injective D (FractionRing D)).comp (hf_inj x)) (a x)) := by
                                                                                      let φ : (x : X) → FractionRing (Ax x) →+* FractionRing D := fun x =>
                                                                                        IsFractionRing.lift (A := Ax x) (K := FractionRing (Ax x)) (L := FractionRing D)
                                                                                          (g := (algebraMap D (FractionRing D)).comp (f x))
                                                                                          ((IsFractionRing.injective D (FractionRing D)).comp (hf_inj x))
                                                                                      show Set.Finite (Set.range fun x => φ x (a x))
                                                                                      revert a
                                                                                      induction n with
                                                                                      | zero =>
                                                                                          intro a ha
                                                                                          rw [iteratedExtension_zero] at ha
                                                                                          have hclo : a ∈ Subring.closure
                                                                                              (Set.range (fun a₀ : A => fun x =>
                                                                                                algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a₀ x))) := by
                                                                                            have := ha
                                                                                            simp [AdjoinSubring] at this
                                                                                            exact this
                                                                                          refine closure_lift_finite_image φ _ ?_ a hclo
                                                                                          rintro q ⟨a₀, rfl⟩
                                                                                          have heq : (fun x => φ x
                                                                                                (algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a₀ x)))
                                                                                              = (algebraMap D (FractionRing D)) ∘ (fun x => f x (iA.toSpring.incl a₀ x)) := by
                                                                                            funext x
                                                                                            show IsFractionRing.lift _ ((algebraMap (Ax x) (FractionRing (Ax x))) _) = _
                                                                                            rw [IsFractionRing.lift_algebraMap]
                                                                                            rfl
                                                                                          show Set.Finite (Set.range fun x => φ x
                                                                                                ((fun x => algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a₀ x)) x))
                                                                                          rw [heq, Set.range_comp]
                                                                                          exact (hsim a₀).image _
                                                                                      | succ n ih =>
                                                                                          intro a ha
                                                                                          have hclo : a ∈ Subring.closure
                                                                                              ((IteratedExtension iA n : Set (∀ x, FractionRing (Ax x))) ∪
                                                                                                { q : ∀ x, FractionRing (Ax x) |
                                                                                                    ∃ a' b' : ∀ x, FractionRing (Ax x),
                                                                                                      a' ∈ IteratedExtension iA n ∧
                                                                                                      b' ∈ IteratedExtension iA n ∧
                                                                                                      (a', b') ∈ GofIndexedSpring iA ∧ q = a' / b' }) := ha
                                                                                          refine closure_lift_finite_image φ _ ?_ a hclo
                                                                                          rintro q (hin | ⟨a', b', ha', hb', _, rfl⟩)
                                                                                          · exact ih q hin
                                                                                          · exact div_lift_finite_image φ a' b' (ih a' ha') (ih b' hb')


end

section
/- Natural language: % SOURCE-LABEL: MSim
   Let $(X, \{A_x\}, A), v$ be a simple indexed spring (in the sense of \autoref{def:Simple}). Then
   $M(\mathbf{A})$ is simple.
   Let $D$ be a simpleness witness for $\mathbf{A}$ (\autoref{def:Simple}): an integral domain with
   $A_x \subseteq D$ and $\{a(x)\}$ finite in $D$ for every $a \in A$. Let $F :=
   \mathrm{FractionRing}(D)$; then $F$ is an integral domain (a field), $A_x \subseteq D \subseteq
   F$ for every $x$, and $A_x^* \subseteq F$ via the universal property of fraction rings (so every
   $A^n$ is a subring of $\prod_x A_x^* \subseteq \prod_x F$ at each fibre).

   \textbf{Main step.} By \autoref{aux:mSim_iteratedExtension_image_finite}, for every $n \in
   \mathbb{N}$ and every $a \in A^n$, the set $\{a(x) \mid x \in X\} \subseteq F$ is finite.

   \textbf{Conclusion.} By \autoref{aux:M_mem_iff_exists_n}, every $a \in M(\mathbf{A}).A$ lies in
   some $A^n$, so $\{a(x) \mid x \in X\} \subseteq F$ is finite by the previous step. Therefore
   $M(\mathbf{A})$ is simple with witness $R := F$. (Automation hint: \texttt{refine
   \ensuremath{\langle} FractionRing D, ?\_, ?\_ \ensuremath{\rangle}; intro a ha; obtain
   \ensuremath{\langle} n, han \ensuremath{\rangle} := (M\_mem\_iff\_exists\_n \_).mp ha; exact
   mSim\_iteratedExtension\_image\_finite n a han}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem MSim.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (hsim : Simple iA.toSpring) :
    Simple (MSpringTriple iA) := by
                                   obtain ⟨D, hD_cr, hD_dom, f, hf_inj, hf_fin⟩ := hsim
                                   refine ⟨FractionRing D, inferInstance, inferInstance, ?_, ?_, ?_⟩
                                   · intro x
                                     exact ((IsFractionRing.lift (A := Ax x) (K := FractionRing (Ax x)) (L := FractionRing D)
                                             (g := (algebraMap D (FractionRing D)).comp (f x))
                                             ((IsFractionRing.injective D (FractionRing D)).comp (hf_inj x))).comp
                                             (MFibre iA x).subtype)
                                   · intro x
                                     have hlift_inj : Function.Injective
                                         (IsFractionRing.lift (A := Ax x) (K := FractionRing (Ax x)) (L := FractionRing D)
                                           (g := (algebraMap D (FractionRing D)).comp (f x))
                                           ((IsFractionRing.injective D (FractionRing D)).comp (hf_inj x))) :=
                                       RingHom.injective _
                                     exact hlift_inj.comp Subtype.val_injective
                                   · rintro ⟨a, ha⟩
                                     obtain ⟨n, han⟩ := (M_mem_iff_exists_n iA a).mp ha
                                     exact mSim_iteratedExtension_image_finite iA hf_inj hf_fin n a han


end

section
/- Natural language: Universal property of $\mathbb{Z}[t_1, t_2]$: for $d, e \in A$ there exists a
   unique ring homomorphism $h : \mathbb{Z}[t_1, t_2] \to A$ with $h(t_1) = d$ and $h(t_2) = e$.
   Mathlib's $\operatorname{MvPolynomial.aeval}$ (or $\operatorname{MvPolynomial.eval2Hom}$).
   Standard universal property of the multivariate polynomial ring. (cf. MvPolynomial.aeval.)
   Automation hint: \texttt{exact MvPolynomial.aeval ![d, e]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma MvPolynomial_aeval {A : Type*} [CommRing A] (d e : A) :
    ∃! h : MvPolynomial (Fin 2) ℤ →+* A,
      h (MvPolynomial.X 0) = d ∧ h (MvPolynomial.X 1) = e := by
                                                               refine ⟨(MvPolynomial.aeval (R := ℤ) (S₁ := A) ![d, e]).toRingHom, ⟨?_, ?_⟩, ?_⟩
                                                               · simp
                                                               · simp
                                                               · rintro g ⟨hg0, hg1⟩
                                                                 apply MvPolynomial.ringHom_ext
                                                                 · intro r
                                                                   exact RingHom.congr_fun
                                                                     (RingHom.ext_int (g.comp MvPolynomial.C)
                                                                       ((MvPolynomial.aeval (R := ℤ) (S₁ := A) ![d, e]).toRingHom.comp MvPolynomial.C)) r
                                                                 · intro i
                                                                   fin_cases i
                                                                   · simpa using hg0
                                                                   · simpa using hg1


end

section
/- Natural language: Prime avoidance: for an ideal $I$ of $R$ and a finite family of ideals
   $(J_i)_{i \in s}$ with all but at most two of the $J_i$ prime, $I \subseteq \bigcup_{i \in s}
   J_i$ implies $I \subseteq J_i$ for some $i \in s$. Mathlib's
   $\operatorname{Ideal.subset\_union\_prime}$.
   Standard prime avoidance lemma from Mathlib. (cf. Ideal.subset_union_prime.) Automation hint:
   \texttt{exact Ideal.subset\_union\_prime ...}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma Ideal_subset_union_prime {ι : Type*} {R : Type*} [CommRing R]
    {s : Finset ι} {f : ι → Ideal R} (a b : ι)
    (hp : ∀ i ∈ s, i ≠ a → i ≠ b → (f i).IsPrime) {I : Ideal R} :
    ((I : Set R) ⊆ ⋃ i ∈ (s : Set ι), (f i : Set R)) → ∃ i ∈ s, I ≤ f i := by
                                                                             exact (Ideal.subset_union_prime a b hp).mp


end

section
/- Natural language: Let $(X, \{A_x\}, A)$ be a simple spring with witness ring $R$ and family $f_x
   : A_x \to R$ (\autoref{def:Simple}). For any $d, e \in A$, the joint image $\{(f_x(d(x)),
   f_x(e(x))) \mid x \in X\} \subseteq R \times R$ is finite (in the sense of
   $\mathrm{Set.Finite}$).
   By \autoref{def:Simple} applied to $d$, the set $S_d := \{f_x(t.\mathrm{incl}\,d\,x) \mid x \in
   X\}$ is finite; similarly $S_e$ for $e$. The joint image is contained in the finite product $S_d
   \times S_e$, since $(f_x(d(x)), f_x(e(x))) \in S_d \times S_e$ for every $x$. Apply
   $\mathrm{Set.Finite.subset}$ to $(\mathrm{Set.Finite.prod}\,hSd\,hSe)$. (Automation hint:
   \texttt{exact (hsim.2 d).prod (hsim.2 e) |>.subset (fun \_ $\langle$x, hx$\rangle$ =>
   $\langle\langle$x, hx.1$\rangle$, $\langle$x, hx.2$\rangle\rangle$)}, after \texttt{obtain
   $\langle$R, \_, \_, f, hf\_inj, hf\_fin$\rangle$ := hsim}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simpleTwoElts_joint_image_finite {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax)
    {R : Type*} [CommRing R] [IsDomain R] (f : ∀ x, Ax x →+* R)
    (hf_fin : ∀ a : A, Set.Finite (Set.range fun x => f x (t.incl a x)))
    (d e : A) :
    Set.Finite (Set.range fun x : X => (f x (t.incl d x), f x (t.incl e x))) := by
                                                                                  refine ((hf_fin d).prod (hf_fin e)).subset ?_
                                                                                  rintro _ ⟨x, rfl⟩
                                                                                  exact ⟨⟨x, rfl⟩, ⟨x, rfl⟩⟩


end

section
/- Natural language: Let $(X, \{A_x\}, A)$ be a simple spring with witness $(R, f_x)$, and $d, e \in
   A$. There exists a finite set $Y \subseteq X$ such that: (i) for every $x \in X$ with $d(x) \neq
   0$ or $e(x) \neq 0$, there is $y \in Y$ with $f_x(d(x)) = f_y(d(y))$ and $f_x(e(x)) = f_y(e(y))$
   ; (ii) for every $y \in Y$, $d(y) \neq 0$ or $e(y) \neq 0$ ; (iii) $Y \subseteq d(d) \cup d(e)$
   (the set of $x$ where $d$ or $e$ is nonzero).
   By \autoref{aux:simpleTwoElts_joint_image_finite} the set $J := \{(f_x(d(x)), f_x(e(x))) \mid x
   \in X\}$ is finite. Restrict to the subset $J^* := J \setminus \{(0,0)\}$ — still finite. For
   each pair $p \in J^*$, by definition there exists $x_p \in X$ with $(f_{x_p}(d(x_p)),
   f_{x_p}(e(x_p))) = p$ (use $\mathrm{Classical.choose}$ on the existential definition of $J$).
   Since $p \neq (0,0)$ and each $f_x$ is injective with $f_x(0) = 0$, at least one of $d(x_p),
   e(x_p)$ is nonzero, establishing (ii) and (iii). Let $Y := \{x_p \mid p \in J^*\}$; finiteness of
   $J^*$ gives finiteness of $Y$. For (i): given $x$ with $d(x) \neq 0$ or $e(x) \neq 0$, set $p :=
   (f_x(d(x)), f_x(e(x))) \in J^*$ (nonzero by injectivity of $f_x$), and take $y := x_p \in Y$.
   (Automation hint: \texttt{classical; obtain $\langle$R, \_, \_, f, hf\_inj, \_$\rangle$ := hsim;
   let J := ...; refine $\langle$(J.toFinset \textbackslash$\{$(0,0)$\}$).image (Classical.choose
   $\circ$ ...), ?\_, ?\_, ?\_$\rangle$; ...}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simpleTwoElts_choose_representatives {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax)
    {R : Type*} [CommRing R] [IsDomain R] (f : ∀ x, Ax x →+* R)
    (hf_inj : ∀ x, Function.Injective (f x))
    (hf_fin : ∀ a : A, Set.Finite (Set.range fun x => f x (t.incl a x)))
    (d e : A) :
    ∃ Y : Set X, Y.Finite ∧
      (∀ x : X, t.incl d x ≠ 0 ∨ t.incl e x ≠ 0 →
        ∃ y ∈ Y, f x (t.incl d x) = f y (t.incl d y) ∧
                 f x (t.incl e x) = f y (t.incl e y)) ∧
      (∀ y ∈ Y, t.incl d y ≠ 0 ∨ t.incl e y ≠ 0) ∧
      Y ⊆ {x | t.incl d x ≠ 0} ∪ {x | t.incl e x ≠ 0} := by
                                                           classical
                                                           set g : X → R × R := fun x => (f x (t.incl d x), f x (t.incl e x)) with hg
                                                           have hJ : (Set.range g).Finite :=
                                                             simpleTwoElts_joint_image_finite t f hf_fin d e
                                                           let S : Set (R × R) := {p ∈ Set.range g | p ≠ (0, 0)}
                                                           have hSfin : S.Finite := hJ.subset (fun _ h => h.1)
                                                           haveI : Finite S := hSfin
                                                           let φ : S → X := fun p => Classical.choose p.2.1
                                                           have hφ : ∀ p : S, g (φ p) = p.val := fun p => Classical.choose_spec p.2.1
                                                           have hYne : ∀ y ∈ Set.range φ, t.incl d y ≠ 0 ∨ t.incl e y ≠ 0 := by
                                                             rintro y ⟨p, rfl⟩
                                                             have hg_eq : g (φ p) = p.val := hφ p
                                                             have hne : p.val ≠ (0, 0) := p.2.2
                                                             by_contra hc
                                                             push_neg at hc
                                                             obtain ⟨hd, he⟩ := hc
                                                             apply hne
                                                             rw [← hg_eq]
                                                             simp [g, hd, he]
                                                           refine ⟨Set.range φ, Set.finite_range _, ?_, hYne, ?_⟩
                                                           · intro x hx
                                                             have hne : g x ≠ (0, 0) := by
                                                               intro h
                                                               have h1 : f x (t.incl d x) = 0 := by
                                                                 simpa [g, Prod.ext_iff] using congrArg Prod.fst h
                                                               have h2 : f x (t.incl e x) = 0 := by
                                                                 simpa [g, Prod.ext_iff] using congrArg Prod.snd h
                                                               have hd : t.incl d x = 0 :=
                                                                 hf_inj x (by simpa using h1.trans (map_zero (f x)).symm)
                                                               have he : t.incl e x = 0 :=
                                                                 hf_inj x (by simpa using h2.trans (map_zero (f x)).symm)
                                                               exact hx.elim (fun h => h hd) (fun h => h he)
                                                             have hpS : g x ∈ S := ⟨⟨x, rfl⟩, hne⟩
                                                             have hgeq := hφ ⟨g x, hpS⟩
                                                             refine ⟨φ ⟨g x, hpS⟩, ⟨⟨g x, hpS⟩, rfl⟩, ?_, ?_⟩
                                                             · have := congrArg Prod.fst hgeq
                                                               simpa [g] using this.symm
                                                             · have := congrArg Prod.snd hgeq
                                                               simpa [g] using this.symm
                                                           · intro y hy
                                                             rcases hYne y hy with hd | he
                                                             · exact Or.inl hd
                                                             · exact Or.inr he


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,Ax$ and any $x \in X$,
   the ideal
   $\mathrm{RingHom.ker}\,((\mathrm{Pi.evalRingHom}\,Ax\,x).\mathrm{comp}\,t.\mathrm{incl})
   \subseteq A$ is prime.
   The codomain $A_x$ is an integral domain by hypothesis $[\forall x, \mathrm{IsDomain}\,(A_x)]$.
   Apply Mathlib's $\mathrm{RingHom.ker\_isPrime}$ to the composition
   $(\mathrm{Pi.evalRingHom}\,Ax\,x).\mathrm{comp}\,t.\mathrm{incl} : A \to A_x$. (Automation hint:
   \texttt{exact RingHom.ker\_isPrime \_}.) This matches
   \texttt{springConditions\_kernelIdeal\_isPrime} in spirit but avoids any
   $[\mathrm{IsReduced}\,A]$ dependency.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simpleTwoElts_eval_kernel_prime {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (x : X) :
    (RingHom.ker ((Pi.evalRingHom Ax x).comp t.incl)).IsPrime := by exact RingHom.ker_isPrime _


end

section
/- Natural language: Let $t : \mathrm{SpringTriple}\,X\,A\,Ax$, $d, e \in A$, $h :
   \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z} \to A$ the ring hom from
   \autoref{aux:MvPolynomial_aeval} with $h(X_0) = d$, $h(X_1) = e$. For every $y \in X$, the comap
   $\mathrm{Ideal.comap}\,h\,(\mathrm{RingHom.ker}\,((\mathrm{Pi.evalRingHom}\,Ax\,y).\mathrm{comp}\,t.\mathrm{incl}))$
   is a prime ideal of $\mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z}$.
   By \autoref{aux:simpleTwoElts_eval_kernel_prime}, the kernel ideal is prime. The comap of a prime
   ideal under any ring homomorphism is prime: Mathlib's $\mathrm{Ideal.IsPrime.comap}$ (or
   $\mathrm{Ideal.comap\_isPrime}$). Apply it to $h$. (Automation hint: \texttt{exact
   (simpleTwoElts\_eval\_kernel\_prime t y).comap h}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simpleTwoElts_ker_comap_under_h_prime {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (d e : A)
    (h : MvPolynomial (Fin 2) ℤ →+* A)
    (_hX0 : h (MvPolynomial.X 0) = d) (_hX1 : h (MvPolynomial.X 1) = e)
    (y : X) :
    (Ideal.comap h (RingHom.ker ((Pi.evalRingHom Ax y).comp t.incl))).IsPrime :=   (simpleTwoElts_eval_kernel_prime t y).comap h


end

section
/- Natural language: Let $t : \mathrm{SpringTriple}\,X\,A\,Ax$, $d, e \in A$, $h :
   \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z} \to A$ with $h(X_0) = d$, $h(X_1) = e$, and
   $y \in X$ a point where $d(y) \neq 0$ or $e(y) \neq 0$ (i.e.\ $t.\mathrm{incl}\,d\,y \neq 0$ or
   $t.\mathrm{incl}\,e\,y \neq 0$). Then $\mathrm{Ideal.span}\,\{X_0, X_1\} \not\subseteq
   \mathrm{Ideal.comap}\,h\,(\mathrm{RingHom.ker}\,((\mathrm{Pi.evalRingHom}\,Ax\,y).\mathrm{comp}\,t.\mathrm{incl}))$.
   Write $K_y := \mathrm{RingHom.ker}\,(\mathrm{eval}_y \circ t.\mathrm{incl})$. Membership in
   $\mathrm{Ideal.comap}\,h\,K_y$ for $z \in \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z}$
   unfolds to $t.\mathrm{incl}\,(h(z))\,y = 0$. We have $h(X_0) = d$ and $h(X_1) = e$. By hypothesis
   at least one of $t.\mathrm{incl}\,d\,y, t.\mathrm{incl}\,e\,y$ is nonzero, so at least one of
   $X_0, X_1$ is NOT in $\mathrm{Ideal.comap}\,h\,K_y$. Since both generators of
   $\mathrm{Ideal.span}\,\{X_0, X_1\}$ would have to lie in the comap for
   $\mathrm{Ideal.span}\,\{X_0, X_1\} \subseteq \mathrm{Ideal.comap}\,h\,K_y$ (by
   $\mathrm{Ideal.span\_le}$), the containment fails. (Automation hint: \texttt{rcases hy with hd |
   he; \{ intro hsub; apply hd; have := hsub (Ideal.subset\_span (by simp : X 0 $\in$ \_)); simpa
   [Ideal.mem\_comap, RingHom.mem\_ker, hX0\_d] using this \}; ...}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simpleTwoElts_span_X0_X1_not_in_comap {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (d e : A)
    (h : MvPolynomial (Fin 2) ℤ →+* A)
    (_hX0 : h (MvPolynomial.X 0) = d) (_hX1 : h (MvPolynomial.X 1) = e)
    (y : X) (hy : t.incl d y ≠ 0 ∨ t.incl e y ≠ 0) :
    ¬ (Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
        Set (MvPolynomial (Fin 2) ℤ))) ≤
      Ideal.comap h (RingHom.ker ((Pi.evalRingHom Ax y).comp t.incl)) := by
                                                                           intro hsub
                                                                           have h0mem : (MvPolynomial.X 0 : MvPolynomial (Fin 2) ℤ) ∈
                                                                               Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
                                                                                 Set (MvPolynomial (Fin 2) ℤ)) :=
                                                                             Ideal.subset_span (by simp)
                                                                           have h1mem : (MvPolynomial.X 1 : MvPolynomial (Fin 2) ℤ) ∈
                                                                               Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
                                                                                 Set (MvPolynomial (Fin 2) ℤ)) :=
                                                                             Ideal.subset_span (by simp)
                                                                           rcases hy with hd | he
                                                                           · apply hd
                                                                             have hmem := hsub h0mem
                                                                             rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, _hX0] at hmem
                                                                             exact hmem
                                                                           · apply he
                                                                             have hmem := hsub h1mem
                                                                             rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply, _hX1] at hmem
                                                                             exact hmem


end

section
/- Natural language: Let $(t, hsim)$ be a simple spring with witness $(R, f_x)$ and let $h :
   \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z} \to A$ be a ring hom into $A$. For every $z
   \in \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z}$ and $x \in X$:
   $t.\mathrm{incl}\,(h(z))\,x = 0$ iff $f_x(t.\mathrm{incl}\,(h(z))\,x) = 0$. Consequently, if $x,
   y \in X$ satisfy $f_x(t.\mathrm{incl}\,d\,x) = f_y(t.\mathrm{incl}\,d\,y)$ and
   $f_x(t.\mathrm{incl}\,e\,x) = f_y(t.\mathrm{incl}\,e\,y)$ (with $h(X_0) = d$, $h(X_1) = e$), then
   $t.\mathrm{incl}\,(h(z))\,x = 0$ iff $t.\mathrm{incl}\,(h(z))\,y = 0$.
   \textbf{First clause.} $f_x$ is a ring hom (so $f_x(0) = 0$) and injective by $hsim$, giving the
   iff. \textbf{Second clause.} Compute $f_x(t.\mathrm{incl}\,(h(z))\,x)$ using the universal
   property of $\mathrm{MvPolynomial}$ (\autoref{aux:MvPolynomial_aeval}): $h(z)$ is a
   $\mathbb{Z}$-polynomial expression in $d, e$, hence $t.\mathrm{incl}\,(h(z))\,x$ is the same
   polynomial expression in $t.\mathrm{incl}\,d\,x, t.\mathrm{incl}\,e\,x$ (since $t.\mathrm{incl}$
   and evaluation at $x$ are both ring homs). Applying $f_x$ — also a ring hom — gives the
   polynomial in $f_x(t.\mathrm{incl}\,d\,x), f_x(t.\mathrm{incl}\,e\,x)$. By the matching
   hypothesis, this equals the polynomial in $f_y(t.\mathrm{incl}\,d\,y), f_y(t.\mathrm{incl}\,e\,y)
   = f_y(t.\mathrm{incl}\,(h(z))\,y)$. So $f_x(t.\mathrm{incl}\,(h(z))\,x) =
   f_y(t.\mathrm{incl}\,(h(z))\,y)$. Combined with the first clause for both $x$ and $y$, the iff
   follows. (Automation hint: induct on $z$ via $\mathrm{MvPolynomial.induction\_on}$, with base
   case $\mathrm{C}$-coefficients (constants, vanish identically) and the $X_i$-multiplication case
   using $h(X_0) = d, h(X_1) = e$; the ring-hom commutation is \texttt{map\_add}, \texttt{map\_mul},
   \texttt{map\_intCast}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simpleTwoElts_eval_via_R_injectivity {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax)
    {R : Type*} [CommRing R] [IsDomain R] (f : ∀ x, Ax x →+* R)
    (hf_inj : ∀ x, Function.Injective (f x))
    (d e : A) (h : MvPolynomial (Fin 2) ℤ →+* A)
    (_hX0 : h (MvPolynomial.X 0) = d) (_hX1 : h (MvPolynomial.X 1) = e) :
    (∀ (z : MvPolynomial (Fin 2) ℤ) (x : X),
        t.incl (h z) x = 0 ↔ f x (t.incl (h z) x) = 0) ∧
    (∀ (x y : X),
        f x (t.incl d x) = f y (t.incl d y) →
        f x (t.incl e x) = f y (t.incl e y) →
        ∀ z : MvPolynomial (Fin 2) ℤ,
          t.incl (h z) x = 0 ↔ t.incl (h z) y = 0) := by
                                                        refine ⟨fun z x => ?_, fun x y hd he z => ?_⟩
                                                        · refine ⟨fun hzx => by rw [hzx, map_zero], fun hfzx => hf_inj x ?_⟩
                                                          rw [hfzx, map_zero]
                                                        · -- Build two ring homs MvPolynomial (Fin 2) ℤ →+* R that agree on X 0 and X 1.
                                                          let φx : MvPolynomial (Fin 2) ℤ →+* R :=
                                                            ((f x).comp ((Pi.evalRingHom Ax x).comp t.incl)).comp h
                                                          let φy : MvPolynomial (Fin 2) ℤ →+* R :=
                                                            ((f y).comp ((Pi.evalRingHom Ax y).comp t.incl)).comp h
                                                          have hxy : φx = φy := by
                                                            apply MvPolynomial.ringHom_ext
                                                            · intro r
                                                              exact RingHom.congr_fun
                                                                (RingHom.ext_int (φx.comp MvPolynomial.C) (φy.comp MvPolynomial.C)) r
                                                            · intro i
                                                              fin_cases i
                                                              · show f x (t.incl (h (MvPolynomial.X 0)) x) = f y (t.incl (h (MvPolynomial.X 0)) y)
                                                                rw [_hX0]; exact hd
                                                              · show f x (t.incl (h (MvPolynomial.X 1)) x) = f y (t.incl (h (MvPolynomial.X 1)) y)
                                                                rw [_hX1]; exact he
                                                          have key : f x (t.incl (h z) x) = f y (t.incl (h z) y) := RingHom.congr_fun hxy z
                                                          constructor
                                                          · intro hzx
                                                            have : f y (t.incl (h z) y) = 0 := by rw [← key, hzx, map_zero]
                                                            exact hf_inj y (by rw [this, map_zero])
                                                          · intro hzy
                                                            have : f x (t.incl (h z) x) = 0 := by rw [key, hzy, map_zero]
                                                            exact hf_inj x (by rw [this, map_zero])


end

section
/- Natural language: Let $t : \mathrm{SpringTriple}\,X\,A\,Ax$, $d, e \in A$, $h :
   \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z} \to A$ with $h(X_0) = d$, $h(X_1) = e$. If
   $z \in \mathrm{Ideal.span}\,\{X_0, X_1\}$, then for any $x \in X$ with $t.\mathrm{incl}\,d\,x =
   0$ and $t.\mathrm{incl}\,e\,x = 0$, also $t.\mathrm{incl}\,(h(z))\,x = 0$. Conversely (separate
   clause, used in the final assembly), the zero locus characterization holds: $\{x \mid
   t.\mathrm{incl}\,(h(z))\,x = 0\} \supseteq \{x \mid t.\mathrm{incl}\,d\,x = 0\} \cap \{x \mid
   t.\mathrm{incl}\,e\,x = 0\}$ unconditionally on $z \in \mathrm{Ideal.span}\,\{X_0, X_1\}$.
   By $\mathrm{Ideal.span\_le}$ (or $\mathrm{Ideal.mem\_span\_pair}$), $z \in
   \mathrm{Ideal.span}\,\{X_0, X_1\}$ means $z = p \cdot X_0 + q \cdot X_1$ for some $p, q \in
   \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z}$. Apply the ring hom $h$: $h(z) = h(p) \cdot
   d + h(q) \cdot e$. Apply $t.\mathrm{incl}$ and evaluate at $x$ (both ring homs):
   $t.\mathrm{incl}\,(h(z))\,x = t.\mathrm{incl}\,(h(p))\,x \cdot t.\mathrm{incl}\,d\,x +
   t.\mathrm{incl}\,(h(q))\,x \cdot t.\mathrm{incl}\,e\,x$. If both $t.\mathrm{incl}\,d\,x = 0$ and
   $t.\mathrm{incl}\,e\,x = 0$, this is $0 + 0 = 0$. (Automation hint: \texttt{obtain $\langle$p, q,
   rfl$\rangle$ := Ideal.mem\_span\_pair.mp hz; intro x $\langle$hdx, hex$\rangle$; simp [map\_add,
   map\_mul, hdx, hex]}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simpleTwoElts_zero_iff_pair_zero {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (d e : A)
    (h : MvPolynomial (Fin 2) ℤ →+* A)
    (_hX0 : h (MvPolynomial.X 0) = d) (_hX1 : h (MvPolynomial.X 1) = e)
    {z : MvPolynomial (Fin 2) ℤ}
    (_hz : z ∈ Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} :
              Set (MvPolynomial (Fin 2) ℤ))) :
    (∀ x : X, t.incl d x = 0 → t.incl e x = 0 → t.incl (h z) x = 0) ∧
      ({x : X | t.incl d x = 0} ∩ {x : X | t.incl e x = 0} ⊆
        {x : X | t.incl (h z) x = 0}) := by
                                           obtain ⟨p, q, rfl⟩ := Ideal.mem_span_pair.mp _hz
                                           refine ⟨?_, ?_⟩
                                           · intro x hdx hex
                                             simp [map_add, map_mul, _hX0, _hX1, hdx, hex]
                                           · intro x hx
                                             obtain ⟨hdx, hex⟩ := hx
                                             simp only [Set.mem_setOf_eq] at hdx hex
                                             simp [map_add, map_mul, _hX0, _hX1, hdx, hex]


end

section
/- Natural language: Let $(X, \{A_x\}, A)$ be a simple spring and $d, e \in A$. There exists $c \in
   A$ belonging to the ideal $\langle d, e \rangle$ of $A$ such that $z(c) = z(d) \cap z(e)$.
   Note: no $[\mathrm{IsReduced}\,A]$ hypothesis is available, so we work directly with kernel
   ideals $\mathrm{RingHom.ker}\,((\mathrm{Pi.evalRingHom}\,Ax\,y).\mathrm{comp}\,t.\mathrm{incl})$
   — never with $\Phi(y).\mathrm{asIdeal}$. Primality of these kernels follows from $A_y$ being a
   domain (\autoref{aux:simpleTwoElts_eval_kernel_prime}), no reducedness needed.

   \textbf{Setup.} By \autoref{aux:MvPolynomial_aeval}, let $h :
   \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z} \to A$ be the unique ring hom with $h(X_0) =
   d$ and $h(X_1) = e$. Let $I := \mathrm{Ideal.span}\,\{X_0, X_1\} \subseteq
   \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z}$. For each $y \in X$ write $K_y :=
   \mathrm{RingHom.ker}\,((\mathrm{Pi.evalRingHom}\,Ax\,y).\mathrm{comp}\,t.\mathrm{incl}) \subseteq
   A$ and $J_y := \mathrm{Ideal.comap}\,h\,K_y \subseteq
   \mathrm{MvPolynomial}\,(\mathrm{Fin}\,2)\,\mathbb{Z}$.

   \textbf{Step 1 (finite test set $Y$).} By \autoref{aux:simpleTwoElts_choose_representatives}
   applied to $t, hsim, d, e$, choose a finite $Y \subseteq X$ such that every $x$ with $d(x) \neq 0
   \lor e(x) \neq 0$ is matched in $f$-image by some $y \in Y$, and every $y \in Y$ itself has $d(y)
   \neq 0 \lor e(y) \neq 0$.

   \textbf{Step 2 (primes and avoidance setup).} For each $y \in Y$: by
   \autoref{aux:simpleTwoElts_ker_comap_under_h_prime}, $J_y$ is prime; by
   \autoref{aux:simpleTwoElts_span_X0_X1_not_in_comap} (applicable because $y \in Y$ ensures $d(y)
   \neq 0$ or $e(y) \neq 0$), $I \not\subseteq J_y$.

   \textbf{Step 3 (prime avoidance).} Apply \autoref{aux:Ideal_subset_union_prime} (Mathlib's
   $\mathrm{Ideal.subset\_union\_prime}$) with the finite family $\{J_y\}_{y \in Y}$ — all prime by
   Step 2 — and ambient ideal $I$. By the contrapositive: since $I \not\subseteq J_y$ for every $y
   \in Y$, the conclusion ``$\exists y \in Y,\ I \subseteq J_y$'' fails, hence the premise ``$I
   \subseteq \bigcup_{y \in Y} J_y$'' must also fail. Therefore there exists $z \in I$ with $z
   \notin J_y$ for every $y \in Y$ — equivalently, $t.\mathrm{incl}\,(h(z))\,y \neq 0$ for every $y
   \in Y$.

   \textbf{Step 4 (transport nonvanishing from $Y$ to all of $d(d) \cup d(e)$).} Set $c := h(z) \in
   A$. Take any $x \in X$ with $d(x) \neq 0 \lor e(x) \neq 0$. By the matching property of $Y$ from
   Step 1, pick $y \in Y$ with $f_x(d(x)) = f_y(d(y))$ and $f_x(e(x)) = f_y(e(y))$. By
   \autoref{aux:simpleTwoElts_eval_via_R_injectivity} applied to $z$, $x$, $y$ and these matching
   equalities: $t.\mathrm{incl}\,c\,x = 0 \iff t.\mathrm{incl}\,c\,y = 0$. Step 3 gives
   $t.\mathrm{incl}\,c\,y \neq 0$, so $t.\mathrm{incl}\,c\,x \neq 0$.

   \textbf{Step 5 (vanishing on $z(d) \cap z(e)$).} By
   \autoref{aux:simpleTwoElts_zero_iff_pair_zero}: since $z \in I = \mathrm{Ideal.span}\,\{X_0,
   X_1\}$, for every $x$ with $t.\mathrm{incl}\,d\,x = 0$ AND $t.\mathrm{incl}\,e\,x = 0$, also
   $t.\mathrm{incl}\,c\,x = 0$.

   \textbf{Step 6 (membership in $\langle d, e\rangle$).} $z \in \mathrm{Ideal.span}\,\{X_0, X_1\}$
   and $h$ is a ring hom with $h(X_0) = d, h(X_1) = e$, so $c = h(z) \in \mathrm{Ideal.span}\,\{d,
   e\}$ (cf.\ $\mathrm{Ideal.mem\_span\_pair}$, or $\mathrm{Ideal.span\_image\_le}$ applied to $h$).

   \textbf{Step 7 (assemble zero-locus equality).} Combine Steps 4 and 5: $\{x \mid
   t.\mathrm{incl}\,c\,x = 0\}$ equals $\{x \mid t.\mathrm{incl}\,d\,x = 0\} \cap \{x \mid
   t.\mathrm{incl}\,e\,x = 0\}$. The $\supseteq$ direction is Step 5. The $\subseteq$ direction: if
   $t.\mathrm{incl}\,c\,x = 0$ but $d(x) \neq 0 \lor e(x) \neq 0$, Step 4 produces
   $t.\mathrm{incl}\,c\,x \neq 0$ — contradiction. So $t.\mathrm{incl}\,c\,x = 0 \Rightarrow d(x) =
   0 \land e(x) = 0$.

   Return $c$ with the conjunction (membership in $\langle d, e\rangle$ from Step 6, zero-locus
   equality from Step 7).

   (Automation hint: structure the proof as seven named \texttt{have} blocks, one per step. Step 3's
   prime-avoidance call: \texttt{rcases Ideal.subset\_union\_prime ... (fun y hy =>
   simpleTwoElts\_ker\_comap\_under\_h\_prime t d e h hX0 hX1 y) ...}; the contrapositive
   contradicts the per-$y$ non-inclusion. Step 4's transport: use
   \texttt{simpleTwoElts\_eval\_via\_R\_injectivity}. Steps 5-7: \texttt{Set.ext},
   \texttt{Ideal.mem\_span\_pair}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simple_two_elements_zOfA_combination {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (hsim : Simple t) (d e : A) :
    ∃ c : A, c ∈ Ideal.span ({d, e} : Set A) ∧
      {x | t.incl c x = 0} = {x | t.incl d x = 0} ∩ {x | t.incl e x = 0} := by
                                                                              classical
                                                                              obtain ⟨R, _, _, f, hf_inj, hf_fin⟩ := hsim
                                                                              obtain ⟨h, ⟨hX0, hX1⟩, _⟩ := MvPolynomial_aeval (A := A) d e
                                                                              obtain ⟨Y, hY_fin, hY_match, hY_nz, _⟩ :=
                                                                                simpleTwoElts_choose_representatives t f hf_inj hf_fin d e
                                                                              obtain ⟨_, hev2⟩ :=
                                                                                simpleTwoElts_eval_via_R_injectivity t f hf_inj d e h hX0 hX1
                                                                              set YF : Finset X := hY_fin.toFinset with hYF_def
                                                                              have hYF_mem : ∀ y, y ∈ YF ↔ y ∈ Y := fun y => by
                                                                                simp [YF, Set.Finite.mem_toFinset]
                                                                              set I : Ideal (MvPolynomial (Fin 2) ℤ) :=
                                                                                Ideal.span ({MvPolynomial.X 0, MvPolynomial.X 1} : Set _) with hI_def
                                                                              set J : X → Ideal (MvPolynomial (Fin 2) ℤ) :=
                                                                                fun y => Ideal.comap h (RingHom.ker ((Pi.evalRingHom Ax y).comp t.incl)) with hJ_def
                                                                              by_cases hYne : YF.Nonempty
                                                                              · obtain ⟨y0, hy0⟩ := hYne
                                                                                have h_not_sub : ¬ ((I : Set (MvPolynomial (Fin 2) ℤ)) ⊆
                                                                                      ⋃ y ∈ (YF : Set X), (J y : Set _)) := by
                                                                                  intro hsub
                                                                                  obtain ⟨y, hy_mem, hy_le⟩ :=
                                                                                    Ideal_subset_union_prime (R := MvPolynomial (Fin 2) ℤ) (s := YF) (f := J)
                                                                                      y0 y0 (fun i _ _ _ =>
                                                                                        simpleTwoElts_ker_comap_under_h_prime t d e h hX0 hX1 i) hsub
                                                                                  have hy_inY : y ∈ Y := (hYF_mem y).mp hy_mem
                                                                                  exact simpleTwoElts_span_X0_X1_not_in_comap t d e h hX0 hX1 y
                                                                                    (hY_nz y hy_inY) hy_le
                                                                                have h_exists : ∃ z ∈ I, ∀ y ∈ YF, z ∉ J y := by
                                                                                  by_contra hcon
                                                                                  push_neg at hcon
                                                                                  apply h_not_sub
                                                                                  intro z hz
                                                                                  obtain ⟨y, hy_mem, hz_in⟩ := hcon z hz
                                                                                  refine Set.mem_iUnion.mpr ⟨y, ?_⟩
                                                                                  exact Set.mem_iUnion.mpr ⟨by simpa using hy_mem, hz_in⟩
                                                                                obtain ⟨z, hz_in_I, hz_not_in⟩ := h_exists
                                                                                refine ⟨h z, ?_, ?_⟩
                                                                                · have hsubmap : I.map h ≤ Ideal.span ({d, e} : Set A) := by
                                                                                    rw [hI_def, Ideal.map_span]
                                                                                    apply Ideal.span_le.mpr
                                                                                    rintro a ⟨w, hw, rfl⟩
                                                                                    rcases hw with rfl | rfl
                                                                                    · rw [hX0]; exact Ideal.subset_span (Set.mem_insert _ _)
                                                                                    · rw [hX1]; exact Ideal.subset_span (Set.mem_insert_of_mem _ rfl)
                                                                                  exact hsubmap (Ideal.mem_map_of_mem h hz_in_I)
                                                                                · ext x
                                                                                  simp only [Set.mem_setOf_eq, Set.mem_inter_iff]
                                                                                  constructor
                                                                                  · intro hx
                                                                                    by_contra hcon
                                                                                    push_neg at hcon
                                                                                    have hxnz : t.incl d x ≠ 0 ∨ t.incl e x ≠ 0 := by
                                                                                      by_contra hboth
                                                                                      push_neg at hboth
                                                                                      exact hcon hboth.1 hboth.2
                                                                                    obtain ⟨y, hyY, hfd, hfe⟩ := hY_match x hxnz
                                                                                    have hyYF : y ∈ YF := (hYF_mem y).mpr hyY
                                                                                    have hz_at_y : t.incl (h z) y ≠ 0 := by
                                                                                      intro hzy
                                                                                      apply hz_not_in y hyYF
                                                                                      show z ∈ Ideal.comap h _
                                                                                      rw [Ideal.mem_comap, RingHom.mem_ker, RingHom.comp_apply,
                                                                                          Pi.evalRingHom_apply]
                                                                                      exact hzy
                                                                                    exact hz_at_y ((hev2 x y hfd hfe z).mp hx)
                                                                                  · rintro ⟨hd0, he0⟩
                                                                                    exact (simpleTwoElts_zero_iff_pair_zero t d e h hX0 hX1 hz_in_I).1 x hd0 he0
                                                                              · rw [Finset.not_nonempty_iff_eq_empty] at hYne
                                                                                have hYempty : ∀ y, y ∉ Y := by
                                                                                  intro y hy
                                                                                  have hin : y ∈ YF := (hYF_mem y).mpr hy
                                                                                  rw [hYne] at hin
                                                                                  simp at hin
                                                                                refine ⟨0, Submodule.zero_mem _, ?_⟩
                                                                                ext x
                                                                                simp only [Set.mem_setOf_eq, Set.mem_inter_iff, map_zero, Pi.zero_apply]
                                                                                refine ⟨fun _ => ⟨?_, ?_⟩, fun _ => trivial⟩
                                                                                · by_contra hd
                                                                                  obtain ⟨y, hyY, _, _⟩ := hY_match x (Or.inl hd)
                                                                                  exact hYempty y hyY
                                                                                · by_contra he
                                                                                  obtain ⟨y, hyY, _, _⟩ := hY_match x (Or.inr he)
                                                                                  exact hYempty y hyY


end

section
/- Natural language: Let $(X, \{A_x\}, A)$ be a simple spring. For any nonempty finite subset $B
   \subseteq A$, there exists $c \in A$ belonging to the ideal $\langle B \rangle$ of $A$ such that
   $z(c) = \bigcap_{b \in B} z(b)$.
   Induction on $|B|$. \textbf{Base case} $|B| = 1$: $B = \{b\}$, take $c := b$; trivially $z(b) =
   \bigcap_{b' \in B} z(b')$ and $b \in \langle b \rangle$. \textbf{Inductive step}: $|B| = n+1$.
   Pick $d \in B$; by IH on $B \setminus \{d\}$ obtain $e \in \langle B \setminus \{d\} \rangle$
   with $z(e) = \bigcap_{b \in B \setminus \{d\}} z(b)$. Apply
   \autoref{aux:simple_two_elements_zOfA_combination} to $d, e$ to obtain $c \in \langle d, e
   \rangle$ with $z(c) = z(d) \cap z(e) = \bigcap_{b \in B} z(b)$. Since $e \in \langle B \setminus
   \{d\}\rangle$, $\langle d, e \rangle \subseteq \langle B \rangle$, so $c \in \langle B \rangle$.
   (Automation hint: \texttt{Finset.induction\_on}; use \texttt{Ideal.span\_mono} for the
   containment.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma simple_finite_intersection_zOfA_in_ideal {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (hsim : Simple t)
    (B : Finset A) (hB : B.Nonempty) :
    ∃ c : A, c ∈ Ideal.span (B : Set A) ∧
      {x | t.incl c x = 0} = ⋂ b ∈ B, {x | t.incl b x = 0} := by
                                                                induction hB using Finset.Nonempty.cons_induction with
                                                                | singleton b =>
                                                                  refine ⟨b, ?_, ?_⟩
                                                                  · exact Ideal.subset_span (by simp)
                                                                  · ext x; simp
                                                                | cons d s hd hs ih =>
                                                                  obtain ⟨e, he_mem, he_eq⟩ := ih
                                                                  obtain ⟨c, hc_mem, hc_eq⟩ :=
                                                                    simple_two_elements_zOfA_combination t hsim d e
                                                                  refine ⟨c, ?_, ?_⟩
                                                                  · have hsub : Ideal.span ({d, e} : Set A) ≤
                                                                        Ideal.span ((s.cons d hd : Finset A) : Set A) := by
                                                                      rw [Ideal.span_le]
                                                                      intro y hy
                                                                      rcases hy with rfl | rfl
                                                                      · exact Ideal.subset_span (by simp [Finset.coe_cons])
                                                                      · have hsubsp : Ideal.span (s : Set A) ≤
                                                                            Ideal.span ((s.cons d hd : Finset A) : Set A) := by
                                                                          apply Ideal.span_mono
                                                                          intro z hz
                                                                          simp only [Finset.coe_cons, Set.mem_insert_iff]
                                                                          exact Or.inr hz
                                                                        exact hsubsp he_mem
                                                                    exact hsub hc_mem
                                                                  · rw [hc_eq, he_eq]
                                                                    ext x
                                                                    simp only [Set.mem_inter_iff, Set.mem_iInter, Set.mem_setOf_eq,
                                                                      Finset.mem_cons]
                                                                    constructor
                                                                    · rintro ⟨hd0, hs0⟩ b hb
                                                                      rcases hb with rfl | hb
                                                                      · exact hd0
                                                                      · exact hs0 b hb
                                                                    · intro h
                                                                      exact ⟨h d (Or.inl rfl), fun b hb => h b (Or.inr hb)⟩


end

section
/- Natural language: % SOURCE-LABEL: AffineOfSim
   Let $(X, \{A_x\}, A)$ be a simple spring (in the sense of \autoref{def:Simple}) and assume that
   for any $a, b \in A$ such that $z(b) \subseteq z(a)$, $a$ belongs to the radical of the ideal
   generated by $b$ in $A$. Then $(X, \{A_x\}, A)$ is affine (i.e.\ $\Phi : X \to
   \operatorname{Spec}(A)$ is surjective, in the sense of \autoref{def:AffineSpring}).
   We verify the second clause of \autoref{aux:AffineCondition} for $(X, \{A_x\}, A)$: for every $a
   \in A$ and every nonempty finite $B \subseteq A$ with $\bigcap_{b \in B} z(b) \subseteq z(a)$,
   $a$ belongs to the radical of $\langle B \rangle$.

   \textbf{Step 1.} By \autoref{aux:simple_finite_intersection_zOfA_in_ideal} applied to the simple
   spring and the finite set $B$, obtain $c \in \langle B \rangle$ with $z(c) = \bigcap_{b \in B}
   z(b)$.

   \textbf{Step 2.} Since $z(c) = \bigcap_{b \in B} z(b) \subseteq z(a)$, the hypothesis of the
   theorem applied to $(a, c)$ gives $a \in \sqrt{\langle c \rangle}$.

   \textbf{Step 3.} Since $c \in \langle B \rangle$, $\langle c \rangle \subseteq \langle B
   \rangle$, hence $\sqrt{\langle c \rangle} \subseteq \sqrt{\langle B \rangle}$, so $a \in
   \sqrt{\langle B \rangle}$.

   \textbf{Empty-$B$ case.} If $B = \emptyset$, then $\bigcap_{b \in \emptyset} z(b) = X \subseteq
   z(a)$ means $a = 0$ pointwise; in a reduced spring $a = 0$, hence $a \in \sqrt{\langle \emptyset
   \rangle} = \sqrt{(0)} = (0)$.

   By \autoref{aux:AffineCondition}, $(X, \{A_x\}, A)$ is affine. (Automation hint: \texttt{rw
   [\,AffineCondition s]; intro a B hB; by\_cases hBe : B = $\emptyset$; \ldots; obtain
   \ensuremath{\langle} c, hc1, hc2 \ensuremath{\rangle} :=
   simple\_finite\_intersection\_zOfA\_in\_ideal hsimple B hBe; exact Ideal.radical\_mono
   (Ideal.span\_mono \ldots) (hypothesis a c (hc2.trans\_subset hB))}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem AffineOfSim {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)] [IsReduced A]
    (t : SpringTriple X A Ax) (_hsim : Simple t)
    (hrad : ∀ a b : A, (∀ x, t.incl b x = 0 → t.incl a x = 0) →
                       a ∈ (Ideal.span ({b} : Set A)).radical) :
    AffineSpring (SpringOfTriple t) := by
                                         rw [AffineCondition]
                                         -- Translation: (SpringOfTriple t).toFun ⁻¹' zeroLocus {c} = {x | t.incl c x = 0}
                                         have hPre : ∀ c : A,
                                             (SpringOfTriple t).toFun ⁻¹' (PrimeSpectrum.zeroLocus ({c} : Set A)) =
                                               {x | t.incl c x = 0} := by
                                           intro c
                                           ext x
                                           simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus,
                                                      Set.singleton_subset_iff, Set.mem_setOf_eq]
                                           show c ∈ (springConditions_Phi t x).asIdeal ↔ t.incl c x = 0
                                           have hc := springConditions_Phi_carrier t x
                                           constructor
                                           · intro h
                                             have : c ∈ ({a : A | t.incl a x = 0}) := by
                                               rw [← hc]; exact h
                                             exact this
                                           · intro h
                                             have : c ∈ ((springConditions_Phi t x).asIdeal : Set A) := by
                                               rw [hc]; exact h
                                             exact this
                                         intro a B hB
                                         by_cases hBe : B = ∅
                                         · subst hBe
                                           -- Empty case: hB says univ ⊆ ⇑Phi ⁻¹' zeroLocus {a}, so t.incl a vanishes pointwise.
                                           have ha0 : ∀ x, t.incl a x = 0 := by
                                             intro x
                                             have hmem : x ∈ ⋂ b ∈ (((∅ : Finset A) : Set A)),
                                                 (SpringOfTriple t).toFun ⁻¹' PrimeSpectrum.zeroLocus ({b} : Set A) := by
                                               simp
                                             have hx := hB hmem
                                             rw [hPre a] at hx
                                             exact hx
                                           have h0 : a ∈ (Ideal.span ({0} : Set A)).radical :=
                                             hrad a 0 (fun x _ => ha0 x)
                                           have : Ideal.span ({0} : Set A) = (⊥ : Ideal A) := by
                                             simp [Ideal.span_singleton_eq_bot]
                                           rw [Finset.coe_empty, Ideal.span_empty]
                                           rw [this] at h0
                                           exact h0
                                         · have hBne : B.Nonempty := Finset.nonempty_iff_ne_empty.mpr hBe
                                           obtain ⟨c, hc1, hc2⟩ := simple_finite_intersection_zOfA_in_ideal t _hsim B hBne
                                           -- From hc2: {x | t.incl c x = 0} = ⋂ b ∈ B, {x | t.incl b x = 0}
                                           -- Rewrite this using hPre to match the form in hB.
                                           have hInter :
                                               ({x | t.incl c x = 0} : Set X) =
                                                 ⋂ b ∈ (B : Set A),
                                                   (SpringOfTriple t).toFun ⁻¹' PrimeSpectrum.zeroLocus ({b} : Set A) := by
                                             rw [hc2]
                                             apply Set.iInter_congr
                                             intro b
                                             apply Set.iInter_congr
                                             intro _
                                             rw [hPre b]
                                           have hcsub :
                                               {x | t.incl c x = 0} ⊆
                                                 (SpringOfTriple t).toFun ⁻¹' PrimeSpectrum.zeroLocus ({a} : Set A) := by
                                             rw [hInter]; exact hB
                                           rw [hPre a] at hcsub
                                           have ha_in : a ∈ (Ideal.span ({c} : Set A)).radical :=
                                             hrad a c (fun x hx => hcsub hx)
                                           exact Ideal.radical_mono
                                             (Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hc1)) ha_in


end

section
/- Natural language: For an indexed spring $\mathbf{A}, v$ and $a \in \mathrm{IteratedExtension}\
   iA\ 0$: for every $p \in \sigma(X)$ with $a(p_1) \neq 0$, $v_p(a(p_1)) \leq 1$, with $v_p(a(p_1))
   = 1$ iff $a(p_2) \neq 0$.
   $A^0 = \mathrm{AdjoinSubring}\ iA.\mathrm{toSpring}\ \emptyset$, i.e.\ the image of $A$ under
   $iA.\mathrm{toSpring}.\mathrm{incl}$ (composed with the algebra map). Apply
   $\mathrm{Index}$.axiom2 on the base ring $A$, transported through the algebra map (which is
   injective into the fraction ring).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_axiom2_zero {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    (a : ∀ x, FractionRing (Ax x))
    (ha : a ∈ IteratedExtension iA 0) :
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X), a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation (a p.1) ≤ 1 ∧
      ((iA.index.v p hp).toValuation (a p.1) = 1 ↔ a p.2 ≠ 0) := by
                                                                   have ha0 : a ∈ AdjoinSubring iA.toSpring ∅ := ha
                                                                   let φ : A →+* (∀ x, FractionRing (Ax x)) :=
                                                                     Pi.ringHom fun x =>
                                                                       (algebraMap (Ax x) (FractionRing (Ax x))).comp
                                                                         ((Pi.evalRingHom Ax x).comp iA.toSpring.incl)
                                                                   have hphi_apply : ∀ (a₀ : A) (x : X),
                                                                       φ a₀ x = algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a₀ x) := fun _ _ => rfl
                                                                   have hclos : a ∈ φ.range := by
                                                                     have hsub : (AdjoinSubring iA.toSpring ∅ : Subring _) ≤ φ.range := by
                                                                       apply Subring.closure_le.mpr
                                                                       rw [Set.union_empty]
                                                                       rintro y ⟨a₀, rfl⟩
                                                                       exact ⟨a₀, funext fun x => rfl⟩
                                                                     exact hsub ha0
                                                                   obtain ⟨a₀, ha₀⟩ := hclos
                                                                   intro p hp h_ane
                                                                   have h_eq1 : a p.1 = algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a₀ p.1) := by
                                                                     rw [← hphi_apply, ha₀]
                                                                   have h_eq2 : a p.2 = algebraMap (Ax p.2) (FractionRing (Ax p.2)) (iA.toSpring.incl a₀ p.2) := by
                                                                     rw [← hphi_apply, ha₀]
                                                                   have h_alg_ne : algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a₀ p.1) ≠ 0 := by
                                                                     rw [← h_eq1]; exact h_ane
                                                                   have h_incl_ne : iA.toSpring.incl a₀ p.1 ≠ 0 := by
                                                                     intro h
                                                                     apply h_alg_ne
                                                                     rw [h]; exact map_zero _
                                                                   obtain ⟨hle, hiff⟩ := iA.index.axiom2 p hp a₀ h_incl_ne
                                                                   refine ⟨?_, ?_⟩
                                                                   · rw [h_eq1]; exact hle
                                                                   · rw [h_eq1, h_eq2]
                                                                     rw [hiff]
                                                                     constructor
                                                                     · intro h hzero
                                                                       apply h
                                                                       exact (FaithfulSMul.algebraMap_injective (Ax p.2) (FractionRing (Ax p.2)))
                                                                         (hzero.trans (map_zero _).symm)
                                                                     · intro h hzero
                                                                       apply h
                                                                       rw [hzero]; exact map_zero _


end

section
/- Natural language: Induction step for $\mathrm{iteratedExtension\_axiom2}$, parameterized by a
   per-element v-extension oracle at level $n+1$. Let $iA$ be an indexed spring and fix $n \in
   \mathbb{N}$. Assume the level-$n$ statement (axiom-2 iff holds on
   $\mathrm{IteratedExtension}\,iA\,n$). Additionally assume a per-element v-extension oracle
   $hVext$: for every $a \in \mathrm{IteratedExtension}\,iA\,(n+1)$, there exist types $B$, $Bx$,
   ring/domain instances, a spring triple $tB$, an extension $h_{\mathrm{ext}}$, an injective
   embedding family $embB$, VExtension axioms 2 and 3 for the embedded structure, and a witness $b_0
   \in B$ with $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = a\,x$ for all $x$. Then for every $a \in
   \mathrm{IteratedExtension}\,iA\,(n+1)$, every $(p, hp) \in \mathrm{SigmaSpec}\,X$, and $a\,p_1
   \neq 0$: $(iA.\mathrm{index}.v\,p\,hp).\mathrm{toValuation}\,(a\,p_1) \leq 1$ and that valuation
   equals $1$ iff $a\,p_2 \neq 0$.

   Concretely $hVext$ has the per-element shape $\forall a \in
   \mathrm{IteratedExtension}\,iA\,(n+1), \exists B\,Bx\,\ldots\,embB, (\mathrm{axioms}) \land
   (\exists b_0 : B, \forall x, embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = a\,x)$ — matching the
   conclusion of the revised $\mathrm{aux:iteratedExtension\_vExtension\_struct}$.
   Apply $hVext$ to $a, ha$ and destructure to obtain $\langle B, Bx, \ldots, embB,
   h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3}, b_0, hb_0\rangle$ with
   $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = a\,x$ for all $x$. Then $h_{\mathrm{ax}2}$ applied to
   $b_0$ at $(p, hp)$ — under the hypothesis $a\,p_1 \neq 0$ rewritten via $hb_0$ to
   $embB\,p_1\,(tB.\mathrm{incl}\,b_0\,p_1) \neq 0$ — yields both the valuation-bound and the
   equality-iff-nonvanishing-at-$p_2$ clauses. Rewrite both occurrences of $a\,p_i$ through $hb_0$
   to land on the hypothesis. The induction hypothesis is unused since the per-element oracle
   already absorbs the level-$n$ information through its construction in
   $\mathrm{aux:iteratedExtension\_vExtension\_struct}$. Automation hint: \texttt{obtain $\langle$B,
   Bx, \_, \_, \_, tB, \_, embB, h\_inj, hax2, \_hax3, b0, hb0$\rangle$ := hVext a ha; intro p hp
   ha\_ne; rw [\textendash hb0 p.1] at ha\_ne; rw [\textendash hb0 p.1, \textendash hb0 p.2]; exact
   hax2 p hp b0 ha\_ne}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_axiom2_step.{u, w}
    {X : Type u} {A : Type*} {Ax : X → Type w}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (_ih : ∀ (c : ∀ x, FractionRing (Ax x)), c ∈ IteratedExtension iA n →
      ∀ (p : X × X) (hp : p ∈ SigmaSpec X), c p.1 ≠ 0 →
        (iA.index.v p hp).toValuation (c p.1) ≤ 1 ∧
        ((iA.index.v p hp).toValuation (c p.1) = 1 ↔ c p.2 ≠ 0))
    (hVext : ∀ (a : ∀ x, FractionRing (Ax x)), a ∈ IteratedExtension iA (n + 1) →
      ∃ (B : Type (max u w)) (Bx : X → Type (max u w))
        (_ : CommRing B) (_ : (x : X) → CommRing (Bx x))
        (_ : ∀ x, IsDomain (Bx x))
        (tB : SpringTriple X B Bx) (_h_ext : Extension iA.toSpring tB)
        (embB : ∀ x, Bx x →+* FractionRing (Ax x)),
        (∀ x, Function.Injective (embB x)) ∧
        (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B),
            embB p.1 (tB.incl b p.1) ≠ 0 →
              (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
              ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
                  embB p.2 (tB.incl b p.2) ≠ 0)) ∧
        (∀ b : B, ∃ N : ℕ, 0 < N ∧
            ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
              embB p.1 (tB.incl b p.1) ≠ 0 →
                ((1 : NNRat) / 2) ^ N ≤
                  (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1))) ∧
        (∃ b₀ : B, ∀ x, embB x (tB.incl b₀ x) = a x))
    (a : ∀ x, FractionRing (Ax x))
    (ha : a ∈ IteratedExtension iA (n + 1)) :
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X), a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation (a p.1) ≤ 1 ∧
      ((iA.index.v p hp).toValuation (a p.1) = 1 ↔ a p.2 ≠ 0) := by
                                                                   obtain ⟨B, Bx, _, _, _, tB, _, embB, _h_inj, hax2, _hax3, b0, hb0⟩ := hVext a ha
                                                                   intro p hp ha_ne
                                                                   rw [← hb0 p.1] at ha_ne
                                                                   rw [← hb0 p.1, ← hb0 p.2]
                                                                   exact hax2 p hp b0 ha_ne


end

section
/- Natural language: For an indexed spring $\mathbf{A}, v$ and every $n \in \mathbb{N}$, $a \in
   \mathrm{IteratedExtension}\ iA\ n$: for every $p \in \sigma(X)$ with $a(p_1) \neq 0$,
   $v_p(a(p_1)) \leq 1$ with $v_p(a(p_1)) = 1$ iff $a(p_2) \neq 0$.
   Induction on $n$ with $a$ generalised. Base $n=0$: apply
   $\mathrm{iteratedExtension\_axiom2\_zero}$. Step $n \to n+1$: apply
   $\mathrm{iteratedExtension\_axiom2\_step}$ with induction hypothesis as the level-$n$ assumption
   and with the per-element v-extension oracle $\lambda a'\,ha'.\
   \mathrm{iteratedExtension\_vExtension\_struct}\,iA\,(n+1)\,a'\,ha'$ supplied from
   $\mathrm{aux:iteratedExtension\_vExtension\_struct}$ (in its revised per-element form).
   Automation hint: \texttt{induction n generalizing a with | zero => exact
   iteratedExtension\_axiom2\_zero iA a ha | succ n ih => exact iteratedExtension\_axiom2\_step iA n
   (fun c hc => ih c hc) (fun a' ha' => iteratedExtension\_vExtension\_struct iA (n+1) a' ha') a
   ha}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_axiom2.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (a : ∀ x, FractionRing (Ax x))
    (ha : a ∈ IteratedExtension iA n) :
    ∀ (p : X × X) (hp : p ∈ SigmaSpec X), a p.1 ≠ 0 →
      (iA.index.v p hp).toValuation (a p.1) ≤ 1 ∧
      ((iA.index.v p hp).toValuation (a p.1) = 1 ↔ a p.2 ≠ 0) := by
                                                                   induction n generalizing a with
                                                                   | zero => exact iteratedExtension_axiom2_zero iA a ha
                                                                   | succ n ih =>
                                                                       exact iteratedExtension_axiom2_step iA n
                                                                         (fun c hc => ih c hc)
                                                                         (fun a' ha' => iteratedExtension_vExtension_struct iA (n+1) a' ha')
                                                                         a ha


end

section
/- Natural language: Let $\mathbf{A}, v$ be an indexed spring, $a, b \in A^n$ with $z(b) \subseteq
   z(a)$, and let $N \in \mathbb{N}_{>0}$ be such that for every $p = (y,x) \in \sigma(X)$ with
   $b(y) \neq 0$, $v_p(b) \geq (1/2)^N$. Then $(a^{N+1}, b) \in G(\mathbf{A}^n, v)$.
   We verify the two numerical conditions of \autoref{InduceExt} on $\mathbf{A}^n, v$.
   \textbf{Containment.} $z(b) \subseteq z(a) \subseteq z(a^{N+1})$ since $a(x) = 0$ implies
   $a^{N+1}(x) = a(x)^{N+1} = 0$ in the integral domain $A^n_x$. \textbf{Numerical conditions.} Fix
   $p = (y,x) \in \sigma(X)$ with $a^{N+1}(y) \neq 0$, equivalently $a(y) \neq 0$. Then $b(y) \neq
   0$ (else $y \in z(b) \subseteq z(a)$ contradicts $a(y) \neq 0$), so by hypothesis $v_p(b) \geq
   (1/2)^N$. \textbf{Case $v_p(a) = 1$.} By axiom 2 of \autoref{def:Index} applied to $a$, $a(x)
   \neq 0$; since $z(b) \subseteq z(a)$, $b(x) \neq 0$, so axiom 2 for $b$ gives $v_p(b) = 1 =
   v_p(a^{N+1})$. Both conditions hold with equality. \textbf{Case $v_p(a) < 1$.} By the
   dyadic-image axiom of \autoref{def:MultiplicativeValuation}, $v_p(a) \leq 1/2$. Hence
   $v_p(a^{N+1}) = v_p(a)^{N+1} \leq (1/2)^{N+1} < (1/2)^N \leq v_p(b)$. The strict inequality means
   condition 1 holds and the equality clause of condition 2 is vacuous. (Automation hint: \texttt{rw
   [InduceExt]; intro p hp ha}; \texttt{by\_cases hv : (iA.index.v p hp).toValuation ... = 1} then
   \texttt{linarith / nlinarith} / multiplicativity rewrites.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma mPro_aN1_b_in_G.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (a b : ∀ x, FractionRing (Ax x))
    (ha : a ∈ IteratedExtension iA n) (hb : b ∈ IteratedExtension iA n)
    (hzba : ∀ x, b x = 0 → a x = 0)
    (N : ℕ) (hN_pos : 0 < N)
    (hN : ∀ (p : X × X) (hp : p ∈ SigmaSpec X), b p.1 ≠ 0 →
            ((1 : NNRat) / 2) ^ N ≤ (iA.index.v p hp).toValuation (b p.1)) :
    (a ^ (N + 1), b) ∈ GofIndexedSpring iA := by
                                                refine ⟨?_, ?_⟩
                                                · intro x hbx
                                                  have hax : a x = 0 := hzba x hbx
                                                  show (a ^ (N + 1)) x = 0
                                                  rw [Pi.pow_apply, hax, zero_pow (Nat.succ_ne_zero N)]
                                                · intro p hp hap_ne
                                                  have hap_pow_ne : (a p.1) ^ (N + 1) ≠ 0 := by
                                                    rw [← Pi.pow_apply]; exact hap_ne
                                                  have ha_ne : a p.1 ≠ 0 := by
                                                    intro h; apply hap_pow_ne; rw [h, zero_pow (Nat.succ_ne_zero N)]
                                                  have hb_ne : b p.1 ≠ 0 := fun h => ha_ne (hzba p.1 h)
                                                  obtain ⟨hva_le, hva_iff⟩ := iteratedExtension_axiom2 iA n a ha p hp ha_ne
                                                  obtain ⟨_hvb_le, hvb_iff⟩ := iteratedExtension_axiom2 iA n b hb p hp hb_ne
                                                  have hvb_ge : ((1 : NNRat) / 2) ^ N ≤ (iA.index.v p hp).toValuation (b p.1) :=
                                                    hN p hp hb_ne
                                                  have hvAN1 :
                                                      (iA.index.v p hp).toValuation ((a ^ (N + 1)) p.1)
                                                        = ((iA.index.v p hp).toValuation (a p.1)) ^ (N + 1) := by
                                                    rw [Pi.pow_apply, Valuation.map_pow]
                                                  rw [hvAN1]
                                                  set V : NNRat := (iA.index.v p hp).toValuation (a p.1) with hV_def
                                                  set W : NNRat := (iA.index.v p hp).toValuation (b p.1) with hW_def
                                                  by_cases hVeq : V = 1
                                                  · have ha2_ne : a p.2 ≠ 0 := hva_iff.mp hVeq
                                                    have hb2_ne : b p.2 ≠ 0 := fun h => ha2_ne (hzba p.2 h)
                                                    have hWeq : W = 1 := hvb_iff.mpr hb2_ne
                                                    refine ⟨?_, ?_⟩
                                                    · rw [hVeq, hWeq, one_pow]
                                                    · intro _; exact hb2_ne
                                                  · have hVlt : V < 1 := lt_of_le_of_ne hva_le hVeq
                                                    have hbpos : (0 : NNRat) < 1 / 2 := by norm_num
                                                    have hb1 : (1 / 2 : NNRat) < 1 := by norm_num
                                                    have hV_half : V ≤ ((1 : NNRat) / 2) := by
                                                      obtain ⟨k, hk⟩ := (iA.index.v p hp).dyadicImage (a p.1) ha_ne
                                                      -- hk : V = (1/2)^k  with k : ℤ
                                                      have hk' : V = ((1:NNRat)/2)^k := hk
                                                      have hk_pos : (1 : ℤ) ≤ k := by
                                                        by_contra hk_neg
                                                        push_neg at hk_neg
                                                        have hk_le_zero : k ≤ 0 := by omega
                                                        have hineq : ((1:NNRat)/2)^(0:ℤ) ≤ ((1:NNRat)/2)^k :=
                                                          (zpow_le_zpow_iff_right_of_lt_one₀ hbpos hb1).mpr hk_le_zero
                                                        rw [zpow_zero, ← hk'] at hineq
                                                        exact (not_lt.mpr hineq) hVlt
                                                      have hstep : ((1:NNRat)/2)^k ≤ ((1:NNRat)/2)^(1:ℤ) :=
                                                        (zpow_le_zpow_iff_right_of_lt_one₀ hbpos hb1).mpr hk_pos
                                                      rw [zpow_one] at hstep
                                                      rw [hk']; exact hstep
                                                    have h1 : V ^ (N + 1) ≤ ((1:NNRat)/2) ^ (N + 1) :=
                                                      pow_le_pow_left₀ (zero_le _) hV_half (N + 1)
                                                    have h2 : ((1:NNRat)/2) ^ (N + 1) < ((1:NNRat)/2) ^ N :=
                                                      pow_lt_pow_right_of_lt_one₀ hbpos hb1 (Nat.lt_succ_self N)
                                                    have hlt : V ^ (N + 1) < W := lt_of_le_of_lt h1 (lt_of_lt_of_le h2 hvb_ge)
                                                    refine ⟨le_of_lt hlt, ?_⟩
                                                    intro heq
                                                    exact absurd heq (ne_of_lt hlt)


end

section
/- Natural language: Let $\mathbf{A}, v$ be an indexed spring and $(a, b) \in G(\mathbf{A}^n, v)$.
   Then the pointwise quotient $a/b \in A^{n+1}$.
   By definition $(a, b) \in G(\mathbf{A}^n, v)$ means $a/b \in S^n$. By
   \autoref{def:IteratedExtension}, $A^{n+1} = A^n[S^n] = \operatorname{Subring.closure}(A^n \cup
   S^n)$, which contains $S^n$. Automation hint: \texttt{exact Subring.subset\_closure (Or.inr
   (Set.mem\_image\_of\_mem \_ hab))}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma gOfIndexedSpring_aOverB_mem_next {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (a b : ∀ x, FractionRing (Ax x))
    (ha : a ∈ IteratedExtension iA n) (hb : b ∈ IteratedExtension iA n)
    (hab : (a, b) ∈ GofIndexedSpring iA) :
    (a / b) ∈ IteratedExtension iA (n + 1) := by
                                                exact Subring.subset_closure (Set.mem_union_right _ ⟨a, b, ha, hb, hab, rfl⟩)


end

section
/- Natural language: Let $iA$ be an indexed spring on $X$ with base ring $A$ and stalks $A_x$. For
   every $b \in A^0 := \mathrm{AdjoinSubring}(iA.\mathrm{toSpring}, \emptyset)$, there exists $N \in
   \mathbb{N}$ with $N > 0$ such that for every $(p_1, p_2) \in \mathrm{SigmaSpec}(X)$, if $b(p_1)
   \neq 0$ then $(1/2)^N \leq v_p(b(p_1))$.
   By definition $\mathrm{IteratedExtension}\ iA\ 0 = \mathrm{AdjoinSubring}(iA.\mathrm{toSpring},
   \emptyset)$, whose underlying ring is the image of $A$ under the canonical embedding $A \to
   \prod_x \mathrm{FractionRing}(A_x)$. So $b$ comes from some $a \in A$. Apply
   $\mathrm{Index}.\mathrm{axiom}_3$ on the base $A$ to $a$: this yields $N > 0$ and the pointwise
   lower bound $(1/2)^N \leq v_p(a(p_1))$ on the support. Conclude by rewriting $b(p_1) = a(p_1)$
   under the embedding.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_axiom3_zero {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax)
    (b : ∀ x, FractionRing (Ax x))
    (hb : b ∈ IteratedExtension iA 0) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (p : X × X) (hp : p ∈ SigmaSpec X), b p.1 ≠ 0 →
        ((1 : NNRat) / 2) ^ N ≤ (iA.index.v p hp).toValuation (b p.1) := by
                                                                           -- A^0 = AdjoinSubring iA.toSpring ∅
                                                                           have hb0 : b ∈ AdjoinSubring iA.toSpring ∅ := hb
                                                                           -- Define the ring hom φ : A →+* ∀ x, FractionRing (Ax x)
                                                                           let φ : A →+* (∀ x, FractionRing (Ax x)) :=
                                                                             Pi.ringHom fun x =>
                                                                               (algebraMap (Ax x) (FractionRing (Ax x))).comp
                                                                                 ((Pi.evalRingHom Ax x).comp iA.toSpring.incl)
                                                                           have hphi_apply : ∀ (a₀ : A) (x : X),
                                                                               φ a₀ x = algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl a₀ x) := fun _ _ => rfl
                                                                           -- Witness a₀ : A with φ a₀ = b
                                                                           have hclos : b ∈ φ.range := by
                                                                             have hsub : (AdjoinSubring iA.toSpring ∅ : Subring _) ≤ φ.range := by
                                                                               apply Subring.closure_le.mpr
                                                                               rw [Set.union_empty]
                                                                               rintro y ⟨a₀, rfl⟩
                                                                               exact ⟨a₀, funext fun x => rfl⟩
                                                                             exact hsub hb0
                                                                           obtain ⟨a₀, ha₀⟩ := hclos
                                                                           -- Apply Index.axiom3 on the base ring
                                                                           obtain ⟨N, hN_pos, hN⟩ := iA.index.axiom3 a₀
                                                                           refine ⟨N, hN_pos, ?_⟩
                                                                           intro p hp h_bne
                                                                           -- Translate b p.1 ≠ 0 to iA.toSpring.incl a₀ p.1 ≠ 0
                                                                           have h_alg_ne : algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a₀ p.1) ≠ 0 := by
                                                                             rw [← hphi_apply, ha₀]; exact h_bne
                                                                           have h_incl_ne : iA.toSpring.incl a₀ p.1 ≠ 0 := by
                                                                             intro h
                                                                             apply h_alg_ne
                                                                             rw [h]; exact map_zero _
                                                                           have := hN p hp h_incl_ne
                                                                           -- Conclude by rewriting b p.1 = algebraMap _ _ (incl a₀ p.1)
                                                                           have h_eq : b p.1 = algebraMap (Ax p.1) (FractionRing (Ax p.1)) (iA.toSpring.incl a₀ p.1) := by
                                                                             rw [← hphi_apply, ha₀]
                                                                           rw [h_eq]
                                                                           exact this


end

section
/- Natural language: Induction step for $\mathrm{iteratedExtension\_axiom3}$, parameterized by a
   per-element v-extension oracle at level $n+1$. Let $iA$ be an indexed spring and fix $n \in
   \mathbb{N}$. Assume the level-$n$ statement: for every $c \in \mathrm{IteratedExtension}\,iA\,n$
   there exists $N > 0$ such that for every $(p, hp) \in \mathrm{SigmaSpec}\,X$, $c\,p_1 \neq 0$
   implies $(1/2)^N \leq v_p(c\,p_1)$. Additionally assume a per-element v-extension oracle $hVext$:
   for every $b \in \mathrm{IteratedExtension}\,iA\,(n+1)$, there exist types $B$, $Bx$, ring/domain
   instances, a spring triple $tB$, an extension $h_{\mathrm{ext}}$, injective embedding family
   $embB$, VExtension axioms 2 and 3, and a witness $b_0 \in B$ with
   $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = b\,x$ for all $x$. Then the level-$(n+1)$ statement holds:
   for every $b \in \mathrm{IteratedExtension}\,iA\,(n+1)$ there exists $N > 0$ such that for every
   $(p, hp) \in \mathrm{SigmaSpec}\,X$, $b\,p_1 \neq 0$ implies $(1/2)^N \leq v_p(b\,p_1)$.

   Concretely $hVext$ has the per-element shape $\forall b \in
   \mathrm{IteratedExtension}\,iA\,(n+1), \exists B\,Bx\,\ldots\,embB, (\mathrm{axioms}) \land
   (\exists b_0 : B, \forall x, embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = b\,x)$ — matching the
   conclusion of the revised $\mathrm{aux:iteratedExtension\_vExtension\_struct}$.
   Apply $hVext$ to $b, hb$ and destructure to obtain $\langle B, Bx, \ldots, embB,
   h_{\mathrm{inj}}, h_{\mathrm{ax}2}, h_{\mathrm{ax}3}, b_0, hb_0\rangle$ with
   $embB\,x\,(tB.\mathrm{incl}\,b_0\,x) = b\,x$ for all $x$. Apply $h_{\mathrm{ax}3}$ to $b_0$ to
   obtain $N > 0$ and a uniform lower bound: for every $(p, hp)$, if
   $embB\,p_1\,(tB.\mathrm{incl}\,b_0\,p_1) \neq 0$ then $(1/2)^N \leq
   v_p\,(embB\,p_1\,(tB.\mathrm{incl}\,b_0\,p_1))$. Return $\langle N, hN_{>0}, \cdot\rangle$: given
   $b\,p_1 \neq 0$, rewrite via $hb_0$ in both the nonzero hypothesis and the valuation goal, then
   apply $h_{\mathrm{ax}3}$'s bound. Induction hypothesis unused. Automation hint: \texttt{obtain
   $\langle$B, Bx, \_, \_, \_, tB, \_, embB, \_h\_inj, \_hax2, hax3, b0, hb0$\rangle$ := hVext b hb;
   obtain $\langle$N, hNpos, hN$\rangle$ := hax3 b0; refine $\langle$N, hNpos, fun p hp hb\_ne =>
   ?\_$\rangle$; rw [\textendash hb0 p.1]; rw [\textendash hb0 p.1] at hb\_ne; exact hN p hp
   hb\_ne}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_axiom3_step.{u, w}
    {X : Type u} {A : Type*} {Ax : X → Type w}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (_ih : ∀ (c : ∀ x, FractionRing (Ax x)), c ∈ IteratedExtension iA n →
      ∃ N : ℕ, 0 < N ∧
        ∀ (p : X × X) (hp : p ∈ SigmaSpec X), c p.1 ≠ 0 →
          ((1 : NNRat) / 2) ^ N ≤ (iA.index.v p hp).toValuation (c p.1))
    (hVext : ∀ (a : ∀ x, FractionRing (Ax x)), a ∈ IteratedExtension iA (n + 1) →
      ∃ (B : Type (max u w)) (Bx : X → Type (max u w))
        (_ : CommRing B) (_ : (x : X) → CommRing (Bx x))
        (_ : ∀ x, IsDomain (Bx x))
        (tB : SpringTriple X B Bx) (_h_ext : Extension iA.toSpring tB)
        (embB : ∀ x, Bx x →+* FractionRing (Ax x)),
        (∀ x, Function.Injective (embB x)) ∧
        (∀ (p : X × X) (hp : p ∈ SigmaSpec X) (b : B),
            embB p.1 (tB.incl b p.1) ≠ 0 →
              (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) ≤ 1 ∧
              ((iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1)) = 1 ↔
                  embB p.2 (tB.incl b p.2) ≠ 0)) ∧
        (∀ b : B, ∃ N : ℕ, 0 < N ∧
            ∀ (p : X × X) (hp : p ∈ SigmaSpec X),
              embB p.1 (tB.incl b p.1) ≠ 0 →
                ((1 : NNRat) / 2) ^ N ≤
                  (iA.index.v p hp).toValuation (embB p.1 (tB.incl b p.1))) ∧
        (∃ b₀ : B, ∀ x, embB x (tB.incl b₀ x) = a x))
    (b : ∀ x, FractionRing (Ax x))
    (hb : b ∈ IteratedExtension iA (n + 1)) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (p : X × X) (hp : p ∈ SigmaSpec X), b p.1 ≠ 0 →
        ((1 : NNRat) / 2) ^ N ≤ (iA.index.v p hp).toValuation (b p.1) := by
                                                                           obtain ⟨B, Bx, _, _, _, tB, _, embB, _h_inj, _hax2, hax3, b0, hb0⟩ := hVext b hb
                                                                           obtain ⟨N, hNpos, hN⟩ := hax3 b0
                                                                           refine ⟨N, hNpos, fun p hp hb_ne => ?_⟩
                                                                           rw [← hb0 p.1]
                                                                           rw [← hb0 p.1] at hb_ne
                                                                           exact hN p hp hb_ne


end

section
/- Natural language: Let $iA$ be an indexed spring on $X$ with base $A$ and stalks $A_x$. For every
   $n \in \mathbb{N}$ and every $b \in \mathrm{IteratedExtension}\ iA\ n$, there exists $N > 0$ such
   that for every $(p_1,p_2) \in \mathrm{SigmaSpec}(X)$, $b(p_1) \neq 0$ implies $(1/2)^N \leq
   v_p(b(p_1))$.
   Induction on $n$ with $b$ generalised. Base $n=0$: apply
   $\mathrm{iteratedExtension\_axiom3\_zero}$. Step $n \to n+1$: apply
   $\mathrm{iteratedExtension\_axiom3\_step}$ with induction hypothesis as the level-$n$ assumption
   and with the per-element v-extension oracle $\lambda b'\,hb'.\
   \mathrm{iteratedExtension\_vExtension\_struct}\,iA\,(n+1)\,b'\,hb'$ supplied from
   $\mathrm{aux:iteratedExtension\_vExtension\_struct}$ (in its revised per-element form).
   Automation hint: \texttt{induction n generalizing b with | zero => exact
   iteratedExtension\_axiom3\_zero iA b hb | succ n ih => exact iteratedExtension\_axiom3\_step iA n
   (fun c hc => ih c hc) (fun b' hb' => iteratedExtension\_vExtension\_struct iA (n+1) b' hb') b
   hb}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma iteratedExtension_axiom3.{u, v}
    {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (n : ℕ)
    (b : ∀ x, FractionRing (Ax x))
    (hb : b ∈ IteratedExtension iA n) :
    ∃ N : ℕ, 0 < N ∧
      ∀ (p : X × X) (hp : p ∈ SigmaSpec X), b p.1 ≠ 0 →
        ((1 : NNRat) / 2) ^ N ≤ (iA.index.v p hp).toValuation (b p.1) := by
                                                                           induction n generalizing b with
                                                                           | zero => exact iteratedExtension_axiom3_zero iA b hb
                                                                           | succ n ih =>
                                                                               exact iteratedExtension_axiom3_step iA n
                                                                                 (fun c hc => ih c hc)
                                                                                 (fun b' hb' => iteratedExtension_vExtension_struct iA (n+1) b' hb')
                                                                                 b hb


end

section
/- Natural language: % SOURCE-LABEL: MPro
   Suppose $\mathbf{A},v$ is an indexed spring. If $a,b \in \bigcup_{n=1}^{\infty} A^n$ are such
   that $z(b) \subseteq z(a)$, then $a$ belongs to the radical of the ideal generated by $b$ in
   $\bigcup_{n=1}^{\infty} A^n$.
   By \autoref{aux:M_mem_iff_exists_n} applied to $a$ and $b$, choose $n \in \mathbb{N}$ with $a, b
   \in A^n$. By axiom 3 of \autoref{def:Index} applied to $b$ on the indexed spring $\mathbf{A}^n,
   v$, obtain $N \in \mathbb{N}_{>0}$ such that for every $p = (y,x) \in \sigma(X)$ with $b(y) \neq
   0$, $v_p(b) \geq (1/2)^N$.

   \textbf{Step 1.} By \autoref{aux:mPro_aN1_b_in_G}, $(a^{N+1}, b) \in G(\mathbf{A}^n, v)$.

   \textbf{Step 2.} By \autoref{aux:gOfIndexedSpring_aOverB_mem_next}, $a^{N+1}/b \in A^{n+1}$.
   Hence by \autoref{aux:M_mem_iff_exists_n} both $a^{N+1}/b$ and $b$ lie in $M(\mathbf{A}).A =
   \bigcup_m A^m$.

   \textbf{Step 3.} By \autoref{aux:pointwiseQuotient_mul_eq} (applied with the verified containment
   $z(b) \subseteq z(a^{N+1})$), $a^{N+1} = (a^{N+1}/b) \cdot b$ in $\prod_x A_x^*$. Therefore
   $a^{N+1}$ belongs to the ideal of $M(\mathbf{A}).A$ generated by $b$, and so $a$ belongs to its
   radical (witness exponent $N+1$). (Automation hint: \texttt{rw [Ideal.mem\_radical\_iff]; refine
   \ensuremath{\langle} N+1, ?\_\ensuremath{\rangle}; rw [pointwiseQuotient\_mul\_eq
   h\_zb\_sub\_aN1]; exact Ideal.mul\_mem\_left \_ \_ (Ideal.subset\_span (Set.mem\_singleton b))}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma MPro.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (a b : ↥(M iA))
    (hzba : ∀ x, (b : ∀ x, FractionRing (Ax x)) x = 0 →
                 (a : ∀ x, FractionRing (Ax x)) x = 0) :
    a ∈ (Ideal.span ({b} : Set ↥(M iA))).radical := by
                                                      -- shorthand
                                                      set ca : ∀ x, FractionRing (Ax x) := (a : ∀ x, FractionRing (Ax x)) with hca
                                                      set cb : ∀ x, FractionRing (Ax x) := (b : ∀ x, FractionRing (Ax x)) with hcb
                                                      -- existence of common index n
                                                      obtain ⟨na, hna⟩ := (M_mem_iff_exists_n iA ca).mp a.2
                                                      obtain ⟨nb, hnb⟩ := (M_mem_iff_exists_n iA cb).mp b.2
                                                      have hmono_le : ∀ {m k : ℕ}, m ≤ k → IteratedExtension iA m ≤ IteratedExtension iA k := by
                                                        intro m k hmk
                                                        induction hmk with
                                                        | refl => exact le_refl _
                                                        | step _ ih => exact ih.trans (iteratedExtension_monotone iA _)
                                                      set n := max na nb
                                                      have ha_n : ca ∈ IteratedExtension iA n := hmono_le (le_max_left na nb) hna
                                                      have hb_n : cb ∈ IteratedExtension iA n := hmono_le (le_max_right na nb) hnb
                                                      -- axiom 3 gives N
                                                      obtain ⟨N, hN_pos, hN⟩ := iteratedExtension_axiom3 iA n cb hb_n
                                                      -- (ca^(N+1), cb) ∈ G
                                                      have hG : (ca ^ (N + 1), cb) ∈ GofIndexedSpring iA :=
                                                        mPro_aN1_b_in_G iA n ca cb ha_n hb_n hzba N hN_pos hN
                                                      -- ca^(N+1) ∈ IteratedExtension iA n
                                                      have ha_pow : ca ^ (N + 1) ∈ IteratedExtension iA n := pow_mem ha_n (N + 1)
                                                      -- quotient lies in next level
                                                      have hq_mem : ca ^ (N + 1) / cb ∈ IteratedExtension iA (n + 1) :=
                                                        gOfIndexedSpring_aOverB_mem_next iA n (ca ^ (N + 1)) cb ha_pow hb_n hG
                                                      have hq_in_M : ca ^ (N + 1) / cb ∈ M iA :=
                                                        (M_mem_iff_exists_n iA _).mpr ⟨n + 1, hq_mem⟩
                                                      -- build the witness in ↥(M iA)
                                                      set q : ↥(M iA) := ⟨ca ^ (N + 1) / cb, hq_in_M⟩ with hqdef
                                                      -- pointwise z-containment for a^(N+1)
                                                      have hzba_pow : ∀ x, cb x = 0 → (ca ^ (N + 1)) x = 0 := by
                                                        intro x hx
                                                        have hax : ca x = 0 := hzba x hx
                                                        have hpow : (ca ^ (N + 1)) x = (ca x) ^ (N + 1) := by simp [Pi.pow_apply]
                                                        rw [hpow, hax, zero_pow]
                                                        exact Nat.succ_ne_zero N
                                                      -- pointwise identity ca^(N+1) = (ca^(N+1) / cb) * cb
                                                      have heq : ca ^ (N + 1) = ca ^ (N + 1) / cb * cb :=
                                                        pointwiseQuotient_mul_eq (ca ^ (N + 1)) cb hzba_pow
                                                      -- conclude
                                                      rw [Ideal.mem_radical_iff]
                                                      refine ⟨N + 1, ?_⟩
                                                      rw [Ideal.mem_span_singleton]
                                                      refine ⟨q, ?_⟩
                                                      apply Subtype.ext
                                                      rw [SubmonoidClass.coe_pow, MulMemClass.coe_mul]
                                                      show ca ^ (N + 1) = cb * (ca ^ (N + 1) / cb)
                                                      calc ca ^ (N + 1) = ca ^ (N + 1) / cb * cb := heq
                                                        _ = cb * (ca ^ (N + 1) / cb) := mul_comm _ _


end

section
/- Natural language: For any indexed spring $(\mathbf{A}, v)$ over a spectral space $X$ with $A_x$
   integral domains, the subring $M(\mathbf{A}) \subseteq \prod_x \mathrm{FractionRing}(A_x)$ is
   reduced (i.e.\ $\mathrm{IsReduced}\,\uparrow(M\,iA)$).
   Each $\mathrm{FractionRing}(A_x)$ is a field, hence reduced. The product $\prod_x
   \mathrm{FractionRing}(A_x)$ is reduced (\texttt{Pi.instIsReduced}). Any subring of a reduced ring
   is reduced via \texttt{IsReduced.of\_injective} applied to \texttt{Subring.subtype}, which is
   injective. (Automation hint: \texttt{exact (M iA).instIsReduced} after \texttt{haveI : IsReduced
   ($\forall$ x, FractionRing (Ax x)) := inferInstance}; or just \texttt{infer\_instance}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma M_isReduced {X : Type*} {A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) : IsReduced (M iA) := by
                                                        haveI : IsReduced (∀ x, FractionRing (Ax x)) := inferInstance
                                                        exact isReduced_of_injective (M iA).subtype Subtype.coe_injective


end

section
/- Natural language: If $iA : \mathrm{IndexedSpring}\,X\,A\,Ax$ satisfies
   $\mathrm{Simple}\,iA.\mathrm{toSpring}$, then $\mathrm{Simple}\,(\mathrm{MSpringTriple}\,iA)$
   also holds.
   By \autoref{thm:MSim} applied to $iA$ with hypothesis $hsim$, obtain $R$ a commutative integral
   domain and $g_x : \mathrm{FractionRing}(A_x) \to R$ injective ring homomorphisms such that for
   every $c \in M(\mathbf{A})$, $\{g_x(c\,x) \mid x \in X\}$ is finite. \textbf{Witness.} Use the
   same $R$; for each $x$ take the restriction $\tilde g_x := g_x \circ
   (\mathrm{MFibre}_{iA}\,x).\mathrm{subtype} : \uparrow(\mathrm{MFibre}_{iA}\,x) \to R$.
   Injectivity: composition of two injections ($g_x$ by $hsim$, $\mathrm{Subtype.val}$
   structurally), via \texttt{Function.Injective.comp}. \textbf{Finiteness.} For $m :
   \uparrow(M\,iA)$, $\{\tilde g_x((\mathrm{MSpringTriple\_incl}\,iA)\,m\,x) \mid x\}$ equals
   $\{g_x((m : \forall y, \mathrm{FractionRing}(A_y))\,x) \mid x\}$ by definition of
   $\mathrm{MSpringTriple\_incl}$ (\autoref{def:MSpringTriple_incl}) — the
   rangeRestrict-then-subtype.val composition is the identity on $\mathrm{FractionRing}$-values —
   and is finite by \autoref{thm:MSim}'s conclusion at $m.\mathrm{val}$ with membership $m.2$.
   Automation hint: \texttt{obtain $\langle$R, \_, \_, g, hg\_inj, hg\_fin$\rangle$ := MSim iA hsim;
   refine $\langle$R, \_, \_, fun x => (g x).comp (MFibre iA x).subtype, fun x => (hg\_inj x).comp
   Subtype.val\_injective, ?\_$\rangle$; intro m; simpa [MSpringTriple\_incl] using hg\_fin m.1
   m.2}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma MSpringTriple_Simple_of_Simple.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (hsim : Simple iA.toSpring) :
    Simple (MSpringTriple iA) :=   MSim iA hsim


end

section
/- Natural language: % SOURCE-LABEL: MAffine
   Let $(X, \{A_x\}, A), v$ be a simple indexed spring (in the sense of \autoref{def:Simple} and
   \autoref{def:IndexedSpring}). Then $M(\mathbf{A},v)$ is affine.
   Let $t := \mathrm{MSpringTriple}\,iA$ (\autoref{def:MSpringTriple}) — a spring triple on the ring
   $\uparrow(M\,iA)$ derived from $iA$.

   \textbf{Step 1 (reduced).} By \autoref{aux:M_isReduced}, $\mathrm{IsReduced}\,\uparrow(M\,iA)$
   holds. This discharges the typeclass hypothesis of \autoref{thm:AffineOfSim}.

   \textbf{Step 2 (simple).} By \autoref{aux:MSpringTriple_Simple_of_Simple} applied to $hsim$,
   $\mathrm{Simple}\,t$ holds — this is the bridge between $\mathrm{MSim}$'s existential and the
   data shape \autoref{thm:AffineOfSim} consumes.

   \textbf{Step 3 (radical hypothesis).} For any $a, b : \uparrow(M\,iA)$ with the pointwise
   zero-locus containment $\forall x,\ t.\mathrm{incl}\,b\,x = 0 \to t.\mathrm{incl}\,a\,x = 0$,
   this containment translates — by definition of $t.\mathrm{incl}$ as the coordinate-evaluation of
   $M(\mathbf{A})$-elements into $\mathrm{MFibre}_{iA}\,x \hookrightarrow
   \mathrm{FractionRing}(A_x)$ — into the form $\forall x,\ (b : \forall y,
   \mathrm{FractionRing}(A_y))\,x = 0 \to (a : \forall y, \mathrm{FractionRing}(A_y))\,x = 0$
   required by \autoref{lem:MPro}. Apply \autoref{lem:MPro} to obtain $a \in
   (\mathrm{Ideal.span}\,\{b\}).\mathrm{radical}$ in $\uparrow(M\,iA)$.

   \textbf{Step 4 (assemble).} Apply \autoref{thm:AffineOfSim} to $t$, the simpleness of Step 2, and
   the radical-condition function of Step 3. The conclusion is
   $\mathrm{AffineSpring}\,(\mathrm{SpringOfTriple}\,t)$.

   \textbf{Step 5 (existential witness).} Provide the existential witnesses: the
   $\mathrm{IsReduced}$ proof from Step 1, the spring $\mathrm{SpringOfTriple}\,t$, and the
   $\mathrm{AffineSpring}$ proof from Step 4.

   (Automation hint:
   \begin{verbatim}
   have hReduced : IsReduced ↥(M iA) := M_isReduced iA
   let t : SpringTriple X ↥(M iA) _ := MSpringTriple iA
   haveI := hReduced
   refine ⟨hReduced, SpringOfTriple t, ?_⟩
   exact AffineOfSim t
   (MSpringTriple_Simple_of_Simple iA hsim)
   (fun a b hzab => MPro iA a b (by intro x hbx; exact hzab x (by simpa using hbx)))
   \end{verbatim}
   The \texttt{simpa} in the inner lambda bridges $t.\mathrm{incl}\,b\,x = 0$ to $(b : \forall y,
   \ldots)\,x = 0$ by unfolding $\mathrm{MSpringTriple}.\mathrm{incl}$ and the subtype coercion of
   $\mathrm{MFibre}$. If unfolding fails, expand via \texttt{Subtype.ext} + the defining equation of
   \texttt{MSpringTriple.incl}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
lemma MAffine.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (_hsim : Simple iA.toSpring) :
    ∃ (h : IsReduced ↥(M iA)) (sM : @Spring X ↥(M iA) _ _ _ h),
      @AffineSpring X ↥(M iA) _ _ _ h sM := by
                                              have hReduced : IsReduced ↥(M iA) := M_isReduced iA
                                              let t : SpringTriple X ↥(M iA) (fun x => MFibre iA x) := MSpringTriple iA
                                              refine ⟨hReduced, SpringOfTriple t, ?_⟩
                                              exact AffineOfSim t
                                                (MSpringTriple_Simple_of_Simple iA _hsim)
                                                (fun a b hzab => MPro iA a b (fun x hbx => by
                                                  have h1 : t.incl b x = 0 := by
                                                    apply Subtype.ext; exact hbx
                                                  have h2 := hzab x h1
                                                  exact congrArg Subtype.val h2))


end
