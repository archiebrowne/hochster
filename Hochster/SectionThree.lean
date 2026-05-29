import Hochster.SectionTwo


section
/- Natural language: A \underline{spring} is a triple $(X,A,f)$ where $A$ is a commutative ring, $X$
   is a spectral space, and $f:X\rightarrow{Spec(A)}$ is a function, such that:
   \begin{enumerate}
   \item the nil-radical of $A$ is $\{0\}$ (equivalently, $A$ is reduced);
   \item $f$ is a topological embedding (in Mathlib: $f$ is injective, and the topology on $X$
   coincides with the topology induced from $Spec(A)$ via $f$);
   \item the image $f(X)$ is a patch in $Spec(A)$, i.e.\ $f(X)$ is closed in the patch topology on
   $Spec(A)$;
   \item the image $f(X)$ is dense in $Spec(A)$ in terms of the original (Zariski) topology.
   \end{enumerate}
   The map $f$ is called the \underline{embedding} of the spring. The original phrasing ``$(X,A)$
   with $X$ a dense patch in $Spec(A)$'' is the special case where $X$ is presented as a subset of
   $Spec(A)$ and $f$ is the inclusion.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- A spring is a bundle of: a function `toFun : X → PrimeSpectrum A` from a spectral
space into the prime spectrum of a reduced commutative ring, satisfying
1. `toFun` is a topological embedding;
2. the image of `toFun` is a patch in `PrimeSpectrum A` (closed in the patch topology);
3. the image of `toFun` is dense in `PrimeSpectrum A` (in the Zariski topology). -/
structure Spring (X : Type*) (A : Type*)
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A] where
  /-- The underlying embedding into the prime spectrum. -/
  toFun : X → PrimeSpectrum A
  /-- The map is a topological embedding. -/
  isEmbedding : Topology.IsEmbedding toFun
  /-- The image is closed in the patch topology on `PrimeSpectrum A`. -/
  isPatch : @IsClosed _ (patchTopology (PrimeSpectrum A)) (Set.range toFun)
  /-- The image is dense in the Zariski topology on `PrimeSpectrum A`. -/
  isDense : Dense (Set.range toFun)


end

section
/- Natural language: Let $(X,A,f)$ be a spring. Then $f:X\rightarrow{Spec(A)}$ is a spectral map.
   By \autoref{def:Spring}, $f:X\to\mathrm{Spec}(A)$ is a topological embedding (so continuous),
   $f(X)$ is a patch in $\mathrm{Spec}(A)$, and $X$ is a spectral space.

   To show $f$ is a spectral map (\texttt{IsSpectralMap}, the bundled identifier pinned via
   SectionTwo's \texttt{def:SpectralMap} to \texttt{Mathlib.Topology.Spectral.Hom.IsSpectralMap}),
   it suffices to show: for every quasi-compact open $U\subseteq\mathrm{Spec}(A)$, $f^{-1}(U)$ is
   quasi-compact open in $X$. (Continuity, the other half of \texttt{IsSpectralMap}, follows from
   $f$ being an embedding.)

   \textbf{Plan.} The intended Lean route reuses SectionTwo's biconditional characterisation
   \texttt{SpecMapIff}: a function between spectral spaces is spectral iff it is continuous and the
   preimage of every compact open is compact. We supply the second condition via a patch-cap
   argument.

   \textbf{Step 1 (open).} $f$ is continuous (\texttt{Topology.IsEmbedding.continuous}), so
   $f^{-1}(U)$ is open.

   \textbf{Step 2 (compact, via the patch-cap helper).} Apply SectionTwo's
   \texttt{isCompact\_isOpen\_subspace\_eq\_trace\_of\_prespectral} to the patch image $f(X)$ in
   $\mathrm{Spec}(A)$: the trace of any quasi-compact open of $\mathrm{Spec}(A)$ on $f(X)$ is
   quasi-compact in the subspace topology of $f(X)$. Combine with the fact that $f:X\to f(X)$ is a
   homeomorphism (since $f$ is a topological embedding) to transport compactness back to $X$:
   $f^{-1}(U)\cong U\cap f(X)$ is compact in $X$.

   \textbf{Step 3 (conclude).} Steps 1--2 give continuity plus compact-open-preimage;
   \texttt{SpecMapIff.mpr} (or directly \texttt{IsSpectralMap.mk}) closes the goal.

   (Automation hint: \texttt{exact ⟨f.continuous, fun U hU\_open hU\_compact => ...⟩}, citing
   \texttt{isCompact\_isOpen\_subspace\_eq\_trace\_of\_prespectral} for the compactness branch.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring `s : Spring X A`, the underlying embedding
`s.toFun : X → PrimeSpectrum A` is a spectral map. -/
lemma SpringEmbedding_isSpectralMap {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A) : IsSpectralMap s.toFun := by

  -- The inclusion of the patch image is spectral.
  have h_incl_spectral :
      IsSpectralMap (Subtype.val : Set.range s.toFun → PrimeSpectrum A) :=
    isPatch_inclusion_isSpectralMap s.isPatch
  -- The embedding gives a homeomorphism X ≃ₜ Set.range s.toFun.
  set e : X ≃ₜ Set.range s.toFun := s.isEmbedding.toHomeomorph with he
  -- s.toFun factors as Subtype.val ∘ e.
  have h_factor : s.toFun = (Subtype.val : Set.range s.toFun → PrimeSpectrum A) ∘ e := by
    funext x
    simp [he]
  refine IsSpectralMap.mk s.isEmbedding.continuous ?_
  intro U hU_open hU_cpt
  rw [h_factor, Set.preimage_comp]
  have h1 : IsCompact ((Subtype.val : Set.range s.toFun → PrimeSpectrum A) ⁻¹' U) :=
    h_incl_spectral.isCompact_preimage_of_isOpen hU_open hU_cpt
  exact (Homeomorph.isCompact_preimage e).mpr h1


end

section
/- Natural language: Let $(X,A,f)$ be a spring. For any $a\in{A}$ and any $x\in{X}$, the
   \underline{evaluation} of $a$ at $x$ is $a(x):=a+(f\,x)\in{A/(f\,x)}$, where $(f\,x)$ denotes the
   prime ideal of $A$ corresponding to the point $f(x)\in{Spec(A)}$. Via the canonical map
   $A\rightarrow\Pi_{x\in{X}}{A/(f\,x)}$ sending $a$ to $x\mapsto{a(x)}$, the ring $A$ is identified
   with a subring of $\Pi_{x\in{X}}A/(f\,x)$. When a spring is presented in triple form
   $(X,\{A_x\},A)$ (see \autoref{def:SpringTriple}) with $A\subseteq\Pi_{x\in{X}}A_x$, the same
   notation $a(x)$ denotes the $x$-coordinate of $a\in{A}$ in the product $\Pi_{x\in{X}}A_x$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Evaluation of a ring element at a point of a spring: given `(s : Spring X A)`,
`a ∈ A`, and `x ∈ X`, return the image of `a` in the residue ring
`A ⧸ (s.toFun x).asIdeal`. -/
def SpringEval {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A) (a : A) (x : X) : A ⧸ (s.toFun x).asIdeal :=
  Ideal.Quotient.mk (s.toFun x).asIdeal a


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a spring triple. For any $c\in{A}$, define
   $$z(c):=\{x\in{X}\mid{c(x)=0}\}.$$
   The same notation $z(c)$ is used when $(X,A,f)$ is a (geometric-form) spring and the triple
   $(X,\{A/(f\,x)\}_{x\in{X}},A)$ is the associated spring triple via \autoref{def:TripleOfSpring}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring `s : Spring X A` and `c : A`, the set
`zOfA s c := { x ∈ X | c(x) = 0 in A/(s.toFun x).asIdeal }`. -/
def zOfA {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A) (c : A) : Set X :=
  { x | SpringEval s c x = 0 }


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a triple consisting of a spectral space $X$, a family of
   integral domains $\{A_x\}_{x\in{X}}$, and a subring $A\subseteq\Pi_{x\in{X}}A_x$. For any
   $a\in{A}$, define
   $$d(a):=\{x\in{X}\mid{a(x)\neq{0}}\}.$$
   The same notation $d(a)$ is used when $(X,A,f)$ is a (geometric-form) spring and the triple
   $(X,\{A/(f\,x)\}_{x\in{X}},A)$ is the associated spring triple via \autoref{def:TripleOfSpring}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring `s : Spring X A` and `a : A`, the set
`dOfA s a := { x ∈ X | a(x) ≠ 0 in A/(s.toFun x).asIdeal }`. -/
def dOfA {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A) (a : A) : Set X :=
  { x | SpringEval s a x ≠ 0 }


end

section
/- Natural language: A \underline{spring triple} is a triple $(X,\{A_x\}_{x\in{X}},A)$ where $X$ is
   a spectral space, $\{A_x\}_{x\in{X}}$ is a family of integral domains indexed by $X$, and $A$ is
   a subring of $\Pi_{x\in{X}}A_x$, such that the three conditions of \autoref{SpringConditions}
   hold:
   \begin{enumerate}
   \item for any $x\in{X}$, $\{a(x)|a\in{A}\}=A_x$;
   \item for any $a\in{A}$, the set $d(a)$ is open and compact in $X$;
   \item the family $\{d(a)|a\in{A}\}$ is a basis for the topology on $X$.
   \end{enumerate}
   When no confusion arises, a spring triple is abbreviated as $(X,\{A_x\},A)$. From now on, when we
   mention a spring, we may write it in either of the forms $(X,A,f)$ (a geometric spring as in
   \autoref{def:Spring}) or $(X,\{A_x\},A)$ (a spring triple). The two forms are connected by the
   conversion definitions \autoref{def:SpringOfTriple} and \autoref{def:TripleOfSpring}: a spring
   triple gives rise to a geometric spring with embedding $f=\Phi$, and conversely a geometric
   spring $(X,A,f)$ gives rise to a spring triple with $A_x=A/(f\,x)$. If no confusion arises, we
   may use $\mathbf{A}$ to mean a spring whose ring is $A$, use $\mathbf{B}$ to mean a spring whose
   ring is $B$, use $\mathbf{A'}$ to mean a spring whose ring is $A'$, and so on.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- A spring triple `(X, {A_x}_{x∈X}, A)` consists of a spectral space `X`, a family of
integral domains `Ax : X → Type*` (declared as typeclass parameters
`[∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]`), a commutative ring `A`, and a ring
embedding `incl : A →+* ∀ x, Ax x` realising `A` as a subring of the product, subject
to the three SpringConditions:
1. for every `x ∈ X`, the evaluation `a ↦ (incl a) x` is surjective onto `Ax x`;
2. for every `a ∈ A`, the set `d(a) := { x | (incl a) x ≠ 0 }` is open and compact in `X`;
3. the family `{d(a)}_{a ∈ A}` is a basis for the topology on `X`. -/
structure SpringTriple (X : Type*) (A : Type*) (Ax : X → Type*)
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)] where
  /-- The ring embedding `A ↪ ∀ x, Ax x` realising `A` as a subring of the product. -/
  incl : A →+* (∀ x, Ax x)
  /-- The embedding is injective: `A` is a subring of the product. -/
  incl_injective : Function.Injective incl
  /-- Condition (1): the evaluation `a ↦ (incl a) x` is surjective onto `Ax x`. -/
  eval_surjective : ∀ x, Function.Surjective (fun a : A => incl a x)
  /-- Condition (2): for every `a ∈ A`, the set `{ x | (incl a) x ≠ 0 }` is open and
  compact in `X`. -/
  d_isOpen_isCompact : ∀ a : A,
    IsOpen { x : X | incl a x ≠ 0 } ∧ IsCompact { x : X | incl a x ≠ 0 }
  /-- Condition (3): the sets `{ x | (incl a) x ≠ 0 }`, `a ∈ A`, form a basis for the
  topology on `X`. -/
  d_isTopologicalBasis :
    TopologicalSpace.IsTopologicalBasis
      { U : Set X | ∃ a : A, U = { x : X | incl a x ≠ 0 } }


end

section
/- Natural language: Let $(X,A,f)$ be a geometric spring in the sense of \autoref{def:Spring}.
   Define
   $$\mathrm{TripleOfSpring}(X,A,f):=(X,\{A/(f\,x)\}_{x\in{X}},A),$$
   where each $A/(f\,x)$ is an integral domain because $(f\,x)$ is a prime ideal of $A$, and $A$ is
   identified with a subring of $\Pi_{x\in{X}}{A/(f\,x)}$ via the evaluation
   $a\mapsto(x\mapsto{a+(f\,x)})$ from \autoref{def:SpringEval}. (The map is injective: if $a(x)=0$
   for all $x\in{X}$, then
   $a\in\bigcap_{x\in{X}}(f\,x)=\bigcap_{\mathfrak{p}\in{f(X)}}\mathfrak{p}$, which is contained in
   $\bigcap_{\mathfrak{p}\in{Spec(A)}}\mathfrak{p}=\mathrm{nil}(A)=\{0\}$ by the density of $f(X)$
   and the reducedness of $A$.) The well-formedness as a spring triple in the sense of
   \autoref{def:SpringTriple} is justified as follows. The first condition of
   \autoref{SpringConditions} clearly holds: the map $A\rightarrow{A/(f\,x)}$ is surjective. For any
   $a\in{A}$, the set $d(a)=\{x\in{X}|a(x)\neq{0}\}=f^{-1}(D(a))$ is open and compact in $X$,
   because $D(a)$ is compact open in $Spec(A)$ and $f$ is a topological embedding into $Spec(A)$
   whose image is a patch (and so $f$ is a spectral map by
   \autoref{lem:SpringEmbedding_isSpectralMap}). Moreover, since the $D(a)$'s form a basis for the
   original topology on $Spec(A)$, the sets $f^{-1}(D(a))=d(a)$ form a basis for the topology on
   $X$, since $f$ is a topological embedding. Hence the third condition is satisfied.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Conversion: a geometric spring `s : Spring X A` gives rise to a spring triple with
`Ax x := A ⧸ (s.toFun x).asIdeal`. The embedding `incl` is the product of residue maps;
the three SpringConditions hold by combining `SpringEmbedding_isSpectralMap` with
`PrimeSpectrum.isCompact_basicOpen` and the basic-opens basis. -/
noncomputable def TripleOfSpring {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A) :
    @SpringTriple X A (fun x => A ⧸ (s.toFun x).asIdeal) _ _ _
      (fun _ => Ideal.Quotient.commRing _)
      (fun _ => Ideal.Quotient.isDomain _) where
  incl := Pi.ringHom (fun x => Ideal.Quotient.mk (s.toFun x).asIdeal)
  incl_injective := by
    intro a b hab
    have hmem : ∀ x : X, a - b ∈ (s.toFun x).asIdeal := by
      intro x
      have hx : Ideal.Quotient.mk (s.toFun x).asIdeal a
                  = Ideal.Quotient.mk (s.toFun x).asIdeal b :=
        congrArg (fun f => f x) hab
      have hz : Ideal.Quotient.mk (s.toFun x).asIdeal (a - b) = 0 := by
        have hsub :
            Ideal.Quotient.mk (s.toFun x).asIdeal a
              - Ideal.Quotient.mk (s.toFun x).asIdeal b = 0 := sub_eq_zero.mpr hx
        simpa using hsub
      exact (Ideal.Quotient.eq_zero_iff_mem).1 hz
    have hcl : (Set.range s.toFun) ⊆ PrimeSpectrum.zeroLocus ({a - b} : Set A) := by
      rintro _ ⟨x, rfl⟩
      exact (PrimeSpectrum.mem_zeroLocus _ _).2 (by simpa using hmem x)
    have hcl' : closure (Set.range s.toFun)
                  ⊆ PrimeSpectrum.zeroLocus ({a - b} : Set A) :=
      closure_minimal hcl (PrimeSpectrum.isClosed_zeroLocus _)
    have hAll : ∀ p : PrimeSpectrum A, a - b ∈ p.asIdeal := by
      intro p
      have hp : p ∈ PrimeSpectrum.zeroLocus ({a - b} : Set A) := by
        apply hcl'
        rw [s.isDense.closure_eq]; trivial
      simpa using hp
    have hnilp : IsNilpotent (a - b) := by
      have hnr : a - b ∈ nilradical A := by
        rw [PrimeSpectrum.nilradical_eq_iInf]
        rw [Submodule.mem_iInf]
        intro p
        exact hAll p
      exact hnr
    have hzero : a - b = 0 := IsReduced.eq_zero (a - b) hnilp
    exact sub_eq_zero.mp hzero
  eval_surjective := by
    intro x
    classical
    exact Ideal.Quotient.mk_surjective
  d_isOpen_isCompact := by
    intro a
    have hSpec : IsSpectralMap s.toFun := SpringEmbedding_isSpectralMap s
    have heq : { x : X | (Pi.ringHom
                  (fun x => Ideal.Quotient.mk (s.toFun x).asIdeal) a) x ≠ 0 }
                = s.toFun ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
      ext x
      constructor
      · intro h
        -- goal: s.toFun x ∈ basicOpen a, i.e. a ∉ (s.toFun x).asIdeal
        rw [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
        intro hmem
        exact h ((Ideal.Quotient.eq_zero_iff_mem).2 hmem)
      · intro h
        -- h: s.toFun x ∈ basicOpen a; goal: mk a ≠ 0
        rw [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at h
        intro h0
        apply h
        exact (Ideal.Quotient.eq_zero_iff_mem).1 h0
    rw [heq]
    refine ⟨?_, ?_⟩
    · exact (PrimeSpectrum.basicOpen a).2.preimage hSpec.continuous
    · exact hSpec.isCompact_preimage_of_isOpen
        (PrimeSpectrum.basicOpen a).2 (PrimeSpectrum.isCompact_basicOpen a)
  d_isTopologicalBasis := by
    have hBasis :
      TopologicalSpace.IsTopologicalBasis
        (Set.preimage s.toFun ''
          (Set.range fun r : A => (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)))) :=
      (PrimeSpectrum.isTopologicalBasis_basic_opens).isInducing
        s.isEmbedding.toIsInducing
    convert hBasis using 2
    ext U
    constructor
    · rintro ⟨a, rfl⟩
      refine ⟨(PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)),
        ⟨a, rfl⟩, ?_⟩
      ext x
      constructor
      · intro h
        -- h: x ∈ s.toFun ⁻¹' basicOpen a; goal: mk a ≠ 0
        rw [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at h
        intro h0
        apply h
        exact (Ideal.Quotient.eq_zero_iff_mem).1 h0
      · intro h
        -- h: mk a ≠ 0; goal: s.toFun x ∈ basicOpen a
        rw [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
        intro hmem
        apply h
        exact (Ideal.Quotient.eq_zero_iff_mem).2 hmem
    · rintro ⟨V, ⟨a, rfl⟩, rfl⟩
      refine ⟨a, ?_⟩
      ext x
      constructor
      · intro h
        -- h: x ∈ s.toFun ⁻¹' basicOpen a; goal: mk a ≠ 0
        rw [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at h
        intro h0
        apply h
        exact (Ideal.Quotient.eq_zero_iff_mem).1 h0
      · intro h
        rw [Set.mem_preimage, SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
        intro hmem
        apply h
        exact (Ideal.Quotient.eq_zero_iff_mem).2 hmem


end

section
/- Natural language: Let $X$ be a spectral space, $\{A_x\}_{x\in X}$ a family of integral domains,
   and $A\subseteq\prod_{x\in X}A_x$ a subring satisfying the three conditions of
   \autoref{SpringConditions}. Then $A$ is reduced (its nilradical is $\{0\}$).
   Suppose $a\in A$ is nilpotent: $a^n=0$ for some $n\geq 1$. For every $x\in X$, $a(x)^n=a^n(x)=0$
   in $A_x$. Since $A_x$ is an integral domain, $a(x)=0$. So $a(x)=0$ for all $x\in X$. Because $A$
   is a subring of $\prod_{x\in X}A_x$, the inclusion $A\hookrightarrow\prod_{x\in X}A_x$ is
   injective, hence $a=0$. So the nilradical is $\{0\}$, i.e.\ $A$ is reduced (\texttt{IsReduced},
   characterised by \texttt{nilradical\_eq\_bot\_iff}). (Automation hint: \texttt{IsReduced.mk},
   \texttt{Pi.eval\_injective}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring triple `t : SpringTriple X A Ax`, the ring `A` is reduced. -/
lemma springConditions_isReduced {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) : IsReduced A := by

  exact isReduced_of_injective t.incl t.incl_injective


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$ and $x \in X$,
   the \underline{kernel ideal at $x$} is the ideal $\{a \in A \mid (t.\mathrm{incl}\,a)\,x = 0\}$
   of $A$. This is the concrete data underlying the prime ideal at $x$ in the canonical map $\Phi :
   X \to \mathrm{Spec}(A)$ of a spring triple. The ideal axioms follow because $a \mapsto
   (t.\mathrm{incl}\,a)\,x$ is a ring homomorphism (the composition of $t.\mathrm{incl} : A \to
   \prod_x A_x$ with the $x$-projection), so its kernel is automatically a (two-sided) ideal.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring triple `t : SpringTriple X A Ax` and `x : X`, the kernel ideal at `x`
is `{a ∈ A | (t.incl a) x = 0}`, presented as the kernel of the ring homomorphism
`(Pi.evalRingHom Ax x).comp t.incl : A →+* Ax x`. -/
def springConditions_kernelIdeal {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (x : X) : Ideal A :=
  RingHom.ker ((Pi.evalRingHom Ax x).comp t.incl)


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$ and $x \in X$,
   the kernel ideal $\mathrm{springConditions\_kernelIdeal}\,t\,x$ is a prime ideal of $A$.
   The kernel ideal is the kernel of the ring homomorphism $\mathrm{ev}_x : A \to A_x$, $a \mapsto
   (t.\mathrm{incl}\,a)\,x$ (composition of $t.\mathrm{incl}$ with the $x$-projection). Since $A_x$
   is an integral domain, the kernel is a prime ideal: if $bc \in \mathrm{ker}$, then $b(x) c(x) =
   0$ in $A_x$, so $b(x) = 0$ or $c(x) = 0$, i.e.\ $b \in \mathrm{ker}$ or $c \in \mathrm{ker}$.
   Automation hint: \texttt{Ideal.IsPrime.mk}, \texttt{eq\_zero\_or\_eq\_zero\_of\_mul\_eq\_zero}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring triple `t : SpringTriple X A Ax` and `x : X`, the kernel ideal at `x`
is prime: it is the kernel of `(Pi.evalRingHom Ax x).comp t.incl : A →+* Ax x`, and
`Ax x` is an integral domain. -/
lemma springConditions_kernelIdeal_isPrime {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (x : X) :
    (springConditions_kernelIdeal t x).IsPrime := by

  exact RingHom.ker_isPrime _


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$, the
   \underline{canonical map} $\Phi_t : X \to \mathrm{Spec}(A)$ sends $x$ to the prime ideal $\{a \in
   A \mid (t.\mathrm{incl}\,a)\,x = 0\}$, i.e.\ to the bundle $\langle
   \mathrm{springConditions\_kernelIdeal}\,t\,x,\
   \mathrm{springConditions\_kernelIdeal\_isPrime}\,t\,x\rangle$. This is a concrete, computable
   definition (no \texttt{Classical.choose}); the four properties of $\Phi_t$ required by
   \autoref{def:Spring} (embedding, patch image, dense image, plus the
   kernel-equals-the-prime-at-$x$ characterisation) are split out as separate lemmas
   \texttt{springConditions\_Phi\_asIdeal}, \texttt{\_isEmbedding}, \texttt{\_isPatch},
   \texttt{\_isDense}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The canonical map `Φ_t : X → PrimeSpectrum A` of a spring triple `t : SpringTriple X A Ax`:
it sends `x` to the prime ideal `springConditions_kernelIdeal t x = {a | (t.incl a) x = 0}`,
witnessed as prime by `springConditions_kernelIdeal_isPrime`. This is a concrete,
computable definition (no `Classical.choose`). -/
def springConditions_Phi {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (x : X) : PrimeSpectrum A :=
  ⟨springConditions_kernelIdeal t x, springConditions_kernelIdeal_isPrime t x⟩


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$ and $x \in X$,
   $(\mathrm{springConditions\_Phi}\,t\,x).\mathrm{asIdeal} =
   \mathrm{springConditions\_kernelIdeal}\,t\,x$. In particular,
   $(\mathrm{springConditions\_Phi}\,t\,x).\mathrm{asIdeal} : \mathrm{Set}\,A = \{a \in A \mid
   (t.\mathrm{incl}\,a)\,x = 0\}$.
   By definition of \texttt{springConditions\_Phi}: its first projection is exactly
   \texttt{springConditions\_kernelIdeal\,t\,x}. Hence the equality holds by \texttt{rfl}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The underlying prime ideal of `springConditions_Phi t x` is
`springConditions_kernelIdeal t x`, by definition. -/
lemma springConditions_Phi_asIdeal {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (x : X) :
    (springConditions_Phi t x).asIdeal = springConditions_kernelIdeal t x := by

  rfl


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a triple as in \autoref{SpringConditions}. Then for
   every $a\in A$, $d(a)=\Phi^{-1}(D(a))$, where $D(a)\subseteq\mathrm{Spec}(A)$ is the basic open
   associated to $a$ (\texttt{PrimeSpectrum.basicOpen}) and $\Phi$ is the canonical map
   (\autoref{def:Phi}).
   Pointwise: $x\in d(a)\iff a(x)\neq 0\iff a\notin\{b\in A\mid b(x)=0\}=\Phi(x)\iff\Phi(x)\in
   D(a)\iff x\in\Phi^{-1}(D(a))$. The middle equivalence uses the definition of basic open
   (\texttt{PrimeSpectrum.mem\_basicOpen}: $\mathfrak{p}\in D(a)\iff a\notin\mathfrak{p}$).
   (Automation hint: \texttt{Set.ext}, \texttt{PrimeSpectrum.mem\_basicOpen}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring triple `t : SpringTriple X A Ax`, `a : A`, and any map
`Φ : X → PrimeSpectrum A` whose prime ideal at `x` is exactly the kernel of
evaluation at `x`, the equality `d(a) = Φ⁻¹(D(a))` holds, where
`d(a) := { x | (t.incl a) x ≠ 0 }` and `D(a) := PrimeSpectrum.basicOpen a`. -/
lemma springConditions_d_eq_preimage_basicOpen {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax)
    (Φ : X → PrimeSpectrum A)
    (hΦ : ∀ x : X, ((Φ x).asIdeal : Set A) = { a : A | t.incl a x = 0 })
    (a : A) :
    { x : X | t.incl a x ≠ 0 } = Φ ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by

  ext x
  simp only [Set.mem_setOf_eq, Set.mem_preimage, SetLike.mem_coe,
    PrimeSpectrum.mem_basicOpen, ne_eq]
  constructor
  · intro hx hmem
    apply hx
    have h_carrier : ((Φ x).asIdeal : Set A) = { b : A | t.incl b x = 0 } := hΦ x
    have : a ∈ ({ b : A | t.incl b x = 0 } : Set A) := by
      rw [← h_carrier]; exact hmem
    exact this
  · intro hnotin hx
    apply hnotin
    have h_carrier : ((Φ x).asIdeal : Set A) = { b : A | t.incl b x = 0 } := hΦ x
    show a ∈ (Φ x).asIdeal
    have : a ∈ ((Φ x).asIdeal : Set A) := by
      rw [h_carrier]; exact hx
    exact this


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$, the canonical
   map $\mathrm{springConditions\_Phi}\,t : X \to \mathrm{Spec}(A)$ is a topological embedding.
   Use \texttt{Topology.IsEmbedding.mk} (= injective + inducing).

   \textbf{Injectivity.} Suppose $\mathrm{springConditions\_Phi}\,t\,x =
   \mathrm{springConditions\_Phi}\,t\,y$. Their underlying prime ideals coincide, so by
   \texttt{springConditions\_Phi\_asIdeal} the kernels at $x$ and $y$ coincide. For every $a \in A$,
   $x \in d(a) \iff (t.\mathrm{incl}\,a)\,x \ne 0 \iff a \notin \mathrm{ker}_x = \mathrm{ker}_y \iff
   y \in d(a)$. By condition (3) of \texttt{SpringTriple} (the $d(a)$'s form a basis), every open
   set of $X$ containing $x$ contains $y$ and vice versa. $X$ is $T_0$ (it is spectral), so $x = y$.
   (Automation hint: \texttt{TopologicalSpace.IsTopologicalBasis.mem\_nhds\_iff},
   \texttt{T0Space.t0}, \texttt{Inseparable}.)

   \textbf{Inducing.} Apply \texttt{aux:springConditions\_d\_eq\_preimage\_basicOpen} (instantiated
   at $\Phi := \mathrm{springConditions\_Phi}\,t$ with hypothesis given by
   \texttt{springConditions\_Phi\_asIdeal}): for every $a \in A$, $\{x \mid (t.\mathrm{incl}\,a)\,x
   \ne 0\} = (\mathrm{springConditions\_Phi}\,t)^{-1}(D(a))$. The original topology on $X$ has the
   $\{d(a)\}$'s as basis (condition 3); the induced topology via $\mathrm{springConditions\_Phi}\,t$
   has the $\{\Phi^{-1}(D(a))\}$'s as basis since $\{D(a)\}$ is a basis for $\mathrm{Spec}(A)$
   (\texttt{PrimeSpectrum.isTopologicalBasis\_basic\_opens}). By the equality these bases coincide;
   the inducing condition follows. Combined with injectivity, this gives
   \texttt{Topology.IsEmbedding}. (Automation hint:
   \texttt{TopologicalSpace.IsTopologicalBasis.isInducing}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The canonical map `springConditions_Phi t : X → PrimeSpectrum A` of a spring triple
is a topological embedding. -/
lemma springConditions_Phi_isEmbedding {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) :
    Topology.IsEmbedding (springConditions_Phi t) := by

  set Φ : X → PrimeSpectrum A := springConditions_Phi t with hΦ_def
  have hΦ_asIdeal : ∀ x : X, ((Φ x).asIdeal : Set A) = { a : A | t.incl a x = 0 } := by
    intro x
    rw [hΦ_def, springConditions_Phi_asIdeal t x]
    ext a
    simp [springConditions_kernelIdeal, RingHom.mem_ker]
  have hd : ∀ a : A,
      { x : X | t.incl a x ≠ 0 } = Φ ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
    intro a
    exact springConditions_d_eq_preimage_basicOpen t Φ hΦ_asIdeal a
  refine Topology.IsEmbedding.mk ?_ ?_
  · -- inducing
    refine Topology.IsInducing.mk ?_
    have hX_basis := t.d_isTopologicalBasis
    have hY_basis :
        TopologicalSpace.IsTopologicalBasis
          (Set.range fun r : A =>
            (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A))) :=
      PrimeSpectrum.isTopologicalBasis_basic_opens
    -- tX = generateFrom { d(a) | a ∈ A }
    rw [hX_basis.eq_generateFrom]
    -- The Y topology equals generateFrom of basic opens (as Sets).
    have hY_eq :
        PrimeSpectrum.zariskiTopology =
          TopologicalSpace.generateFrom
            (Set.range fun r : A =>
              (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A))) :=
      hY_basis.eq_generateFrom
    rw [hY_eq, induced_generateFrom_eq]
    -- Now both sides are generateFrom; show the bases agree.
    congr 1
    ext U
    constructor
    · rintro ⟨a, rfl⟩
      exact ⟨_, ⟨a, rfl⟩, (hd a).symm⟩
    · rintro ⟨V, ⟨a, rfl⟩, rfl⟩
      exact ⟨a, hd a⟩
  · -- injective
    intro x y hxy
    have h_kernel : (Φ x).asIdeal = (Φ y).asIdeal := by rw [hxy]
    have h_kernel_set : ((Φ x).asIdeal : Set A) = ((Φ y).asIdeal : Set A) := by rw [h_kernel]
    rw [hΦ_asIdeal x, hΦ_asIdeal y] at h_kernel_set
    have h_d : ∀ a : A, x ∈ { z : X | t.incl a z ≠ 0 } ↔ y ∈ { z : X | t.incl a z ≠ 0 } := by
      intro a
      simp only [Set.mem_setOf_eq, ne_eq]
      have hxA : (t.incl a x = 0) ↔ (t.incl a y = 0) := by
        have := Set.ext_iff.mp h_kernel_set a
        simpa using this
      tauto
    have h_insep : Inseparable x y := by
      rw [inseparable_iff_forall_isOpen]
      intro s hs
      constructor
      · intro hx
        rcases t.d_isTopologicalBasis.mem_nhds_iff.mp (hs.mem_nhds hx)
          with ⟨U, ⟨a, rfl⟩, hxU, hUs⟩
        exact hUs ((h_d a).mp hxU)
      · intro hy
        rcases t.d_isTopologicalBasis.mem_nhds_iff.mp (hs.mem_nhds hy)
          with ⟨U, ⟨a, rfl⟩, hyU, hUs⟩
        exact hUs ((h_d a).mpr hyU)
    have hT0 : T0Space X := SpectralSpace.toT0Space
    exact hT0.t0 h_insep


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$, the image of
   the canonical map is a patch in $\mathrm{Spec}(A)$, i.e.\
   $\mathrm{range}(\mathrm{springConditions\_Phi}\,t)$ is closed in the patch topology on
   $\mathrm{Spec}(A)$.
   By \texttt{aux:springConditions\_Phi\_isEmbedding}, the canonical map $\Phi_t :=
   \mathrm{springConditions\_Phi}\,t$ is a topological embedding. Moreover, $\Phi_t$ is a spectral
   map: for any compact open $U \subseteq \mathrm{Spec}(A)$, write $U = \bigcup_{a \in S} D(a)$ for
   a finite $S \subseteq A$; then $\Phi_t^{-1}(U) = \bigcup_{a \in S}\{x \mid
   (t.\mathrm{incl}\,a)\,x \ne 0\}$ by \texttt{aux:springConditions\_d\_eq\_preimage\_basicOpen}, a
   finite union of compact opens by \texttt{SpringTriple.d\_isOpen\_isCompact}, hence compact open.
   Continuity comes from \texttt{Topology.IsEmbedding.continuous}. Together this gives
   \texttt{IsSpectralMap}.

   By SectionTwo's \texttt{SpecImPat}, applied to the spectral map $\Phi_t$ between spectral spaces
   $X$ and $\mathrm{Spec}(A)$, $\mathrm{range}(\Phi_t)$ is closed in the patch topology on
   $\mathrm{Spec}(A)$. (Note: \texttt{Set.range\,$\Phi_t$ = $\Phi_t$(univ)} and $\mathrm{univ}$ is
   patch-closed in $X$ via the SectionOne patch topology being a refinement of the original, so
   \texttt{SpecImPat} applies.) (Automation hint: \texttt{SpecImPat}, \texttt{IsSpectralMap.mk} or
   \texttt{SpecMapIff.mpr}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The image of the canonical map `springConditions_Phi t : X → PrimeSpectrum A` is
closed in the patch topology on `PrimeSpectrum A`. -/
lemma springConditions_Phi_isPatch {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) :
    @IsClosed _ (patchTopology (PrimeSpectrum A)) (Set.range (springConditions_Phi t)) := by

  set Φ : X → PrimeSpectrum A := springConditions_Phi t with hΦ_def
  have hΦ_asIdeal : ∀ x : X, ((Φ x).asIdeal : Set A) = { a : A | t.incl a x = 0 } := by
    intro x
    rw [hΦ_def, springConditions_Phi_asIdeal t x]
    ext a
    simp [springConditions_kernelIdeal, RingHom.mem_ker]
  have hd : ∀ a : A,
      { x : X | t.incl a x ≠ 0 } = Φ ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)) := by
    intro a
    exact springConditions_d_eq_preimage_basicOpen t Φ hΦ_asIdeal a
  -- Show Φ is a spectral map.
  have h_emb : Topology.IsEmbedding Φ := springConditions_Phi_isEmbedding t
  have h_cont : Continuous Φ := h_emb.continuous
  have h_spec : IsSpectralMap Φ := by
    refine IsSpectralMap.mk h_cont ?_
    intro U hU_open hU_cpt
    -- Write U as a finite union of basic opens.
    obtain ⟨S, hSfin, hSU⟩ :=
      eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
        (fun a : A => (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A)))
        PrimeSpectrum.isTopologicalBasis_basic_opens U hU_cpt hU_open
    rw [hSU]
    rw [Set.preimage_iUnion₂]
    -- Each preimage Φ⁻¹(D(a)) = d(a) = {x | t.incl a x ≠ 0}, which is open and compact.
    refine hSfin.isCompact_biUnion ?_
    intro a _
    have h_eq : Φ ⁻¹' (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
              = { x : X | t.incl a x ≠ 0 } := (hd a).symm
    rw [h_eq]
    exact (t.d_isOpen_isCompact a).2
  -- Apply SpecImPat.
  exact SpecImPat h_spec


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$, the image of
   the canonical map is dense in $\mathrm{Spec}(A)$ (in the original Zariski topology).
   Use \texttt{TopologicalSpace.IsTopologicalBasis.dense\_iff} with the basic-open basis
   (\texttt{PrimeSpectrum.isTopologicalBasis\_basic\_opens}): it suffices to show that for every
   nonempty $D(a) \subseteq \mathrm{Spec}(A)$, there is some $x \in X$ with
   $\mathrm{springConditions\_Phi}\,t\,x \in D(a)$.

   Suppose $D(a)$ is nonempty. Then $a$ is not nilpotent (since $D(a) = \emptyset \iff a \in
   \mathrm{nilradical}\,A$ via \texttt{PrimeSpectrum.basicOpen\_eq\_bot\_iff} or equivalent). By
   \texttt{SpringTriple.incl\_injective}, $t.\mathrm{incl} : A \to \prod_x A_x$ is injective. Since
   each $A_x$ is an integral domain (hence reduced), the product $\prod_x A_x$ has its nilradical
   detected pointwise: $a$ is not nilpotent in $A$ implies some $(t.\mathrm{incl}\,a)\,x$ is nonzero
   (else $a$ would lie in the kernel of $t.\mathrm{incl}$ shifted by nilpotents, contradicting
   injectivity). So there is $x \in X$ with $(t.\mathrm{incl}\,a)\,x \ne 0$, i.e.\ $a \notin
   \mathrm{springConditions\_kernelIdeal}\,t\,x =
   (\mathrm{springConditions\_Phi}\,t\,x).\mathrm{asIdeal}$ (by
   \texttt{springConditions\_Phi\_asIdeal}). Hence $\mathrm{springConditions\_Phi}\,t\,x \in D(a)$
   by \texttt{PrimeSpectrum.mem\_basicOpen}.

   (Automation hint: \texttt{TopologicalSpace.IsTopologicalBasis.dense\_iff},
   \texttt{PrimeSpectrum.mem\_basicOpen}, contrapositive on injectivity, \texttt{IsDomain} on
   $A_x$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The image of the canonical map `springConditions_Phi t : X → PrimeSpectrum A` is
dense in `PrimeSpectrum A` (in the original Zariski topology). -/
lemma springConditions_Phi_isDense {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) :
    Dense (Set.range (springConditions_Phi t)) := by

  set Φ : X → PrimeSpectrum A := springConditions_Phi t with hΦ_def
  have hΦ_asIdeal : ∀ x : X, ((Φ x).asIdeal : Set A) = { a : A | t.incl a x = 0 } := by
    intro x
    rw [hΦ_def, springConditions_Phi_asIdeal t x]
    ext a
    simp [springConditions_kernelIdeal, RingHom.mem_ker]
  rw [(PrimeSpectrum.isTopologicalBasis_basic_opens).dense_iff]
  rintro U ⟨a, rfl⟩ hUne
  -- Goal: (↑(D a) ∩ Set.range Φ).Nonempty.
  -- Strategy: if t.incl a x ≠ 0 for some x, then Φ x ∈ D a.
  by_cases h_ex : ∃ x : X, t.incl a x ≠ 0
  · obtain ⟨x, hx⟩ := h_ex
    refine ⟨Φ x, ?_, x, rfl⟩
    -- Φ x ∈ D(a) means a ∉ (Φ x).asIdeal.
    show Φ x ∈ (PrimeSpectrum.basicOpen a : Set (PrimeSpectrum A))
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
    intro hmem
    have h_carrier : ((Φ x).asIdeal : Set A) = { b : A | t.incl b x = 0 } := hΦ_asIdeal x
    have : a ∈ ({ b : A | t.incl b x = 0 } : Set A) := by
      rw [← h_carrier]; exact hmem
    exact hx this
  · -- No such x: t.incl a = 0 ⇒ a = 0 ⇒ D(a) = ⊥, contradicting nonemptiness.
    push_neg at h_ex
    have h_incl_zero : t.incl a = 0 := by
      funext x
      simpa using h_ex x
    have h_a_zero : a = 0 := by
      have h0 : t.incl 0 = 0 := map_zero _
      exact t.incl_injective (by rw [h_incl_zero, h0])
    exfalso
    obtain ⟨p, hp⟩ := hUne
    rw [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hp
    apply hp
    rw [h_a_zero]
    exact p.asIdeal.zero_mem


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a spring triple. Define
   $$\mathrm{SpringOfTriple}(X,\{A_x\},A):=(X,A,\Phi),$$
   which is a geometric spring in the sense of \autoref{def:Spring} with embedding $f:=\Phi$ (the
   canonical map from \autoref{def:Phi}). The four conditions required by \autoref{def:Spring} ---
   that $A$ is reduced, that $\Phi$ is a topological embedding, that $\Phi(X)$ is a patch in
   $Spec(A)$, and that $\Phi(X)$ is dense in $Spec(A)$ --- are exactly the content of
   \autoref{SpringConditions}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Conversion: a spring triple `t : SpringTriple X A Ax` gives rise to a geometric
spring (in the sense of `Spring`) with embedding the canonical map
`springConditions_Phi t : X → PrimeSpectrum A`, `x ↦ ⟨{a | (t.incl a) x = 0}, _⟩`.
The four conditions required by `Spring` — that `A` is reduced, that `Φ` is a
topological embedding, that `Φ(X)` is a patch in `PrimeSpectrum A`, and that
`Φ(X)` is dense — are supplied by `springConditions_isReduced`,
`springConditions_Phi_isEmbedding`, `springConditions_Phi_isPatch`, and
`springConditions_Phi_isDense` respectively. -/
def SpringOfTriple {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) :
    haveI : IsReduced A := springConditions_isReduced t
    Spring X A :=
  haveI : IsReduced A := springConditions_isReduced t
  { toFun := springConditions_Phi t
    isEmbedding := springConditions_Phi_isEmbedding t
    isPatch := springConditions_Phi_isPatch t
    isDense := springConditions_Phi_isDense t }


end

section
/- Natural language: Let $(X,\{A_x\},A)$ be a triple consisting of a spectral space $X$, a family of
   integral domains $\{A_x\}_{x\in{X}}$, and a subring $A\subseteq\Pi_{x\in{X}}A_x$ satisfying the
   three conditions stated in \autoref{SpringConditions}. The map
   $$\Phi:X\rightarrow{Spec(A)},\qquad x\mapsto\{a\in{A}|a(x)=0\}$$
   is the canonical map of $X$ into the prime spectrum of $A$. By \autoref{SpringConditions}, $\Phi$
   is a topological embedding, $\Phi(X)$ is a dense patch in $Spec(A)$, and $\Phi$ is a spectral
   map.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The canonical map of a spring into the prime spectrum:
`Phi s x = (s.toFun x : PrimeSpectrum A)`, whose underlying prime ideal is
`{a ∈ A | a(x) = 0}`. -/
def Phi {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A) (x : X) : PrimeSpectrum A :=
  s.toFun x


end

section
/- Natural language: A spring $(X,A,f)$ is \underline{affine} if the embedding $f$ is surjective;
   equivalently, $f(X)=Spec(A)$, or $\mathrm{Set.range}\,f=\mathrm{Set.univ}$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- A spring is affine if its embedding `s.toFun : X → PrimeSpectrum A` is surjective. -/
def AffineSpring {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A) : Prop :=
  Function.Surjective s.toFun


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$ and $x \in X$,
   there is a ring isomorphism $A / \mathrm{springConditions\_kernelIdeal}\,t\,x \xrightarrow{\sim}
   A_x$ induced by evaluation at $x$.
   The evaluation $\mathrm{ev}_x : A \to A_x$, $a \mapsto (t.\mathrm{incl}\,a)\,x$ is a ring
   homomorphism (composition of $t.\mathrm{incl}$ with the $x$-projection). Its kernel is exactly
   $\mathrm{springConditions\_kernelIdeal}\,t\,x$ by definition. By condition (1) of
   \texttt{SpringTriple} (\texttt{eval\_surjective}), $\mathrm{ev}_x$ is surjective onto $A_x$. The
   first isomorphism theorem (\texttt{RingHom.quotientKerEquivOfSurjective}) yields the desired
   isomorphism. (Automation hint: \texttt{Nonempty.intro (RingHom.quotientKerEquivOfSurjective ev\_x
   ev\_x\_surj)}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spring triple `t : SpringTriple X A Ax` and `x : X`, there is a ring
isomorphism `(A ⧸ springConditions_kernelIdeal t x) ≃+* Ax x` induced by evaluation
at `x`, coming from the first isomorphism theorem applied to the surjective ring
homomorphism `(Pi.evalRingHom Ax x).comp t.incl : A →+* Ax x`. -/
lemma springConditions_quotient_iso {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (x : X) :
    Nonempty ((A ⧸ springConditions_kernelIdeal t x) ≃+* Ax x) := by

  exact ⟨RingHom.quotientKerEquivOfSurjective (t.eval_surjective x)⟩


end

section
/- Natural language: For a spring triple $t : \mathrm{SpringTriple}\,X\,A\,\{A_x\}$ and $x \in X$,
   the carrier of the prime ideal at $x$ is
   $((\mathrm{springConditions\_Phi}\,t\,x).\mathrm{asIdeal} : \mathrm{Set}\,A) = \{a \in A \mid
   (t.\mathrm{incl}\,a)\,x = 0\}$. This packages the two-step rewrite
   \texttt{springConditions\_Phi\_asIdeal} + \texttt{springConditions\_kernelIdeal} into one named
   lemma, since this is the form callers actually need.
   By \texttt{springConditions\_Phi\_asIdeal},
   $(\mathrm{springConditions\_Phi}\,t\,x).\mathrm{asIdeal} =
   \mathrm{springConditions\_kernelIdeal}\,t\,x$. The latter is the kernel of
   $(\mathrm{Pi.evalRingHom}\,A_x\,x).\mathrm{comp}\,t.\mathrm{incl}$, so its set carrier is $\{a
   \mid ((\mathrm{Pi.evalRingHom}\,A_x\,x).\mathrm{comp}\,t.\mathrm{incl})\,a = 0\} = \{a \mid
   (t.\mathrm{incl}\,a)\,x = 0\}$ by definition of \texttt{Pi.evalRingHom} and composition. Conclude
   by \texttt{ext} and \texttt{simp [springConditions\_kernelIdeal, RingHom.mem\_ker]}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The carrier of the prime ideal at `x` in the canonical map of a spring triple
is `{a ∈ A | (t.incl a) x = 0}`. Packages `springConditions_Phi_asIdeal` together
with the definition of `springConditions_kernelIdeal` into the form callers need
when working with the canonical map's prime ideal pointwise. -/
lemma springConditions_Phi_carrier {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (t : SpringTriple X A Ax) (x : X) :
    ((springConditions_Phi t x).asIdeal : Set A) = { a : A | t.incl a x = 0 } := by

  rw [springConditions_Phi_asIdeal]
  ext a
  simp [springConditions_kernelIdeal, RingHom.mem_ker]


end

section
/- Natural language: Let $A$ be a commutative ring. The sets of the form $Z(a)\cup\bigcup_{b\in
   B}D(b)$, where $a\in A$ and $B\subseteq A$ is finite (and $Z(a)=\{I\in\mathrm{Spec}(A)\mid a\in
   I\}$, $D(b)$ is the basic open associated to $b$), form a closed basis for the patch topology on
   $\mathrm{Spec}(A)$ (the SectionOne \texttt{patchTopology}). Equivalently, every patch-closed
   subset of $\mathrm{Spec}(A)$ is an intersection of sets of this form.
   The patch topology on $\mathrm{Spec}(A)$ is generated by the original Zariski-closed sets
   together with the compact open sets (SectionOne's \texttt{patchSubbasis} /
   \texttt{patchTopology}). Closure under finite union of subbasis members produces a basis; the
   closed sets are intersections.

   \textbf{Step 1 (each $Z(a)\cup\bigcup_{b\in B}D(b)$ is patch-closed).} $Z(a)$ is closed in the
   original Zariski topology, hence in the (finer) patch topology. Each $D(b)$ is a basic open and
   is compact (\texttt{PrimeSpectrum.isCompact\_basicOpen}); compact opens are by construction in
   the patch subbasis as closed sets (every compact open is also patch-closed). A finite union of
   patch-closed sets is patch-closed.

   \textbf{Step 2 (every patch-closed set is such an intersection).} Any Zariski-closed set is
   $\bigcap_a Z(a)$, and any compact open is a finite union $\bigcup_{b\in B}D(b)$. A patch-closed
   set is an intersection of sets of the form $Z(a)\cup\bigcup_{b\in B}D(b)$, since each
   subbasis-closed set is captured by taking either $B=\varnothing$ (giving $Z(a)$) or $a=1$ (so
   $Z(1)=\varnothing$, giving $\bigcup_b D(b)$).

   \textbf{Step 3 (closure under finite union).} For two sets $Z(a_1)\cup\bigcup_{b\in B_1}D(b)$ and
   $Z(a_2)\cup\bigcup_{b\in B_2}D(b)$, their union is $Z(a_1 a_2)\cup\bigcup_{b\in B_1\cup B_2}D(b)$
   using $Z(a_1)\cup Z(a_2)=Z(a_1 a_2)$ (\texttt{PrimeSpectrum.zeroLocus\_singleton\_mul} or
   pointwise: $a_1 a_2\in I\iff a_1\in I\lor a_2\in I$ in a prime ideal). So the proposed family is
   closed under finite union.

   Combining Steps 1--3 with the definition of patch topology gives the claim. (Automation hint:
   \texttt{TopologicalSpace.IsTopologicalBasis} formulated on the closed-set lattice.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a commutative ring `A`, the family of complements of sets of the form
`Z(a) ∪ ⋃_{b ∈ B} D(b)`, where `a : A` and `B : Finset A`, forms a basis for the
patch topology on `PrimeSpectrum A`. Here `Z(a) = PrimeSpectrum.zeroLocus {a}`
and `D(b) = PrimeSpectrum.basicOpen b`.  Equivalently, the sets
`Z(a) ∪ ⋃_{b ∈ B} D(b)` form a closed basis for the patch topology. -/
lemma patchTopology_closedBasis_zeroLocus_union_basicOpens (A : Type*) [CommRing A] :
    @TopologicalSpace.IsTopologicalBasis (PrimeSpectrum A)
      (patchTopology (PrimeSpectrum A))
      { U : Set (PrimeSpectrum A) | ∃ (a : A) (B : Finset A),
        U = (PrimeSpectrum.zeroLocus ({a} : Set A)
              ∪ ⋃ b ∈ (B : Set A), (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)))ᶜ } := by

  -- Abbreviate the family.
  set F : Set (Set (PrimeSpectrum A)) :=
    { U : Set (PrimeSpectrum A) | ∃ (a : A) (B : Finset A),
      U = (PrimeSpectrum.zeroLocus ({a} : Set A)
            ∪ ⋃ b ∈ (B : Set A), (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)))ᶜ }
    with hF
  -- It suffices, by `isTopologicalBasis_of_subbasis_of_finiteInter`, to show
  -- (a) `patchTopology = generateFrom F`, and (b) `F` is closed under finite intersection.
  have hgen : patchTopology (PrimeSpectrum A) = TopologicalSpace.generateFrom F := by
    refine le_antisymm ?_ ?_
    · -- patchTopology ≤ generateFrom F : every F-element is patch-open
      apply le_generateFrom
      rintro U ⟨a, B, rfl⟩
      -- (Z({a}) ∪ ⋃ D(b))ᶜ = D(a) ∩ V(B) where D(a) and V(B) are patch-open.
      rw [Set.compl_union]
      refine @IsOpen.inter (PrimeSpectrum A) (patchTopology _) _ _ ?_ ?_
      · -- D(a) = Z({a})ᶜ is compact open in Zariski, hence in patchSubbasis.
        refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
        refine Or.inl ⟨?_, ?_⟩
        · -- IsOpen[Zariski] (Z({a}))ᶜ
          exact (PrimeSpectrum.isClosed_zeroLocus _).isOpen_compl
        · -- IsCompact (Z({a}))ᶜ : it's basicOpen a.
          rw [← PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
          exact PrimeSpectrum.isCompact_basicOpen a
      · -- V(B) = (⋃_{b∈B} D(b))ᶜ, and ⋃ D(b) is compact open, so complement in patchSubbasis.
        refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
        refine Or.inr ⟨⋃ b ∈ (B : Set A), (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)),
          ?_, ?_, rfl⟩
        · -- IsOpen[Zariski] (⋃ b∈B, D(b))
          refine isOpen_biUnion ?_
          intro b _
          exact (PrimeSpectrum.basicOpen b).isOpen
        · -- IsCompact (⋃ b∈B, D(b))
          refine (B.finite_toSet).isCompact_biUnion ?_
          intro b _
          exact PrimeSpectrum.isCompact_basicOpen b
    · -- generateFrom F ≤ patchTopology : every patchSubbasis-element is open in generateFrom F
      change TopologicalSpace.generateFrom F ≤ TopologicalSpace.generateFrom (patchSubbasis _)
      apply le_generateFrom
      classical
      rintro s hs
      -- We need IsOpen[generateFrom F] s. Use TopologicalSpace.GenerateOpen.
      rcases hs with ⟨hsOpen, hsCpt⟩ | ⟨V, hVo, hVc, rfl⟩
      · -- Case A: s is compact open. Express as a finite union of basic opens.
        obtain ⟨t, ht_fin, ht_eq⟩ :=
          eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
            (fun r : A => (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)))
            PrimeSpectrum.isTopologicalBasis_basic_opens s hsCpt hsOpen
        -- t is a Set A; rewrite s = ⋃ b ∈ t, basicOpen b, each basicOpen b ∈ F.
        rw [ht_eq]
        refine @isOpen_biUnion (PrimeSpectrum A) A (TopologicalSpace.generateFrom F) _ _ ?_
        intro b _
        -- basicOpen b ∈ F via (a := b, B := ∅)
        refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
        refine ⟨b, ∅, ?_⟩
        simp [PrimeSpectrum.basicOpen_eq_zeroLocus_compl]
      · -- Case B: s = Vᶜ with V compact open.
        -- V = ⋃ b ∈ t, basicOpen b for finite t.
        obtain ⟨t, ht_fin, ht_eq⟩ :=
          eq_finite_iUnion_of_isTopologicalBasis_of_isCompact_open
            (fun r : A => (PrimeSpectrum.basicOpen r : Set (PrimeSpectrum A)))
            PrimeSpectrum.isTopologicalBasis_basic_opens V hVc hVo
        -- Then Vᶜ = (Z({1}) ∪ V)ᶜ ∈ F using Z({1}) = ∅.
        refine TopologicalSpace.isOpen_generateFrom_of_mem ?_
        refine ⟨1, ht_fin.toFinset, ?_⟩
        rw [ht_eq]
        rw [Set.Finite.coe_toFinset, PrimeSpectrum.zeroLocus_singleton_one,
            Set.empty_union]
  have hfi : FiniteInter F := by
    refine FiniteInter.mk ?_ ?_
    · -- univ ∈ F: take a = 1, B = ∅.
      refine ⟨1, ∅, ?_⟩
      simp [PrimeSpectrum.zeroLocus_singleton_one]
    · -- closed under ∩
      classical
      rintro U ⟨a₁, B₁, rfl⟩ V ⟨a₂, B₂, rfl⟩
      refine ⟨a₁ * a₂, B₁ ∪ B₂, ?_⟩
      -- (Z(a₁) ∪ U₁)ᶜ ∩ (Z(a₂) ∪ U₂)ᶜ = ((Z(a₁) ∪ Z(a₂)) ∪ (U₁ ∪ U₂))ᶜ
      rw [PrimeSpectrum.zeroLocus_singleton_mul, Finset.coe_union, Set.biUnion_union]
      ext x
      simp only [Set.mem_inter_iff, Set.mem_compl_iff, Set.mem_union]
      tauto
  exact @TopologicalSpace.isTopologicalBasis_of_subbasis_of_finiteInter
    (PrimeSpectrum A) (patchTopology (PrimeSpectrum A)) F hgen hfi


end

section
/- Natural language: Let $\mathbf{A}=(X,\{A_x\},A)$ be a spring (\autoref{def:SpringTriple}) with
   embedding $\Phi:X\to\mathrm{Spec}(A)$ (\autoref{def:Phi}). Suppose for every $a\in A$ and every
   finite subset $B\subseteq A$, $\bigcap_{b\in B}z(b)\subseteq z(a)$ implies $a\in\sqrt{(B)}$. Then
   $\mathbf{A}$ is affine (\autoref{def:AffineSpring}), i.e.\ $\Phi$ is surjective.
   By contradiction: suppose $\Phi(X)\neq\mathrm{Spec}(A)$. The plan: locate a patch-closed proper
   superset of $\Phi(X)$, read off $(a,B)$ from its description, and derive a contradiction.

   \textbf{Step 1 (patch closed basis).} The sets $Z(a)\cup\bigcup_{b\in B}D(b)$ with $a\in A$ and
   $B\subseteq A$ finite form a closed basis for the patch topology on $\mathrm{Spec}(A)$ — see
   \texttt{aux:patchTopology\_closedBasis\_zeroLocus\_union\_basicOpens}.

   \textbf{Step 2 (locate $(a,B)$).} By \texttt{lem:SpringEmbedding\_isSpectralMap} applied to the
   geometric spring $\mathrm{SpringOfTriple}(\mathbf{A})$ together with SectionTwo's
   \texttt{SpecImPat}, $\Phi(X)$ is patch-closed in $\mathrm{Spec}(A)$. Since
   $\Phi(X)\subsetneq\mathrm{Spec}(A)$, Step 1 yields $a\in A$ and a finite $B\subseteq A$ with
   $\Phi(X)\subseteq Z(a)\cup\bigcup_{b\in B}D(b)\subsetneq\mathrm{Spec}(A)$.

   \textbf{Step 3 (the hypothesis of the affine condition is satisfied for this $(a,B)$).} For every
   $c\in A$, $z(c)=\Phi^{-1}(Z(c))$: indeed $z(c)=X\setminus
   d(c)=\Phi^{-1}(\mathrm{Spec}(A)\setminus D(c))=\Phi^{-1}(Z(c))$ using
   \texttt{aux:springConditions\_d\_eq\_preimage\_basicOpen} and
   \texttt{PrimeSpectrum.basicOpen\_eq\_zeroLocus\_compl}. Now take $x\in\bigcap_{b\in B}z(b)$. Then
   $\Phi(x)\in\bigcap_{b\in B}Z(b)$, so $\Phi(x)\notin\bigcup_{b\in B}D(b)$. By Step 2 and
   $\Phi(x)\in\Phi(X)$, $\Phi(x)\in Z(a)$, i.e.\ $x\in z(a)$. Hence $\bigcap_{b\in B}z(b)\subseteq
   z(a)$.

   \textbf{Step 4 (apply the hypothesis to derive a contradiction).} By assumption,
   $a\in\sqrt{(B)}$, i.e.\ every prime ideal $I$ of $A$ containing $B$ contains $a$. We claim
   $Z(a)\cup\bigcup_{b\in B}D(b)=\mathrm{Spec}(A)$, contradicting Step 2. Given
   $I\in\mathrm{Spec}(A)$: either $B\subseteq I$, hence $a\in I$, hence $I\in Z(a)$; or some $b\in
   B$ has $b\notin I$, hence $I\in D(b)\subseteq\bigcup_{b\in B}D(b)$. (Automation hint:
   \texttt{Ideal.mem\_radical\_iff}, \texttt{by\_contra}, case split on $B\subseteq I$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Affine condition, backward direction. Let `s : Spring X A` with embedding
`Φ := s.toFun : X → PrimeSpectrum A`. Suppose for every `a : A` and every finite
subset `B ⊆ A`, `⋂_{b ∈ B} z(b) ⊆ z(a)` implies `a ∈ √(ideal generated by B)`. Here
`z(c) := { x | Φ(x) ∈ Z(c) } = Φ⁻¹(zeroLocus {c})`. Then `Φ` is surjective, i.e. the
spring is affine. -/
lemma affineCondition_backward {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A)
    (hHyp :
      ∀ (a : A) (B : Finset A),
        (⋂ b ∈ (B : Set A),
            (s.toFun ⁻¹' (PrimeSpectrum.zeroLocus ({b} : Set A))))
          ⊆ (s.toFun ⁻¹' (PrimeSpectrum.zeroLocus ({a} : Set A))) →
        a ∈ (Ideal.span (B : Set A)).radical) :
    AffineSpring s := by

  -- Goal: AffineSpring s, i.e. Surjective s.toFun
  rw [AffineSpring]
  by_contra hns
  -- hns : ¬ Surjective s.toFun
  rw [Function.Surjective, not_forall] at hns
  obtain ⟨I, hI⟩ := hns
  -- hI : ¬ ∃ x, s.toFun x = I
  have hI_notin : I ∉ Set.range s.toFun := by
    intro ⟨x, hx⟩
    exact hI ⟨x, hx⟩
  -- Step 1: range Φ is patch-closed via SpecImPat + IsSpectralMap
  have h_spectral : IsSpectralMap s.toFun := SpringEmbedding_isSpectralMap s
  have h_patch_closed :
      @IsClosed (PrimeSpectrum A) (patchTopology (PrimeSpectrum A)) (Set.range s.toFun) :=
    SpecImPat h_spectral
  have h_patch_open :
      @IsOpen (PrimeSpectrum A) (patchTopology (PrimeSpectrum A)) (Set.range s.toFun)ᶜ :=
    h_patch_closed.isOpen_compl
  -- Step 2: use the basis to pick (a, B)
  have hbasis :=
    patchTopology_closedBasis_zeroLocus_union_basicOpens A
  have hI_in_compl : I ∈ (Set.range s.toFun)ᶜ := hI_notin
  have h_iff :
      @IsOpen (PrimeSpectrum A) (patchTopology (PrimeSpectrum A))
          (Set.range s.toFun)ᶜ ↔
        ∀ a ∈ (Set.range s.toFun)ᶜ,
          ∃ t ∈ { U : Set (PrimeSpectrum A) | ∃ (a : A) (B : Finset A),
              U = (PrimeSpectrum.zeroLocus ({a} : Set A)
                    ∪ ⋃ b ∈ (B : Set A),
                        (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A)))ᶜ },
            a ∈ t ∧ t ⊆ (Set.range s.toFun)ᶜ :=
    @TopologicalSpace.IsTopologicalBasis.isOpen_iff (PrimeSpectrum A)
      (patchTopology (PrimeSpectrum A)) _ _ hbasis
  obtain ⟨V, hV_basis, hIV, hVsub⟩ := h_iff.mp h_patch_open I hI_in_compl
  obtain ⟨a, B, hV_eq⟩ := hV_basis
  -- V = (Z(a) ∪ ⋃ b ∈ B, D(b))ᶜ
  subst hV_eq
  -- hIV : I ∈ (Z(a) ∪ ⋃ b ∈ B, D(b))ᶜ
  -- hVsub : (Z(a) ∪ ⋃ b ∈ B, D(b))ᶜ ⊆ (range s.toFun)ᶜ
  -- ⇒ range s.toFun ⊆ Z(a) ∪ ⋃ b ∈ B, D(b)
  have hΦ_sub : Set.range s.toFun ⊆
      (PrimeSpectrum.zeroLocus ({a} : Set A) ∪
        ⋃ b ∈ (B : Set A), (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A))) := by
    intro y hy
    by_contra hy_notin
    exact hVsub hy_notin hy
  -- From hIV: a ∉ I.asIdeal AND ∀ b ∈ B, b ∈ I.asIdeal
  have hI_props : a ∉ I.asIdeal ∧ ∀ b ∈ (B : Set A), b ∈ I.asIdeal := by
    rw [Set.mem_compl_iff, Set.mem_union, not_or] at hIV
    obtain ⟨hIZ, hID⟩ := hIV
    constructor
    · -- a ∉ I.asIdeal: from I ∉ Z({a})
      intro ha
      apply hIZ
      rw [PrimeSpectrum.mem_zeroLocus]
      simpa using ha
    · -- ∀ b ∈ B, b ∈ I.asIdeal: from I ∉ ⋃ D(b)
      intro b hb
      by_contra hbI
      apply hID
      rw [Set.mem_iUnion₂]
      refine ⟨b, hb, ?_⟩
      simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen]
      exact hbI
  obtain ⟨ha_notin, hB_in⟩ := hI_props
  -- Step 3: verify the hypothesis condition: ⋂_b z(b) ⊆ z(a)
  have h_subset :
      (⋂ b ∈ (B : Set A),
          (s.toFun ⁻¹' (PrimeSpectrum.zeroLocus ({b} : Set A)))) ⊆
        (s.toFun ⁻¹' (PrimeSpectrum.zeroLocus ({a} : Set A))) := by
    intro x hx
    -- hx : ∀ b ∈ B, s.toFun x ∈ Z({b})
    simp only [Set.mem_iInter, Set.mem_preimage, PrimeSpectrum.mem_zeroLocus,
      Set.singleton_subset_iff] at hx
    -- Now hx : ∀ b ∈ B, b ∈ (s.toFun x).asIdeal
    have hΦx : s.toFun x ∈
        (PrimeSpectrum.zeroLocus ({a} : Set A) ∪
          ⋃ b ∈ (B : Set A), (PrimeSpectrum.basicOpen b : Set (PrimeSpectrum A))) :=
      hΦ_sub ⟨x, rfl⟩
    -- s.toFun x must be in Z({a}) (the union is exclusive given hx)
    rcases hΦx with hZ | hD
    · -- in Z({a})
      simp only [Set.mem_preimage, PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff]
      rw [PrimeSpectrum.mem_zeroLocus, Set.singleton_subset_iff] at hZ
      exact hZ
    · -- in some D(b): contradiction
      exfalso
      rw [Set.mem_iUnion₂] at hD
      obtain ⟨b, hb, hbD⟩ := hD
      simp only [SetLike.mem_coe, PrimeSpectrum.mem_basicOpen] at hbD
      exact hbD (hx b hb)
  -- Step 4: apply hypothesis hHyp
  have ha_in_radical : a ∈ (Ideal.span (B : Set A)).radical := hHyp a B h_subset
  rw [Ideal.mem_radical_iff] at ha_in_radical
  obtain ⟨n, hpow⟩ := ha_in_radical
  -- span (B : Set A) ≤ I.asIdeal
  have hspan_le : Ideal.span (B : Set A) ≤ I.asIdeal := by
    rw [Ideal.span_le]
    intro b hb
    exact hB_in b hb
  have ha_pow_in : a ^ n ∈ I.asIdeal := hspan_le hpow
  have ha_in : a ∈ I.asIdeal := I.isPrime.mem_of_pow_mem n ha_pow_in
  exact ha_notin ha_in


end

section
/- Natural language: Let $X$ be a spectral space, $\{A_x|x\in{X}\}$ be a collection of integral
   domains, and $A$ be a subring of $\Pi_{x\in{X}}A_x$. Then the triple $(X,\{A_x|x\in{X}\},A)$
   comes from a spring if the following hold:
   \begin{enumerate}
   \item for any $x\in{X}$, $\{a(x)|a\in{A}\}$ equals $A_x$, and
   \item for any $a\in{A}$, the set $d(a):=\{x\in{X}|a(x)\neq{0}\}$ is open and compact in $X$, and
   \item the $d(a)$'s (where $a$ runs through $A$) form a basis for the topology on $X$.
   \end{enumerate}
   More specifically, if the three conditions above are satisfied, then $\{a\in{A}|a(x)=0\}$ is a
   prime ideal of $A$ for any $x\in{X}$, the map $\Phi:X\rightarrow{Spec(A)}$,
   $x\mapsto\{a\in{A}|a(x)=0\}$ is a topological embedding from $X$ onto a dense patch in $Spec(A)$,
   and the ring $A/\{a\in{A}|a(x)=0\}$ is isomorphic to $A_x$ for any $x\in{X}$. The resulting
   triple $(X,A,\Phi)$ is then a spring in the sense of \autoref{def:Spring}.
   Assume the three SpringConditions hypotheses are in scope (`eval_surjective`,
   `d_isOpen_isCompact`, `d_isTopologicalBasis`, together with `incl_injective`). Package them as a
   `SpringTriple` value `t` (this is just constructor invocation: \texttt{let t : SpringTriple X A
   Ax := \{ incl, incl\_injective, eval\_surjective, d\_isOpen\_isCompact, d\_isTopologicalBasis
   \}}).

   The four conjuncts of the conclusion are then discharged in order using the new concrete-Phi API
   (no \texttt{Classical.choose}):

   \begin{itemize}
   \item \textbf{Prime ideal at each $x$:} for each $x \in X$, take $I :=
   \mathrm{springConditions\_kernelIdeal}\,t\,x$, primality from
   \texttt{aux:springConditions\_kernelIdeal\_isPrime}, carrier equality $(I : \mathrm{Set}\,A) =
   \{a \mid (\mathrm{incl}\,a)\,x = 0\}$ holds by the definition of
   \texttt{springConditions\_kernelIdeal} (\texttt{rfl}).
   \item \textbf{$A$ reduced:} \texttt{aux:springConditions\_isReduced t}.
   \item \textbf{Canonical $\Phi$ exists, embeds onto a dense patch:} take $\Phi :=
   \mathrm{springConditions\_Phi}\,t$. The kernel-equals-$\Phi$-asIdeal property is
   \texttt{aux:springConditions\_Phi\_asIdeal} (\texttt{rfl}); the topological embedding property is
   \texttt{aux:springConditions\_Phi\_isEmbedding}; the patch image property is
   \texttt{aux:springConditions\_Phi\_isPatch}; the density property is
   \texttt{aux:springConditions\_Phi\_isDense}.
   \item \textbf{Quotient isomorphism:} for each $x$, take $I :=
   \mathrm{springConditions\_kernelIdeal}\,t\,x$, carrier by \texttt{rfl}, and the ring isomorphism
   by \texttt{aux:springConditions\_quotient\_iso}.
   \end{itemize}

   (Automation hint: \texttt{refine ⟨?\_, ?\_, ?\_, ?\_⟩} and discharge each piece by exhibiting the
   explicit witness above. The whole proof should be roughly one screen of tactic code now that all
   four sub-claims have concrete, no-choice witnesses.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The main theorem of the section: given a spectral space `X`, a family of integral
domains `Ax : X → Type*`, a commutative ring `A`, and a ring embedding `incl : A →+* ∀ x, Ax x`
realising `A` as a subring of the product, if the three SpringConditions hold —
1. for every `x ∈ X`, the evaluation `a ↦ (incl a) x` is surjective onto `Ax x`;
2. for every `a ∈ A`, the set `{ x | (incl a) x ≠ 0 }` is open and compact in `X`;
3. the family `{ x | (incl a) x ≠ 0 }`, `a ∈ A`, is a basis for the topology on `X`;
— then the conclusions hold:
* for every `x ∈ X`, the set `{a ∈ A | (incl a) x = 0}` is a prime ideal of `A`;
* `A` is reduced (its nilradical is `{0}`);
* the canonical map `Φ : X → PrimeSpectrum A`, sending `x` to that prime ideal, is a
  topological embedding whose image is a dense patch in `PrimeSpectrum A`;
* for every `x ∈ X`, the residue ring `A ⧸ {a | (incl a) x = 0}` is isomorphic to `Ax x`. -/
theorem SpringConditions {X A : Type*} {Ax : X → Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [∀ x, CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (incl : A →+* (∀ x, Ax x))
    (incl_injective : Function.Injective incl)
    (eval_surjective : ∀ x, Function.Surjective (fun a : A => incl a x))
    (d_isOpen_isCompact : ∀ a : A,
      IsOpen { x : X | incl a x ≠ 0 } ∧ IsCompact { x : X | incl a x ≠ 0 })
    (d_isTopologicalBasis :
      TopologicalSpace.IsTopologicalBasis
        { U : Set X | ∃ a : A, U = { x : X | incl a x ≠ 0 } }) :
    (∀ x : X,
        ∃ I : Ideal A, I.IsPrime ∧ (I : Set A) = { a : A | incl a x = 0 }) ∧
      IsReduced A ∧
      (∃ Φ : X → PrimeSpectrum A,
          (∀ x : X, (Φ x).asIdeal = { a : A | incl a x = 0 }) ∧
            Topology.IsEmbedding Φ ∧
            @IsClosed _ (patchTopology (PrimeSpectrum A)) (Set.range Φ) ∧
            Dense (Set.range Φ)) ∧
      (∀ x : X, ∃ I : Ideal A,
          (I : Set A) = { a : A | incl a x = 0 } ∧
            Nonempty ((A ⧸ I) ≃+* Ax x)) := by

  -- Package the hypotheses as a SpringTriple value t.
  let t : SpringTriple X A Ax :=
    { incl := incl
      incl_injective := incl_injective
      eval_surjective := eval_surjective
      d_isOpen_isCompact := d_isOpen_isCompact
      d_isTopologicalBasis := d_isTopologicalBasis }
  -- The kernel-ideal carrier characterisation is `rfl`-shaped.
  have h_kernel_carrier :
      ∀ x : X, (springConditions_kernelIdeal t x : Set A) = { a : A | incl a x = 0 } := by
    intro x
    ext a
    simp [springConditions_kernelIdeal, RingHom.mem_ker, t]
  refine ⟨?_, ?_, ?_, ?_⟩
  · -- (1) Prime ideal at each x.
    intro x
    refine ⟨springConditions_kernelIdeal t x,
            springConditions_kernelIdeal_isPrime t x,
            h_kernel_carrier x⟩
  · -- (2) A is reduced.
    exact springConditions_isReduced t
  · -- (3) Canonical Φ embeds onto a dense patch.
    refine ⟨springConditions_Phi t, ?_, ?_, ?_, ?_⟩
    · intro x
      -- ↑(Φ x).asIdeal = { a | incl a x = 0 } as Sets.
      rw [springConditions_Phi_asIdeal t x]
      exact h_kernel_carrier x
    · exact springConditions_Phi_isEmbedding t
    · exact springConditions_Phi_isPatch t
    · exact springConditions_Phi_isDense t
  · -- (4) Quotient isomorphism.
    intro x
    refine ⟨springConditions_kernelIdeal t x, h_kernel_carrier x, ?_⟩
    exact springConditions_quotient_iso t x


end

section
/- Natural language: Given a spring $(X,\{A_x\},A)$ with embedding $\Phi:X\rightarrow{Spec(A)}$. The
   following are equivalent:
   \begin{enumerate}
   \item $(X,\{A_x\},A)$ is affine, i.e.\ $\Phi$ is surjective ($\Phi(X)=Spec(A)$);
   \item for any element $a\in{A}$ and finite subset $B\subseteq{A}$,
   $\bigcap_{b\in{B}}z(b)\subseteq{z(a)}$ implies that $a$ belongs to the radical of the ideal
   generated by $B$ in $A$, where $z(c):=\{x\in{X}|c(x)=0\}$ for any $c\in{A}$.
   \end{enumerate}
   Apply \texttt{Iff.intro} on the two directions:

   \textbf{Forward $(\Rightarrow)$:} \texttt{aux:affineCondition\_forward}. If $\Phi$ is surjective,
   take a prime ideal $I$ containing $B$, lift it to $x\in X$ via surjectivity, and read off $a\in
   I$ from $\bigcap z(b)\subseteq z(a)$ and $\Phi(x)=I=\{c\mid c(x)=0\}$. Then $a\in\sqrt{(B)}$ by
   the prime-intersection characterisation of the radical (\texttt{Ideal.radical\_eq\_sInf}).

   \textbf{Backward $(\Leftarrow)$:} \texttt{aux:affineCondition\_backward}. By contradiction:
   suppose $\Phi(X)\neq\mathrm{Spec}(A)$. Use the patch closed basis $Z(a)\cup\bigcup_B D(b)$
   (\texttt{aux:patchTopology\_closedBasis\_zeroLocus\_union\_basicOpens}); $\Phi(X)$ is
   patch-closed by \texttt{lem:SpringEmbedding\_isSpectralMap} composed with SectionTwo's
   \texttt{SpecImPat}; extract $(a,B)$ with $\Phi(X)\subseteq Z(a)\cup\bigcup_B
   D(b)\subsetneq\mathrm{Spec}(A)$; check the hypothesis $\bigcap z(b)\subseteq z(a)$ via
   $z(c)=\Phi^{-1}(Z(c))$ (using \texttt{aux:springConditions\_d\_eq\_preimage\_basicOpen} and
   \texttt{PrimeSpectrum.basicOpen\_eq\_zeroLocus\_compl}); apply the assumed condition to get
   $a\in\sqrt{(B)}$; then $Z(a)\cup\bigcup_B D(b)=\mathrm{Spec}(A)$ — contradiction.

   (Automation hint: \texttt{constructor <;> [exact affineCondition\_forward; exact
   affineCondition\_backward]}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The affine condition for a spring. Let `s : Spring X A` with embedding
`Φ := s.toFun : X → PrimeSpectrum A`. The following are equivalent:
1. `s` is affine, i.e. `Φ` is surjective;
2. for every `a : A` and every finite subset `B ⊆ A`,
   `⋂_{b ∈ B} z(b) ⊆ z(a)` implies `a ∈ √(B)` (the radical of the ideal generated by `B`).
Here `z(c) := { x | (s.toFun x).asIdeal ∋ c } = Φ⁻¹(zeroLocus {c})`. -/
theorem AffineCondition {X A : Type*}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A] [IsReduced A]
    (s : Spring X A) :
    AffineSpring s ↔
      ∀ (a : A) (B : Finset A),
        (⋂ b ∈ (B : Set A),
            (s.toFun ⁻¹' (PrimeSpectrum.zeroLocus ({b} : Set A))))
          ⊆ (s.toFun ⁻¹' (PrimeSpectrum.zeroLocus ({a} : Set A))) →
        a ∈ (Ideal.span (B : Set A)).radical := by

  constructor
  · -- Forward: AffineSpring s → condition.
    intro hSurj a B hSub
    -- Prove a ∈ √(span B) by showing a lies in every prime ideal containing B.
    rw [Ideal.radical_eq_sInf]
    refine Ideal.mem_sInf.mpr ?_
    rintro I ⟨hBI, hIprime⟩
    -- Lift I to x ∈ X with s.toFun x = ⟨I, hIprime⟩.
    obtain ⟨x, hx⟩ := hSurj ⟨I, hIprime⟩
    -- For every b ∈ B: b ∈ span B ⊆ I = (s.toFun x).asIdeal, so b ∈ (s.toFun x).asIdeal,
    -- i.e. s.toFun x ∈ zeroLocus {b}, i.e. x ∈ s.toFun⁻¹' (zeroLocus {b}).
    have h_x_in_inter :
        x ∈ ⋂ b ∈ (B : Set A), (s.toFun ⁻¹' (PrimeSpectrum.zeroLocus ({b} : Set A))) := by
      simp only [Set.mem_iInter, Set.mem_preimage]
      intro b hbB
      rw [hx, PrimeSpectrum.mem_zeroLocus]
      intro c hc
      rw [Set.mem_singleton_iff] at hc
      subst hc
      exact hBI (Ideal.subset_span hbB)
    -- Apply hSub to deduce x ∈ s.toFun⁻¹'(zeroLocus {a}).
    have h_x_in_a := hSub h_x_in_inter
    simp only [Set.mem_preimage] at h_x_in_a
    rw [hx, PrimeSpectrum.mem_zeroLocus] at h_x_in_a
    exact h_x_in_a (Set.mem_singleton _)
  · -- Backward: condition → AffineSpring s.
    exact affineCondition_backward s


end
