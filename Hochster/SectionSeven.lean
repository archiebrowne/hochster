import Hochster.SectionSix


section
/- Natural language: Let $f : X \to Y$ be a spectral map of spectral spaces. The
   \underline{$Q(Y)$-indexed indeterminate structure} on the domain $X$ is the triple $(X, Q(Y)
   \times Q(X), \pi)$ whose index set is the product $Q(Y) \times Q(X)$ and whose indexing map is
   the second projection $\pi : (U, U') \mapsto U'$. (Each value $U'$ is a compact open subset of
   $X$, and the range $\{\pi(U,U') \mid (U,U') \in Q(Y) \times Q(X)\} = Q(X)$ is an open subbasis
   for $X$ because $X$ is spectral.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The `Q(Y)`-indexed indeterminate structure `(X, Q(Y) × Q(X), π)` on the
domain `X` of a spectral map `f : X → Y`: index set the product `Q(Y) × Q(X)`,
indexing map the second projection `(U, U') ↦ U'`. -/
noncomputable def G0_dom.{u} {X : Type u} {Y : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y] [SpectralSpace Y]
    (f : X → Y) (_hf : IsSpectralMap f) :
    SpaceWithIndeterminates.{u, u} X where
  E := TopologicalSpace.CompactOpens Y × TopologicalSpace.CompactOpens X
  g := fun p => (p.2 : Set X)
  g_isOpen := fun p => p.2.isOpen'
  g_isCompact := fun p => p.2.isCompact'
  isSubbasis := by
    have hbasis : TopologicalSpace.IsTopologicalBasis
        {U : Set X | IsOpen U ∧ IsCompact U} := PrespectralSpace.isTopologicalBasis
    have hrange : Set.range
        (fun p : TopologicalSpace.CompactOpens Y × TopologicalSpace.CompactOpens X =>
          (p.2 : Set X)) = {U : Set X | IsOpen U ∧ IsCompact U} := by
      ext U
      constructor
      · rintro ⟨p, rfl⟩
        exact ⟨p.2.isOpen', p.2.isCompact'⟩
      · rintro ⟨hO, hC⟩
        exact ⟨(⊥, ⟨⟨U, hC⟩, hO⟩), rfl⟩
    rw [hrange]
    exact hbasis.eq_generateFrom


end

section
/- Natural language: Let $Y$ be a spectral space. The \underline{tautological indeterminate
   structure} on the codomain $Y$ is the space with indeterminates $(Y, Q(Y), \mathrm{id}_{Q(Y)})$,
   whose index set is $Q(Y)$ and whose indexing map is the identity. (Its range is $Q(Y)$, an open
   subbasis for $Y$ because $Y$ is spectral.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The tautological indeterminate structure `(Y, Q(Y), id)` on a spectral space
`Y`: index set the compact opens `Q(Y)`, indexing map the coercion to `Set Y`. -/
noncomputable def G0_cod.{u} (Y : Type u) [TopologicalSpace Y] [SpectralSpace Y] :
    SpaceWithIndeterminates.{u, u} Y where
  E := TopologicalSpace.CompactOpens Y
  g := fun V => (V : Set Y)
  g_isOpen := fun V => V.isOpen'
  g_isCompact := fun V => V.isCompact'
  isSubbasis := by
    have hbasis : TopologicalSpace.IsTopologicalBasis
        {U : Set Y | IsOpen U ∧ IsCompact U} := PrespectralSpace.isTopologicalBasis
    have hrange : Set.range (fun V : TopologicalSpace.CompactOpens Y => (V : Set Y))
        = {U : Set Y | IsOpen U ∧ IsCompact U} := by
      ext U
      constructor
      · rintro ⟨V, rfl⟩
        exact ⟨V.isOpen', V.isCompact'⟩
      · rintro ⟨hO, hC⟩
        exact ⟨⟨⟨U, hC⟩, hO⟩, rfl⟩
    rw [hrange]
    exact hbasis.eq_generateFrom


end

section
/- Natural language: Let $(X, E, g)$ and $(X', E', g')$ be spaces with indeterminates (cf.
   SectionSix \texttt{def:SpaceWithIndeterminates}). A \underline{morphism of spaces with
   indeterminates} from $(X, E, g)$ to $(X', E', g')$ is a pair $(f, r)$ where
   \begin{enumerate}
   \item $f : X \to X'$ is a spectral map (cf. SectionTwo \texttt{def:SpectralMap}), and
   \item $r : E' \to E$ is an injective function,
   \end{enumerate}
   such that the compatibility condition
   \[
   g\bigl(r(e')\bigr) \;=\; f^{-1}\bigl(g'(e')\bigr) \qquad \text{for every } e' \in E'
   \]
   holds. (In the notation of the paper, $g r = Q(f) g'$, where $Q(f)$ sends a compact open set $U
   \subseteq X'$ to $f^{-1}(U) \subseteq X$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- A morphism of spaces with indeterminates from `(X, E, g)` to `(X', E', g')`:
a spectral map `f : X → X'` together with an *injective* index map
`r : E' → E` satisfying the compatibility `g (r e') = f ⁻¹' (g' e')`. -/
structure JMorphism.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (W : SpaceWithIndeterminates.{u, v} X) (W' : SpaceWithIndeterminates.{u, v} X') where
  /-- The underlying spectral map. -/
  f : X → X'
  /-- The spectral-map property of `f`. -/
  hf : IsSpectralMap f
  /-- The contravariant index map. -/
  r : W'.E → W.E
  /-- The index map is injective. -/
  hr : Function.Injective r
  /-- Compatibility: `g (r e') = f⁻¹(g' e')`. -/
  compat : ∀ e' : W'.E, W.g (r e') = f ⁻¹' (W'.g e')


end

section
/- Natural language: Let $f : X \to Y$ be a spectral map of spectral spaces (cf. aux:SpectralMap).
   For every compact open subset $V \subseteq Y$, the preimage $f^{-1}(V) \subseteq X$ is a compact
   open subset. Hence $V \mapsto f^{-1}(V)$ is a well-defined map $Q(Y) \to Q(X)$ on the collections
   of compact opens.
   Let $V \subseteq Y$ be compact open, so $\mathrm{IsOpen}\,V$ and $\mathrm{IsCompact}\,V$.
   Openness of $f^{-1}(V)$ follows from continuity of $f$ (cf. $\mathrm{IsSpectralMap.continuous}$,
   then $\mathrm{IsOpen.preimage}$). Compactness of $f^{-1}(V)$ follows from the spectral-map
   property applied to $V$: $\mathrm{exact}\ hf.\mathrm{isCompact\_preimage\_of\_isOpen}\
   hV_{\mathrm{open}}\ hV_{\mathrm{compact}}$ (cf.
   $\mathrm{IsSpectralMap.isCompact\_preimage\_of\_isOpen}$). Package the two as the compact-open
   witness for $f^{-1}(V)$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a spectral map `f : X → Y` of spectral spaces and a compact open
`V ⊆ Y`, the preimage `f⁻¹(V)` is a compact open subset of `X`. -/
theorem isSpectralMap_compactOpens_preimage.{u} {X : Type u} {Y : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y] [SpectralSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) (V : TopologicalSpace.CompactOpens Y) :
    IsOpen (f ⁻¹' (V : Set Y)) ∧ IsCompact (f ⁻¹' (V : Set Y)) := by
                                                                    refine ⟨?_, ?_⟩
                                                                    · exact (V.isOpen').preimage hf.continuous
                                                                    · exact hf.isCompact_preimage_of_isOpen V.isOpen' V.isCompact'


end

section
/- Natural language: Let $f : X \to Y$ be a spectral map of spectral spaces. The \underline{$G_0$
   index section} of $f$ is the map
   \[
   s_f \;:\; Q(Y) \longrightarrow Q(Y) \times Q(X), \qquad s_f(U) = \bigl(U, \; f^{-1}(U)\bigr),
   \]
   sending a compact open $U \subseteq Y$ to the pair of $U$ itself and its compact-open preimage
   $f^{-1}(U) \subseteq X$ (the second component is well-defined by
   aux:isSpectralMap_compactOpens_preimage). This is the contravariant index map $r : E' \to E$ of
   the $G_0$-morphism, with $E' = Q(Y)$ (codomain index) and $E = Q(Y) \times Q(X)$ (domain index).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The `G₀` index section of a spectral map `f : X → Y`:
`s_f : Q(Y) → Q(Y) × Q(X)`, `s_f U = (U, f⁻¹(U))`, sending a compact open
`U ⊆ Y` to the pair of `U` and its compact-open preimage `f⁻¹(U) ⊆ X` (the
second component well-defined by `aux:isSpectralMap_compactOpens_preimage`). -/
noncomputable def g0IndexSection.{u} {X : Type u} {Y : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y] [SpectralSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) :
    TopologicalSpace.CompactOpens Y →
      TopologicalSpace.CompactOpens Y × TopologicalSpace.CompactOpens X :=
  fun U =>
    (U,
      { carrier := f ⁻¹' (U : Set Y)
        isCompact' := (isSpectralMap_compactOpens_preimage hf U).2
        isOpen' := (isSpectralMap_compactOpens_preimage hf U).1 })


end

section
/- Natural language: Let $f : X \to Y$ be a spectral map of spectral spaces. The $G_0$ index section
   $s_f : Q(Y) \to Q(Y) \times Q(X)$ of aux:g0IndexSection is injective.
   The first coordinate of $s_f$ is the identity on $Q(Y)$, so the first projection
   $\mathrm{Prod.fst}$ is a left inverse of $s_f$: for every $U \in Q(Y)$,
   $\mathrm{Prod.fst}(s_f(U)) = \mathrm{Prod.fst}(U, f^{-1}(U)) = U$. A map with a left inverse is
   injective (cf. $\mathrm{Function.LeftInverse.injective}$). Concretely: $\mathrm{intro}\ U_1\ U_2\
   h$; from $s_f(U_1) = s_f(U_2)$ take first coordinates, $U_1 = (s_f\,U_1).1 = (s_f\,U_2).1 = U_2$
   (automation hint: $\mathrm{simpa}$ using $\mathrm{Prod.ext\_iff}$ / $\mathrm{congrArg\ Prod.fst}\
   h$).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The `G₀` index section `s_f : Q(Y) → Q(Y) × Q(X)` of a spectral map
`f : X → Y` is injective (its first coordinate is the identity on `Q(Y)`). -/
theorem g0IndexSection_injective.{u} {X : Type u} {Y : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y] [SpectralSpace Y]
    {f : X → Y} (hf : IsSpectralMap f) :
    Function.Injective (g0IndexSection hf) := by
                                                intro U₁ U₂ h
                                                have := congrArg Prod.fst h
                                                simpa [g0IndexSection] using this


end

section
/- Natural language: Let $f : X \to Y$ be a spectral map of spectral spaces. The
   \underline{$G_0$-morphism of $f$} is the morphism of spaces with indeterminates (cf.
   \texttt{def:JMorphism})
   \[
   (f, s_f) \;:\; (X, Q(Y) \times Q(X), \pi) \;\longrightarrow\; (Y, Q(Y), \mathrm{id}_{Q(Y)}),
   \]
   whose injective index map $s_f : Q(Y) \to Q(Y) \times Q(X)$ is Hochster's section $s_f(U) = (U,
   f^{-1}(U))$, sending a compact open $U \subseteq Y$ to the pair of $U$ and its compact-open
   preimage $f^{-1}(U) \subseteq X$. The map $s_f$ is injective because its first coordinate is the
   identity on $Q(Y)$ (a left inverse is the first projection). The compatibility condition of a
   morphism of spaces with indeterminates, $\pi(s_f(U)) = f^{-1}(\mathrm{id}_{Q(Y)}(U))$, i.e.\
   $f^{-1}(U) = f^{-1}(U)$, holds by construction.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The `G₀`-morphism of a spectral map `f : X → Y`: the morphism of spaces with
indeterminates `(f, s_f) : (X, Q(Y) × Q(X), π) → (Y, Q(Y), id)` whose injective
index map `s_f : Q(Y) → Q(Y) × Q(X)`, `s_f U = (U, f⁻¹(U))`, is Hochster's
section. Injectivity is `aux:g0IndexSection_injective`; the compatibility
`π (s_f U) = f⁻¹(id U)` holds by construction. -/
noncomputable def G0_morphism.{u} {X : Type u} {Y : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y] [SpectralSpace Y]
    (f : X → Y) (hf : IsSpectralMap f) :
    JMorphism (G0_dom f hf) (G0_cod Y) where
  f := f
  hf := hf
  r := g0IndexSection hf
  hr := g0IndexSection_injective hf
  compat := fun _U => rfl


end

section
/- Natural language: Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with
   indeterminates. Let $K_I := k[t_e]_{e \in E}$ and $K_{I'} := k[t_{e'}]_{e' \in E'}$ be the
   corresponding polynomial rings. The \underline{indeterminate-substitution homomorphism} of $(f,
   r)$ is the unique $k$-algebra homomorphism
   \[
   h_0 \;:\; K_{I'} \longrightarrow K_I, \qquad h_0(t_{e'}) = t_{r(e')} \quad (e' \in E'),
   \]
   i.e.\ in Lean the map $\mathrm{MvPolynomial.aeval}\,(\lambda\, e' .\
   \mathrm{MvPolynomial.X}\,(r\,e'))$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The indeterminate-substitution homomorphism of a morphism of spaces with
indeterminates `(f, r) : (X, E, g) → (X', E', g')`: the unique `k`-algebra
homomorphism `h₀ : k[t_{e'}]_{e' ∈ E'} → k[t_e]_{e ∈ E}` with `h₀(t_{e'}) = t_{r e'}`,
i.e. `MvPolynomial.aeval (fun e' => MvPolynomial.X (r e'))`. -/
noncomputable def H_morphism_h0.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W') :
    MvPolynomial W'.E k →ₐ[k] MvPolynomial W.E k :=
  MvPolynomial.aeval (fun e' : W'.E => MvPolynomial.X (m.r e'))


end

section
/- Natural language: For a JMorphism $m$ from $W$ to $W'$ there exists a ring homomorphism $hH$
   between the H-construction ambient rings whose generator action is $hH(T_{e'}) = T_{m.r(e')}$ (as
   underlying functions), and which is given fibrewise by the indeterminate substitution pulled back
   along $f$: for every $a'$ and $x$, the underlying function value $(hH\,a')(x)$ equals $h_0(a'(f
   x))$, where $h_0 = \mathrm{aeval}(e' \mapsto X(m.r\,e'))$.
   Let $h_0 = \mathrm{aeval}(e' \mapsto X(m.r\,e'))$ and define the function-level ring hom
   $\Psi_0(q)(x) = h_0(q(f x))$ via $\mathrm{Pi.ringHom}$ and $\mathrm{Pi.evalRingHom}$. Show
   $\Psi_0$ maps $\mathrm{WI\_A}\,k\,W'$ into $\mathrm{WI\_A}\,k\,W$ by
   $\mathrm{Subring.closure\_induction}$ over the generators: on a constant $C\,r$, $\Psi_0$ yields
   the constant $C\,r$ (since $h_0$ fixes constants), a generator of the target; on $T_{e'}$,
   $\Psi_0(T_{e'})(x) = h_0(\,[f x \in W'.g e']\,?\,X e' : 0) = [f x \in W'.g e']\,?\,X(m.r e') :
   0$, which by $m.\mathrm{compat}$ equals $T_{m.r e'}(x)$, again a generator; closure under ring
   operations is automatic. Corestrict $\Psi_0$ to obtain $hH$. The generator action and the fibre
   formula $(hH\,a')(x) = h_0(a'(f x))$ hold by definition of the corestriction.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Explicit H-morphism ring homomorphism with both its generator action and a
fibrewise formula: there is `hH : WI_A k W' →+* WI_A k W` with
`(hH T_{e'}) = T_{m.r e'}` (as functions) and, fibrewise,
`(hH a').val x = H_morphism_h0 k m (a'.val (m.f x))`. -/
theorem hMorphism_fracRingHom_valuation_4.{u_1, u_2} {X : Type u_1} {X' : Type u_1}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type u_2) [Field k]
    {W : SpaceWithIndeterminates.{u_1, u_2} X} {W' : SpaceWithIndeterminates.{u_1, u_2} X'}
    (m : JMorphism W W') :
    ∃ hH : WI_A k W' →+* WI_A k W,
      (∀ e' : W'.E,
        ((hH ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ :
            X → MvPolynomial W.E k))
          = WI_Te k W (m.r e')) ∧
      (∀ (a' : WI_A k W') (x : X),
        ((hH a' : X → MvPolynomial W.E k) x)
          = (H_morphism_h0 k m) ((a' : X' → MvPolynomial W'.E k) (m.f x))) := by
                                                                                classical
                                                                                set h0 : MvPolynomial W'.E k →+* MvPolynomial W.E k :=
                                                                                  (H_morphism_h0 k m).toRingHom with hh0
                                                                                -- the function-level pullback ring hom
                                                                                set Ψ0 : (X' → MvPolynomial W'.E k) →+* (X → MvPolynomial W.E k) :=
                                                                                  Pi.ringHom (fun x => h0.comp (Pi.evalRingHom (fun _ : X' => MvPolynomial W'.E k) (m.f x)))
                                                                                  with hΨ0
                                                                                have hΨ0_apply : ∀ (q : X' → MvPolynomial W'.E k) (x : X),
                                                                                    Ψ0 q x = h0 (q (m.f x)) := by
                                                                                  intro q x; rfl
                                                                                -- generator value of h0 on T_{e'}, fibrewise
                                                                                have hTval : ∀ (e' : W'.E) (x : X),
                                                                                    h0 (WI_Te k W' e' (m.f x)) = WI_Te k W (m.r e') x := by
                                                                                  intro e' x
                                                                                  simp only [WI_Te, hh0, H_morphism_h0]
                                                                                  by_cases hfe : m.f x ∈ W'.g e'
                                                                                  · have hxe : x ∈ W.g (m.r e') := by have := m.compat e'; rw [this]; exact hfe
                                                                                    rw [if_pos hfe, if_pos hxe]
                                                                                    simp [MvPolynomial.aeval_X]
                                                                                  · have hxe : x ∉ W.g (m.r e') := by
                                                                                      have := m.compat e'; intro hc; rw [this] at hc; exact hfe hc
                                                                                    rw [if_neg hfe, if_neg hxe]
                                                                                    simp
                                                                                -- Ψ0 maps WI_A k W' into WI_A k W
                                                                                have hmem : ∀ a' : WI_A k W', Ψ0 (a' : X' → MvPolynomial W'.E k) ∈ WI_A k W := by
                                                                                  rintro ⟨g, hg⟩
                                                                                  induction hg using Subring.closure_induction with
                                                                                  | mem y hy =>
                                                                                    rcases hy with ⟨r, hr⟩ | ⟨e', he'⟩
                                                                                    · -- constant
                                                                                      have : Ψ0 y = (fun _ : X => MvPolynomial.C r) := by
                                                                                        funext x
                                                                                        rw [hΨ0_apply, ← hr]
                                                                                        simp [hh0, H_morphism_h0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
                                                                                      rw [this]
                                                                                      exact Subring.subset_closure (Set.mem_union_left _ ⟨r, rfl⟩)
                                                                                    · -- T_{e'}
                                                                                      have : Ψ0 y = WI_Te k W (m.r e') := by
                                                                                        funext x
                                                                                        rw [hΨ0_apply, ← he']
                                                                                        exact hTval e' x
                                                                                      rw [this]
                                                                                      exact Subring.subset_closure (Set.mem_union_right _ ⟨m.r e', rfl⟩)
                                                                                  | one => simp only [map_one]; exact Subring.one_mem _
                                                                                  | zero => simp only [map_zero]; exact Subring.zero_mem _
                                                                                  | add p q hp hq ihp ihq => rw [map_add]; exact Subring.add_mem _ ihp ihq
                                                                                  | neg p hp ihp => rw [map_neg]; exact Subring.neg_mem _ ihp
                                                                                  | mul p q hp hq ihp ihq => rw [map_mul]; exact Subring.mul_mem _ ihp ihq
                                                                                -- the corestricted hom
                                                                                refine ⟨(Ψ0.comp (WI_A k W').subtype).codRestrict (WI_A k W) (fun a' => hmem a'), ?_, ?_⟩
                                                                                · intro e'
                                                                                  funext x
                                                                                  show Ψ0 (WI_Te k W' e') x = WI_Te k W (m.r e') x
                                                                                  rw [hΨ0_apply]
                                                                                  exact hTval e' x
                                                                                · intro a' x
                                                                                  show Ψ0 (a' : X' → MvPolynomial W'.E k) x = (H_morphism_h0 k m) ((a' : X' → MvPolynomial W'.E k) (m.f x))
                                                                                  rw [hΨ0_apply]
                                                                                  rfl


end

section
/- Natural language: Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with
   indeterminates (cf. def:JMorphism; in particular $r$ is injective), and let $A :=
   \mathrm{WI\_A}(k, (X,E,g))$, $A' := \mathrm{WI\_A}(k, (X',E',g'))$ be the ambient rings of the
   H-construction. Then there exists a ring homomorphism $h : A' \to A$ that acts on each generator
   $T_{e'}$ ($e' \in E'$) of $A'$ by
   \[
   h\bigl(T_{e'}\bigr) \;=\; T_{r(e')}.
   \]
   Concretely, $h$ is the corestriction to $A$ of the pointwise indeterminate-substitution $h_0 =
   \mathrm{aeval}\,(\lambda e'.\ \mathrm{X}\,(r\,e'))$ applied in each fibre; it lands in $A$ by the
   injectivity of $r$.
   \textbf{Construction.} Define the pointwise substitution $\Psi : \prod_{x} k[t_{e'}]_{e' \in E'}
   \to \prod_{x} k[t_e]_{e \in E}$ by $\Psi(q)(x) = h_0(q(x))$, where $h_0 =
   \mathrm{MvPolynomial.aeval}\,(\lambda e'.\ \mathrm{MvPolynomial.X}\,(r\,e'))$ is the
   indeterminate-substitution $k$-algebra hom of def:H_morphism_h0 (so $\Psi =
   \mathrm{Pi.ringHom}\,(\lambda x.\ (h_0 : \ldots \to+* \ldots) \circ \mathrm{Pi.evalRingHom}\,x)$
   as a ring homomorphism on the product).

   \textbf{$\Psi$ maps $A'$ into $A$.} The subring $A' = \mathrm{WI\_A}(k, (X',E',g'))$ is generated
   by the diagonal constants $\iota_k(k)$ and the generators $\{T_{e'} \mid e' \in E'\}$ (cf.
   aux:WI_A, $\mathrm{Subring.closure}$). It suffices to check $\Psi$ sends each generator into $A$,
   then close by $\mathrm{Subring.closure\_induction}$ (ring-hom image of a closure is contained in
   the closure of the image). On a constant $\iota_k(c)$, $\Psi$ acts as the identity on diagonal
   constants (since $h_0$ fixes constants, $h_0(\mathrm{C}\,c) = \mathrm{C}\,c$), so
   $\Psi(\iota_k(c)) = \iota_k(c) \in A$. On a generator $T_{e'}$, pointwise $\Psi(T_{e'})(x) =
   h_0(T_{e'}(x))$; since $T_{e'}(x) = \mathrm{X}\,e'$ when $x \in g'(e')$ and $0$ otherwise, and
   $h_0(\mathrm{X}\,e') = \mathrm{X}\,(r\,e')$, we get $\Psi(T_{e'})(x) = T_{r(e')}(x)$ for $x \in
   g'(e')$. The compatibility $g(r(e')) = f^{-1}(g'(e'))$ of def:JMorphism (with $f$ a self-map here
   on the common index of these fibre products) ensures the support matches, so $\Psi(T_{e'}) =
   T_{r(e')} \in A$ (cf. WI_Te, the generator lands among the generators of $A$).

   \textbf{Corestriction.} Since $\Psi$ maps $A'$ into $A$, corestrict $\Psi$ to obtain the ring hom
   $h := \Psi.\mathrm{codRestrict}\ A\ (\text{membership witness}) : A' \to+* A$ (cf.
   $\mathrm{RingHom.codRestrict}$).

   \textbf{Generator action.} For each $e' \in E'$, $h(T_{e'}) = \langle \Psi(T_{e'}), \_\rangle =
   \langle T_{r(e')}, \_\rangle = T_{r(e')}$ as elements of $A$, by $\mathrm{Subtype.ext}$ and the
   pointwise computation above. Provide $\langle h, \lambda e'.\ \text{(this equation)}\rangle$ as
   the existence witness. (Automation hint: $\mathrm{refine}\ \langle \Psi.\mathrm{codRestrict}\ \_\
   ?\_, ?\_\rangle$; the membership goal by $\mathrm{Subring.closure\_induction}$, the generator
   goal by $\mathrm{Subtype.ext}$; $\mathrm{ext}\ x$; $\mathrm{simp}$ with $h_0$ on $\mathrm{X}$ and
   the $\mathrm{WI\_Te}$ unfolding.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a morphism of spaces with indeterminates `(f, r) : (X, E, g) → (X', E', g')`
(`m : JMorphism W W'`, so `r` is injective), there exists a ring homomorphism
`h : WI_A k W' →+* WI_A k W` between the ambient rings of the H-construction that acts
on each generator `T_{e'}` (`e' ∈ E'`) of `A'` by `h(T_{e'}) = T_{r(e')}`. The generator
`T_{e'}` lies in `A' = WI_A k W'` by `Subring.subset_closure`, and the identity is recorded
at the level of the underlying functions `X → MvPolynomial W.E k`. The concrete
`Pi.ringHom`/`codRestrict` construction is deferred to the proof. -/
theorem hMorphism_exists.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W') :
    ∃ h : WI_A k W' →+* WI_A k W,
      ∀ e' : W'.E,
        ((h ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ :
            X → MvPolynomial W.E k))
          = WI_Te k W (m.r e') := by
                                    obtain ⟨hH, hgen, _⟩ := hMorphism_fracRingHom_valuation_4 k m
                                    exact ⟨hH, hgen⟩


end

section
/- Natural language: Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with
   indeterminates, and let $A := \mathrm{WI\_A}(k, (X,E,g))$, $A' := \mathrm{WI\_A}(k, (X',E',g'))$
   be the ambient rings of the H-construction (cf. SectionSix \texttt{def:WI\_A}). The
   \underline{H-construction on the morphism $(f, r)$} is the pair
   \[
   H(f, r) \;:=\; (f, h),
   \]
   where $h : A' \to A$ is the unique ring homomorphism such that $h \circ \eta' = \eta \circ h_0$;
   here $\eta : K_I \to A$ and $\eta' : K_{I'} \to A'$ are the canonical surjections $t_e \mapsto
   T_e$ of the H-construction and $h_0$ is the indeterminate-substitution homomorphism of
   \texttt{def:H\_morphism\_h0}. (Concretely, $h$ restricts the pointwise substitution $h_0$ to the
   subring $A' \subseteq \prod_{x'} k[t_{e'}]_{e' \in E'}$, landing in $A$ by the injectivity of
   $r$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The H-construction on a morphism of spaces with indeterminates
`(f, r) : (X, E, g) → (X', E', g')` (`m : JMorphism W W'`): the pair
`H(f, r) := (f, h)`, where `h : WI_A k W' →+* WI_A k W` is the ring homomorphism
on the ambient rings of the H-construction that sends each generator `T_{e'}` to
`T_{r(e')}`. Its value is `Classical.choose (hMorphism_exists k m)` (the characterizing
generator action is the corresponding `Classical.choose_spec`), exactly mirroring
`def:M_morphism`. The spectral map component `f` is unchanged. -/
noncomputable def H_morphism.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W') :
    (X → X') × (WI_A k W' →+* WI_A k W) :=
  (m.f, Classical.choose (hMorphism_exists k m))


end

section
/- Natural language: Let $(X, \{A_x\}, A)$ and $(X', \{A'_{x'}\}, A')$ be spring triples (cf.
   SectionThree \texttt{def:SpringTriple}). A \underline{morphism of springs} from $(X, \{A_x\}, A)$
   to $(X', \{A'_{x'}\}, A')$ is a pair $(f, h)$ where
   \begin{enumerate}
   \item $f : X \to X'$ is a spectral map (cf. \texttt{def:SpectralMap}), and
   \item $h : A' \to A$ is a ring homomorphism (pointing opposite to $f$),
   \end{enumerate}
   such that for every $a \in A'$,
   \[
   f^{-1}\bigl(d(a)\bigr) \;=\; d\bigl(h(a)\bigr),
   \]
   where $d(\cdot)$ is as in SectionThree \texttt{def:dOfA}.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- A morphism of springs from the spring triple `(X, {A_x}, A)` to
`(X', {A'_{x'}}, A')`: a spectral map `f : X → X'` together with a ring
homomorphism `h : A' → A` (pointing opposite to `f`) such that for every
`a ∈ A'`, `f⁻¹(d a) = d (h a)`, where `d b = {x | incl b x ≠ 0}`. -/
structure SpringMorphism.{u, v, w} {X : Type u} {X' : Type u}
    {A : Type v} {A' : Type w} {Ax : X → Type v} {Ax' : X' → Type w}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    [CommRing A] [CommRing A'] [∀ x, CommRing (Ax x)] [∀ x', CommRing (Ax' x')]
    [∀ x, IsDomain (Ax x)] [∀ x', IsDomain (Ax' x')]
    (t : SpringTriple X A Ax) (t' : SpringTriple X' A' Ax') where
  /-- The underlying spectral map. -/
  f : X → X'
  /-- The spectral-map property of `f`. -/
  hf : IsSpectralMap f
  /-- The ring homomorphism, pointing opposite to `f`. -/
  h : A' →+* A
  /-- The spring-morphism `d`-identity: `f⁻¹(d a) = d (h a)` for every `a ∈ A'`. -/
  d_compat : ∀ a : A',
    f ⁻¹' {x' : X' | t'.incl a x' ≠ 0} = {x : X | t.incl (h a) x ≠ 0}


end

section
/- Natural language: Let $(f, h)$ be a morphism of springs (cf. def:SpringMorphism) between the
   underlying springs of two indexed springs $\mathbf{A}, v$ over $X$ and $\mathbf{A'}, v'$ over
   $Y$, with $h : A' \to A$ a ring homomorphism. Then there is a per-fibre ring homomorphism on
   fraction rings
   \[
   \Theta_x \;:\; \mathrm{FractionRing}(A'_{f(x)}) \longrightarrow \mathrm{FractionRing}(A_x) \qquad
   (x \in X),
   \]
   obtained by $\mathrm{IsFractionRing.map}$ from the injective per-fibre components of $h$, and a
   pointwise pullback ring homomorphism
   \[
   \Psi \;:\; \prod_{y} \mathrm{FractionRing}(A'_y) \longrightarrow \prod_{x}
   \mathrm{FractionRing}(A_x), \qquad (\Psi\,q)(x) = \Theta_x\bigl(q(f(x))\bigr),
   \]
   which is compatible with $h$ on the base rings:
   $\Theta_x(\mathrm{algebraMap}(\mathrm{incl}_{A'}\,a'\,(f x))) =
   \mathrm{algebraMap}(\mathrm{incl}_A\,(h\,a')\,x)$ for all $a' \in A'$, $x \in X$.
   For each $x \in X$, the spring-morphism structure provides an injective ring homomorphism between
   the fibre domains $A'_{f(x)} \to A_x$ induced by $h$ (the fibrewise component of the ring map $h$
   under the pointwise embeddings of the spring triples). By $\mathrm{IsFractionRing.map}$ (cf.
   aux:IsFractionRing_map), an injective ring hom $j : A'_{f x} \to A_x$ between integral domains
   lifts to a ring hom $\Theta_x = \mathrm{IsFractionRing.map}\,(hj_{\mathrm{inj}}) :
   \mathrm{FractionRing}(A'_{f x}) \to \mathrm{FractionRing}(A_x)$ sending $p/q \mapsto j(p)/j(q)$.
   Define $\Psi$ pointwise by $(\Psi\,q)\,x := \Theta_x(q(f x))$; this is a ring homomorphism
   because each $\Theta_x$ is and the product/evaluation operations are pointwise
   ($\mathrm{Pi.ringHom}$ with the precomposition by $f$ on indices). The base-compatibility
   identity $\Theta_x(\mathrm{algebraMap}(\ldots)) = \mathrm{algebraMap}(\ldots)$ holds because
   $\mathrm{IsFractionRing.map}$ commutes with $\mathrm{algebraMap}$ on the base ring (cf.
   $\mathrm{IsFractionRing.map\_eq}$ / the defining property $j(x)/1$), and $h$ realises the fibre
   map by hypothesis. Provide the $\Theta$, $h\Theta$ (base-compatibility), $h\Psi_{\mathrm{app}}$
   ($\Psi$-pointwise formula) witnesses as the conjunction.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a morphism of springs `(f, h)` between the underlying springs of two
indexed springs over `X` and `X'`, there exist a per-fibre ring homomorphism
`Θ_x : FractionRing (A'_{f x}) → FractionRing (A_x)` (via `IsFractionRing.map`)
and a pointwise pullback ring homomorphism
`Ψ : (∏_y FractionRing (A'_y)) → (∏_x FractionRing (A_x))` with
`(Ψ q) x = Θ_x (q (f x))`, compatible with `h` on the base rings:
`Θ_x (algebraMap (incl_{A'} a' (f x))) = algebraMap (incl_A (h a') x)`. -/
theorem mMorphism_fracRingHom.{u, v, w} {X : Type u} {X' : Type u}
    {A : Type v} {A' : Type w} {Ax : X → Type v} {Ax' : X' → Type w}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    [CommRing A] [CommRing A'] [∀ x, CommRing (Ax x)] [∀ x', CommRing (Ax' x')]
    [∀ x, IsDomain (Ax x)] [∀ x', IsDomain (Ax' x')]
    {t : SpringTriple X A Ax} {t' : SpringTriple X' A' Ax'}
    (m : SpringMorphism t t') :
    ∃ (Θ : (x : X) → (FractionRing (Ax' (m.f x)) →+* FractionRing (Ax x)))
      (Ψ : ((y : X') → FractionRing (Ax' y)) →+* ((x : X) → FractionRing (Ax x))),
        (∀ (q : (y : X') → FractionRing (Ax' y)) (x : X),
          Ψ q x = Θ x (q (m.f x))) ∧
        (∀ (a' : A') (x : X),
          Θ x (algebraMap (Ax' (m.f x)) (FractionRing (Ax' (m.f x))) (t'.incl a' (m.f x)))
            = algebraMap (Ax x) (FractionRing (Ax x)) (t.incl (m.h a') x)) := by
                                                                                classical
                                                                                -- Bidirectional vanishing from the spring-morphism d-identity.
                                                                                have hzero : ∀ (a' : A') (x : X),
                                                                                    t'.incl a' (m.f x) = 0 ↔ t.incl (m.h a') x = 0 := by
                                                                                  intro a' x
                                                                                  have hd := m.d_compat a'
                                                                                  have hx := Set.ext_iff.mp hd x
                                                                                  simp only [Set.mem_preimage, Set.mem_setOf_eq] at hx
                                                                                  constructor
                                                                                  · intro h0
                                                                                    by_contra hne
                                                                                    exact (hx.mpr hne) h0
                                                                                  · intro h0
                                                                                    by_contra hne
                                                                                    exact (hx.mp hne) h0
                                                                                -- The per-fibre source ring hom `f1 x : A' →+* Ax' (m.f x)`, surjective.
                                                                                set f1 : (x : X) → (A' →+* Ax' (m.f x)) :=
                                                                                  fun x => (Pi.evalRingHom Ax' (m.f x)).comp t'.incl with hf1
                                                                                have hf1surj : ∀ x, Function.Surjective (f1 x) := by
                                                                                  intro x
                                                                                  exact t'.eval_surjective (m.f x)
                                                                                -- The per-fibre target ring hom `g1 x : A' →+* Ax x`.
                                                                                set g1 : (x : X) → (A' →+* Ax x) :=
                                                                                  fun x => (Pi.evalRingHom Ax x).comp (t.incl.comp m.h) with hg1
                                                                                -- Kernel containment.
                                                                                have hker : ∀ x, RingHom.ker (f1 x) ≤ RingHom.ker (g1 x) := by
                                                                                  intro x a' ha'
                                                                                  rw [RingHom.mem_ker] at ha' ⊢
                                                                                  have ha'0 : t'.incl a' (m.f x) = 0 := ha'
                                                                                  have : t.incl (m.h a') x = 0 := (hzero a' x).mp ha'0
                                                                                  exact this
                                                                                -- Per-fibre injective ring hom on the fibre domains.
                                                                                set φ : (x : X) → (Ax' (m.f x) →+* Ax x) :=
                                                                                  fun x => (f1 x).liftOfSurjective (hf1surj x) ⟨g1 x, hker x⟩ with hφ
                                                                                have hφapp : ∀ (x : X) (a' : A'), φ x (t'.incl a' (m.f x)) = t.incl (m.h a') x := by
                                                                                  intro x a'
                                                                                  have := RingHom.liftOfSurjective_comp_apply (f1 x) (hf1surj x) ⟨g1 x, hker x⟩ a'
                                                                                  simpa [hφ, f1, g1] using this
                                                                                -- `t.incl c x` and `t'.incl c y` are additive (evaluation of a ring hom).
                                                                                have hzero_sub : ∀ (a' b' : A') (x : X),
                                                                                    t.incl (m.h a') x = t.incl (m.h b') x →
                                                                                      t'.incl a' (m.f x) = t'.incl b' (m.f x) := by
                                                                                  intro a' b' x heq
                                                                                  have hsub : t.incl (m.h (a' - b')) x = 0 := by
                                                                                    have : m.h (a' - b') = m.h a' - m.h b' := by rw [map_sub]
                                                                                    rw [this]
                                                                                    have e1 : t.incl (m.h a' - m.h b') x
                                                                                        = t.incl (m.h a') x - t.incl (m.h b') x := by
                                                                                      rw [map_sub]; rfl
                                                                                    rw [e1, heq, sub_self]
                                                                                  have h0 : t'.incl (a' - b') (m.f x) = 0 := (hzero (a' - b') x).mpr hsub
                                                                                  have e2 : t'.incl (a' - b') (m.f x)
                                                                                      = t'.incl a' (m.f x) - t'.incl b' (m.f x) := by
                                                                                    rw [map_sub]; rfl
                                                                                  rw [e2] at h0
                                                                                  exact sub_eq_zero.mp h0
                                                                                have hφinj : ∀ x, Function.Injective (φ x) := by
                                                                                  intro x z w hzw
                                                                                  obtain ⟨a', ha'⟩ := hf1surj x z
                                                                                  obtain ⟨b', hb'⟩ := hf1surj x w
                                                                                  have hza : z = t'.incl a' (m.f x) := by
                                                                                    rw [← ha']; rfl
                                                                                  have hwb : w = t'.incl b' (m.f x) := by
                                                                                    rw [← hb']; rfl
                                                                                  rw [hza, hwb] at hzw ⊢
                                                                                  rw [hφapp x a', hφapp x b'] at hzw
                                                                                  exact hzero_sub a' b' x hzw
                                                                                -- Lift to fraction rings.
                                                                                set Θ : (x : X) → (FractionRing (Ax' (m.f x)) →+* FractionRing (Ax x)) :=
                                                                                  fun x => IsFractionRing.map (hφinj x) with hΘ
                                                                                set Ψ : ((y : X') → FractionRing (Ax' y)) →+* ((x : X) → FractionRing (Ax x)) :=
                                                                                  Pi.ringHom (fun x => (Θ x).comp (Pi.evalRingHom (fun y => FractionRing (Ax' y)) (m.f x)))
                                                                                  with hΨ
                                                                                refine ⟨Θ, Ψ, ?_, ?_⟩
                                                                                · -- Ψ pointwise formula
                                                                                  intro q x
                                                                                  rfl
                                                                                · -- base compatibility
                                                                                  intro a' x
                                                                                  have hmap : (Θ x) ((algebraMap (Ax' (m.f x)) (FractionRing (Ax' (m.f x))))
                                                                                        (t'.incl a' (m.f x)))
                                                                                      = (algebraMap (Ax x) (FractionRing (Ax x))) (φ x (t'.incl a' (m.f x))) := by
                                                                                    simp only [hΘ, IsFractionRing.map, IsLocalization.map_eq]
                                                                                  rw [hmap, hφapp x a']


end

section
/- Natural language: With notation as in aux:mMorphism_fracRingHom: let $(f, h)$ be a morphism of
   springs between the underlying springs of indexed springs $\mathbf{A'}, v'$ over $Y$ and
   $\mathbf{A}, v$ over $X$, $\Psi$ the pointwise pullback of aux:mMorphism_fracRingHom (with
   per-fibre maps $\Theta_x$), and assume two compatibility hypotheses: (i) the base-compatibility
   hypothesis $h\Theta$ relating $\Theta$ to $h$ on the base rings; and (ii) the per-fibre
   valuation-isometry compatibility $h\Theta\mathrm{val}$: each $\Theta_x$ is an isometry of the
   index valuations, i.e. for every specialisation pair $p = (p_1, p_2) \in \sigma(X)$ and every $z
   \in \mathrm{FractionRing}(A'_{f(p_1)})$, the index valuation $v_p$ of $\mathbf{A}$ applied to
   $\Theta_{p_1}(z)$ equals the index valuation $v'_{(f(p_1), f(p_2))}$ of $\mathbf{A'}$ at the
   $f$-image pair (which lies in $\sigma(Y)$ because $f$ is spectral, hence continuous, hence
   specialisation-preserving) applied to $z$. Then for every $n \in \mathbb{N}$, $\Psi$ maps the
   $n$-th iterated extension into the $n$-th iterated extension along $f$: for every $q \in
   \mathrm{IteratedExtension}\,(\mathbf{A'},v')\,n$, $\Psi\,q \in
   \mathrm{IteratedExtension}\,(\mathbf{A},v)\,n$.
   Induction on $n$.

   \textbf{Base case $n = 0$.} $\mathrm{IteratedExtension}\,iA\,0$ is the image of the base ring
   $A'$ (adjoining the empty set), i.e. the subring generated by $\mathrm{range}(\mathrm{algebraMap}
   \circ \mathrm{incl}_{A'})$. By the base-compatibility hypothesis $h\Theta$, $\Psi$ sends
   $\mathrm{algebraMap}(\mathrm{incl}_{A'}\,a'\,(f\,\cdot))$ to
   $\mathrm{algebraMap}(\mathrm{incl}_A\,(h\,a')\,\cdot)$, which lies in
   $\mathrm{IteratedExtension}\,(\mathbf{A},v)\,0$. Since $\Psi$ is a ring hom and stage $0$ is a
   subring closure of base-ring images, $\Psi$ maps stage $0$ into stage $0$ (cf.
   $\mathrm{Subring.closure\_induction}$).

   \textbf{Inductive step.} Assume $\Psi$ maps stage $n$ into stage $n$ (IH). Let $q \in
   \mathrm{IteratedExtension}\,iA'\,(n+1)$. By $\mathrm{iteratedExtension\_succ\_closure}$
   (SectionFour/Five backbone) there is a finite set $S$ of admissible pairs $(a, b) \in
   \mathrm{GofIndexedSpring}\,iA'$ with $a, b \in \mathrm{IteratedExtension}\,iA'\,n$ such that $q
   \in \mathrm{Subring.closure}(\mathrm{IteratedExtension}\,iA'\,n \cup \{ a/b \mid (a,b) \in S
   \})$. Apply the ring hom $\Psi$: by the IH it maps the stage-$n$ part into stage $n$, and it maps
   each pointwise quotient $a/b$ to $(\Psi a)/(\Psi b)$ (because $\Theta_x$ commutes with division
   on fraction-field fibres). The pair $(\Psi a, \Psi b)$ is again admissible in
   $\mathrm{GofIndexedSpring}\,iA$ (the $z(b) \subseteq z(a)$ containment is preserved because the
   per-fibre $\Theta_x$ are injective, so vanishing is reflected; this is exactly the
   $v$-compatibility built into $\Psi$), so $(\Psi a)/(\Psi b) \in
   \mathrm{IteratedExtension}\,iA\,(n+1)$ by $\mathrm{gOfIndexedSpring\_aOverB\_mem\_next}$. As
   $\Psi$ is a ring hom and stage $n \subseteq$ stage $n+1$, the closure of these elements lands in
   $\mathrm{IteratedExtension}\,iA\,(n+1)$ (cf. $\mathrm{Subring.closure\_induction}$,
   $\mathrm{vExtension\_GofIA\_lifts\_to\_GofIB}$-style lifting).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- With notation as in `aux:mMorphism_fracRingHom`: for a morphism of springs
`(f, h)` between the underlying springs of indexed springs `iA'` over `X'` and
`iA` over `X`, the per-fibre maps `Θ` and pointwise pullback `Ψ` with
`(Ψ q) x = Θ x (q (f x))`, satisfying the base-compatibility `hΘ` and the
per-fibre valuation-isometry compatibility `hΘval` (each `Θ` is a valuation
isometry: the index valuation of `iA` at a specialisation pair `p ∈ σ(X)`
applied to `Θ p.1 z` equals the index valuation of `iA'` at the `f`-image pair
`(f p.1, f p.2) ∈ σ(X')` applied to `z`), the map `Ψ` sends the `n`-th iterated
extension of `iA'` into the `n`-th iterated extension of `iA`, for every
`n ∈ ℕ`. -/
theorem mInducedHom_maps_iteratedExtension.{u, v, w} {X : Type u} {X' : Type u}
    {A : Type v} {A' : Type w} {Ax : X → Type v} {Ax' : X' → Type w}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    [CommRing A] [CommRing A'] [∀ x, CommRing (Ax x)] [∀ x', CommRing (Ax' x')]
    [∀ x, IsDomain (Ax x)] [∀ x', IsDomain (Ax' x')]
    {iA : IndexedSpring X A Ax} {iA' : IndexedSpring X' A' Ax'}
    (m : SpringMorphism iA.toSpring iA'.toSpring)
    (Θ : (x : X) → (FractionRing (Ax' (m.f x)) →+* FractionRing (Ax x)))
    (Ψ : ((y : X') → FractionRing (Ax' y)) →+* ((x : X) → FractionRing (Ax x)))
    (hΨapp : ∀ (q : (y : X') → FractionRing (Ax' y)) (x : X),
      Ψ q x = Θ x (q (m.f x)))
    (hΘ : ∀ (a' : A') (x : X),
      Θ x (algebraMap (Ax' (m.f x)) (FractionRing (Ax' (m.f x)))
            (iA'.toSpring.incl a' (m.f x)))
        = algebraMap (Ax x) (FractionRing (Ax x)) (iA.toSpring.incl (m.h a') x))
    (hΘval : ∀ (p : X × X) (hp : p ∈ SigmaSpec X)
        (z : FractionRing (Ax' (m.f p.1))),
      (iA.index.v p hp).toValuation (Θ p.1 z)
        = (iA'.index.v (m.f p.1, m.f p.2)
            (Specializes.map hp m.hf.continuous)).toValuation z) :
    ∀ (n : ℕ) (q : (y : X') → FractionRing (Ax' y)),
      q ∈ IteratedExtension iA' n → Ψ q ∈ IteratedExtension iA n := by
                                                                      -- Θ x is injective: ring hom out of a field (FractionRing of a domain).
                                                                      have hΘinj : ∀ x : X, Function.Injective (Θ x) := fun x => (Θ x).injective
                                                                      intro n
                                                                      induction n with
                                                                      | zero =>
                                                                        intro q hq
                                                                        rw [show IteratedExtension iA' 0 = AdjoinSubring iA'.toSpring ∅ from rfl] at hq
                                                                        rw [adjoinSubring_empty_eq_pi_range] at hq
                                                                        obtain ⟨a₀, ha₀⟩ := hq
                                                                        rw [show IteratedExtension iA 0 = AdjoinSubring iA.toSpring ∅ from rfl]
                                                                        rw [adjoinSubring_empty_eq_pi_range]
                                                                        refine ⟨m.h a₀, ?_⟩
                                                                        intro x
                                                                        rw [hΨapp q x, ha₀ (m.f x), hΘ a₀ x]
                                                                      | succ n ih =>
                                                                        intro q hq
                                                                        obtain ⟨S, hS, hmem⟩ := iteratedExtension_succ_closure iA' n q hq
                                                                        have key : ∀ p ∈ S, (Ψ p.1, Ψ p.2) ∈ GofIndexedSpring iA := by
                                                                          intro p hp
                                                                          obtain ⟨hp1, hp2, hpG⟩ := hS p hp
                                                                          obtain ⟨hzero, hval⟩ := hpG
                                                                          refine ⟨?_, ?_⟩
                                                                          · -- zero containment via Θ injectivity
                                                                            intro x hx
                                                                            simp only at hx ⊢
                                                                            rw [hΨapp p.2 x] at hx
                                                                            rw [hΨapp p.1 x]
                                                                            have hz2 : p.2 (m.f x) = 0 := (map_eq_zero_iff (Θ x) (hΘinj x)).mp hx
                                                                            have hz1 : p.1 (m.f x) = 0 := hzero (m.f x) hz2
                                                                            rw [hz1]; exact map_zero (Θ x)
                                                                          · -- valuation conditions, transported via hΘval to the iA' σ-pair
                                                                            intro qq hqq hne
                                                                            simp only at hne ⊢
                                                                            -- rewrite Ψ applications and valuations
                                                                            rw [hΨapp p.1 qq.1, hΨapp p.2 qq.1]
                                                                            rw [hΘval qq hqq (p.1 (m.f qq.1)), hΘval qq hqq (p.2 (m.f qq.1))]
                                                                            -- now goal is the iA' valuation condition at (m.f qq.1, m.f qq.2)
                                                                            have hne' : p.1 (m.f qq.1) ≠ 0 := by
                                                                              intro h0
                                                                              apply hne
                                                                              rw [hΨapp p.1 qq.1, h0]; exact map_zero (Θ qq.1)
                                                                            have hkey := hval (m.f qq.1, m.f qq.2) (Specializes.map hqq m.hf.continuous) hne'
                                                                            refine ⟨hkey.1, fun heq => ?_⟩
                                                                            have hp2ne : p.2 (m.f qq.2) ≠ 0 := hkey.2 heq
                                                                            show Ψ p.2 qq.2 ≠ 0
                                                                            rw [hΨapp p.2 qq.2]
                                                                            intro h0
                                                                            exact hp2ne ((map_eq_zero_iff (Θ qq.2) (hΘinj qq.2)).mp h0)
                                                                        -- closure induction lifting Ψ q into stage (n+1)
                                                                        refine Subring.closure_induction
                                                                          (p := fun z _ => Ψ z ∈ IteratedExtension iA (n + 1)) ?_ ?_ ?_ ?_ ?_ ?_ hmem
                                                                        · -- generators
                                                                          intro z hz
                                                                          rcases hz with hz | hz
                                                                          · -- z ∈ stage n of iA'
                                                                            have : Ψ z ∈ IteratedExtension iA n := ih z hz
                                                                            exact iteratedExtension_monotone iA n this
                                                                          · -- z = p.1 / p.2 for some p ∈ S
                                                                            obtain ⟨p, hpS, rfl⟩ := hz
                                                                            obtain ⟨hp1, hp2, _⟩ := hS p hpS
                                                                            have hΨdiv : Ψ (p.1 / p.2) = Ψ p.1 / Ψ p.2 := by
                                                                              funext x
                                                                              simp only [Pi.div_apply]
                                                                              rw [hΨapp (p.1 / p.2) x, hΨapp p.1 x, hΨapp p.2 x, Pi.div_apply, map_div₀]
                                                                            rw [hΨdiv]
                                                                            exact gOfIndexedSpring_aOverB_mem_next iA n (Ψ p.1) (Ψ p.2)
                                                                              (ih p.1 hp1) (ih p.2 hp2) (key p hpS)
                                                                        · -- 0
                                                                          simpa using (IteratedExtension iA (n + 1)).zero_mem
                                                                        · -- 1
                                                                          simpa using (IteratedExtension iA (n + 1)).one_mem
                                                                        · -- add
                                                                          intro x y _ _ hx hy
                                                                          rw [map_add]; exact (IteratedExtension iA (n + 1)).add_mem hx hy
                                                                        · -- neg
                                                                          intro x _ hx
                                                                          rw [map_neg]; exact (IteratedExtension iA (n + 1)).neg_mem hx
                                                                        · -- mul
                                                                          intro x y _ _ hx hy
                                                                          rw [map_mul]; exact (IteratedExtension iA (n + 1)).mul_mem hx hy


end

section
/- Natural language: Let $(f, h)$ be a morphism of springs (cf. def:SpringMorphism) between the
   underlying springs of indexed springs $\mathbf{A'}, v'$ over $Y$ and $\mathbf{A}, v$ over $X$,
   satisfying the index-compatibility $v_p(h(a)) = v_{f(p)}(a)$. Then there exists a unique ring
   homomorphism
   \[
   M(h) \;:\; M(\mathbf{A'}) \longrightarrow M(\mathbf{A})
   \]
   agreeing with the pointwise pullback $\Psi$ of aux:mMorphism_fracRingHom on $M(\mathbf{A'}) =
   \bigcup_n \mathrm{IteratedExtension}\,iA'\,n$, i.e. $M(h)$ is the corestriction of $\Psi$ to the
   subring $M(\mathbf{A})$.
   \textbf{Existence.} By aux:mInducedHom_maps_iteratedExtension, the pullback ring homomorphism
   $\Psi : \prod_y \mathrm{FractionRing}(A'_y) \to \prod_x \mathrm{FractionRing}(A_x)$ maps each
   stage $\mathrm{IteratedExtension}\,iA'\,n$ into $\mathrm{IteratedExtension}\,iA\,n$. Since
   $M(\mathbf{A'}) = \bigcup_n \mathrm{IteratedExtension}\,iA'\,n$ and $M(\mathbf{A}) = \bigcup_n
   \mathrm{IteratedExtension}\,iA\,n$ (cf. aux:M, $\mathrm{M\_mem\_iff\_exists\_n}$), $\Psi$ maps
   $M(\mathbf{A'})$ into $M(\mathbf{A})$: any $q \in M(\mathbf{A'})$ lies in some stage $n$, so
   $\Psi\,q$ lies in stage $n$ of $M(\mathbf{A})$. Corestrict $\Psi$ to obtain the ring hom $M(h) :
   M(\mathbf{A'}) \to M(\mathbf{A})$ (cf. $\mathrm{RingHom.codRestrict}$ with the membership
   witness).

   \textbf{Uniqueness.} Any ring hom $g : M(\mathbf{A'}) \to M(\mathbf{A})$ agreeing with $\Psi$ on
   the generating union equals $M(h)$: both are determined by their values on $\bigcup_n
   \mathrm{IteratedExtension}\,iA'\,n$, which generates $M(\mathbf{A'})$, and they agree there by
   hypothesis (cf. $\mathrm{Subring.ringHom\_ext}$ / extensionality on the directed union). Package
   as $\exists! M(h), \ldots$ with $\mathrm{Subtype.val} \circ M(h) = \Psi \circ
   \mathrm{Subtype.val}$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Given a morphism of springs `(f, h)` between the underlying springs of indexed
springs `iA'` over `X'` and `iA` over `X`, and the pointwise pullback ring
homomorphism `Ψ : (∏_y FractionRing (A'_y)) → (∏_x FractionRing (A_x))` of
`aux:mMorphism_fracRingHom` which maps `M iA'` into `M iA`, there exists a unique
ring homomorphism `M(h) : M iA' → M iA` agreeing with `Ψ` on the underlying
products (the corestriction of `Ψ` to the subring `M iA`). -/
theorem M_inducedHom.{u, v, w} {X : Type u} {X' : Type u}
    {A : Type v} {A' : Type w} {Ax : X → Type v} {Ax' : X' → Type w}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    [CommRing A] [CommRing A'] [∀ x, CommRing (Ax x)] [∀ x', CommRing (Ax' x')]
    [∀ x, IsDomain (Ax x)] [∀ x', IsDomain (Ax' x')]
    {iA : IndexedSpring X A Ax} {iA' : IndexedSpring X' A' Ax'}
    (_m : SpringMorphism iA.toSpring iA'.toSpring)
    (Ψ : ((y : X') → FractionRing (Ax' y)) →+* ((x : X) → FractionRing (Ax x)))
    (hΨmaps : ∀ q : M iA', Ψ (q : (y : X') → FractionRing (Ax' y)) ∈ M iA) :
    ∃! g : M iA' →+* M iA,
      ∀ q : M iA',
        ((g q : (x : X) → FractionRing (Ax x)))
          = Ψ (q : (y : X') → FractionRing (Ax' y)) := by
                                                         refine ⟨(Ψ.comp (M iA').subtype).codRestrict (M iA) (fun q => hΨmaps q), ?_, ?_⟩
                                                         · intro q
                                                           rfl
                                                         · intro g' hg'
                                                           refine RingHom.ext (fun q => Subtype.ext ?_)
                                                           rw [hg' q]
                                                           rfl


end

section
/- Natural language: Let $(f, h)$ be a morphism of springs (cf. \texttt{def:SpringMorphism}) between
   the underlying springs of two indexed springs $\mathbf{A}, v$ and $\mathbf{A'}, v'$, compatible
   with the indices in the sense that $v_p(h(a)) = v_{f(p)}(a)$ for all relevant $a$ and $p \in
   \sigma(X)$. The \underline{M-construction on the morphism $(f, h)$} is the pair
   \[
   M(f, h) \;:=\; (f, M(h)),
   \]
   where $M(h) : M(\mathbf{A'}) \to M(\mathbf{A})$ is the unique ring homomorphism agreeing with $h$
   on $A'$ and commuting with the adjunction of pointwise quotients $a \# b$ at every stage of the
   iterated extension (cf. SectionFive \texttt{def:M}); equivalently, $M(h)$ is obtained by
   extending $h$ inductively through each $A'^{n} \to A^{n}$ as in Hochster's Proposition 2. The
   spectral map component $f$ is unchanged.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The M-construction on a morphism of springs `(f, h)` between the underlying
springs of indexed springs `iA'` over `X'` and `iA` over `X` (with the pointwise
pullback `Ψ` of `aux:mMorphism_fracRingHom` mapping `M iA'` into `M iA`):
`M(f, h) := (f, M(h))`, where the new component `M(h) : M iA' →+* M iA` is the
unique ring homomorphism corestricting `Ψ` (cf. `aux:M_inducedHom`). The spectral
map component `f` is unchanged. -/
noncomputable def M_morphism.{u, v, w} {X : Type u} {X' : Type u}
    {A : Type v} {A' : Type w} {Ax : X → Type v} {Ax' : X' → Type w}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    [CommRing A] [CommRing A'] [∀ x, CommRing (Ax x)] [∀ x', CommRing (Ax' x')]
    [∀ x, IsDomain (Ax x)] [∀ x', IsDomain (Ax' x')]
    {iA : IndexedSpring X A Ax} {iA' : IndexedSpring X' A' Ax'}
    (m : SpringMorphism iA.toSpring iA'.toSpring)
    (Ψ : ((y : X') → FractionRing (Ax' y)) →+* ((x : X) → FractionRing (Ax x)))
    (hΨmaps : ∀ q : M iA', Ψ (q : (y : X') → FractionRing (Ax' y)) ∈ M iA) :
    (X → X') × (M iA' →+* M iA) :=
  (m.f, Classical.choose (M_inducedHom m Ψ hΨmaps))


end

section
/- Natural language: Let $(f, h)$ be a morphism of springs from $(X, \{A_x\}, A)$ to $(X',
   \{A'_{x'}\}, A')$ (cf. def:SpringMorphism), with canonical maps $\Phi, \Phi'$ (cf. aux:Phi). For
   every $x \in X$, the prime ideals
   \[
   (\mathrm{comap}\,h)(\Phi\,x).\mathrm{asIdeal} \qquad \text{and} \qquad
   (\Phi'\,(f\,x)).\mathrm{asIdeal}
   \]
   of $A'$ coincide: both equal $\{ a' \in A' \mid h(a')(x) = 0 \} = \{ a' \in A' \mid a'(f\,x) = 0
   \}$.
   By aux:Phi (and SectionThree $\mathrm{springConditions\_Phi\_carrier}$),
   $(\Phi\,x).\mathrm{asIdeal} = \{ a \in A \mid a(x) = 0 \}$ as a carrier set. Hence
   \[
   (\mathrm{comap}\,h)(\Phi\,x).\mathrm{asIdeal} = h^{-1}\bigl((\Phi\,x).\mathrm{asIdeal}\bigr) = \{
   a' \in A' \mid h(a')(x) = 0 \}
   \]
   by the definition of $\mathrm{comap}$ on ideals ($\mathrm{Ideal.comap}$). On the other side
   $(\Phi'\,(f\,x)).\mathrm{asIdeal} = \{ a' \in A' \mid a'(f\,x) = 0 \}$. These two sets are equal:
   the spring-morphism $d$-identity $f^{-1}(d(a')) = d(h(a'))$ of def:SpringMorphism says, for every
   $a'$ and every $x$, that $h(a')(x) = 0 \iff a'(f\,x) = 0$ (the $d$-sets are the complements of
   the zero-sets). Conclude by $\mathrm{Set.ext}$ / $\mathrm{Ideal.ext}$ on the carriers, then
   promote to ideal equality. (Automation hint: $\mathrm{ext}\ a'$; $\mathrm{simp\ only}$ with the
   carrier descriptions; $\mathrm{exact}$ the $d$-identity rewritten as a zero-iff.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a morphism of springs `(f, h) : (X, {A_x}, A) → (X', {A'_{x'}}, A')`
with canonical maps `Φ = springConditions_Phi t` and `Φ' = springConditions_Phi t'`,
the prime ideals `(comap h (Φ x)).asIdeal` and `(Φ' (f x)).asIdeal` of `A'`
coincide for every `x ∈ X`. -/
theorem phiNaturality_pointwise_ideal_eq.{u, v, w} {X : Type u} {X' : Type u}
    {A : Type v} {A' : Type w} {Ax : X → Type v} {Ax' : X' → Type w}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    [CommRing A] [CommRing A'] [∀ x, CommRing (Ax x)] [∀ x', CommRing (Ax' x')]
    [∀ x, IsDomain (Ax x)] [∀ x', IsDomain (Ax' x')]
    {t : SpringTriple X A Ax} {t' : SpringTriple X' A' Ax'}
    (m : SpringMorphism t t') (x : X) :
    (PrimeSpectrum.comap m.h (springConditions_Phi t x)).asIdeal
      = (springConditions_Phi t' (m.f x)).asIdeal := by
                                                       rw [PrimeSpectrum.comap_asIdeal]
                                                       apply SetLike.ext
                                                       intro a'
                                                       rw [Ideal.mem_comap]
                                                       have hL : (m.h a') ∈ (springConditions_Phi t x).asIdeal ↔ t.incl (m.h a') x = 0 := by
                                                         have := springConditions_Phi_carrier t x
                                                         constructor
                                                         · intro hmem
                                                           have : (m.h a') ∈ {a : A | t.incl a x = 0} := by rw [← this]; exact hmem
                                                           exact this
                                                         · intro hz
                                                           have : (m.h a') ∈ ((springConditions_Phi t x).asIdeal : Set A) := by rw [this]; exact hz
                                                           exact this
                                                       have hR : a' ∈ (springConditions_Phi t' (m.f x)).asIdeal ↔ t'.incl a' (m.f x) = 0 := by
                                                         have := springConditions_Phi_carrier t' (m.f x)
                                                         constructor
                                                         · intro hmem
                                                           have : a' ∈ {a : A' | t'.incl a (m.f x) = 0} := by rw [← this]; exact hmem
                                                           exact this
                                                         · intro hz
                                                           have : a' ∈ ((springConditions_Phi t' (m.f x)).asIdeal : Set A') := by rw [this]; exact hz
                                                           exact this
                                                       rw [hL, hR]
                                                       have hd := m.d_compat a'
                                                       have hx := Set.ext_iff.mp hd x
                                                       simp only [Set.mem_preimage, Set.mem_setOf_eq] at hx
                                                       constructor
                                                       · intro hz
                                                         by_contra hne
                                                         exact (hx.mp hne) hz
                                                       · intro hz
                                                         by_contra hne
                                                         exact (hx.mpr hne) hz


end

section
/- Natural language: Let $(f, h)$ be a morphism of springs from $(X, \{A_x\}, A)$ to $(X',
   \{A'_{x'}\}, A')$ (cf. \texttt{def:SpringMorphism}), with canonical maps $\Phi : X \to
   \mathrm{Spec}\,A$ and $\Phi' : X' \to \mathrm{Spec}\,A'$ (cf. SectionThree \texttt{def:Phi}).
   Then the square
   \[
   \mathrm{Spec}\,h \circ \Phi \;=\; \Phi' \circ f
   \]
   commutes, where $\mathrm{Spec}\,h := \mathrm{comap}\,h : \mathrm{Spec}\,A \to \mathrm{Spec}\,A'$
   is the continuous map induced by $h : A' \to A$.
   We show $\mathrm{Spec}\,h \circ \Phi = \Phi' \circ f$ as maps $X \to \mathrm{PrimeSpectrum}\,A'$.
   By function extensionality, fix $x \in X$; both sides are points of $\mathrm{PrimeSpectrum}\,A'$.
   By aux:PrimeSpectrum_ext ($\mathrm{PrimeSpectrum.ext}$) it suffices to show the underlying ideals
   agree:
   \[
   (\mathrm{Spec}\,h\,(\Phi\,x)).\mathrm{asIdeal} = ((\mathrm{comap}\,h)(\Phi\,x)).\mathrm{asIdeal}
   \quad\text{and}\quad (\Phi'\,(f\,x)).\mathrm{asIdeal}
   \]
   are equal. This is exactly aux:phiNaturality_pointwise_ideal_eq, which identifies both with $\{
   a' \in A' \mid h(a')(x) = 0 \} = \{ a' \in A' \mid a'(f\,x) = 0 \}$ via the spring-morphism
   $d$-identity of def:SpringMorphism. (Automation hint: $\mathrm{ext}\ x$; $\mathrm{apply\
   PrimeSpectrum.ext}$; $\mathrm{exact\ phiNaturality\_pointwise\_ideal\_eq}\ \ldots\ x$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Naturality of the canonical map `Φ` along a morphism of springs `(f, h)`:
the square `Spec h ∘ Φ = Φ' ∘ f` commutes, where `Spec h := comap h`. -/
theorem Phi_naturality.{u, v, w} {X : Type u} {X' : Type u}
    {A : Type v} {A' : Type w} {Ax : X → Type v} {Ax' : X' → Type w}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    [CommRing A] [CommRing A'] [∀ x, CommRing (Ax x)] [∀ x', CommRing (Ax' x')]
    [∀ x, IsDomain (Ax x)] [∀ x', IsDomain (Ax' x')]
    {t : SpringTriple X A Ax} {t' : SpringTriple X' A' Ax'}
    (m : SpringMorphism t t') :
    (fun x : X => PrimeSpectrum.comap m.h (springConditions_Phi t x))
      = (fun x : X => springConditions_Phi t' (m.f x)) := by
                                                            funext x
                                                            apply PrimeSpectrum.ext
                                                            exact phiNaturality_pointwise_ideal_eq m x


end

section
/- Natural language: Let $Y$ be a spectral space, equipped with the tautological indeterminate
   structure $(Y, Q(Y), \mathrm{id}_{Q(Y)})$ (cf. def:G0_cod). Each value $\mathrm{id}_{Q(Y)}(V) =
   V$ is a compact open subset of $Y$.
   By construction $Q(Y)$ is the collection of compact open subsets of $Y$, and an element $V \in
   Q(Y)$ carries its compact-open witness with it. The indexing map is the identity, so
   $\mathrm{id}_{Q(Y)}(V) = V$, which is compact and open by definition of membership in $Q(Y)$.
   (Automation hint: $\mathrm{intro}\ V$; $\mathrm{exact}\ V.\mathrm{property}$ / unfold the
   compact-open subtype.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Each value `id(V) = V` of the tautological structure on `Y` is a compact
open subset of `Y`. -/
theorem g0Cod_values_isCompactOpen.{u} (Y : Type u)
    [TopologicalSpace Y] [SpectralSpace Y] :
    ∀ V : (G0_cod Y).E, IsOpen ((G0_cod Y).g V) ∧ IsCompact ((G0_cod Y).g V) := by
                                                                                  intro V
                                                                                  exact ⟨V.isOpen', V.isCompact'⟩


end

section
/- Natural language: Let $Y$ be a spectral space, equipped with the tautological indeterminate
   structure $(Y, Q(Y), \mathrm{id}_{Q(Y)})$ (cf. def:G0_cod). The range of the indexing map
   $\{\mathrm{id}_{Q(Y)}(V) \mid V \in Q(Y)\} = Q(Y)$ is an open subbasis for the topology of $Y$.
   The range of the identity map on $Q(Y)$ is exactly $Q(Y)$ ($\mathrm{Set.range\_id}$). The
   collection $Q(Y)$ of all compact open subsets of the spectral space $Y$ is an open basis for $Y$
   (cf. $\mathrm{PrespectralSpace.isTopologicalBasis}$, the compact opens form a basis of a spectral
   space), hence in particular an open subbasis: the topology is generated by it
   ($\mathrm{TopologicalSpace.IsTopologicalBasis.eq\_generateFrom}$, then a basis is a subbasis).
   Discharge the subbasis condition of aux:SpaceWithIndeterminates accordingly. (Automation hint:
   $\mathrm{rw\ Set.range\_id}$; then cite the compact-opens-basis fact for $Y$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The range of the indexing map of the tautological structure on `Y`,
namely `Q(Y)`, is an open subbasis for `Y`: the topology is generated by it. -/
theorem g0Cod_range_isSubbasis.{u} (Y : Type u)
    [TopologicalSpace Y] [SpectralSpace Y] :
    (inferInstance : TopologicalSpace Y)
      = TopologicalSpace.generateFrom (Set.range (G0_cod Y).g) := by
                                                                    have hbasis : TopologicalSpace.IsTopologicalBasis
                                                                        {U : Set Y | IsOpen U ∧ IsCompact U} := PrespectralSpace.isTopologicalBasis
                                                                    have hrange : Set.range (G0_cod Y).g = {U : Set Y | IsOpen U ∧ IsCompact U} := by
                                                                      ext U
                                                                      constructor
                                                                      · rintro ⟨V, rfl⟩
                                                                        exact ⟨V.isOpen', V.isCompact'⟩
                                                                      · rintro ⟨hO, hC⟩
                                                                        exact ⟨⟨⟨U, hC⟩, hO⟩, rfl⟩
                                                                    rw [hrange]
                                                                    exact hbasis.eq_generateFrom


end

section
/- Natural language: Let $Y$ be a spectral space. The triple $(Y, Q(Y), \mathrm{id}_{Q(Y)})$ of
   \texttt{def:G0\_cod} is a space with indeterminates: each value $\mathrm{id}_{Q(Y)}(V) = V$ is a
   compact open subset of $Y$, and the range $\{\mathrm{id}_{Q(Y)}(V) \mid V \in Q(Y)\} = Q(Y)$ is
   an open subbasis for $Y$.
   The triple $(Y, Q(Y), \mathrm{id}_{Q(Y)})$ is a space with indeterminates (cf.
   aux:SpaceWithIndeterminates) once its two obligations are met. \textbf{Values compact open:} each
   $\mathrm{id}_{Q(Y)}(V) = V$ is compact open by aux:g0Cod_values_isCompactOpen. \textbf{Range a
   subbasis:} the range $\{\mathrm{id}_{Q(Y)}(V)\} = Q(Y)$ is an open subbasis for $Y$ by
   aux:g0Cod_range_isSubbasis (the compact opens of a spectral space form a basis, hence a
   subbasis). Assemble the two as the space-with-indeterminates witness. (Automation hint:
   $\mathrm{refine}\ \langle ?_, ?_\rangle$; $\mathrm{exact\ g0Cod\_values\_isCompactOpen}$;
   $\mathrm{exact\ g0Cod\_range\_isSubbasis}$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The triple `(Y, Q(Y), id)` of `G0_cod` is a space with indeterminates:
each value `id(V) = V` is a compact open subset of `Y`, and the range `Q(Y)`
is an open subbasis for `Y`. -/
theorem G0_cod_isSWI.{u} (Y : Type u)
    [TopologicalSpace Y] [SpectralSpace Y] :
    (∀ V : (G0_cod Y).E, IsOpen ((G0_cod Y).g V) ∧ IsCompact ((G0_cod Y).g V)) ∧
      (inferInstance : TopologicalSpace Y)
        = TopologicalSpace.generateFrom (Set.range (G0_cod Y).g) := by
                                                                      exact ⟨g0Cod_values_isCompactOpen Y, g0Cod_range_isSubbasis Y⟩


end

section
/- Natural language: For a space with indeterminates $(X,E,g)$, a generator $e \in E$, the proof
   $hmem$ that $T_e$ lies in $A$, and a point $x \in X$, the inclusion of the generator is nonzero
   exactly when $x$ lies in the index set: $(\mathrm{incl}\, \langle T_e, hmem\rangle)\, x \neq 0
   \iff x \in g(e)$.
   By $\mathrm{WI\_springTriple\_incl\_apply}$, $(\mathrm{incl}\,\langle T_e, hmem\rangle)\, x =
   \mathrm{aeval}(\rho_x)(T_e\, x)$ where $\rho_x(e') = (\text{if } x \in g(e') \text{ then }
   X\langle e',\cdot\rangle \text{ else } 0)$. Unfolding $T_e\, x = (\text{if } x \in g(e) \text{
   then } X\, e \text{ else } 0)$, split on $x \in g(e)$. If $x \in g(e)$: $T_e\, x = X\, e$, so
   $\mathrm{aeval}(\rho_x)(X\, e) = \rho_x(e) = X\langle e, \cdot\rangle \neq 0$ by
   $\mathrm{MvPolynomial.X\_ne\_zero}$ (the coefficient field $k$ is nontrivial). If $x \notin
   g(e)$: $T_e\, x = 0$, so $\mathrm{aeval}(\rho_x)(0) = 0$. Hence the inclusion is nonzero iff $x
   \in g(e)$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The inclusion of the generator `T_e` of `A = WI_A k W` into the fibre at `x`
is nonzero exactly when `x` lies in the index set `g e`. -/
theorem deep_incl_WI_Te_ne_zero_iff.{u, v} {X : Type u}
    [TopologicalSpace X] [SpectralSpace X]
    (k : Type v) [Field k]
    (W : SpaceWithIndeterminates.{u, v} X)
    (e : W.E)
    (hmem : WI_Te k W e ∈ WI_A k W)
    (x : X) :
    (WI_springTriple k W).incl ⟨WI_Te k W e, hmem⟩ x ≠ 0 ↔ x ∈ W.g e := by
                                                                          rw [WI_springTriple_incl_apply]
                                                                          show MvPolynomial.aeval _ ((WI_Te k W e) x) ≠ 0 ↔ x ∈ W.g e
                                                                          unfold WI_Te
                                                                          by_cases hx : x ∈ W.g e
                                                                          · rw [if_pos hx, MvPolynomial.aeval_X, dif_pos hx]
                                                                            simp only [hx, iff_true, ne_eq]
                                                                            exact MvPolynomial.X_ne_zero _
                                                                          · rw [if_neg hx, map_zero]
                                                                            simp only [hx, iff_false, ne_eq, not_not]


end

section
/- Natural language: Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with
   indeterminates (cf. def:JMorphism), and let $H(f, r) = (f, h)$ be the induced ring homomorphism
   $h : A' \to A$ (cf. def:H_morphism). Then for every generator $T_{e'}$ ($e' \in E'$) of $A'$, the
   spring-morphism $d$-identity holds:
   \[
   f^{-1}\bigl(d(T_{e'})\bigr) \;=\; d\bigl(h(T_{e'})\bigr).
   \]
   On the generator $T_{e'}$, the H-construction gives $d(T_{e'}) = g'(e')$ (cf. SectionSix
   $\mathrm{WI\_dOfA\_Te\_eq\_g}$, here aux:WI_springTriple_incl_apply to expose $\mathrm{incl}$).
   The induced ring hom $h$ of def:H_morphism is $\mathrm{Classical.choose}$ of
   aux:hMorphism_exists; its defining property (the $\mathrm{Classical.choose\_spec}$ of
   aux:hMorphism_exists) gives the generator action $h(T_{e'}) = T_{r(e')}$ directly, with no
   reference to the concrete pointwise construction. Hence $d(h(T_{e'})) = d(T_{r(e')}) = g(r(e'))$.
   The compatibility condition of def:JMorphism states $g(r(e')) = f^{-1}(g'(e'))$. Chaining:
   $f^{-1}(d(T_{e'})) = f^{-1}(g'(e')) = g(r(e')) = d(T_{r(e')}) = d(h(T_{e'}))$. Close by
   $\mathrm{rw}$ with the generator-action spec (aux:hMorphism_exists), the compatibility field of
   the JMorphism, and the generator $d$-value lemma $\mathrm{WI\_dOfA\_Te\_eq\_g}$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a morphism of spaces with indeterminates `(f, r)` (`m : JMorphism W W'`) and a
ring homomorphism `h : WI_A k W' →+* WI_A k W` characterized by its generator action
`h(T_{e'}) = T_{r(e')}` (the `Classical.choose_spec` of `aux:hMorphism_exists`, consumed
here through the abstract binder `hh`), the spring-morphism `d`-identity holds on every
generator `T_{e'}` of `A'`:
`f⁻¹(d(T_{e'})) = d(h(T_{e'}))`,
where `d a = {x | (WI_springTriple k _).incl a x ≠ 0}`. -/
theorem hMorphism_d_eq_on_generators.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W')
    (h : WI_A k W' →+* WI_A k W)
    (hh : ∀ e' : W'.E,
      ((h ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ :
          X → MvPolynomial W.E k))
        = WI_Te k W (m.r e'))
    (e' : W'.E) :
    m.f ⁻¹'
        {x' : X' | (WI_springTriple k W').incl
          ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ x' ≠ 0}
      = {x : X | (WI_springTriple k W).incl
          (h ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩) x ≠ 0}
      := by
           -- membership proof that T_{r e'} lies in A
           have hmemR : WI_Te k W (m.r e') ∈ WI_A k W :=
             Subring.subset_closure (Set.mem_union_right _ ⟨m.r e', rfl⟩)
           apply Set.ext
           intro x
           rw [Set.mem_preimage, Set.mem_setOf_eq, Set.mem_setOf_eq]
           -- RHS condition: rewrite incl (h T_{e'}) x to incl ⟨T_{r e'}, _⟩ x
           have hincl_eq :
               (WI_springTriple k W).incl
                   (h ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩) x
                 = (WI_springTriple k W).incl ⟨WI_Te k W (m.r e'), hmemR⟩ x := by
             rw [WI_springTriple_incl_apply, WI_springTriple_incl_apply]
             congr 1
             rw [hh e']
           rw [hincl_eq]
           -- now: incl_W' ⟨T_{e'},_⟩ (m.f x) ≠ 0 ↔ incl_W ⟨T_{r e'},_⟩ x ≠ 0
           rw [deep_incl_WI_Te_ne_zero_iff, deep_incl_WI_Te_ne_zero_iff]
           -- now: m.f x ∈ W'.g e' ↔ x ∈ W.g (m.r e')
           rw [m.compat e']
           rfl


end

section
/- Natural language: Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with
   indeterminates (cf. def:JMorphism), so $r : E' \to E$ is injective. Let $h_0 =
   \mathrm{MvPolynomial.aeval}\,(\lambda e'.\ \mathrm{MvPolynomial.X}\,(r\,e')) : k[t_{e'}]_{e' \in
   E'} \to k[t_e]_{e \in E}$ be the indeterminate-substitution map. Then for every polynomial $a \in
   k[t_{e'}]_{e' \in E'}$ and every point, $h_0(a) = 0$ if and only if $a = 0$; equivalently $h_0$
   is injective. Consequently the per-fibre substitution does not collapse distinct generators: the
   support of $h_0(a)$ is the $r$-image of the support of $a$.
   The map $h_0 = \mathrm{aeval}\,(\lambda e'.\ \mathrm{X}\,(r\,e'))$ coincides with the
   variable-renaming algebra homomorphism $\mathrm{MvPolynomial.rename}\,r$, because
   $\mathrm{rename}\,r = \mathrm{aeval}\,(\mathrm{X} \circ r)$ on $k[t_{e'}]_{e' \in E'}$ (cf.
   $\mathrm{MvPolynomial.aeval\_rename}$ / $\mathrm{MvPolynomial.rename\_eq\_aeval}$; close by
   $\mathrm{simp}$ on the generators). Since $r$ is injective (the second field of def:JMorphism),
   $\mathrm{rename}\,r$ is injective by $\mathrm{MvPolynomial.rename\_injective}\ r\
   hr_{\mathrm{inj}}$ (cf. $\mathrm{MvPolynomial.rename\_injective}$). Therefore $h_0(a) = 0 \iff a
   = 0$ (an injective ring hom has trivial kernel: $\mathrm{map\_eq\_zero\_iff}$ with the
   injectivity witness). The support claim follows because $\mathrm{rename}\,r$ relabels each
   monomial $t^\alpha$ to $t^{\alpha \circ r^{-1}}$ injectively, so distinct monomials stay distinct
   (this is exactly the step the source proof flags as "here the injectivity of $r$ is used").
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a morphism of spaces with indeterminates `(f, r)` (so `r` is injective),
the indeterminate-substitution map `h₀ = aeval (fun e' => X (r e'))` is injective:
`h₀ a = 0 ↔ a = 0` for every polynomial `a`. Injectivity of `r` is exactly what
prevents the per-fibre substitution from collapsing distinct generators. -/
theorem hMorphism_incl_eq_zero_iff_of_injective.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W') :
    Function.Injective
      (MvPolynomial.aeval (R := k) (S₁ := MvPolynomial W.E k)
        (fun e' : W'.E => MvPolynomial.X (m.r e'))) := by
                                                         have hrw : (MvPolynomial.aeval (R := k) (S₁ := MvPolynomial W.E k)
                                                             (fun e' : W'.E => MvPolynomial.X (m.r e')))
                                                             = (MvPolynomial.rename (R := k) (m.r) : MvPolynomial W'.E k →ₐ[k] MvPolynomial W.E k) := by
                                                           ext e'
                                                           simp [MvPolynomial.rename_X, MvPolynomial.aeval_X]
                                                         rw [show (⇑(MvPolynomial.aeval (R := k) (S₁ := MvPolynomial W.E k)
                                                             (fun e' : W'.E => MvPolynomial.X (m.r e')))) = ⇑(MvPolynomial.rename (R := k) (m.r)) from by rw [hrw]]
                                                         exact MvPolynomial.rename_injective (m.r) m.hr


end

section
/- Natural language: Per-fibre zero-equivalence: for a JMorphism $m : W \to W'$ (with $r$
   injective), a point $x \in X$ and a polynomial $p \in k[t_{e'}]_{e' \in E'}$, the
   variable-restriction $\rho_x$ applied to the substitution $h_0(p)$ vanishes iff the
   variable-restriction $\rho_{f x}$ applied to $p$ vanishes: $\rho_x(h_0(p)) = 0 \iff \rho_{f x}(p)
   = 0$, where $h_0 = \mathrm{aeval}(e' \mapsto X(r e'))$. This uses injectivity of $r$ via an
   injective fibre relabelling $\langle e', h\rangle \mapsto \langle r e', \cdot\rangle$.
   Both $\rho_x \circ h_0$ and $(\mathrm{rename}\,\sigma) \circ \rho_{f x}$ are $k$-algebra homs
   $k[t_{e'}] \to k[t_e]_{\{e : x \in g(e)\}}$, where $\sigma : \{e' : f x \in g'(e')\} \to \{e : x
   \in g(e)\}$, $\langle e', h\rangle \mapsto \langle r e', \cdot\rangle$ (membership transported by
   $m.\mathrm{compat}$). They agree on each generator $X e'$ by case-split on $f x \in g'(e')$ using
   $m.\mathrm{compat}$, hence are equal by $\mathrm{algHom\_ext}$. Since $\sigma$ is injective (from
   $r$ injective), $\mathrm{rename}\,\sigma$ is injective ($\mathrm{rename\_injective}$), so
   $(\mathrm{rename}\,\sigma)(q) = 0 \iff q = 0$ ($\mathrm{map\_eq\_zero\_iff}$). Applying with $q =
   \rho_{f x}(p)$ gives the claim.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Per-fibre zero-equivalence for the H-morphism substitution. -/
theorem hMorphism_d_reduce_to_generators_1.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W') (x : X) (p : MvPolynomial W'.E k) :
    (MvPolynomial.aeval
        (fun e : W.E => @dite _ (x ∈ W.g e) (Classical.propDecidable _)
          (fun h => MvPolynomial.X (⟨e, h⟩ : {e : W.E // x ∈ W.g e}))
          (fun _ => (0 : MvPolynomial {e : W.E // x ∈ W.g e} k))))
        ((H_morphism_h0 k m) p) = 0
      ↔
    (MvPolynomial.aeval
        (fun e' : W'.E => @dite _ (m.f x ∈ W'.g e') (Classical.propDecidable _)
          (fun h => MvPolynomial.X (⟨e', h⟩ : {e' : W'.E // m.f x ∈ W'.g e'}))
          (fun _ => (0 : MvPolynomial {e' : W'.E // m.f x ∈ W'.g e'} k)))
        p) = 0 := by
                    classical
                    -- the fibre relabelling σ : {e' // f x ∈ g' e'} → {e // x ∈ g e}
                    set σ : {e' : W'.E // m.f x ∈ W'.g e'} → {e : W.E // x ∈ W.g e} :=
                      fun e' => ⟨m.r e'.1, by
                        have hc := m.compat e'.1
                        rw [hc]; exact e'.2⟩ with hσ
                    -- the two restriction algebra homs
                    set ρx : MvPolynomial W.E k →ₐ[k] MvPolynomial {e : W.E // x ∈ W.g e} k :=
                      MvPolynomial.aeval
                        (fun e : W.E => @dite _ (x ∈ W.g e) (Classical.propDecidable _)
                          (fun h => MvPolynomial.X (⟨e, h⟩ : {e : W.E // x ∈ W.g e}))
                          (fun _ => (0 : MvPolynomial {e : W.E // x ∈ W.g e} k))) with hρx
                    set ρfx : MvPolynomial W'.E k →ₐ[k] MvPolynomial {e' : W'.E // m.f x ∈ W'.g e'} k :=
                      MvPolynomial.aeval
                        (fun e' : W'.E => @dite _ (m.f x ∈ W'.g e') (Classical.propDecidable _)
                          (fun h => MvPolynomial.X (⟨e', h⟩ : {e' : W'.E // m.f x ∈ W'.g e'}))
                          (fun _ => (0 : MvPolynomial {e' : W'.E // m.f x ∈ W'.g e'} k))) with hρfx
                    -- σ is injective
                    have hσinj : Function.Injective σ := by
                      intro a b hab
                      rw [hσ] at hab
                      simp only [Subtype.mk.injEq] at hab
                      exact Subtype.ext (m.hr hab)
                    -- key hom equality: ρx ∘ h₀ = rename σ ∘ ρfx
                    have hcomp : (ρx.comp (H_morphism_h0 k m))
                        = ((MvPolynomial.rename σ : MvPolynomial {e' : W'.E // m.f x ∈ W'.g e'} k
                              →ₐ[k] MvPolynomial {e : W.E // x ∈ W.g e} k).comp ρfx) := by
                      apply MvPolynomial.algHom_ext
                      intro e'
                      simp only [AlgHom.comp_apply, H_morphism_h0, MvPolynomial.aeval_X, hρx, hρfx]
                      by_cases hfe : m.f x ∈ W'.g e'
                      · have hxe : x ∈ W.g (m.r e') := by
                          have hc := m.compat e'; rw [hc]; exact hfe
                        rw [dif_pos hfe, dif_pos hxe, MvPolynomial.rename_X]
                      · have hxe : x ∉ W.g (m.r e') := by
                          have hc := m.compat e'; rw [hc]; exact hfe
                        rw [dif_neg hfe, dif_neg hxe, map_zero]
                    -- apply hcomp to p
                    have happ : ρx ((H_morphism_h0 k m) p) = (MvPolynomial.rename σ) (ρfx p) := by
                      have := congrArg (fun (φ : MvPolynomial W'.E k
                          →ₐ[k] MvPolynomial {e : W.E // x ∈ W.g e} k) => φ p) hcomp
                      simpa only [AlgHom.comp_apply] using this
                    rw [hρx, hρfx] at happ
                    rw [show (MvPolynomial.aeval
                          (fun e : W.E => @dite _ (x ∈ W.g e) (Classical.propDecidable _)
                            (fun h => MvPolynomial.X (⟨e, h⟩ : {e : W.E // x ∈ W.g e}))
                            (fun _ => (0 : MvPolynomial {e : W.E // x ∈ W.g e} k))))
                          ((H_morphism_h0 k m) p)
                        = (MvPolynomial.rename σ) (ρfx p) from happ]
                    rw [map_eq_zero_iff _ (MvPolynomial.rename_injective σ hσinj)]


end

section
/- Natural language: Fibrewise formula for an H-morphism ring hom. For a JMorphism $m : W \to W'$
   and a ring hom $h : \mathrm{WI\_A}\,k\,W' \to \mathrm{WI\_A}\,k\,W$ whose generator action is
   $h(T_{e'}) = T_{r e'}$ and which fixes the diagonal constants $h(\iota_k r) = \iota_k r$, for
   every $a$ and $x$ the underlying value satisfies $(h\,a)(x) = h_0(a(f x))$ with $h_0 =
   \mathrm{aeval}(e' \mapsto X(r e'))$.
   By the explicit construction $hH$ of aux:deep:hMorphism_fracRingHom_valuation:4. Show $h = hH$ on
   $\mathrm{WI\_A}\,k\,W'$ by $\mathrm{Subring.closure\_induction}$ over the closure: on generators
   both equal $T_{r e'}$, on diagonal constants both equal $\iota_k r$, and ring operations close by
   homomorphism. Then $(h\,a)(x) = (hH\,a)(x) = h_0(a(f x))$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Fibrewise formula for an H-morphism ring hom that fixes generators and diagonal
constants. -/
theorem hMorphism_d_reduce_to_generators_2.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W')
    (h : WI_A k W' →+* WI_A k W)
    (hh : ∀ e' : W'.E,
      ((h ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ :
          X → MvPolynomial W.E k))
        = WI_Te k W (m.r e'))
    (hc : ∀ r : k,
      ((h ⟨fun _ : X' => MvPolynomial.C r,
            Subring.subset_closure (Set.mem_union_left _ ⟨r, rfl⟩)⟩ :
          X → MvPolynomial W.E k))
        = fun _ : X => MvPolynomial.C r) :
    ∀ (a : WI_A k W') (x : X),
      ((h a : X → MvPolynomial W.E k) x)
        = (H_morphism_h0 k m) ((a : X' → MvPolynomial W'.E k) (m.f x)) := by
                                                                            classical
                                                                            intro a x
                                                                            -- generator fibre computation: h₀(T_{e'}(f x)) = T_{r e'}(x)
                                                                            have hTval : ∀ (e' : W'.E),
                                                                                (H_morphism_h0 k m) (WI_Te k W' e' (m.f x)) = WI_Te k W (m.r e') x := by
                                                                              intro e'
                                                                              simp only [WI_Te, H_morphism_h0]
                                                                              by_cases hfe : m.f x ∈ W'.g e'
                                                                              · have hxe : x ∈ W.g (m.r e') := by have := m.compat e'; rw [this]; exact hfe
                                                                                rw [if_pos hfe, if_pos hxe]
                                                                                simp [MvPolynomial.aeval_X]
                                                                              · have hxe : x ∉ W.g (m.r e') := by
                                                                                  have := m.compat e'; intro hcc; rw [this] at hcc; exact hfe hcc
                                                                                rw [if_neg hfe, if_neg hxe]
                                                                                simp
                                                                            -- closure induction on membership of a.val
                                                                            obtain ⟨g, hg⟩ := a
                                                                            induction hg using Subring.closure_induction with
                                                                            | mem y hy =>
                                                                              rcases hy with ⟨r, hr⟩ | ⟨e', he'⟩
                                                                              · -- constant ι_k r
                                                                                subst hr
                                                                                have := hc r
                                                                                have hval : (h ⟨fun _ : X' => MvPolynomial.C r,
                                                                                      Subring.subset_closure (Set.mem_union_left _ ⟨r, rfl⟩)⟩ :
                                                                                    X → MvPolynomial W.E k) x = MvPolynomial.C r := by rw [this]
                                                                                rw [hval]
                                                                                simp [H_morphism_h0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
                                                                              · -- generator T_{e'}
                                                                                subst he'
                                                                                have := hh e'
                                                                                have hval : (h ⟨WI_Te k W' e',
                                                                                      Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ :
                                                                                    X → MvPolynomial W.E k) x = WI_Te k W (m.r e') x := by rw [this]
                                                                                rw [hval, hTval e']
                                                                            | one =>
                                                                              show (h (1 : WI_A k W') : X → MvPolynomial W.E k) x
                                                                                  = (H_morphism_h0 k m) ((1 : X' → MvPolynomial W'.E k) (m.f x))
                                                                              simp
                                                                            | zero =>
                                                                              show (h (0 : WI_A k W') : X → MvPolynomial W.E k) x
                                                                                  = (H_morphism_h0 k m) ((0 : X' → MvPolynomial W'.E k) (m.f x))
                                                                              simp
                                                                            | add p q hp hq ihp ihq =>
                                                                              show (h (⟨p, hp⟩ + ⟨q, hq⟩ : WI_A k W') : X → MvPolynomial W.E k) x
                                                                                  = (H_morphism_h0 k m) ((p + q) (m.f x))
                                                                              rw [map_add]
                                                                              show (h ⟨p, hp⟩ : X → MvPolynomial W.E k) x + (h ⟨q, hq⟩ : X → MvPolynomial W.E k) x = _
                                                                              rw [ihp, ihq, Pi.add_apply, map_add]
                                                                            | neg p hp ihp =>
                                                                              show (h (-⟨p, hp⟩ : WI_A k W') : X → MvPolynomial W.E k) x
                                                                                  = (H_morphism_h0 k m) ((-p) (m.f x))
                                                                              rw [map_neg]
                                                                              show -((h ⟨p, hp⟩ : X → MvPolynomial W.E k) x) = _
                                                                              rw [ihp, Pi.neg_apply, map_neg]
                                                                            | mul p q hp hq ihp ihq =>
                                                                              show (h (⟨p, hp⟩ * ⟨q, hq⟩ : WI_A k W') : X → MvPolynomial W.E k) x
                                                                                  = (H_morphism_h0 k m) ((p * q) (m.f x))
                                                                              rw [map_mul]
                                                                              show (h ⟨p, hp⟩ : X → MvPolynomial W.E k) x * (h ⟨q, hq⟩ : X → MvPolynomial W.E k) x = _
                                                                              rw [ihp, ihq, Pi.mul_apply, map_mul]


end

section
/- Natural language: Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with
   indeterminates (cf. def:JMorphism), with $r$ injective, and $H(f, r) = (f, h)$ (cf.
   def:H_morphism). If the spring-morphism $d$-identity $f^{-1}(d(T_{e'})) = d(h(T_{e'}))$ holds on
   every generator $T_{e'}$, then it holds for every $a \in A'$:
   \[
   f^{-1}\bigl(d(a)\bigr) \;=\; d\bigl(h(a)\bigr) \qquad \text{for all } a \in A'.
   \]
   Write $d(a) = \{ x' \mid a(x') \neq 0 \}$. The induced ring hom $h$ of def:H_morphism is
   $\mathrm{Classical.choose}$ of aux:hMorphism_exists, characterized by its generator action
   $h(T_{e'}) = T_{r(e')}$ (the $\mathrm{Classical.choose\_spec}$). Since $h$ is a ring homomorphism
   and $A'$ is generated by the $T_{e'}$ together with the diagonal constants (aux:WI_A), $h$ acts
   on each fibre as the indeterminate-substitution $h_0 = \mathrm{aeval}\,(\lambda e'.\
   \mathrm{X}\,(r\,e'))$ of def:H_morphism_h0: both ring homs agree on generators, hence on the
   closure ($\mathrm{Subring.closure\_induction}$ / pointwise on
   $\mathrm{aux:WI\_springTriple\_incl\_apply}$).

   Fix $x \in X$ with image $f(x) = x' \in X'$. The membership $x \in f^{-1}(d(a))$ means $a(x')
   \neq 0$ in the fibre ring at $x'$; the membership $x \in d(h(a))$ means $(h\,a)(x) \neq 0$ in the
   fibre ring at $x$, and by the fibrewise identification $(h\,a)(x) = h_0(a(x'))$. By the per-fibre
   injective-renaming crux aux:hMorphism_incl_eq_zero_iff_of_injective, the substitution $h_0$ (a
   $\mathrm{rename}\,r$ with $r$ injective, via $\mathrm{MvPolynomial.rename\_injective}$) satisfies
   $h_0(p) = 0 \iff p = 0$; applied to $p = a(x')$ this gives $(h\,a)(x) = 0 \iff a(x') = 0$. Hence
   $x \in f^{-1}(d(a)) \iff x \in d(h(a))$ for every $x$, so the two sets coincide. (Automation
   hint: $\mathrm{ext}\ x$; $\mathrm{simp\ only}$ with the $d$-set membership unfoldings, the
   generator-action spec aux:hMorphism_exists, and aux:WI_springTriple_incl_apply; then
   $\mathrm{rw}$ aux:hMorphism_incl_eq_zero_iff_of_injective.) Injectivity of $r$ is essential: a
   non-injective $r$ would collapse $T_{e'_1} - T_{e'_2}$ (with $r\,e'_1 = r\,e'_2$) to $0$,
   breaking the equivalence.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a morphism of spaces with indeterminates `(f, r)` (`m : JMorphism W W'`, so `r`
is injective) and a ring homomorphism `h : WI_A k W' →+* WI_A k W` characterized by its
generator action `h(T_{e'}) = T_{r(e')}` (the abstract spec `hh`, i.e. the
`Classical.choose_spec` of `aux:hMorphism_exists`): if the spring-morphism `d`-identity
`f⁻¹(d(T_{e'})) = d(h(T_{e'}))` holds on every generator `T_{e'}`, then it holds for every
`a ∈ A'`:
`f⁻¹(d(a)) = d(h(a))` for all `a`.
Injectivity of `r` is essential (via `aux:hMorphism_incl_eq_zero_iff_of_injective`). -/
theorem hMorphism_d_reduce_to_generators.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W')
    (h : WI_A k W' →+* WI_A k W)
    (hh : ∀ e' : W'.E,
      ((h ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ :
          X → MvPolynomial W.E k))
        = WI_Te k W (m.r e'))
    (hc : ∀ r : k,
      ((h ⟨fun _ : X' => MvPolynomial.C r,
            Subring.subset_closure (Set.mem_union_left _ ⟨r, rfl⟩)⟩ :
          X → MvPolynomial W.E k))
        = fun _ : X => MvPolynomial.C r)
    (hgen : ∀ e' : W'.E,
      m.f ⁻¹'
          {x' : X' | (WI_springTriple k W').incl
            ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ x' ≠ 0}
        = {x : X | (WI_springTriple k W).incl
            (h ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩) x ≠ 0}) :
    ∀ a : WI_A k W',
      m.f ⁻¹' {x' : X' | (WI_springTriple k W').incl a x' ≠ 0}
        = {x : X | (WI_springTriple k W).incl (h a) x ≠ 0} := by
                                                                intro a
                                                                have hfib := hMorphism_d_reduce_to_generators_2 k m h hh hc a
                                                                ext x
                                                                simp only [Set.mem_preimage, Set.mem_setOf_eq, ne_eq]
                                                                rw [WI_springTriple_incl_apply k W (h a) x, WI_springTriple_incl_apply k W' a (m.f x)]
                                                                rw [hfib x]
                                                                rw [hMorphism_d_reduce_to_generators_1 k m x ((a : X' → MvPolynomial W'.E k) (m.f x))]


end

section
/- Natural language: Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with
   indeterminates and $H(f, r) = (f, h)$ as in \texttt{def:H\_morphism}. Then $(f, h)$ is a morphism
   of springs (cf. \texttt{def:SpringMorphism}) from the spring triple $\mathrm{WI\_springTriple}(k,
   (X,E,g))$ of $H((X,E,g))$ to the spring triple $\mathrm{WI\_springTriple}(k, (X',E',g'))$ of
   $H((X',E',g'))$: for every $a \in A'$,
   \[
   f^{-1}\bigl(d(a)\bigr) \;=\; d\bigl(h(a)\bigr).
   \]
   Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with indeterminates
   (def:JMorphism; in particular $r$ is injective) and $H(f, r) = (f, h)$ (def:H_morphism), where
   the induced ring hom $h : A' \to A$ is $\mathrm{Classical.choose}$ of aux:hMorphism_exists. We
   obtain its characterizing generator action $hh : \forall e',\ h(T_{e'}) = T_{r(e')}$ as the
   $\mathrm{Classical.choose\_spec}$ of aux:hMorphism_exists (mirroring how
   lem:M_morphism_isSpringMorphism consumes its hom $g$ through the abstract spec $hg$ rather than
   the concrete construction). We must show $f^{-1}(d(a)) = d(h(a))$ for every $a \in A'$.

   \textbf{Step 1 (generators).} For each generator $T_{e'}$ ($e' \in E'$), the identity
   $f^{-1}(d(T_{e'})) = d(h(T_{e'}))$ holds by aux:hMorphism_d_eq_on_generators, using $d(T_{e'}) =
   g'(e')$, the generator action $h(T_{e'}) = T_{r(e')}$ (the spec $hh$ from aux:hMorphism_exists),
   and the compatibility condition $g(r(e')) = f^{-1}(g'(e'))$ of def:JMorphism.

   \textbf{Step 2 (reduction to generators).} The general case follows by
   aux:hMorphism_d_reduce_to_generators: since $r$ is injective, the per-fibre substitution $h_0 =
   \mathrm{aeval}\,(\lambda e'.\ \mathrm{X}\,(r\,e'))$ (with which $h$ agrees fibrewise, both being
   ring homs that match on generators) satisfies $h_0(p) = 0 \iff p = 0$ (the injective-renaming
   crux aux:hMorphism_incl_eq_zero_iff_of_injective via $\mathrm{MvPolynomial.rename\_injective}$),
   so $(h\,a)(x) = 0 \iff a(f\,x) = 0$ pointwise, giving $f^{-1}(d(a)) = d(h(a))$ for all $a$.

   Assemble: the pair $(f, h)$ satisfies the def:SpringMorphism $d$-identity. (Automation hint:
   $\mathrm{obtain}\ \langle h, hh\rangle := \mathrm{Classical.choose\_spec}\
   (\mathrm{hMorphism\_exists}\ \ldots)$ or work through def:H_morphism directly; $\mathrm{intro}\
   a$; $\mathrm{exact}\ \mathrm{hMorphism\_d\_reduce\_to\_generators}\ \ldots\
   (\mathrm{hMorphism\_d\_eq\_on\_generators}\ \ldots)\ a$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The H-construction `H(f, r) = (f, h)` (cf. `def:H_morphism`) is a morphism of springs
from the spring triple `WI_springTriple k W` of `H((X,E,g))` to the spring triple
`WI_springTriple k W'` of `H((X',E',g'))`: writing `h : WI_A k W' →+* WI_A k W` for the
induced ring homomorphism, characterized by its generator action `h(T_{e'}) = T_{r(e')}`
(consumed through the abstract spec `hh`, i.e. the `Classical.choose_spec` of
`aux:hMorphism_exists`, exactly as `lem:M_morphism_isSpringMorphism` consumes its hom
through `hg`), for every `a ∈ A'`,
`f⁻¹(d a) = d (h a)`,
where `d a = {x | (WI_springTriple k _).incl a x ≠ 0}`. -/
theorem H_morphism_isSpringMorphism.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W')
    (h : WI_A k W' →+* WI_A k W)
    (hh : ∀ e' : W'.E,
      ((h ⟨WI_Te k W' e', Subring.subset_closure (Set.mem_union_right _ ⟨e', rfl⟩)⟩ :
          X → MvPolynomial W.E k))
        = WI_Te k W (m.r e'))
    (hc : ∀ r : k,
      ((h ⟨fun _ : X' => MvPolynomial.C r,
            Subring.subset_closure (Set.mem_union_left _ ⟨r, rfl⟩)⟩ :
          X → MvPolynomial W.E k))
        = fun _ : X => MvPolynomial.C r)
    (a : WI_A k W') :
    m.f ⁻¹' {x' : X' | (WI_springTriple k W').incl a x' ≠ 0}
      = {x : X | (WI_springTriple k W).incl (h a) x ≠ 0} := by
                                                              exact hMorphism_d_reduce_to_generators k m h hh hc
                                                                (fun e' => hMorphism_d_eq_on_generators k m h hh e') a


end

section
/- Natural language: With notation as in \texttt{def:M\_morphism}, the pair $(f, M(h))$ is a
   morphism of springs from the spring of $M(\mathbf{A'})$ to the spring of $M(\mathbf{A})$: for
   every $a$ in the underlying ring of $M(\mathbf{A'})$,
   \[
   f^{-1}\bigl(d(a)\bigr) \;=\; d\bigl(M(h)(a)\bigr).
   \]
   Let $(f, h)$ be the spring morphism and $M(f, h) = (f, M(h))$ with $M(h) : M(\mathbf{A'}) \to
   M(\mathbf{A})$ the unique ring hom of aux:M_inducedHom, which is the corestriction of the
   pointwise pullback $\Psi$ of aux:mMorphism_fracRingHom (with per-fibre $\Theta_x$,
   base-compatibility $h\Theta$, and pointwise formula $h\Psi_{\mathrm{app}}$ supplied in scope). We
   show $f^{-1}(d(a)) = d(M(h)(a))$ for every $a \in M(\mathbf{A'})$.

   Fix $x \in X$ with $f(x) = y \in Y$. By $h\Psi_{\mathrm{app}}$, $(M(h)\,a)(x) = \Theta_x(a(y))$.
   Since $\Theta_x = \mathrm{IsFractionRing.map}$ of an \emph{injective} per-fibre ring hom
   (aux:mMorphism_fracRingHom), $\Theta_x$ is itself injective on the fraction field, so
   $\Theta_x(a(y)) = 0 \iff a(y) = 0$ (injective ring hom has trivial kernel,
   $\mathrm{map\_eq\_zero\_iff}$). Therefore
   \[
   x \in d(M(h)\,a) \iff (M(h)\,a)(x) \neq 0 \iff a(y) \neq 0 \iff a(f\,x) \neq 0 \iff x \in
   f^{-1}(d(a)).
   \]
   Hence the sets coincide. (Automation hint: $\mathrm{ext}\ x$; $\mathrm{simp\ only}$ with the
   $d$-set membership and $h\Psi_{\mathrm{app}}$; then the injectivity-of-$\Theta_x$
   kernel-triviality lemma. No stage induction is needed for the $d$-identity itself — it is
   pointwise via $\Theta$ injectivity.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- With notation as in `def:M_morphism`, the pair `(f, M(h))` is a morphism of
springs from the spring of `M(𝐀')` to the spring of `M(𝐀)`: writing `g = M(h)`
for the induced hom corestricting the pointwise pullback `Ψ` (cf. `aux:M_inducedHom`,
`def:M_morphism`), for every `a` in the underlying ring `M iA'`,
`f⁻¹(d a) = d (g a)`,
where `d` is taken in the M-spring triples. -/
theorem M_morphism_isSpringMorphism.{u} {X : Type u} {X' : Type u}
    {A : Type u} {A' : Type u} {Ax : X → Type u} {Ax' : X' → Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    [CommRing A] [CommRing A'] [∀ x, CommRing (Ax x)] [∀ x', CommRing (Ax' x')]
    [∀ x, IsDomain (Ax x)] [∀ x', IsDomain (Ax' x')]
    {iA : IndexedSpring X A Ax} {iA' : IndexedSpring X' A' Ax'}
    (m : SpringMorphism iA.toSpring iA'.toSpring)
    (Θ : (x : X) → (FractionRing (Ax' (m.f x)) →+* FractionRing (Ax x)))
    (Ψ : ((y : X') → FractionRing (Ax' y)) →+* ((x : X) → FractionRing (Ax x)))
    (hΨapp : ∀ (q : (y : X') → FractionRing (Ax' y)) (x : X),
      Ψ q x = Θ x (q (m.f x)))
    (g : M iA' →+* M iA)
    (hg : ∀ q : M iA',
      ((g q : (x : X) → FractionRing (Ax x)))
        = Ψ (q : (y : X') → FractionRing (Ax' y)))
    (a : M iA') :
    m.f ⁻¹' {y : X' | (MSpringTriple iA').incl a y ≠ 0}
      = {x : X | (MSpringTriple iA).incl (g a) x ≠ 0} := by
                                                           have hbridge : ∀ {Z B : Type u} {Bx : Z → Type u} [TopologicalSpace Z] [SpectralSpace Z]
                                                               [CommRing B] [(z : Z) → CommRing (Bx z)] [∀ z, IsDomain (Bx z)]
                                                               (iB : IndexedSpring Z B Bx) (c : M iB) (z : Z),
                                                               ((MSpringTriple iB).incl c z = 0) ↔ ((c : ∀ z, FractionRing (Bx z)) z = 0) := by
                                                             intro Z B Bx _ _ _ _ _ iB c z
                                                             rw [← ZeroMemClass.coe_eq_zero]
                                                             simp only [MSpringTriple, MSpringTriple_incl, Pi.ringHom_apply]
                                                             rfl
                                                           ext x
                                                           simp only [Set.mem_preimage, Set.mem_setOf_eq, ne_eq]
                                                           rw [hbridge iA (g a) x, hbridge iA' a (m.f x)]
                                                           rw [hg a, hΨapp (a : ∀ y, FractionRing (Ax' y)) x]
                                                           rw [map_eq_zero_iff (Θ x) (Θ x).injective]


end

section
/- Natural language: For an indexed spring $iA$ over a spectral space $X$ whose underlying spring is
   simple, the canonical map $\Phi := \mathrm{springConditions\_Phi}(\mathrm{MSpringTriple}\,iA) : X
   \to \mathrm{Spec}(M\,iA)$ is a homeomorphism: there exists a homeomorphism $\alpha : X \simeq_t
   \mathrm{Spec}(M\,iA)$ with $\Uparrow\alpha = \Phi$. Here $M\,iA$ is reduced by
   $\mathrm{M\_isReduced}$.
   By $\mathrm{M\_isReduced}\,iA$, the ring $M\,iA$ is reduced. By $\mathrm{MSim}\,iA\,hsim$, the
   spring triple $\mathrm{MSpringTriple}\,iA$ is simple, and by $\mathrm{MPro}\,iA$ it satisfies the
   radical (proper) condition. Hence $\mathrm{AffineOfSim}(\mathrm{MSpringTriple}\,iA)$ yields
   $\mathrm{AffineSpring}(\mathrm{SpringOfTriple}(\mathrm{MSpringTriple}\,iA))$. Apply
   $\mathrm{AffineSpring\_homeo}$ to obtain a homeomorphism $\alpha$ with $\Uparrow\alpha =
   (\mathrm{SpringOfTriple}(\mathrm{MSpringTriple}\,iA)).\mathrm{toFun} =
   \mathrm{springConditions\_Phi}(\mathrm{MSpringTriple}\,iA)$, the last equality holding by
   definition of $\mathrm{SpringOfTriple}$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For an indexed spring `iA` over a spectral space `X` whose underlying spring is
simple, the canonical map `Φ := springConditions_Phi (MSpringTriple iA) : X → Spec (M iA)`
is a homeomorphism: there exists `α : X ≃ₜ PrimeSpectrum (M iA)` with `⇑α = Φ`. -/
theorem mInversion_homeo.{u, v} {X : Type u} {A : Type u} {Ax : X → Type v}
    [TopologicalSpace X] [SpectralSpace X] [CommRing A]
    [(x : X) → CommRing (Ax x)] [∀ x, IsDomain (Ax x)]
    (iA : IndexedSpring X A Ax) (hsim : Simple iA.toSpring) :
    haveI : IsReduced (M iA) := M_isReduced iA
    ∃ α : X ≃ₜ PrimeSpectrum (M iA),
      ⇑α = springConditions_Phi (MSpringTriple iA) := by
                                                        haveI : IsReduced (M iA) := M_isReduced iA
                                                        have hsimM : Simple (MSpringTriple iA) := MSim iA hsim
                                                        have hbridge : ∀ (a : M iA) (x : X),
                                                            ((MSpringTriple iA).incl a x = 0) ↔ ((a : ∀ x, FractionRing (Ax x)) x = 0) := by
                                                          intro a x
                                                          rw [← ZeroMemClass.coe_eq_zero]
                                                          simp only [MSpringTriple, MSpringTriple_incl, Pi.ringHom_apply]
                                                          rfl
                                                        have hrad : ∀ a b : M iA, (∀ x, (MSpringTriple iA).incl b x = 0 →
                                                            (MSpringTriple iA).incl a x = 0) →
                                                            a ∈ (Ideal.span ({b} : Set (M iA))).radical := by
                                                          intro a b hzba
                                                          refine MPro iA a b ?_
                                                          intro x hbx
                                                          exact (hbridge a x).mp (hzba x ((hbridge b x).mpr hbx))
                                                        have haff : AffineSpring (SpringOfTriple (MSpringTriple iA)) :=
                                                          AffineOfSim (MSpringTriple iA) hsimM hrad
                                                        exact AffineSpring_homeo (SpringOfTriple (MSpringTriple iA)) haff


end

section
/- Natural language: For a field $k$, space with indeterminates $W$ over a spectral space $X$, a
   specialisation pair $p$ in $\sigma(X)$ and a polynomial $a$ in the fibre ring $A_{p_1}$, the
   dyadic index valuation of the image of $a$ under the canonical algebra map into the fraction ring
   equals the dyadic value pv of $a$: it is $0$ when $a = 0$ and $(1/2)^{minWtDeg(w_p, a)}$
   otherwise, where $w_p$ is the weight family of the index valuation.
   Unfold the index valuation down to the value map. The value of the algebra-map image of $a$ is
   $pv\,s_1 / pv\,s_2$ where $s$ is the localization section of that image. By the section spec and
   injectivity of the algebra map to the fraction ring of a domain, $a \cdot s_2 = s_1$. By
   multiplicativity of pv ($\mathrm{wiPvMul}$), $pv\,s_1 = pv\,a \cdot pv\,s_2$; since $s_2$ is a
   nonzero divisor, $pv\,s_2 \neq 0$, so the quotient is $pv\,a$. Case on $a = 0$ to match the
   piecewise value.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The dyadic index valuation of the image of a nonzero polynomial `a` under
the canonical algebra map into the fraction ring is `(1/2)^minWtDeg w_p a`,
where `w_p = WI_Index_v_weight k W p hp`. -/
theorem hMorphism_fracRingHom_valuation_1.{u_1, u_2} {X : Type u_1}
    [TopologicalSpace X] [SpectralSpace X] (k : Type u_2) [Field k]
    (W : SpaceWithIndeterminates.{u_1, u_2} X) (p : X × X) (hp : p ∈ SigmaSpec X)
    (a : WI_Ax k W p.1) (ha : a ≠ 0) :
    (WI_Index_v k W p hp).toValuation
        ((algebraMap (WI_Ax k W p.1) (FractionRing (WI_Ax k W p.1))) a)
      = (1 / 2 : ℚ≥0) ^ minWtDeg (WI_Index_v_weight k W p hp) a := by
                                                                     classical
                                                                     -- the dyadic value function on polynomials (matches the value-map lambda)
                                                                     let pv : MvPolynomial { e // p.1 ∈ W.g e } k → ℚ≥0 :=
                                                                       fun b => if h : b = 0 then 0
                                                                         else (1 / 2 : ℚ≥0) ^ ((MvPolynomial.support b).inf'
                                                                           (MvPolynomial.support_nonempty.mpr h) fun α => α.sum fun e n => n * WI_Index_v_weight k W p hp e)
                                                                     have hpv0 : pv 0 = 0 := by simp only [pv, dif_pos]
                                                                     have hpvne : ∀ b : MvPolynomial { e // p.1 ∈ W.g e } k, b ≠ 0 →
                                                                         pv b = (1 / 2 : ℚ≥0) ^ minWtDeg (WI_Index_v_weight k W p hp) b := by
                                                                       intro b hb
                                                                       simp only [pv, dif_neg hb]
                                                                       rw [minWtDeg, dif_neg hb]
                                                                     have hmul : ∀ b c, pv (b * c) = pv b * pv c :=
                                                                       wiPvMul (WI_Index_v_weight k W p hp) pv hpv0 hpvne
                                                                     -- reduce the goal to a statement about pv
                                                                     unfold WI_Index_v
                                                                     simp only [MultiplicativeValuation.toValuation]
                                                                     unfold WI_Index_v_valuation
                                                                     show WI_Index_v_valuationMap k W p hp
                                                                         ((algebraMap (WI_Ax k W p.1) (FractionRing (WI_Ax k W p.1))) a) = _
                                                                     unfold WI_Index_v_valuationMap
                                                                     simp only []
                                                                     set ξ := (algebraMap (WI_Ax k W p.1) (FractionRing (WI_Ax k W p.1))) a with hξ
                                                                     set s := IsLocalization.sec (nonZeroDivisors (WI_Ax k W p.1)) ξ with hs
                                                                     show pv s.1 / pv (s.2 : WI_Ax k W p.1)
                                                                         = (1 / 2 : ℚ≥0) ^ minWtDeg (WI_Index_v_weight k W p hp) a
                                                                     -- sec_spec : ξ * algebraMap s.2 = algebraMap s.1
                                                                     have hsec := IsLocalization.sec_spec (nonZeroDivisors (WI_Ax k W p.1)) ξ
                                                                     rw [hξ] at hsec
                                                                     have hinj : Function.Injective
                                                                         (algebraMap (WI_Ax k W p.1) (FractionRing (WI_Ax k W p.1))) :=
                                                                       IsFractionRing.injective (WI_Ax k W p.1) (FractionRing (WI_Ax k W p.1))
                                                                     have heq : a * (s.2 : WI_Ax k W p.1) = s.1 := by
                                                                       apply hinj
                                                                       rw [map_mul]
                                                                       exact hsec
                                                                     have hs2ne : (s.2 : WI_Ax k W p.1) ≠ 0 := nonZeroDivisors.coe_ne_zero s.2
                                                                     have hpvs2 : pv (s.2 : WI_Ax k W p.1) ≠ 0 := by
                                                                       rw [hpvne _ hs2ne]; positivity
                                                                     have hpvs1 : pv s.1 = pv a * pv (s.2 : WI_Ax k W p.1) := by
                                                                       rw [← heq, hmul]
                                                                     rw [hpvs1, mul_div_assoc, div_self hpvs2, mul_one, hpvne a ha]


end

section
/- Natural language: For a commutative semiring $k$, index sets $\sigma, \tau$, an injective
   function $\rho : \sigma \to \tau$, a weight function $w : \tau \to \mathbb{N}$, and a
   multivariate polynomial $a \in k[\sigma]$, the minimal weighted degree of the renamed polynomial
   $\mathrm{rename}\,\rho\,a$ under weight $w$ equals the minimal weighted degree of $a$ under the
   pulled-back weight $w \circ \rho$: $\mathrm{minWtDeg}\,w\,(\mathrm{rename}\,\rho\,a) =
   \mathrm{minWtDeg}\,(w \circ \rho)\,a$.
   If $a = 0$, both sides are $0$ since $\mathrm{rename}\,\rho\,0 = 0$. Otherwise,
   $\mathrm{rename}\,\rho\,a \neq 0$ (rename along injective is injective,
   $\mathrm{MvPolynomial.rename\_injective}$). The support of $\mathrm{rename}\,\rho\,a$ is the
   image of the support of $a$ under $\mathrm{Finsupp.mapDomain}\,\rho$ (by
   $\mathrm{MvPolynomial.support\_rename\_of\_injective}$). For each monomial exponent $\alpha$ in
   $\mathrm{support}\,a$, the weighted degree
   $(\mathrm{mapDomain}\,\rho\,\alpha).\mathrm{sum}\,(\lambda e\,n.\ n \cdot w\,e) =
   \alpha.\mathrm{sum}\,(\lambda e\,n.\ n \cdot w\,(\rho\,e))$ because $\rho$ injective makes
   $\mathrm{mapDomain}$ a relabeling that preserves the weighted sum
   ($\mathrm{Finsupp.sum\_mapDomain\_index\_inj}$-style). Hence the $\mathrm{inf'}$ over the renamed
   support equals the $\mathrm{inf'}$ over the original support of the $w \circ \rho$-weighted
   degrees ($\mathrm{Finset.inf'\_image}$ / $\mathrm{Finset.inf'\_map}$). Unfold $\mathrm{minWtDeg}$
   on both sides and conclude.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- The minimal weighted degree is invariant under injective renaming: for an
injective `ρ : σ → τ`, weight `w : τ → ℕ`, and polynomial `a`,
`minWtDeg w (rename ρ a) = minWtDeg (w ∘ ρ) a`. -/
theorem deepMinWtDegRename
    {σ : Type*} {τ : Type*} {k : Type*} [CommSemiring k]
    (ρ : σ → τ) (hρ : Function.Injective ρ) (w : τ → ℕ) (a : MvPolynomial σ k) :
    minWtDeg w (MvPolynomial.rename ρ a) = minWtDeg (w ∘ ρ) a := by
                                                                   classical
                                                                   by_cases ha : a = 0
                                                                   · subst ha; simp [minWtDeg]
                                                                   · have hne : MvPolynomial.rename ρ a ≠ 0 := by
                                                                       rw [Ne, ← map_zero (MvPolynomial.rename (R := k) ρ)]
                                                                       exact fun h => ha (MvPolynomial.rename_injective ρ hρ h)
                                                                     have hsupp : (MvPolynomial.rename ρ a).support
                                                                         = Finset.image (Finsupp.mapDomain ρ) a.support :=
                                                                       MvPolynomial.support_rename_of_injective hρ
                                                                     unfold minWtDeg
                                                                     rw [dif_neg hne, dif_neg ha]
                                                                     -- LHS: (rename ρ a).support.inf' _ (fun α => α.sum fun e n => n * w e)
                                                                     have himg : Finset.Nonempty (Finset.image (Finsupp.mapDomain ρ) a.support) := by
                                                                       rw [← hsupp]; exact MvPolynomial.support_nonempty.mpr hne
                                                                     refine (Finset.inf'_congr _ hsupp (fun x _ => rfl)).trans ?_
                                                                     rw [Finset.inf'_image]
                                                                     refine Finset.inf'_congr _ rfl ?_
                                                                     intro α hα
                                                                     show (Finsupp.mapDomain ρ α).sum (fun e n => n * w e) = α.sum (fun e n => n * (w ∘ ρ) e)
                                                                     rw [Finsupp.sum_mapDomain_index_inj hρ]
                                                                     rfl


end

section
/- Natural language: Let $(f, r) : (X, E, g) \to (X', E', g')$ be a morphism of spaces with
   indeterminates (cf. def:JMorphism), and let $p = (p_1, p_2) \in \sigma(X)$ be a specialisation
   pair. Then for every indeterminate $e' \in E'$ such that $f(p_1) \in g'(e')$ (so that $e'$
   indexes a variable of the fibre at $f(p_1)$, and correspondingly $r(e')$ indexes a variable of
   the fibre at $p_1$ since $g(r(e')) = f^{-1}(g'(e'))$), the dyadic weight of $r(e')$ at $p$ for
   the domain structure $W$ equals the dyadic weight of $e'$ at $(f(p_1), f(p_2))$ for the codomain
   structure $W'$: writing $w^W_p$ and $w^{W'}_{(f p_1, f p_2)}$ for the respective
   $\mathrm{WI\_Index\_v\_weight}$ families, $w^W_p(r(e')) = w^{W'}_{(f p_1, f p_2)}(e')$.
   Equivalently, $p_2 \in g(r(e')) \iff f(p_2) \in g'(e')$.
   By definition of $\mathrm{WI\_Index\_v\_weight}$, $w^W_p(r e') = 0$ if $p_2 \in W.g(r e')$ and
   $1$ otherwise, and $w^{W'}_{(f p_1, f p_2)}(e') = 0$ if $f(p_2) \in W'.g(e')$ and $1$ otherwise.
   By the compatibility condition $W.g(r e') = f^{-1}(W'.g(e'))$ of def:JMorphism, $p_2 \in W.g(r
   e') \iff p_2 \in f^{-1}(W'.g e') \iff f(p_2) \in W'.g(e')$. Hence the two `if` conditions
   coincide, so the weights are equal. Close by unfolding $\mathrm{WI\_Index\_v\_weight}$ and
   rewriting with $m.\mathrm{compat}$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a `JMorphism (f, r) : W → W'` and a specialisation pair `p ∈ σ(X)`, the
dyadic weight of `r e'` at `p` (domain) equals the dyadic weight of `e'` at the
`f`-image pair (codomain), for every codomain indeterminate `e'` whose support
contains `f p.1`. The matching reduces to the JMorphism support compatibility
`p.2 ∈ W.g (r e') ↔ f p.2 ∈ W'.g e'`. -/
theorem deepWeightMatch.{u, v} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type v) [Field k]
    {W : SpaceWithIndeterminates.{u, v} X} {W' : SpaceWithIndeterminates.{u, v} X'}
    (m : JMorphism W W') (p : X × X) (hp : p ∈ SigmaSpec X)
    (e' : W'.E) (he' : p.1 ∈ W.g (m.r e')) :
    WI_Index_v_weight k W p hp ⟨m.r e', he'⟩
      = WI_Index_v_weight k W' (m.f p.1, m.f p.2)
          (Specializes.map hp m.hf.continuous)
          ⟨e', by
            have h1 : p.1 ∈ m.f ⁻¹' (W'.g e') := by rw [← m.compat e']; exact he'
            exact h1⟩ := by
                           have hiff : (p.2 ∈ W.g (m.r e')) ↔ (m.f p.2 ∈ W'.g e') := by
                             have hc := m.compat e'
                             constructor
                             · intro h
                               have : p.2 ∈ m.f ⁻¹' (W'.g e') := by rw [← hc]; exact h
                               exact this
                             · intro h
                               have : p.2 ∈ m.f ⁻¹' (W'.g e') := h
                               rw [← hc] at this; exact this
                           unfold WI_Index_v_weight
                           simp only
                           by_cases h : p.2 ∈ W.g (m.r e')
                           · rw [if_pos h, if_pos (hiff.mp h)]
                           · rw [if_neg h, if_neg (fun hh => h (hiff.mpr hh))]


end

section
/- Natural language: Let $m$ be a morphism of spaces with indeterminates (JMorphism) from $W$ to
   $W'$, and let $p$ be a specialisation pair in $\sigma(X)$. Let $\rho_p$ be the injective
   relabelling of fibre indeterminates sending an indeterminate $e'$ of the codomain fibre at
   $f(p_1)$ to $m.r(e')$ in the domain fibre at $p_1$. Then for every polynomial $b$ in the codomain
   fibre ring at $f(p_1)$, the domain dyadic index valuation at $p$ of the algebra-map image of the
   renamed polynomial equals the codomain dyadic index valuation at the image pair $(f(p_1),
   f(p_2))$ of the algebra-map image of $b$.
   Reduce to the nonzero case (zero maps to zero on both sides since rename is a ring hom). For
   nonzero $b$, the renamed polynomial is nonzero (rename along an injection is injective). By
   sub-lemma 1, both valuations are $(1/2)$ raised to the corresponding minimal weighted degrees. By
   $\mathrm{deepMinWtDegRename}$, $\mathrm{minWtDeg}\,w_p\,(\mathrm{rename}\,\rho_p\,b) =
   \mathrm{minWtDeg}\,(w_p \circ \rho_p)\,b$. By $\mathrm{deepWeightMatch}$, $w_p \circ \rho_p =
   w'_{(f p_1, f p_2)}$ pointwise on the codomain fibre indeterminates. Hence the two minimal
   weighted degrees agree, so the valuations are equal.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Per-fibre rename valuation isometry at the polynomial level for the
H-morphism: for a `JMorphism W W'`, a specialisation pair `p ∈ σ(X)`, the
relabelling `ρ_p : {e' // m.f p.1 ∈ W'.g e'} → {e // p.1 ∈ W.g e}` sending
`e'` to `m.r e'`, and any polynomial `b` in the codomain fibre at `m.f p.1`,
the domain index valuation at `p` of the algebra-map image of `rename ρ_p b`
equals the codomain index valuation at `(m.f p.1, m.f p.2)` of the algebra-map
image of `b`. -/
theorem hMorphism_fracRingHom_valuation_2.{u_1, u_2} {X : Type u_1} {X' : Type u_1}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type u_2) [Field k]
    {W : SpaceWithIndeterminates.{u_1, u_2} X} {W' : SpaceWithIndeterminates.{u_1, u_2} X'}
    (m : JMorphism W W') (p : X × X) (hp : p ∈ SigmaSpec X)
    (b : WI_Ax k W' (m.f p.1)) :
    (WI_Index_v k W p hp).toValuation
        ((algebraMap (WI_Ax k W p.1) (FractionRing (WI_Ax k W p.1)))
          (MvPolynomial.rename
            (fun e : { e' // m.f p.1 ∈ W'.g e' } =>
              (⟨m.r e.1, by
                have := m.compat e.1
                rw [this]; exact e.2⟩ : { e // p.1 ∈ W.g e })) b))
      = (WI_Index_v k W' (m.f p.1, m.f p.2)
          (Specializes.map hp m.hf.continuous)).toValuation
          ((algebraMap (WI_Ax k W' (m.f p.1)) (FractionRing (WI_Ax k W' (m.f p.1)))) b) := by
                                                                                             classical
                                                                                             -- the relabelling of fibre indeterminates
                                                                                             set ρ : { e' // m.f p.1 ∈ W'.g e' } → { e // p.1 ∈ W.g e } :=
                                                                                               fun e => (⟨m.r e.1, by have := m.compat e.1; rw [this]; exact e.2⟩) with hρ
                                                                                             have hρinj : Function.Injective ρ := by
                                                                                               intro x y hxy
                                                                                               apply Subtype.ext
                                                                                               have : m.r x.1 = m.r y.1 := congrArg Subtype.val hxy
                                                                                               exact m.hr this
                                                                                             by_cases hb : b = 0
                                                                                             · subst hb
                                                                                               simp only [map_zero]
                                                                                             · -- nonzero case
                                                                                               have hbne : MvPolynomial.rename ρ b ≠ 0 := by
                                                                                                 rw [Ne, ← map_zero (MvPolynomial.rename (R := k) ρ)]
                                                                                                 exact fun h => hb (MvPolynomial.rename_injective ρ hρinj h)
                                                                                               rw [hMorphism_fracRingHom_valuation_1 k W p hp _ hbne,
                                                                                                   hMorphism_fracRingHom_valuation_1 k W' (m.f p.1, m.f p.2)
                                                                                                     (Specializes.map hp m.hf.continuous) b hb]
                                                                                               congr 1
                                                                                               -- minWtDeg w (rename ρ b) = minWtDeg w' b
                                                                                               rw [deepMinWtDegRename ρ hρinj (WI_Index_v_weight k W p hp) b]
                                                                                               congr 1
                                                                                               -- (WI_Index_v_weight k W p hp) ∘ ρ = WI_Index_v_weight k W' (..) (..)
                                                                                               funext e
                                                                                               have hw := deepWeightMatch k m p hp e.1 (by
                                                                                                 have := m.compat e.1; rw [this]; exact e.2)
                                                                                               simp only [Function.comp_apply, hρ]
                                                                                               convert hw using 2


end

section
/- Natural language: Pure polynomial relabelling identity for the H-morphism: for a JMorphism $m$
   from $W$ to $W'$, a point $x$ in $X$, and any polynomial $P$ in $k[W'.E]$, renaming along
   $\rho_x$ (which sends a fibre indeterminate $e'$ at $f(x)$ to $m.r(e')$ at $x$) the fibre
   restriction at $f(x)$ of $P$ equals the fibre restriction at $x$ of the
   indeterminate-substitution $h_0(P) = \mathrm{aeval}(e' \mapsto X(m.r\,e'))(P)$.
   By $\mathrm{MvPolynomial}$ extensionality of algebra homomorphisms it suffices to check both
   sides agree on constants and on each variable $X\,e'$. The left side is $\mathrm{rename}\,\rho_x
   \circ \mathrm{aeval}(\sigma'_{fx})$ and the right is $\mathrm{aeval}(\sigma_x) \circ h_0$, both
   $k$-algebra homs $k[W'.E] \to k[\{e : x \in W.g e\}]$. On constants both fix $C\,r$. On $X\,e'$:
   case on $f(x) \in W'.g(e')$, equivalent to $x \in W.g(m.r e')$ by $m.\mathrm{compat}$. If so,
   both reduce to $X\,\langle m.r e', \cdot\rangle$; otherwise both are $0$. Conclude by
   $\mathrm{MvPolynomial.algHom\_ext}$ (or $\mathrm{induction\_on}$).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Pure polynomial relabelling identity for the H-morphism: renaming along
`ρ_x` the fibre-restriction substitution at `f x` of `P` equals the
fibre-restriction substitution at `x` of the indeterminate-substitution
`h₀ P = aeval (fun e' => X (m.r e')) P`. -/
theorem hMorphism_fracRingHom_valuation_3.{u_1, u_2} {X : Type u_1} {X' : Type u_1}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type u_2) [Field k]
    {W : SpaceWithIndeterminates.{u_1, u_2} X} {W' : SpaceWithIndeterminates.{u_1, u_2} X'}
    (m : JMorphism W W') (x : X) (P : MvPolynomial W'.E k) :
    MvPolynomial.rename
        (fun e : { e' // m.f x ∈ W'.g e' } =>
          (⟨m.r e.1, by have := m.compat e.1; rw [this]; exact e.2⟩ : { e // x ∈ W.g e }))
        (MvPolynomial.aeval
          (fun e' : W'.E => @dite _ (m.f x ∈ W'.g e') (Classical.propDecidable _)
            (fun h => MvPolynomial.X (⟨e', h⟩ : {e' : W'.E // m.f x ∈ W'.g e'}))
            (fun _ => (0 : MvPolynomial {e' : W'.E // m.f x ∈ W'.g e'} k))) P)
      = MvPolynomial.aeval
          (fun e : W.E => @dite _ (x ∈ W.g e) (Classical.propDecidable _)
            (fun h => MvPolynomial.X (⟨e, h⟩ : {e : W.E // x ∈ W.g e}))
            (fun _ => (0 : MvPolynomial {e : W.E // x ∈ W.g e} k)))
          (MvPolynomial.aeval (fun e' : W'.E => (MvPolynomial.X (m.r e') : MvPolynomial W.E k)) P) := by
                                                                                                        classical
                                                                                                        induction P using MvPolynomial.induction_on with
                                                                                                        | C r =>
                                                                                                          simp only [MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq, MvPolynomial.rename_C]
                                                                                                        | add p q hp hq =>
                                                                                                          simp only [map_add, hp, hq]
                                                                                                        | mul_X p e' hp =>
                                                                                                          simp only [map_mul, MvPolynomial.aeval_X, hp]
                                                                                                          congr 1
                                                                                                          -- goal: rename ρ (σ'_{fx} e') = aeval σ_x (X (m.r e'))
                                                                                                          by_cases hfe : m.f x ∈ W'.g e'
                                                                                                          · -- f x ∈ W'.g e' ; then x ∈ W.g (m.r e')
                                                                                                            have hxe : x ∈ W.g (m.r e') := by
                                                                                                              have := m.compat e'; rw [this]; exact hfe
                                                                                                            rw [dif_pos hfe, dif_pos hxe, MvPolynomial.rename_X]
                                                                                                          · have hxe : x ∉ W.g (m.r e') := by
                                                                                                              have := m.compat e'
                                                                                                              intro hcontra
                                                                                                              rw [this] at hcontra
                                                                                                              exact hfe hcontra
                                                                                                            rw [dif_neg hfe, dif_neg hxe, map_zero]


end

section
/- Natural language: For a JMorphism $m$ from $W$ to $W'$ over a field $k$, applying the
   H-construction yields a morphism of springs $sH$ between the spring triples of $H(W)$ and $H(W')$
   with $sH.f = m.f$, together with a per-fibre family $\Theta$ and a pointwise pullback $\Psi$
   satisfying: the pointwise application law $\Psi q\,x = \Theta_x(q(f x))$; the base-ring
   compatibility $\Theta_x(\mathrm{algebraMap}(\mathrm{incl}\,a'\,(f x))) =
   \mathrm{algebraMap}(\mathrm{incl}\,(sH.h\,a')\,x)$; and the per-fibre valuation isometry: for
   every specialisation pair $p$ in $\sigma(X)$ and every $z$ in the codomain fibre fraction ring at
   $f(p_1)$, the index valuation of $H(W)$ at $p$ of $\Theta_{p_1}(z)$ equals the index valuation of
   $H(W')$ at the $f$-image pair of $z$. Here $\Theta_x$ is the fraction-ring map induced by
   renaming fibre indeterminates along $m.r$.
   Obtain the explicit ring hom $hH$ with generator action and fibre formula from the
   explicit-construction lemma (sub-lemma 4). Build $sH$ as the spring morphism with components $f =
   m.f$, $hf = m.hf$, $h = hH$, and $d$-compatibility supplied by $H\_morphism\_isSpringMorphism$.
   Define $\Theta_x = \mathrm{IsFractionRing.map}$ of $\mathrm{rename}\,\rho_x$ (injective since
   $m.r$ is), and $\Psi$ as the pointwise ring hom $q \mapsto (x \mapsto \Theta_x(q(f x)))$. The
   application law is definitional. For the base compatibility, both
   $\Theta_x(\mathrm{algebraMap}(\mathrm{incl}\,a'\,(f x)))$ and
   $\mathrm{algebraMap}(\mathrm{incl}\,(hH\,a')\,x)$ reduce, via $\mathrm{IsFractionRing.map}$ on
   $\mathrm{algebraMap}$, $\mathrm{WI\_springTriple\_incl\_apply}$ and the fibre formula for $hH$,
   to the pure polynomial identity of sub-lemma 3 (with $P = a'(f x)$). For the valuation isometry,
   write $z$ as a fraction $\mathrm{algebraMap}(c)/\mathrm{algebraMap}(d)$; valuations are
   multiplicative over fractions, $\Theta_x$ sends $\mathrm{algebraMap}(c)$ to
   $\mathrm{algebraMap}(\mathrm{rename}\,\rho_x\,c)$, and sub-lemma 2 gives the per-polynomial
   isometry, so the two valuations agree.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- For a `JMorphism W W'` over a field `k`, the H-construction yields a spring
morphism `sH : SpringMorphism (H k W).toSpring (H k W').toSpring` with `sH.f = m.f`,
together with per-fibre maps `Θ` (the rename-induced fraction-ring maps) and the
pointwise pullback `Ψ`, satisfying the application law `hΨapp`, the base
compatibility `hΘ`, and the per-fibre valuation isometry `hΘval` (exactly the
bundle consumed by `mInducedHom_maps_iteratedExtension`). -/
theorem hMorphism_fracRingHom_valuation.{u} {X : Type u} {X' : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace X'] [SpectralSpace X']
    (k : Type u) [Field k]
    (W : SpaceWithIndeterminates.{u, u} X) (W' : SpaceWithIndeterminates.{u, u} X')
    (m : JMorphism W W') :
    ∃ (sH : SpringMorphism (H k W).toSpring (H k W').toSpring)
      (Θ : (x : X) → (FractionRing (WI_Ax k W' (sH.f x)) →+* FractionRing (WI_Ax k W x)))
      (Ψ : ((y : X') → FractionRing (WI_Ax k W' y)) →+* ((x : X) → FractionRing (WI_Ax k W x))),
        sH.f = m.f ∧
        (∀ (q : (y : X') → FractionRing (WI_Ax k W' y)) (x : X),
          Ψ q x = Θ x (q (sH.f x))) ∧
        (∀ (a' : WI_A k W') (x : X),
          Θ x (algebraMap (WI_Ax k W' (sH.f x)) (FractionRing (WI_Ax k W' (sH.f x)))
              ((H k W').toSpring.incl a' (sH.f x)))
            = algebraMap (WI_Ax k W x) (FractionRing (WI_Ax k W x))
                ((H k W).toSpring.incl (sH.h a') x)) ∧
        (∀ (p : X × X) (hp : p ∈ SigmaSpec X)
            (z : FractionRing (WI_Ax k W' (sH.f p.1))),
          ((H k W).index.v p hp).toValuation (Θ p.1 z)
            = ((H k W').index.v (sH.f p.1, sH.f p.2)
                (Specializes.map hp sH.hf.continuous)).toValuation z) := by
                                                                           classical
                                                                           -- explicit hH with generator action and fibre formula (sub-lemma 4)
                                                                           obtain ⟨hH, hHex, hHfib⟩ := hMorphism_fracRingHom_valuation_4 k m
                                                                           -- constant action of hH derived from the fibre formula
                                                                           have hHc : ∀ r : k,
                                                                               ((hH ⟨fun _ : X' => MvPolynomial.C r,
                                                                                     Subring.subset_closure (Set.mem_union_left _ ⟨r, rfl⟩)⟩ :
                                                                                   X → MvPolynomial W.E k))
                                                                                 = fun _ : X => MvPolynomial.C r := by
                                                                             intro r
                                                                             funext x
                                                                             rw [hHfib ⟨fun _ : X' => MvPolynomial.C r,
                                                                                   Subring.subset_closure (Set.mem_union_left _ ⟨r, rfl⟩)⟩ x]
                                                                             simp [H_morphism_h0, MvPolynomial.aeval_C, MvPolynomial.algebraMap_eq]
                                                                           -- the H-spring morphism
                                                                           let sH : SpringMorphism (H k W).toSpring (H k W').toSpring :=
                                                                             { f := m.f, hf := m.hf, h := hH,
                                                                               d_compat := H_morphism_isSpringMorphism k m hH hHex hHc }
                                                                           -- per-fibre relabelling and its injectivity
                                                                           have hρinj : ∀ x : X, Function.Injective
                                                                               (fun e : { e' // m.f x ∈ W'.g e' } =>
                                                                                 (⟨m.r e.1, by have := m.compat e.1; rw [this]; exact e.2⟩ : { e // x ∈ W.g e })) := by
                                                                             intro x p q hpq
                                                                             apply Subtype.ext
                                                                             have : m.r p.1 = m.r q.1 := congrArg Subtype.val hpq
                                                                             exact m.hr this
                                                                           -- per-fibre fraction-ring map
                                                                           let Θ : (x : X) → (FractionRing (WI_Ax k W' (m.f x)) →+* FractionRing (WI_Ax k W x)) :=
                                                                             fun x => IsFractionRing.map (A := WI_Ax k W' (m.f x)) (B := WI_Ax k W x)
                                                                               (K := FractionRing (WI_Ax k W' (m.f x))) (L := FractionRing (WI_Ax k W x))
                                                                               (j := (MvPolynomial.rename
                                                                                 (fun e : { e' // m.f x ∈ W'.g e' } =>
                                                                                   (⟨m.r e.1, by have := m.compat e.1; rw [this]; exact e.2⟩ :
                                                                                     { e // x ∈ W.g e }))).toRingHom)
                                                                               (by
                                                                                 intro a b hab
                                                                                 exact MvPolynomial.rename_injective _ (hρinj x) hab)
                                                                           -- the pullback Ψ
                                                                           let Ψ : ((y : X') → FractionRing (WI_Ax k W' y)) →+* ((x : X) → FractionRing (WI_Ax k W x)) :=
                                                                             Pi.ringHom (fun x => (Θ x).comp (Pi.evalRingHom (fun y => FractionRing (WI_Ax k W' y)) (m.f x)))
                                                                           refine ⟨sH, Θ, Ψ, rfl, ?_, ?_, ?_⟩
                                                                           · -- hΨapp
                                                                             intro q x; rfl
                                                                           · -- hΘ
                                                                             intro a' x
                                                                             show (Θ x) ((algebraMap (WI_Ax k W' (m.f x)) (FractionRing (WI_Ax k W' (m.f x))))
                                                                                 ((WI_springTriple k W').incl a' (m.f x)))
                                                                               = (algebraMap (WI_Ax k W x) (FractionRing (WI_Ax k W x)))
                                                                                   ((WI_springTriple k W).incl (hH a') x)
                                                                             -- Θ x of algebraMap = algebraMap of rename
                                                                             rw [show (Θ x) ((algebraMap (WI_Ax k W' (m.f x)) (FractionRing (WI_Ax k W' (m.f x))))
                                                                                   ((WI_springTriple k W').incl a' (m.f x)))
                                                                                 = (algebraMap (WI_Ax k W x) (FractionRing (WI_Ax k W x)))
                                                                                     ((MvPolynomial.rename
                                                                                       (fun e : { e' // m.f x ∈ W'.g e' } =>
                                                                                         (⟨m.r e.1, by have := m.compat e.1; rw [this]; exact e.2⟩ :
                                                                                           { e // x ∈ W.g e })))
                                                                                       ((WI_springTriple k W').incl a' (m.f x)))
                                                                                 from IsLocalization.map_eq _ _]
                                                                             congr 1
                                                                             -- rename ρ (incl a' (fx)) = incl (hH a') x
                                                                             rw [WI_springTriple_incl_apply k W' a' (m.f x),
                                                                                 WI_springTriple_incl_apply k W (hH a') x, hHfib a' x]
                                                                             exact hMorphism_fracRingHom_valuation_3 k m x ((a' : X' → MvPolynomial W'.E k) (m.f x))
                                                                           · -- hΘval
                                                                             intro p hp z
                                                                             obtain ⟨x, y, hy, hxy⟩ := IsFractionRing.div_surjective
                                                                               (A := WI_Ax k W' (m.f p.1)) (K := FractionRing (WI_Ax k W' (m.f p.1))) z
                                                                             subst hxy
                                                                             rw [map_div₀ (Θ p.1), map_div₀, map_div₀]
                                                                             congr 1
                                                                             · -- numerator
                                                                               rw [show (Θ p.1) ((algebraMap (WI_Ax k W' (m.f p.1)) (FractionRing (WI_Ax k W' (m.f p.1)))) x)
                                                                                     = (algebraMap (WI_Ax k W p.1) (FractionRing (WI_Ax k W p.1)))
                                                                                         ((MvPolynomial.rename
                                                                                           (fun e : { e' // m.f p.1 ∈ W'.g e' } =>
                                                                                             (⟨m.r e.1, by have := m.compat e.1; rw [this]; exact e.2⟩ :
                                                                                               { e // p.1 ∈ W.g e }))) x)
                                                                                   from IsLocalization.map_eq _ _]
                                                                               exact hMorphism_fracRingHom_valuation_2 k m p hp x
                                                                             · -- denominator
                                                                               rw [show (Θ p.1) ((algebraMap (WI_Ax k W' (m.f p.1)) (FractionRing (WI_Ax k W' (m.f p.1)))) y)
                                                                                     = (algebraMap (WI_Ax k W p.1) (FractionRing (WI_Ax k W p.1)))
                                                                                         ((MvPolynomial.rename
                                                                                           (fun e : { e' // m.f p.1 ∈ W'.g e' } =>
                                                                                             (⟨m.r e.1, by have := m.compat e.1; rw [this]; exact e.2⟩ :
                                                                                               { e // p.1 ∈ W.g e }))) y)
                                                                                   from IsLocalization.map_eq _ _]
                                                                               exact hMorphism_fracRingHom_valuation_2 k m p hp y


end

section
/- Natural language: Let $X$ and $Y$ be spectral spaces and $f : X \to Y$ a spectral map (cf.
   SectionTwo \texttt{def:SpectralMap}). Then there exist reduced commutative rings $A$ and $B$,
   homeomorphisms
   \[
   \alpha : X \xrightarrow{\ \simeq\ } \mathrm{Spec}\,A,
   \qquad
   \beta : Y \xrightarrow{\ \simeq\ } \mathrm{Spec}\,B,
   \]
   and a ring homomorphism $h : B \to A$, such that $f$ is realised by $\mathrm{Spec}\,h$ under
   these identifications:
   \[
   \mathrm{Spec}\,h \circ \alpha \;=\; \beta \circ f,
   \]
   where $\mathrm{Spec}\,h := \mathrm{comap}\,h : \mathrm{Spec}\,A \to \mathrm{Spec}\,B$.
   Fix any field $k$. Equip $X$ with its tautological indeterminate structure $I := (X, Q(X),
   \mathrm{id}_{Q(X)})$ (cf. \texttt{def:G0\_dom}) and $Y$ with the $X$-indexed indeterminate
   structure $I' := (Y, Q(X) \times Q(Y), \pi)$ (cf. \texttt{def:G0\_cod}); the latter is a space
   with indeterminates by \texttt{lem:G0\_cod\_isSWI}. Let $(f, \rho) : I \to I'$ be the
   $G_0$-morphism of $f$ (cf. \texttt{def:G0\_morphism}).

   Apply the H-construction to $I$ and $I'$: by SectionSix \texttt{def:H} these are simple indexed
   springs $H(I)$ and $H(I')$, and by \texttt{def:H\_morphism} the $G_0$-morphism induces $H(f,
   \rho) = (f, h_H)$, a morphism of springs by \texttt{lem:H\_morphism\_isSpringMorphism}. Apply the
   M-construction: by \texttt{def:M\_morphism} we obtain $M(f, h_H) = (f, h)$ where $h := M(h_H) :
   M(H(I')) \to M(H(I))$, a morphism of springs by \texttt{lem:M\_morphism\_isSpringMorphism}.

   Let $A$ be the underlying ring of $M(H(I))$ and $B$ the underlying ring of $M(H(I'))$; both are
   reduced. By SectionFive \texttt{MAffine}, $M(H(I))$ and $M(H(I'))$ are affine springs over $X$
   and $Y$ respectively, so by SectionSix \texttt{lem:AffineSpring\_homeo} their canonical maps are
   homeomorphisms
   \[
   \alpha := \Phi : X \xrightarrow{\ \simeq\ } \mathrm{Spec}\,A,
   \qquad
   \beta := \Phi' : Y \xrightarrow{\ \simeq\ } \mathrm{Spec}\,B.
   \]
   Finally, $(f, h)$ is a morphism of springs, so by \texttt{lem:Phi\_naturality} $\mathrm{Spec}\,h
   \circ \Phi = \Phi' \circ f$, i.e.\ $\mathrm{Spec}\,h \circ \alpha = \beta \circ f$, with
   $\mathrm{Spec}\,h = \mathrm{comap}\,h : \mathrm{Spec}\,A \to \mathrm{Spec}\,B$. This exhibits $f$
   as $\mathrm{Spec}\,h$ under $\alpha, \beta$, as required.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
/-- Morphism inversion: for spectral spaces `X`, `Y` and a spectral map `f : X → Y`,
there exist reduced commutative rings `A` and `B`, homeomorphisms `α : X ≃ₜ Spec A` and
`β : Y ≃ₜ Spec B`, and a ring homomorphism `h : B →+* A`, such that `f` is realised by
`Spec h := PrimeSpectrum.comap h` under these identifications:
`Spec h ∘ α = β ∘ f`. -/
theorem MorphismInversion.{u} {X : Type u} {Y : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y] [SpectralSpace Y]
    (f : X → Y) (hf : IsSpectralMap f) :
    ∃ (A : Type u) (B : Type u) (_ : CommRing A) (_ : CommRing B)
      (_ : IsReduced A) (_ : IsReduced B)
      (α : X ≃ₜ PrimeSpectrum A) (β : Y ≃ₜ PrimeSpectrum B) (h : B →+* A),
        PrimeSpectrum.comap h ∘ α = β ∘ f := by
                                               -- Fix a field k in Type u
                                               let k : Type u := ULift.{u} ℚ
                                               -- The two spaces with indeterminates
                                               let W : SpaceWithIndeterminates.{u, u} X := G0_dom f hf
                                               let W' : SpaceWithIndeterminates.{u, u} Y := G0_cod Y
                                               -- The G0-morphism (a genuine injective JMorphism)
                                               let m : JMorphism W W' := G0_morphism f hf
                                               -- H-construction: indexed springs over X and Y
                                               let iA : IndexedSpring X (WI_A k W) (WI_Ax k W) := H k W
                                               let iA' : IndexedSpring Y (WI_A k W') (WI_Ax k W') := H k W'
                                               -- The concrete H-morphism bundle: spring morphism + Θ, Ψ with the valuation isometry
                                               obtain ⟨sH, Θ, Ψ, hsHf, hΨapp, hΘ, hΘval⟩ := hMorphism_fracRingHom_valuation k W W' m
                                               -- Ψ maps M iA' into M iA (via the iterated-extension stage induction)
                                               have hΨmaps : ∀ q : M iA', Ψ (q : (y : Y) → FractionRing (WI_Ax k W' y)) ∈ M iA := by
                                                 intro q
                                                 have hmem := mInducedHom_maps_iteratedExtension sH Θ Ψ hΨapp hΘ hΘval
                                                 obtain ⟨n, hn⟩ := (M_mem_iff_exists_n iA' (q : (y : Y) → FractionRing (WI_Ax k W' y))).mp q.2
                                                 exact (M_mem_iff_exists_n iA _).mpr ⟨n, hmem n _ hn⟩
                                               -- The induced M-morphism g and its agreement spec
                                               obtain ⟨g, hg, _⟩ := M_inducedHom sH Ψ hΨmaps
                                               -- The M-construction yields a spring morphism between the M-spring-triples
                                               let sM : SpringMorphism (MSpringTriple iA) (MSpringTriple iA') :=
                                                 { f := sH.f, hf := sH.hf, h := g,
                                                   d_compat := fun a => M_morphism_isSpringMorphism sH Θ Ψ hΨapp g hg a }
                                               -- Homeomorphisms via mInversion_homeo (simplicity from WI_isSimple)
                                               haveI : IsReduced (M iA) := M_isReduced iA
                                               haveI : IsReduced (M iA') := M_isReduced iA'
                                               obtain ⟨α, hα⟩ := mInversion_homeo iA (WI_isSimple k W)
                                               obtain ⟨β, hβ⟩ := mInversion_homeo iA' (WI_isSimple k W')
                                               -- Naturality of Φ along sM
                                               have hnat := Phi_naturality sM
                                               have hsMf : sM.f = f := hsHf
                                               refine ⟨M iA, M iA', inferInstance, inferInstance, inferInstance, inferInstance, α, β, g, ?_⟩
                                               rw [hα, hβ]
                                               funext x
                                               have := congrFun hnat x
                                               simp only [Function.comp_apply]
                                               rw [← hsMf]
                                               exact this


end
