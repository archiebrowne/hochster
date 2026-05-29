import Hochster.SectionOne


section
/- Natural language: Suppose $X$ is a spectral space and $x,y\in X$. Then one of the following must
   hold:
   \begin{enumerate}
   \item there exist $s,t\subseteq X$ such that $s$ and $t$ are open in $X$'s original topology,
   $x\in s$, $y\in t$, and $s\cap t=\emptyset$;
   \item there exists $z\in X$ such that both $x$ and $y$ are in the closure of $\{z\}$ in terms of
   the original topology on $X$.
   \end{enumerate}
   Assume the first alternative fails (no disjoint open neighbourhoods of $x$ and $y$); we produce a
   $z$ with $x, y \in \overline{\{z\}}$. Let $C$ be the collection of compact open subsets of $X$
   that contain $x$ or contain $y$. \textbf{Step 1: every element of $C$ is closed in $(X,
   \text{patch})$.} Compact opens are closed in the patch topology, since their complements are
   patch-open by \texttt{aux:isOpen\_patchTopology\_of\_compl\_isCompact\_isOpen}. \textbf{Step 2:
   any finite intersection of elements of $C$ is nonempty.} Let $D$ be a finite subfamily of $C$,
   and partition it as $D = D_1 \cup D_2$ where $D_1$ consists of elements containing $x$ and $D_2$
   of those containing $y$. Then $\bigcap D_1$ is an open neighbourhood of $x$ (finite intersection
   of opens containing $x$) and $\bigcap D_2$ is an open neighbourhood of $y$. Since the first
   alternative fails, these two neighbourhoods must intersect, so $\bigcap D = (\bigcap D_1) \cap
   (\bigcap D_2) \neq \emptyset$. \textbf{Step 3: apply compactness in patch topology.} $(X,
   \text{patch})$ is compact (\texttt{aux:patch\_topology\_compact}), and $C$ is a family of closed
   sets in $(X, \text{patch})$ with the finite intersection property (by Step 2). Hence $\bigcap C
   \neq \emptyset$. Pick $z \in \bigcap C$. \textbf{Step 4: $x, y \in \overline{\{z\}}$.} If $x
   \notin \overline{\{z\}}$, by \texttt{PrespectralSpace.isTopologicalBasis} there exists a compact
   open $o \subseteq X$ with $x \in o$ and $z \notin o$; but then $o \in C$ forces $z \in o$,
   contradiction. Same for $y$. (Automation hint: use \texttt{CompactSpace.iInter\_nonempty} or a
   direct FIP argument; the partition step uses \texttt{Finset.subset\_union} on the predicate
   ``contains $x$''.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem T2_or_common_specialization
    {X : Type*} [TopologicalSpace X] [SpectralSpace X] (x y : X) :
    (∃ s t : Set X, IsOpen s ∧ IsOpen t ∧ x ∈ s ∧ y ∈ t ∧ s ∩ t = ∅) ∨
      (∃ z : X, x ∈ closure ({z} : Set X) ∧ y ∈ closure ({z} : Set X)) := by

  classical
  by_contra h
  push_neg at h
  obtain ⟨h_sep, h_spec⟩ := h
  -- h_sep : ∀ s t, IsOpen s → IsOpen t → x ∈ s → y ∈ t → (s ∩ t).Nonempty
  -- h_spec : ∀ z, x ∈ closure {z} → y ∉ closure {z}
  -- Index the compact opens containing x or y by a subtype.
  let S : Type _ := { U : Set X // IsOpen U ∧ IsCompact U ∧ (x ∈ U ∨ y ∈ U) }
  let t : S → Set X := fun s => s.1
  -- Each set is patch-closed.
  have h_patch_closed : ∀ s : S, @IsClosed X (patchTopology X) (t s) := by
    intro s
    have hOpen : IsOpen s.1 := s.2.1
    have hCompact : IsCompact s.1 := s.2.2.1
    have hcompl : (patchTopology X).IsOpen (s.1)ᶜ :=
      isOpen_patchTopology_of_compl_isCompact_isOpen hOpen hCompact
    exact @IsClosed.mk X (patchTopology X) s.1 hcompl
  -- FIP for any finite subfamily.
  have h_fip : ∀ F : Finset S, (⋂ s ∈ F, t s).Nonempty := by
    intro F
    -- Split F by predicate "x ∈ U".
    let Fx : Finset S := F.filter (fun s => x ∈ s.1)
    let Fy : Finset S := F.filter (fun s => x ∉ s.1)
    -- ⋂ Fx is an open nbhd of x; ⋂ Fy is an open nbhd of y.
    have hxInter : x ∈ ⋂ s ∈ Fx, t s := by
      simp only [Set.mem_iInter]
      intro s hs
      simp only [Fx, Finset.mem_filter] at hs
      exact hs.2
    have hyInter : y ∈ ⋂ s ∈ Fy, t s := by
      simp only [Set.mem_iInter]
      intro s hs
      simp only [Fy, Finset.mem_filter] at hs
      rcases s.2.2.2 with hxU | hyU
      · exact absurd hxU hs.2
      · exact hyU
    have hxOpen : IsOpen (⋂ s ∈ Fx, t s) := by
      apply Set.Finite.isOpen_biInter (Finset.finite_toSet _)
      intro s _; exact s.2.1
    have hyOpen : IsOpen (⋂ s ∈ Fy, t s) := by
      apply Set.Finite.isOpen_biInter (Finset.finite_toSet _)
      intro s _; exact s.2.1
    have hxy_meet : ((⋂ s ∈ Fx, t s) ∩ (⋂ s ∈ Fy, t s)).Nonempty :=
      h_sep _ _ hxOpen hyOpen hxInter hyInter
    -- F = Fx ∪ Fy as Finsets
    have hunion : F = Fx ∪ Fy := by
      ext s
      simp only [Fx, Fy, Finset.mem_union, Finset.mem_filter]
      constructor
      · intro hs
        by_cases hx : x ∈ s.1
        · left; exact ⟨hs, hx⟩
        · right; exact ⟨hs, hx⟩
      · rintro (⟨hs, _⟩ | ⟨hs, _⟩) <;> exact hs
    -- Rewrite the intersection.
    have hbi : (⋂ s ∈ F, t s) = (⋂ s ∈ Fx, t s) ∩ (⋂ s ∈ Fy, t s) := by
      rw [hunion]
      ext z
      simp only [Set.mem_inter_iff, Set.mem_iInter, Finset.mem_union]
      constructor
      · intro h
        exact ⟨fun s hs => h s (Or.inl hs), fun s hs => h s (Or.inr hs)⟩
      · rintro ⟨h1, h2⟩ s (hs | hs)
        · exact h1 s hs
        · exact h2 s hs
    rw [hbi]
    exact hxy_meet
  -- Compactness of patch topology gives nonempty intersection of all of C.
  haveI : @CompactSpace X (patchTopology X) := patch_topology_compact X
  have h_all : (⋂ s : S, t s).Nonempty :=
    @CompactSpace.iInter_nonempty X (patchTopology X) S _ t h_patch_closed h_fip
  obtain ⟨z, hz⟩ := h_all
  -- z is in every compact open containing x or y.
  have hbasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsOpen U ∧ IsCompact U} :=
    PrespectralSpace.isTopologicalBasis
  have hx_cl : x ∈ closure ({z} : Set X) := by
    rw [mem_closure_iff]
    intro o hO hxO
    obtain ⟨U, ⟨hU_open, hU_cpt⟩, hxU, hUo⟩ := hbasis.mem_nhds_iff.mp (hO.mem_nhds hxO)
    have hzU : z ∈ U := Set.mem_iInter.mp hz ⟨U, hU_open, hU_cpt, Or.inl hxU⟩
    exact ⟨z, hUo hzU, rfl⟩
  have hy_cl : y ∈ closure ({z} : Set X) := by
    rw [mem_closure_iff]
    intro o hO hyO
    obtain ⟨U, ⟨hU_open, hU_cpt⟩, hyU, hUo⟩ := hbasis.mem_nhds_iff.mp (hO.mem_nhds hyO)
    have hzU : z ∈ U := Set.mem_iInter.mp hz ⟨U, hU_open, hU_cpt, Or.inr hyU⟩
    exact ⟨z, hUo hzU, rfl⟩
  exact h_spec z hx_cl hy_cl


end

section
/- Natural language: Let $X$, $Y$ be spectral spaces and $f : X \to Y$ a spectral map. Then $f$ is
   continuous with respect to the patch topologies on $X$ and $Y$.
   By the definition of \texttt{patchTopology} as \texttt{generateFrom (patchSubbasis Y)}, it
   suffices (via \texttt{continuous\_generateFrom\_iff}) to show that for any subbasis element $s
   \in $ \texttt{patchSubbasis Y}, the preimage $f^{-1}(s)$ is open in the patch topology on $X$.
   Two cases for $s$ in \texttt{patchSubbasis Y}: either (a) $s$ is compact open in the original
   topology of $Y$, or (b) $s = o^c$ for some compact open $o \subseteq Y$. \textbf{Case (a):} Since
   $f$ is spectral, $f^{-1}(s)$ is compact, and since $s$ is open and $f$ is continuous
   (\texttt{IsSpectralMap.continuous}), $f^{-1}(s)$ is open. Hence $f^{-1}(s)$ is compact open, so
   it lies in \texttt{patchSubbasis X} and is open in the patch topology of $X$
   (\texttt{TopologicalSpace.isOpen\_generateFrom\_of\_mem}). \textbf{Case (b):} $f^{-1}(o^c) =
   (f^{-1}(o))^c$, and $f^{-1}(o)$ is compact open by case (a)'s argument applied to $o$; hence
   $f^{-1}(s)$ is the complement of a compact open and thus open in the patch topology of $X$
   (\texttt{aux:isOpen\_patchTopology\_of\_compl\_isCompact\_isOpen}).
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem isSpectralMap_imp_patch_continuous
    {X Y : Type*} [TopologicalSpace X] [SpectralSpace X]
    [TopologicalSpace Y] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) :
    @Continuous X Y (patchTopology X) (patchTopology Y) f := by

  -- patchTopology Y = generateFrom (patchSubbasis Y).
  -- It suffices to show f⁻¹ s is patch-open in X for every s in patchSubbasis Y.
  rw [show patchTopology Y = TopologicalSpace.generateFrom (patchSubbasis Y) from rfl]
  rw [@continuous_generateFrom_iff X Y f (patchTopology X) (patchSubbasis Y)]
  intro s hs
  -- hs : s ∈ patchSubbasis Y, i.e. (IsOpen s ∧ IsCompact s) ∨ (∃ V, IsOpen V ∧ IsCompact V ∧ s = Vᶜ)
  rcases hs with ⟨hsO, hsC⟩ | ⟨V, hVO, hVC, hsV⟩
  · -- Case (a): s compact open.
    -- f⁻¹ s is compact (since hf is spectral), open (since f continuous, s open),
    -- so compact open in X, hence patch-open.
    have hfO : IsOpen (f ⁻¹' s) := hsO.preimage hf.continuous
    have hfC : IsCompact (f ⁻¹' s) := hf.isCompact_preimage_of_isOpen hsO hsC
    exact isOpen_patchTopology_of_isCompact_isOpen hfO hfC
  · -- Case (b): s = Vᶜ for V compact open.
    -- f⁻¹ (Vᶜ) = (f⁻¹ V)ᶜ; f⁻¹ V is compact open, so (f⁻¹ V)ᶜ is patch-open.
    have hfO : IsOpen (f ⁻¹' V) := hVO.preimage hf.continuous
    have hfC : IsCompact (f ⁻¹' V) := hf.isCompact_preimage_of_isOpen hVO hVC
    rw [hsV, Set.preimage_compl]
    exact isOpen_patchTopology_of_compl_isCompact_isOpen hfO hfC


end

section
/- Natural language: Let $X$ be a prespectral topological space. Then the patch topology on $X$ is
   finer than the original topology — i.e., every original-open set is patch-open. In Lean's partial
   order on \texttt{TopologicalSpace X} (where $t \le s$ means every $s$-open is $t$-open, so $t$ is
   finer), this is $\text{patchTopology}(X) \le \tau_{\text{orig}}$.
   Since $X$ is prespectral, compact opens form a basis
   (\texttt{PrespectralSpace.isTopologicalBasis}), so every original-open is a union of compact
   opens. Each compact open is in \texttt{patchSubbasis}, hence patch-open. Patch-opens are closed
   under arbitrary unions. So every original-open is patch-open; equivalently
   $\text{patchTopology}(X) \le \tau_{\text{orig}}$ in Lean's convention.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem patchTopology_le_original
    (X : Type*) [TopologicalSpace X] [PrespectralSpace X] :
    patchTopology X ≤ (inferInstance : TopologicalSpace X) := by

  refine TopologicalSpace.le_def.mpr ?_
  intro U hU
  -- hU : (original).IsOpen U; goal: (patchTopology X).IsOpen U
  have hU2 : ∀ a ∈ U, ∃ V ∈ {V : Set X | IsOpen V ∧ IsCompact V}, a ∈ V ∧ V ⊆ U :=
    PrespectralSpace.isTopologicalBasis.isOpen_iff.mp hU
  have hU_eq : U = ⋃ (V : {V : Set X // IsOpen V ∧ IsCompact V ∧ V ⊆ U}), V.1 := by
    ext a
    refine ⟨fun haU => ?_, ?_⟩
    · obtain ⟨V, ⟨hVO, hVC⟩, haV, hVsub⟩ := hU2 a haU
      exact Set.mem_iUnion.mpr ⟨⟨V, hVO, hVC, hVsub⟩, haV⟩
    · rintro ha
      obtain ⟨V, haV⟩ := Set.mem_iUnion.mp ha
      exact V.2.2.2 haV
  rw [hU_eq]
  exact @isOpen_iUnion _ _ (patchTopology X) _
    (fun V => isOpen_patchTopology_of_isCompact_isOpen V.2.1 V.2.2.1)


end

section
/- Natural language: Let $X$, $Y$ be spectral spaces and $f : X \to Y$ a function. Assume $f$ is
   continuous with respect to the original topologies on $X$ and $Y$, and continuous with respect to
   the patch topologies on $X$ and $Y$. Then $f$ is spectral.
   It suffices to show: for any compact open $o \subseteq Y$, the preimage $f^{-1}(o)$ is compact.
   Since $o$ is compact open in the original topology of $Y$, its complement $o^c$ is open in the
   patch topology of $Y$ (\texttt{aux:isOpen\_patchTopology\_of\_compl\_isCompact\_isOpen}), so $o$
   is closed in the patch topology of $Y$. By patch-continuity of $f$, $f^{-1}(o)$ is closed in the
   patch topology of $X$. Since $X$ is spectral, $X$ is compact in its patch topology
   (\texttt{aux:patch\_topology\_compact}). A closed subset of a compact space is compact, so
   $f^{-1}(o)$ is compact in the patch topology of $X$ (apply \texttt{IsClosed.isCompact} in the
   patch-topology instance). Now we transfer this to the original topology: any open cover of
   $f^{-1}(o)$ in the original topology is also an open cover in the patch topology (every
   original-topology open set is patch-open), so it admits a finite subcover, whence $f^{-1}(o)$ is
   compact in the original topology of $X$. (Automation hint: use the fact that
   \texttt{patchTopology X} is finer than the original topology, then
   \texttt{IsCompact.of\_isCompact\_finer} / direct unfold of compactness.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem patch_continuous_imp_isSpectralMap
    {X Y : Type*} [TopologicalSpace X] [SpectralSpace X]
    [TopologicalSpace Y] [SpectralSpace Y] {f : X → Y}
    (h_cont : Continuous f)
    (h_patch : @Continuous X Y (patchTopology X) (patchTopology Y) f) :
    IsSpectralMap f := by

  refine ⟨h_cont, ?_⟩
  intro o ho_open ho_cpt
  -- Goal: IsCompact (f ⁻¹' o) in original topology of X.
  -- Step 1: o is closed in patch topology of Y.
  have ho_patchClosed : @IsClosed Y (patchTopology Y) o :=
    @IsClosed.mk Y (patchTopology Y) o
      (isOpen_patchTopology_of_compl_isCompact_isOpen ho_open ho_cpt)
  -- Step 2: f ⁻¹' o is closed in patch topology of X (by patch-continuity).
  have hfo_patchClosed : @IsClosed X (patchTopology X) (f ⁻¹' o) :=
    @IsClosed.preimage X Y (patchTopology X) (patchTopology Y) f h_patch o ho_patchClosed
  -- Step 3: X is patch-compact.
  haveI hXc : @CompactSpace X (patchTopology X) := patch_topology_compact X
  -- Step 4: f ⁻¹' o is compact in patch topology of X.
  have hfo_patchCompact : @IsCompact X (patchTopology X) (f ⁻¹' o) :=
    @IsClosed.isCompact X (patchTopology X) _ hXc hfo_patchClosed
  -- Step 5: patch-compact → original-compact via continuous identity.
  have hle : patchTopology X ≤ (inferInstance : TopologicalSpace X) :=
    patchTopology_le_original X
  have hid : @Continuous X X (patchTopology X) (inferInstance : TopologicalSpace X) id :=
    continuous_id_of_le hle
  have himg : IsCompact (id '' (f ⁻¹' o)) :=
    @IsCompact.image X X (patchTopology X) inferInstance _ _ hfo_patchCompact hid
  simpa using himg


end

section
/- Natural language: % SOURCE-LABEL: SpecMapIff
   Given two spectral spaces $X$, $Y$ and a map $f:X\rightarrow Y$. Then $f$ is spectral if and only
   if the following hold:
   \begin{enumerate}
   \item $f$ is continuous in terms of the original topologies on $X$ and $Y$, and
   \item $f$ is continuous in terms of the patch topologies on $X$ and $Y$.
   \end{enumerate}
   Split into the two implications. \textbf{Forward direction (spectral $\Rightarrow$ both
   continuities).} Original-topology continuity is part of the definition of spectral
   (\texttt{IsSpectralMap.continuous}). Patch-topology continuity is
   \texttt{aux:isSpectralMap\_imp\_patch\_continuous}. \textbf{Backward direction (both continuities
   $\Rightarrow$ spectral).} \texttt{aux:patch\_continuous\_imp\_isSpectralMap}. (Automation hint:
   \texttt{refine \textlangle{}fun hf => \textlangle{}hf.continuous,
   aux:isSpectralMap\_imp\_patch\_continuous hf\textrangle{}, fun \textlangle{}h1, h2\textrangle{}
   => aux:patch\_continuous\_imp\_isSpectralMap h1 h2\textrangle{}}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem SpecMapIff
    {X Y : Type*} [TopologicalSpace X] [SpectralSpace X]
    [TopologicalSpace Y] [SpectralSpace Y] (f : X → Y) :
    IsSpectralMap f ↔
      Continuous f ∧ @Continuous X Y (patchTopology X) (patchTopology Y) f := by

  refine ⟨fun hf => ⟨hf.continuous, isSpectralMap_imp_patch_continuous hf⟩,
    fun ⟨h1, h2⟩ => patch_continuous_imp_isSpectralMap h1 h2⟩


end

section
/- Natural language: % SOURCE-LABEL: SpecImPat
   Given two spectral spaces $X$, $Y$ and a spectral map $f:X\rightarrow Y$. Then $f(X)$ is a patch
   in $Y$.
   We show $f(X)$ is closed in the patch topology on $Y$ (which is the meaning of ``$f(X)$ is a
   patch in $Y$''). \textbf{Step 1: $f(X)$ is compact in the patch topology on $Y$.} By
   \autoref{lem:SpecMapIff} (using $f$ spectral), $f$ is continuous from $(X, \text{patch})$ to $(Y,
   \text{patch})$. Since $X$ is spectral, $(X, \text{patch})$ is compact
   (\texttt{aux:patch\_topology\_compact}). The continuous image of a compact space is compact
   (\texttt{IsCompact.image} applied in the patch instance, with target \texttt{Set.range f}), so
   $f(X)$ is compact in the patch topology on $Y$. \textbf{Step 2: closed.} Since $Y$ is spectral,
   $(Y, \text{patch})$ is Hausdorff (\texttt{aux:patch\_topology\_hausdorff}). A compact subset of a
   Hausdorff space is closed (\texttt{IsCompact.isClosed}), so $f(X)$ is closed in the patch
   topology on $Y$, i.e.\ a patch in $Y$. (Automation hint: \texttt{exact
   (((aux:patch\_topology\_compact).isCompact\_univ.image hf\_patch).isClosed)}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem SpecImPat
    {X Y : Type*} [TopologicalSpace X] [SpectralSpace X]
    [TopologicalSpace Y] [SpectralSpace Y] {f : X → Y}
    (hf : IsSpectralMap f) :
    @IsClosed Y (patchTopology Y) (Set.range f) := by

  -- Patch-continuous f from spectral.
  have h_patch : @Continuous X Y (patchTopology X) (patchTopology Y) f :=
    (SpecMapIff f).mp hf |>.2
  -- X is compact in its patch topology.
  haveI hXc : @CompactSpace X (patchTopology X) := patch_topology_compact X
  -- Y is Hausdorff in its patch topology.
  haveI hYh : @T2Space Y (patchTopology Y) := patch_topology_hausdorff Y
  -- Image of univ under continuous f is compact.
  have hCpt : @IsCompact Y (patchTopology Y) (f '' Set.univ) :=
    @IsCompact.image X Y (patchTopology X) (patchTopology Y) Set.univ f
      (@CompactSpace.isCompact_univ X (patchTopology X) hXc) h_patch
  -- Set.range f = f '' Set.univ.
  rw [← Set.image_univ]
  exact @IsCompact.isClosed Y (patchTopology Y) hYh _ hCpt


end

section
/- Natural language: Let $Y$ be a prespectral topological space and $X \subseteq Y$ a subspace
   carrying the induced topology. Then for any subset $s \subseteq X$ that is compact and open in
   the induced topology, there exists a compact open subset $o \subseteq Y$ such that $s =
   \mathrm{Subtype.val}^{-1}(o)$ (i.e.\ $s = X \cap o$). This is the forward direction shared by
   both \texttt{aux:isPatch\_compactOpen\_iff\_trace} and
   \texttt{aux:spectral\_subspace\_isCompact\_isOpen\_iff\_trace} — it uses only the prespectral
   basis of $Y$, not the patch-closedness of $X$ or the inclusion-spectral hypothesis.
   By definition of the induced topology, $s = \mathrm{Subtype.val}^{-1}(t)$ for some open $t
   \subseteq Y$. Since $Y$ is prespectral, compact opens form a basis
   (\texttt{PrespectralSpace.isTopologicalBasis}), so $t = \bigcup_{c \in C} c$ for some collection
   $C$ of compact opens of $Y$. The preimages $\{\mathrm{Subtype.val}^{-1}(c) \mid c \in C\}$ form
   an open cover of $s$ in the induced topology. By compactness of $s$, choose a finite $F \subseteq
   C$ covering $s$. Set $o := \bigcup_{c \in F} c$: open (finite union of opens), compact (finite
   union of compacts), and $s = \mathrm{Subtype.val}^{-1}(o)$.
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem isCompact_isOpen_subspace_eq_trace_of_prespectral
    {Y : Type*} [TopologicalSpace Y] [PrespectralSpace Y]
    {X : Set Y} {s : Set X} (hs_open : IsOpen s) (hs_cpt : IsCompact s) :
    ∃ o : Set Y, IsOpen o ∧ IsCompact o ∧ s = (Subtype.val : X → Y) ⁻¹' o := by

  -- s is open in the induced topology, hence the preimage of some open t ⊆ Y.
  obtain ⟨t, ht_open, ht_eq⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.mp hs_open
  -- Compact opens of Y form a basis, so t is a union of compact opens.
  obtain ⟨C, hC_sub, hC_eq⟩ :=
    PrespectralSpace.isTopologicalBasis.open_eq_sUnion ht_open
  -- Preimages of C cover s.
  have hcover : s ⊆ ⋃ c ∈ C, (Subtype.val : X → Y) ⁻¹' c := by
    intro a has
    rw [← ht_eq, hC_eq] at has
    obtain ⟨c, hcC, hac⟩ := has
    exact Set.mem_biUnion hcC hac
  have hopen : ∀ c ∈ C, IsOpen ((Subtype.val : X → Y) ⁻¹' c) := by
    intro c hc
    exact (hC_sub hc).1.preimage continuous_subtype_val
  -- Finite subcover.
  obtain ⟨F, hF_sub, hF_fin, hF_cover⟩ :=
    hs_cpt.elim_finite_subcover_image hopen hcover
  refine ⟨⋃ c ∈ F, c, ?_, ?_, ?_⟩
  · exact isOpen_biUnion (fun c hc => (hC_sub (hF_sub hc)).1)
  · refine hF_fin.isCompact_biUnion ?_
    intro c hc; exact (hC_sub (hF_sub hc)).2
  · apply Set.Subset.antisymm
    · intro a has
      have := hF_cover has
      rw [Set.mem_iUnion₂] at this
      obtain ⟨c, hcF, hac⟩ := this
      exact Set.mem_biUnion hcF hac
    · intro a hau
      simp only [Set.mem_preimage, Set.mem_iUnion, exists_prop] at hau
      obtain ⟨c, hcF, hac⟩ := hau
      rw [← ht_eq, hC_eq]
      exact ⟨c, hF_sub hcF, hac⟩


end

section
/- Natural language: Let $Y$ be a spectral space and $X \subseteq Y$ be a patch in $Y$ (i.e.\ $X$ is
   closed in the patch topology on $Y$). Equip $X$ with the topology induced from $Y$'s original
   topology. Then for any $s \subseteq X$, $s$ is compact and open in $X$ if and only if there
   exists a compact open $o \subseteq Y$ with $s = X \cap o$.
   \textbf{($\Leftarrow$).} Suppose $s = X \cap o$ for compact open $o \subseteq Y$. Since $X$ is a
   patch (i.e.\ closed in $(Y,\text{patch})$) and $o$ is compact open in the original topology of
   $Y$, $o^c$ is open in $(Y,\text{patch})$
   (\texttt{aux:isOpen\_patchTopology\_of\_compl\_isCompact\_isOpen}), so $o$ is closed in
   $(Y,\text{patch})$. Thus $X \cap o$ is the intersection of two closed sets in $(Y,\text{patch})$,
   hence closed in $(Y,\text{patch})$ — i.e.\ $X \cap o$ is itself a patch. By
   \texttt{aux:patch\_topology\_compact}, $X \cap o$ is compact in $(Y,\text{patch})$. We now
   transfer compactness to the original topology of $Y$: any cover of $X \cap o$ by open sets in
   $Y$'s original topology is also a cover by patch-open sets (every original-open is patch-open),
   so it admits a finite subcover. Hence $X \cap o = s$ is compact in $(Y,\text{original})$, which
   equals compactness in the induced topology on $X$. Openness of $s$ in the induced topology is
   immediate from openness of $o$. \textbf{($\Rightarrow$).} Identical argument to
   \texttt{aux:spectral\_subspace\_isCompact\_isOpen\_iff\_trace}'s ($\Rightarrow$) direction, which
   does not actually use the inclusion-spectral hypothesis — it only uses the spectral-space basis
   (\texttt{PrespectralSpace.isTopologicalBasis}) of $Y$ and the assumption that $s$ is compact open
   in the induced topology on $X$. (Automation hint: copy that proof's tactic block; the only
   difference is the absence of the inclusion-spectral hypothesis, which is unused there.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem isPatch_compactOpen_iff_trace
    {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y]
    {X : Set Y} (hX : @IsClosed Y (patchTopology Y) X)
    (s : Set X) :
    (IsOpen s ∧ IsCompact s) ↔
      ∃ o : Set Y, IsOpen o ∧ IsCompact o ∧ s = (Subtype.val : X → Y) ⁻¹' o := by

  constructor
  · -- Forward: shared helper.
    rintro ⟨hs_open, hs_cpt⟩
    exact isCompact_isOpen_subspace_eq_trace_of_prespectral hs_open hs_cpt
  · -- Backward: s = Subtype.val ⁻¹' o, o open compact in Y → s open compact in X.
    rintro ⟨o, ho_open, ho_cpt, hs_eq⟩
    refine ⟨?_, ?_⟩
    · -- IsOpen s: preimage of open under continuous Subtype.val.
      rw [hs_eq]
      exact ho_open.preimage continuous_subtype_val
    · -- IsCompact s: use patch-compactness.
      have ho_patchClosed : @IsClosed Y (patchTopology Y) o :=
        @IsClosed.mk Y (patchTopology Y) o
          (isOpen_patchTopology_of_compl_isCompact_isOpen ho_open ho_cpt)
      have hXo_patchClosed : @IsClosed Y (patchTopology Y) (X ∩ o) :=
        @IsClosed.inter Y X o (patchTopology Y) hX ho_patchClosed
      haveI hYc : @CompactSpace Y (patchTopology Y) := patch_topology_compact Y
      have hXo_patchCompact : @IsCompact Y (patchTopology Y) (X ∩ o) :=
        @IsClosed.isCompact Y (patchTopology Y) _ hYc hXo_patchClosed
      have hle : patchTopology Y ≤ (inferInstance : TopologicalSpace Y) :=
        patchTopology_le_original Y
      have hid : @Continuous Y Y (patchTopology Y) inferInstance id :=
        continuous_id_of_le hle
      have hXo_origCompact : IsCompact (X ∩ o) := by
        have := @IsCompact.image Y Y (patchTopology Y) inferInstance _ _
          hXo_patchCompact hid
        simpa using this
      rw [hs_eq, Subtype.isCompact_iff, Subtype.image_preimage_val]
      exact hXo_origCompact


end

section
/- Natural language: Let $Y$ be a spectral space and $X \subseteq Y$ a patch in $Y$. Equip $X$ with
   the induced topology from $Y$. Then the inclusion map $i : X \hookrightarrow Y$ is spectral.
   \texttt{IsSpectralMap.mk}: we must produce (a) continuity of $i$ and (b) for any compact open $o
   \subseteq Y$, $i^{-1}(o) = X \cap o$ is compact. (a) is continuity of the inclusion into the
   induced topology, which is \texttt{continuous\_subtype\_val} (or the analogue for the underlying
   \texttt{Set} formulation). (b) is the ($\Leftarrow$) direction of
   \texttt{aux:isPatch\_compactOpen\_iff\_trace} applied to $o$, which yields $X \cap o$ compact in
   the induced topology on $X$. (Automation hint: \texttt{refine
   \textlangle{}continuous\_subtype\_val, fun o ho\_op ho\_cp => ?\_\textrangle{}; exact
   (aux:isPatch\_compactOpen\_iff\_trace ...).mpr \textlangle{}o, \textlangle{}ho\_op,
   ho\_cp\textrangle{}, rfl\textrangle{} |>.1}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem isPatch_inclusion_isSpectralMap
    {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y]
    {X : Set Y} (hX : @IsClosed Y (patchTopology Y) X) :
    IsSpectralMap (Subtype.val : X → Y) := by

  refine ⟨continuous_subtype_val, fun o ho_open ho_cpt => ?_⟩
  -- Goal: IsCompact (Subtype.val ⁻¹' o)
  exact ((isPatch_compactOpen_iff_trace hX (Subtype.val ⁻¹' o)).mpr
    ⟨o, ho_open, ho_cpt, rfl⟩).2


end

section
/- Natural language: Let $Y$ be a spectral space and $X \subseteq Y$ a patch in $Y$. Equip $X$ with
   the induced topology from $Y$. Then $X$ is quasi-sober: every irreducible nonempty closed subset
   of $X$ has a generic point.
   Let $s$ be a nonempty irreducible closed subset of $X$. By definition of the induced topology, $s
   = X \cap c$ for some closed $c \subseteq Y$. Closed sets in $Y$'s original topology are also
   closed in $(Y,\text{patch})$ (the patch topology is finer), and $X$ is closed in
   $(Y,\text{patch})$ by assumption; hence $s = X \cap c$ is closed in $(Y,\text{patch})$, i.e.\ a
   patch in $Y$. By \texttt{aux:patch\_topology\_compact}, $s$ is compact in $(Y,\text{patch})$. Let
   $C$ be the collection of compact open subsets of $Y$ that intersect $s$. By irreducibility of $s$
   in $X$ (and using \texttt{aux:isPatch\_compactOpen\_iff\_trace} to reflect compact opens of $X$
   to traces of compact opens of $Y$), any finite intersection of elements of $C$ also intersects
   $s$. Each element of $C$ is a patch in $Y$ (compact open $\Rightarrow$ closed-in-patch by
   \texttt{aux:isOpen\_patchTopology\_of\_compl\_isCompact\_isOpen}). Hence the collection $\{ X
   \cap o \mid o \in C\}$ is a family of closed subsets of the compact space $(s,
   \text{patch-induced})$ with the finite intersection property; by compactness, $\bigcap C$
   intersects $s$. Pick $x \in s \cap \bigcap C$. Then $x$ is a generic point of $s$: if $x \in t
   \subsetneq s$ for some closed $t \subseteq X$, then $s \setminus t$ is a nonempty open subset of
   $s$ (in the induced topology), so since compact opens of $Y$ form a basis
   (\texttt{PrespectralSpace.isTopologicalBasis}) there exists a compact open $o \subseteq Y$ with
   $o \cap s \neq \emptyset$ and $x \notin o$; but $o \in C$ forces $x \in o$, contradiction. Hence
   $\overline{\{x\}} = s$ in $X$. (Automation hint: organise as \texttt{refine \textlangle{}fun s
   hs\_ne hs\_irr hs\_cl => ?\_\textrangle{}}; the FIP step uses
   \texttt{IsCompact.inter\_iInter\_nonempty} or a hand rolled FIP argument.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem isPatch_quasiSober
    {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y]
    {X : Set Y} (hX : @IsClosed Y (patchTopology Y) X) :
    QuasiSober X := by

  classical
  refine ⟨?_⟩
  intro s hs_irr hs_cl
  -- s nonempty irreducible closed in X.
  obtain ⟨a, ha⟩ := hs_irr.1
  -- s closed in subtype → s = Subtype.val ⁻¹' c for some original-closed c.
  obtain ⟨c, hc_closed, hc_eq⟩ :=
    Topology.IsInducing.subtypeVal.isClosed_iff.mp hs_cl
  -- sY := Subtype.val '' s = X ∩ c.
  have hsY_eq : (Subtype.val : X → Y) '' s = X ∩ c := by
    rw [← hc_eq]; exact Subtype.image_preimage_val X c
  -- Patch-closedness of X ∩ c.
  have hX_pc : @IsClosed Y (patchTopology Y) X := hX
  have hc_pc : @IsClosed Y (patchTopology Y) c :=
    IsClosed.mono hc_closed (patchTopology_le_original Y)
  have hsY_pc : @IsClosed Y (patchTopology Y) ((Subtype.val : X → Y) '' s) := by
    rw [hsY_eq]; exact @IsClosed.inter Y X c (patchTopology Y) hX_pc hc_pc
  -- Y patch-compact.
  haveI hYc : @CompactSpace Y (patchTopology Y) := patch_topology_compact Y
  -- sY is patch-compact.
  have hsY_cpt : @IsCompact Y (patchTopology Y) ((Subtype.val : X → Y) '' s) :=
    @IsClosed.isCompact Y (patchTopology Y) _ hYc hsY_pc
  -- Define the family of compact opens of Y meeting sY (in Y).
  let T : Type _ := { o : Set Y // IsOpen o ∧ IsCompact o ∧
                                  ((Subtype.val : X → Y) '' s ∩ o).Nonempty }
  let f : T → Set Y := fun t => t.1
  -- Each is patch-closed.
  have h_patch_closed : ∀ t : T, @IsClosed Y (patchTopology Y) (f t) := by
    intro t
    have h_compl : (patchTopology Y).IsOpen (t.1)ᶜ :=
      isOpen_patchTopology_of_compl_isCompact_isOpen t.2.1 t.2.2.1
    exact @IsClosed.mk Y (patchTopology Y) t.1 h_compl
  -- FIP: any finite intersection of {sY ∩ f t} is nonempty.
  have h_fip : ∀ F : Finset T, ((Subtype.val : X → Y) '' s ∩ ⋂ t ∈ F, f t).Nonempty := by
    intro F
    induction F using Finset.induction with
    | empty =>
      simp only [Finset.notMem_empty, Set.iInter_of_empty, Set.iInter_univ,
        Set.inter_univ]
      exact ⟨Subtype.val a, Set.mem_image_of_mem _ ha⟩
    | insert t F hnotin ih =>
      rw [show (⋂ t' ∈ insert t F, f t') = f t ∩ ⋂ t' ∈ F, f t' from by
        ext x; simp [Set.mem_iInter, Finset.mem_insert, or_imp, forall_and]]
      -- Translate back to X via Subtype.val.
      have ht_traceY : ((Subtype.val : X → Y) '' s ∩ f t).Nonempty := t.2.2.2
      have hpre_t : (s ∩ ((Subtype.val : X → Y) ⁻¹' f t)).Nonempty := by
        obtain ⟨y, ⟨a', ha's, ha'eq⟩, hyt⟩ := ht_traceY
        refine ⟨a', ha's, ?_⟩
        rw [Set.mem_preimage, ha'eq]
        exact hyt
      have hpre_F : (s ∩ ((Subtype.val : X → Y) ⁻¹' (⋂ t' ∈ F, f t'))).Nonempty := by
        obtain ⟨y, ⟨a', ha's, ha'eq⟩, hyF⟩ := ih
        refine ⟨a', ha's, ?_⟩
        rw [Set.mem_preimage, ha'eq]
        exact hyF
      -- Use irreducibility (preirreducibility) on s.
      have hopen_t : IsOpen ((Subtype.val : X → Y) ⁻¹' f t) :=
        t.2.1.preimage continuous_subtype_val
      have hopen_F : IsOpen ((Subtype.val : X → Y) ⁻¹' (⋂ t' ∈ F, f t')) := by
        rw [Set.preimage_iInter₂]
        exact isOpen_biInter_finset (fun t' _ => t'.2.1.preimage continuous_subtype_val)
      have h_inter : (s ∩ ((Subtype.val : X → Y) ⁻¹' f t ∩
                          (Subtype.val : X → Y) ⁻¹' (⋂ t' ∈ F, f t'))).Nonempty :=
        hs_irr.2 _ _ hopen_t hopen_F hpre_t hpre_F
      obtain ⟨a', ha's, ha'_t, ha'_F⟩ := h_inter
      refine ⟨Subtype.val a', ⟨a', ha's, rfl⟩, ?_, ?_⟩
      · exact ha'_t
      · rw [Set.mem_preimage] at ha'_F
        exact ha'_F
  -- Apply IsCompact.inter_iInter_nonempty (in patch topology of Y).
  have h_all : ((Subtype.val : X → Y) '' s ∩ ⋂ t : T, f t).Nonempty := by
    refine @IsCompact.inter_iInter_nonempty Y (patchTopology Y) _ _ hsY_cpt f h_patch_closed ?_
    intro u
    exact h_fip u
  -- Pick z ∈ sY ∩ ⋂ T.
  obtain ⟨z, ⟨z', hz's, hz'eq⟩, hz_T⟩ := h_all
  -- z' is in X by construction. Show closure {z'} = s.
  refine ⟨z', ?_⟩
  show closure ({z'} : Set X) = s
  apply Set.Subset.antisymm
  · -- closure {z'} ⊆ s: since z' ∈ s and s is closed.
    exact closure_minimal (Set.singleton_subset_iff.mpr hz's) hs_cl
  · -- s ⊆ closure {z'}.
    intro p hps
    rw [mem_closure_iff]
    intro U hU_open hp_U
    -- Compact opens of X form a basis: extract compact open W with p ∈ W ⊆ U.
    -- We don't have PrespectralSpace X; instead use isPatch_compactOpen_iff_trace + basis on Y.
    -- Step 1: U is open in X → U = Subtype.val ⁻¹' Uy for some open Uy in Y.
    obtain ⟨Uy, hUy_open, hUy_eq⟩ :=
      Topology.IsInducing.subtypeVal.isOpen_iff.mp hU_open
    have hp_Uy : Subtype.val p ∈ Uy := by
      have : p ∈ (Subtype.val : X → Y) ⁻¹' Uy := by rw [hUy_eq]; exact hp_U
      exact this
    -- Step 2: Compact opens of Y form a basis, so find compact open Vy ⊆ Uy with Subtype.val p ∈ Vy.
    have hbY : TopologicalSpace.IsTopologicalBasis ({V | IsOpen V ∧ IsCompact V} : Set (Set Y)) :=
      PrespectralSpace.isTopologicalBasis
    obtain ⟨Vy, ⟨hVy_open, hVy_cpt⟩, hpVy, hVy_Uy⟩ :=
      hbY.mem_nhds_iff.mp (hUy_open.mem_nhds hp_Uy)
    -- Step 3: W := Subtype.val ⁻¹' Vy is compact open in X, p ∈ W, W ⊆ U.
    let W : Set X := (Subtype.val : X → Y) ⁻¹' Vy
    have hW_eq : W = (Subtype.val : X → Y) ⁻¹' Vy := rfl
    have hW_open_cpt : IsOpen W ∧ IsCompact W :=
      (isPatch_compactOpen_iff_trace hX W).mpr ⟨Vy, hVy_open, hVy_cpt, hW_eq⟩
    have hp_W : p ∈ W := by
      show p ∈ (Subtype.val : X → Y) ⁻¹' Vy
      rw [Set.mem_preimage]; exact hpVy
    have hW_U : W ⊆ U := by
      intro q hqW
      have hqVy : Subtype.val q ∈ Vy := hqW
      have hqUy : Subtype.val q ∈ Uy := hVy_Uy hqVy
      have hq_pre : q ∈ (Subtype.val : X → Y) ⁻¹' Uy := hqUy
      rw [hUy_eq] at hq_pre
      exact hq_pre
    -- Step 4: W meets sY (contains Subtype.val p ∈ sY ∩ Vy).
    have hVy_meet : ((Subtype.val : X → Y) '' s ∩ Vy).Nonempty :=
      ⟨Subtype.val p, ⟨p, hps, rfl⟩, hpVy⟩
    -- So Vy gives an element of T. z ∈ ⋂ T means z ∈ Vy.
    let tVy : T := ⟨Vy, hVy_open, hVy_cpt, hVy_meet⟩
    have hz_Vy : z ∈ Vy := Set.mem_iInter.mp hz_T tVy
    -- z' = ⟨z, hz⟩, so z' ∈ W = Subtype.val ⁻¹' Vy.
    have hz'_W : z' ∈ W := by
      show z' ∈ (Subtype.val : X → Y) ⁻¹' Vy
      rw [Set.mem_preimage, hz'eq]
      exact hz_Vy
    refine ⟨z', hW_U hz'_W, ?_⟩
    rfl


end

section
/- Natural language: Let $Y$ be a spectral space and $X \subseteq Y$ a patch in $Y$. Equip $X$ with
   the topology induced from $Y$. Then $X$ is itself a spectral space.
   We verify the five axioms bundled in \texttt{SpectralSpace} (\texttt{T0Space},
   \texttt{CompactSpace}, \texttt{PrespectralSpace}, \texttt{QuasiSeparatedSpace},
   \texttt{QuasiSober}). \textbf{T0:} $Y$ is T0 and the induced topology on a subspace of a T0 space
   is T0 (\texttt{T0Space.t0Space\_subtype}). \textbf{Compact:} $X = X \cap Y$, and $Y$ is itself a
   compact open of $Y$ (\texttt{CompactSpace.isCompact\_univ}, \texttt{isOpen\_univ}), so by
   \texttt{aux:isPatch\_compactOpen\_iff\_trace} ($\Leftarrow$), $X$ is compact in the induced
   topology. \textbf{Prespectral (compact opens basis):} By
   \texttt{aux:isPatch\_compactOpen\_iff\_trace}, every compact open of $X$ is of the form $X \cap
   o$ for $o$ compact open of $Y$. Since compact opens form a basis of $Y$
   (\texttt{PrespectralSpace.isTopologicalBasis}), the traces $\{ X \cap o \mid o$ compact open in
   $Y\}$ form a basis of the induced topology on $X$ — and these are precisely the compact opens of
   $X$. \textbf{Quasi-separated:} For any two compact opens $s, t \subseteq X$, write $s = X \cap
   u$, $t = X \cap v$ for compact opens $u, v \subseteq Y$ (by the iff). Then $s \cap t = X \cap (u
   \cap v)$. Since $Y$ is quasi-separated, $u \cap v$ is compact open in $Y$
   (\texttt{IsCompact.inter\_of\_isOpen}), so by the iff ($\Leftarrow$), $s \cap t$ is compact in
   $X$. \textbf{Quasi-sober:} \texttt{aux:isPatch\_quasiSober}. (Automation hint: \texttt{refine \{
   ..\}}; provide one field at a time.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem isPatch_isSpectralSpace
    {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y]
    {X : Set Y} (hX : @IsClosed Y (patchTopology Y) X) :
    SpectralSpace X := by

  -- We build the five required instances.
  haveI hT0 : T0Space X := Subtype.t0Space
  haveI hCpt : CompactSpace X := by
    refine ⟨?_⟩
    exact ((isPatch_compactOpen_iff_trace hX (Set.univ : Set X)).mpr
      ⟨Set.univ, isOpen_univ, isCompact_univ, by rw [Set.preimage_univ]⟩).2
  haveI hQS : QuasiSober X := isPatch_quasiSober hX
  haveI hQSep : QuasiSeparatedSpace X := by
    refine ⟨?_⟩
    intro U V hUopen hUcpt hVopen hVcpt
    -- Each of U, V is X ∩ (compact open of Y).
    obtain ⟨oU, hoUO, hoUC, hUeq⟩ :=
      (isPatch_compactOpen_iff_trace hX U).mp ⟨hUopen, hUcpt⟩
    obtain ⟨oV, hoVO, hoVC, hVeq⟩ :=
      (isPatch_compactOpen_iff_trace hX V).mp ⟨hVopen, hVcpt⟩
    -- oU ∩ oV is compact open in Y (Y is quasi-separated and compact, so use isCompact_finset_biInter_compactOpens, or use that Y is spectral).
    have h_inter : IsCompact (oU ∩ oV) ∧ IsOpen (oU ∩ oV) := by
      have hQSepY : QuasiSeparatedSpace Y := SpectralSpace.toQuasiSeparatedSpace
      refine ⟨QuasiSeparatedSpace.inter_isCompact oU oV hoUO hoUC hoVO hoVC, hoUO.inter hoVO⟩
    -- U ∩ V = X ∩ (oU ∩ oV) is compact in X by mpr.
    have heq : U ∩ V = (Subtype.val : X → Y) ⁻¹' (oU ∩ oV) := by
      rw [hUeq, hVeq]
      ext z
      simp [Set.mem_preimage, Set.mem_inter_iff]
    rw [heq]
    exact ((isPatch_compactOpen_iff_trace hX _).mpr
      ⟨oU ∩ oV, h_inter.2, h_inter.1, rfl⟩).2
  haveI hPS : PrespectralSpace X := by
    refine ⟨?_⟩
    -- IsTopologicalBasis {U | IsOpen U ∧ IsCompact U} on X (subtype topology).
    -- The trace basis: {Subtype.val ⁻¹' B | B ∈ basis Y of compact opens}.
    have hbY : TopologicalSpace.IsTopologicalBasis ({U | IsOpen U ∧ IsCompact U} : Set (Set Y)) :=
      PrespectralSpace.isTopologicalBasis
    have htrace : TopologicalSpace.IsTopologicalBasis
        (Set.preimage (Subtype.val : X → Y) '' {U | IsOpen U ∧ IsCompact U}) :=
      isTopologicalBasis_subtype hbY _
    -- The trace basis equals {s ⊆ X | IsOpen s ∧ IsCompact s} by the iff.
    convert htrace using 1
    ext s
    simp only [Set.mem_image, Set.mem_setOf_eq]
    constructor
    · rintro ⟨hsO, hsC⟩
      obtain ⟨o, hoO, hoC, hoeq⟩ := (isPatch_compactOpen_iff_trace hX s).mp ⟨hsO, hsC⟩
      exact ⟨o, ⟨hoO, hoC⟩, hoeq.symm⟩
    · rintro ⟨o, ⟨hoO, hoC⟩, hoeq⟩
      exact (isPatch_compactOpen_iff_trace hX s).mpr ⟨o, hoO, hoC, hoeq.symm⟩
  exact SpectralSpace.mk


end

section
/- Natural language: Let $Y$ be a spectral space and $X$ be a subspace of $Y$. Then $X$ is a patch
   in $Y$ if and only if the following hold:
   \begin{enumerate}
   \item $X$ is spectral, and
   \item the inclusion map $i:X\rightarrow Y$ is spectral.
   \end{enumerate}
   \textbf{($\Leftarrow$).} Assume $X$ is spectral and the inclusion $i : X \to Y$ is spectral. Then
   by \autoref{lem:SpecImPat} applied to $i$, $i(X) = X$ is a patch in $Y$.
   \textbf{($\Rightarrow$).} Assume $X$ is a patch in $Y$ (i.e.\ closed in the patch topology on
   $Y$). We must show (1) $X$ is spectral (in the induced topology) and (2) the inclusion $i : X \to
   Y$ is spectral. Both follow from auxiliaries that share the underlying compact-open
   characterization \texttt{aux:isPatch\_compactOpen\_iff\_trace}: (1) is
   \texttt{aux:isPatch\_isSpectralSpace} and (2) is \texttt{aux:isPatch\_inclusion\_isSpectralMap}.
   (Automation hint: \texttt{refine \textlangle{}fun \textlangle{}hSp, hInc\textrangle{} => ..., fun
   hPatch => \textlangle{}aux:isPatch\_isSpectralSpace hPatch, aux:isPatch\_inclusion\_isSpectralMap
   hPatch\textrangle{}\textrangle{}}; the ($\Leftarrow$) leg closes via \texttt{SpecImPat hInc}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem SpecSubPatchIff
    {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y] (X : Set Y) :
    @IsClosed Y (patchTopology Y) X ↔
      SpectralSpace X ∧ IsSpectralMap (Subtype.val : X → Y) := by

  refine ⟨fun hX => ⟨isPatch_isSpectralSpace hX, isPatch_inclusion_isSpectralMap hX⟩,
    fun ⟨hSp, hInc⟩ => ?_⟩
  have hRange : @IsClosed Y (patchTopology Y) (Set.range (Subtype.val : X → Y)) :=
    SpecImPat hInc
  rwa [Subtype.range_val] at hRange


end

section
/- Natural language: Let $Y$ be a spectral space and $X \subseteq Y$ a subspace (carrying the
   induced topology) such that the inclusion $i : X \hookrightarrow Y$ is spectral. Then for any
   subset $s \subseteq X$, $s$ is compact and open in $X$ if and only if there exists a compact open
   subset $o \subseteq Y$ such that $s = X \cap o$.
   \textbf{($\Leftarrow$).} Assume $s = X \cap o$ for some compact open $o \subseteq Y$. Then $s =
   i^{-1}(o)$. Since $i$ is spectral and $o$ is compact open in $Y$, $i^{-1}(o) = s$ is compact (by
   definition of spectral, \autoref{def:SpectralMap}). Openness of $s$ in the induced topology is
   immediate from openness of $o$ in $Y$ and the definition of induced topology.
   \textbf{($\Rightarrow$).} Assume $s$ is compact and open in $X$. By definition of the induced
   topology, $s = X \cap t$ for some open $t \subseteq Y$. Since $Y$ is spectral, compact opens form
   a basis (\texttt{PrespectralSpace.isTopologicalBasis}), so $t = \bigcup_{c \in C} c$ for some
   collection $C$ of compact open subsets of $Y$. Then $s = X \cap \bigl(\bigcup_{c \in C} c\bigr) =
   \bigcup_{c \in C}(X \cap c)$. Each $X \cap c$ is open in $X$, so this is an open cover of $s$. By
   compactness of $s$, there is a finite $C' \subseteq C$ with $s = \bigcup_{c \in C'}(X \cap c) = X
   \cap \bigl(\bigcup C'\bigr)$. Set $o := \bigcup C'$. Then $o$ is open (finite union of opens) and
   compact (finite union of compacts in a topological space), and $s = X \cap o$. (Automation hint:
   invoke \texttt{IsCompact.elim\_finite\_subcover} on the cover $\{X \cap c \mid c \in C\}$; the
   union of the chosen finite subfamily back-projects to $\bigcup C'$.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem spectral_subspace_isCompact_isOpen_iff_trace
    {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y]
    {X : Set Y} (hi : IsSpectralMap (Subtype.val : X → Y))
    (s : Set X) :
    (IsOpen s ∧ IsCompact s) ↔
      ∃ o : Set Y, IsOpen o ∧ IsCompact o ∧ s = (Subtype.val : X → Y) ⁻¹' o := by

  constructor
  · -- Forward: shared helper.
    rintro ⟨hs_open, hs_cpt⟩
    exact isCompact_isOpen_subspace_eq_trace_of_prespectral hs_open hs_cpt
  · -- Backward: s = Subtype.val ⁻¹' o, o open compact in Y → s open compact in X.
    rintro ⟨o, ho_open, ho_cpt, hs_eq⟩
    refine ⟨?_, ?_⟩
    · rw [hs_eq]
      exact ho_open.preimage continuous_subtype_val
    · -- Use hi.isCompact_preimage_of_isOpen (inclusion-spectral hypothesis).
      rw [hs_eq]
      exact hi.isCompact_preimage_of_isOpen ho_open ho_cpt


end

section
/- Natural language: % SOURCE-LABEL: PatTopEqInd
   Let $Y$ be a spectral space and $X$ be a spectral subspace of $Y$. Assume that the inclusion map
   $i:X\rightarrow Y$ is spectral. Then $X$'s patch topology is the same as the topology on $X$
   induced by the patch topology on $Y$.
   By \texttt{aux:spectral\_subspace\_isCompact\_isOpen\_iff\_trace}, a set $s \subseteq X$ is
   compact and open in $X$ if and only if $s = X \cap o$ for some compact open $o \subseteq Y$. We
   show the two topologies on $X$ have a common subbasis. \textbf{Subbasis 1 ($X$'s patch
   topology).} By definition (\texttt{aux:patchSubbasis}), $\{ u \subseteq X \mid u$ compact open in
   $X\} \cup \{ u^c \mid u$ compact open in $X\}$ is a subbasis for $X$'s patch topology.
   \textbf{Subbasis 2 (topology induced from $Y$'s patch topology).} The induced topology on $X$
   from $(Y,\text{patch})$ is generated by sets of the form $X \cap v$ where $v$ ranges over
   \texttt{patchSubbasis Y}; that is, $v$ is a compact open of $Y$ or the complement of one. By the
   iff above, $X \cap v$ in case $v$ compact open is exactly a compact open of $X$, and $X \cap (Y
   \setminus o) = X \setminus (X \cap o)$ is the complement (in $X$) of a compact open of $X$. So
   Subbasis 2 equals Subbasis 1. Hence the two topologies coincide. (Automation hint: prove equality
   of \texttt{TopologicalSpace.generateFrom} families by
   \texttt{TopologicalSpace.generateFrom\_eq\_generateFrom} applied to the set-equality of subbases,
   established by \texttt{Set.ext} + the iff lemma.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem PatTopEqInd
    {Y : Type*} [TopologicalSpace Y] [SpectralSpace Y]
    {X : Set Y} [SpectralSpace X]
    (hi : IsSpectralMap (Subtype.val : X → Y)) :
    patchTopology X = TopologicalSpace.induced (Subtype.val : X → Y) (patchTopology Y) := by

  -- LHS = generateFrom (patchSubbasis X); RHS = induced over patchTopology Y.
  -- induced of generateFrom = generateFrom of preimages.
  rw [show patchTopology X = TopologicalSpace.generateFrom (patchSubbasis X) from rfl,
      show patchTopology Y = TopologicalSpace.generateFrom (patchSubbasis Y) from rfl,
      induced_generateFrom_eq]
  -- Goal: generateFrom (patchSubbasis X) = generateFrom (Set.preimage Subtype.val '' patchSubbasis Y)
  congr 1
  ext s
  simp only [patchSubbasis, Set.mem_image, Set.mem_setOf_eq]
  constructor
  · -- s ∈ patchSubbasis X → s is a preimage of an element of patchSubbasis Y.
    rintro (⟨hsO, hsC⟩ | ⟨V, hVO, hVC, hsV⟩)
    · -- s is compact open in X → s = X ∩ o for o compact open in Y.
      obtain ⟨o, hoO, hoC, hoeq⟩ :=
        (spectral_subspace_isCompact_isOpen_iff_trace hi s).mp ⟨hsO, hsC⟩
      exact ⟨o, Or.inl ⟨hoO, hoC⟩, hoeq.symm⟩
    · -- s = Vᶜ where V is compact open in X.
      obtain ⟨oV, hoVO, hoVC, hoVeq⟩ :=
        (spectral_subspace_isCompact_isOpen_iff_trace hi V).mp ⟨hVO, hVC⟩
      refine ⟨oVᶜ, Or.inr ⟨oV, hoVO, hoVC, rfl⟩, ?_⟩
      rw [hsV, hoVeq]
      ext z
      simp
  · -- preimage of element of patchSubbasis Y → s ∈ patchSubbasis X.
    rintro ⟨t, htsub, ht_eq⟩
    rcases htsub with ⟨htO, htC⟩ | ⟨V, hVO, hVC, htV⟩
    · -- t compact open in Y → preimage compact open in X.
      have : (IsOpen s ∧ IsCompact s) :=
        (spectral_subspace_isCompact_isOpen_iff_trace hi s).mpr
          ⟨t, htO, htC, ht_eq.symm⟩
      exact Or.inl this
    · -- t = Vᶜ → s = preimage Vᶜ = (preimage V)ᶜ; preimage V is compact open in X.
      have hVpre : (IsOpen ((Subtype.val : X → Y) ⁻¹' V) ∧
                    IsCompact ((Subtype.val : X → Y) ⁻¹' V)) :=
        (spectral_subspace_isCompact_isOpen_iff_trace hi
          ((Subtype.val : X → Y) ⁻¹' V)).mpr ⟨V, hVO, hVC, rfl⟩
      refine Or.inr ⟨(Subtype.val : X → Y) ⁻¹' V, hVpre.1, hVpre.2, ?_⟩
      rw [← ht_eq, htV]
      ext z
      simp


end

section
/- Natural language: Let $X$ be a spectral space, $x \in X$, and $Y \subseteq X$ a patch in $X$
   (i.e.\ closed in the patch topology on $X$). Assume $x \in \overline{Y}$ (closure in $X$'s
   original topology). Then there exists $y \in Y$ with $x \in \overline{\{y\}}$.
   Let $C$ be the collection of compact open subsets of $X$ that contain $x$. \textbf{Step 1: any
   finite intersection of elements of $C$ meets $Y$.} Each such finite intersection contains $x$ and
   is open in the original topology on $X$, hence is an open neighbourhood of $x$. Since $x \in
   \overline{Y}$, every open neighbourhood of $x$ meets $Y$. \textbf{Step 2: $\bigcap C$ meets $Y$.}
   Every element of $C$ is compact open in $X$, hence its complement is open in $(X, \text{patch})$
   by \texttt{aux:isOpen\_patchTopology\_of\_compl\_isCompact\_isOpen}, so each element of $C$ is
   closed in $(X, \text{patch})$. $Y$ is closed in $(X, \text{patch})$ by hypothesis, and is compact
   in $(X, \text{patch})$ via \texttt{IsClosed.isCompact} applied with the compact space $(X,
   \text{patch})$ from \texttt{aux:patch\_topology\_compact}. Thus the family $\{ Y \cap o \mid o
   \in C\}$ is a family of closed subsets of the compact $(Y, \text{patch-induced})$ with the finite
   intersection property (by Step 1). By compactness this whole family has nonempty intersection,
   i.e.\ $Y \cap \bigcap C \neq \emptyset$. \textbf{Step 3: choose $y \in Y \cap \bigcap C$, claim
   $x \in \overline{\{y\}}$.} If $x \notin \overline{\{y\}}$, then $X \setminus \overline{\{y\}}$ is
   an open neighbourhood of $x$. Since compact opens form a basis
   (\texttt{PrespectralSpace.isTopologicalBasis}), there is a compact open $o \subseteq X$ with $x
   \in o$ and $o \cap \overline{\{y\}} = \emptyset$; in particular $y \notin o$. But $o \in C$ and
   $y \in \bigcap C$, contradiction. (Automation hint: \texttt{by\_contra h; rcases ... obtain ... ;
   exact absurd (h ... ) (...) }; the FIP step uses \texttt{IsCompact.inter\_iInter\_nonempty} or
   equivalent.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem memPatCl_forward
    {X : Type*} [TopologicalSpace X] [SpectralSpace X]
    {x : X} {Y : Set X} (hY : @IsClosed X (patchTopology X) Y)
    (hx : x ∈ closure Y) :
    ∃ y ∈ Y, x ∈ closure ({y} : Set X) := by

  classical
  -- Index compact opens containing x.
  let S : Type _ := { U : Set X // IsOpen U ∧ IsCompact U ∧ x ∈ U }
  let t : S → Set X := fun s => Y ∩ s.1
  -- Each t s is patch-closed (intersection of two patch-closed sets).
  have hY_patch : @IsClosed X (patchTopology X) Y := hY
  have h_patch_closed : ∀ s : S, @IsClosed X (patchTopology X) (t s) := by
    intro s
    -- s.1 is patch-closed (compl is patch-open)
    have h_compl : (patchTopology X).IsOpen (s.1)ᶜ :=
      isOpen_patchTopology_of_compl_isCompact_isOpen s.2.1 s.2.2.1
    have hs_pc : @IsClosed X (patchTopology X) s.1 :=
      @IsClosed.mk X (patchTopology X) s.1 h_compl
    -- intersection of two closed sets is closed
    exact @IsClosed.inter X Y s.1 (patchTopology X) hY_patch hs_pc
  -- FIP: any finite subfamily has nonempty intersection.
  have h_fip : ∀ F : Finset S, (⋂ s ∈ F, t s).Nonempty := by
    intro F
    -- ⋂ s ∈ F, t s = Y ∩ (⋂ s ∈ F, s.1)
    -- ⋂ s ∈ F, s.1 is open (finite intersection of opens) and contains x.
    let U : Set X := ⋂ s ∈ F, s.1
    have hU_open : IsOpen U := by
      apply Set.Finite.isOpen_biInter (Finset.finite_toSet _)
      intro s _; exact s.2.1
    have hxU : x ∈ U := by
      simp only [U, Set.mem_iInter]
      intros s _; exact s.2.2.2
    -- Since x ∈ closure Y, U ∩ Y ≠ ∅.
    obtain ⟨z, hzU, hzY⟩ := mem_closure_iff.mp hx U hU_open hxU
    refine ⟨z, ?_⟩
    simp only [Set.mem_iInter]
    intro s hs
    refine ⟨hzY, ?_⟩
    simp only [U, Set.mem_iInter] at hzU
    exact hzU s hs
  -- Patch-compactness of X gives nonempty global intersection.
  haveI : @CompactSpace X (patchTopology X) := patch_topology_compact X
  have h_all : (⋂ s : S, t s).Nonempty :=
    @CompactSpace.iInter_nonempty X (patchTopology X) S _ t h_patch_closed h_fip
  obtain ⟨y, hy⟩ := h_all
  -- y ∈ Y (from t s ⊆ Y for any s, but S may be empty — we need a special case).
  -- However if S is nonempty, the projection gives y ∈ Y.
  -- The compact open basis ensures S is nonempty (X itself is a compact open if compact).
  -- Actually X is compact open: univ is compact (CompactSpace) and open (isOpen_univ).
  haveI hX_cpt : CompactSpace X := SpectralSpace.toCompactSpace
  let s_univ : S := ⟨Set.univ, isOpen_univ, isCompact_univ, Set.mem_univ x⟩
  have hyY : y ∈ Y := (Set.mem_iInter.mp hy s_univ).1
  -- y is in every compact open containing x.
  have hy_in_each : ∀ U : Set X, IsOpen U → IsCompact U → x ∈ U → y ∈ U := by
    intro U hUopen hUcpt hxU
    exact (Set.mem_iInter.mp hy ⟨U, hUopen, hUcpt, hxU⟩).2
  -- Show x ∈ closure {y}.
  refine ⟨y, hyY, ?_⟩
  rw [mem_closure_iff]
  intro o hoOpen hxo
  -- Find compact open W with x ∈ W ⊆ o.
  have hbasis : TopologicalSpace.IsTopologicalBasis {U : Set X | IsOpen U ∧ IsCompact U} :=
    PrespectralSpace.isTopologicalBasis
  obtain ⟨W, ⟨hWopen, hWcpt⟩, hxW, hWo⟩ := hbasis.mem_nhds_iff.mp (hoOpen.mem_nhds hxo)
  have hyW : y ∈ W := hy_in_each W hWopen hWcpt hxW
  refine ⟨y, hWo hyW, ?_⟩
  simp


end

section
/- Natural language: % SOURCE-LABEL: MemPatCl
   Let $X$ be a spectral space, $x$ be a point in $X$, and $Y$ be a patch in $X$. Then the closure
   of $Y$ contains $x$ if and only if there exists some $y\in Y$ such that the closure of $\{y\}$ in
   $X$ contains $x$.
   \textbf{($\Leftarrow$).} Symmetric easy direction: if some $y \in Y$ has $x \in
   \overline{\{y\}}$, then $x \in \overline{\{y\}} \subseteq \overline{Y}$ by monotonicity of
   closure (\texttt{closure\_mono} applied to $\{y\} \subseteq Y$). \textbf{($\Rightarrow$).}
   Substantive direction: \texttt{aux:memPatCl\_forward}. (Automation hint: \texttt{refine
   \textlangle{}aux:memPatCl\_forward, fun \textlangle{}y, hy, hx\textrangle{} => ?\_\textrangle{}};
   the easy direction closes by \texttt{exact (closure\_mono (Set.singleton\_subset\_iff.mpr hy))
   hx}.)
   Score: (0 - incorrect, 1 - partially correct, 2 - correct)
   Comment:
-/
theorem MemPatCl
    {X : Type*} [TopologicalSpace X] [SpectralSpace X]
    (x : X) (Y : Set X) (hY : @IsClosed X (patchTopology X) Y) :
    x ∈ closure Y ↔ ∃ y ∈ Y, x ∈ closure ({y} : Set X) := by

  refine ⟨memPatCl_forward hY, ?_⟩
  rintro ⟨y, hy, hxy⟩
  exact closure_mono (Set.singleton_subset_iff.mpr hy) hxy


end
