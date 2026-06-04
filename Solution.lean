import Hochster


universe u


theorem Objects (X : Type u) [TopologicalSpace X] [SpectralSpace X] :
    ∃ (R : Type u) (_ : CommRing R), Nonempty (X ≃ₜ PrimeSpectrum R) := HochsterMain X


theorem Morphisms {X : Type u} {Y : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y] [SpectralSpace Y]
    (f : X → Y) (hf : IsSpectralMap f) :
    ∃ (A : Type u) (B : Type u) (_ : CommRing A) (_ : CommRing B)
      (_ : IsReduced A) (_ : IsReduced B)
      (α : X ≃ₜ PrimeSpectrum A) (β : Y ≃ₜ PrimeSpectrum B) (h : B →+* A),
        PrimeSpectrum.comap h ∘ α = β ∘ f := MorphismInversion f hf
