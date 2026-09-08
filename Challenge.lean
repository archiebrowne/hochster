/-
Copyright (c) 2026 Anonymous Author(s). All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
import Mathlib

/-!
# Comparator challenge for Hochster's theorem

This is the challenge file for `leanprover/comparator`.  It imports only Mathlib, and states
both the object and morphism inversion theorems.
-/

universe u

/- Comparator challenge statement: Every spectral space is homeomorhpic to the prime spectrum
of some comutative ring. -/
theorem Objects (X : Type u) [TopologicalSpace X] [SpectralSpace X] :
    ∃ (R : Type u) (_ : CommRing R), Nonempty (X ≃ₜ PrimeSpectrum R) := sorry

/- Comparator challenge statement: Every spectral map between spectral spaces corresponds to a
ring homomorphism between the associated commutative rings. -/
theorem Morphisms {X : Type u} {Y : Type u}
    [TopologicalSpace X] [SpectralSpace X] [TopologicalSpace Y] [SpectralSpace Y]
    (f : X → Y) (hf : IsSpectralMap f) :
    ∃ (A : Type u) (B : Type u) (_ : CommRing A) (_ : CommRing B)
      (_ : IsReduced A) (_ : IsReduced B)
      (α : X ≃ₜ PrimeSpectrum A) (β : Y ≃ₜ PrimeSpectrum B) (h : B →+* A),
        PrimeSpectrum.comap h ∘ α = β ∘ f := sorry
