module

public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.Cochain
public import StableAdams.Algebra.Homology.TotalComplex.StaircaseBounded
public import StableAdams.Algebra.Homology.TotalComplex.MappingConeTotal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Algebra.Homology.TotalComplex.MappingConeTotalBounded
import StableAdams.Algebra.Homology.EilenbergZilber.CochainRetract

@[expose] public section

/-!
# The cochain realization lemma with a degree bound

Diagonal germ surjectivity and injectivity with a degree bound (`diagSurj0Le`, `diagSurjSLe`,
`diagInj0Le`, `diagInjSLe`): with germ injectivity of the column maps at positions of total degree
`≤ D` and germ surjectivity at total degree `< D`, the diagonal is germ surjective in degrees `N`
with `N + 1 ≤ D` and germ injective in degrees `N ≤ D`.
The Eilenberg–Zilber retract preserves degrees, so the bounds pass unchanged from the total complex
(`totSurjSLe` and its companions) to the diagonal.
-/

noncomputable section

set_option linter.unusedVariables false

open CategoryTheory Opposite Simplicial SimplexCategory

namespace StableAdams.EtaleHomotopyType

namespace Diag

open Staircase

variable {k : Type*} [AddCommGroup k] {J : Type*} [Category J] {A B : J ⥤ Bis} (ρ : A ⟶ B)

variable {D : ℕ} (hI0 : ColInj0Le (dvA k B) (resA k B) (gρ k ρ) D)
  (hIS : ColInjSLe (dvA k A) (dvA k B) (resA k B) (gρ k ρ) D)
  (hS0 : ColSurj0Lt (dvA k A) (dvA k B) (resA k A) (gρ k ρ) D)
  (hSS : ColSurjSLt (dvA k A) (dvA k B) (resA k A) (gρ k ρ) D)

include hI0 hIS hS0 hSS

/-- Total germ surjectivity for the cochain systems, positive degree. -/
lemma totSurjSLe' {j : J} {m : ℕ} (hmD : m + 2 ≤ D) (ψ : Tot (XA k A) j (m + 1))
    (hψ : δT (dhA k A) (dvA k A) j (m + 1) ψ = 0) :
    ∃ (j' : J) (f : j' ⟶ j) (χ : Tot (XA k B) j' (m + 1)) (ω : Tot (XA k A) j' m),
      δT (dhA k B) (dvA k B) j' (m + 1) χ = 0 ∧
        resT (resA k A) f (m + 1) ψ = gT (g := gρ k ρ) χ + δT (dhA k A) (dvA k A) j' m ω :=
  totSurjSLe (fun j p q x => dhC_dhC p q x) (fun j p q x => dvC_dvC p q x)
    (fun j p q x => dhC_dvC p q x) (fun j p q y => dhC_dhC p q y) (fun j p q y => dvC_dvC p q y)
    (fun j p q y => dhC_dvC p q y) (fun j p q y => preC_dhC _ p q y)
    (fun j p q y => preC_dvC _ p q y) (fun f p q x => preC_dhC _ p q x)
    (fun f p q x => preC_dvC _ p q x) (fun g' f p q x => resA_comp A g' f p q x)
    (fun f p q y => preC_dhC _ p q y) (fun f p q y => preC_dvC _ p q y)
    (fun g' f p q y => resA_comp B g' f p q y) (fun f p q y => gρ_res ρ f p q y)
    hI0 hIS hS0 hSS hmD ψ hψ

lemma totSurj0Le' {j : J} (hD : 1 ≤ D) (ψ : Tot (XA k A) j 0) (hψ : δT (dhA k A) (dvA k A) j 0 ψ = 0) :
    ∃ (j' : J) (f : j' ⟶ j) (χ : Tot (XA k B) j' 0),
      δT (dhA k B) (dvA k B) j' 0 χ = 0 ∧ resT (resA k A) f 0 ψ = gT (g := gρ k ρ) χ :=
  totSurj0Le (fun j p q x => dhC_dhC p q x) (fun j p q x => dvC_dvC p q x)
    (fun j p q x => dhC_dvC p q x) (fun j p q y => dhC_dhC p q y) (fun j p q y => dvC_dvC p q y)
    (fun j p q y => dhC_dvC p q y) (fun j p q y => preC_dhC _ p q y)
    (fun j p q y => preC_dvC _ p q y) (fun f p q x => preC_dhC _ p q x)
    (fun f p q x => preC_dvC _ p q x) (fun g' f p q x => resA_comp A g' f p q x)
    (fun f p q y => preC_dhC _ p q y) (fun f p q y => preC_dvC _ p q y)
    (fun g' f p q y => resA_comp B g' f p q y) (fun f p q y => gρ_res ρ f p q y)
    hI0 hIS hS0 hSS hD ψ hψ

lemma totInjSLe' {j : J} {m : ℕ} (hmD : m + 1 ≤ D) (χ : Tot (XA k B) j (m + 1)) (ω : Tot (XA k A) j m)
    (hχ : δT (dhA k B) (dvA k B) j (m + 1) χ = 0)
    (hω : gT (g := gρ k ρ) χ = δT (dhA k A) (dvA k A) j m ω) :
    ∃ (j' : J) (f : j' ⟶ j) (χ' : Tot (XA k B) j' m),
      resT (resA k B) f (m + 1) χ = δT (dhA k B) (dvA k B) j' m χ' :=
  totInjSLe (fun j p q x => dhC_dhC p q x) (fun j p q x => dvC_dvC p q x)
    (fun j p q x => dhC_dvC p q x) (fun j p q y => dhC_dhC p q y) (fun j p q y => dvC_dvC p q y)
    (fun j p q y => dhC_dvC p q y) (fun j p q y => preC_dhC _ p q y)
    (fun j p q y => preC_dvC _ p q y) (fun f p q x => preC_dhC _ p q x)
    (fun f p q x => preC_dvC _ p q x) (fun g' f p q x => resA_comp A g' f p q x)
    (fun f p q y => preC_dhC _ p q y) (fun f p q y => preC_dvC _ p q y)
    (fun g' f p q y => resA_comp B g' f p q y) (fun f p q y => gρ_res ρ f p q y)
    hI0 hIS hS0 hSS hmD χ ω hχ hω

lemma totInj0Le' {j : J} (χ : Tot (XA k B) j 0) (hχ : δT (dhA k B) (dvA k B) j 0 χ = 0)
    (hg : gT (g := gρ k ρ) χ = 0) : ∃ (j' : J) (f : j' ⟶ j), resT (resA k B) f 0 χ = 0 :=
  totInj0Le (fun j p q x => dhC_dhC p q x) (fun j p q x => dvC_dvC p q x)
    (fun j p q x => dhC_dvC p q x) (fun j p q y => dhC_dhC p q y) (fun j p q y => dvC_dvC p q y)
    (fun j p q y => dhC_dvC p q y) (fun j p q y => preC_dhC _ p q y)
    (fun j p q y => preC_dvC _ p q y) (fun f p q x => preC_dhC _ p q x)
    (fun f p q x => preC_dvC _ p q x) (fun g' f p q x => resA_comp A g' f p q x)
    (fun f p q y => preC_dhC _ p q y) (fun f p q y => preC_dvC _ p q y)
    (fun g' f p q y => resA_comp B g' f p q y) (fun f p q y => gρ_res ρ f p q y)
    hI0 hIS hS0 hSS χ hχ hg

/-- **Diagonal germ surjectivity**, positive degree. -/
theorem diagSurjSLe {j : J} {m : ℕ} (hmD : m + 2 ≤ D) (φ : cell (A.obj j) (m + 1) (m + 1) → k)
    (hφ : δD k _ (m + 1) φ = 0) :
    ∃ (j' : J) (f : j' ⟶ j) (ϑ : cell (B.obj j') (m + 1) (m + 1) → k)
      (ζ : cell (A.obj j') m m → k), δD k _ (m + 1) ϑ = 0 ∧
        preC k (A.map f) (m + 1) (m + 1) φ = preC k (ρ.app j') (m + 1) (m + 1) ϑ + δD k _ m ζ := by
  obtain ⟨j', f, χ, ω, hχ, he⟩ := totSurjSLe' ρ hI0 hIS hS0 hSS hmD (nablaS k (A.obj j) (m + 1) φ) (by
    change δTC k _ (m + 1) (nablaS k _ (m + 1) φ) = 0
    rw [nablaS_δD, hφ, map_zero])
  refine ⟨j', f, awS k _ (m + 1) χ, awS k _ m ω + preC k (A.map f) m m (etaS k _ m φ), ?_, ?_⟩
  · rw [awS_δTC]
    exact (congrArg (awS k _ (m + 2)) hχ).trans (map_zero _)
  · have hL : awS k (A.obj j') (m + 1) (resT (resA k A) f (m + 1) (nablaS k (A.obj j) (m + 1) φ)) =
        preC k (A.map f) _ _ φ - δD k _ m (preC k (A.map f) m m (etaS k _ m φ)) := by
      change awS k _ (m + 1) (resTC k (A.map f) (m + 1) (nablaS k _ (m + 1) φ)) = _
      rw [← preC_awS, awS_nablaS_succ, hφ, map_zero, sub_zero, map_sub, preC_δD]
    have hR : awS k (A.obj j') (m + 1) (gT (g := gρ k ρ) χ + δT (dhA k A) (dvA k A) j' m ω) =
        preC k (ρ.app j') _ _ (awS k _ (m + 1) χ) + δD k _ m (awS k _ m ω) := by
      rw [map_add]
      congr 1
      · change awS k _ (m + 1) (resTC k (ρ.app j') (m + 1) χ) = _
        rw [← preC_awS]
      · change awS k _ (m + 1) (δTC k _ m ω) = _
        rw [← awS_δTC]
    have h := hL.symm.trans ((congrArg _ he).trans hR)
    rw [map_add, ← add_assoc, ← h, sub_add_cancel]

/-- **Diagonal germ surjectivity**, degree `0`. -/
theorem diagSurj0Le {j : J} (hD : 1 ≤ D) (φ : cell (A.obj j) 0 0 → k) (hφ : δD k _ 0 φ = 0) :
    ∃ (j' : J) (f : j' ⟶ j) (ϑ : cell (B.obj j') 0 0 → k), δD k _ 0 ϑ = 0 ∧
      preC k (A.map f) 0 0 φ = preC k (ρ.app j') 0 0 ϑ := by
  obtain ⟨j', f, χ, hχ, he⟩ := totSurj0Le' ρ hI0 hIS hS0 hSS hD (nablaS k (A.obj j) 0 φ) (by
    change δTC k _ 0 (nablaS k _ 0 φ) = 0
    rw [nablaS_δD, hφ, map_zero])
  refine ⟨j', f, awS k _ 0 χ, ?_, ?_⟩
  · rw [awS_δTC]
    exact (congrArg (awS k _ 1) hχ).trans (map_zero _)
  · have hL : awS k (A.obj j') 0 (resT (resA k A) f 0 (nablaS k (A.obj j) 0 φ)) =
        preC k (A.map f) _ _ φ := by
      change awS k _ 0 (resTC k (A.map f) 0 (nablaS k _ 0 φ)) = _
      rw [← preC_awS, awS_nablaS_zero, hφ, map_zero, sub_zero]
    have hR : awS k (A.obj j') 0 (gT (g := gρ k ρ) χ) = preC k (ρ.app j') _ _ (awS k _ 0 χ) := by
      change awS k _ 0 (resTC k (ρ.app j') 0 χ) = _
      rw [← preC_awS]
    exact hL.symm.trans ((congrArg _ he).trans hR)

/-- **Diagonal germ injectivity**, positive degree. -/
theorem diagInjSLe {j : J} {m : ℕ} (hmD : m + 1 ≤ D) (ϑ : cell (B.obj j) (m + 1) (m + 1) → k)
    (ζ : cell (A.obj j) m m → k) (hϑ : δD k _ (m + 1) ϑ = 0)
    (hζ : preC k (ρ.app j) (m + 1) (m + 1) ϑ = δD k _ m ζ) :
    ∃ (j' : J) (f : j' ⟶ j) (ϑ' : cell (B.obj j') m m → k),
      preC k (B.map f) (m + 1) (m + 1) ϑ = δD k _ m ϑ' := by
  obtain ⟨j', f, χ', he⟩ := totInjSLe' ρ hI0 hIS hS0 hSS hmD (nablaS k (B.obj j) (m + 1) ϑ)
    (nablaS k (A.obj j) m ζ) (by
      change δTC k _ (m + 1) (nablaS k _ (m + 1) ϑ) = 0
      rw [nablaS_δD, hϑ, map_zero]) (by
      change resTC k (ρ.app j) (m + 1) (nablaS k _ (m + 1) ϑ) = δTC k _ m (nablaS k _ m ζ)
      rw [resTC_nablaS, hζ, nablaS_δD])
  refine ⟨j', f, awS k _ m χ' + preC k (B.map f) m m (etaS k _ m ϑ), ?_⟩
  have hL : awS k (B.obj j') (m + 1) (resT (resA k B) f (m + 1) (nablaS k (B.obj j) (m + 1) ϑ)) =
      preC k (B.map f) _ _ ϑ - δD k _ m (preC k (B.map f) m m (etaS k _ m ϑ)) := by
    change awS k _ (m + 1) (resTC k (B.map f) (m + 1) (nablaS k _ (m + 1) ϑ)) = _
    rw [← preC_awS, awS_nablaS_succ, hϑ, map_zero, sub_zero, map_sub, preC_δD]
  have hR : awS k (B.obj j') (m + 1) (δT (dhA k B) (dvA k B) j' m χ') = δD k _ m (awS k _ m χ') := by
    change awS k _ (m + 1) (δTC k _ m χ') = _
    rw [← awS_δTC]
  have h := hL.symm.trans ((congrArg _ he).trans hR)
  rw [map_add, ← h, sub_add_cancel]

/-- **Diagonal germ injectivity**, degree `0`. -/
theorem diagInj0Le {j : J} (ϑ : cell (B.obj j) 0 0 → k) (hϑ : δD k _ 0 ϑ = 0)
    (hρ : preC k (ρ.app j) 0 0 ϑ = 0) :
    ∃ (j' : J) (f : j' ⟶ j), preC k (B.map f) 0 0 ϑ = 0 := by
  obtain ⟨j', f, he⟩ := totInj0Le' ρ hI0 hIS hS0 hSS (nablaS k (B.obj j) 0 ϑ) (by
      change δTC k _ 0 (nablaS k _ 0 ϑ) = 0
      rw [nablaS_δD, hϑ, map_zero]) (by
      change resTC k (ρ.app j) 0 (nablaS k _ 0 ϑ) = 0
      rw [resTC_nablaS, hρ, map_zero])
  refine ⟨j', f, ?_⟩
  have hL : awS k (B.obj j') 0 (resT (resA k B) f 0 (nablaS k (B.obj j) 0 ϑ)) =
      preC k (B.map f) _ _ ϑ := by
    change awS k _ 0 (resTC k (B.map f) 0 (nablaS k _ 0 ϑ)) = _
    rw [← preC_awS, awS_nablaS_zero, hϑ, map_zero, sub_zero]
  rw [← hL, he, map_zero]

end Diag

end StableAdams.EtaleHomotopyType
