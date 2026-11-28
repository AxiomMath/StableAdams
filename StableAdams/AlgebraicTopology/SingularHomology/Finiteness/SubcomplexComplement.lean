module

public import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.OpenStar
public import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SingularHomology.Finiteness.FiniteUnion

@[expose] public section

noncomputable section

open Set Topology
open StableAdams.ConnectiveComplexKTheory.SingularLocal

namespace StableAdams.AnalyticFiniteHomology

open Polyhedron

lemma finiteHomology_multiStar (k : Type) [Field k] [Finite k] (L : OSC)
    (σ : Finset L.V) (hσ : σ.Nonempty) :
    HasFiniteHomology k (TopCat.of (multiStar L σ)) := by
  by_cases h : (multiStar L σ).Nonempty
  · have := contractible_multiStar L hσ h
    exact finiteHomology_of_contractible k _
  · have : IsEmpty (multiStar L σ) := Set.isEmpty_coe_sort.mpr (Set.not_nonempty_iff_eq_empty.mp h)
    exact finiteHomology_of_isEmpty k _

lemma finiteHomology_starUnion (k : Type) [Field k] [Finite k] (L : OSC) (s : Finset L.V) :
    HasFiniteHomology k (TopCat.of ↥(⋃ v ∈ s, openStar L v)) := by
  apply finiteHomology_finiteUnion k s (openStar L) (fun v _ ↦ isOpen_openStar L v)
  intro t _ ht
  exact finiteHomology_of_homeomorph k (multiStarHomeomorph L t)
    (finiteHomology_multiStar k L t ht)

namespace Polyhedron

variable (L : OSC) (A : Set (Finset L.V))

def faceRegion : Set L.real := {t | L.supp t.1 ∈ A}

def outsideFaces : Finset L.Fc := by
  classical
  exact Finset.univ.filter (fun σ : L.Fc ↦ σ.1 ∉ A)

lemma sd_outside_eq_starUnion
    (hdown : ∀ σ ∈ A, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ A) :
    L.sdHomeo ⁻¹' (faceRegion L A)ᶜ =
      ⋃ σ ∈ outsideFaces L A, openStar L.sd σ := by
  classical
  ext u
  obtain ⟨τ, hτ, htop⟩ := L.chain_exists_top u.2.2.2.1 u.2.2.2.2
  have hs := L.supp_beta u.2 hτ htop
  change (L.supp (L.beta u.1) ∉ A) ↔ _
  rw [hs]
  simp only [outsideFaces, mem_iUnion, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · intro h
    refine ⟨τ, h, ?_⟩
    exact lt_of_le_of_ne (u.2.1 τ) ((L.sd.mem_supp).mp hτ).symm
  · rintro ⟨σ, hσ, huσ⟩ hτA
    have hσsupp : σ ∈ L.sd.supp u.1 := (L.sd.mem_supp).mpr huσ.ne'
    exact hσ (hdown τ.1 hτA σ.1 (htop σ hσsupp) (L.ne _ σ.2))

end Polyhedron

lemma finiteHomology_subcomplexComplement (k : Type) [Field k] [Finite k]
    (L : OSC) (A : Set (Finset L.V))
    (hdown : ∀ σ ∈ A, ∀ τ ⊆ σ, τ.Nonempty → τ ∈ A) :
    HasFiniteHomology k (TopCat.of ↥((faceRegion L A)ᶜ)) := by
  classical
  let e : ↥(L.sdHomeo ⁻¹' (faceRegion L A)ᶜ) ≃ₜ ↥((faceRegion L A)ᶜ) :=
    L.sdHomeo.subtype (fun _ ↦ Iff.rfl)
  apply finiteHomology_of_homeomorph k e.symm
  rw [sd_outside_eq_starUnion L A hdown]
  exact finiteHomology_starUnion k L.sd _

end StableAdams.AnalyticFiniteHomology
