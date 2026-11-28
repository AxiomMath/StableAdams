module

public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.MatchingFiberJointKernel
public import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.JointKernel
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.NormalizedConnectivity.SecondMatchingFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `N^{m+2}` is a retract of the joint kernel in dual Dold–Kan coordinates

For the affine resolution of `(X, x₀)`, pushforward along the coordinates `ζ_{m+1}` maps the
matching fibre `N^{m+2} = normS L (m+1)` into the joint kernel
`Qc (Nk ∘ k) Dset ⊆ R[U (∏_{τ : [m+1] ↠ [k]} Nk k)]` (`ξN`), and pushforward along `ζ_{m+1}⁻¹`
maps it back (`ρN`); **`ξN_ρN : ξN ≫ ρN = 𝟙`**.
-/

open CategoryTheory Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.Reedy.AffineResolution StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Growth

variable {R : Type u} [CommRing R] (X : SSet.{u}) (x₀ : X _⦋0⦌) (m : ℕ)

/-- The family of normalized pieces indexed by `Surj (m+1)`. -/
abbrev Nfam : Surj (m + 1) → SimplicialObject (ModuleCat.{u} R) :=
  fun τ => Nk (R := R) X x₀ τ.k

/-- The joint kernel in the coordinates of level `m + 1`. -/
abbrev QN : SimplicialObject (ModuleCat.{u} R) := Qc (Nfam (R := R) X x₀ m) (Dset (n := m))

variable {X x₀ m}

lemma mapDomain_ζ_σ (j : Fin (m + 1)) (p : SimplexCategoryᵒᵖ)
    (v : ((Zr (R := R) X).obj ⦋m + 1⦌).obj p →₀ R) :
    mapDomain (rj X x₀ j p) (mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p) v) =
      mapDomain ((ζiso (R := R) X x₀ m).hom.app p)
        (mapDomain (((Zr (R := R) X).σ j).app p) v) := by
  rw [← mapDomain_comp, ← mapDomain_comp]
  congr 1
  funext z
  exact (ζ_σ X x₀ m j p z).symm

/-- Membership of the pushforward in the joint kernel. -/
lemma ξ_mem (p : SimplexCategoryᵒᵖ)
    (v : ReducedFree.K (R := R) ((pw (simplicialMonad R) (m + 2) X).obj p))
    (hs : ∀ i (hi : i < m + 2), (Lres (R := R) X x₀).sL (m + 1) i hi p v = 0) :
    (mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p) v.1 :
      (F R (UE (Nfam (R := R) X x₀ m))).obj p) ∈ QcS (Nfam (R := R) X x₀ m) Dset p := by
  refine ⟨?_, ?_, fun j => ?_⟩
  · exact (aug_mapDomain R _ _).trans (aug_val_of_K v)
  · change evalSum (mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p) v.1) = 0
    rw [evalSum_ζ X x₀ m p v, hs 0 (by omega), map_zero]
  · change mapDomain (((zeroOn (Nfam (R := R) X x₀ m) (Dset j)ᶜ).app p).hom)
      (mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p) v.1) = 0
    erw [← mapDomain_rj_eq_zero_iff, mapDomain_ζ_σ]
    have h := sL_succ_val X x₀ m j p v
    rw [hs (j.val + 1) (by omega)] at h
    erw [← h]
    exact mapDomain_zero

lemma ρ_aug (p : SimplexCategoryᵒᵖ) (w : (F R (UE (Nfam (R := R) X x₀ m))).obj p)
    (hw : w ∈ QcS (Nfam (R := R) X x₀ m) Dset p) :
    mapDomain ((ζiso (R := R) X x₀ (m + 1)).inv.app p) w ∈
      ReducedFree.K (R := R) ((pw (simplicialMonad R) (m + 2) X).obj p) :=
  mem_K_of_aug ((aug_mapDomain R _ _).trans hw.1)

lemma mapDomain_ζ_ζinv (p : SimplexCategoryᵒᵖ) (w : (UE (Nfam (R := R) X x₀ m)).obj p →₀ R) :
    mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p)
      (mapDomain ((ζiso (R := R) X x₀ (m + 1)).inv.app p) w) = w := by
  rw [← mapDomain_comp]
  have : (⇑((ζiso (R := R) X x₀ (m + 1)).hom.app p) ∘
      ⇑((ζiso (R := R) X x₀ (m + 1)).inv.app p)) = id :=
    funext fun y => ζ_inv_hom X x₀ (m + 1) p y
  rw [this, mapDomain_id]

lemma mapDomain_ζinv_ζ (p : SimplexCategoryᵒᵖ)
    (v : ((Zr (R := R) X).obj ⦋m + 1⦌).obj p →₀ R) :
    mapDomain ((ζiso (R := R) X x₀ (m + 1)).inv.app p)
      (mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p) v) = v := by
  rw [← mapDomain_comp]
  have : (⇑((ζiso (R := R) X x₀ (m + 1)).inv.app p) ∘
      ⇑((ζiso (R := R) X x₀ (m + 1)).hom.app p)) = id :=
    funext fun z => ζ_hom_inv X x₀ (m + 1) p z
  rw [this, mapDomain_id]

lemma ρ_sL (p : SimplexCategoryᵒᵖ) (w : (F R (UE (Nfam (R := R) X x₀ m))).obj p)
    (hw : w ∈ QcS (Nfam (R := R) X x₀ m) Dset p) (i : ℕ) (hi : i < m + 2) :
    (Lres (R := R) X x₀).sL (m + 1) i hi p ⟨_, ρ_aug p w hw⟩ = 0 := by
  rcases i with _ | j
  · apply Θ_injective X x₀ (m + 1) p
    rw [map_zero, ← evalSum_ζ X x₀ m p ⟨_, ρ_aug p w hw⟩]
    change evalSum (mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p)
      (mapDomain ((ζiso (R := R) X x₀ (m + 1)).inv.app p) w)) = 0
    erw [mapDomain_ζ_ζinv]
    exact hw.2.1
  · apply Subtype.ext
    have h := sL_succ_val X x₀ m ⟨j, by omega⟩ p ⟨_, ρ_aug p w hw⟩
    erw [h]
    have hw' : mapDomain (rj X x₀ ⟨j, by omega⟩ p) w = 0 := by
      erw [mapDomain_rj_eq_zero_iff]
      exact hw.2.2 ⟨j, by omega⟩
    erw [← mapDomain_ζ_ζinv p w, mapDomain_ζ_σ] at hw'
    exact (mapDomain_eq_zero_iff_of_injective (ζ_injective X x₀ m p) _).1 hw'

variable (X x₀ m)

/-- `N^{m+2} ⟶ Qc`, pushforward along the coordinates. -/
def ξN : normS (Lres (R := R) X x₀) (m + 1) ⟶ QN (R := R) X x₀ m where
  app p := ModuleCat.ofHom
    { toFun := fun x => ⟨mapDomain ((ζiso (R := R) X x₀ (m + 1)).hom.app p) x.1.1,
        ξ_mem p x.1 ((mem_ker_matchingMapMod_iff _ (m + 1) p x.1).1 x.2)⟩
      map_add' := fun x y => Subtype.ext (mapDomain_add (v₁ := x.1.1) (v₂ := y.1.1))
      map_smul' := fun c x => Subtype.ext (mapDomain_smul c x.1.1) }
  naturality p p' θ := by
    ext x
    apply Subtype.ext
    exact mapDomain_comm _ _ _ _ (fun z => NatTrans.naturality_apply
      (ζiso (R := R) X x₀ (m + 1)).hom θ z) _

/-- `Qc ⟶ N^{m+2}`, pushforward along the inverse coordinates. -/
def ρN : QN (R := R) X x₀ m ⟶ normS (Lres (R := R) X x₀) (m + 1) where
  app p := ModuleCat.ofHom
    { toFun := fun w => ⟨⟨mapDomain ((ζiso (R := R) X x₀ (m + 1)).inv.app p) w.1,
          ρ_aug p w.1 w.2⟩,
        (mem_ker_matchingMapMod_iff _ (m + 1) p _).2 fun i hi => ρ_sL p w.1 w.2 i hi⟩
      map_add' := fun v w => Subtype.ext (Subtype.ext (mapDomain_add (v₁ := v.1) (v₂ := w.1)))
      map_smul' := fun c w => Subtype.ext (Subtype.ext (mapDomain_smul c w.1)) }
  naturality p p' θ := by
    ext w
    apply Subtype.ext; apply Subtype.ext
    exact mapDomain_comm _ _ _ _ (fun z => NatTrans.naturality_apply
      (ζiso (R := R) X x₀ (m + 1)).inv θ z) _

/-- **`N^{m+2}` is a retract of the joint kernel.** -/
theorem ξN_ρN : ξN (R := R) X x₀ m ≫ ρN X x₀ m = 𝟙 _ := by
  ext p x : 3
  apply Subtype.ext; apply Subtype.ext
  exact mapDomain_ζinv_ζ p x.1.1

end StableAdams.ArithmeticFractureSquare.BKCompleteness.GrowthGen
