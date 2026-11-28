module

public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Counit
public import StableAdams.AlgebraicTopology.Quasicategory.Rectification.Unit
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma rectification adjunction: naturality of the unit and the counit

`L_B` on maps over `N B`, naturality of the unit `η_E : E → R_B L_B E` in `E` and of the counit
`ε_Y : L_B R_B Y → Y` in `Y`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CommaRect

open SSet RelNerve

variable {B : Type u} [SmallCategory B]

section LNat

variable {E E' : SSet.{u}} {p : E ⟶ nerve B} {p' : E' ⟶ nerve B} (f : E ⟶ E') (hf : f ≫ p' = p)

lemma LBmap_LBf {b b' : B} (g : b ⟶ b') : LBmap p g ≫ LBf f hf b' = LBf f hf b ≫ LBmap p' g := by
  apply pullback.hom_ext
  · rw [Category.assoc, LBf_fst, ← Category.assoc, LBmap_fst, Category.assoc, LBmap_fst, LBf_fst]
  · rw [Category.assoc, LBf_snd, LBmap_snd, Category.assoc, LBmap_snd, ← Category.assoc, LBf_snd]

/-- **`L_B` on maps over `N B`.** -/
noncomputable def LBnat : LBFunctor p ⟶ LBFunctor p' where
  app b := LBf f hf b
  naturality _ _ g := LBmap_LBf f hf g

lemma LBf_pair2 {b : B} {n : ℕ} (e : E _⦋n⦌) (y : ComposableArrows (Over b) n) (hy) :
    (LBf f hf b).app _ (pair2 p e y hy) =
      pair2 p' (f.app _ e) y (hy.trans (congrArg (fun F => F.app _ e) hf).symm) := by
  apply ext_simplex p'
  · rw [← NatTrans.comp_app_apply, LBf_fst, NatTrans.comp_app_apply, fst_pair2, fst_pair2]
  · rw [← NatTrans.comp_app_apply, LBf_snd, snd_pair2, snd_pair2]

lemma chain_map_eqToHom₂ {m : ℕ} {x x' : ComposableArrows B m} (hx : x = x') {k₁ k k₂ k' : Fin (m + 1)}
    (g₁ : k₁ ⟶ k) (g₂ : k ⟶ k₂) (g₁' : k₁ ⟶ k') (g₂' : k' ⟶ k₂) (h₁ : x.obj k₁ = x'.obj k₁)
    (h₂ : x.obj k₂ = x'.obj k₂) :
    (x.map g₁ ≫ x.map g₂) ≫ eqToHom h₂ = eqToHom h₁ ≫ (x'.map g₁' ≫ x'.map g₂') := by
  subst hx
  rw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.id_comp, ← x.map_comp, ← x.map_comp]
  exact congrArg x.map (Subsingleton.elim _ _)

/-- **Naturality of the unit in `E`.** -/
lemma unitS_nat {n : ℕ} (e : E _⦋n⦌) : unitS p' (f.app _ e) = mapY (LBnat f hf) (unitS p e) := by
  refine Simp.ext' (congrArg (fun F => F.app _ e) hf) fun J hJ => ?_
  refine comp_eqToHom_ext (lab p e J hJ) (LBf f hf _) (lab p' (f.app _ e) J hJ) _ fun V α => ?_
  rw [lab_app, lab_app, LBf_pair2]
  have he : f.app _ (E.map (stdSimplex.objEquiv α.1).op e) = E'.map (stdSimplex.objEquiv α.1).op (f.app _ e) :=
    NatTrans.naturality_apply f _ e
  refine eqToHom_app_pair2' p' ?_ he _ _ _ _
    (congrArg (fun x => x.obj (Fin.last _)) ((labChain_forget p e _ _ _).trans
      ((congrArg (fun F => F.app _ (E.map (stdSimplex.objEquiv α.1).op e)) hf.symm).trans
        ((congrArg (p'.app _) he).trans (labChain_forget p' (f.app _ e) J hJ α).symm)))) ?_ _
  · exact congrArg (fun x => x.obj (J.max' hJ)) (congrArg (fun F => F.app _ e) hf).symm
  · exact chain_map_eqToHom₂ (congrArg (fun F => F.app _ e) hf).symm _ _ _ _ _ _

lemma unit_nat : f ≫ unit p' = unit p ≫ RelNerve.map (LBnat f hf) := by
  ext U e
  obtain ⟨⟨n⟩⟩ := U
  exact unitS_nat f hf e

end LNat

section CNat

variable {Y Y' : B ⥤ SSet.{u}} (φ : Y ⟶ Y')

lemma topv_mapY {n : ℕ} (σ : Simp Y n) : topv (mapY φ σ) = (φ.app _).app _ (topv σ) := by
  unfold topv
  change (tr Y' σ.b _).app _ ((φ.app _).app _ _) = _
  rw [← NatTrans.comp_app_apply, ← NatTrans.comp_app_apply, tr, φ.naturality]
  rfl

lemma counit_nat_ofPair {b : B} {n : ℕ} (σ : (RN Y) _⦋n⦌) (β : ((proj Y).app _ σ).obj (Fin.last n) ⟶ b) :
    (counitApp Y' b).app _ ((LBf (RelNerve.map φ) (map_proj φ) b).app _ (ofPair (proj Y) σ β)) =
      (φ.app b).app _ ((counitApp Y b).app _ (ofPair (proj Y) σ β)) := by
  rw [LBf_ofPair, counitApp_ofPair, counitApp_ofPair]
  erw [eqToHom_comp_self]
  change (Y'.map β).app _ (topv (mapY φ (σ : Simp Y n))) = _
  refine (congrArg (fun z => (Y'.map β).app _ z) (topv_mapY φ (σ : Simp Y n))).trans ?_
  change ((φ.app _ ≫ Y'.map β).app _ _) = ((Y.map β ≫ φ.app b).app _ _)
  rw [φ.naturality]

lemma counit_nat_pt {b : B} {n : ℕ} (s : (LB (proj Y) b) _⦋n⦌) :
    (counitApp Y' b).app _ ((LBf (RelNerve.map φ) (map_proj φ) b).app _ s) = (φ.app b).app _ ((counitApp Y b).app _ s) := by
  rw [eq_ofPair_betaOf Y s]
  exact counit_nat_ofPair φ _ _

/-- **Naturality of the counit in `Y`.** -/
lemma counit_nat : LBnat (RelNerve.map φ) (map_proj φ) ≫ counit Y' = counit Y ≫ φ := by
  refine NatTrans.ext (funext fun b => NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun s => ?_))
  obtain ⟨⟨n⟩⟩ := U
  exact counit_nat_pt φ s

end CNat

end CommaRect

end StableAdams.SectionedFibrationClassification
