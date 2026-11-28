module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.EnrichedAdjunction
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Naturality of the tensor associativity and functoriality of the cotensor

* `tensorAssoc_naturality_spectrum`, `tensorAssoc_inv_naturality_spectrum`: the associativity
  `tensorAssoc : (E ⊗ K) ⊗ L ≅ E ⊗ (K × L)` and its inverse are natural in the spectrum `E`;
* `cotensorMapRight`: the functoriality of the cotensor `F^K` in the spectrum `F`
  (`cotensorMapRight_id`, `cotensorMapRight_comp`), compatible with the bijection
  `cotensorTensorEquiv` (`cotensorTensorEquiv_naturality_right`).
-/

open CategoryTheory MonoidalCategory Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SpEnr

open PtSSet Spectrum

variable {E E' F F' : Spectrum.{u}} {K K' L : SSet.{u}}

/-! ### Naturality of the ingredients -/

lemma app_eq_of_eq_point {X Y : Pointed.{u}} (φ ψ : X ⟶ Y) {x : X} (hx : x = X.point) :
    φ.toFun x = ψ.toFun x := by
  rw [hx, φ.map_point, ψ.map_point]

lemma tensorAssoc_naturality_spectrum (e : E' ⟶ E) :
    tensorMapLeft (tensorMapLeft e K) L ≫ (tensorAssoc K L E).hom =
      (tensorAssoc K L E').hom ≫ tensorMapLeft e (K ⊗ L) :=
  hom_ext fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext_left fun a y z => by
    cases y with
    | none =>
      refine app_eq_of_eq_point _ _ ?_
      exact (congrArg (fun w => PointedSmash.mk (Y := (plus.obj L).obj k) w z)
        (PointedSmash.mk_point_right (Y := (plus.obj K).obj k) a)).trans
        (PointedSmash.mk_point_left _)
    | some y =>
      cases z with
      | none =>
        exact app_eq_of_eq_point _ _ (PointedSmash.mk_point_right (Y := (plus.obj L).obj k) _)
      | some z => rfl

lemma tensorAssoc_inv_naturality_spectrum (e : E' ⟶ E) :
    (tensorAssoc K L E').inv ≫ tensorMapLeft (tensorMapLeft e K) L =
      tensorMapLeft e (K ⊗ L) ≫ (tensorAssoc K L E).inv := by
  rw [Iso.eq_comp_inv, Category.assoc, tensorAssoc_naturality_spectrum, Iso.inv_hom_id_assoc]

/-- Functoriality of the cotensor in the spectrum. -/
def cotensorMapRight (h : F ⟶ F') (K : SSet.{u}) : cotensor F K ⟶ cotensor F' K :=
  cotensorTensorEquiv.symm (cotensorTensorEquiv (𝟙 (cotensor F K)) ≫ h)

lemma cotensorTensorEquiv_naturality_right (g : E ⟶ cotensor F K) (h : F ⟶ F') :
    cotensorTensorEquiv (g ≫ cotensorMapRight h K) = cotensorTensorEquiv g ≫ h := by
  rw [cotensorTensorEquiv_naturality_left, cotensorMapRight, Equiv.apply_symm_apply,
    ← Category.assoc, ← cotensorTensorEquiv_naturality_left, Category.comp_id]

lemma cotensorMapRight_id (K : SSet.{u}) : cotensorMapRight (𝟙 F) K = 𝟙 _ := by
  rw [cotensorMapRight, Category.comp_id, Equiv.symm_apply_apply]

lemma cotensorMapRight_comp {F'' : Spectrum.{u}} (h : F ⟶ F') (h' : F' ⟶ F'') (K : SSet.{u}) :
    cotensorMapRight (h ≫ h') K = cotensorMapRight h K ≫ cotensorMapRight h' K := by
  apply cotensorTensorEquiv.injective
  rw [cotensorTensorEquiv_naturality_right]
  simp only [cotensorMapRight, Equiv.apply_symm_apply, Category.assoc]

end StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.SpEnr
