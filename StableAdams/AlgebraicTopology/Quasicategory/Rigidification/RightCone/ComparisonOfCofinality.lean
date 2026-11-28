module

public import StableAdams.AlgebraicTopology.BarConstruction.Simplicial.SimplexCategoryBar
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.DerivedUnitReduction
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Gadget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The right-cone comparison is weak given right-cone cofinality; L3b from cofinality

For `E : SSet.{u}` and vertices `x, y`, write `X = Map^R_E(x, y)`, `T = T_E(x, y)` (a Kan
complex) and `c = cmpR E x y ≫ R_{S₊}(qH E x y) : X ⟶ R_{S₊} T`. The actual zigzag is
compared with `c` through bars over simplex categories:

* the coefficient isomorphism `αR : S^•₊ ≅ 𝔖R^•(0, 1)` over `Δ ↓ X` (`rconeIso`, natural by
  `rconeIso_natural`);
* `cmp_square`: reindexing along `Δ ↓ c` followed by the positive-pinch evaluation of
  `R_{S₊} T` is literally `αR`, then the right-cone evaluation `diag b(Δ ↓ X, 𝔖R^•(0,1)) → 𝔖E(x,y)`,
  then `qH`;
* **`cmpR_weak_of_cofinal`**: if `RightConeCofinal E x y` (`N d_E` weak), then `c` is weak
  (no quasicategory hypothesis is used beyond the cofinality input);
* **`uE_t2_of_cofinal`**: for a quasicategory `E`, right-cone cofinality at all pairs of
  vertices gives L3b, `CET.T2 (uE E)` (through `FlaggedNecklaceCategory.uE_t2_of_cmpR`).
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone
open StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification
open StableAdams.SectionedFibrationClassification.CoherentMapRes (SpU RS RSpost KH flagMap_ulift_id)
open StableAdams.SectionedFibrationClassification.Pinched (flagMap)

variable (E : SSet.{u}) (x y : E _⦋0⦌)

/-- The Kan complex `T_E(x, y)`. -/
noncomputable abbrev TH : SSet.{u} := KH (O := TE E) ((uE E).app (op ⦋0⦌) x) ((uE E).app (op ⦋0⦌) y)

noncomputable instance kan_TH : SSet.KanComplex (TH E x y) :=
  StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ.kan_hom _ _

/-- The composite `c = cmpR ≫ R_{S₊}(qH)`. -/
noncomputable abbrev cmpQ : MR E x y ⟶ RS.{u, u} (TH E x y) :=
  cmpR E x y ≫ RSpost.{u, u} (qH E x y)

/-- **The coefficient isomorphism** `S^•₊ ⟶ 𝔖R^•(0, 1)` over `Δ ↓ Map^R_E(x, y)`. -/
noncomputable def αR : Sp (MR E x y) ⟶ dE E x y ⋙ ΦG E x y where
  app a := (rconeIso.{u} a.n).inv
  naturality {a b} f := by
    change flagMap (lθ f.1.down) ≫ (rconeIso.{u} b.n).inv = (rconeIso.{u} a.n).inv ≫ rhMap f.1.down
    rw [Iso.eq_inv_comp, ← Category.assoc, Iso.comp_inv_eq]
    exact (rconeIso_natural f.1.down).symm

lemma αR_weak (a : SxO (MR E x y)) : SSetW.IsWeakEquivalence ((αR E x y).app a) :=
  @SSetW.isWeakEquivalence_of_isIso _ _ _ (Iso.isIso_inv _)

lemma cmp_coc : (cE (TH E x y)).reix (sxF (cmpQ E x y)) =
    ((cR E x y).pre (αR E x y)).post (qH E x y) :=
  Coc.ext' (funext fun _ => rfl)

lemma cmp_square :
    diag.map (eReix (Sp (RS.{u, u} (TH E x y))) (sxF (cmpQ E x y))) ≫ barAugE (cE (TH E x y)) =
      (diag.map (eMap (αR E x y)) ≫ barAugE (cR E x y)) ≫ qH E x y := by
  rw [barAugE_reix, barAugE_pre, barAugE_post]
  exact congrArg barAugE (cmp_coc E x y)

/-- **The right-cone comparison is weak, given right-cone cofinality.** -/
theorem cmpR_weak_of_cofinal (h : RightConeCofinal E x y) :
    SSetW.IsWeakEquivalence (cmpR E x y ≫ RSpost.{u, u} (qH E x y)) := by
  have hR : SSetW.IsWeakEquivalence
      ((diag.map (eMap (αR E x y)) ≫ barAugE (cR E x y)) ≫ qH E x y) :=
    ((eMap_weak _ (αR_weak E x y)).comp (rc_bar_aug_weak E x y h)).comp (qH_weak E x y)
  rw [← cmp_square] at hR
  have hr := SSetW.IsWeakEquivalence.of_comp_left (sp_aug_weak (TH E x y)) hR
  have hn := nerve_weak_of_eReix _ _ hr fun a => spU_wcontr a.n
  exact (sx_weak_iff _).1 hn

/-- **L3b from right-cone cofinality.** -/
theorem uE_t2_of_cofinal [E.Quasicategory] (h : ∀ x y : E _⦋0⦌, RightConeCofinal E x y) :
    StableAdams.SectionedFibrationClassification.CET.T2 (uE E) :=
  uE_t2_of_cmpR E fun x y => cmpR_weak_of_cofinal E x y (h x y)

end StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction
