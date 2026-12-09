module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.GadgetBar
public import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftRightHomKan
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.ComponentwiseTerminal
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.Gadget
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialNerve.PinchedCube.ULiftPrismWeaklyContractible
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplex-category bars: `N(Δ ↓ g)` detects weak maps; the positive-pinch evaluation

For `Z : SSet.{u}` on the simplex category `Δ ↓ Z` (`SxO Z`):

* `Dl Z`: the standard-simplex coefficients `([n], z) ↦ Δ[n]`, with the Yoneda cocone `cY Z`;
  **`dl_aug_weak`**: `diag b(Δ ↓ Z, Δ[•]) ⟶ Z` is weak for every `Z` (each value functor has
  initial objects in its fibres, `nerveMap_discrete_weak'`);
* **`sx_weak_iff`**: `N(Δ ↓ g)` is weak iff `g` is (two-out-of-three with the weak index and
  evaluation augmentations, both strictly natural in `g`);
* `Sp Z`: the positive-pinch coefficients `([n], z) ↦ Sⁿ₊` (`CoherentMapRes.SpU`, direct images of
  flags); for `R_{S₊} T` the tautological cocone `cE T`;
* **`sp_aug_weak`**: for a Kan complex `T`, the positive-pinch evaluation
  `diag b(Δ ↓ R_{S₊} T, S^•₊) ⟶ T` is weak (comparison with the standard simplex bar through
  `ψ : S^•₊ → Δ[•]` and `ψ^* : T → R_{S₊} T`).
-/

open CategoryTheory Simplicial Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
open StableAdams.SectionedFibrationClassification.CoherentMapRes (SpU RS flagMap_ulift_id flagMap_ulift_comp)
open StableAdams.SectionedFibrationClassification.Pinched (flagMap)

/-! ### Standard simplex coefficients -/

/-- The standard-simplex coefficients `([n], z) ↦ Δ[n]`. -/
def Dl (Z : SSet.{u}) : SxO Z ⥤ SSet.{u} where
  obj a := Δ[a.n]
  map f := SSet.stdSimplex.map f.1.down
  map_id _ := SSet.stdSimplex.map_id _
  map_comp _ _ := SSet.stdSimplex.map_comp _ _

/-- The Yoneda cocone `Δ[n] ⟶ Z`. -/
noncomputable def cY (Z : SSet.{u}) : Coc (Dl Z) Z where
  ε a := SSet.yonedaEquiv.symm a.σ
  w {_ b} f := (SSet.yonedaEquiv_symm_naturality_left f.1.down b.σ).trans
    (congrArg SSet.yonedaEquiv.symm f.2)

lemma cval_cY (Z : SSet.{u}) {q : ℕ} (P : EO (Dl Z) q) :
    cval (cY Z) P = Z.map (SSet.stdSimplex.objEquiv.{u} P.z).op P.i.σ := rfl

/-- The value functors of the standard simplex bar have initial objects in their fibres. -/
theorem eV_cY_weak (Z : SSet.{u}) (q : ℕ) : SSetW.IsWeakEquivalence (nerveMap (eV (cY Z) q)) := by
  refine FlaggedNecklaceCategory.nerveMap_discrete_weak' _ fun w => ?_
  refine ⟨⟨⟨q, w⟩, SSet.stdSimplex.objEquiv.{u}.symm (𝟙 _)⟩, ?_, fun P hP => ?_⟩
  · change (⟨Z.map (𝟙 ⦋q⦌).op w⟩ : Discrete _) = ⟨w⟩
    rw [op_id, Functor.map_id_apply]
  · have hw : Z.map (SSet.stdSimplex.objEquiv.{u} P.z).op P.i.σ = w := congrArg Discrete.as hP
    refine ⟨{ default := ⟨⟨⟨SSet.stdSimplex.objEquiv.{u} P.z⟩, hw⟩, ?_⟩, uniq := fun f => ?_ }⟩
    · change SSet.stdSimplex.objEquiv.{u}.symm (𝟙 _ ≫ SSet.stdSimplex.objEquiv.{u} P.z) = P.z
      rw [Category.id_comp]
      exact Equiv.symm_apply_apply _ _
    · refine e_hom_ext (sx_hom_ext ?_)
      have h2 := congrArg SSet.stdSimplex.objEquiv.{u} f.2
      change SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 _ ≫ f.1.1.down)) = _ at h2
      rw [Equiv.apply_symm_apply, Category.id_comp] at h2
      exact h2

/-- **The standard simplex bar evaluates weakly**: `diag b(Δ ↓ Z, Δ[•]) ⟶ Z`. -/
theorem dl_aug_weak (Z : SSet.{u}) : SSetW.IsWeakEquivalence (barAugE (cY Z)) :=
  barAugE_weak _ (eV_cY_weak Z)

lemma wcontr_std (n : ℕ) : WContr (Δ[n] : SSet.{u}) :=
  (FlaggedNecklaceCategory.wcontr_iff_univ _).2 (StableAdams.SectionedFibrationClassification.Univ.PrismWeakU.wcontr_std n)

/-! ### `N(Δ ↓ g)` detects weak maps -/

section Detect

variable {Z Z' : SSet.{u}} (g : Z ⟶ Z')

lemma cY_reix : barAugE ((cY Z').reix (sxF g)) = barAugE ((cY Z).post g) := by
  ext n ch
  exact (congrArg (fun f => f.app _ (ch.obj 0).z)
    (SSet.yonedaEquiv_symm_comp (ch.obj 0).i.σ g)).symm

lemma dl_square : diag.map (eReix (Dl Z') (sxF g)) ≫ barAugE (cY Z') = barAugE (cY Z) ≫ g := by
  rw [barAugE_reix, cY_reix, barAugE_post]

/-- **`N(Δ ↓ g)` is weak iff `g` is.** -/
theorem sx_weak_iff : SSetW.IsWeakEquivalence (nerveMap (sxF g)) ↔ SSetW.IsWeakEquivalence g := by
  constructor
  · intro h
    have hr := eReix_weak (Dl Z') (sxF g) h fun a => wcontr_std a.n
    have h2 : SSetW.IsWeakEquivalence (barAugE (cY Z) ≫ g) := by
      rw [← dl_square]; exact hr.comp (dl_aug_weak Z')
    exact SSetW.IsWeakEquivalence.of_comp_right (dl_aug_weak Z) h2
  · intro h
    have h2 : SSetW.IsWeakEquivalence (diag.map (eReix (Dl Z') (sxF g)) ≫ barAugE (cY Z')) := by
      rw [dl_square]; exact (dl_aug_weak Z).comp h
    have hr := SSetW.IsWeakEquivalence.of_comp_left (dl_aug_weak Z') h2
    exact nerve_weak_of_eReix (Dl Z') (sxF g) hr fun a => wcontr_std a.n

end Detect

/-! ### Positive-pinch coefficients -/

/-- The positive-pinch coefficients `([n], z) ↦ Sⁿ₊`. -/
def Sp (Z : SSet.{u}) : SxO Z ⥤ SSet.{u} where
  obj a := SpU.{u} a.n
  map f := flagMap f.1.down.toOrderHom.uliftMap
  map_id _ := flagMap_ulift_id _
  map_comp f g := flagMap_ulift_comp f.1.down g.1.down

/-- The tautological cocone of `R_{S₊} T`: a simplex `Sⁿ₊ ⟶ T` evaluates. -/
def cE (T : SSet.{u}) : Coc (Sp (RS.{u, u} T)) T where
  ε a := a.σ.down
  w f := congrArg ULift.down f.2

/-- `ψ : Sⁿ₊ ⟶ Δ[n]`. -/
noncomputable def ψS (n : ℕ) : SpU.{u} n ⟶ Δ[n] :=
  (StableAdams.SectionedFibrationClassification.Univ.CoherentMapResU.spIsoL n).hom ≫ StableAdams.SectionedFibrationClassification.Univ.PinchedU.psiL n

/-- `ψ` as a coefficient map `S^•₊ ⟶ Δ[•]`. -/
noncomputable def ψC (Z : SSet.{u}) : Sp Z ⟶ Dl Z where
  app a := ψS a.n
  naturality {a b} f := by
    change flagMap f.1.down.toOrderHom.uliftMap ≫ ψS b.n = ψS a.n ≫ SSet.stdSimplex.map f.1.down
    unfold ψS
    rw [← Category.assoc, StableAdams.SectionedFibrationClassification.Univ.CoherentMapResU.spIsoL_natural]
    refine (Category.assoc _ _ _).trans ?_
    exact congrArg (fun t => (StableAdams.SectionedFibrationClassification.Univ.CoherentMapResU.spIsoL a.n).hom ≫ t)
      (StableAdams.SectionedFibrationClassification.Univ.PinchedU.psiL_natural f.1.down)

lemma ψS_weak (n : ℕ) : SSetW.IsWeakEquivalence (ψS.{u} n) :=
  (SSetW.isWeakEquivalence_of_isIso _).comp (StableAdams.SectionedFibrationClassification.Univ.PrismWeakU.psiL_weq n)

/-- `ψ^* : T ⟶ R_{S₊} T`. -/
noncomputable def ψT (T : SSet.{u}) : T ⟶ RS.{u, u} T :=
  StableAdams.SectionedFibrationClassification.Univ.PinchedKanU.psiStarU T ≫ (StableAdams.SectionedFibrationClassification.Univ.CoherentMapResU.RSIsoU T).inv

lemma ψT_weak (T : SSet.{u}) [SSet.KanComplex T] : SSetW.IsWeakEquivalence (ψT T) :=
  (StableAdams.SectionedFibrationClassification.Univ.PinchedKanU.psiStarU_weq T).comp (SSetW.isWeakEquivalence_of_isIso _)

lemma cE_reix_ψ (T : SSet.{u}) : (cE T).reix (sxF (ψT T)) = (cY T).pre (ψC T) := by
  refine Coc.ext' (funext fun a => ?_)
  change (StableAdams.SectionedFibrationClassification.Univ.CoherentMapResU.spIsoL a.n).hom ≫
      ((StableAdams.SectionedFibrationClassification.Univ.PinchedKanU.psiStarU T).app _ a.σ).down = ψS a.n ≫ _
  rw [StableAdams.SectionedFibrationClassification.Univ.PinchedKanU.psiStarU_app]
  exact (Category.assoc _ _ _).symm

lemma sp_square (T : SSet.{u}) :
    diag.map (eReix (Sp (RS.{u, u} T)) (sxF (ψT T))) ≫ barAugE (cE T) =
      diag.map (eMap (ψC T)) ≫ barAugE (cY T) := by
  rw [barAugE_reix, barAugE_pre]
  exact congrArg barAugE (cE_reix_ψ T)

/-- **The positive-pinch evaluation is weak for Kan complexes**:
`diag b(Δ ↓ R_{S₊} T, S^•₊) ⟶ T`. -/
theorem sp_aug_weak (T : SSet.{u}) [SSet.KanComplex T] :
    SSetW.IsWeakEquivalence (barAugE (cE T)) := by
  have h1 : SSetW.IsWeakEquivalence
      (diag.map (eReix (Sp (RS.{u, u} T)) (sxF (ψT T))) ≫ barAugE (cE T)) := by
    rw [sp_square]
    exact (eMap_weak _ fun a => ψS_weak a.n).comp (dl_aug_weak T)
  have hr := eReix_weak (Sp (RS.{u, u} T)) (sxF (ψT T)) ((sx_weak_iff _).2 (ψT_weak T))
    fun a => FlaggedNecklaceCategory.spU_wcontr a.n
  exact SSetW.IsWeakEquivalence.of_comp_right hr h1

end StableAdams.GammaSpaceHomotopyTheory.GadgetBarConstruction
