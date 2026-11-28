module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.Comparison
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JClassCoherentNerve
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ExtensionIndependence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The strict comparison `κ_S : K_W ⟶ N_hc S(C, W)`

* `isoFun e : 𝒥 ⥤ C`: the functor out of the free-living isomorphism `𝒥` (codiscrete on two
  objects) attached to an isomorphism `e` (generic);
* `sS = σ_C ≫ N_hc ℓ : N C ⟶ N_hc S` and `sS ≫ N_hc q = u_S` (`sS_unit`);
* `wIso w : ℓ_0⟨w⟩` as an isomorphism of the ordinary category `S_0` of `S(C, W)`;
* `jS w = N(isoFun (wIso w)) ≫ (N C ⟶ N_hc C)` and `ΔJ ≫ jS w = wE w ≫ sS` (`jS_ΔJ`);
* **`kappaS`**, `kappaS_kIn`, `kappaS_jIn`: the strict comparison, with no replacement `Q`;
* **`extS_kappaS_unit`**: the adjunct of `κ_S ≫ N_hc q` is `ext κ_S ⋙ q` (exact);
* **`kappaS_weak_iff`**: (c) holds iff the strict adjunct `𝔖K_W ⥤ S(C, W)` of `κ_S` is
  homwise weak; **`stdLocUniversality_of_kappaS_weak`**.

Nothing here uses the hammock or full-localization universal property.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MorphismProperty SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
  StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ
  StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.InnerAnodyneReplacement StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
  StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.CohSrc StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC

/-! ### Functors out of the free-living isomorphism (generic) -/

section IsoFun

variable {C : Type*} [Category C] {a b : C} (e : a ≅ b)

/-- Objects of the functor of an isomorphism. -/
def isoO (a b : C) (i : Fin 2) : C :=
  match i with
  | 0 => a
  | 1 => b

/-- Arrows of the functor of an isomorphism. -/
def isoM (i j : Fin 2) : isoO a b i ⟶ isoO a b j :=
  match i, j with
  | 0, 0 => 𝟙 a
  | 0, 1 => e.hom
  | 1, 0 => e.inv
  | 1, 1 => 𝟙 b

lemma isoM_self (i : Fin 2) : isoM e i i = 𝟙 _ := by
  fin_cases i <;> rfl

lemma isoM_comp (i j k : Fin 2) : isoM e i j ≫ isoM e j k = isoM e i k := by
  fin_cases i <;> fin_cases j <;> fin_cases k <;> dsimp [isoM, isoO] <;> simp

/-- **The functor `𝒥 ⥤ C` of an isomorphism `e : a ≅ b`**: `0 ↦ a`, `1 ↦ b`, `0 → 1 ↦ e`. -/
def isoFun : 𝒥.{u} ⥤ C where
  obj i := isoO a b i.as.down
  map {i j} _ := isoM e i.as.down j.as.down
  map_id i := isoM_self e _
  map_comp {i j k} _ _ := (isoM_comp e _ _ _).symm

/-- The nerve of a functor out of `𝒥`, `J ⟶ N D`. -/
def jNerve {D : Type u} [Category.{u} D] (F : 𝒥.{u} ⥤ D) : J.{u} ⟶ CategoryTheory.nerve D where
  app _ := TypeCat.ofHom fun x => (F.mapComposableArrows _).obj x
  naturality _ _ _ := rfl

/-- The arrow `0 → 1` of `𝒥`. -/
def j01 : (Codiscrete.mk (ULift.up (0 : Fin 2)) : 𝒥.{u}) ⟶ Codiscrete.mk (ULift.up 1) := ⟨⟩

lemma jNerve_ΔJ {D : Type u} [Category.{u} D] (F : 𝒥.{u} ⥤ D) :
    (jNerve F).app _ (SSet.yonedaEquiv ΔJ.{u}) = ComposableArrows.mk₁ (F.map j01) := by
  refine ComposableArrows.ext₁ rfl rfl ?_
  show _ = 𝟙 _ ≫ F.map j01 ≫ 𝟙 _
  rw [Category.id_comp, Category.comp_id]
  rfl

end IsoFun

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

/-! ### The strict source map and the strict inverses -/

/-- **`s_S = σ_C ≫ N_hc ℓ : N C ⟶ N_hc S(C, W)`** (no replacement). -/
def sS : nerve X ⟶ SimplicialNerve (SC X W) := sigma X ≫ nhcMap (lFun (markR X W))

theorem sS_unit : sS X W ≫ nhcMap (unit (SC X W)) = uS X W := by
  rw [sS, uS, Category.assoc, ← nhcMap_comp]

variable {X W}

/-- The objects of `S(C, W)` at the ends of a marked simplex. -/
abbrev wa (w : WIdx X W) : SC X W := toS (markR X W) (show RC X from (w.1 : ComposableArrows X 1).left)
abbrev wb (w : WIdx X W) : SC X W := toS (markR X W) (show RC X from (w.1 : ComposableArrows X 1).right)

/-- **`ℓ_0⟨w⟩` as an isomorphism of the ordinary category `S_0`.** -/
def wIso (w : WIdx X W) : wa w ≅ wb w :=
  haveI hI := StandardLocalizationComparison.StdLocEq.lv_isIso (X := X) (W := W) (w := (w.1 : ComposableArrows X 1).hom)
    (hw := ⟨w.2⟩)
  { hom := StandardLocalizationComparison.StdLocEq.lv (W := W) (w.1 : ComposableArrows X 1).hom
    inv := @inv ((markR X W).U 0).Localization _ _ _
      (StandardLocalizationComparison.StdLocEq.lv (W := W) (w.1 : ComposableArrows X 1).hom) hI
    hom_inv_id := @IsIso.hom_inv_id _ _ _ _ _ hI
    inv_hom_id := @IsIso.inv_hom_id _ _ _ _ _ hI }

/-- **The strict extension over `J`** at a marked simplex. -/
def jS (w : WIdx X W) : J.{u} ⟶ SimplicialNerve (SC X W) :=
  jNerve (isoFun (wIso w) : 𝒥.{u} ⥤ SC X W) ≫ MappingComplexComponents.nerveToCoherent (SC X W)

lemma homEquiv'_SC {a b : SC X W} (f : a ⟶ b) :
    SimplicialCategory.homEquiv' a b f = f := by
  change (Lop (markR X W) (SimplexCategory.const ⦋0⦌ ⦋0⦌ 0)).map f = f
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ (0 : Fin 1) = 𝟙 _ from SimplexCategory.const_eq_id]
  exact Lop_id_map _ 0 f

lemma sS_vertex (w : WIdx X W) :
    ((((sS X W).app (op ⦋1⦌) (ComposableArrows.mk₁ (w.1 : ComposableArrows X 1).hom)).map
      StandardLocalizationComparison.CohNerve.t0 StandardLocalizationComparison.CohNerve.t1).app (op ⦋0⦌)) StandardLocalizationComparison.CohNerve.p01 =
        StandardLocalizationComparison.StdLocEq.lv (W := W) (w.1 : ComposableArrows X 1).hom := rfl

lemma jS_ΔJ (w : WIdx X W) : ΔJ ≫ jS w = wE w ≫ sS X W := by
  apply SSet.yonedaEquiv.injective
  rw [SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, jS, comp_app, ConcreteCategory.comp_apply,
    jNerve_ΔJ]
  have hw : SSet.yonedaEquiv (wE w) = ComposableArrows.mk₁ (w.1 : ComposableArrows X 1).hom := by
    simp only [wE, Equiv.apply_symm_apply]
    exact (ComposableArrows.mk₁_hom _).symm
  rw [hw]
  refine StandardLocalizationComparison.CohNerve.nhc1_ext _ _ ?_ StandardLocalizationComparison.CohNerve.p01 (heq_of_eq ?_)
  · funext i
    obtain ⟨⟨i, hi⟩⟩ := i
    match i, hi with
    | 0, _ => rfl
    | 1, _ => rfl
  · refine (StandardLocalizationComparison.CohNerve.nTC_vertex _).trans ?_
    rw [sS_vertex]
    exact homEquiv'_SC (X := X) (W := W) _

variable (X W)

/-- **`κ_S : K_W ⟶ N_hc S(C, W)`**, the strict comparison. -/
def kappaS : KW X W ⟶ SimplicialNerve (SC X W) :=
  descKW (sS X W) (fun w => jS w) (fun w => (jS_ΔJ w).symm)

theorem kappaS_kIn : kIn X W ≫ kappaS X W = sS X W := kIn_descKW _ _ _

variable {X W} in
theorem kappaS_jIn (w : WIdx X W) : jIn w ≫ kappaS X W = jS w := jIn_descKW _ _ _ w

/-- `κ_S ≫ N_hc q` extends `u_S`. -/
theorem kappaS_unit_kIn : kIn X W ≫ kappaS X W ≫ nhcMap (unit (SC X W)) = uS X W := by
  rw [← Category.assoc, kappaS_kIn, sS_unit]

/-- **The adjunct of `κ_S ≫ N_hc q` is the strict adjunct followed by `q`.** -/
theorem extS_kappaS_unit :
    AdjunctDwyerKanEquivalence.extS (kappaS X W ≫ nhcMap (unit (SC X W))) =
      (AdjunctDwyerKanEquivalence.extS (kappaS X W)).comp SSet.{u} (unit (SC X W)) := by
  apply eqS_of_eta
  rw [AdjunctDwyerKanEquivalence.eta_hcF_extS]
  change _ = eta (KW X W) ≫ nhcMap ((AdjunctDwyerKanEquivalence.extS (kappaS X W)).comp SSet.{u} (unit (SC X W)))
  rw [nhcMap_comp]
  exact (congrArg (fun t => t ≫ nhcMap (unit (SC X W)))
    (AdjunctDwyerKanEquivalence.eta_hcF_extS (kappaS X W))).symm

/-- **(c0): (c) iff the strict adjunct `𝔖K_W ⥤ S(C, W)` of `κ_S` is homwise weak.** -/
theorem kappaS_weak_iff :
    (∀ a b : RigS (KW X W),
        SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaS X W)).map a b)) ↔
      ∀ a b : RigS (KW X W), SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaW X W)).map a b) := by
  rw [← ext_weak_iff_kappaW_weak (kappaS_unit_kIn X W), extS_kappaS_unit]
  refine forall_congr' fun a => forall_congr' fun b => ?_
  change _ ↔ SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaS X W)).map a b ≫
    (unit (SC X W)).map _ _)
  exact ⟨fun h => h.comp (unit_weak _ _), fun h => SSetW.IsWeakEquivalence.of_comp_left
    (unit_weak _ _) h⟩

/-- **`StdLocUniversality` from the strict statement.** -/
theorem stdLocUniversality_of_kappaS_weak
    (hc : ∀ a b : RigS (KW X W),
      SSetW.IsWeakEquivalence ((AdjunctDwyerKanEquivalence.extS (kappaS X W)).map a b)) :
    HammockUniversalProperty.StdLocUniversality X W :=
  stdLocUniversality_of_kappaW_weak X W ((kappaS_weak_iff X W).1 hc)

end StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
