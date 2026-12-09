module

public import StableAdams.AlgebraicTopology.SimplicialCategory.PathObjectCategory
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorToTypes
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.TrivialPathFactorization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Categorical equivalences: composition, two-out-of-three, trivial fibrations

Through the core test (`categorical_equivalence_functor_core_test`: for maps of
quasicategories, `T2` — an inverse up to `J`-homotopies — is equivalent to `T3` — every core
restriction `𝓕(Y, D) ⟶ 𝓕(X, D)` is a Kan–Quillen weak equivalence):

* `cr_comp`: core restriction is contravariantly functorial;
* `t3_comp`, `t3_of_comp_left`, `t3_of_comp_right`, `t3_id`: `T3` is closed under composition and
  satisfies two-out-of-three;
* `t2_of_rlp_mono`: a map of quasicategories lifting against every monomorphism has `T2`
  (section `σ`, `σ p = 1`, `p σ ≃ 1` over `p`);
* `hcMap_pS_pQ`, `hcMap_pS_pA`: `N_hc(pS) ≫ N_hc(pQ) = N_hc(E)`, `N_hc(pS) ≫ N_hc(pA) = 1`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite
  MorphismProperty

universe w u₁

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.CET StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core

section CatEq

variable {X Y Z : SSet.{w}}

lemma restr_comp' (D : SSet.{w}) (f : X ⟶ Y) (g : Y ⟶ Z) :
    ProductCone.restr (X := D) (f ≫ g) = ProductCone.restr (X := D) g ≫ ProductCone.restr (X := D) f :=
  NatTrans.ext (funext fun U => ConcreteCategory.hom_ext _ _ fun Φ => by
    let Φ' : Z ⊗ stdSimplex.obj U.unop ⟶ D := Φ
    change ((f ≫ g) ▷ _) ≫ Φ' = (f ▷ _) ≫ (g ▷ _) ≫ Φ'
    rw [comp_whiskerRight, Category.assoc])

lemma cr_comp (D : SSet.{w}) [D.Quasicategory] (f : X ⟶ Y) (g : Y ⟶ Z) :
    CoreRes.cr D (f ≫ g) = CoreRes.cr D g ≫ CoreRes.cr D f := by
  change coreMap (ProductCone.restr (X := D) (f ≫ g)) = _
  rw [restr_comp']
  exact coreMap_comp _ _

lemma cr_id (D : SSet.{w}) [D.Quasicategory] : CoreRes.cr D (𝟙 X) = 𝟙 _ := by
  change coreMap (ProductCone.restr (X := D) (𝟙 X)) = _
  rw [show ProductCone.restr (X := D) (𝟙 X) = 𝟙 _ from JInv.restr_id' D]
  exact coreMap_id _

lemma t3_comp {f : X ⟶ Y} {g : Y ⟶ Z} (hf : T3 f) (hg : T3 g) : T3 (f ≫ g) := fun D _ => by
  rw [cr_comp]
  exact (hg D).comp (hf D)

lemma t3_of_comp_left {f : X ⟶ Y} {g : Y ⟶ Z} (hg : T3 g) (hfg : T3 (f ≫ g)) : T3 f := fun D _ => by
  have h := hfg D
  rw [cr_comp] at h
  exact SSetW.IsWeakEquivalence.of_comp_right (hg D) h

lemma t3_of_comp_right {f : X ⟶ Y} {g : Y ⟶ Z} (hf : T3 f) (hfg : T3 (f ≫ g)) : T3 g := fun D _ => by
  have h := hfg D
  rw [cr_comp] at h
  exact SSetW.IsWeakEquivalence.of_comp_left (hf D) h

lemma t3_id : T3 (𝟙 X) := fun D _ => by
  rw [cr_id]
  exact SSetW.isWeakEquivalence_id _

variable [X.Quasicategory] [Y.Quasicategory]

lemma t3_of_t2 {f : X ⟶ Y} (h : T2 f) : T3 f := (categorical_equivalence_functor_core_test f).2.1.1 h

lemma t2_of_t3 {f : X ⟶ Y} (h : T3 f) : T2 f := (categorical_equivalence_functor_core_test f).2.1.2 h

/-- The constant `J`-homotopy of equal maps. -/
def jRefl {K L : SSet.{w}} {a b : K ⟶ L} (h : a = b) : JHomotopy a b where
  H := fst _ _ ≫ a
  h₀ := by rw [lift_fst_assoc, Category.id_comp]
  h₁ := by rw [lift_fst_assoc, Category.id_comp, h]

omit [X.Quasicategory] [Y.Quasicategory] in
/-- **A map lifting against every monomorphism has an inverse up to `J`-homotopies (`T2`)**. -/
theorem t2_of_rlp_mono (p : X ⟶ Y) (hp : (monomorphisms SSet.{w}).rlp p) : T2 p := by
  have : HasLiftingProperty (initial.to Y) p := hp _ (monomorphisms.infer_property _)
  have sq : CommSq (initial.to X) (initial.to Y) p (𝟙 Y) := ⟨initial.hom_ext _ _⟩
  obtain ⟨H, -⟩ := PfProps.jHomotopy_lift p hp (p ≫ sq.lift) (𝟙 X)
    (by rw [Category.assoc, sq.fac_right, Category.comp_id, Category.id_comp])
  exact ⟨sq.lift, ⟨H⟩, ⟨jRefl sq.fac_right⟩⟩

end CatEq

/-! ### Coherent nerves of the path functors -/

section PathNerve

variable {A B : Type u₁} [EnrichedCategory SSet.{w} A] [EnrichedCategory SSet.{w} B]
  (E : EnrichedFunctor SSet.{w} A B)

lemma hcMap_pS_pQ :
    DiscreteHc.hcMap (pS E) ≫ DiscreteHc.hcMap (pQ E) = DiscreteHc.hcMap E := by
  ext K H
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun a b =>
    (Category.comp_id _).trans ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pS_pQ_map E _ _)))

lemma hcMap_pS_pA :
    DiscreteHc.hcMap (pS E) ≫ DiscreteHc.hcMap (pA E) = 𝟙 _ := by
  ext K H
  exact EnrichedFunctor.ext _ (fun _ => rfl) fun a b =>
    (Category.comp_id _).trans ((Category.assoc _ _ _).trans (Category.comp_id _))

end PathNerve

end StableAdams.GammaSpaceHomotopyTheory.PathObjectSimplicialCategory
