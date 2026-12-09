module

public import StableAdams.AlgebraicTopology.SimplicialNerve.ComponentCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.SingularRealizationReplacement
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Adjunction
public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FunctorCoreTest
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.FullyFaithfulEssSurj
import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.RightMappingSpace
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The derived rigidification unit and its recognition reduction

For `E : SSet.{u}`, `RigS E = ForgetEnrichment SSet (𝔖 E)` is `𝔖 E` read as a Mathlib simplicial
category, `T_E = Q (𝔖 E)` (`SimplicialIndexBarEvaluation.SCatQ.QCat`, homwise singular–realization replacement) and the
**derived unit** is

  `uE E = η_E ≫ N_hc(q_{𝔖 E}) : E ⟶ N_hc (Q 𝔖 E)`,

with `η_E = RigidificationAdjunction.eta E` the adjunction unit and `q = SimplicialIndexBarEvaluation.SCatQ.unit` (`N_hc = CoherentNerveDwyerKanRecognition.hcF`).

* `uE_vertex`: on vertices `uE` is the coherent vertex of the same vertex, and it is bijective on
  vertices (`uE_bijective_vertices`);
* `uE_essSurj`: `h₂(uE)` is essentially surjective (in fact surjective on objects);
* **`uE_t2_of_mapR`**: if `uE` is a weak equivalence on every actual right mapping space
  `Map^R_E(x, y) → Map^R_{N_hc T_E}(uE x, uE y)` (`OrdJoin.mapR`), then `uE` is a categorical
  equivalence (`CET.T2`), with all the consequences of `CoherentNerveDwyerKanRecognition.qcat_ff_es_categorical_equivalence`;
* `uE_t2_iff_mapR`: and conversely (through the right mapping space form
  `JInverseRightMappingSpace`), so the L3b goal is *equivalent* to the mapping-space weakness.
-/

open CategoryTheory Simplicial Opposite SimplicialCategory MonoidalCategory SSet

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.SimplicialIndexBarEvaluation.SCatQ

/-- Mathlib simplicial-category structure on `ForgetEnrichment`. -/
instance simplicialFE {A : Type u} [EnrichedCategory SSet.{u} A] :
    SimplicialCategory (ForgetEnrichment SSet.{u} A) :=
  inferInstanceAs (EnrichedOrdinaryCategory SSet.{u} (ForgetEnrichment SSet.{u} A))

/-- `𝔖 E` as a Mathlib simplicial category. -/
abbrev RigS (E : SSet.{u}) : Type u := ForgetEnrichment SSet.{u} (Rig E)

/-- **`T_E = Q 𝔖 E`**, the homwise Kan replacement of the rigidification. -/
abbrev TE (E : SSet.{u}) : Type u := QCat (RigS E)

/-- **The derived unit `uE = η_E ≫ N_hc(q_{𝔖E}) : E ⟶ N_hc(Q 𝔖 E)`.** -/
def uE (E : SSet.{u}) : E ⟶ SimplicialNerve (TE E) :=
  eta E ≫ CoherentNerveDwyerKanRecognition.hcF (unit (RigS E))

instance quasicategory_TE (E : SSet.{u}) : (SimplicialNerve (TE E)).Quasicategory :=
  CoherentNerveDwyerKanRecognition.nerve_quasicategory (C := TE E)

lemma uE_app {n : ℕ} (E : SSet.{u}) (σ : E _⦋n⦌) :
    (uE E).app (op ⦋n⦌) σ = (iota σ).comp SSet.{u} (unit (RigS E)) := rfl

/-- `𝔖 g` read on the Mathlib simplicial categories. -/
def rigS {E E' : SSet.{u}} (g : E ⟶ E') : EnrichedFunctor SSet.{u} (RigS E) (RigS E') where
  obj X := ForgetEnrichment.of _ ((rigMap g).obj (ForgetEnrichment.to _ X))
  map X Y := (rigMap g).map (ForgetEnrichment.to _ X) (ForgetEnrichment.to _ Y)
  map_id _ := (rigMap g).map_id _
  map_comp _ _ _ := (rigMap g).map_comp _ _ _

/-- The object of `T_E` of a vertex of `E`. -/
abbrev ob (E : SSet.{u}) (x : E _⦋0⦌) : TE E := toQ (ForgetEnrichment.of SSet.{u} (Rig.mk x))

/-- **On vertices, `uE` is the coherent vertex of the same vertex.** -/
theorem uE_vertex (E : SSet.{u}) (x : E _⦋0⦌) :
    (uE E).app (op ⦋0⦌) x = StandardLocalizationComparison.CohNerve.vt (ob E x) := by
  refine StandardLocalizationComparison.CohNerve.nhc0_ext _ _ (funext fun t => ?_)
  obtain ⟨⟨t⟩⟩ := t
  obtain rfl : t = (0 : Fin 1) := Subsingleton.elim _ _
  change toQ (ForgetEnrichment.of SSet.{u} (Rig.mk (vtx E x _))) = _
  rw [vtx_zero]
  rfl

lemma vo_uE (E : SSet.{u}) (x : E _⦋0⦌) :
    CoherentMapRes.vo (O := TE E) ((uE E).app (op ⦋0⦌) x) = ob E x := by
  rw [uE_vertex]; rfl

/-- **`uE` is bijective on vertices.** -/
theorem uE_bijective_vertices (E : SSet.{u}) : Function.Bijective ((uE E).app (op ⦋0⦌)) := by
  refine ⟨fun x y h => ?_, fun z => ?_⟩
  · have := congrArg (CoherentMapRes.vo (O := TE E)) h
    rw [vo_uE, vo_uE] at this
    exact congrArg Rig.as this
  · refine ⟨(ForgetEnrichment.to SSet.{u} (ofQ (CoherentMapRes.vo (O := TE E) z))).as, ?_⟩
    rw [uE_vertex]
    exact CoherentNerveDwyerKanRecognition.vt_vo z

/-- **`h₂(uE)` is essentially surjective** (indeed surjective on objects). -/
theorem uE_essSurj (E : SSet.{u}) (y : (SimplicialNerve (TE E)) _⦋0⦌) :
    ∃ x : E _⦋0⦌, Nonempty ((Truncated.HomotopyCategory₂.mk ((uE E).app _ x) :
      QCat.h2 (SimplicialNerve (TE E))) ≅ Truncated.HomotopyCategory₂.mk y) := by
  obtain ⟨x, hx⟩ := (uE_bijective_vertices E).2 y
  exact ⟨x, ⟨eqToIso (congrArg (fun z => (Truncated.HomotopyCategory₂.mk z :
    QCat.h2 (SimplicialNerve (TE E)))) hx)⟩⟩

section Recognition

open StableAdams.SectionedFibrationClassification.JInv StableAdams.SectionedFibrationClassification.FunComplex

/-- **Recognition reduction for L3b.** For a quasicategory `E`, if the derived unit is a
Kan–Quillen weak equivalence on every actual right mapping space, it is a categorical equivalence,
with the full functor-category consequences. -/
theorem uE_catEquiv_of_mapR (E : SSet.{u}) [E.Quasicategory]
    (hW : ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (OrdJoin.mapR (uE E) x y)) :
    (∃ (g : SimplicialNerve (TE E) ⟶ E) (A : StableAdams.SectionedFibrationClassification.QCat.JHomotopy (g ≫ uE E) (𝟙 _)) (B : StableAdams.SectionedFibrationClassification.QCat.JHomotopy (uE E ≫ g) (𝟙 E)),
      ∀ (D : SSet.{u}) [D.Quasicategory],
        (StableAdams.SectionedFibrationClassification.QCat.Fun (SimplicialNerve (TE E)) D).Quasicategory ∧ (StableAdams.SectionedFibrationClassification.QCat.Fun E D).Quasicategory ∧
        Nonempty (StableAdams.SectionedFibrationClassification.QCat.JHomotopy (pre D (uE E) ≫ pre D g) (𝟙 (StableAdams.SectionedFibrationClassification.QCat.Fun (SimplicialNerve (TE E)) D))) ∧
        Nonempty (StableAdams.SectionedFibrationClassification.QCat.JHomotopy (pre D g ≫ pre D (uE E)) (𝟙 (StableAdams.SectionedFibrationClassification.QCat.Fun E D))) ∧
        ∀ {D' : SSet.{u}} (φ : D ⟶ D'),
          (post φ (SimplicialNerve (TE E)) ▷ StableAdams.SectionedFibrationClassification.QCat.J.{u}) ≫ StableAdams.SectionedFibrationClassification.JInv.tr D' A.H = StableAdams.SectionedFibrationClassification.JInv.tr D A.H ≫ post φ _ ∧
          (post φ E ▷ StableAdams.SectionedFibrationClassification.QCat.J.{u}) ≫ StableAdams.SectionedFibrationClassification.JInv.tr D' B.H = StableAdams.SectionedFibrationClassification.JInv.tr D B.H ≫ post φ E) ∧
    StableAdams.SectionedFibrationClassification.JInv.IsCatEquivJ (uE E) ∧ CET.T1 (uE E) ∧ CET.T2 (uE E) ∧ CET.T3 (uE E) ∧ CET.T4 (uE E) :=
  CoherentNerveDwyerKanRecognition.qcat_ff_es_categorical_equivalence (uE E) hW (uE_essSurj E)

/-- **L3b reduced to mapping spaces**: `uE` is `CET.T2` as soon as it is weak on all actual right
mapping spaces. -/
theorem uE_t2_of_mapR (E : SSet.{u}) [E.Quasicategory]
    (hW : ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (OrdJoin.mapR (uE E) x y)) : CET.T2 (uE E) :=
  (uE_catEquiv_of_mapR E hW).2.2.2.1

/-- **L3b is equivalent to mapping-space weakness**: the derived unit of a quasicategory is a
categorical equivalence iff it is weak on every actual right mapping space. -/
theorem uE_t2_iff_mapR (E : SSet.{u}) [E.Quasicategory] :
    CET.T2 (uE E) ↔ ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (OrdJoin.mapR (uE E) x y) := by
  refine ⟨fun ⟨g, ⟨A₁⟩, ⟨A₂⟩⟩ x y => JInverseRightMappingSpace.mapR_weak_of_jInverse (uE E) g A₁ A₂ x y,
    uE_t2_of_mapR E⟩

/-- The same in the coherent right-mapping-space convention (`CoherentMapRes.rmapPost`). -/
theorem uE_t2_iff_rmapPost (E : SSet.{u}) [E.Quasicategory] :
    CET.T2 (uE E) ↔ ∀ x y : E _⦋0⦌, SSetW.IsWeakEquivalence (CoherentMapRes.rmapPost (uE E) x y) := by
  rw [uE_t2_iff_mapR]
  refine forall₂_congr fun x y => ?_
  have e := JInverseRightMappingSpace.mapR_rIso (uE E) x y
  constructor
  · intro h
    have h2 : SSetW.IsWeakEquivalence ((RPinch.rIso y x).hom ≫ CoherentMapRes.rmapPost (uE E) x y) := by
      rw [← e]; exact h.comp (SSetW.isWeakEquivalence_of_isIso _)
    exact SSetW.IsWeakEquivalence.of_comp_right (SSetW.isWeakEquivalence_of_isIso _) h2
  · intro h
    have h2 : SSetW.IsWeakEquivalence (OrdJoin.mapR (uE E) x y ≫ (RPinch.rIso _ _).hom) := by
      rw [e]; exact (SSetW.isWeakEquivalence_of_isIso _).comp h
    exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso _) h2

end Recognition

end StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification
