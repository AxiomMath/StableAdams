module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.DerivedUnit
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.AdjunctOfEquivalence
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.Functor.PointwiseEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `J`-classes of maps, and strict functors out of the rigidification

For a simplicial set `K` and a quasicategory `D`:

* `i01 K i : K ⟶ K ⊗ Δ[1]` are the two end inclusions, `ex x` the edge `{x} × Δ[1]`;
* **`jClass_toV_eq_iff`**: two maps `a b : K ⟶ D` have the same class in `[K, D]_J` iff there is
  `α : K ⊗ Δ[1] ⟶ D` with `i01 K 0 ≫ α = a`, `i01 K 1 ≫ α = b` and every `α(ex x)` an equivalence
  edge of `D`.

For a simplicial category `T` (objects and homs in `Type u`):

* **`eqS_of_eta`**: a strict functor `G : 𝔖K ⥤ T` is determined by the map
  `η ≫ N_hc G : K ⟶ N_hc T`;
* `eta_hcF_rigS`: for `g : K ⟶ K'` and a strict functor `H : 𝔖K' ⥤ T`,
  `η ≫ N_hc(𝔖g ⋙ H) = g ≫ η ≫ N_hc H`.
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
  StableAdams.SectionedFibrationClassification.FunComplex StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.AdjunctDwyerKanEquivalence

section Edge

variable (K : SSet.{u})

/-- The end inclusions `K ⟶ K ⊗ Δ[1]`, at `0` (`i = 0`) and at `1` (`i = 1`). -/
def i01 (i : Fin 2) : K ⟶ K ⊗ Δ[1] := lift (𝟙 K) (RelNerve.toPt K ≫ SSet.stdSimplex.δ (1 - i))

variable {K}

/-- The edge `{x} × Δ[1]` of `K ⊗ Δ[1]`. -/
def ex (x : K _⦋0⦌) : (K ⊗ Δ[1] : SSet.{u}) _⦋1⦌ :=
  SSet.yonedaEquiv (lift (RelNerve.toPt _ ≫ SSet.yonedaEquiv.symm x) (𝟙 (Δ[1] : SSet.{u})))

lemma evalAt_ex {D : SSet.{u}} (α : (Fun K D) _⦋1⦌) (x : K _⦋0⦌) :
    (PW.evalAt x).app _ α = (show K ⊗ Δ[1] ⟶ D from α).app _ (ex x) :=
  SSet.yonedaEquiv_comp _ (show K ⊗ Δ[1] ⟶ D from α)

lemma whisker_δ_eq (i : Fin 2) :
    (K ◁ SSet.stdSimplex.map (SimplexCategory.δ (1 - i))) = fst K Δ[0] ≫ i01 K i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [i01]
  · simp only [whiskerLeft_snd, i01, Category.assoc, lift_snd]
    rw [← Category.assoc]
    congr 1
    exact ProductCone.toPt_ext _ _

variable {D : SSet.{u}} [D.Quasicategory]

/-- **Same class iff joined by a pointwise-equivalence `Δ[1]`-family.** -/
theorem jClass_toV_eq_iff (a b : K ⟶ D) :
    jClass K D (toV a) = jClass K D (toV b) ↔
      ∃ α : K ⊗ Δ[1] ⟶ D, i01 K 0 ≫ α = a ∧ i01 K 1 ≫ α = b ∧
        ∀ x : K _⦋0⦌, IsEquivEdge (SSet.Edge.mk' (α.app _ (ex x))) := by
  rw [jClass_eq_iff_eqRel]
  constructor
  · rintro ⟨e, he⟩
    let α : K ⊗ Δ[1] ⟶ D := e.edge
    have hs : (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ α = fst K Δ[0] ≫ a := e.src_eq
    have ht : (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ α = fst K Δ[0] ≫ b := e.tgt_eq
    refine ⟨α, ?_, ?_, fun x => ?_⟩
    · have h := congrArg (fun g => lift (𝟙 K) (RelNerve.toPt K) ≫ g) hs
      rw [show (1 : Fin 2) = 1 - 0 from rfl, whisker_δ_eq] at h
      simpa using h
    · have h := congrArg (fun g => lift (𝟙 K) (RelNerve.toPt K) ≫ g) ht
      rw [show (0 : Fin 2) = 1 - 1 from rfl, whisker_δ_eq] at h
      simpa using h
    · have h1 : IsEquivEdge (SSet.Edge.mk' e.edge) := (isEquivEdge_congr e (SSet.Edge.mk' e.edge) rfl).1 he
      have h2 := (PW.isEquivEdge_fun_iff e.edge).1 h1 x
      rwa [evalAt_ex] at h2
  · rintro ⟨α, h0, h1, hx⟩
    have s0 : (Fun K D).δ 1 (show (Fun K D) _⦋1⦌ from α) = toV a := by
      change (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 1)) ≫ α = fst K Δ[0] ≫ a
      rw [show (1 : Fin 2) = 1 - 0 from rfl, whisker_δ_eq, Category.assoc, h0]
    have s1 : (Fun K D).δ 0 (show (Fun K D) _⦋1⦌ from α) = toV b := by
      change (K ◁ SSet.stdSimplex.map (SimplexCategory.δ 0)) ≫ α = fst K Δ[0] ≫ b
      rw [show (0 : Fin 2) = 1 - 1 from rfl, whisker_δ_eq, Category.assoc, h1]
    refine ⟨SSet.Edge.mk (show (Fun K D) _⦋1⦌ from α) s0 s1, ?_⟩
    refine (isEquivEdge_congr (SSet.Edge.mk' (show (Fun K D) _⦋1⦌ from α)) (SSet.Edge.mk _ s0 s1) rfl).1 ?_
    refine (PW.isEquivEdge_fun_iff _).2 fun x => ?_
    rw [evalAt_ex]
    exact hx x

end Edge

section Rig

variable {K : SSet.{u}} {T : Type u} [Category.{u} T] [SimplicialCategory T]

/-- Strict functors out of `RigS K` are determined by `η ≫ N_hc G`. -/
theorem eqS_of_eta {G G' : EnrichedFunctor SSet.{u} (RigS K) T}
    (h : eta K ≫ CoherentNerveDwyerKanRecognition.hcF G = eta K ≫ CoherentNerveDwyerKanRecognition.hcF G') : G = G' := by
  have e1 : G = extS (eta K ≫ CoherentNerveDwyerKanRecognition.hcF G) := by
    have := eq_of_eta_comp (K := K) (A := ForgetEnrichment SSet.{u} T)
      (G := ⟨fun X => ForgetEnrichment.of _ (G.obj (ForgetEnrichment.of _ X)),
        fun X Y => G.map (ForgetEnrichment.of _ X) (ForgetEnrichment.of _ Y), fun _ => G.map_id _,
        fun _ _ _ => G.map_comp _ _ _⟩)
      (G' := ext (eta K ≫ CoherentNerveDwyerKanRecognition.hcF G)) (eta_comp_hcMap_ext _).symm
    cases G
    exact congrArg (fun F : EnrichedFunctor SSet.{u} (Rig K) (ForgetEnrichment SSet.{u} T) =>
      (⟨fun X => ForgetEnrichment.to _ (F.obj (ForgetEnrichment.to _ X)),
        fun X Y => F.map (ForgetEnrichment.to _ X) (ForgetEnrichment.to _ Y), fun _ => F.map_id _,
        fun _ _ _ => F.map_comp _ _ _⟩ : EnrichedFunctor SSet.{u} (RigS K) T)) this
  have e2 : G' = extS (eta K ≫ CoherentNerveDwyerKanRecognition.hcF G') := by
    have := eq_of_eta_comp (K := K) (A := ForgetEnrichment SSet.{u} T)
      (G := ⟨fun X => ForgetEnrichment.of _ (G'.obj (ForgetEnrichment.of _ X)),
        fun X Y => G'.map (ForgetEnrichment.of _ X) (ForgetEnrichment.of _ Y), fun _ => G'.map_id _,
        fun _ _ _ => G'.map_comp _ _ _⟩)
      (G' := ext (eta K ≫ CoherentNerveDwyerKanRecognition.hcF G')) (eta_comp_hcMap_ext _).symm
    cases G'
    exact congrArg (fun F : EnrichedFunctor SSet.{u} (Rig K) (ForgetEnrichment SSet.{u} T) =>
      (⟨fun X => ForgetEnrichment.to _ (F.obj (ForgetEnrichment.to _ X)),
        fun X Y => F.map (ForgetEnrichment.to _ X) (ForgetEnrichment.to _ Y), fun _ => F.map_id _,
        fun _ _ _ => F.map_comp _ _ _⟩ : EnrichedFunctor SSet.{u} (RigS K) T)) this
  rw [e1, e2, h]

lemma eta_hcF_rigS {K' : SSet.{u}} (g : K ⟶ K') (H : EnrichedFunctor SSet.{u} (RigS K') T) :
    eta K ≫ CoherentNerveDwyerKanRecognition.hcF ((rigS g).comp SSet.{u} H) = g ≫ eta K' ≫ CoherentNerveDwyerKanRecognition.hcF H := by
  change eta K ≫ DiscreteHc.hcMap ((rigS g).comp SSet.{u} H) = g ≫ (eta K' ≫ DiscreteHc.hcMap H)
  rw [← Category.assoc, ← eta_natural]
  rfl

variable [∀ a b : T, KanComplex (sHom a b : SSet.{u})]

end Rig

end StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
