module

public import StableAdams.AlgebraicTopology.Quasicategory.CategoricalEquivalence.JClassCoherentNerve
public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Basic
public import StableAdams.AlgebraicTopology.Quasicategory.Functor.PointwiseEquivalence
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.BaseChange
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.Quasicategory.Core.KanComplex
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectOpposite
import StableAdams.AlgebraicTopology.Quasicategory.Equivalence.ArrowObjectEvaluation
import StableAdams.AlgebraicTopology.Quasicategory.MappingSpace.StdSimplex
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# J-classes through `EqArr`, and two-ended extension over `J`

Generic, for a quasicategory `D`:

* `aP_eval`, `aP_pre`, `aP_unP`: the path family `aP α : K ⟶ D^{Δ[1]}` of `α : K ⊗ Δ[1] ⟶ D`, its
  ends and naturality, and its inverse `unP`;
* **`jClass_eq_iff_path`**: `[a] = [b]` in `[K, D]_J` iff there is `P : K ⟶ EqArr(D)` with
  `e₀ P = a` and `e₁ P = b`;
* `isEquivEdge_J`, `J_mem_core`: every edge of `J` is an equivalence, so maps `J ⟶ D` land in the
  core; `ΔJ_anodyne`: `Δ[1] ↪ J` is an anodyne extension;
* **`eqArr_of_agree`**: two maps `f₀ f₁ : J ⟶ D` which agree on `Δ[1]` are joined by
  `P : J ⟶ EqArr(D)` which is constant on `Δ[1]` (homotopy rel `Δ[1]` in the Kan core).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory
  MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.MarkedFun StableAdams.SectionedFibrationClassification.CTest
  StableAdams.SectionedFibrationClassification.FunComplex StableAdams.SectionedFibrationClassification.Core StableAdams.SectionedFibrationClassification.PW

section Path

variable {K D : SSet.{u}}

lemma i01_eq_vertexSection (i : Fin 2) (U : SimplexCategoryᵒᵖ) (x : K.obj U) :
    vertexSection i U.unop ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm x) ≫
        (β_ (Δ[1] : SSet.{u}) K).hom = SSet.yonedaEquiv.symm x ≫ i01 K i := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [vertexSection, i01]
  · simp only [vertexSection, i01, Category.assoc]
    simp
    apply FFB.ext_vertices
    intro v
    apply FFB.vertex_ext
    fin_cases i <;> rfl

/-- **The ends of the path family.** -/
lemma aP_eval (α : K ⊗ Δ[1] ⟶ D) (i : Fin 2) : aP α ≫ eval D i = i01 K i ≫ α := by
  ext U x
  change SSet.yonedaEquiv (vertexSection i U.unop ≫ ((Δ[1] : SSet.{u}) ◁ SSet.yonedaEquiv.symm x) ≫
      (β_ (Δ[1] : SSet.{u}) K).hom ≫ α) = α.app U ((i01 K i).app U x)
  rw [← Category.assoc, ← Category.assoc, Category.assoc (vertexSection i U.unop),
    i01_eq_vertexSection, SSet.yonedaEquiv_comp, SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]

/-- Naturality of the path family. -/
lemma aP_pre {K' : SSet.{u}} (g : K' ⟶ K) (α : K ⊗ Δ[1] ⟶ D) :
    g ≫ aP α = aP ((g ▷ (Δ[1] : SSet.{u})) ≫ α) := by
  unfold aP
  rw [curryM_comp, ← Category.assoc, BraidedCategory.braiding_naturality_right]
  rfl

/-- The family of a map into the path object. -/
def unP (p : K ⟶ pathObj D) : K ⊗ Δ[1] ⟶ D := (β_ K (Δ[1] : SSet.{u})).hom ≫ uncurryM p

lemma aP_unP (p : K ⟶ pathObj D) : aP (unP p) = p := by
  unfold aP unP
  rw [← Category.assoc, SymmetricCategory.symmetry, Category.id_comp, curry_uncurry]

lemma evalAt_ex' (α : K ⊗ Δ[1] ⟶ D) (x : K _⦋0⦌) :
    (evalAt x).app _ (show (Fun K D) _⦋1⦌ from α) = α.app _ (ex x) := evalAt_ex _ x

variable [D.Quasicategory]

/-- **Same class iff joined by a family of equivalence arrows.** -/
theorem jClass_eq_iff_path (a b : K ⟶ D) :
    jClass K D (toV a) = jClass K D (toV b) ↔
      ∃ P : K ⟶ (EqArr (X := D) : SSet.{u}), P ≫ eqArrEval 0 = a ∧ P ≫ eqArrEval 1 = b := by
  rw [jClass_toV_eq_iff]
  constructor
  · rintro ⟨α, h0, h1, hx⟩
    have h : ∀ v : K _⦋0⦌, IsEquivEdge (SSet.Edge.mk' ((evalAt v).app _ α)) := by
      intro v; rw [evalAt_ex']; exact hx v
    refine ⟨aQ α h, ?_, ?_⟩
    · change aP α ≫ eval D 0 = a; rw [aP_eval, h0]
    · change aP α ≫ eval D 1 = b; rw [aP_eval, h1]
  · rintro ⟨P, h0, h1⟩
    refine ⟨unP (P ≫ (EqArr (X := D)).ι), ?_, ?_, fun v => ?_⟩
    · rw [← aP_eval, aP_unP]; exact h0
    · rw [← aP_eval, aP_unP]; exact h1
    · rw [← evalAt_ex', ← vertex_aP, aP_unP]
      exact EqArrPow.isEquivEdge_of_vertex D (P.app _ v)

end Path

section JCore

variable {D : SSet.{u}} [D.Quasicategory]

/-- **Every edge of `J` is an equivalence edge.** -/
lemma isEquivEdge_J (s : J.{u} _⦋1⦌) : IsEquivEdge (SSet.Edge.mk' s) := by
  have h : s = m1 (B := 𝒥.{u}) (s : ComposableArrows 𝒥.{u} 1).hom :=
    (ComposableArrows.mk₁_hom (s : ComposableArrows 𝒥.{u} 1)).symm
  rw [h]
  have : IsIso (s : ComposableArrows 𝒥.{u} 1).hom :=
    ⟨⟨default, Subsingleton.elim _ _, Subsingleton.elim _ _⟩⟩
  exact isEquivEdge_nerve_iso' _

lemma isEquivEdge_J_map (f : J.{u} ⟶ D) (s : J.{u} _⦋1⦌) :
    IsEquivEdge (SSet.Edge.mk' (f.app _ s)) :=
  (isEquivEdge_congr ((SSet.Edge.mk' s).map f) (SSet.Edge.mk' (f.app _ s)) rfl).1
    (isEquivEdge_map f (isEquivEdge_J s))

/-- **Maps out of `J` land in the core.** -/
lemma J_mem_core (f : J.{u} ⟶ D) {U : SimplexCategoryᵒᵖ} (x : J.{u}.obj U) :
    f.app U x ∈ (core D).obj U := by
  intro α
  rw [← NatTrans.naturality_apply]
  exact isEquivEdge_J_map f _

open SSet.modelCategoryQuillen HomotopicalAlgebra in
/-- **`Δ[1] ↪ J` is an anodyne extension.** -/
theorem ΔJ_anodyne : anodyneExtensions ΔJ.{u} := by
  have : Cofibration ΔJ.{u} := by rw [SSet.modelCategoryQuillen.cofibration_iff]; infer_instance
  exact KanQuillen.trivialCofibrations_le_anodyne KanQuillen.keyFacts _
    ⟨mem_cofibrations ΔJ.{u}, ΔJ_weak⟩

lemma i01_zero (K : SSet.{u}) : i01 K 0 = ι₀ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [i01, ι₀]
  · simp only [i01, ι₀, lift_snd]
    apply FFB.ext_vertices
    intro v
    apply FFB.vertex_ext
    rfl

lemma i01_one (K : SSet.{u}) : i01 K 1 = ι₁ := by
  apply CartesianMonoidalCategory.hom_ext
  · simp [i01, ι₁]
  · simp only [i01, ι₁, lift_snd]
    apply FFB.ext_vertices
    intro v
    apply FFB.vertex_ext
    rfl

/-- **Two maps out of `J` which agree on `Δ[1]` are joined by equivalence arrows, constantly on
`Δ[1]`.** -/
theorem eqArr_of_agree (f₀ f₁ : J.{u} ⟶ D) (h : ΔJ ≫ f₀ = ΔJ ≫ f₁) :
    ∃ P : J.{u} ⟶ (EqArr (X := D) : SSet.{u}),
      ΔJ ≫ P = ΔJ ≫ f₀ ≫ cst ∧ P ≫ eqArrEval 0 = f₀ ∧ P ≫ eqArrEval 1 = f₁ := by
  have : KanComplex (core D : SSet.{u}) := core_kanComplex
  let G₀ : J.{u} ⟶ (core D : SSet.{u}) := Subcomplex.lift f₀ (by
    rintro U _ ⟨x, rfl⟩; exact J_mem_core f₀ x)
  let G₁ : J.{u} ⟶ (core D : SSet.{u}) := Subcomplex.lift f₁ (by
    rintro U _ ⟨x, rfl⟩; exact J_mem_core f₁ x)
  have hG : ΔJ ≫ G₀ = ΔJ ≫ G₁ := by
    rw [← cancel_mono (core D).ι]
    exact h
  obtain ⟨H, hH0, hH1, hHr⟩ := KanQuillen.exists_homotopy_rel ΔJ_anodyne G₀ G₁ hG
  let H' : J.{u} ⊗ Δ[1] ⟶ D := H ≫ (core D).ι
  have hpt : ∀ v : J.{u} _⦋0⦌, IsEquivEdge (SSet.Edge.mk' ((evalAt v).app _ H')) := by
    intro v
    rw [evalAt_ex']
    exact isEquivEdge_of_core (H.app _ (ex v))
  refine ⟨aQ H' hpt, ?_, ?_, ?_⟩
  · rw [← cancel_mono (EqArr (X := D)).ι]
    change ΔJ ≫ aP H' = ΔJ ≫ f₀ ≫ cst ≫ (EqArr (X := D)).ι
    rw [aP_pre, cst_ι, curryM_comp, curryM_comp]
    change aP ((ΔJ ▷ (Δ[1] : SSet.{u})) ≫ H ≫ (core D).ι) = _
    rw [← Category.assoc, hHr]
    unfold aP
    congr 1
  · change aP H' ≫ eval D 0 = f₀
    rw [aP_eval, i01_zero]
    change ι₀ ≫ H ≫ (core D).ι = f₀
    rw [← Category.assoc, hH0]; rfl
  · change aP H' ≫ eval D 1 = f₁
    rw [aP_eval, i01_one]
    change ι₁ ≫ H ≫ (core D).ι = f₁
    rw [← Category.assoc, hH1]; rfl

end JCore

end StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
