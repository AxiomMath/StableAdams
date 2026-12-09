module

public import Mathlib.CategoryTheory.Adjunction.Evaluation
public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.MatchingFaceLift
public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.PathPullbackHypercover
import Mathlib.Tactic.Continuity.Init
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.MatchingFaceExt
import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.Refinement
import StableAdams.CategoryTheory.Sites.Hypercover.Relative.FiniteProducts

@[expose] public section

/-!
# Vertical coinduction of a simplicial object

Let `D` have finite limits and fix `k`. The right adjoint of evaluation at `⦋k⦌` is
`E_k : D ⥤ SimplicialObject D`, `(E_k T)_m = ∏_{⦋k⦌ ⟶ ⦋m⦌} T` (Mathlib's
`evaluationRightAdjoint`).

* `coskFace_naturality`, `coskFace_compat`: the faces of matching objects are natural and
  satisfy the simplicial identities;
* **`isPullback_relMatch_vE`**: for `g : U ⟶ T`, the relative matching map of `E_k(g)` in
  degree `j + 1` is a base change of `∏_σ g`, the product over the surjections
  `σ : ⦋k⦌ ↠ ⦋j + 1⦌`;
* **`isRelPHyper_vE_map`**: if `P` is stable under base change and composition and contains the
  identities, then `E_k(g)` is a relative `P`-hypercovering for every `g ∈ P`.
-/

noncomputable section

universe v u

open CategoryTheory Limits Opposite Simplicial SimplexCategory
open StableAdams.EtaleHomotopyType.PathPullback

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

/-! ### Faces of matching objects -/

section faces

variable {D : Type u} [Category.{v} D] (n : ℕ)
  [∀ F : (SimplexCategory.Truncated n)ᵒᵖ ⥤ D,
    (SimplexCategory.Truncated.inclusion n).op.HasPointwiseRightKanExtension F]

lemma coskFace_eq (W : SimplicialObject D) (i : Fin (n + 2)) :
    coskFace n W i = ((SimplicialObject.cosk n).obj W).map (δ i).op ≫
      ((SimplexCategory.Truncated.inclusion n).op.ranCounit.app
        ((SimplicialObject.truncation n).obj W)).app (op ⟨⦋n⦌, by simp⟩) :=
  Functor.ranObjObjIsoLimit_hom_π _ _ _ (faceArrow n i)

/-- **Naturality of the faces of matching objects.** -/
@[reassoc]
theorem coskFace_naturality {W B : SimplicialObject D} (w : W ⟶ B) (i : Fin (n + 2)) :
    ((SimplicialObject.cosk n).map w).app (op ⦋n + 1⦌) ≫ coskFace n B i =
      coskFace n W i ≫ w.app (op ⦋n⦌) := by
  rw [coskFace_eq, coskFace_eq]
  have h1 := ((SimplicialObject.cosk n).map w).naturality (δ i).op
  have h2 := congr_app ((SimplexCategory.Truncated.inclusion n).op.ranCounit.naturality
    ((SimplicialObject.truncation n).map w)) (op ⟨⦋n⦌, by simp⟩)
  refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) h1.symm)).trans ?_
  exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) h2).trans (Category.assoc _ _ _).symm)

@[reassoc]
lemma unit_comp_coskFace' (W : SimplicialObject D) (i : Fin (n + 2)) :
    ((SimplicialObject.coskAdj n).unit.app W).app (op ⦋n + 1⦌) ≫ coskFace n W i = W.δ i :=
  unit_comp_coskFace n W i

lemma coskFace_comp_map (W : SimplicialObject D)
    (f : StructuredArrow (op ⦋n + 1⦌) (SimplexCategory.Truncated.inclusion n).op)
    (a : Fin (n + 2)) (ha : Misses (arr n f) a) :
    coskFace n W a ≫ W.map (factor_δ (arr n f) a).op =
      ((SimplexCategory.Truncated.inclusion n).op.ranObjObjIsoLimit
        ((SimplicialObject.truncation n).obj W) (op ⦋n + 1⦌)).hom ≫
          limit.π (matchDiag n W) f := by
  rw [coskFace]
  exact (Category.assoc _ _ _).trans
    (congrArg (_ ≫ ·) (limit.w (matchDiag n W) (faceArrowHom n f a ha)))

end faces

/-- **The simplicial identities for the faces of a matching object.** -/
theorem coskFace_compat {D : Type u} [Category.{v} D] (n : ℕ)
    [∀ F : (SimplexCategory.Truncated (n + 1))ᵒᵖ ⥤ D,
      (SimplexCategory.Truncated.inclusion (n + 1)).op.HasPointwiseRightKanExtension F]
    (W : SimplicialObject D) (i j : Fin (n + 2)) (hij : i ≤ j) :
    coskFace (n + 1) W j.succ ≫ W.δ i = coskFace (n + 1) W i.castSucc ≫ W.δ j := by
  let f : StructuredArrow (op ⦋n + 2⦌) (SimplexCategory.Truncated.inclusion (n + 1)).op :=
    StructuredArrow.mk (Y := op (⟨⦋n⦌, by simp⟩ : SimplexCategory.Truncated (n + 1)))
      ((δ i ≫ δ j.succ).op : op ⦋n + 2⦌ ⟶ (SimplexCategory.Truncated.inclusion (n + 1)).op.obj
        (op (⟨⦋n⦌, by simp⟩ : SimplexCategory.Truncated (n + 1))))
  have hc : δ i ≫ δ j.succ = δ j ≫ δ i.castSucc := δ_comp_δ hij
  have m1 : Misses (arr (n + 1) f) j.succ := misses_comp_δ (δ i) j.succ
  have m2 : Misses (arr (n + 1) f) i.castSucc := by
    change Misses (δ i ≫ δ j.succ) i.castSucc
    rw [hc]
    exact misses_comp_δ _ _
  have h1 := coskFace_comp_map (n + 1) W f j.succ m1
  have h2 := coskFace_comp_map (n + 1) W f i.castSucc m2
  have e1 : factor_δ (arr (n + 1) f) j.succ = δ i := factor_δ_comp_δ (δ i) j.succ
  have e2 : factor_δ (arr (n + 1) f) i.castSucc = δ j := by
    change factor_δ (δ i ≫ δ j.succ) i.castSucc = δ j
    rw [hc]
    exact factor_δ_comp_δ _ _
  rw [e1] at h1
  rw [e2] at h2
  exact h1.trans h2.symm

/-! ### Vertical coinduction -/

variable {D : Type u} [Category.{v} D] [HasFiniteLimits D] (k : ℕ)

attribute [local instance] SimplicialObject.Truncated.hasPointwiseRightKanExtension_of_hasFiniteLimits

/-- Hom sets of `SimplexCategoryᵒᵖ` are finite. -/
instance finite_hom_simplexOp (a b : SimplexCategoryᵒᵖ) : Finite (a ⟶ b) :=
  Finite.of_injective (fun f : a ⟶ b => f.unop) (fun _ _ h => Quiver.Hom.unop_inj h)

/-- **Vertical coinduction** `E_k`, the right adjoint of evaluation at `⦋k⦌`. -/
abbrev vE : D ⥤ SimplicialObject D := evaluationRightAdjoint D (op ⦋k⦌)

/-- The evaluation adjunction `ev_k ⊣ E_k`. -/
abbrev vAdj : (evaluation SimplexCategoryᵒᵖ D).obj (op ⦋k⦌) ⊣ vE k :=
  evaluationAdjunctionLeft D (op ⦋k⦌)

variable {k}

/-- The projection `E_k(A)_m ⟶ A` at `σ : ⦋k⦌ ⟶ ⦋m⦌`. -/
def vπ (A : D) (m : SimplexCategoryᵒᵖ) (σ : m ⟶ op ⦋k⦌) : ((vE k).obj A).obj m ⟶ A :=
  Pi.π (fun _ : m ⟶ op ⦋k⦌ => A) σ

@[reassoc]
lemma vE_map_app_π {U T : D} (g : U ⟶ T) (m : SimplexCategoryᵒᵖ) (σ : m ⟶ op ⦋k⦌) :
    ((vE k).map g).app m ≫ vπ T m σ = vπ U m σ ≫ g :=
  Pi.lift_comp_π _ _

@[reassoc]
lemma vE_obj_map_π (T : D) {m m' : SimplexCategoryᵒᵖ} (φ : m ⟶ m') (σ : m' ⟶ op ⦋k⦌) :
    ((vE k).obj T).map φ ≫ vπ T m' σ = vπ T m (φ ≫ σ) :=
  Pi.lift_comp_π _ _

@[reassoc]
lemma vE_δ_π (T : D) (n : ℕ) (i : Fin (n + 2)) (β : ⦋k⦌ ⟶ ⦋n⦌) :
    ((vE k).obj T).δ i ≫ vπ T (op ⦋n⦌) (op β) = vπ T (op ⦋n + 1⦌) (op (β ≫ δ i)) :=
  vE_obj_map_π T (δ i).op (op β)

@[reassoc]
lemma vAdj_unit_π (Y : SimplicialObject D) (m : SimplexCategoryᵒᵖ) (σ : m ⟶ op ⦋k⦌) :
    ((vAdj k).unit.app Y).app m ≫ vπ (Y.obj (op ⦋k⦌)) m σ = Y.map σ := by
  simp [evaluationAdjunctionLeft, vπ]
  exact Pi.lift_comp_π (fun g => Y.map g) σ

lemma vE_hom_ext {A Z : D} {m : SimplexCategoryᵒᵖ} {f f' : Z ⟶ ((vE k).obj A).obj m}
    (h : ∀ σ, f ≫ vπ A m σ = f' ≫ vπ A m σ) : f = f' :=
  Pi.hom_ext _ _ h

lemma vE_map_app_eq {U T : D} (g : U ⟶ T) (m : SimplexCategoryᵒᵖ) :
    ((vE k).map g).app m = Limits.Pi.map (fun _ : m ⟶ op ⦋k⦌ => g) :=
  Pi.hom_ext _ _ fun σ => (vE_map_app_π g m σ).trans
    (Limits.Pi.map_π (fun _ : m ⟶ op ⦋k⦌ => g) σ).symm

variable (k) in
/-- The surjections `⦋k⦌ ↠ ⦋j + 1⦌`, as maps of `SimplexCategoryᵒᵖ`. -/
abbrev Surj (j : ℕ) : Type := {σ : op ⦋j + 1⦌ ⟶ op ⦋k⦌ // ¬ ∃ a, Misses σ.unop a}

/-- The projection onto the factors indexed by surjections. -/
def pS (j : ℕ) (A : D) : ((vE k).obj A).obj (op ⦋j + 1⦌) ⟶ ∏ᶜ fun _ : Surj k j => A :=
  Pi.lift fun s => vπ A _ s.1

@[reassoc (attr := simp)]
lemma pS_π (j : ℕ) (A : D) (s : Surj k j) : pS j A ≫ Pi.π _ s = vπ A _ s.1 :=
  Pi.lift_comp_π _ _

variable {U T : D} (g : U ⟶ T) (j : ℕ)

/-- The map `relObj ⟶ ∏_σ T`. -/
abbrev qS : relObj ((vE k).map g) j ⟶ ∏ᶜ fun _ : Surj k j => T :=
  pullback.fst _ _ ≫ pS j T

lemma relMatch_vE_comm :
    relMatch ((vE k).map g) j ≫ qS g j = pS j U ≫ Limits.Pi.map (fun _ : Surj k j => g) := by
  refine Pi.hom_ext _ _ fun s => ?_
  simp only [qS, Category.assoc, relMatch_fst_assoc, pS_π, vE_map_app_π, Limits.Pi.map_π,
    pS_π_assoc]

variable {g j}

section lift

variable {Z : D} (a : Z ⟶ relObj ((vE k).map g) j) (c : Z ⟶ ∏ᶜ fun _ : Surj k j => U)

/-- The face labels of a map to the relative matching object. -/
def vLabels : Fin (j + 2) → (⦋k⦌ ⟶ ⦋j⦌) → (Z ⟶ U) := fun i β =>
  a ≫ pullback.snd _ _ ≫ coskFace j ((vE k).obj U) i ≫ vπ U (op ⦋j⦌) (op β)

open Classical in
/-- The labels of the surjections. -/
def vFree : (⦋k⦌ ⟶ ⦋j + 1⦌) → (Z ⟶ U) := fun α =>
  if h : ∃ b, Misses α b then vLabels a h.choose (factor_δ α h.choose)
  else c ≫ Pi.π _ (⟨op α, h⟩ : Surj k j)

lemma pairwiseConsistent_vLabels : PairwiseConsistent (vLabels a) := by
  cases j with
  | zero => exact pairwiseConsistent_zero k _
  | succ n =>
    refine pairwiseConsistent_of_compat _ fun i i' hii' γ => ?_
    have hc := coskFace_compat n ((vE k).obj U) i i' hii'
    simp only [vLabels]
    rw [← vE_δ_π, ← vE_δ_π, reassoc_of% hc]

/-- **The lift** to `E_k(U)_{j+1}`. -/
def vLift : Z ⟶ ((vE k).obj U).obj (op ⦋j + 1⦌) :=
  Pi.lift fun σ => glue (vLabels a) (vFree a c) σ.unop

@[reassoc]
lemma vLift_π (σ : op ⦋j + 1⦌ ⟶ op ⦋k⦌) :
    vLift a c ≫ vπ U _ σ = glue (vLabels a) (vFree a c) σ.unop :=
  Pi.lift_comp_π _ _

lemma vFst_face (b : Fin (j + 2)) (β : ⦋k⦌ ⟶ ⦋j⦌) :
    a ≫ pullback.fst _ _ ≫ vπ T (op ⦋j + 1⦌) (op (β ≫ δ b)) = vLabels a b β ≫ g := by
  have hn : ∀ {Y : D} (h : ((vE k).obj T).obj (op ⦋j⦌) ⟶ Y),
      Mmap ((vE k).map g) j ≫ coskFace j ((vE k).obj T) b ≫ h =
        coskFace j ((vE k).obj U) b ≫ ((vE k).map g).app (op ⦋j⦌) ≫ h :=
    fun h => coskFace_naturality_assoc j ((vE k).map g) b h
  rw [← vE_δ_π, ← unit_comp_coskFace'_assoc, pullback.condition_assoc, hn, vE_map_app_π]
  simp [vLabels]

end lift

variable (g j)

/-- **The relative matching map of `E_k(g)` is a base change of `∏_σ g`.** -/
theorem isPullback_relMatch_vE :
    IsPullback (relMatch ((vE k).map g) j) (pS j U) (qS g j)
      (Limits.Pi.map (fun _ : Surj k j => g)) := by
  refine IsPullback.of_isLimit' ⟨relMatch_vE_comm g j⟩ (PullbackCone.IsLimit.mk
    (relMatch_vE_comm g j) (fun s => vLift s.fst s.snd) (fun s => ?_) (fun s => ?_)
    (fun s l hl hr => ?_))
  · apply pullback.hom_ext
    · rw [Category.assoc, relMatch_fst]
      refine vE_hom_ext fun σ => ?_
      rw [Category.assoc, vE_map_app_π, vLift_π_assoc]
      obtain ⟨α, rfl⟩ : ∃ α : ⦋k⦌ ⟶ ⦋j + 1⦌, σ = op α := ⟨σ.unop, rfl⟩
      change glue (vLabels s.fst) (vFree s.fst s.snd) α ≫ g = _
      by_cases h : ∃ b, Misses α b
      · obtain ⟨b, hb⟩ := h
        obtain ⟨β, rfl⟩ : ∃ β, α = β ≫ δ b := ⟨_, (factor_δ_spec α b hb).symm⟩
        rw [glue_comp_δ (pairwiseConsistent_vLabels _), Category.assoc]
        exact (vFst_face s.fst b β).symm
      · rw [glue_of_not_misses _ _ h, vFree, dite_eq_right h]
        have hc : s.fst ≫ pullback.fst _ _ ≫ vπ T _ (op α) =
            s.snd ≫ Pi.π (fun _ : Surj k j => U) ⟨op α, h⟩ ≫ g := by
          have := congrArg (· ≫ Pi.π (fun _ : Surj k j => T) ⟨op α, h⟩) s.condition
          simpa only [Category.assoc, qS, pS_π, Limits.Pi.map_π] using this
        rw [Category.assoc, Category.assoc]
        exact hc.symm
    · rw [Category.assoc, relMatch_snd]
      refine coskFace_ext j _ _ fun b => ?_
      rw [Category.assoc, unit_comp_coskFace]
      refine vE_hom_ext fun ρ => ?_
      obtain ⟨β, rfl⟩ : ∃ β, ρ = op β := ⟨ρ.unop, rfl⟩
      rw [Category.assoc, vE_δ_π, vLift_π]
      change glue (vLabels s.fst) (vFree s.fst s.snd) (β ≫ δ b) = _
      rw [glue_comp_δ (pairwiseConsistent_vLabels _)]
      simp only [vLabels, Category.assoc]
  · refine Pi.hom_ext _ _ fun t => ?_
    rw [Category.assoc, pS_π, vLift_π, glue_of_not_misses _ _ t.2, vFree, dite_eq_right t.2]
    rfl
  · refine vE_hom_ext fun σ => ?_
    rw [vLift_π]
    obtain ⟨α, rfl⟩ : ∃ α : ⦋k⦌ ⟶ ⦋j + 1⦌, σ = op α := ⟨σ.unop, rfl⟩
    change _ = glue (vLabels s.fst) (vFree s.fst s.snd) α
    by_cases h : ∃ b, Misses α b
    · obtain ⟨b, hb⟩ := h
      obtain ⟨β, rfl⟩ : ∃ β, α = β ≫ δ b := ⟨_, (factor_δ_spec α b hb).symm⟩
      rw [glue_comp_δ (pairwiseConsistent_vLabels _), ← hl]
      simp only [vLabels, Category.assoc, relMatch_snd_assoc]
      rw [← vE_δ_π, ← unit_comp_coskFace'_assoc]
    · rw [glue_of_not_misses _ _ h, vFree, dite_eq_right h, ← hr, Category.assoc, pS_π]

variable (P : MorphismProperty D) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
  [P.ContainsIdentities]

variable (k) in
/-- **Vertical coinduction preserves relative `P`-hypercoverings**: `E_k(g)` is a relative
`P`-hypercovering for every `g ∈ P`. -/
theorem isRelPHyper_vE_map (hg : P g) : IsRelPHyper ((vE k).map g) P := by
  refine ⟨?_, fun j => ?_⟩
  · rw [vE_map_app_eq]
    exact FinProd.pi_map_mem P _ _ _ _ fun _ => hg
  · exact P.of_isPullback (isPullback_relMatch_vE g j).flip
      (FinProd.pi_map_mem P _ _ _ _ fun _ => hg)

end SheafCech

end StableAdams.EtaleHomotopyType
