module

public import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.Basic
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.KeyFacts
public import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionLifting
public import StableAdams.AlgebraicTopology.Quasicategory.ClassificationDiagram.Basic
import Mathlib.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.PushoutProduct
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.GammaSpace.FinitePointedSet.Basic
import StableAdams.AlgebraicTopology.Quasicategory.Core.RestrictionFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.SimplicialSet.AnodyneExtensions.Inner.SpineInclusion
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Core restriction along inner anodyne maps containing all vertices; vertex, boundary, spine

If `i : A ↪ B` is inner anodyne and every vertex of `B` lies in `A`, then a boundary test for core
restriction is an extension along the inner anodyne pushout-product `∂Δ[m] □ i`; the vertical edges of
the extension lie over vertices of `A`, so are already marked. Hence the core restriction is a trivial
Kan fibration. In particular this applies to the spine `Sp[r] ↪ Δ[r]`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite MorphismProperty
  HomotopicalAlgebra

namespace StableAdams.SectionedFibrationClassification

universe u

namespace CoreRes

open SSet SSet.modelCategoryQuillen FunComplex QCat PW MarkedFun Core

variable (X : SSet.{u}) [X.Quasicategory]

/-- **`M(Δ[m]) → M(∂Δ[m])` lifts inner anodyne maps containing every vertex.** -/
theorem resM_lift_innerAnodyne {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (hi : innerAnodyneExtensions i)
    (hv : ∀ b : B _⦋0⦌, ∃ a, i.app _ a = b) (m : ℕ) :
    HasLiftingProperty i (resM X (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι) := by
  constructor
  intro a' b' sq
  let Bd : (Δ[m] : SSet.{u}).Subcomplex := ∂Δ[m]
  let GA := (E1 X Δ[m] A a').1
  let GB := (E1 X Bd B b').1
  have w0 : (Bd.ι ▷ A) ≫ GA = ((Bd : SSet.{u}) ◁ i) ≫ GB := by
    have := congrArg (fun g => (E1 X Bd A g).1) sq.w
    simp only [E1_res, E1_comp] at this
    exact this
  let sq₁₂ := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{u}) Bd.ι i
  let φ : sq₁₂.pt ⟶ X := sq₁₂.isPushout.desc GA GB w0
  have hφl : sq₁₂.inl ≫ φ = GA := sq₁₂.isPushout.inl_desc _ _ _
  have hφr : sq₁₂.inr ≫ φ = GB := sq₁₂.isPushout.inr_desc _ _ _
  have hia : innerAnodyneExtensions sq₁₂.ι := innerAnodyneExtensions_pushoutObjObjι sq₁₂ hi
  have hX : InnerFibration (terminal.from X) := (quasicategory_iff_innerFibration X).1 inferInstance
  have : HasLiftingProperty sq₁₂.ι (terminal.from X) := hia _ hX.mem
  have sq0 : CommSq φ sq₁₂.ι (terminal.from X) (terminal.from _) := ⟨terminal.hom_ext _ _⟩
  let L := sq0.lift
  have hinl : sq₁₂.inl ≫ sq₁₂.ι = (Δ[m] : SSet.{u}) ◁ i := sq₁₂.inl_ι
  have hinr : sq₁₂.inr ≫ sq₁₂.ι = Bd.ι ▷ B := sq₁₂.inr_ι
  have hLA : ((Δ[m] : SSet.{u}) ◁ i) ≫ L = GA := by rw [← hinl, Category.assoc, sq0.fac_left, hφl]
  have hLB : (Bd.ι ▷ B) ≫ L = GB := by rw [← hinr, Category.assoc, sq0.fac_left, hφr]
  have hmark : IsMk X L := by
    intro c w
    obtain ⟨a, rfl⟩ := hv c
    have e : (pairS w (dg (i.app _ a)) : ((Δ[m] : SSet.{u}) ⊗ B).obj _) =
        ((Δ[m] : SSet.{u}) ◁ i).app _ (pairS w (dg a)) := by
      change (w, B.map _ (i.app _ a)) = (w, i.app _ (A.map _ a))
      rw [NatTrans.naturality_apply]
    rw [e]
    change IsEquivEdge (SSet.Edge.mk' ((((Δ[m] : SSet.{u}) ◁ i) ≫ L).app _ (pairS w (dg a))))
    rw [hLA]
    exact (E1 X Δ[m] A a').2 a w
  let l := (E1 X Δ[m] B).symm ⟨L, hmark⟩
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply (E1 X Δ[m] A).injective
    apply Subtype.ext
    rw [E1_comp, Equiv.apply_symm_apply]
    exact hLA
  · apply (E1 X Bd B).injective
    apply Subtype.ext
    rw [E1_res, Equiv.apply_symm_apply]
    exact hLB

/-- **Core restriction along an inner anodyne map containing every vertex lifts every monomorphism**:
it is a trivial Kan fibration. -/
theorem cr_rlp_mono {A B : SSet.{u}} (i : A ⟶ B) [Mono i] (hi : innerAnodyneExtensions i)
    (hv : ∀ b : B _⦋0⦌, ∃ a, i.app _ a = b) : (monomorphisms SSet.{u}).rlp (cr X i) := by
  have key : ∀ m : ℕ, HasLiftingProperty (∂Δ[m] : (Δ[m] : SSet.{u}).Subcomplex).ι (cr X i) := by
    intro m
    have := resM_lift_innerAnodyne X i hi hv m
    exact transfer X i _
  rw [KQ.rlp_mono_iff]
  intro A' B' j hj
  obtain ⟨m⟩ := hj
  exact key m

/-! ### Vertices of the spine -/

lemma vertex_mem_Sp {k : ℕ} (x : (Δ[k + 1] : SSet.{u}) _⦋0⦌) : x ∈ (MarkedY.Sp.{u} (k + 1)).obj _ := by
  rw [MarkedY.mem_Sp]
  let v := (stdSimplex.objEquiv x).toOrderHom 0
  have hx : ∀ t ∈ OrdJoin.vset x, t = v := by
    intro t ht
    obtain ⟨s, -, rfl⟩ := Finset.mem_image.1 ht
    rw [Subsingleton.elim s 0]
  by_cases hl : v = Fin.last (k + 1)
  · refine ⟨Fin.last k, fun t ht => ?_⟩
    rw [hx t ht, hl]
    simp [MarkedY.edgeSet]
  · refine ⟨v.castPred hl, fun t ht => ?_⟩
    rw [hx t ht]
    simp [MarkedY.edgeSet]

lemma vertex_mem_Sp_zero (x : (Δ[0] : SSet.{u}) _⦋0⦌) : x ∈ (MarkedY.Sp.{u} 0).obj _ := by
  have e : MarkedY.Sp.{u} 0 = ⊤ := ite_eq_left rfl
  rw [e]
  trivial

lemma vertex_mem_Sp' (r : ℕ) (x : (Δ[r] : SSet.{u}) _⦋0⦌) : x ∈ (MarkedY.Sp.{u} r).obj _ := by
  cases r with
  | zero => exact vertex_mem_Sp_zero x
  | succ k => exact vertex_mem_Sp x

end CoreRes

open CoreRes SSet SSet.modelCategoryQuillen Core StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen in
/-- **Core restriction and spine** (assembled): for a quasicategory `X`, restriction
`𝓕(B, X) → 𝓕(A, X)` along any monomorphism is a Kan fibration; along an inner anodyne monomorphism
containing every vertex of `B` it lifts every monomorphism (a trivial Kan fibration: a Kan fibration
which is a weak equivalence); in particular for `Δ[r]` the vertex, boundary and spine restrictions are
Kan fibrations, the spine restriction is a trivial Kan fibration, and at `r = 0` the boundary is empty
while the spine is all of `Δ[0]`. -/
theorem quasicategory_core_restriction_and_spine (X : SSet.{u}) [X.Quasicategory] :
    (∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], HomotopicalAlgebra.Fibration (cr X i)) ∧
    (∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], innerAnodyneExtensions i → (∀ b : B _⦋0⦌, ∃ a, i.app _ a = b) →
      (monomorphisms SSet.{u}).rlp (cr X i) ∧
        (HomotopicalAlgebra.Fibration (cr X i) ∧ HomotopicalAlgebra.WeakEquivalence (cr X i))) ∧
    (∀ r : ℕ, HomotopicalAlgebra.Fibration (cr X (MarkedY.V.{u} r).ι) ∧
      HomotopicalAlgebra.Fibration (cr X (∂Δ[r] : (Δ[r] : SSet.{u}).Subcomplex).ι) ∧
      (monomorphisms SSet.{u}).rlp (cr X (MarkedY.Sp.{u} r).ι)) ∧
    (∂Δ[0] : (Δ[0] : SSet.{u}).Subcomplex) = ⊥ ∧ MarkedY.Sp.{u} 0 = ⊤ := by
  have h2 : ∀ {A B : SSet.{u}} (i : A ⟶ B) [Mono i], innerAnodyneExtensions i → (∀ b : B _⦋0⦌, ∃ a, i.app _ a = b) →
      (monomorphisms SSet.{u}).rlp (cr X i) := fun i _ hi hv => cr_rlp_mono X i hi hv
  refine ⟨fun i _ => cr_fibration X i, fun i _ hi hv => ⟨h2 i hi hv, (KQ.fibration_weakEquivalence_iff _).2 (h2 i hi hv)⟩,
    fun r => ⟨cr_fibration X _, cr_fibration X _, h2 _ (SpineAnodyne.spine_innerAnodyne r) (fun b => ⟨⟨b, vertex_mem_Sp' r b⟩, rfl⟩)⟩,
    boundary_zero, ite_eq_left rfl⟩

end StableAdams.SectionedFibrationClassification
