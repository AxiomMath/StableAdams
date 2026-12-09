module

public import StableAdams.AlgebraicTopology.ModelCategory.Simplicial.Resolution.TensorFrameReedy
public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.CategoryTheory.Sites.LocalSite
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.ModelStructure
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.ReedyCofibrant
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Hom out of Reedy resolutions: induced trivial fibrations

For a model category `M`
with small (co)limits, with the Reedy structures `SimplexReedy.reedy` on `Δ` and
`SimplexReedy.reedyOp` on `Δᵒᵖ`:

* `homCosimp A B = [n ↦ Hom_M(Aⁿ, B)]` for a cosimplicial object `A`, and
  `homSimp A B = [n ↦ Hom_M(A, B_n)]` for a simplicial object `B`;
* boundary lifting problems against the induced maps `homCosimpMapR`, `homSimpMapL` are literal
  latching/matching lifting problems (`hasLiftingProperty_homCosimpMapR`,
  `hasLiftingProperty_homSimpMapL`);
* `rlp_I_homSimpMapL`: a trivial cofibration `A ⟶ A'` induces a trivial fibration
  `Hom(A', B) ⟶ Hom(A, B)` for a Reedy fibrant `B`; `rlp_I_homCosimpMapR`: a trivial fibration
  `B ⟶ B'` induces a trivial fibration `Hom(A, B) ⟶ Hom(A, B')` for a Reedy cofibrant `A`.
-/

open CategoryTheory Limits HomotopicalAlgebra Opposite Simplicial MorphismProperty

universe v u

namespace StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction

open ReedyFunctorialFactorization Reedy SimplexReedy Diagonal SSet

set_option linter.unusedSectionVars false

variable {M : Type u} [Category.{v} M] [ModelCategory M]
  [HasColimitsOfSize.{0, 0} M] [HasLimitsOfSize.{0, 0} M]

attribute [local instance] hasPushouts_of_small hasPullbacks_of_small

/-! ### The Hom simplicial sets -/

/-- `Hom(A^•, B) = [n ↦ Hom_M(Aⁿ, B)]`. -/
def homCosimp (A : SimplexCategory ⥤ M) (B : M) : SSet.{v} := A.op ⋙ yoneda.obj B

/-- Postcomposition `Hom(A^•, B) ⟶ Hom(A^•, B')` with `p : B ⟶ B'`. -/
def homCosimpMapR (A : SimplexCategory ⥤ M) {B B' : M} (p : B ⟶ B') :
    homCosimp A B ⟶ homCosimp A B' :=
  Functor.whiskerLeft A.op (yoneda.map p)

/-- `Hom(A, B_•) = [n ↦ Hom_M(A, B_n)]`. -/
def homSimp (A : M) (B : SimplexCategoryᵒᵖ ⥤ M) : SSet.{v} := B ⋙ coyoneda.obj (op A)

/-- Restriction `Hom(A', B_•) ⟶ Hom(A, B_•)` along `i : A ⟶ A'`. -/
def homSimpMapL {A A' : M} (i : A ⟶ A') (B : SimplexCategoryᵒᵖ ⥤ M) :
    homSimp A' B ⟶ homSimp A B :=
  Functor.whiskerLeft B (coyoneda.map i.op)

/-- A simplex of `Hom(A^•, B)` as a morphism. -/
abbrev hc {A : SimplexCategory ⥤ M} {B : M} {k : SimplexCategory}
    (x : (homCosimp A B).obj (op k)) : A.obj k ⟶ B := x

/-- A simplex of `Hom(A, B_•)` as a morphism. -/
abbrev hs {A : M} {B : SimplexCategoryᵒᵖ ⥤ M} {k : SimplexCategory}
    (x : (homSimp A B).obj (op k)) : A ⟶ B.obj (op k) := x

lemma bdryLatchCocone_w {n : ℕ} {a a' : LatchObj (monomorphisms SimplexCategory) ⦋n⦌}
    (g : a ⟶ a') :
    SSet.stdSimplex.{v}.map g.hom ≫ latchFaceι a' = latchFaceι a :=
  ((bdryLatchCocone.{v} n).w g)

/-! ### Boundary maps into `Hom(A^•, B)` are maps out of latching objects -/

/-- The map `L_n A ⟶ B` of a boundary map `∂Δ[n] ⟶ Hom(A^•, B)`. -/
noncomputable def bdryToLatch {A : SimplexCategory ⥤ M} {B : M} {n : ℕ}
    (t : (∂Δ[n] : SSet.{v}) ⟶ homCosimp A B) : latchF reedy A ⦋n⦌ ⟶ B :=
  colimit.desc (latchDiag reedy (le_refl (reedy.deg ⦋n⦌)) ⋙ restr reedy A (reedy.deg ⦋n⦌)) ⟨B,
    { app := fun a => hc (SSet.yonedaEquiv (latchFaceι a ≫ t))
      naturality := fun a a' g => by
        have h : A.map g.hom ≫ hc (SSet.yonedaEquiv (latchFaceι a' ≫ t)) =
            hc (SSet.yonedaEquiv (latchFaceι a ≫ t)) := by
          change (homCosimp A B).map g.hom.op (SSet.yonedaEquiv (latchFaceι a' ≫ t)) = _
          rw [SSet.yonedaEquiv_naturality, ← Category.assoc, bdryLatchCocone_w]
        exact h.trans (Category.comp_id _).symm }⟩

lemma latchι_bdryToLatch {A : SimplexCategory ⥤ M} {B : M} {n : ℕ}
    (t : (∂Δ[n] : SSet.{v}) ⟶ homCosimp A B) (a : LatchObj (monomorphisms SimplexCategory) ⦋n⦌) :
    latchι reedy (restr reedy A (reedy.deg ⦋n⦌)) le_rfl a ≫ bdryToLatch t =
      hc (SSet.yonedaEquiv (latchFaceι a ≫ t)) :=
  colimit.ι_desc _ _

lemma bdry_hom_ext {X : SSet.{v}} {n : ℕ} {φ ψ : (∂Δ[n] : SSet.{v}) ⟶ X}
    (h : ∀ a : LatchObj (monomorphisms SimplexCategory) ⦋n⦌, latchFaceι a ≫ φ = latchFaceι a ≫ ψ) :
    φ = ψ :=
  (isColimitBdryLatchCocone.{v} n).hom_ext h

/-- **Lifting against postcomposition.** If the latching map of `A` at `[n]` lifts against
`p : B ⟶ B'`, then `∂Δ[n] ⟶ Δ[n]` lifts against `Hom(A^•, B) ⟶ Hom(A^•, B')`. -/
theorem hasLiftingProperty_homCosimpMapR (A : SimplexCategory ⥤ M) {B B' : M} (p : B ⟶ B')
    (n : ℕ) (h : HasLiftingProperty (latchMap reedy A ⦋n⦌) p) :
    HasLiftingProperty (SSet.boundary.{v} n).ι (homCosimpMapR A p) := by
  constructor
  intro t s sq
  let s₀ : A.obj ⦋n⦌ ⟶ B' := hc (SSet.yonedaEquiv s)
  let τ := bdryToLatch t
  have hcomp : τ ≫ p = latchMap reedy A ⦋n⦌ ≫ s₀ := by
    apply colimit.hom_ext
    intro a
    have e1 : colimit.ι _ a ≫ latchMap reedy A ⦋n⦌ = A.map a.hom := latchι_latchMap reedy A ⦋n⦌ a
    rw [← Category.assoc, ← Category.assoc, e1]
    refine ((congrArg (· ≫ p) (latchι_bdryToLatch t a))).trans ?_
    change (homCosimpMapR A p).app (op a.src) (SSet.yonedaEquiv (latchFaceι a ≫ t)) =
      (homCosimp A B').map a.hom.op (SSet.yonedaEquiv s)
    rw [SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w,
      ← Category.assoc, latchFaceι_ι]
  have sq' : CommSq τ (latchMap reedy A ⦋n⦌) p s₀ := ⟨hcomp⟩
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l : (homCosimp A B).obj (op ⦋n⦌),
      latchMap reedy A ⦋n⦌ ≫ hc l = τ ∧ hc l ≫ p = s₀ :=
    ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply bdry_hom_ext
    intro a
    rw [← Category.assoc, latchFaceι_ι, SSet.yonedaEquiv_symm_naturality_left,
      ← SSet.yonedaEquiv.symm_apply_apply (latchFaceι a ≫ t)]
    congr 1
    change A.map a.hom ≫ hc l = _
    have e1 : colimit.ι _ a ≫ latchMap reedy A ⦋n⦌ = A.map a.hom := latchι_latchMap reedy A ⦋n⦌ a
    exact (congrArg (· ≫ hc l) e1).symm.trans ((Category.assoc _ _ _).trans
      ((congrArg (colimit.ι _ a ≫ ·) hl₁).trans (latchι_bdryToLatch t a)))
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hl₂

/-! ### Boundary maps into `Hom(A, B_•)` are maps into matching objects -/

lemma faceCocone_w {n : ℕ} {b b' : Face n} (g : b ⟶ b') :
    SSet.stdSimplex.{v}.map g.hom.unop ≫ faceι b = faceι b' :=
  ((faceCocone.{v} n).w g.op)

lemma bdry_hom_ext' {X : SSet.{v}} {n : ℕ} {φ ψ : (∂Δ[n] : SSet.{v}) ⟶ X}
    (h : ∀ b : Face n, faceι b ≫ φ = faceι b ≫ ψ) : φ = ψ :=
  (faceCoconeIsColimit.{v} n).hom_ext fun j => h j.unop

/-- The map `A ⟶ M_n B` of a boundary map `∂Δ[n] ⟶ Hom(A, B_•)`. -/
noncomputable def bdryToMatch {A : M} {B : SimplexCategoryᵒᵖ ⥤ M} {n : ℕ}
    (t : (∂Δ[n] : SSet.{v}) ⟶ homSimp A B) : A ⟶ matchF reedyOp B (op ⦋n⦌) :=
  limit.lift (matchDiag reedyOp (le_refl (reedyOp.deg (op ⦋n⦌))) ⋙
      restr reedyOp B (reedyOp.deg (op ⦋n⦌))) ⟨A,
    { app := fun b => hs (SSet.yonedaEquiv (faceι b ≫ t))
      naturality := fun b b' g => by
        have h : hs (SSet.yonedaEquiv (faceι b ≫ t)) ≫ B.map g.hom =
            hs (SSet.yonedaEquiv (faceι b' ≫ t)) := by
          change (homSimp A B).map g.hom.unop.op (SSet.yonedaEquiv (faceι b ≫ t)) = _
          rw [SSet.yonedaEquiv_naturality, ← Category.assoc, faceCocone_w]
        exact (Category.id_comp _).trans h.symm }⟩

lemma bdryToMatch_matchπ {A : M} {B : SimplexCategoryᵒᵖ ⥤ M} {n : ℕ}
    (t : (∂Δ[n] : SSet.{v}) ⟶ homSimp A B) (b : Face n) :
    bdryToMatch t ≫ limit.π (matchDiag reedyOp (le_refl (reedyOp.deg (op ⦋n⦌))) ⋙
      restr reedyOp B (reedyOp.deg (op ⦋n⦌))) b = hs (SSet.yonedaEquiv (faceι b ≫ t)) :=
  limit.lift_π _ _

/-- **Lifting against restriction, simplicial side.** If `i : A ⟶ A'` lifts against the
matching map of `B` at `[n]`, then `∂Δ[n] ⟶ Δ[n]` lifts against `Hom(A', B_•) ⟶ Hom(A, B_•)`. -/
theorem hasLiftingProperty_homSimpMapL {A A' : M} (i : A ⟶ A') (B : SimplexCategoryᵒᵖ ⥤ M)
    (n : ℕ) (h : HasLiftingProperty i (matchMap reedyOp B (op ⦋n⦌))) :
    HasLiftingProperty (SSet.boundary.{v} n).ι (homSimpMapL i B) := by
  constructor
  intro t s sq
  let s₀ : A ⟶ B.obj (op ⦋n⦌) := hs (SSet.yonedaEquiv s)
  let τ := bdryToMatch t
  have hcomp : s₀ ≫ matchMap reedyOp B (op ⦋n⦌) = i ≫ τ := by
    apply limit.hom_ext
    intro b
    have e1 : matchMap reedyOp B (op ⦋n⦌) ≫ limit.π _ b = B.map b.hom :=
      matchMap_matchπ reedyOp B (op ⦋n⦌) b
    rw [Category.assoc, e1, Category.assoc, bdryToMatch_matchπ]
    change (homSimp A B).map b.hom.unop.op (SSet.yonedaEquiv s) =
      (homSimpMapL i B).app _ (SSet.yonedaEquiv (faceι b ≫ t))
    rw [SSet.yonedaEquiv_naturality, ← SSet.yonedaEquiv_comp, Category.assoc, sq.w,
      ← Category.assoc, faceι_ι]
  have sq' : CommSq s₀ i (matchMap reedyOp B (op ⦋n⦌)) τ := ⟨hcomp⟩
  obtain ⟨l, hl₁, hl₂⟩ : ∃ l : (homSimp A' B).obj (op ⦋n⦌),
      i ≫ hs l = s₀ ∧ hs l ≫ matchMap reedyOp B (op ⦋n⦌) = τ :=
    ⟨sq'.lift, sq'.fac_left, sq'.fac_right⟩
  refine ⟨⟨{ l := SSet.yonedaEquiv.symm l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · apply bdry_hom_ext'
    intro b
    rw [← Category.assoc, faceι_ι, SSet.yonedaEquiv_symm_naturality_left,
      ← SSet.yonedaEquiv.symm_apply_apply (faceι b ≫ t)]
    congr 1
    change hs l ≫ B.map b.hom = _
    have e1 : matchMap reedyOp B (op ⦋n⦌) ≫ limit.π _ b = B.map b.hom :=
      matchMap_matchπ reedyOp B (op ⦋n⦌) b
    exact (congrArg (hs l ≫ ·) e1).symm.trans ((Category.assoc _ _ _).symm.trans
      ((congrArg (· ≫ _) hl₂).trans (bdryToMatch_matchπ t b)))
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hl₁

/-! ### Trivial fibrations -/

lemma rlp_I_of_boundary {X Y : SSet.{v}} (φ : X ⟶ Y)
    (h : ∀ n : ℕ, HasLiftingProperty (SSet.boundary.{v} n).ι φ) :
    SSet.modelCategoryQuillen.I.rlp φ := by
  intro _ _ i hi
  obtain ⟨n⟩ := hi
  exact h n

section ReedyObjectMaps

variable {R : Type} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

/-- The latching maps of a Reedy cofibrant diagram are cofibrations. -/
lemma cofibration_latchMap_of_isCofibrant (F : ReedyDiagram r M)
    [IsCofibrant F] (x : R) : Cofibration (latchMap r F x) := by
  have hF : reedyCof r M (initial.to F) :=
    (HomotopicalAlgebra.cofibration_iff _).1 ((isCofibrant_iff F).1 inferInstance)
  let I : ReedyDiagram r M := ⊥_ _
  have h0 : ∀ y, IsInitial (I.obj y) := fun y =>
    IsInitial.isInitialObj ((evaluation _ _).obj y) _ initialIsInitial
  have hL : IsInitial (latchF r I x) := isInitialColimitOfIsInitial' _ fun a => h0 a.src
  have : IsIso (latchMap r I x) := isIso_of_isInitial' hL (h0 x) _
  have e : latchMap r F x = pushout.inr _ _ ≫ relLatch r (initial.to F) x :=
    (inr_relLatch r (initial.to F) x).symm
  rw [e, HomotopicalAlgebra.cofibration_iff]
  exact MorphismProperty.comp_mem _ _ _
    ((HomotopicalAlgebra.cofibration_iff _).1 inferInstance) (hF x)

/-- The matching maps of a Reedy fibrant diagram are fibrations. -/
lemma fibration_matchMap_of_isFibrant (F : ReedyDiagram r M)
    [IsFibrant F] (x : R) : Fibration (matchMap r F x) := by
  have hF : reedyFib r M (terminal.from F) :=
    (HomotopicalAlgebra.fibration_iff _).1 ((isFibrant_iff F).1 inferInstance)
  let T : ReedyDiagram r M := ⊤_ _
  have h0 : ∀ y, IsTerminal (T.obj y) := fun y =>
    IsTerminal.isTerminalObj ((evaluation _ _).obj y) _ terminalIsTerminal
  have hL : IsTerminal (matchF r T x) := isTerminalLimitOfIsTerminal _ fun b => h0 b.tgt
  have : IsIso (matchMap r T x) := isIso_of_isTerminal (h0 x) hL _
  have e : matchMap r F x = relMatch r (terminal.from F) x ≫ pullback.snd _ _ :=
    (relMatch_snd r (terminal.from F) x).symm
  rw [e, HomotopicalAlgebra.fibration_iff]
  exact MorphismProperty.comp_mem _ _ _ (hF x)
    ((HomotopicalAlgebra.fibration_iff _).1 inferInstance)

end ReedyObjectMaps

/-- **A fixed trivial cofibration into a Reedy fibrant `B_•`** induces an actual trivial
fibration `Hom(A', B_•) ⟶ Hom(A, B_•)`. -/
theorem rlp_I_homSimpMapL {A A' : M} (i : A ⟶ A') [Cofibration i] [WeakEquivalence i]
    (B : ReedyDiagram reedyOp M) [IsFibrant B] :
    SSet.modelCategoryQuillen.I.rlp (homSimpMapL i B) := by
  refine rlp_I_of_boundary _ fun n => hasLiftingProperty_homSimpMapL i B n ?_
  have := fibration_matchMap_of_isFibrant reedyOp B (op ⦋n⦌)
  infer_instance

/-- **A fixed trivial fibration out of a Reedy cofibrant `A^•`** induces an actual trivial
fibration `Hom(A^•, B) ⟶ Hom(A^•, B')`. -/
theorem rlp_I_homCosimpMapR (A : ReedyDiagram reedy M) [IsCofibrant A] {B B' : M} (p : B ⟶ B')
    [Fibration p] [WeakEquivalence p] :
    SSet.modelCategoryQuillen.I.rlp (homCosimpMapR A p) := by
  refine rlp_I_of_boundary _ fun n => hasLiftingProperty_homCosimpMapR A p n ?_
  have := cofibration_latchMap_of_isCofibrant reedy A ⦋n⦌
  infer_instance

end StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction
