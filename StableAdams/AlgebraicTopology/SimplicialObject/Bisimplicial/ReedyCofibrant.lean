module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.DiagonalRightAdjointFibrant
public import Mathlib.AlgebraicTopology.ModelCategory.IsCofibrant
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.SimplicialSet
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Every bisimplicial set is Reedy cofibrant

For `A : BisSet` (outer index the Reedy variable, `SimplexReedy.reedyOp`), the latching map
`L_m A ⟶ A_m` is a monomorphism (`mono_latchMap`): in each inner degree `n` it is the map from
the colimit of the outer degeneracies into `A_{m,n}`, injective by the Eilenberg–Zilber lemma
applied to the simplicial set `A_{•,n}`. Hence every relative latching map of `⊥ ⟶ A` is a
monomorphism and `A` is Reedy cofibrant (`isCofibrant_toReedy`).
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace Diagonal

open ReedyFunctorialFactorization Reedy SimplexReedy SSet Bisimplicial

/-- A colimit over a diagram all of whose objects are initial is initial. -/
noncomputable def isInitialColimitOfIsInitial' {J C : Type*} [Category J] [Category C]
    (F : J ⥤ C) [HasColimit F] (h : ∀ j, IsInitial (F.obj j)) : IsInitial (colimit F) :=
  IsInitial.ofUniqueHom
    (fun Y => colimit.desc F ⟨Y, ⟨fun j => (h j).to Y, fun _ _ _ => (h _).hom_ext _ _⟩⟩)
    (fun _ _ => colimit.hom_ext fun _ => (h _).hom_ext _ _)

section Latching

variable (A : BisSet.{u}) (m : ℕ)

/-- The simplicial set `A_{•,n}` (outer index varying). -/
abbrev col (n : SimplexCategoryᵒᵖ) : SSet.{u} := A.flip.obj n

/-- The latching object at `[m]` attached to a surjection `[m] ↠ [j]` with `j < m`. -/
def latchOfEpi {j : ℕ} (e : ⦋m⦌ ⟶ ⦋j⦌) (he : Epi e) (hj : j < m) :
    LatchObj (epimorphisms SimplexCategory).op (op ⦋m⦌) where
  src := op ⦋j⦌
  hom := e.op
  dir := he
  ne hid := by
    have := congrArg (fun X : SimplexCategoryᵒᵖ => X.unop.len) (eq_of_identities hid)
    simp at this
    omega

/-- The latching diagram of `A` at `[m]`. -/
noncomputable abbrev latchG : LatchObj (epimorphisms SimplexCategory).op (op ⦋m⦌) ⥤ SSet.{u} :=
  latchDiag reedyOp (le_refl (reedyOp.deg (op ⦋m⦌))) ⋙ restr reedyOp A (reedyOp.deg (op ⦋m⦌))

lemma latchObj_len_lt (a : LatchObj (epimorphisms SimplexCategory).op (op ⦋m⦌)) :
    a.src.unop.len < m :=
  LatchObj.deg_lt (r := reedyOp) a

/-- Normal form of an element of the latching object: an outer-degenerate image of a
nondegenerate simplex of `A_{•,n}`. -/
lemma latch_normalForm (n : SimplexCategoryᵒᵖ) (u : (latchF reedyOp A (op ⦋m⦌)).obj n) :
    ∃ (j : ℕ) (e : ⦋m⦌ ⟶ ⦋j⦌) (he : Epi e) (hj : j < m) (z : (col A n).nonDegenerate j),
      u = (colimit.ι (latchG A m) (latchOfEpi m e he hj)).app n z.1 := by
  have hc : IsColimit (((evaluation _ _).obj n).mapCocone (colimit.cocone (latchG A m))) :=
    isColimitOfPreserves _ (colimit.isColimit _)
  obtain ⟨a, y, rfl⟩ := Types.jointly_surjective_of_isColimit hc u
  obtain ⟨j, f, hf, z, hz⟩ := (col A n).exists_nonDegenerate (n := a.src.unop.len) y
  have hdir : Epi a.hom.unop := a.dir
  have hjk : j ≤ a.src.unop.len := SimplexCategory.len_le_of_epi f
  have hj : j < m := lt_of_le_of_lt hjk (latchObj_len_lt m a)
  refine ⟨j, a.hom.unop ≫ f, epi_comp _ _, hj, z, ?_⟩
  let φ : latchOfEpi m (a.hom.unop ≫ f) (epi_comp _ _) hj ⟶ a :=
    { hom := f.op
      dir := hf
      w := rfl }
  have hw := colimit.w (latchG A m) φ
  change (colimit.ι (latchG A m) a).app n y = _
  rw [← hw, hz]
  rfl

/-- **The latching map of a bisimplicial set is a monomorphism** (Eilenberg–Zilber). -/
theorem mono_latchMap (x : SimplexCategoryᵒᵖ) : Mono (latchMap reedyOp A x) := by
  induction x using Opposite.rec with | op x => ?_
  obtain ⟨m⟩ := x
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [mono_iff_injective]
  intro u₁ u₂ h
  obtain ⟨j₁, e₁, he₁, hj₁, z₁, rfl⟩ := latch_normalForm A m n u₁
  obtain ⟨j₂, e₂, he₂, hj₂, z₂, rfl⟩ := latch_normalForm A m n u₂
  have key : ∀ {j} (e : ⦋m⦌ ⟶ ⦋j⦌) (he : Epi e) (hj : j < m) (z : (col A n).obj (op ⦋j⦌)),
      (latchMap reedyOp A (op ⦋m⦌)).app n ((colimit.ι (latchG A m) (latchOfEpi m e he hj)).app n z) =
        (col A n).map e.op z := by
    intro j e he hj z
    have := latchι_latchMap reedyOp A (op ⦋m⦌) (latchOfEpi m e he hj)
    exact ConcreteCategory.congr_hom (NatTrans.congr_app this n) z
  rw [key, key] at h
  have : Epi e₁ := he₁
  have : Epi e₂ := he₂
  obtain rfl := (col A n).unique_nonDegenerate_dim _ e₁ z₁ rfl e₂ z₂ h
  obtain rfl := (col A n).unique_nonDegenerate_map _ e₁ z₁ rfl e₂ z₂ h
  obtain rfl := (col A n).unique_nonDegenerate_simplex _ e₁ z₁ rfl e₁ z₂ h
  rfl

lemma latchMap_app_ι {j : ℕ} (n : SimplexCategoryᵒᵖ) (e : ⦋m⦌ ⟶ ⦋j⦌) (he : Epi e) (hj : j < m)
    (z : (col A n).obj (op ⦋j⦌)) :
    (latchMap reedyOp A (op ⦋m⦌)).app n ((colimit.ι (latchG A m) (latchOfEpi m e he hj)).app n z) =
      (col A n).map e.op z :=
  ConcreteCategory.congr_hom
    (NatTrans.congr_app (latchι_latchMap reedyOp A (op ⦋m⦌) (latchOfEpi m e he hj)) n) z

/-- **The image of the latching map is the set of outer-degenerate simplices.** -/
theorem range_latchMap_app (n : SimplexCategoryᵒᵖ) :
    Set.range ((latchMap reedyOp A (op ⦋m⦌)).app n) = (col A n).degenerate m := by
  ext x
  constructor
  · rintro ⟨u, rfl⟩
    obtain ⟨j, e, he, hj, z, rfl⟩ := latch_normalForm A m n u
    rw [latchMap_app_ι]
    exact ((col A n).mem_degenerate_iff _).2 ⟨j, hj, e, he, ⟨z.1, rfl⟩⟩
  · intro hx
    obtain ⟨j, hj, e, he, y, rfl⟩ := ((col A n).mem_degenerate_iff _).1 hx
    exact ⟨_, latchMap_app_ι A m n e he hj y⟩

end Latching

section Cofibrant

attribute [local instance] KanQuillen.modelCategory reedySSetModelCategory

lemma isIso_of_isInitial' {C : Type*} [Category C] {X Y : C} (hX : IsInitial X) (hY : IsInitial Y)
    (f : X ⟶ Y) : IsIso f :=
  ⟨⟨hY.to X, hX.hom_ext _ _, hY.hom_ext _ _⟩⟩

/-- **Every bisimplicial set is Reedy cofibrant**. -/
theorem isCofibrant_toReedy (A : BisSet.{u}) : IsCofibrant (toReedy A) := by
  rw [isCofibrant_iff, reedySSet_cofibration_iff.{0, u}]
  intro x
  let I : ReedyDiagram reedyOp SSet.{u} := ⊥_ _
  have h0 : ∀ y, IsInitial (I.obj y) := fun y =>
    IsInitial.isInitialObj ((evaluation _ _).obj y) _ initialIsInitial
  have hL : IsInitial (latchF reedyOp I x) :=
    isInitialColimitOfIsInitial' _ fun a => h0 a.src
  have : IsIso (latchMap reedyOp I x) := isIso_of_isInitial' hL (h0 x) _
  have e := inr_relLatch reedyOp (initial.to (toReedy A)) x
  have e' : relLatch reedyOp (initial.to (toReedy A)) x =
      inv (pushout.inr _ _) ≫ latchMap reedyOp A x := by
    rw [← e, IsIso.inv_hom_id_assoc]
  rw [e']
  have := mono_latchMap A x
  exact mono_comp _ _

end Cofibrant

end Diagonal

end StableAdams.GammaSpaceHomotopyTheory
