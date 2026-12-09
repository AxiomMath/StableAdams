module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorFunctor.FiberIdentity
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.OperatorBar.Label.FiberLaws
import StableAdams.AlgebraicTopology.AdamsConjecture.PicardComparison.PowerOperator.SingletonIdentity
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Simplicial Opposite MonoidalCategory
open StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Shuffle
open StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric StableAdams.SymmetricMonoidalLocalization.CentralMonoidal

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable (X : PtSSet.{1})
  [∀ U : SimplexCategoryᵒᵖ, Small.{0} ((PtSSet.toSSet.obj X).obj U)]

private theorem postcomp_unit_component {C : Type*} [Category C] {a b c d e f v : C}
    {g₁ : a ⟶ b} {g₂ : b ⟶ c} {g₃ : c ⟶ d} {g₄ : d ⟶ e}
    {h₁ : a ⟶ f} {h₂ : f ⟶ v} {h₃ : v ⟶ e}
    (h : g₁ ≫ g₂ ≫ g₃ ≫ g₄ = h₁ ≫ h₂ ≫ h₃)
    {t : C} (k : e ⟶ t) : g₁ ≫ g₂ ≫ g₃ ≫ g₄ ≫ k = h₁ ≫ h₂ ≫ h₃ ≫ k := by
  simpa only [Category.assoc] using congrArg (· ≫ k) h

private def unitTuple {n : ℕ} (q : ℕ) (r : Fin n → ℕ) : SObj CofSp n :=
  ⟨n, Fin.succ, fun j ↦ powerSlotSpectrum X q (r j)⟩

set_option maxHeartbeats 1000000 in
private theorem unitTuple_map {n : ℕ} (q : ℕ) (a b : Fin n → ℕ)
    (d : Fin (n + 1) → Fin (n + 1)) (d₀ : d 0 = 0) (hd : d = id) (hb : b = a)
    (F : (push d d₀).obj (unitTuple X q a) ⟶ unitTuple X q b)
    (hF : ∀ j : Fin n, F j =
      eqToHom (congrArg (tensorFam (unitTuple X q a).X)
        ((congrArg (fun e : Fin (n + 1) → Fin (n + 1) ↦
          fibL (fun i : Fin n ↦ e i.succ) j.succ) hd).trans (fib_succ j))) ≫
        (ρ_ (powerSlotSpectrum X q (a j))).hom ≫
        eqToHom (congrArg (fun r ↦ powerSlotSpectrum X q (r j)) hb.symm) ≫
        (sgl (unitTuple X q b).X j).inv) :
    F = eqToHom (by subst d b; rfl) := by
  subst d b
  apply SObj.hom_ext
  intro j
  rw [hF]
  let W : Fin n → CofSp := fun j ↦ powerSlotSpectrum X q (a j)
  change eqToHom (congrArg (tensorFam W) (fib_succ j)) ≫ (ρ_ (W j)).hom ≫
    𝟙 (W j) ≫ (sgl W j).inv = 𝟙 (tensorFam W (fibL Fin.succ j.succ))
  rw [Category.id_comp]
  exact (Category.assoc _ _ _).symm.trans (sgl W j).hom_inv_id

set_option maxHeartbeats 1000000 in
theorem mayOperatorBarRetaggedArrow_ident {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    ∃ h, mayOperatorBarRetaggedArrow X (𝟙 ⦋q⦌) s = eqToHom h := by
  let θ : ⦋q⦌ ⟶ ⦋q⦌ := 𝟙 ⦋q⦌
  let n := (ULift.down (mayOperatorBarTagAt X s 0)).n
  let a : Fin n → ℕ := fun j ↦ (mayOperatorBarGrade X s).1 j.succ
  let b : Fin n → ℕ := fun j ↦ (mayOperatorBarGrade X ((mayOperatorBar X).map θ.op s)).1 j.succ
  let d := mayOperatorBarSkip X s 0
  have hd : d.down.1 = (id : Fin (n + 1) → Fin (n + 1)) :=
    congrArg (fun e : mayOperatorBarTagAt X s 0 ⟶ mayOperatorBarTagAt X s 0 ↦ e.down.1)
      (mayOperatorBarSkip_zero X s)
  have hb : b = a := congrArg (fun g : StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections.Vec n ↦ fun j : Fin n ↦ g.1 j.succ)
    (mayOperatorBarGrade_restrict X θ s)
  refine ⟨_, unitTuple_map X q a b d.down.1 d.down.2 hd hb
    (mayOperatorBarRetaggedArrow X θ s) (fun j ↦ ?_)⟩
  let l := fibL (fun i ↦ d.down.1 i.succ) j.succ
  have hl : l = [j] := (congrArg (fun e : Fin (n + 1) → Fin (n + 1) ↦
    fibL (fun i : Fin n ↦ e i.succ) j.succ) hd).trans (fib_succ j)
  have h := nativeTensorIdentityComponent X q a l j hl (b j) (congrFun hb j)
    (mayOperatorBarFiberRank_target X θ s j) (mayOperatorBarFiberArrow X θ s j)
    (mayOperatorBarFiberArrow_ident X s j)
  exact postcomp_unit_component h (sgl (unitTuple X q b).X j).inv

set_option maxHeartbeats 1000000 in
theorem mayOperatorBarGrothArrowAt_ident {q : ℕ} (s : (mayOperatorBar X) _⦋q⦌) :
    ∃ h, mayOperatorBarGrothArrowAt X (𝟙 ⦋q⦌) s = eqToHom h := by
  let h : (mayOperatorBar X).map ((𝟙 ⦋q⦌).op) s = s := by
    rw [op_id, CategoryTheory.Functor.map_id]
    rfl
  obtain ⟨hf, hf'⟩ := mayOperatorBarRetaggedArrow_ident X s
  refine ⟨(congrArg (mayOperatorBarGrothObjAt X (q := q)) h).symm, ?_⟩
  refine Grothendieck.ext _ _ ?_ ?_
  · rw [Grothendieck.base_eqToHom]
    change mayOperatorBarSkip X s 0 = _
    exact mayOperatorBarSkip_zero X s
  · rw [Grothendieck.fiber_eqToHom]
    change _ ≫ mayOperatorBarRetaggedArrow X (𝟙 ⦋q⦌) s = _
    rw [hf']
    exact eqToHom_trans _ hf

set_option maxHeartbeats 1000000 in
theorem mayOperatorBarGrothArrow_ident (s : simplexCategoryOf (mayOperatorBar X)) :
    mayOperatorBarGrothArrow X (𝟙 s) = 𝟙 (mayOperatorBarGrothObj X s) := by
  let z : (mayOperatorBar X) _⦋s.objDown.1.unop.len⦌ := s.objDown.2
  obtain ⟨h, he⟩ := mayOperatorBarGrothArrowAt_ident X z
  change mayOperatorBarGrothArrowAt X (𝟙 ⦋s.objDown.1.unop.len⦌) z ≫ eqToHom _ = _
  rw [he]
  exact eqToHom_trans h _

end StableAdams.EvenPicardSpectrum.MayRectification
