module

public import Mathlib.Algebra.Group.End
public import Mathlib.AlgebraicTopology.SimplicialSet.CategoryWithFibrations
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The universe lift preserves trivial Kan fibrations

* `cvU`, `cvD`: simplices of `Δ[n]` across universes; `cvU_cvD`, `cvD_cvU`, boundary membership is preserved.
* **`rlp_I_ulift`**: if `f : X ⟶ Y` in `SSet.{u}` lifts against all boundary inclusions, so does
  `SSet.uliftFunctor.map f` in `SSet.{max u v}`.
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty

universe u v

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TrivialFibrationUniverseLift

open _root_.SSet

section Lift

variable {n : ℕ}

/-- A simplex of `Δ[n]` in the larger universe, in the smaller one. -/
abbrev cvD {U : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{max u v}).obj U) : (Δ[n] : SSet.{u}).obj U :=
  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a)

/-- A simplex of `Δ[n]` in the smaller universe, in the larger one. -/
abbrev cvU {U : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj U) : (Δ[n] : SSet.{max u v}).obj U :=
  SSet.stdSimplex.objEquiv.symm (SSet.stdSimplex.objEquiv a)

lemma cvU_cvD {U : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{max u v}).obj U) : cvU.{u, v} (cvD.{u, v} a) = a := by
  rw [cvU, cvD, Equiv.apply_symm_apply, Equiv.symm_apply_apply]

lemma mem_bd_cvD {U : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{max u v}).obj U) (h : a ∈ (boundary n).obj U) :
    cvD.{u, v} a ∈ (boundary n).obj U := h

lemma mem_bd_cvU {U : SimplexCategoryᵒᵖ} (a : (Δ[n] : SSet.{u}).obj U) (h : a ∈ (boundary n).obj U) :
    cvU.{u, v} a ∈ (boundary n).obj U := h

variable {P Q : SSet.{u}} (f : P ⟶ Q)

/-- **The universe lift preserves the right lifting property against boundary inclusions.** -/
theorem rlp_I_ulift (hf : modelCategoryQuillen.I.rlp f) :
    modelCategoryQuillen.I.rlp (SSet.uliftFunctor.{v, u}.map f) := by
  rintro _ _ _ ⟨n⟩
  constructor
  intro t b sq
  -- the square in the smaller universe
  let t₀ : ((boundary n : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}) ⟶ P :=
    { app := fun U => TypeCat.ofHom fun x => (t.app U ⟨cvU.{u, v} x.1, mem_bd_cvU x.1 x.2⟩).down
      naturality := fun U W θ => by
        ext x
        exact congrArg ULift.down (NatTrans.naturality_apply t θ (⟨cvU.{u, v} x.1, mem_bd_cvU x.1 x.2⟩ :
          ((boundary n : (Δ[n] : SSet.{max u v}).Subcomplex) : SSet.{max u v}).obj U)) }
  let b₀ : (Δ[n] : SSet.{u}) ⟶ Q :=
    { app := fun U => TypeCat.ofHom fun x => (b.app U (cvU.{u, v} x)).down
      naturality := fun U W θ => by
        ext x
        exact congrArg ULift.down (NatTrans.naturality_apply b θ (cvU.{u, v} x)) }
  have w₀ : t₀ ≫ f = (boundary n).ι ≫ b₀ := by
    ext U x
    exact congrArg ULift.down (ConcreteCategory.congr_hom (NatTrans.congr_app sq.w U)
      (⟨cvU.{u, v} x.1, mem_bd_cvU x.1 x.2⟩ : ((boundary n : (Δ[n] : SSet.{max u v}).Subcomplex) : SSet.{max u v}).obj U))
  have := hf _ (modelCategoryQuillen.boundary_ι_mem_I n)
  obtain ⟨⟨l₀⟩⟩ := this.sq_hasLift (CommSq.mk w₀)
  let l : (Δ[n] : SSet.{max u v}) ⟶ SSet.uliftFunctor.{v, u}.obj P :=
    { app := fun U => TypeCat.ofHom fun x => ULift.up (l₀.l.app U (cvD.{u, v} x))
      naturality := fun U W θ => by
        ext x
        exact congrArg ULift.up (NatTrans.naturality_apply l₀.l θ (cvD.{u, v} x)) }
  refine ⟨⟨{ l := l, fac_left := ?_, fac_right := ?_ }⟩⟩
  · ext U x
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app l₀.fac_left U)
      (⟨cvD.{u, v} x.1, mem_bd_cvD x.1 x.2⟩ : ((boundary n : (Δ[n] : SSet.{u}).Subcomplex) : SSet.{u}).obj U)
    change ULift.up (l₀.l.app U (cvD.{u, v} x.1)) = t.app U x
    refine (congrArg ULift.up e).trans ?_
    change ULift.up (t.app U ⟨cvU.{u, v} (cvD.{u, v} x.1), _⟩).down = t.app U x
    congr 2
  · ext U x
    have e := ConcreteCategory.congr_hom (NatTrans.congr_app l₀.fac_right U) (cvD.{u, v} x)
    change ULift.up (f.app U (l₀.l.app U (cvD.{u, v} x))) = b.app U x
    refine (congrArg ULift.up e).trans ?_
    change ULift.up (b.app U (cvU.{u, v} (cvD.{u, v} x))).down = b.app U x
    rw [cvU_cvD]
    rfl

end Lift

end StableAdams.GammaSpaceHomotopyTheory.TrivialFibrationUniverseLift
