module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Unitor
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Cotensor.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Opposite Simplicial
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet

noncomputable section

namespace StableAdams.EvenPicardSpectrum.MayRectification

variable {q : ℕ} {m : SimplexCategory}

def unitFamilyValue (F : MapFam (plus.obj (Δ[q] : SSet.{0})) ptS0 m)
    {a : SimplexCategory} (x : a ⟶ m) (t : a ⟶ ⦋q⦌) : ULift.{0} Bool :=
  (F.app (op a) x).toFun (some (SSet.stdSimplex.objEquiv.{0}.symm t))

theorem unitFamilyValue_precomp (F : MapFam (plus.obj (Δ[q] : SSet.{0})) ptS0 m)
    {a b : SimplexCategory} (d : b ⟶ a) (x : a ⟶ m) (t : a ⟶ ⦋q⦌) :
    unitFamilyValue F (d ≫ x) (d ≫ t) = unitFamilyValue F x t := by
  have h := F.nat d.op x (some (SSet.stdSimplex.objEquiv.{0}.symm t))
  change (F.app (op b) (d ≫ x)).toFun
    (some ((Δ[q] : SSet.{0}).map d.op (SSet.stdSimplex.objEquiv.{0}.symm t))) =
    unitFamilyValue F x t at h
  rw [SSet.stdSimplex.map_objEquiv_symm] at h
  exact h

private def unitEdgeTo {a : SimplexCategory} (x : Fin (a.len + 1)) : ⦋1⦌ ⟶ a :=
  SimplexCategory.Hom.mk ⟨fun i ↦ if i = 0 then 0 else x, by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all⟩

private theorem unitEdgeTo_start {a : SimplexCategory} (x : Fin (a.len + 1)) :
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 0 ≫ unitEdgeTo x =
      SimplexCategory.const ⦋0⦌ a 0 := by
  ext j : 3
  fin_cases j
  rfl

private theorem unitEdgeTo_end {a : SimplexCategory} (x : Fin (a.len + 1)) :
    SimplexCategory.const ⦋0⦌ ⦋1⦌ 1 ≫ unitEdgeTo x =
      SimplexCategory.const ⦋0⦌ a x := by
  ext j : 3
  fin_cases j
  rfl

theorem unitFamilyValue_constant (F : MapFam (plus.obj (Δ[q] : SSet.{0})) ptS0 m)
    {a : SimplexCategory} (x : a ⟶ m) (t : a ⟶ ⦋q⦌) :
    unitFamilyValue F x t =
      unitFamilyValue F (SimplexCategory.const ⦋0⦌ m 0) (SimplexCategory.const ⦋0⦌ ⦋q⦌ 0) := by
  let d := SimplexCategory.const ⦋0⦌ a 0
  have hx : d ≫ x = SimplexCategory.const ⦋0⦌ m (x.toOrderHom 0) := by
    ext j : 3
    fin_cases j
    rfl
  have ht : d ≫ t = SimplexCategory.const ⦋0⦌ ⦋q⦌ (t.toOrderHom 0) := by
    ext j : 3
    fin_cases j
    rfl
  refine (unitFamilyValue_precomp F d x t).symm.trans ?_
  rw [hx, ht, ← unitEdgeTo_end (x.toOrderHom 0), ← unitEdgeTo_end (t.toOrderHom 0),
    unitFamilyValue_precomp, ← unitEdgeTo_start (x.toOrderHom 0), ← unitEdgeTo_start (t.toOrderHom 0),
    unitFamilyValue_precomp]

def unitFamilyOfValue (b : ULift.{0} Bool) : MapFam (plus.obj (Δ[q] : SSet.{0})) ptS0 m where
  app U _ := ⟨fun t ↦ t.elim (ptS0.obj U).point (fun _ ↦ b), rfl⟩
  nat _ _ t := by cases t <;> rfl

def unitCotensorIso (q : ℕ) : ptCotensor (Δ[q] : SSet.{0}) ptS0 ≅ ptS0 where
  hom :=
    { app U := ⟨fun F ↦ unitFamilyValue F (𝟙 _) (SimplexCategory.const U.unop ⦋q⦌ 0), rfl⟩
      naturality U V θ := by
        apply Pointed.Hom.ext
        funext F
        change unitFamilyValue F (𝟙 V.unop ≫ θ.unop) (SimplexCategory.const V.unop ⦋q⦌ 0) =
          unitFamilyValue F (𝟙 U.unop) (SimplexCategory.const U.unop ⦋q⦌ 0)
        exact (unitFamilyValue_constant F _ _).trans (unitFamilyValue_constant F _ _).symm }
  inv :=
    { app U := ⟨(unitFamilyOfValue (q := q) (m := U.unop)), by
        apply MapFam.ext
        funext V α
        apply Pointed.Hom.ext
        funext t
        cases t <;> rfl⟩
      naturality U V θ := by
        apply Pointed.Hom.ext
        funext b
        apply MapFam.ext
        funext W α
        rfl }
  hom_inv_id := by
    apply NatTrans.ext
    funext U
    apply Pointed.Hom.ext
    funext F
    apply MapFam.ext
    funext V α
    apply Pointed.Hom.ext
    funext t
    cases t with
    | none => exact ((F.app V α).map_point).symm
    | some t =>
      have h := (unitFamilyValue_constant F (𝟙 U.unop) (SimplexCategory.const U.unop ⦋q⦌ 0)).trans
        (unitFamilyValue_constant F α (SSet.stdSimplex.objEquiv.{0} t)).symm
      rw [unitFamilyValue, unitFamilyValue, Equiv.symm_apply_apply] at h
      exact h
  inv_hom_id := rfl

end StableAdams.EvenPicardSpectrum.MayRectification
