module

public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.RowsPointedMaps
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.ObjectCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory.Graded
open StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay Opposite Topology

/-!
# The realized pointed May map at a singleton fibre, in realized coordinates

* `castHomeo_comp`, `mkR_cast`, `sEnum_blockSlot_symm` (generic);
* `xc_Fd_single`: `F_d` on the singleton coordinates `xc` (from `yOf_Fd_single`);
* `grade_single`, **`yx_fdQ`**: when `d⁻¹{v} = {u}`, the `v`-th realized singleton coordinate
  (`B.oIFiber`, `yx`) of `|F_d|(y)` is the `u`-th realized singleton coordinate of `y`, cast along
  `I u = μ_I(d⁻¹{v})` — proved on coend generators (`qk_induction`, `oIFiber_mk`, `oiPtHomeo_snd`).

This is the object half of the realized coordinate formula needed for the Γ-naturality of the D-side
comparison `cmpDHFun` against the singleton projections `rigidProjGL`.
-/

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.FdCoord

variable {P : GradedPermCat (Over SpecC)} (B : BlockPres P) (hG : GroupConds P)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

theorem castHomeo_comp {a b c : ℕ} (h₁ : a = b) (h₂ : b = c) (z : B.Xr a) :
    castHomeo B.Xr h₂ (castHomeo B.Xr h₁ z) = castHomeo B.Xr (h₁.trans h₂) z := by
  subst h₁ h₂; rfl

theorem mkR_cast (s : SimplexCategory) {a b : ℕ} (e : a = b) (Y : 𝟙_ (Over SpecC) ⟶ P.Xs (op s) a)
    (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    B.mkR s ((ptE _).symm (Y ≫ eqToHom (congrArg (fun r => P.Xs (op s) r) e))) t =
      castHomeo B.Xr e (B.mkR s ((ptE _).symm Y) t) := by
  subst e; simp only [eqToHom_refl, Category.comp_id]; rfl

theorem sEnum_blockSlot_symm {n : ℕ} (v : Fin n) :
    sEnum Finset.univ ((blockSlot n).symm (slotEquiv n v)) = v := by
  rw [sEnum_univ]
  ext
  simp only [blockSlot, Equiv.symm_trans_apply, Equiv.symm_apply_apply, Fin.val_cast, finCongr_symm,
    finCongr_apply]

/-- **`F_d` on singleton coordinates**, in `xc` form. -/
theorem xc_Fd_single {s : SimplexCategoryᵒᵖ} {T : Over SpecC} {m n : ℕ} {I : Fin m → ℕ} (d : PtMap m n)
    (o : T ⟶ P.OI I s) (k : Fin (Finset.univ : Finset (Fin n)).card) (k₀ : Fin (Finset.univ : Finset (Fin m)).card)
    (hd : d.pre {sEnum Finset.univ k} = {sEnum Finset.univ k₀}) :
    (o ≫ Fd P s I d) ≫ P.xc (imgGrading I d) s Finset.univ k =
      (o ≫ P.xc I s Finset.univ k₀) ≫ eqToHom (congrArg (fun r => P.Xs s r)
        (show I (sEnum Finset.univ k₀) = imgGrading I d (sEnum Finset.univ k) by
          rw [imgGrading, hd]; exact muI_singleton _)) := by
  rw [← yOf_sEnum, ← yOf_sEnum, yOf_Fd_single d o _ _ hd]

theorem grade_single {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (v : Fin n) (u : Fin m) (hd : d.pre {v} = {u}) :
    gradeOf I (slotEquiv m u) = gradeOf (imgGrading I d) (slotEquiv n v) := by
  simp only [gradeOf, Equiv.symm_apply_apply, imgGrading, hd]
  exact muI_singleton u

set_option maxHeartbeats 4000000 in
/-- **The realized May map at a singleton fibre**: when `d⁻¹{v} = {u}`, the `v`-th realized singleton coordinate of
`|F_d|(y)` is the `u`-th realized singleton coordinate of `y`. -/
theorem yx_fdQ {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (v : Fin n) (u : Fin m) (hd : d.pre {v} = {u})
    (y : OIQ P I) :
    yx (B.RR hG) n (gradeOf (imgGrading I d)) (B.oIFiber hG (imgGrading I d) (fdQ I d y)) (slotEquiv n v) =
      castHomeo B.Xr (grade_single I d v u hd)
        (yx (B.RR hG) m (gradeOf I) (B.oIFiber hG I y) (slotEquiv m u)) := by
  induction y using StableAdams.ConnectiveComplexKTheory.TopReal.qk_induction with
  | h s o t =>
  have e0 : fdQ I d (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
        (ptFunctor.map ((fdSO P I d).app (op s)) o) t) := rfl
  rw [e0]
  erw [StableAdams.AlgebraicPermutativeCategories.BlockPres.oIFiber_mk, StableAdams.AlgebraicPermutativeCategories.BlockPres.oIFiber_mk]
  change castHomeo B.Xr (rI_slot _ _) (B.mkR s ((oiPtHomeo (imgGrading I d) (op s) _).2 _) t) =
    castHomeo B.Xr _ (castHomeo B.Xr (rI_slot _ _) (B.mkR s ((oiPtHomeo I (op s) o).2 _) t))
  have hv := sEnum_blockSlot_symm v
  have hu := sEnum_blockSlot_symm u
  have hd' : d.pre {sEnum Finset.univ ((blockSlot n).symm (slotEquiv n v))} =
      {sEnum Finset.univ ((blockSlot m).symm (slotEquiv m u))} := by rw [hv, hu]; exact hd
  have e : I (sEnum Finset.univ ((blockSlot m).symm (slotEquiv m u))) =
      imgGrading I d (sEnum Finset.univ ((blockSlot n).symm (slotEquiv n v))) := by
    rw [imgGrading, hd']; exact muI_singleton _
  have hx := xc_Fd_single d (ptE _ o) _ _ hd'
  have h1 : (oiPtHomeo (imgGrading I d) (op s) (ptFunctor.map ((fdSO P I d).app (op s)) o)).2
      ((blockSlot n).symm (slotEquiv n v)) =
      (ptE _).symm ((ptE _ o ≫ P.xc I (op s) Finset.univ ((blockSlot m).symm (slotEquiv m u))) ≫
        eqToHom (congrArg (fun r => P.Xs (op s) r) e)) :=
    (oiPtHomeo_snd _ _ _).trans (congrArg (ptE _).symm hx)
  have h2 : (oiPtHomeo I (op s) o).2 ((blockSlot m).symm (slotEquiv m u)) =
      (ptE _).symm (ptE _ o ≫ P.xc I (op s) Finset.univ ((blockSlot m).symm (slotEquiv m u))) :=
    oiPtHomeo_snd _ _ _
  calc _ = castHomeo B.Xr (rI_slot _ _) (B.mkR s ((ptE _).symm ((ptE _ o ≫
            P.xc I (op s) Finset.univ ((blockSlot m).symm (slotEquiv m u))) ≫
              eqToHom (congrArg (fun r => P.Xs (op s) r) e))) t) :=
        congrArg (fun z => castHomeo B.Xr (rI_slot _ _) (B.mkR s z t)) h1
    _ = castHomeo B.Xr (rI_slot _ _) (castHomeo B.Xr e (B.mkR s ((ptE _).symm (ptE _ o ≫
            P.xc I (op s) Finset.univ ((blockSlot m).symm (slotEquiv m u)))) t)) :=
        congrArg (castHomeo B.Xr (rI_slot _ _)) (mkR_cast B s e _ t)
    _ = castHomeo B.Xr (e.trans (rI_slot _ _))
          (B.mkR s ((oiPtHomeo I (op s) o).2 ((blockSlot m).symm (slotEquiv m u))) t) :=
        (castHomeo_comp B _ _ _).trans (congrArg (fun z => castHomeo B.Xr (e.trans (rI_slot _ _)) (B.mkR s z t)) h2.symm)
    _ = _ := (castHomeo_comp B _ _ _).symm

end StableAdams.ArithmeticFractureSquare.FdCoord
