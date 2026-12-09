module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GLMayModel.MayLabel
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.SegalProjection.RealizedCoordinate
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.RigidRealization.Naturality
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized May object at an arbitrary fibre

For the realized May model of a graded permutative category with block presentation:

* `xR y u`: the `u`-th realized singleton coordinate of `y`, in rank `I u`; `xR_mk` on coend generators;
* `rkWR`: the realized ordered tensor `x_{u₁} ⊗ (x_{u₂} ⊗ (⋯ ⊗ (x_{u_k} ⊗ ∗)))` along a list (`rkW`);
* `cFullR y A`: the realized comparison coordinate at `A` (`1` when `|A| ≤ 1`);
* **`xR_fdQ`**: the `v`-th realized singleton coordinate of `|F_d|(y)` is
  `(⊗_{u ∈ d⁻¹{v}} x_u(y)) · c_{d⁻¹{v}}(y)` in the sorted order of the fibre (`Fd_sing`, `objPt`),
  for every fibre (empty, singleton, at least two points).
-/

open CategoryTheory AlgebraicGeometry Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.GradedTPC StableAdams.AlgebraicPermutativeCategories
  StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.AlgebraMay StableAdams.ConnectiveComplexKTheory.AlgebraMay.RealizedMay
open StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.AlgebraicPermutativeCategories.BlockPres StableAdams.ConnectiveComplexKTheory.Graded StableAdams.ConnectiveComplexKTheory.ForwardMay
  CartesianMonoidalCategory MonObj StableAdams.ArithmeticFractureSquare.FdCoord

open scoped Simplicial MonoidalCategory

noncomputable section

namespace StableAdams.SectionedFibrationClassification.FracQ

variable {P : StableAdams.AlgebraicPermutativeCategories.GradedPermCat (Over SpecC)} {n m : ℕ} (I : Fin m → ℕ) (d : StableAdams.AlgebraicPermutativeCategories.PtMap m n)
  (B : StableAdams.AlgebraicPermutativeCategories.BlockPres P) (hG : StableAdams.AlgebraicPermutativeCategories.GroupConds P)
  [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)]

theorem gradeOf_slot (u : Fin m) : gradeOf I (slotEquiv m u) = I u := by
  simp only [gradeOf, Equiv.symm_apply_apply]

/-- The `u`-th realized singleton coordinate, in rank `I u`. -/
def xR (y : OIQ P I) (u : Fin m) : B.Xr (I u) :=
  castHomeo B.Xr (gradeOf_slot I u) (yx (B.RR hG) m (gradeOf I) (B.oIFiber hG I y) (slotEquiv m u))

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem castHomeo_dep {a : Fin m → ℕ} (f : ∀ w, B.Xr (a w)) {w w' : Fin m} (h : w = w') (e : a w = a w') :
    castHomeo B.Xr e (f w) = f w' := by
  subst h; rfl

set_option maxHeartbeats 4000000 in
/-- The realized singleton coordinate on coend generators. -/
theorem xR_mk (s : SimplexCategory) (o : Pt (P.OIS I (op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s)
    (u : Fin m) :
    xR I B hG (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) u =
      B.mkR s ((ptE _).symm (yOf (ptE _ o) u)) t := by
  unfold xR
  erw [StableAdams.AlgebraicPermutativeCategories.BlockPres.oIFiber_mk]
  change castHomeo B.Xr (gradeOf_slot I u) (castHomeo B.Xr (rI_slot _ _)
    (B.mkR s ((oiPtHomeo I (op s) o).2 ((blockSlot m).symm (slotEquiv m u))) t)) = _
  rw [castHomeo_comp B, oiPtHomeo_snd]
  have hk := sEnum_blockSlot_symm u
  refine Eq.trans ?_ (castHomeo_dep B (a := I) (fun w => B.mkR s ((ptE _).symm (yOf (ptE _ o) w)) t) hk
    ((rI_slot I (slotEquiv m u)).trans (gradeOf_slot I u)))
  rw [yOf_sEnum]

/-- The realized ordered tensor along a list (`rkW`). -/
def rkWR (x : ∀ u, B.Xr (I u)) (L : List (Fin m)) : B.Xr (lr I L) :=
  match L with
  | List.nil => B.ptR 0
  | List.cons u L => B.tXR (I u) (lr I L) (x u) (rkWR x L)

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem rkWR_mk (s : SimplexCategory) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) (y : ∀ u, 𝟙_ (Over SpecC) ⟶ P.Xs (op s) (I u)) :
    ∀ L : List (Fin m), rkWR I B (fun u => B.mkR s ((ptE _).symm (y u)) t) L = B.mkR s ((ptE _).symm (rkW y L)) t := by
  intro L
  induction L with
  | nil =>
    change B.ptR 0 = _
    rw [B.ptR_eq 0 s t]
    congr 1
  | cons u L ih =>
    change B.tXR (I u) (lr I L) _ (rkWR I B _ L) = _
    rw [ih, BlockPres.tXR_mk]
    congr 1

/-- The realized comparison coordinate at `A` (`1` when `A` has fewer than two points). -/
def cFullR (y : OIQ P I) (A : Finset (Fin m)) : P.GP (lr I (sl A)) :=
  if h : 2 ≤ A.card then ccA I B hG y ⟨A, h⟩ else 1

theorem cFullR_mk (s : SimplexCategory) (o : Pt (P.OIS I (op s) Finset.univ).hom) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s)
    (A : Finset (Fin m)) :
    ptE _ (cFullR I B hG (WithGeneratedByTopology.equiv.symm
      (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P I Finset.univ)) s o t)) A) = cFull (ptE _ o) A := by
  unfold cFullR cFull
  by_cases h : 2 ≤ A.card
  · simp only [h, ↓reduceDIte]
    exact (cOf_ccA I B hG s o t ⟨A, h⟩).symm
  · simp only [h, ↓reduceDIte]
    exact ptHomEquiv_one _

omit [∀ i s, LocallyCompactSpace (P.XP i s)] [∀ i s, T2Space (P.XP i s)]
  [∀ i, LocallyCompactSpace (P.GP i)] [∀ i, T2Space (P.GP i)] in
theorem mkR_castHomeo (s : SimplexCategory) {a b : ℕ} (e : a = b) (x : P.XP a (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    castHomeo B.Xr e (B.mkR s x t) = B.mkR s ((ptE _).symm (ptE _ x ≫ eqToHom (congrArg (fun r => P.Xs (op s) r) e))) t := by
  subst e
  simp only [eqToHom_refl, Category.comp_id, Equiv.symm_apply_apply]
  rfl

set_option maxHeartbeats 8000000 in
/-- **The realized May object at an arbitrary fibre**: the `v`-th realized singleton coordinate of `|F_d|(y)` is the
ordered tensor of the fibre coordinates of `y`, acted on by the comparison coordinate of the fibre. -/
theorem xR_fdQ (y : OIQ P I) (v : Fin n) :
    xR (imgGrading I d) B hG (fdQ I d y) v =
      castHomeo B.Xr (lr_sl I (d.pre {v}))
        (B.actR _ (rkWR I B (xR I B hG y) (sl (d.pre {v}))) (cFullR I B hG y (d.pre {v}))) := by
  induction y using StableAdams.ConnectiveComplexKTheory.TopReal.qk_induction with
  | h s o t =>
  have e0 : fdQ I d (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t)) =
      WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk (Z := anSO (OIsimp P (imgGrading I d) Finset.univ)) s
        (ptFunctor.map ((fdSO P I d).app (op s)) o) t) := rfl
  rw [e0]
  refine (xR_mk (imgGrading I d) B hG s _ t v).trans ?_
  have hx : xR I B hG (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s o t)) =
      fun u => B.mkR s ((ptE _).symm (yOf (ptE _ o) u)) t := funext fun u => xR_mk I B hG s o t u
  rw [hx, rkWR_mk I B s t, BlockPres.actR_mk, mkR_castHomeo]
  congr 1
  apply (ptE _).injective
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, ptFunctor_map_pt]
  change yOf (ptE _ o ≫ Fd P (op s) I d) v = _
  erw [Fd_sing]
  unfold objPt
  unfold actAn
  erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply, cFullR_mk]
  rfl

end StableAdams.SectionedFibrationClassification.FracQ
