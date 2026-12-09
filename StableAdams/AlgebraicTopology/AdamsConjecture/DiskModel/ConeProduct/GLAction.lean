module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ConeProduct.ConeToSphere
public import StableAdams.AlgebraicTopology.SphericalFibration.GeneralLinear.GradedObjects
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.AdamsConjecture.SphereScheme.DPoints
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The analytic `GL` action on the realized disk models and the disk-to-sphere map

For the `(D, GL)` system (`PDGL`, block presentation `dglBlock`) in positive rank `m + 1`:

* `affHomeo_actA`, `punctHomeo_actU`: on analytic points the scheme actions of `GL_{m+1}` on `𝔸^{m+1}` and on
  `𝔸^{m+1} ∖ 0` are the row actions `v ↦ v M_g`, with `M_g = glPtMulEquiv g` (from the T-point formula
  `cd_actA`);
* **`actD_DPtHomeo`**: the degree-`s` action `actD` on the points of `D^{m+1}_s`, in the coordinates
  `* ⊔ ℂ^{m+1} ⊔ (SurjLab s × ℂ^{m+1} ∖ 0)` of `DPtHomeo`, fixes the basepoint and the labels and multiplies the
  vectors on the right by `M_g` (`dCoordAct`); `actAn_eq_symm` is the same for the analytic action `actAn`;
* `dSph n`: `DReal` (coend comparison and the identity-on-representatives bridge) back to the quotient model
  `M(ι)`, followed by `coneSph`; `dSph_dCoordAct`: equivariance on generators;
* **`dXr_actR`**: the realized object map `dXr m : X_{m+1} = |D^{m+1}(ℂ)^{an}| → (ℂ^{m+1})⁺` intertwines the
  realized action `actR` with `OnePoint.map (v ↦ v M_g)`; **`dXrHE`**: it is a homotopy equivalence; `dXr_ptR`: it
  sends the realized basepoint to `∞`;
* `glTI`: the group isomorphism `M ↦ (Mᵀ)⁻¹`; **`dSphX_actR`**: the map `dSphX m` into the sphere `𝕊^{m+1}`
  intertwines `actR` with the action `x · a = a⁻¹ x` through `g ↦ glTI (M_g)`.

The rank-zero object `X_0` is a point, as is `𝕊^0`. This file establishes the object level of the
disk-to-sphere comparison. It does not establish the action-category, nerve or realization comparison.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry StableAdams.AlgebraicPermutativeCategories MonoidalCategory CartesianMonoidalCategory Opposite GradedPermCat
open StableAdams.SimplicialSpaceRealization (MCone mcBase mcA mcU fwdFun)
open Topology StableAdams.ArithmeticFractureSquare.CompactTest

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.DiskSphere

variable {n : ℕ}

lemma ptCoord_eq_cd (x : Pt (affStr n)) : ptCoord n x = fun r => (Scheme.ΓSpecIso (.of ℂ)).hom (cd x.1 r) := rfl


/-- The matrix of an analytic point of `GL_n` read over any base whose structure map is the identity. -/
lemma glEquiv_pt_map (f : SpecC ⟶ SpecC) (hf : f = 𝟙 _) (g : Pt (glStr SpecC n))
    (hg : f = g.1 ≫ glStr SpecC n) :
    (glEquiv (Over.mk f) (Over.homMk g.1 hg.symm : Over.mk f ⟶ GLn SpecC n)).1.map
        (Scheme.ΓSpecIso (.of ℂ)).hom.hom = ((glPtMulEquiv n g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  subst hf
  rfl

/-- **The analytic row action on affine points**: `x · g = x M_g`. -/
theorem affHomeo_actA (x : Pt (affStr n)) (g : Pt (glStr SpecC n)) (h : x.1 ≫ pA SpecC n = g.1 ≫ glStr SpecC n) :
    affHomeo n (⟨pullback.lift x.1 g.1 h ≫ actA SpecC n, by
        rw [Category.assoc, actA_over, pullback.lift_fst_assoc]; exact x.2⟩ : Pt (affStr n)) =
      Matrix.vecMul (affHomeo n x) ((glPtMulEquiv n g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  rw [affHomeo, affPtCoordHomeomorph_apply, affPtCoordHomeomorph_apply, ptCoord_eq_cd, ptCoord_eq_cd]
  dsimp only
  rw [cd_actA x.1 g.1 h]
  funext j
  rw [RingHom.map_vecMul]
  rw [glEquiv_pt_map _ x.2 g h.symm.symm]
  rfl


/-- **The analytic row action on punctured points.** -/
theorem punctHomeo_actU (u : Pt (punctStr n)) (g : Pt (glStr SpecC n)) (h : u.1 ≫ pU SpecC n = g.1 ≫ glStr SpecC n) :
    ((punctHomeo n (⟨pullback.lift u.1 g.1 h ≫ actU SpecC n, by
        rw [Category.assoc, actU_over, pullback.lift_fst_assoc]; exact u.2⟩ : Pt (punctStr n)) : Fin n → ℂ)) =
      Matrix.vecMul (punctHomeo n u : Fin n → ℂ) ((glPtMulEquiv n g : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) := by
  rw [punctHomeo_incl, punctHomeo_incl]
  have e : (Pt.map (punctStr n) (puncturedOpens SpecC n).ι rfl (⟨pullback.lift u.1 g.1 h ≫ actU SpecC n, by
        rw [Category.assoc, actU_over, pullback.lift_fst_assoc]; exact u.2⟩ : Pt (punctStr n))) =
      ⟨pullback.lift (u.1 ≫ (puncturedOpens SpecC n).ι) g.1 (by rw [Category.assoc]; exact h) ≫ actA SpecC n, by
        rw [Category.assoc, actA_over, pullback.lift_fst_assoc, Category.assoc]; exact u.2⟩ := by
    apply Subtype.ext
    show (pullback.lift u.1 g.1 h ≫ actU SpecC n) ≫ (puncturedOpens SpecC n).ι = _
    rw [Category.assoc, actU_ι, lift_pbMap_assoc]
    exact congrArg (· ≫ actA SpecC n) (liftEq rfl (Category.comp_id _) _)
  rw [e]
  exact affHomeo_actA (Pt.map (punctStr n) (puncturedOpens SpecC n).ι rfl u) g _

lemma vecMul_ne_zero_of_unit {v : Fin n → ℂ} (hv : v ≠ 0) (M : GL (Fin n) ℂ) :
    Matrix.vecMul v (M : Matrix (Fin n) (Fin n) ℂ) ≠ 0 := by
  intro h
  apply hv
  have := congrArg (fun w => Matrix.vecMul w ((M⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)) h
  simpa [Matrix.vecMul_vecMul, ← Units.val_mul] using this

/-- The coordinate row action on `* ⊔ ℂⁿ ⊔ (SurjLab s × ℂⁿ ∖ 0)`. -/
def dCoordAct {s : SimplexCategory} (M : GL (Fin n) ℂ) : DCoord n s → DCoord n s
  | .inl u => .inl u
  | .inr (.inl a) => .inr (.inl (Matrix.vecMul a (M : Matrix (Fin n) (Fin n) ℂ)))
  | .inr (.inr (l, v)) => .inr (.inr (l, ⟨Matrix.vecMul (v : Fin n → ℂ) (M : Matrix (Fin n) (Fin n) ℂ),
      vecMul_ne_zero_of_unit v.2 M⟩))

variable {s : SimplexCategory}

lemma DPt_base_val : ((DPtHomeo n s).symm (.inl ())).1 = coprod.inl := splitPtHomeomorph_inl _

lemma DPt_end_val (a : Fin n → ℂ) :
    ((DPtHomeo n s).symm (.inr (.inl a))).1 = KA (B := SpecC) n s ((affHomeo n).symm a).1 := by
  show ((affHomeo n).symm a).1 ≫ coprod.inl ≫ coprod.inr = _
  rfl

lemma DPt_mixed_val (l : SurjLab s) (v : ({0}ᶜ : Set (Fin n → ℂ))) :
    ((DPtHomeo n s).symm (.inr (.inr (l, v)))).1 =
      KU (B := SpecC) n l.1 ((punctHomeo n).symm v).1 := by
  have h := (surjective_iff_mixed l.1).1 l.2
  rw [KU, lab_mixed n h.1 h.2]
  show (((punctHomeo n).symm v).1 ≫ Sigma.ι (fun _ : Mixed s => (puncturedOpens SpecC n : Scheme.{0}))
    ((mixedEquivSurj s).symm l)) ≫ coprod.inr ≫ coprod.inr = _
  simp only [Category.assoc]
  rfl


/-- The underlying morphism of the analytic action of `(D, GL)` in positive rank. -/
lemma actAn_val (m : ℕ) (y : PDGL.XP (m + 1) (op s)) (g : PDGL.GP (m + 1)) :
    (actAn y g).1 = pullback.lift y.1 g.1 (y.2.trans g.2.symm) ≫ actD SpecC (m + 1) s := rfl

/-- Generic: rewriting the first leg of a lift composed with `actD`. -/
lemma lift_actD_congr {m : ℕ} {y y' : SpecC ⟶ DTarget SpecC m s} (e : y = y') (g : SpecC ⟶ (GLn SpecC m).left)
    (h : y ≫ splitStr (σD SpecC m s) = g ≫ glStr SpecC m) :
    pullback.lift y g h ≫ actD SpecC m s = pullback.lift y' g (by rw [← e]; exact h) ≫ actD SpecC m s := by
  subst e; rfl

/-- **The scheme action of `GL_{m+1}` on analytic points of `D^{m+1}_s`, in coordinates**: the basepoint is fixed,
and the affine and punctured coordinates are multiplied on the right by the matrix of `g` (labels unchanged). -/
theorem actD_DPtHomeo (m : ℕ) (c : DCoord (m + 1) s) (g : Pt (glStr SpecC (m + 1)))
    (h : ((DPtHomeo (m + 1) s).symm c).1 ≫ splitStr (σD SpecC (m + 1) s) = g.1 ≫ glStr SpecC (m + 1)) :
    pullback.lift ((DPtHomeo (m + 1) s).symm c).1 g.1 h ≫ actD SpecC (m + 1) s =
      ((DPtHomeo (m + 1) s).symm (dCoordAct (glPtMulEquiv (m + 1) g) c)).1 := by
  rcases c with ⟨⟩ | a | ⟨l, v⟩
  · refine (lift_actD_congr DPt_base_val g.1 h).trans ?_
    refine (lift_actD_congr (Category.id_comp _).symm g.1 _).trans ?_
    refine (actD_base SpecC (m + 1) s (𝟙 SpecC) g.1 g.2.symm).trans ?_
    exact (Category.id_comp _).trans DPt_base_val.symm
  · refine (lift_actD_congr (DPt_end_val a) g.1 h).trans ?_
    refine (actD_KA _ g.1 ((((affHomeo (m + 1)).symm a).2).trans g.2.symm)).trans ?_
    refine Eq.trans ?_ (DPt_end_val _).symm
    congr 1
    have e := affHomeo_actA ((affHomeo (m + 1)).symm a) g
      ((((affHomeo (m + 1)).symm a).2).trans g.2.symm)
    rw [Homeomorph.apply_symm_apply] at e
    have e' : (affHomeo (m + 1)).symm (Matrix.vecMul a ((glPtMulEquiv (m + 1) g : GL (Fin (m + 1)) ℂ) : Matrix _ _ ℂ)) =
        ⟨pullback.lift ((affHomeo (m + 1)).symm a).1 g.1 ((((affHomeo (m + 1)).symm a).2).trans g.2.symm) ≫
          actA SpecC (m + 1), by rw [Category.assoc, actA_over, pullback.lift_fst_assoc]; exact ((affHomeo (m + 1)).symm a).2⟩ := by
      rw [Homeomorph.symm_apply_eq]; exact e.symm
    rw [e']
  · refine (lift_actD_congr (DPt_mixed_val l v) g.1 h).trans ?_
    refine (actD_KU _ _ g.1 ((((punctHomeo (m + 1)).symm v).2).trans g.2.symm)).trans ?_
    refine Eq.trans ?_ (DPt_mixed_val _ _).symm
    congr 1
    have e := punctHomeo_actU ((punctHomeo (m + 1)).symm v) g
      ((((punctHomeo (m + 1)).symm v).2).trans g.2.symm)
    rw [Homeomorph.apply_symm_apply] at e
    have e' : (punctHomeo (m + 1)).symm ⟨Matrix.vecMul (v : Fin (m + 1) → ℂ)
        ((glPtMulEquiv (m + 1) g : GL (Fin (m + 1)) ℂ) : Matrix _ _ ℂ),
          vecMul_ne_zero_of_unit v.2 (glPtMulEquiv (m + 1) g)⟩ =
        ⟨pullback.lift ((punctHomeo (m + 1)).symm v).1 g.1 ((((punctHomeo (m + 1)).symm v).2).trans g.2.symm) ≫
          actU SpecC (m + 1), by rw [Category.assoc, actU_over, pullback.lift_fst_assoc]; exact ((punctHomeo (m + 1)).symm v).2⟩ := by
      rw [Homeomorph.symm_apply_eq]
      exact Subtype.ext e.symm
    rw [e']


/-! ### The realized disk-to-sphere map -/

/-- The right multiplication `v ↦ v M` as a continuous linear automorphism of `ℂⁿ`. -/
def rowLin (M : GL (Fin n) ℂ) : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ) :=
  LinearEquiv.toContinuousLinearEquiv
    { toFun := fun v => Matrix.vecMul v (M : Matrix (Fin n) (Fin n) ℂ)
      invFun := fun v => Matrix.vecMul v ((M⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ)
      map_add' := fun v w => Matrix.add_vecMul _ v w
      map_smul' := fun c v => Matrix.smul_vecMul c v _
      left_inv := fun v => by simp [Matrix.vecMul_vecMul]
      right_inv := fun v => by simp [Matrix.vecMul_vecMul] }

@[simp] lemma rowLin_apply (M : GL (Fin n) ℂ) (v : Fin n → ℂ) :
    rowLin M v = Matrix.vecMul v (M : Matrix (Fin n) (Fin n) ℂ) := by
  rfl

/-- **The realized disk-to-sphere map** `|Dⁿ(ℂ)^{an}| → (ℂⁿ)⁺`: `DReal` (coend comparison and the
identity-on-representatives bridge), back to the quotient model `M(ι)`, then `coneSph`. -/
def dSph (n : ℕ) : C(StableAdams.SimplicialSpaceRealization.Qk (Dover SpecC n).ptSimp, OnePoint (Fin n → ℂ)) :=
  (coneSph (n := n)).comp ((mconeHomeo (punctIncl n)).symm.continuous.comp (DReal n).continuous |> fun h => ⟨_, h⟩)

lemma dSph_mk (s : SimplexCategory) (x : (Dover SpecC n).ptSimp.obj (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    dSph n (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s x t)) =
      coneSph (fwdFun (punctIncl n) s (DConeHomeo n s x, t)) := by
  show coneSph ((mconeHomeo (punctIncl n)).symm (DReal n _)) = _
  rw [DReal_mk, Homeomorph.symm_apply_apply]

/-- **Equivariance of `dSph` on generators, in coordinates**: the realized point of the coordinate-acted simplex is the
image under `v ↦ v M` of the realized point. -/
theorem dSph_dCoordAct (s : SimplexCategory) (M : GL (Fin n) ℂ) (c : DCoord n s) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    dSph n (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s ((DPtHomeo n s).symm (dCoordAct M c)) t)) =
      OnePoint.map (rowLin M) (dSph n (WithGeneratedByTopology.equiv.symm
        (StableAdams.SimplicialSpaceRealization.mk s ((DPtHomeo n s).symm c) t))) := by
  rw [dSph_mk, dSph_mk, DConeHomeo_symm, DConeHomeo_symm]
  refine Eq.trans ?_ (coneSph_lin (rowLin M) _)
  congr 1
  rcases c with ⟨⟩ | a | ⟨l, v⟩ <;> rfl

/-- **The realized object map** `X_{m+1} = |D^{m+1}(ℂ)^{an}| → (ℂ^{m+1})⁺` of the `(D, GL)` system. -/
def dXr (m : ℕ) : C(dglBlock.Xr (m + 1), OnePoint (Fin (m + 1) → ℂ)) := dSph (m + 1)

/-- The analytic action on points of `D^{m+1}_s` is the coordinate row action. -/
lemma actAn_eq_symm (m : ℕ) {s : SimplexCategory} (x : PDGL.XP (m + 1) (op s)) (g : PDGL.GP (m + 1)) :
    (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from actAn x g) =
      (DPtHomeo (m + 1) s).symm (dCoordAct (glPtMulEquiv (m + 1) g)
        (DPtHomeo (m + 1) s (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from x))) := by
  apply Subtype.ext
  have hx : (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from x) =
      (DPtHomeo (m + 1) s).symm (DPtHomeo (m + 1) s (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from x)) :=
    ((DPtHomeo (m + 1) s).symm_apply_apply _).symm
  refine (lift_actD_congr (congrArg Subtype.val hx) g.1 (x.2.trans g.2.symm)).trans ?_
  exact actD_DPtHomeo m _ g _

/-- **`dXr` is equivariant**: `h(x · g) = h(x) M_g` (the analytic `GL_{m+1}(ℂ)` row action on `|D^{m+1}|`,
`actR`, against the linear action `v ↦ v M_g` on `(ℂ^{m+1})⁺`). -/
theorem dXr_actR (m : ℕ) (x : dglBlock.Xr (m + 1)) (g : PDGL.GP (m + 1)) :
    dXr m (dglBlock.actR (m + 1) x g) = OnePoint.map (rowLin (glPtMulEquiv (m + 1) g)) (dXr m x) := by
  obtain ⟨s, y, t, rfl⟩ := dglBlock.mkR_surjective x
  rw [BlockPres.actR_mk]
  show dSph (m + 1) (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s
      (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from actAn y g) t)) =
    OnePoint.map _ (dSph (m + 1) (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk s
      (show (Dover SpecC (m + 1)).ptSimp.obj (op s) from y) t)))
  rw [actAn_eq_symm, dSph_dCoordAct, Homeomorph.symm_apply_apply]

/-! ### Matching the sphere action `x · a = a⁻¹ x` -/

/-- The transpose-inverse `M ↦ (Mᵀ)⁻¹`, a group isomorphism of `GL_n(ℂ)`. -/
def glTI (n : ℕ) : GL (Fin n) ℂ ≃* GL (Fin n) ℂ where
  toFun M := ⟨((M⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).transpose, (M : Matrix (Fin n) (Fin n) ℂ).transpose,
    by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]⟩
  invFun M := ⟨((M⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).transpose, (M : Matrix (Fin n) (Fin n) ℂ).transpose,
    by rw [← Matrix.transpose_mul, ← Units.val_mul, mul_inv_cancel, Units.val_one, Matrix.transpose_one],
    by rw [← Matrix.transpose_mul, ← Units.val_mul, inv_mul_cancel, Units.val_one, Matrix.transpose_one]⟩
  left_inv M := Units.ext (by
    show ((⟨_, _, _, _⟩ : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ).val.transpose = M.val
    rw [Units.inv_mk, Matrix.transpose_transpose])
  right_inv M := Units.ext (by
    show ((⟨_, _, _, _⟩ : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ).val.transpose = M.val
    rw [Units.inv_mk, Matrix.transpose_transpose])
  map_mul' M N := Units.ext (by
    show (((M * N)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ).transpose =
      ((M⁻¹ : GL (Fin n) ℂ) : Matrix _ _ ℂ).transpose * ((N⁻¹ : GL (Fin n) ℂ) : Matrix _ _ ℂ).transpose
    rw [mul_inv_rev, Units.val_mul, Matrix.transpose_mul])

lemma glTI_inv_val (M : GL (Fin n) ℂ) :
    (((glTI n M)⁻¹ : GL (Fin n) ℂ) : Matrix (Fin n) (Fin n) ℂ) = (M : Matrix (Fin n) (Fin n) ℂ).transpose := by
  show ((⟨_, _, _, _⟩ : GL (Fin n) ℂ)⁻¹ : GL (Fin n) ℂ).val = _
  rw [Units.inv_mk]

/-- `OnePoint.map (v ↦ v M) = compactAct ((glTI M)⁻¹)`: the row action is the sphere action through `glTI`. -/
lemma map_rowLin_eq (M : GL (Fin n) ℂ) (x : OnePoint (Fin n → ℂ)) :
    OnePoint.map (rowLin M) x = StableAdams.ConnectiveComplexKTheory.compactAct ((glTI n M)⁻¹) x := by
  induction x using OnePoint.rec with
  | infty => rfl
  | coe v =>
    rw [StableAdams.ConnectiveComplexKTheory.compactAct_coe, glTI_inv_val, Matrix.mulVec_transpose]
    rfl

/-- **The realized object map into the sphere** `𝕊^{m+1}`. -/
def dSphX (m : ℕ) : C(dglBlock.Xr (m + 1), StableAdams.ConnectiveComplexKTheory.Graded.SphX (m + 1)) :=
  ⟨fun x => (StableAdams.ConnectiveComplexKTheory.Graded.sphXHomeo (Nat.succ_pos m)).symm (dXr m x),
    (StableAdams.ConnectiveComplexKTheory.Graded.sphXHomeo (Nat.succ_pos m)).symm.continuous.comp (dXr m).continuous⟩

/-- **`dSphX` intertwines the realized `GL_{m+1}` action with the sphere action** `x · a = a⁻¹ x`, through
the group isomorphism `g ↦ (M_gᵀ)⁻¹`. -/
theorem dSphX_actR (m : ℕ) (x : dglBlock.Xr (m + 1)) (g : PDGL.GP (m + 1)) :
    dSphX m (dglBlock.actR (m + 1) x g) =
      StableAdams.ConnectiveComplexKTheory.Graded.actX (dSphX m x) (glTI (m + 1) (glPtMulEquiv (m + 1) g)) := by
  apply Subtype.ext
  show dXr m (dglBlock.actR (m + 1) x g) = StableAdams.ConnectiveComplexKTheory.compactAct _ (dXr m x)
  rw [dXr_actR, map_rowLin_eq]

/-! ### Homotopy equivalence and basepoint -/

/-- **`dXr` is a homotopy equivalence** `|D^{m+1}(ℂ)^{an}| ≃ₕ (ℂ^{m+1})⁺` (homeomorphic to `M(ι)`, then
`coneSphHE`). -/
def dXrHE (m : ℕ) : ContinuousMap.HomotopyEquiv (dglBlock.Xr (m + 1)) (OnePoint (Fin (m + 1) → ℂ)) :=
  ((DReal (m + 1)).trans (mconeHomeo (punctIncl (m + 1))).symm).toHomotopyEquiv.trans (coneSphHE (n := m + 1))

theorem dXrHE_toFun (m : ℕ) : (dXrHE m).toFun = dXr m := rfl

/-- The realized basepoint of `X_{m+1}` goes to `∞`. -/
theorem dXr_ptR (m : ℕ) : dXr m (dglBlock.ptR (m + 1)) = OnePoint.infty := by
  have e : (show (Dover SpecC (m + 1)).ptSimp.obj (op (SimplexCategory.mk 0)) from PDGL.ptAn (m + 1) _) =
      (DPtHomeo (m + 1) (SimplexCategory.mk 0)).symm (Sum.inl ()) :=
    Subtype.ext (coneCoordHomeo_base _).symm
  show dSph (m + 1) (WithGeneratedByTopology.equiv.symm (StableAdams.SimplicialSpaceRealization.mk _
    (show (Dover SpecC (m + 1)).ptSimp.obj (op (SimplexCategory.mk 0)) from PDGL.ptAn (m + 1) _) _)) = _
  rw [e, dSph_mk, DConeHomeo_symm]
  rfl

end StableAdams.ArithmeticFractureSquare.DiskSphere
