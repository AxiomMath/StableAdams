module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Morphism.RankPreservingFunctor
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Teichmüller map of `O_I`-points in coordinates

The maps `teichOI`, `teichOK` induced by the Teichmüller strict functor `teichPF` on the points
of the fixed-grading models `O_I` and `O_I × K_I` are the coordinate Teichmüller maps: `ι` on every
singleton sphere coordinate and the multiplicative Teichmüller character on every comparison and arrow
label (`teichOIc`, `teichOKc`; `teichOI_eq`, `teichOK_eq`). Hence the coordinate maps commute with every
May map: `teichOIc_Fd`, `teichOKc_Φd`, `tK_Hd`. Along the way: `teichOKc_act` (equivariance).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.StrictPermCat StableAdams.AlgebraicPermutativeCategories.GradedPermCat
  StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 2000000

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (s : SimplexCategoryᵒᵖ)

/-- The Teichmüller map of `X^r`-points. -/
def tXp (r : ℕ) (y : TF (Fqbar q) ⟶ PZ.Xs s r) : TF ℂ ⟶ PZ.Xs s r :=
  XPts ℂ r s (mIota E r s ((XPts (Fqbar q) r s).symm y))

/-- The Teichmüller map of `G_r`-points. -/
def tGp (r : ℕ) (c : TF (Fqbar q) ⟶ PZ.G r) : TF ℂ ⟶ PZ.G r :=
  Gpts ℂ r (normalizerMap E.teich ((Gpts (Fqbar q) r).symm c))

lemma tGp_cast {r r' : ℕ} (h : r = r') (c : TF (Fqbar q) ⟶ PZ.G r) :
    tGp E r' (c ≫ eqToHom (congrArg PZ.G h)) = tGp E r c ≫ eqToHom (congrArg PZ.G h) := by
  subst h; simp

theorem teichPF_rkO' (r : ℕ) (y : TF (Fqbar q) ⟶ PZ.Xs s r) :
    (teichPF E s).obj (rkO r y) = rkO r (tXp E s r y) := teichPF_rkO E s r y

theorem teichPF_rkM (r : ℕ) (a : TF (Fqbar q) ⟶ PZ.Xs s r) (c : TF (Fqbar q) ⟶ PZ.G r) :
    (teichPF E s).map (rkM r (lift a c)) = rkM r (lift (tXp E s r a) (tGp E r c)) := by
  conv_lhs => rw [← (XPts (Fqbar q) r s).apply_symm_apply a, ← (Gpts (Fqbar q) r).apply_symm_apply c]
  rw [rkM_mPt]
  exact (tMor_mPt E s r _ _).trans (rkM_mPt s r _ _).symm

variable {m : ℕ} {I : Fin m → ℕ}

theorem rkW_teich (y : ∀ u, TF (Fqbar q) ⟶ PZ.Xs s (I u)) (L : List (Fin m)) :
    rkW (fun u => tXp E s (I u) (y u)) L = tXp E s (lr I L) (rkW y L) := by
  apply rkO_injective
  rw [← wT_rkW, ← teichPF_rkO', ← wT_rkW, StrictPermFunctor.obj_wT]
  congr 1
  funext t
  exact (teichPF_rkO' E s _ _).symm

variable (I) in
/-- **The coordinate Teichmüller map of `O_I`-points**: `ι` on every singleton coordinate, `teich` on
every comparison coordinate. -/
def teichOIc (o : TF (Fqbar q) ⟶ PZ.OI I s) : TF ℂ ⟶ PZ.OI I s :=
  OIEquiv (fun u => tXp E s (I u) (yOf o u), fun A => tGp E _ (cOf o A))

theorem fixedObEquiv_symm_teich (o : TF (Fqbar q) ⟶ PZ.OI I s) :
    ((fixedObEquiv PZ s (TF ℂ) I).symm (teichOIc E s I o)).1 =
      MayOb.map m (teichPF E s) ((fixedObEquiv PZ s (TF (Fqbar q)) I).symm o).1 := by
  rw [fixedObEquiv_symm_val, fixedObEquiv_symm_val, MayCoord.toOb_map]
  congr 1
  have hy : yOf (teichOIc E s I o) = fun u => tXp E s (I u) (yOf o u) := by
    rw [yOf, teichOIc, Equiv.symm_apply_apply]
  have hc : ∀ A, cOf (teichOIc E s I o) A = tGp E _ (cOf o A) := fun A => by
    rw [cOf, teichOIc, Equiv.symm_apply_apply]
  refine MayCoord.ext' (funext fun u => ?_) (funext fun A => ?_)
  · show rkO (I u) (yOf (teichOIc E s I o) u) = (teichPF E s).obj (rkO (I u) (yOf o u))
    rw [teichPF_rkO', hy]
  · show extE (rkX (yOf (teichOIc E s I o))) (cArr (teichOIc E s I o)) A =
      (teichPF E s).map (extE (rkX (yOf o)) (cArr o) A)
    unfold extE
    split_ifs with h
    · rw [cArr_val, cArr_val, teichPF_rkM, hc, tGp_cast E (lr_sl I _).symm, hy, rkW_teich]
    · rw [(teichPF E s).map_ident, StrictPermFunctor.obj_wT, hy]
      congr 2
      funext t
      exact (teichPF_rkO' E s _ _).symm

/-- **The Teichmüller strict functor on `O_I`-points is the coordinate Teichmüller map.** -/
theorem teichOI_eq (o : TF (Fqbar q) ⟶ PZ.OI I s) : teichOI E s I o = teichOIc E s I o := by
  apply (fixedObEquiv PZ s (TF ℂ) I).symm.injective
  rw [teichOI, oiMap, Equiv.symm_apply_apply]
  exact Subtype.ext (fixedObEquiv_symm_teich E s o).symm

/-- **May naturality of the coordinate Teichmüller map.** -/
theorem teichOIc_Fd {n : ℕ} (d : PtMap m n) (o : TF (Fqbar q) ⟶ PZ.OI I s) :
    teichOIc E s (imgGrading I d) (o ≫ Fd PZ s I d) = teichOIc E s I o ≫ Fd PZ s I d := by
  rw [← teichOI_eq, ← teichOI_eq, teichOI_Fd]

/-! ### Arrows -/

lemma yOf_teich (o : TF (Fqbar q) ⟶ PZ.OI I s) (u : Fin m) : yOf (teichOIc E s I o) u = tXp E s (I u) (yOf o u) := by
  rw [yOf, teichOIc, Equiv.symm_apply_apply]

lemma cOf_teich (o : TF (Fqbar q) ⟶ PZ.OI I s) (A : CompSub m) : cOf (teichOIc E s I o) A = tGp E _ (cOf o A) := by
  rw [cOf, teichOIc, Equiv.symm_apply_apply]

lemma tGp_mul (r : ℕ) (a b : TF (Fqbar q) ⟶ PZ.G r) : tGp E r (a * b) = tGp E r a * tGp E r b := by
  simp only [tGp, map_mul]

theorem tXp_act (r : ℕ) (y : TF (Fqbar q) ⟶ PZ.Xs s r) (g : TF (Fqbar q) ⟶ PZ.G r) :
    tXp E s r (lift y g ≫ (PZ.act r s).act) = lift (tXp E s r y) (tGp E r g) ≫ (PZ.act r s).act := by
  obtain ⟨v, rfl⟩ := (XPts (Fqbar q) r s).surjective y
  obtain ⟨x, rfl⟩ := (Gpts (Fqbar q) r).surjective g
  simp only [tXp, tGp, XPts_act, Equiv.symm_apply_apply, MulEquiv.symm_apply_apply, mIota_mAct]

variable (I) in
/-- The Teichmüller map of `K_I`-points: `teich` on every label. -/
def tK (k : TF (Fqbar q) ⟶ PZ.KI I) : TF ℂ ⟶ PZ.KI I :=
  lift (finLift _ fun u => tGp E (I u) (k ≫ PZ.gc I u)) (HIEquiv.symm fun A => tGp E _ (HIEquiv (k ≫ PZ.hc I) A))

lemma tK_gc (k : TF (Fqbar q) ⟶ PZ.KI I) (u : Fin m) : tK E I k ≫ PZ.gc I u = tGp E (I u) (k ≫ PZ.gc I u) := by
  rw [tK, gc, lift_fst_assoc, finLift_π]

lemma tK_hc (k : TF (Fqbar q) ⟶ PZ.KI I) (A : CompSub m) :
    HIEquiv (tK E I k ≫ PZ.hc I) A = tGp E _ (HIEquiv (k ≫ PZ.hc I) A) := by
  rw [tK, hc, lift_snd, Equiv.apply_symm_apply]

variable (I) in
/-- **The coordinate Teichmüller map of `O_I × K_I`-points.** -/
def teichOKc (p : TF (Fqbar q) ⟶ PZ.OI I s ⊗ PZ.KI I) : TF ℂ ⟶ PZ.OI I s ⊗ PZ.KI I :=
  lift (teichOIc E s I (p ≫ fst _ _)) (tK E I (p ≫ snd _ _))

/-- The coordinate Teichmüller map is equivariant for the right actions on `O_I`. -/
theorem teichOKc_act (p : TF (Fqbar q) ⟶ PZ.OI I s ⊗ PZ.KI I) :
    teichOKc E s I p ≫ PZ.actMap I s Finset.univ = teichOIc E s I (p ≫ PZ.actMap I s Finset.univ) := by
  have hp : p ≫ PZ.actMap I s Finset.univ = lift (p ≫ fst _ _) (p ≫ snd _ _) ≫ PZ.actMap I s Finset.univ := by
    rw [lift_fst_snd_comp]
  rw [hp, teichOKc]
  apply OIEquiv.symm.injective
  refine Prod.ext (funext fun u => ?_) (funext fun A => ?_)
  · show yOf _ u = yOf _ u
    rw [yOf_act, yOf_teich, yOf_teich, yOf_act, tK_gc, tXp_act]
  · show cOf _ A = cOf _ A
    rw [cOf_act, cOf_teich, cOf_teich, cOf_act, tK_hc, tGp_mul]

theorem fixedMorEquiv_symm_teich (p : TF (Fqbar q) ⟶ PZ.OI I s ⊗ PZ.KI I) :
    ((fixedMorEquiv PZ s (TF ℂ) I).symm (teichOKc E s I p)).1 =
      MayMor.map m (teichPF E s) ((fixedMorEquiv PZ s (TF (Fqbar q)) I).symm p).1 := by
  have e1 : teichOKc E s I p ≫ fst _ _ = teichOIc E s I (p ≫ fst _ _) := lift_fst _ _
  have e2 : teichOKc E s I p ≫ snd _ _ = tK E I (p ≫ snd _ _) := lift_snd _ _
  have hsrc : ((fixedMorEquiv PZ s (TF ℂ) I).symm (teichOKc E s I p)).1.src =
      (((fixedMorEquiv PZ s (TF (Fqbar q)) I).symm p).1.src).map m (teichPF E s) := by
    rw [fixedMorEquiv_symm_src, fixedMorEquiv_symm_src, e1, fixedObEquiv_symm_teich]
  have htgt : ((fixedMorEquiv PZ s (TF ℂ) I).symm (teichOKc E s I p)).1.tgt =
      (((fixedMorEquiv PZ s (TF (Fqbar q)) I).symm p).1.tgt).map m (teichPF E s) := by
    rw [fixedMorEquiv_symm_tgt, fixedMorEquiv_symm_tgt, teichOKc_act, fixedObEquiv_symm_teich]
  refine MayMor.ext' m hsrc htgt (MayHom.α_eq_of_single _ _ hsrc htgt fun u => ?_)
  show _ = (teichPF E s).map (((fixedMorEquiv PZ s (TF (Fqbar q)) I).symm p).1.hom.α {u})
  rw [fixedMorEquiv_symm_lab, fixedMorEquiv_symm_lab, teichPF_rkM, e1, e2, yOf_teich]
  congr 2
  exact tK_gc E (p ≫ snd _ _) u

/-- **The Teichmüller strict functor on `O_I × K_I`-points is the coordinate Teichmüller map.** -/
theorem teichOK_eq (p : TF (Fqbar q) ⟶ PZ.OI I s ⊗ PZ.KI I) : teichOK E s I p = teichOKc E s I p := by
  apply (fixedMorEquiv PZ s (TF ℂ) I).symm.injective
  rw [teichOK, okMap, Equiv.symm_apply_apply]
  exact Subtype.ext (fixedMorEquiv_symm_teich E s p).symm

/-- **May naturality of the coordinate Teichmüller map of arrows** (`Φ_d`). -/
theorem teichOKc_Φd {n : ℕ} (d : PtMap m n) (p : TF (Fqbar q) ⟶ PZ.OI I s ⊗ PZ.KI I) :
    teichOKc E s (imgGrading I d) (p ≫ Φd PZ s I d) = teichOKc E s I p ≫ Φd PZ s I d := by
  rw [← teichOK_eq, ← teichOK_eq, teichOK_Φd]

/-- **May naturality of the Teichmüller map of labels** (`H_d`). -/
theorem tK_Hd {n : ℕ} (d : PtMap m n) (p : TF (Fqbar q) ⟶ PZ.OI I s ⊗ PZ.KI I) :
    tK E (imgGrading I d) (p ≫ Hd PZ s I d) = teichOKc E s I p ≫ Hd PZ s I d := by
  have h := congrArg (· ≫ snd _ _) (teichOKc_Φd E s d p)
  simp only [teichOKc, lift_snd, Category.assoc] at h
  exact h

end StableAdams.ArithmeticFractureSquare.PointNerve
