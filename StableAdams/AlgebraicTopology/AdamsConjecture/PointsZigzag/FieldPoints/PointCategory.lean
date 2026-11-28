module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.Tensor
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Field points of the all-rank point category of the `(S, N)` system

For a field `F` (over `Spec ℤ`), the objects and arrows of the point category
`pointCatW` of `PZ = (sphereSN ℤ).toGradedPermCat` on `Spec F` are the model data:

* `oPt F s i v`, `mPt F s i v x`: the points of `∐ X_n` and `∐ X_n ⊗ N_n` of rank `i` with model sphere
  point `v` and normalizer label `x`; `oEquiv`, `mEquiv` are the bijections
  `(Σ i, MX F i s) ≃ PtO`, `(Σ i, MX F i s × Normalizer i Fˣ) ≃ PtM` (`Spec F` is one point);
* the structure maps in model formulas: `src_mPt`, `tgt_mPt` (target `v · x = nPow x⁻¹ v`),
  `ident_oPt`, `comp_mPt` (product of labels), `unit_oPt` (rank zero), `tens_oPt`, `tens_mPt`
  (concatenation `mTX`, block sum `mTG`), `sym_oPt` (block swap `mSig`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 2000000

variable (F : Type) [Field F] (s : SimplexCategoryᵒᵖ)

/-- The structure map of `Spec F` over `Spec ℤ`. -/
abbrev tz : SpecF F ⟶ ZB := toZB (SpecF F)

/-- **The object point of rank `i`** with model sphere point `v`. -/
def oPt (i : ℕ) (v : MX F i s) : PZ.PtO s (tz F) :=
  ⟨(XPts F i s v).left ≫ PZ.ιO s i, toZB_eq _ _⟩

/-- **The arrow point of rank `i`** with model source `v` and label `x`. -/
def mPt (i : ℕ) (v : MX F i s) (x : Normalizer i Fˣ) : PZ.PtM s (tz F) :=
  ⟨(lift (XPts F i s v) (Gpts F i x)).left ≫ PZ.ιM s i, toZB_eq _ _⟩

/-- The model rank-`i` symmetry label (trivial when a rank is zero). -/
def mSig : (i j : ℕ) → Normalizer (i + j) Fˣ
  | 0, _ => 1
  | _ + 1, 0 => 1
  | m + 1, k + 1 => ⟨1, blockSwap (m + 1) (k + 1)⟩

theorem sig_pts_all (i j : ℕ) (x : TF F ⟶ (PZ.X i).obj s) (y : TF F ⟶ (PZ.X j).obj s) :
    lift x y ≫ PZ.sig i j s = Gpts F (i + j) (mSig F i j) := by
  match i, j with
  | 0, j => exact ((sphereSN ZB).toGradedPermCat.sig_unit_left j s x y).trans (map_one (Gpts F (0 + j))).symm
  | m + 1, 0 => exact ((sphereSN ZB).toGradedPermCat.sig_unit_right (m + 1) s x y).trans (map_one (Gpts F (m + 1 + 0))).symm
  | m + 1, k + 1 => exact sig_pts F m k s x y

/-! ### Structure maps on points -/

theorem src_mPt (i : ℕ) (v : MX F i s) (x : Normalizer i Fˣ) : srcW (mPt F s i v x) = oPt F s i v := by
  apply Subtype.ext
  change ((lift (XPts F i s v) (Gpts F i x)).left ≫ PZ.ιM s i) ≫ PZ.srcT s = (XPts F i s v).left ≫ PZ.ιO s i
  rw [Category.assoc, ι_srcT, ← Category.assoc, ← Over.comp_left, lift_fst]

theorem tgt_mPt (i : ℕ) (v : MX F i s) (x : Normalizer i Fˣ) :
    tgtW (mPt F s i v x) = oPt F s i (mAct F i s v x) := by
  apply Subtype.ext
  change ((lift (XPts F i s v) (Gpts F i x)).left ≫ PZ.ιM s i) ≫ PZ.tgtT s =
    (XPts F i s (mAct F i s v x)).left ≫ PZ.ιO s i
  rw [Category.assoc, ι_tgtT, ← Category.assoc, ← Over.comp_left, XPts_act]

theorem ident_oPt (i : ℕ) (v : MX F i s) : identW (oPt F s i v) = mPt F s i v 1 := by
  apply Subtype.ext
  change ((XPts F i s v).left ≫ PZ.ιO s i) ≫ PZ.identT s = (lift (XPts F i s v) (Gpts F i 1)).left ≫ PZ.ιM s i
  rw [Category.assoc, ι_identT, ← Category.assoc, ← Over.comp_left, comp_lift, Category.comp_id, map_one,
    MonObj.comp_one]

theorem unit_oPt : unitW PZ s (tz F) = oPt F s 0 (PUnit.unit : PUnit.{1}) := by
  apply Subtype.ext
  change tz F ≫ (PZ.pt 0 s).left ≫ PZ.ιO s 0 = (XPts F 0 s _).left ≫ PZ.ιO s 0
  rw [← Category.assoc]
  congr 1

lemma lift_ιO (i j : ℕ) (a : SpecF F ⟶ (PZ.Xs s i).left) (b : SpecF F ⟶ (PZ.Xs s j).left)
    (h : a ≫ (PZ.Xs s i).hom = b ≫ (PZ.Xs s j).hom) (h' : (a ≫ PZ.ιO s i) ≫ PZ.pO s = (b ≫ PZ.ιO s j) ≫ PZ.pO s) :
    pullback.lift (a ≫ PZ.ιO s i) (b ≫ PZ.ιO s j) h' = pullback.lift a b h ≫ PZ.ιOO s i j := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, ιOO_fst, pullback.lift_fst_assoc]
  · rw [pullback.lift_snd, Category.assoc, ιOO_snd, pullback.lift_snd_assoc]

theorem tens_oPt (i j : ℕ) (v : MX F i s) (w : MX F j s) :
    tensObW (oPt F s i v) (oPt F s j w) = oPt F s (i + j) (mTX F i j s v w) := by
  apply Subtype.ext
  change pullback.lift ((XPts F i s v).left ≫ PZ.ιO s i) ((XPts F j s w).left ≫ PZ.ιO s j) _ ≫ PZ.tensO s =
    (XPts F (i + j) s (mTX F i j s v w)).left ≫ PZ.ιO s (i + j)
  refine (congrArg (· ≫ PZ.tensO s) (lift_ιO F s i j (XPts F i s v).left (XPts F j s w).left (toZB_eq _ _) _)).trans ?_
  rw [Category.assoc, ιOO_tensO, ← Category.assoc, ← XPts_tX_all]
  rw [Over.comp_left, Over.lift_left]

lemma lift_ιM (i j : ℕ) (a : SpecF F ⟶ (PZ.Ms s i).left) (b : SpecF F ⟶ (PZ.Ms s j).left)
    (h : a ≫ (PZ.Ms s i).hom = b ≫ (PZ.Ms s j).hom) (h' : (a ≫ PZ.ιM s i) ≫ PZ.pM s = (b ≫ PZ.ιM s j) ≫ PZ.pM s) :
    pullback.lift (a ≫ PZ.ιM s i) (b ≫ PZ.ιM s j) h' = pullback.lift a b h ≫ PZ.ιMM s i j := by
  apply pullback.hom_ext
  · rw [pullback.lift_fst, Category.assoc, ιMM_fst, pullback.lift_fst_assoc]
  · rw [pullback.lift_snd, Category.assoc, ιMM_snd, pullback.lift_snd_assoc]

theorem tens_mPt (i j : ℕ) (v : MX F i s) (x : Normalizer i Fˣ) (w : MX F j s) (y : Normalizer j Fˣ) :
    tensMorW (mPt F s i v x) (mPt F s j w y) = mPt F s (i + j) (mTX F i j s v w) (mTG F i j x y) := by
  apply Subtype.ext
  change pullback.lift ((lift (XPts F i s v) (Gpts F i x)).left ≫ PZ.ιM s i)
      ((lift (XPts F j s w) (Gpts F j y)).left ≫ PZ.ιM s j) _ ≫ PZ.tensM s =
    (lift (XPts F (i + j) s (mTX F i j s v w)) (Gpts F (i + j) (mTG F i j x y))).left ≫ PZ.ιM s (i + j)
  refine (congrArg (· ≫ PZ.tensM s) (lift_ιM F s i j (lift (XPts F i s v) (Gpts F i x)).left
    (lift (XPts F j s w) (Gpts F j y)).left (toZB_eq _ _) _)).trans ?_
  rw [Category.assoc, ιMM_tensM, ← Category.assoc, ← XPts_tX_all,
    ← Gpts_tG_all]
  have e : lift (lift (XPts F i s v) (Gpts F i x)) (lift (XPts F j s w) (Gpts F j y)) ≫ PZ.tensMs s i j =
      lift (lift (XPts F i s v) (XPts F j s w) ≫ PZ.tX i j s) (lift (Gpts F i x) (Gpts F j y) ≫ PZ.tG i j) := by
    simp [tensMs]
  rw [← e, Over.comp_left, Over.lift_left]
  rfl

theorem sym_oPt (i j : ℕ) (v : MX F i s) (w : MX F j s) :
    symW (oPt F s i v) (oPt F s j w) = mPt F s (i + j) (mTX F i j s v w) (mSig F i j) := by
  apply Subtype.ext
  change pullback.lift ((XPts F i s v).left ≫ PZ.ιO s i) ((XPts F j s w).left ≫ PZ.ιO s j) _ ≫ PZ.symT s =
    (lift (XPts F (i + j) s (mTX F i j s v w)) (Gpts F (i + j) (mSig F i j))).left ≫ PZ.ιM s (i + j)
  refine (congrArg (· ≫ PZ.symT s) (lift_ιO F s i j (XPts F i s v).left (XPts F j s w).left (toZB_eq _ _) _)).trans ?_
  rw [Category.assoc, ιOO_symT, ← Category.assoc, ← XPts_tX_all,
    ← sig_pts_all F s i j]
  have e : lift (XPts F i s v) (XPts F j s w) ≫ PZ.symMs s i j =
      lift (lift (XPts F i s v) (XPts F j s w) ≫ PZ.tX i j s) (lift (XPts F i s v) (XPts F j s w) ≫ PZ.sig i j s) := by
    simp [symMs]
  rw [← e, Over.comp_left, Over.lift_left]
  rfl

theorem comp_mPt (i : ℕ) (v : MX F i s) (x y : Normalizer i Fˣ)
    (h : tgtW (mPt F s i v x) = srcW (mPt F s i (mAct F i s v x) y)) :
    compW (mPt F s i v x) (mPt F s i (mAct F i s v x) y) h = mPt F s i v (x * y) := by
  apply Subtype.ext
  set L1 := (lift (XPts F i s v) (Gpts F i x)).left
  set L2 := (lift (XPts F i s (mAct F i s v x)) (Gpts F i y)).left
  have hc : L1 ≫ (PZ.act i s).act.left = L2 ≫ (fst (PZ.Xs s i) (PZ.G i)).left := by
    rw [← Over.comp_left, ← Over.comp_left, XPts_act, lift_fst]
  have e1 : pullback.lift (L1 ≫ PZ.ιM s i) (L2 ≫ PZ.ιM s i) (condW h) = pullback.lift L1 L2 hc ≫ PZ.ιC s i := by
    apply pullback.hom_ext
    · refine (pullback.lift_fst _ _ _).trans ?_
      rw [Category.assoc, ιC_fst, pullback.lift_fst_assoc]
    · refine (pullback.lift_snd _ _ _).trans ?_
      rw [Category.assoc, ιC_snd, pullback.lift_snd_assoc]
  change pullback.lift (L1 ≫ PZ.ιM s i) (L2 ≫ PZ.ιM s i) (condW h) ≫ PZ.compT s =
    (lift (XPts F i s v) (Gpts F i (x * y))).left ≫ PZ.ιM s i
  rw [e1, Category.assoc, ιC_compT, ← Category.assoc]
  congr 1
  let cO : TF F ⟶ PZ.Cn s i := Over.homMk (pullback.lift L1 L2 hc) (toZB_eq _ _)
  have ha1 : cO ≫ PZ.a1 s i = lift (XPts F i s v) (Gpts F i x) := by
    apply Over.OverMorphism.ext; exact pullback.lift_fst _ _ _
  have ha2 : cO ≫ PZ.a2 s i = lift (XPts F i s (mAct F i s v x)) (Gpts F i y) := by
    apply Over.OverMorphism.ext; exact pullback.lift_snd _ _ _
  have hk : cO ≫ PZ.compRank s i = lift (XPts F i s v) (Gpts F i (x * y)) := by
    rw [compRank, comp_lift, MonObj.comp_mul, ← Category.assoc, ← Category.assoc, ← Category.assoc, ha1, ha2,
      lift_fst, lift_snd, lift_snd, map_mul]
  exact congrArg CommaMorphism.left hk

/-! ### The points as models -/

/-- **The object points of the point category on `F`-points are the pairs `(rank, model point)`.** -/
def oEquiv : (Σ i, MX F i s) ≃ PZ.PtO s (tz F) :=
  ((Equiv.sigmaCongrRight fun i => (XPts F i s).trans (ovEquiv F _).symm).trans
    (sigmaPtEquiv (T := SpecF F) (fun n => (PZ.Xs s n).left))).trans
    (Equiv.subtypeUnivEquiv (fun _ => toZB_eq _ _)).symm

lemma oEquiv_apply (i : ℕ) (v : MX F i s) : oEquiv F s ⟨i, v⟩ = oPt F s i v := rfl

/-- **The arrow points are the triples `(rank, model source, normalizer label)`.** -/
def mEquiv : (Σ i, MX F i s × Normalizer i Fˣ) ≃ PZ.PtM s (tz F) :=
  ((Equiv.sigmaCongrRight fun i => ((XPts F i s).prodCongr (Gpts F i).toEquiv).trans
      ((tensorPtsEquiv _ _ (TF F)).symm.trans (ovEquiv F _).symm)).trans
    (sigmaPtEquiv (T := SpecF F) (fun n => (PZ.Ms s n).left))).trans
    (Equiv.subtypeUnivEquiv (fun _ => toZB_eq _ _)).symm

lemma mEquiv_apply (i : ℕ) (v : MX F i s) (x : Normalizer i Fˣ) : mEquiv F s ⟨i, v, x⟩ = mPt F s i v x := rfl

end StableAdams.ArithmeticFractureSquare.PointNerve
