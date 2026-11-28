module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.PointCategory
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Teichmüller strict functor of point categories

For a complex embedding `E` of `\overline{𝔽}_q` (multiplicative Teichmüller character `E.teich`), the
Teichmüller map of model points `(i, v, x) ↦ (i, ι_E v, teich x)` (`mIota`, `normalizerMap E.teich`) is,
through the bijections `oEquiv`, `mEquiv`, a strict symmetric monoidal functor
`teichPF E s : PC s (Spec \overline{𝔽}_q) → PC s (Spec ℂ)` of the point categories of the
`(S, N)` system (`tObj_oPt`, `tMor_mPt`).
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

set_option maxHeartbeats 2000000

theorem normalizerMap_mSig {F F' : Type} [Field F] [Field F'] (f : Fˣ →* F'ˣ) (i j : ℕ) :
    normalizerMap f (mSig F i j) = mSig F' i j := by
  match i, j with
  | 0, _ => exact map_one _
  | _ + 1, 0 => exact map_one _
  | m + 1, k + 1 => exact normalizerMap_swap f (m + 1) (k + 1)

lemma oPt_inj {F : Type} [Field F] {s : SimplexCategoryᵒᵖ} {i j : ℕ} {v : MX F i s} {w : MX F j s}
    (h : oPt F s i v = oPt F s j w) : (⟨i, v⟩ : Σ i, MX F i s) = ⟨j, w⟩ :=
  (oEquiv F s).injective h

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (s : SimplexCategoryᵒᵖ)

/-- The Teichmüller map on object points. -/
def tObj (a : PZ.PtO s (tz (Fqbar q))) : PZ.PtO s (tz ℂ) :=
  oEquiv ℂ s ⟨((oEquiv (Fqbar q) s).symm a).1, mIota E _ s ((oEquiv (Fqbar q) s).symm a).2⟩

/-- The Teichmüller map on arrow points. -/
def tMor (f : PZ.PtM s (tz (Fqbar q))) : PZ.PtM s (tz ℂ) :=
  mEquiv ℂ s ⟨((mEquiv (Fqbar q) s).symm f).1, mIota E _ s ((mEquiv (Fqbar q) s).symm f).2.1,
    normalizerMap E.teich ((mEquiv (Fqbar q) s).symm f).2.2⟩

lemma tObj_oPt (i : ℕ) (v : MX (Fqbar q) i s) : tObj E s (oPt (Fqbar q) s i v) = oPt ℂ s i (mIota E i s v) := by
  rw [tObj, ← oEquiv_apply, Equiv.symm_apply_apply]; rfl

lemma tMor_mPt (i : ℕ) (v : MX (Fqbar q) i s) (x : Normalizer i (Fqbar q)ˣ) :
    tMor E s (mPt (Fqbar q) s i v x) = mPt ℂ s i (mIota E i s v) (normalizerMap E.teich x) := by
  rw [tMor, ← mEquiv_apply, Equiv.symm_apply_apply]; rfl

lemma oPt_surj {F : Type} [Field F] (a : PZ.PtO s (tz F)) : ∃ i v, a = oPt F s i v :=
  ⟨_, _, ((oEquiv F s).apply_symm_apply a).symm⟩

lemma mPt_surj {F : Type} [Field F] (f : PZ.PtM s (tz F)) : ∃ i v x, f = mPt F s i v x :=
  ⟨_, _, _, ((mEquiv F s).apply_symm_apply f).symm⟩

/-- **The Teichmüller strict symmetric monoidal functor** `PC s (Spec F̄_q) → PC s (Spec ℂ)` of the
point categories of the `(S, N)` system: `(i, v, x) ↦ (i, ι v, teich x)`. -/
def teichPF : StrictPermFunctor (PZ.pointCatW s (tz (Fqbar q))) (PZ.pointCatW s (tz ℂ)) where
  obj := tObj E s
  map := tMor E s
  map_src f := by
    obtain ⟨i, v, x, rfl⟩ := mPt_surj s f
    change srcW _ = tObj E s (srcW _)
    rw [tMor_mPt, src_mPt, src_mPt, tObj_oPt]
  map_tgt f := by
    obtain ⟨i, v, x, rfl⟩ := mPt_surj s f
    change tgtW _ = tObj E s (tgtW _)
    rw [tMor_mPt, tgt_mPt, tgt_mPt, tObj_oPt, mIota_mAct]
  map_ident a := by
    obtain ⟨i, v, rfl⟩ := oPt_surj s a
    change tMor E s (identW _) = identW (tObj E s _)
    rw [ident_oPt, tMor_mPt, tObj_oPt, ident_oPt, map_one]
  map_comp f g h := by
    obtain ⟨i, v, x, rfl⟩ := mPt_surj s f
    obtain ⟨j, w, y, rfl⟩ := mPt_surj s g
    have h' : oPt (Fqbar q) s i (mAct (Fqbar q) i s v x) = oPt (Fqbar q) s j w := by
      have := h; change tgtW _ = srcW _ at this; rwa [tgt_mPt, src_mPt] at this
    obtain ⟨rfl, hw⟩ := Sigma.mk.inj_iff.mp (oPt_inj h')
    obtain rfl := eq_of_heq hw
    change tMor E s (compW _ _ h) = (PZ.pointCatW s (tz ℂ)).comp _ _ _
    rw [comp_mPt (Fqbar q) s i v x y h, tMor_mPt, (PZ.pointCatW s (tz ℂ)).comp_eq (tMor_mPt E s i v x) (tMor_mPt E s i _ y)]
    simp only [mIota_mAct]
    rw [map_mul]
    exact (comp_mPt ℂ s i _ _ _ (by rw [tgt_mPt, src_mPt])).symm
  obj_unit := by
    change tObj E s (unitW PZ s _) = unitW PZ s _
    rw [unit_oPt, unit_oPt]
    exact (tObj_oPt E s 0 _).trans rfl
  obj_tensor a b := by
    obtain ⟨i, v, rfl⟩ := oPt_surj s a
    obtain ⟨j, w, rfl⟩ := oPt_surj s b
    change tObj E s (tensObW _ _) = tensObW (tObj E s _) (tObj E s _)
    rw [tens_oPt, tObj_oPt, tObj_oPt, tObj_oPt, tens_oPt, mIota_mTX]
  map_tensor f g := by
    obtain ⟨i, v, x, rfl⟩ := mPt_surj s f
    obtain ⟨j, w, y, rfl⟩ := mPt_surj s g
    change tMor E s (tensMorW _ _) = tensMorW (tMor E s _) (tMor E s _)
    rw [tens_mPt, tMor_mPt, tMor_mPt, tMor_mPt, tens_mPt, mIota_mTX, normalizerMap_mTG]
  map_sym a b := by
    obtain ⟨i, v, rfl⟩ := oPt_surj s a
    obtain ⟨j, w, rfl⟩ := oPt_surj s b
    change tMor E s (symW _ _) = symW (tObj E s _) (tObj E s _)
    rw [sym_oPt, tMor_mPt, tObj_oPt, tObj_oPt, sym_oPt, mIota_mTX, normalizerMap_mSig]

end StableAdams.ArithmeticFractureSquare.PointNerve
