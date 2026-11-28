module

public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.Teichmuller.PointCategory
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# May naturality of strict functors of point categories

A strict functor `Φ : PC s T → PC s T'` preserving fixed ranks (`PresRank`) acts on fixed-grading May objects
and arrows (`fixedObMapF`, `fixedMorMapF`), hence on the points of `O_I` and `O_I × K_I` (`oiMap`, `okMap`).
Through `MayOb.map_reindex` and the representability of reindexing (`fixedObEquiv_gamma`), these maps commute
with every May map: `oiMap_Fd`, `okMap_Φd`. For the Teichmüller functor (`teichPF_presRank`) this
gives `teichOI_Fd`, `teichOK_Φd`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

section generic

variable {B : Scheme.{0}} {P : GradedPermCat (Over B)} {s : SimplexCategoryᵒᵖ} {T T' : Over B}
  (Φ : StrictPermFunctor (P.PC s T) (P.PC s T'))

/-- A strict functor of point categories **preserves fixed ranks** if it sends rank-`r` object points to
rank-`r` object points. -/
def PresRank : Prop := ∀ (r : ℕ) (y : T ⟶ P.Xs s r), ∃ y' : T' ⟶ P.Xs s r, Φ.obj (rkO r y) = rkO r y'

variable {Φ} (hΦ : PresRank Φ) {m n : ℕ} {I : Fin m → ℕ}

/-- The image of a fixed-grading May object. -/
def fixedObMapF (a : FixedOb P s T I) : FixedOb P s T' I :=
  ⟨a.1.map m Φ, fun u => by
    obtain ⟨y, hy⟩ := a.2 u
    obtain ⟨y', hy'⟩ := hΦ (I u) y
    exact ⟨y', by rw [MayOb.map_a, hy, hy']⟩⟩

/-- The image of a fixed-grading May arrow. -/
def fixedMorMapF (f : FixedMor P s T I) : FixedMor P s T' I :=
  ⟨MayMor.map m Φ f.1, fun u => by
    obtain ⟨y, hy⟩ := f.2 u
    obtain ⟨y', hy'⟩ := hΦ (I u) y
    exact ⟨y', by
      change (f.1.src.map m Φ).a {u} = _
      rw [MayOb.map_a, hy, hy']⟩⟩

variable (I) in
/-- **The induced map of `O_I`-points.** -/
def oiMap (o : T ⟶ P.OI I s) : T' ⟶ P.OI I s :=
  fixedObEquiv P s T' I (fixedObMapF hΦ ((fixedObEquiv P s T I).symm o))

variable (I) in
/-- **The induced map of `O_I × K_I`-points.** -/
def okMap (p : T ⟶ P.OI I s ⊗ P.KI I) : T' ⟶ P.OI I s ⊗ P.KI I :=
  fixedMorEquiv P s T' I (fixedMorMapF hΦ ((fixedMorEquiv P s T I).symm p))

variable (d : PtMap m n)

lemma fixedObMapF_gamma (a : FixedOb P s T I) :
    fixedObMapF hΦ (gammaFixedOb P s T I d a) = gammaFixedOb P s T' I d (fixedObMapF hΦ a) :=
  Subtype.ext (MayOb.map_reindex _ _ _)

lemma fixedMorMapF_gamma (f : FixedMor P s T I) :
    fixedMorMapF hΦ (gammaFixedMor P s T I d f) = gammaFixedMor P s T' I d (fixedMorMapF hΦ f) :=
  Subtype.ext (MayMor.map_reindex _ _ _)

/-- **Naturality in the May object maps `F_d`.** -/
theorem oiMap_Fd (o : T ⟶ P.OI I s) :
    oiMap hΦ (imgGrading I d) (o ≫ Fd P s I d) = oiMap hΦ I o ≫ Fd P s I d := by
  rw [oiMap, ← gammaFixedOb_symm, fixedObMapF_gamma, oiMap, ← fixedObEquiv_gamma, Equiv.symm_apply_apply]

/-- **Naturality in the May arrow maps `Φ_d`.** -/
theorem okMap_Φd (p : T ⟶ P.OI I s ⊗ P.KI I) :
    okMap hΦ (imgGrading I d) (p ≫ Φd P s I d) = okMap hΦ I p ≫ Φd P s I d := by
  rw [okMap, ← gammaFixedMor_symm, fixedMorMapF_gamma, okMap, ← fixedMorEquiv_gamma, Equiv.symm_apply_apply]

end generic

/-! ### The Teichmüller functor preserves ranks -/

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) (s : SimplexCategoryᵒᵖ)

lemma rkO_XPts {F : Type} [Field F] (r : ℕ) (v : MX F r s) : rkO (T := TF F) r (XPts F r s v) = oPt F s r v :=
  Subtype.ext rfl

lemma rkM_mPt {F : Type} [Field F] (r : ℕ) (v : MX F r s) (x : Normalizer r Fˣ) :
    rkM (T := TF F) r (lift (XPts F r s v) (Gpts F r x)) = mPt F s r v x :=
  Subtype.ext rfl

theorem teichPF_rkO (r : ℕ) (y : TF (Fqbar q) ⟶ PZ.Xs s r) :
    (teichPF E s).obj (rkO r y) = rkO r (XPts ℂ r s (mIota E r s ((XPts (Fqbar q) r s).symm y))) := by
  conv_lhs => rw [← (XPts (Fqbar q) r s).apply_symm_apply y]
  rw [rkO_XPts, rkO_XPts]
  exact tObj_oPt E s r _

theorem teichPF_presRank : PresRank (P := PZ) (s := s) (T := TF (Fqbar q)) (T' := TF ℂ) (teichPF E s) := fun r y => ⟨_, teichPF_rkO E s r y⟩

/-- **The Teichmüller map of `O_I`-points** induced by the Teichmüller strict functor. -/
abbrev teichOI {m : ℕ} (I : Fin m → ℕ) : (TF (Fqbar q) ⟶ PZ.OI I s) → (TF ℂ ⟶ PZ.OI I s) :=
  oiMap (teichPF_presRank E s) I

/-- **The Teichmüller map of `O_I × K_I`-points.** -/
abbrev teichOK {m : ℕ} (I : Fin m → ℕ) : (TF (Fqbar q) ⟶ PZ.OI I s ⊗ PZ.KI I) → (TF ℂ ⟶ PZ.OI I s ⊗ PZ.KI I) :=
  okMap (teichPF_presRank E s) I

/-- **The Teichmüller map commutes with every May map `F_d`.** -/
theorem teichOI_Fd {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (o : TF (Fqbar q) ⟶ PZ.OI I s) :
    teichOI E s (imgGrading I d) (o ≫ Fd PZ s I d) = teichOI E s I o ≫ Fd PZ s I d :=
  oiMap_Fd _ d o

/-- **The Teichmüller map commutes with every May map `Φ_d = (F_d, H_d)`.** -/
theorem teichOK_Φd {m n : ℕ} (I : Fin m → ℕ) (d : PtMap m n) (p : TF (Fqbar q) ⟶ PZ.OI I s ⊗ PZ.KI I) :
    teichOK E s (imgGrading I d) (p ≫ Φd PZ s I d) = teichOK E s I p ≫ Φd PZ s I d :=
  okMap_Φd _ d p

end StableAdams.ArithmeticFractureSquare.PointNerve
