module

public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.ComplexPoints.SphereCategories
public import StableAdams.AlgebraicTopology.AdamsConjecture.GradedPermutative.Topological.PermutativeFunctor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization of a functor of graded permutative categories

For a functor `F : GradedPermCat.Hom P Q` of graded algebraic permutative categories over `ℂ` and
block presentations of both sides, `realHom` is the morphism of realized graded data whose object
maps are the realizations `|Fⁱ| = kmap (Fⁱ ⋙ ptFunctor)` of the actual scheme maps and whose label
maps are the analytic point maps of the actual group homomorphisms. Its continuous permutative
functor `realFunctor` is the realization of `F`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
  Opposite Topology StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.SectionedFibrationClassification

namespace StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace GradedPermCat

variable {P Q : GradedPermCat (Over SpecC)} (F : GradedPermCat.Hom P Q)

/-- The analytic object map of `F`. -/
def fXAn {i : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) : Q.XP i s := (ptE _).symm (ptE _ x ≫ (F.fX i).app s)

/-- The analytic label map of `F`. -/
def fGAn {i : ℕ} (g : P.GP i) : Q.GP i := (ptE _).symm (ptE _ g ≫ F.fG i)

theorem fGAn_one (i : ℕ) : fGAn F (1 : P.GP i) = 1 := by
  apply (ptE _).injective
  rw [fGAn, ptE_symm_apply, ptE_one, ptE_one]
  exact F.fG_one i

theorem fGAn_mul {i : ℕ} (g h : P.GP i) : fGAn F (g * h) = fGAn F g * fGAn F h := by
  apply (ptE _).injective
  rw [fGAn, ptE_symm_apply, ptE_mul, ptE_mul, fGAn, fGAn, ptE_symm_apply, ptE_symm_apply]
  exact F.fG_mul i _ _

/-- The analytic label map as a monoid homomorphism. -/
def fGHom (i : ℕ) : P.GP i →* Q.GP i where
  toFun := fGAn F
  map_one' := fGAn_one F i
  map_mul' := fGAn_mul F

theorem continuous_fGAn (i : ℕ) : Continuous (fGAn F (i := i)) := by
  unfold fGAn; exact continuous_Pt_map _ _ _ (Over.w (F.fG i))

theorem fXAn_ptAn (i : ℕ) (s : SimplexCategoryᵒᵖ) : fXAn F (P.ptAn i s) = Q.ptAn i s := by
  apply (ptE _).injective
  rw [fXAn, ptE_symm_apply, ptAn, ptAn, ptE_symm_apply, ptE_symm_apply]
  exact F.pt i s

theorem fXAn_actAn {i : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (g : P.GP i) :
    fXAn F (actAn x g) = actAn (fXAn F x) (fGAn F g) := by
  apply (ptE _).injective
  simp only [fXAn, fGAn, actAn, ptE_symm_apply]
  exact F.act i s _ _

theorem fXAn_tXAn {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) :
    fXAn F (tXAn x y) = tXAn (fXAn F x) (fXAn F y) := by
  apply (ptE _).injective
  simp only [fXAn, tXAn, ptE_symm_apply]
  exact F.tX i j s _ _

theorem fGAn_tGAn {i j : ℕ} (g : P.GP i) (h : P.GP j) : fGAn F (tGAn g h) = tGAn (fGAn F g) (fGAn F h) := by
  apply (ptE _).injective
  simp only [fGAn, tGAn, ptE_symm_apply]
  exact F.tG i j _ _

theorem fGAn_sigAn {i j : ℕ} {s : SimplexCategoryᵒᵖ} (x : P.XP i s) (y : P.XP j s) :
    fGAn F (sigAn x y) = sigAn (fXAn F x) (fXAn F y) := by
  apply (ptE _).injective
  simp only [fGAn, fXAn, sigAn, ptE_symm_apply]
  exact F.sig i j s _ _

end GradedPermCat

namespace BlockPres

open GradedPermCat

variable {P Q : GradedPermCat (Over SpecC)} (F : GradedPermCat.Hom P Q) {BP : BlockPres P} {BQ : BlockPres Q}

/-- The realization `|Fⁱ| : |Xⁱ| → |Yⁱ|` of the actual simplicial scheme map. -/
def fXr (BP : BlockPres P) (BQ : BlockPres Q) (i : ℕ) : BP.Xr i → BQ.Xr i :=
  StableAdams.SimplicialSpaceRealization.kmap (Functor.whiskerRight (F.fX i) ptFunctor)

theorem fXr_mk {i : ℕ} (s : SimplexCategory) (x : P.XP i (op s)) (t : StableAdams.SimplicialSpaceRealization.Δ.{0} s) :
    fXr F BP BQ i (BP.mkR s x t) = BQ.mkR s (fXAn F x) t := rfl

theorem continuous_fXr (i : ℕ) : Continuous (fXr F BP BQ i) := (StableAdams.SimplicialSpaceRealization.kmap _).continuous

theorem fXr_ptR (i : ℕ) : fXr F BP BQ i (BP.ptR i) = BQ.ptR i := by
  rw [ptR, fXr_mk, fXAn_ptAn]; rfl

theorem fXr_actR (i : ℕ) (x : BP.Xr i) (g : P.GP i) :
    fXr F BP BQ i (BP.actR i x g) = BQ.actR i (fXr F BP BQ i x) (fGAn F g) := by
  obtain ⟨s, t, x, rfl⟩ := common1 (B := BP) x
  rw [actR_mk, fXr_mk, fXr_mk, actR_mk, fXAn_actAn]

theorem fXr_tXR (i j : ℕ) (x : BP.Xr i) (y : BP.Xr j) :
    fXr F BP BQ (i + j) (BP.tXR i j x y) = BQ.tXR i j (fXr F BP BQ i x) (fXr F BP BQ j y) := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := common2 (B := BP) x y
  rw [tXR_mk, fXr_mk, fXr_mk, fXr_mk, tXR_mk, fXAn_tXAn]

theorem fGAn_sigR (i j : ℕ) (x : BP.Xr i) (y : BP.Xr j) :
    fGAn F (BP.sigR i j x y) = BQ.sigR i j (fXr F BP BQ i x) (fXr F BP BQ j y) := by
  obtain ⟨s, t, x, y, rfl, rfl⟩ := common2 (B := BP) x y
  rw [sigR_mk, fXr_mk, fXr_mk, sigR_mk, fGAn_sigAn]

variable (BP BQ)

/-- The morphism of realized graded data induced by `F`. -/
def realHom (hP : GroupConds P) (hQ : GroupConds Q) : (realizedData BP hP).Hom (realizedData BQ hQ) where
  fX := fXr F BP BQ
  fG := fGHom F
  continuous_fX := continuous_fXr F
  continuous_fG i := continuous_fGAn F i
  fX_pt := fXr_ptR F
  fX_act := fXr_actR F
  fX_tX := fXr_tXR F
  fG_tG i j g h := fGAn_tGAn F g h
  fG_sig := fGAn_sigR F

/-- The realization of `F` as a continuous permutative functor. -/
def realFunctor (hP : GroupConds P) (hQ : GroupConds Q) :
    ContPermFunctor (realizedData BP hP).toContPermCat (realizedData BQ hQ).toContPermCat :=
  (realHom F BP BQ hP hQ).toContPermFunctor

end BlockPres

end

end StableAdams.AlgebraicPermutativeCategories
