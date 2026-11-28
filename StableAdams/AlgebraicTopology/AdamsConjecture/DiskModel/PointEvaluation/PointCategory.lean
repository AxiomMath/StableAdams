module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.ArrowRankDecomposition
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.DiscretePoints
public import StableAdams.AlgebraicTopology.AdamsConjecture.SphereZigzag.MayComparison.Basic
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.PointEvaluation.RankDecomposition
import Mathlib.Tactic.Linter.Style
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Point evaluation: the complex-point permutative category of a simplex as discrete graded data

For a graded permutative category `P` over `ℂ` and a simplex `s`, the complex points `P.PC s 𝟙` (the
point category `pointCatW`) map to the discrete graded data `ptGData P s` by the rank decompositions:

* `ptEvOb x := ptRankOb s x`, and `ptEvMor f`: the rank-`n` arrow `(x, g)` of `ptRankM`, `ptMz`;
* **`ptEvOb_rkO`**, **`ptEvMor_rkM`**: on rank points they are `⟨r, y⟩` and `mkM r x g`;
* **`ptEv : StrictPermFunctor (toPC (P.PC s 𝟙)) (ptGData P s).toGradedTPC.toPermCat`**: every law reduces to
  the rank formulas `src_rkM`, `tgt_rkM`, `ident_rkO`, `comp_rkM`, `unitW_rk`, `tensObW_rk` and `tensMorW_rk`, `symW_rk`.
-/

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj
  StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.Coherent

variable {P : GradedPermCat (Over SpecC)} (s : SimplexCategoryᵒᵖ)

/-- The point-evaluation on objects. -/
def ptEvOb (x : P.PtO s (𝟙_ (Over SpecC)).hom) : (ptGData P s).Ob := ptRankOb s x

/-- The rank-arrow of the discrete graded data attached to a rank component. -/
def ptEvM (w : Σ n, 𝟙_ (Over SpecC) ⟶ P.Ms s n) : (ptGData P s).Mor :=
  (ptGData P s).mkM w.1 ((ptE _).symm (w.2 ≫ fst _ _)) ((ptE _).symm (w.2 ≫ snd _ _))

/-- The point-evaluation on arrows. -/
def ptEvMor (f : P.PtM s (𝟙_ (Over SpecC)).hom) : (ptGData P s).Mor := ptEvM s ⟨ptRankM s f, ptMz s f⟩

theorem ptEvOb_rkO {r : ℕ} (y : 𝟙_ (Over SpecC) ⟶ P.Xs s r) :
    ptEvOb s (rkO r y) = (⟨r, (ptE _).symm y⟩ : Σ n, P.XP n s) := by
  have h := ptRankOb_rkO s ((ptE _).symm y)
  rwa [ptE_symm_apply] at h

theorem ptEvMor_rkM {r : ℕ} (z : 𝟙_ (Over SpecC) ⟶ P.Ms s r) :
    ptEvMor s (rkM r z) = (ptGData P s).mkM r ((ptE _).symm (z ≫ fst _ _)) ((ptE _).symm (z ≫ snd _ _)) :=
  congrArg (ptEvM s) (ptMz_eq s z)

theorem exists_rkO (x : P.PtO s (𝟙_ (Over SpecC)).hom) :
    ∃ r, ∃ y : 𝟙_ (Over SpecC) ⟶ P.Xs s r, x = rkO r y :=
  ⟨ptRank s x, Over.homMk (ptLeft s x) (ptLeft_hom s x), Subtype.ext (ptLeft_spec s x).symm⟩

theorem exists_rkM' (f : P.PtM s (𝟙_ (Over SpecC)).hom) :
    ∃ r, ∃ z : 𝟙_ (Over SpecC) ⟶ P.Ms s r, f = rkM r z :=
  ⟨ptRankM s f, ptMz s f, (rkM_ptMz s f).symm⟩

theorem ptE_symm_one {i : ℕ} : (ptE (P.G i)).symm 1 = (1 : P.GP i) :=
  (Equiv.symm_apply_eq _).2 ptE_one.symm

theorem ptE_symm_mul {i : ℕ} (u v : 𝟙_ (Over SpecC) ⟶ P.G i) :
    (ptE (P.G i)).symm (u * v) = ((ptE _).symm u * (ptE _).symm v : P.GP i) :=
  (Equiv.symm_apply_eq _).2 (by rw [ptE_mul, ptE_symm_apply, ptE_symm_apply])

theorem comp_of_eq {r : ℕ} {f g : (ptGData P s).Mor} {x y : P.XP r s} {a b : P.GP r}
    (hf : f = (ptGData P s).mkM r x a) (hg : g = (ptGData P s).mkM r y b) (h : (ptGData P s).toGradedTPC.toPermCat.tgt f = (ptGData P s).toGradedTPC.toPermCat.src g) :
    (ptGData P s).toGradedTPC.toPermCat.comp f g h = (ptGData P s).mkM r x (a * b) := by
  subst hf; subst hg; rfl

variable (P) in
/-- **Point evaluation**, a strict functor of permutative categories. -/
def ptEv : StableAdams.SectionedFibrationClassification.StrictPermFunctor (StableAdams.ConnectiveComplexKTheory.AlgebraMay.toPC (P.PC s (𝟙_ (Over SpecC))))
    (ptGData P s).toGradedTPC.toPermCat where
  obMap := ptEvOb s
  morMap := ptEvMor s
  src_morMap f := by
    obtain ⟨r, z, rfl⟩ := exists_rkM' s f
    show (ptGData P s).src (ptEvMor s (rkM r z)) = ptEvOb s (srcW (rkM r z))
    rw [ptEvMor_rkM, src_rkM, ptEvOb_rkO]
    rfl
  tgt_morMap f := by
    obtain ⟨r, z, rfl⟩ := exists_rkM' s f
    show (ptGData P s).tgt (ptEvMor s (rkM r z)) = ptEvOb s (tgtW (rkM r z))
    rw [ptEvMor_rkM, tgt_rkM, ptEvOb_rkO]
    refine congrArg (Sigma.mk r) ?_
    change (ptE _).symm (lift (ptE _ ((ptE _).symm (z ≫ fst _ _))) (ptE _ ((ptE _).symm (z ≫ snd _ _))) ≫
      (P.act r s).act) = _
    rw [ptE_symm_apply, ptE_symm_apply, lift_comp_fst_snd]
  morMap_ident a := by
    obtain ⟨r, y, rfl⟩ := exists_rkO s a
    show ptEvMor s (identW (rkO r y)) = (ptGData P s).ident (ptEvOb s (rkO r y))
    rw [ident_rkO, ptEvMor_rkM, ptEvOb_rkO, lift_fst, lift_snd, ptE_symm_one]
    rfl
  morMap_comp f g h := by
    obtain ⟨r, z, rfl⟩ := exists_rkM' s f
    obtain ⟨r', z', rfl⟩ := exists_rkM' s g
    have hr : r' = r := by
      have h' : tgtW (rkM r z) = srcW (rkM r' z') := h
      rw [tgt_rkM, src_rkM] at h'
      have := congrArg (fun x => (ptEvOb s x).1) h'
      simpa only [ptEvOb_rkO] using this.symm
    subst r'
    refine (congrArg (ptEvMor s) (comp_rkM (P := P) (s := s) h)).trans ?_
    refine (ptEvMor_rkM s _).trans ?_
    rw [lift_fst, lift_snd, ptE_symm_mul]
    exact (comp_of_eq s (ptEvMor_rkM s z) (ptEvMor_rkM s z') _).symm
  obMap_unit := by
    show ptEvOb s (unitW P s (𝟙_ (Over SpecC)).hom) = ⟨0, P.ptAn 0 s⟩
    rw [unitW_rk, ptEvOb_rkO, toUnit_unit', Category.id_comp]
    rfl
  obMap_tensor a b := by
    obtain ⟨i, y, rfl⟩ := exists_rkO s a
    obtain ⟨j, y', rfl⟩ := exists_rkO s b
    show ptEvOb s (tensObW (rkO i y) (rkO j y')) =
      (ptGData P s).tensorOb (ptEvOb s (rkO i y)) (ptEvOb s (rkO j y'))
    rw [tensObW_rk, ptEvOb_rkO, ptEvOb_rkO, ptEvOb_rkO]
    refine congrArg (Sigma.mk (i + j)) ?_
    change _ = (ptE _).symm (lift (ptE _ ((ptE _).symm y)) (ptE _ ((ptE _).symm y')) ≫ P.tX i j s)
    rw [ptE_symm_apply, ptE_symm_apply]
  morMap_tensor f g := by
    obtain ⟨i, z, rfl⟩ := exists_rkM' s f
    obtain ⟨j, z', rfl⟩ := exists_rkM' s g
    show ptEvMor s (tensMorW (rkM i z) (rkM j z')) =
      (ptGData P s).tensorMor (ptEvMor s (rkM i z)) (ptEvMor s (rkM j z'))
    rw [tensMorW_rk, ptEvMor_rkM, ptEvMor_rkM, ptEvMor_rkM]
    change _ = (ptGData P s).mkM (i + j)
      ((ptE _).symm (lift (ptE _ ((ptE _).symm (z ≫ fst _ _))) (ptE _ ((ptE _).symm (z' ≫ fst _ _))) ≫ P.tX i j s))
      ((ptE _).symm (lift (ptE _ ((ptE _).symm (z ≫ snd _ _))) (ptE _ ((ptE _).symm (z' ≫ snd _ _))) ≫ P.tG i j))
    simp only [ptE_symm_apply, tensMs, Category.assoc, lift_fst, lift_snd, comp_lift_assoc, lift_fst_assoc,
      lift_snd_assoc]
  morMap_sym a b := by
    obtain ⟨i, y, rfl⟩ := exists_rkO s a
    obtain ⟨j, y', rfl⟩ := exists_rkO s b
    show ptEvMor s (symW (rkO i y) (rkO j y')) = (ptGData P s).sym (ptEvOb s (rkO i y)) (ptEvOb s (rkO j y'))
    rw [symW_rk, ptEvMor_rkM, ptEvOb_rkO, ptEvOb_rkO]
    change _ = (ptGData P s).mkM (i + j)
      ((ptE _).symm (lift (ptE _ ((ptE _).symm y)) (ptE _ ((ptE _).symm y')) ≫ P.tX i j s))
      ((ptE _).symm (lift (ptE _ ((ptE _).symm y)) (ptE _ ((ptE _).symm y')) ≫ P.sig i j s))
    simp only [ptE_symm_apply, symMs, Category.assoc, lift_fst, lift_snd]

end StableAdams.ArithmeticFractureSquare.Coherent
