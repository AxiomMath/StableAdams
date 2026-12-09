module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.FiniteCovering
public import StableAdams.AlgebraicTopology.GammaSpace.May.SingularNerve
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.May.Graded.CategoryTopology
import StableAdams.AlgebraicTopology.GammaSpace.May.RigidSection.InverseImageLift
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The May Γ-space of a graded topological permutative category, graded over `𝒩`

For `P : GradedTPC.{0}` the singular-nerve May Γ-space `BA = maySingGamma P.toContPermCat` is graded
by the singleton ranks `rank(a)_t = grade(a_{0,t})` of its vertex objects:

* generic: for a continuous, arrow-invariant, discrete-valued `ρ` on the objects of an internal category, `ρ` is
  constant on the vertices of every string (`gRank_string`) and on all points of every singular simplex
  (`gRank_simplex`: the standard simplex is connected), invariant under simplicial operators (`gRank_map`) and
  transported along internal functors (`gRank_singNerveMap`);
* `rank_src_tgt`: total arrows of `𝒜(𝐧)` preserve ranks;
* **`mayGraded P : GradedGamma.{0}`** with `grade_map` and `grade_act` (`rank(d^𝒜 a) = d_* rank(a)`,
  `rank_reindex`; `extGrade_push`), so `BA → 𝒩`.
-/

open CategoryTheory Opposite Topology StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.GammaSpaceHomotopyTheory

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

/-! ### Invariants constant on singular simplices (generic) -/

section Generic

variable {C D : ContArrowCat.{0}} {R R' : Type} [TopologicalSpace R] [DiscreteTopology R] (ρ : C.Ob → R)

/-- A singular simplex of `B_sing C` as a continuous map from the standard simplex. -/
def gsx {K : SimplexCategoryᵒᵖ} (σ : C.singNerve.obj K) :
    C(stdSimplex ℝ (Fin (K.unop.len + 1)), C.internalNerve.obj K) :=
  TopCat.toSSetObjEquivSet (C.internalNerve.obj K) K σ

/-- The string of a point of a singular simplex. -/
abbrev gsxAt {K : SimplexCategoryᵒᵖ} (σ : C.singNerve.obj K) (w : stdSimplex ℝ (Fin (K.unop.len + 1))) :
    C.Level K.unop.len := gsx σ w

/-- The invariant of a simplex, at an arbitrary point and its first vertex. -/
def gRank {K : SimplexCategoryᵒᵖ} (σ : C.singNerve.obj K) : R := ρ ((gsxAt σ (Classical.arbitrary _)).obj 0)

variable {ρ}

theorem gRank_string (harr : ∀ m : C.Mor, ρ (C.src m) = ρ (C.tgt m)) {k : ℕ} (F : C.Level k) (j : Fin (k + 1)) :
    ρ (F.obj j) = ρ (F.obj 0) := by
  let f := ((F.map (homOfLE (Fin.zero_le j)) : _ ⟶ _) : ArrowCat.Hom _ _ _)
  exact (congrArg ρ f.tgt_eq).symm.trans ((harr f.val).symm.trans (congrArg ρ f.src_eq))

theorem gRank_simplex (hρ : Continuous ρ) (harr : ∀ m : C.Mor, ρ (C.src m) = ρ (C.tgt m)) {K : SimplexCategoryᵒᵖ}
    (σ : C.singNerve.obj K) (w : stdSimplex ℝ (Fin (K.unop.len + 1))) (j : Fin (K.unop.len + 1)) :
    ρ ((gsxAt σ w).obj j) = gRank ρ σ := by
  refine (gRank_string harr (gsxAt σ w) j).trans ?_
  exact PreconnectedSpace.constant (α := stdSimplex ℝ (Fin (K.unop.len + 1))) inferInstance
    (f := fun w => ρ ((gsxAt σ w).obj 0)) (hρ.comp ((ContArrowCat.continuous_obj (A := C) 0).comp (gsx σ).continuous))

theorem gRank_map (hρ : Continuous ρ) (harr : ∀ m : C.Mor, ρ (C.src m) = ρ (C.tgt m)) {K L : SimplexCategoryᵒᵖ}
    (θ : K ⟶ L) (σ : C.singNerve.obj K) : gRank ρ (C.singNerve.map θ σ) = gRank ρ σ := by
  obtain ⟨w', j, h⟩ : ∃ w' j, (gsxAt (C.singNerve.map θ σ) (Classical.arbitrary _)).obj 0 = (gsxAt σ w').obj j :=
    ⟨stdSimplex.map θ.unop (Classical.arbitrary _), _, congrArg (fun F : C.Level L.unop.len => F.obj 0)
      (TopCat.toSSetObjEquivSet_naturality_apply (X := C.internalNerve.obj L) θ.unop
        ((TopCat.toSSet.map (C.internalNerve.map θ)).app K σ) (Classical.arbitrary _))⟩
  exact (congrArg ρ h).trans (gRank_simplex hρ harr σ w' j)

theorem gRank_singNerveMap (hρ : Continuous ρ) (harr : ∀ m : C.Mor, ρ (C.src m) = ρ (C.tgt m))
    (Φ : ContArrowFunctor C D) (ρ' : D.Ob → R') (f : R → R') (hΦ : ∀ a, ρ' (Φ.obMap a) = f (ρ a))
    {K : SimplexCategoryᵒᵖ} (σ : C.singNerve.obj K) : gRank ρ' (Φ.singNerveMap.app K σ) = f (gRank ρ σ) := by
  obtain ⟨w, h⟩ : ∃ w, (gsxAt (Φ.singNerveMap.app K σ) (Classical.arbitrary _)).obj 0 = Φ.obMap ((gsxAt σ w).obj 0) :=
    ⟨_, rfl⟩
  rw [gRank, h, hΦ, gRank_simplex hρ harr σ w 0]

end Generic

/-! ### Ranks of May objects -/

variable (P : GradedTPC.{0})

/-- The May category `𝒜(𝐧)` of `P`, as an internal category. -/
abbrev mayCatAt (n : ℕ) : ContArrowCat.{0} := (mayAt P.toContPermCat (FinPt.of n)).toContArrowCat

theorem grade_src_eq_tgt (m : P.Mor) : P.grade (P.src m) = P.grade (P.tgt m) :=
  (congrArg Sigma.fst (P.src_eq m)).trans (congrArg Sigma.fst (P.tgt_eq m)).symm

theorem rank_src_tgt {n : ℕ} (f : MayArr P.toPermCat (Fin (n + 1)) 0) :
    P.rank n (show MayTop P.toContPermCat _ _ from f.src) = P.rank n (show MayTop P.toContPermCat _ _ from f.tgt) := by
  funext t
  change P.grade (f.src.ob (single t)) = P.grade (f.tgt.ob (single t))
  rw [← MayArr.src_cv, ← MayArr.tgt_cv]
  exact grade_src_eq_tgt P _

theorem rank_arr (n : ℕ) (m : (mayCatAt P n).Mor) :
    P.rank n ((mayCatAt P n).src m) = P.rank n ((mayCatAt P n).tgt m) :=
  rank_src_tgt P (show MayArr P.toPermCat (Fin (n + 1)) 0 from m)

/-- The rank of a singular simplex of `B_sing 𝒜(𝐧)`. -/
def simplexRank {n : ℕ} {K : SimplexCategoryᵒᵖ} (σ : (mayCatAt P n).singNerve.obj K) :
    {t : Fin (n + 1) // t ≠ 0} → ℕ :=
  gRank (C := mayCatAt P n) (P.rank n) σ

/-- The rank as a grade vector. -/
def objGrade {n : ℕ} (r : {t : Fin (n + 1) // t ≠ 0} → ℕ) : Vec n := extGrade r

theorem extGrade_push {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (J : NatGrade (Fin (m + 1)) 0) :
    objGrade (fun s : {t : Fin (n + 1) // t ≠ 0} => NatGrade.push d.toFun 0 J s.1) =
      MonoidGamma.push d (show Vec m from J) := by
  apply Subtype.ext
  funext t
  by_cases ht : t = 0
  · subst ht
    simp [objGrade, extGrade, MonoidGamma.push]
  · simp only [objGrade, extGrade, ht, dite_false]
    rw [NatGrade.push_apply_of_ne _ _ ht]
    simp [MonoidGamma.push, ht]

/-- **The May Γ-space of `P`, graded over `𝒩` by the singleton ranks.** -/
def mayGraded : GradedGamma.{0} where
  E := maySingGamma P.toContPermCat
  grade n K σ := objGrade (simplexRank P (n := n) σ)
  grade_map n K L θ σ := congrArg objGrade
    (gRank_map (C := mayCatAt P n) (GradedTPC.continuous_rank (P := P) (n := n)) (rank_arr P n) θ σ)
  grade_act {m n} d K σ := by
    change objGrade (gRank (C := mayCatAt P n) (P.rank n)
      ((arrowOf ((mayGammaOnGammaSkeleton P.toContPermCat).map d)).singNerveMap.app K σ)) = _
    exact (congrArg objGrade (gRank_singNerveMap (C := mayCatAt P m) (D := mayCatAt P n)
      (GradedTPC.continuous_rank (P := P) (n := m)) (rank_arr P m) _ (P.rank n)
      (fun r s => NatGrade.push d.toFun 0 (extGrade r) s.1)
      (fun a => StableAdams.ConnectiveComplexKTheory.Graded.rank_reindex P d.toFun a rfl) σ)).trans (extGrade_push d _)

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
