module

public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.BlockFold.GammaMapFiberwiseEquiv
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.FiberMap
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.BlockInclusionFiber
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.QuotientMap
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.StructureMapFiber.OverBaseVertex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibres of the Γ map over every base vertex

The fibre square `barGamRes_fib` and its quotient version are stated at the actual base vertex `y₀`
only. Over an arbitrary base vertex `y ∈ (B_I)_0` the fibre inclusion is `a ↦ (a, g_y)`, where `g_y`
is the free `GL_I^+` coordinate of `y`; its labels are trivial (a vertex has no labels). The base
map of the Γ map sends **every** base vertex to the actual target base vertex. Hence:

* `bundleProj_incl_rigid_at`, `labs_incl_rigid_at`, `x0_incl_rigid_at`: the fibre inclusion over any
  vertex;
* `baseGam_vertex`: every base vertex goes to the target base vertex;
* **`barGamRes_fib_at`**: the strict fibre square over any vertex `y`, with the same actual fibre
  map `fibGamRes`;
* **`quotIncl_quotGam_at`**: the strict quotient fibre square over any vertex `y`, with the same
  strict quotient fibre map;
* **`weq_fib_quotGam_at`**: the vertex fibre of the quotient Γ map over every base vertex is a weak
  equivalence.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.PolarDeformationRetraction StableAdams.ConnectiveComplexKTheory StableAdams.ConnectiveComplexKTheory.GammaBar StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

/-! ### The fibre inclusion over an arbitrary base vertex -/

section Incl

variable (n : ℕ) (I : Fin n → ℕ) (S : Finset (Fin n)) (y : BB I _⦋0⦌)

theorem bundleProj_incl_rigid_at {k : ℕ} (a : Untwist.singF (FibX n I S) _⦋k⦌) :
    (bundleProj (rigidGL n I S)).app _ (((rigidUntwist n I S).incl y).app _ a) =
      (barCat ((∀ t, (rigidFam n I S).G t) × GLPlus n I)).singBase PUnit.unit (op ⦋k⦌) := by
  refine ((rigidUntwist n I S).bundleProj_incl y a).trans ?_
  have h : (bundleProj (rigidGL n I ∅)).app _ y =
      (barCat ((∀ t, (rigidFam n I S).G t) × GLPlus n I)).singBase PUnit.unit (op ⦋0⦌) :=
    bar_ext fun _ => funext fun i => i.elim0
  refine (congrArg _ h).trans ?_
  exact map_singBase _ _ _

theorem labs_incl_rigid_at {k : ℕ} (a : Untwist.singF (FibX n I S) _⦋k⦌) (t : Simp k) :
    labs _ ((bundleProj (rigidGL n I S)).app _ (((rigidUntwist n I S).incl y).app _ a)) t = fun _ => 1 := by
  rw [bundleProj_incl_rigid_at, labs_singBase]

theorem x0_incl_rigid_at {k : ℕ} (a : Untwist.singF (FibX n I S) _⦋k⦌) (t : Simp k) :
    x0 (((rigidUntwist n I S).incl y).app _ a) t =
      (TopCat.toSSetObjEquivSet _ _ a t, (x0 y (stdSimplex.map (SimplexCategory.const ⦋k⦌ ⦋0⦌ 0) t)).2) :=
  (rigidUntwist n I S).x0_incl y a t

end Incl

/-! ### Base vertices -/

theorem baseGam_vertex {m n : ℕ} (d : Fin m → Option (Fin n)) (I : Fin m → ℕ) (y : BB I _⦋0⦌) :
    (baseGam d I).app _ y = y₀ n (gamI d I) :=
  action_ext (ContinuousMap.ext fun _ => Prod.ext (Subsingleton.elim _ _) rfl)
    (bar_ext fun _ => funext fun i => i.elim0)

/-! ### Strict fibre squares of the bars over an arbitrary base vertex -/

section Gam

variable {m n : ℕ} (d : Fin m → Option (Fin n)) (I : Fin m → ℕ) (s : Fin n)

/-- **Fibre square of the restriction of `d^E` over any base vertex.** -/
theorem barGamRes_fib_at (y : BB I _⦋0⦌) :
    (rigidUntwist m I (gPre d s)).incl y ≫ barGamRes d I s =
      TopCat.toSSet.map (fibGamRes d I s) ≫ (rigidUntwist n (gamI d I) {s}).incl (y₀ n (gamI d I)) := by
  refine NatTrans.ext (funext fun j => ConcreteCategory.hom_ext _ _ fun a => ?_)
  induction j using Opposite.rec with | op j =>
  obtain ⟨j⟩ := j
  refine action_ext (ContinuousMap.ext fun t => ?_) (bar_ext fun t => ?_)
  · exact (congrArg (Prod.map (resX (gamX d I) (Finset.subset_univ _) (gam_hP d I s))
        (1 : GLPlus m I →* GLPlus n (gamI d I))) (x0_incl_rigid_at m I _ y a t)).trans
      (x0_incl_rigid n (gamI d I) _ ((TopCat.toSSet.map (fibGamRes d I s)).app _ a) t).symm
  · refine (labs_actMap _ _ _ _ _ _ _ _ t).trans (funext fun i => ?_)
    exact ((congrArg ((gamGrp d I).prodMap 1) (congrFun (labs_incl_rigid_at m I _ y a t) i)).trans
      (map_one _)).trans
      (congrFun (labs_incl_rigid n (gamI d I) _ ((TopCat.toSSet.map (fibGamRes d I s)).app _ a) t) i).symm

end Gam

/-! ### Strict quotient fibre squares over an arbitrary base vertex -/

section GamQ

variable {m n : ℕ} (d : Fin m → Option (Fin n)) (I : Fin m → ℕ) (s : Fin n)

/-- **Fibre square of the clause-(3) quotient Γ map over any base vertex.** -/
theorem quotIncl_quotGam_at (y : BB I _⦋0⦌) :
    quotIncl I (gPre d s) y ≫ quotGam d I s = qfGam d I s ≫ quotIncl (gamI d I) {s} (y₀ n (gamI d I)) := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, ← quotMap_fibre_square, Category.assoc, quotMap_quotGam, ← Category.assoc,
      barGamRes_fib_at, Category.assoc, quotMap_fibre_square, ← Category.assoc, ← Category.assoc, inl_qfGam,
      Category.assoc]
  · refine hom_ext_pt ?_
    change (quotGam d I s).app _ ((quotIncl I (gPre d s) y).app _ (qfBase I (gPre d s))) =
      (quotIncl (gamI d I) {s} (y₀ n (gamI d I))).app _ ((qfGam d I s).app _ (qfBase I (gPre d s)))
    rw [qfGam_qfBase, quotIncl_qfBase, quotIncl_qfBase, ← NatTrans.comp_app_apply, quotSec_quotGam,
      NatTrans.comp_app_apply, baseGam_vertex]

/-- **The vertex fibre of the clause-(3) quotient Γ map over any base vertex is a weak equivalence.** -/
theorem weq_fib_quotGam_at (y : BB I _⦋0⦌) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibMap _ _ (quotGam d I s) (baseGam d I) (quotGam_proj d I s)
      (SSet.yonedaEquiv.symm y)) :=
  weq_fibMap_of_qf _ (isPullback_quotTriv I _ y) (pb_target _ (baseGam_vertex d I y))
    (triv_square (quotIncl_quotGam_at d I s y)) (weq_qf_of_real (weq_real_qfGam d I s))

end GamQ

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
