module

public import Mathlib.Tactic.Linter.HaveILetI
public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.Comparison
public import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.OfGrassmannian
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.KTheory.Telescope.StageLifting
import StableAdams.AlgebraicTopology.KTheory.ProjectionModel.OfGrassmannianInvariance
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section

open Topology
open StableAdams.ConnectiveComplexKTheory.KGeom StableAdams.ProjectionKZeroComparison
open StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory (VMonoid)

namespace StableAdams.ProjectionModelKZero

variable {X : Type} [TopologicalSpace X] [CompactSpace X] [PreconnectedSpace X]

omit [CompactSpace X] [PreconnectedSpace X] in
theorem ofGrass_grassFamilyOfRank (c : StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle C(X, ℂ))
    (n : ℕ) (h : ∀ x, (matrixFamily c x).rank = n) :
    ofGrass (grassFamilyOfRank c n h) = c := by
  cases c
  rfl

theorem cycle_rel_of_cycleClass_eq (x₀ : X)
    {c d : StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle C(X, ℂ)}
    (h : cycleClass x₀ c = cycleClass x₀ d) :
    StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.Cycle.Rel c d := by
  let n := (matrixFamily c x₀).rank
  have hr : (matrixFamily c x₀).rank = (matrixFamily d x₀).rank :=
    congrArg Sigma.fst h
  have hc : ∀ x, (matrixFamily c x).rank = n := fun x => rank_constant c x x₀
  have hd : ∀ x, (matrixFamily d x).rank = n :=
    fun x => (rank_constant d x x₀).trans hr.symm
  rw [cycleClass_eq_of_rank x₀ c n hc, cycleClass_eq_of_rank x₀ d n hd] at h
  have hh : (ginfC (grassFamilyOfRank c n hc)).Homotopic
      (ginfC (grassFamilyOfRank d n hd)) :=
    Quotient.exact (eq_of_heq (Sigma.mk.inj h).2)
  have hrel := ofGrass_rel_of_ginfC_homotopic _ _ hh
  simpa only [ofGrass_grassFamilyOfRank] using hrel

theorem projectionMonoid_bijective (x₀ : X) : Function.Bijective (projectionMonoid x₀) := by
  constructor
  · intro a b
    refine Quotient.inductionOn₂ a b ?_
    intro c d h
    exact Quotient.sound (cycle_rel_of_cycleClass_eq x₀ h)
  · rintro ⟨n, a⟩
    refine Quotient.inductionOn a ?_
    intro f
    obtain ⟨N, g, hg⟩ := exists_liftG_of_compact f
    refine ⟨VMonoid.mk (ofGrass g), ?_⟩
    rw [projectionMonoid_mk, cycleClass_ofGrass]
    congr 2
    exact ContinuousMap.ext hg

def projectionMonoidEquiv (x₀ : X) : VMonoid C(X, ℂ) ≃+ VectC X :=
  AddEquiv.ofBijective (projectionMonoid x₀) (projectionMonoid_bijective x₀)

section Nonempty
variable [Nonempty X]

def fixedClass : VectS X → VectC X :=
  Quotient.lift sclass (fun _ _ h => sclass_homotopic h)

theorem fixedClass_toS (a : VectC X) : fixedClass (toS a) = a := by
  obtain ⟨n, a⟩ := a
  induction a using Quotient.inductionOn with | h f => ?_
  exact sclass_sigC f

theorem toS_fixedClass (a : VectS X) : toS (fixedClass a) = a := by
  induction a using Quotient.inductionOn with | h f => ?_
  obtain ⟨n, g, hg⟩ := exists_rank_family f (Classical.arbitrary X)
  change toS (sclass f) = _
  rw [sclass_eq f g hg, toS_mk]
  congr 1
  exact ContinuousMap.ext fun x => (hg x).symm

theorem toS_bijective : Function.Bijective (toS : VectC X → VectS X) :=
  ⟨Function.LeftInverse.injective fixedClass_toS,
    Function.RightInverse.surjective toS_fixedClass⟩

def fixedRankEquiv : VectC X ≃+ VectS X := AddEquiv.ofBijective toS toS_bijective

end Nonempty

def positiveEquiv (x₀ : X) : VMonoid C(X, ℂ) ≃+ VectS X := by
  letI : Nonempty X := ⟨x₀⟩
  exact (projectionMonoidEquiv x₀).trans fixedRankEquiv

theorem positiveEquiv_apply (x₀ : X) (a : VMonoid C(X, ℂ)) :
    positiveEquiv x₀ a = toS (projectionMonoid x₀ a) := rfl

section GroupCompletion
variable {A B : Type*} [AddCommMonoid A] [AddCommMonoid B]

theorem lift_of {G : Type*} [AddCommGroup G] (f : A →+ G) (a : A) :
    Algebra.GrothendieckAddGroup.lift f (Algebra.GrothendieckAddGroup.of a) = f a :=
  DFunLike.congr_fun (Algebra.GrothendieckAddGroup.lift.symm_apply_apply f) a

theorem completion_hom_ext {G : Type*} [AddCommGroup G]
    {f g : Algebra.GrothendieckAddGroup A →+ G}
    (h : ∀ a, f (Algebra.GrothendieckAddGroup.of a) =
      g (Algebra.GrothendieckAddGroup.of a)) : f = g := by
  apply Algebra.GrothendieckAddGroup.lift.symm.injective
  exact AddMonoidHom.ext h

def completionEquiv (e : A ≃+ B) :
    Algebra.GrothendieckAddGroup A ≃+ Algebra.GrothendieckAddGroup B := by
  let f := Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp e.toAddMonoidHom)
  let g := Algebra.GrothendieckAddGroup.lift
    (Algebra.GrothendieckAddGroup.of.comp e.symm.toAddMonoidHom)
  have hf : g.comp f = AddMonoidHom.id _ := by
    apply completion_hom_ext
    intro a
    change g (f (Algebra.GrothendieckAddGroup.of a)) = _
    simp only [f, g, lift_of, AddMonoidHom.comp_apply]
    exact congrArg Algebra.GrothendieckAddGroup.of (e.symm_apply_apply a)
  have hg : f.comp g = AddMonoidHom.id _ := by
    apply completion_hom_ext
    intro b
    change f (g (Algebra.GrothendieckAddGroup.of b)) = _
    simp only [f, g, lift_of, AddMonoidHom.comp_apply]
    exact congrArg Algebra.GrothendieckAddGroup.of (e.apply_symm_apply b)
  exact
    { toFun := f
      invFun := g
      left_inv := fun x => DFunLike.congr_fun hf x
      right_inv := fun x => DFunLike.congr_fun hg x
      map_add' := f.map_add }

end GroupCompletion

def thetaEquiv (x₀ : X) : StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace X ≃+ KZeroS X :=
  completionEquiv (positiveEquiv x₀)

theorem thetaEquiv_apply (x₀ : X) (a : StableAdams.SphereKTheory.ComplexTopologicalKTheory.KTheory.KZeroSpace X) :
    thetaEquiv x₀ a = theta x₀ a := rfl

end StableAdams.ProjectionModelKZero
