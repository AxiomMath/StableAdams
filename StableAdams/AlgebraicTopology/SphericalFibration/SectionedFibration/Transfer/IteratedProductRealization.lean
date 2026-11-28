module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.Transfer.WeakEquivalence
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.SimplexProduct
public import StableAdams.Topology.Homotopy.SerreFibration.TrivialFibration
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.SerreFibration.FiberwiseComparison
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realization of an iterated finite product

For a finite family `A : Fin k → SSet.{u}` (the empty family included):

* `projU A r : sprodU A ⟶ A r`: the coordinate projections of the iterated product; `sprodLiftU_projU`,
  `sprodMapU_projU`: they recover the lifts and products of maps;
* `realPairU A : |sprodU A| → ∏_r |A r|`: the pairing of the realized projections;
* **`weq_realPairU`**: it is a cubical weak equivalence (induction from the compact-test homeomorphism
  `StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.isCTHomeo_coord`; the empty product is a point).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU

/-- The coordinate projections of the iterated product. -/
def projU : ∀ {k : ℕ} (A : Fin k → SSet.{u}) (r : Fin k), sprodU A ⟶ A r
  | _ + 1, _, ⟨0, _⟩ => fst _ _
  | _ + 1, A, ⟨i + 1, h⟩ => snd _ _ ≫ projU (fun t => A t.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩

theorem sprodLiftU_projU : ∀ {k : ℕ} {X : SSet.{u}} {A : Fin k → SSet.{u}} (f : ∀ t, X ⟶ A t) (r : Fin k),
    sprodLiftU f ≫ projU A r = f r
  | _ + 1, _, _, _, ⟨0, _⟩ => lift_fst _ _
  | _ + 1, _, _, f, ⟨i + 1, h⟩ => by
    change lift (f 0) (sprodLiftU fun t => f t.succ) ≫ snd _ _ ≫ projU _ _ = _
    rw [← Category.assoc, lift_snd, sprodLiftU_projU]
    rfl

theorem sprodMapU_projU : ∀ {k : ℕ} {A B : Fin k → SSet.{u}} (f : ∀ t, A t ⟶ B t) (r : Fin k),
    sprodMapU f ≫ projU B r = projU A r ≫ f r
  | _ + 1, _, _, _, ⟨0, _⟩ => tensorHom_fst _ _
  | _ + 1, A, B, f, ⟨i + 1, h⟩ => by
    change (f 0 ⊗ₘ sprodMapU fun t => f t.succ) ≫ snd (B 0) (sprodU fun t => B t.succ) ≫
        projU (fun t => B t.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩ =
      (snd (A 0) (sprodU fun t => A t.succ) ≫ projU (fun t => A t.succ) ⟨i, Nat.lt_of_succ_lt_succ h⟩) ≫
        f (Fin.succ ⟨i, Nat.lt_of_succ_lt_succ h⟩)
    rw [← Category.assoc, tensorHom_snd, Category.assoc, sprodMapU_projU, Category.assoc]

/-- `X 0 × ∏_r X r.succ ≃ₜ ∏_r X r`. -/
def finConsHomeo {k : ℕ} (X : Fin (k + 1) → Type*) [∀ r, TopologicalSpace (X r)] :
    X 0 × (∀ r : Fin k, X r.succ) ≃ₜ ∀ r, X r where
  toFun x := Fin.cons x.1 x.2
  invFun y := (y 0, fun r => y r.succ)
  left_inv _ := rfl
  right_inv y := funext fun r => Fin.cases rfl (fun _ => rfl) r
  continuous_toFun := continuous_pi fun r => Fin.cases continuous_fst
    (fun i => (continuous_apply i).comp continuous_snd) r
  continuous_invFun := (continuous_apply 0).prodMk (continuous_pi fun r => continuous_apply r.succ)

/-- The pairing of the realized projections `|∏_r A r| → ∏_r |A r|`. -/
def realPairU {k : ℕ} (A : Fin k → SSet.{u}) : C(SSet.toTop.obj (sprodU A), ∀ r, SSet.toTop.obj (A r)) :=
  ContinuousMap.pi fun r => (SSet.toTop.map (projU A r)).hom

theorem realPairU_succ {k : ℕ} (A : Fin (k + 1) → SSet.{u}) :
    realPairU A = ((finConsHomeo fun r => SSet.toTop.obj (A r)) :
        C((SSet.toTop.obj (A 0)) × (∀ r : Fin k, SSet.toTop.obj (A r.succ)), _)).comp
      (((ContinuousMap.id _).prodMap (realPairU fun t => A t.succ)).comp
        ⟨StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.coord (A 0) (sprodU fun t => A t.succ),
          StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.continuous_coord _ _⟩) := by
  ext z r
  refine Fin.cases ?_ (fun i => ?_) r
  · rfl
  · change (SSet.toTop.map (snd _ _ ≫ projU (fun t => A t.succ) i)).hom z =
      (SSet.toTop.map (projU (fun t => A t.succ) i)).hom ((SSet.toTop.map (snd _ _)).hom z)
    rw [Functor.map_comp]; rfl

/-- **The realization of an iterated finite product is weakly the product of the realizations.** -/
theorem weq_realPairU : ∀ {k : ℕ} (A : Fin k → SSet.{u}), IsCubicalWeakEquivalence (realPairU A)
  | 0, A => by
    have hK : StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.LSub (sprodU A) := fun _ => ⟨fun _ _ => rfl⟩
    have : Subsingleton (SSet.toTop.obj (sprodU A)) := StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.real_sub _ hK PUnit.unit
    have : Nonempty (SSet.toTop.obj (sprodU A)) := ⟨StableAdams.ArithmeticFractureSquare.RigidReedyU.AFS.realPt _ hK PUnit.unit⟩
    exact isCubicalWeakEquivalence_of_subsingleton _ _ (isCubicalWeakEquivalence_id _)
  | k + 1, A => by
    rw [realPairU_succ]
    refine (isCubicalWeakEquivalence_homeomorph _).comp ?_
    refine IsCubicalWeakEquivalence.comp ?_ ?_
    · exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
        (StableAdams.GammaSpaceHomotopyTheory.IsWeakHomotopyEquivalence.prodMap
          (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
            (isCubicalWeakEquivalence_id _))
          (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
            (weq_realPairU fun t => A t.succ)))
    · exact StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_of_isWeakHomotopyEquivalence
        (StableAdams.GammaSpaceHomotopyTheory.ProdSimplex.isCTHomeo_coord _ _).isWeakHomotopyEquivalence

end StableAdams.ArithmeticFractureSquare.RigidReedyU.SecU
