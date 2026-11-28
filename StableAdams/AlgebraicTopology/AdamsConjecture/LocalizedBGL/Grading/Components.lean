module

public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.RealizationComparison.Equivalence
public import StableAdams.AlgebraicTopology.GammaSpace.Special.PiZeroMonoid
import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
import StableAdams.AlgebraicTopology.GammaSpace.DiscretePiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Components of the literal GL zero Γ-space

The grading is constant along edges. Connected grading fibres and actual
vertices identify the one-factor components with their natural-number ranks.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
open StableAdams.ArithmeticFractureSquare.Coherent StableAdams.ArithmeticFractureSquare.ModP.Et StableAdams.EtaleHomotopyType.RigidNerveEtaleComparison
open StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.EtGamma
noncomputable section
universe u
set_option autoImplicit false
namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval

/-- The actual grading, descended along simplicial connected components. -/
def gradingComponent (G : GradedGamma.{u}) (n : ℕ) :
    (G.E.level n).π₀ → Vec n :=
  SSet.π₀.lift (G.grade n (op ⦋0⦌)) fun x y e => by
    have hs := G.grade_map n (SimplexCategory.δ (1 : Fin 2)).op e.edge
    have ht := G.grade_map n (SimplexCategory.δ (0 : Fin 2)).op e.edge
    change G.grade n (op ⦋0⦌) ((G.E.level n).δ 1 e.edge) =
      G.grade n (op ⦋1⦌) e.edge at hs
    change G.grade n (op ⦋0⦌) ((G.E.level n).δ 0 e.edge) =
      G.grade n (op ⦋1⦌) e.edge at ht
    rw [e.src_eq] at hs
    rw [e.tgt_eq] at ht
    exact hs.trans ht.symm

/-- A vertex component retains its literal grade vector. -/
theorem gradingComponent_mk (G : GradedGamma.{u}) (n : ℕ) (x : G.E.level n _⦋0⦌) :
    gradingComponent G n (SSet.π₀.mk x) = G.grade n (op ⦋0⦌) x := rfl

/-- Forget the grade proof in an actual grading fibre. -/
def gradingFiberIncl (G : GradedGamma.{u}) (n : ℕ) (I : Vec n) :
    G.fiber n I ⟶ G.E.level n where
  app _ := TypeCat.ofHom Subtype.val
  naturality _ _ _ := rfl

/-- Connected grading fibres make the actual component grading injective. -/
theorem gradingComponent_injective (G : GradedGamma.{u}) (n : ℕ)
    (hf : ∀ I, Subsingleton (G.fiber n I).π₀) :
    Function.Injective (gradingComponent G n) := by
  intro a b hab
  obtain ⟨x, rfl⟩ := SSet.π₀.mk_surjective a
  obtain ⟨y, rfl⟩ := SSet.π₀.mk_surjective b
  let I := G.grade n (op ⦋0⦌) x
  let xf : G.fiber n I _⦋0⦌ := ⟨x, rfl⟩
  let yf : G.fiber n I _⦋0⦌ := ⟨y, hab.symm⟩
  exact congrArg (SSet.mapπ₀ (gradingFiberIncl G n I))
    (@Subsingleton.elim (G.fiber n I).π₀ (hf I) (SSet.π₀.mk xf) (SSet.π₀.mk yf))

/-- Actual vertices in each connected grading fibre make the component grading bijective. -/
theorem gradingComponent_bijective (G : GradedGamma.{u}) (n : ℕ)
    (hf : ∀ I, Subsingleton (G.fiber n I).π₀)
    (v : ∀ I, G.fiber n I _⦋0⦌) :
    Function.Bijective (gradingComponent G n) :=
  ⟨gradingComponent_injective G n hf,
    fun I => ⟨SSet.π₀.mk (v I).val, (v I).property⟩⟩

/-- An actual vertex in every one-factor GL zero-support section. -/
def topGL_zero_vertex (eT : Vtx (singularAnalyticRealization (𝟭 SSet.{0}))) (I : Vec 1) :
    (((glDiskRigidSections (singularAnalyticRealization (𝟭 SSet.{0})) eT).X.sec 1 I).obj (zeroRS 1)) _⦋0⦌ := by
  let _ := isIso_glPsi 1 I (zeroRS 1)
  exact (glSec eT 1 I (zeroRS 1)).app (op ⦋0⦌)
    (ULift.up (((asIso (glPsi 1 I (zeroRS 1))).inv).app (op ⦋0⦌)
      (glVtx 1 I (zeroRS 1))))

/-- One-factor natural-number grade vectors are determined by their nonbasepoint rank. -/
theorem vecOne_rank_bijective : Function.Bijective (fun I : Vec 1 => I.val 1) := by
  constructor
  · intro I J h
    exact MonoidGamma.vec_one_ext ℕ h
  · intro n
    exact ⟨MonoidGamma.single n, MonoidGamma.single_one n⟩

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.SegalInterval
