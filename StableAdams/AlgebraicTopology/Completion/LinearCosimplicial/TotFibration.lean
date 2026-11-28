module

public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.Kernel
public import StableAdams.AlgebraicTopology.SimplicialModule.Fibration.Fiber
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.SurjectiveReedyFibration
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.TowerConnectivity
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.Iterated
public import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.HomotopyInvariance
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Totalizations of pointed linear objects: Kan complexes, fibrations, fibres

For pointed linear cosimplicial simplicial sets and a linear map `g : A ⟶ B`, surjective in every
cosimplicial and simplicial degree:

* `kanComplex_tot`: `Tot A` is a Kan complex;
* `totZero`: the zero vertex of `Tot A`, `totZero_map`;
* `fibration_tot_of_surjective`: `Tot g` is a Kan fibration;
* **`totKerIso`**: `Tot (ker g)` is the fibre of `Tot g` over the zero vertex.
-/

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal

open StableAdams.ArithmeticFractureSquare.Reedy StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.Totalization StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.BKCompleteness SSet
  SSet.modelCategoryQuillen

namespace PtLin

variable {R : Type u} [CommRing R] {A B : PtLin R}

/-- `Tot A` is a Kan complex. -/
instance kanComplex_tot (A : PtLin R) : KanComplex (Tot.obj A.Z) :=
  BKCoefficient.tot_kanComplex_of_reedyFib A.Z (reedyFib_of_linear A.L)

/-- The zero map `Δ[0] ⟶ Tot A`. -/
def totZeroMap (A : PtLin R) : (Δ[0] : SSet.{u}) ⟶ Tot.obj A.Z := totLift A.zeroSection

/-- The zero vertex of `Tot A`. -/
def totZero (A : PtLin R) : (Tot.obj A.Z) _⦋0⦌ := SSet.yonedaEquiv A.totZeroMap

lemma zeroSection_comp (g : Hom A B) : A.zeroSection ≫ g.φ = B.zeroSection := by
  ext n p x
  change (g.φ.app n).app p ((A.zeroSection.app n).app p x) = (B.zeroSection.app n).app p x
  rw [zeroSection_app_app, zeroSection_app_app, ← g.h.E_fL, map_zero]

lemma totZeroMap_comp (g : Hom A B) : A.totZeroMap ≫ Tot.map g.φ = B.totZeroMap := by
  rw [totZeroMap, totLift_comp, zeroSection_comp]
  rfl

lemma totZero_map (g : Hom A B) : (Tot.map g.φ).app _ A.totZero = B.totZero := by
  rw [totZero, totZero, ← totZeroMap_comp g, SSet.yonedaEquiv_comp]

/-- **`Tot` of a surjective linear map is a Kan fibration.** -/
theorem fibration_tot_of_surjective (g : Hom A B)
    (hs : ∀ n p, Function.Surjective (g.h.fL n p)) : Fibration (Tot.map g.φ) :=
  (BKCoefficient.tot_fibration_of_reedyFib g.φ (reedyFib_of_linearHom_surjective g.h hs)).2

/-- Simplices of `Tot (const Δ[0])` are unique. -/
lemma tot_const_pt_eq {r : SimplexCategoryᵒᵖ}
    (x y : (Tot.obj ((CosimplicialObject.const SSet.{u}).obj (Δ[0] : SSet.{u}))).obj r) :
    x = y := by
  apply NatTrans.ext
  funext n
  ext q z
  exact pt_eq q _ _

/-- **The fibre of `Tot g` over the zero vertex is `Tot (ker g)`.** -/
def totKerIso (g : Hom A B) :
    (Tot.obj (sub g.kerFam).Z) ≅ (fibre (Tot.map g.φ) B.totZero : SSet.{u}) := by
  have hP := (isPullback_ker g).map Tot
  let e₀ : (Tot.obj (sub g.kerFam).Z) _⦋0⦌ := (sub g.kerFam).totZero
  have h1 : (Tot.map (subInc g.kerFam)).app _ e₀ = A.totZero :=
    totZero_map ⟨subInc g.kerFam, subIncHom g.kerFam⟩
  have h2 : (Tot.map g.φ).app _ A.totZero = B.totZero := totZero_map g
  refine ?_ ≪≫ fibreIsoOfIsPullback hP e₀ ≪≫ ?_
  · have htop : (⊤ : (Tot.obj (sub g.kerFam).Z).Subcomplex) =
        fibre (Tot.map (subToPt g.kerFam)) ((Tot.map (subToPt g.kerFam)).app _ e₀) := by
      ext r x
      rw [mem_fibre_iff]
      exact iff_of_true trivial (tot_const_pt_eq _ _)
    exact (Subcomplex.topIso _).symm ≪≫ eqToIso (by rw [htop])
  · rw [h1, h2]

end PtLin

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Principal
