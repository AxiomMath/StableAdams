module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Unitary
public import StableAdams.RingTheory.Localization.Int.AtPrime
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PiZero
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Stable.Simplicial
import StableAdams.AlgebraicTopology.GammaSpace.Connectivity.LevelUniverseZero
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.PositiveStableHomotopy
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.Connective
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coefficient leg of the rank cospan: `Hℤ → H R` and the rank of `kuLoc` to `H R`

For an abelian group `R` and an additive map `c : ℤ →+ R` (in particular `R = ℤ_{(p)} = StableAdams.ArithmeticFractureSquare.PLocal.R p` with
the actual cast, `coefP`):

* **`HR R = ∇Γ(R)`**, the Eilenberg–MacLane spectrum of the discrete Γ-space (the model of `Hℤ` itself, for `R = ℤ`);
* **`coefMap c : Hℤ ⟶ H R = ∇(Γ(c))`**, and **`coefMap_vertex`**: on `π₀`, in the conventional identifications
  `vertexAddEquiv`, it is `c`;
* **`isZero_stableHomotopyGroup_HR`**: `π_q(H R) = 0` for `q ≠ 0` (positive and negative vanishing);
* **`kuLocToHR c = kuLocToHZ ≫ coefMap c`**, the integral rank followed by the coefficient map, which is literally
  `∇(kLocRank ≫ natToInt ≫ Γ(c))` (**`kuLocToHR_eq`**);
* **`isZero_stableHomotopyGroup_kuLoc`**: `kuLoc L` is connective;
* `coefP`, **`coefP_injective`**: the cast `ℤ → ℤ_{(p)}` is injective.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.HZ
 StableAdams.ConnectiveComplexKTheory.KGeom

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (R : Type) [AddCommGroup R]

/-- **The Eilenberg–MacLane spectrum `H R`** of the discrete Γ-space `Γ(R)`. -/
abbrev HR : Spectrum.{0} := (gammaSpace R).nabla

variable {R} (c : ℤ →+ R)

/-- **The coefficient map `Hℤ ⟶ H R`.** -/
abbrev coefMap : HZ ⟶ HR R := GammaSpace.nablaMap (gammaMonoidMap c)

/-- **On `π₀` the coefficient map is `c`.** -/
theorem coefMap_vertex (m : ℤ) :
    (Spectrum.stableHomotopyGroupMap (coefMap c) 0).hom (vertexAddEquiv ℤ m) = vertexAddEquiv R (c m) :=
  vertexClass_natural c m

variable (R) in
/-- **`π_q(H R) = 0` for `q ≠ 0`.** -/
theorem isZero_stableHomotopyGroup_HR (q : ℤ) (hq : q ≠ 0) : IsZero ((HR R).stableHomotopyGroup q) := by
  rcases lt_or_gt_of_ne hq with h | h
  · exact isZero_stableHomotopyGroup_monoidGamma R q h
  · exact isZero_stableHomotopyGroup_gammaSpace_of_pos R q h

variable {L : SSet.{0} ⥤ SSet.{0}} (η : 𝟭 SSet.{0} ⟶ L)

variable (L) in
/-- **The rank of `kuLoc L` to `H R`.** -/
abbrev kuLocToHR : kuLoc L ⟶ HR R := kuLocToHZ L ≫ coefMap c

variable (L) in
theorem kuLocToHR_eq : kuLocToHR c L = GammaSpace.nablaMap (kLocRank L ≫ natToInt ≫ gammaMonoidMap c) := rfl

attribute [local instance] StrictSequentialSpectrumModel.StrictModel.strictModel SequentialStableModelStructure.stableModelCategory
  SequentialStableModelStructure.stableSimplicialCategory

/-- **`kuLoc L` is connective**: `π_q = 0` for `q < 0` (connectivity of every `∇`). -/
theorem isZero_stableHomotopyGroup_kuLoc (L : SSet.{0} ⥤ SSet.{0}) (q : ℤ) (hq : q < 0) :
    IsZero ((kuLoc L).stableHomotopyGroup q) :=
  StableAdams.ConnectiveComplexKTheory.GammaConnectivity.isZero_stableHomotopyGroup_nabla _ q hq

/-! ### The coefficient `ℤ → ℤ_{(p)}` -/

section PLocal

variable (p : ℕ) [Fact p.Prime]

/-- **The actual coefficient `ℤ → ℤ_{(p)}`.** -/
abbrev coefP : ℤ →+ StableAdams.ArithmeticFractureSquare.PLocal.R p := (Int.castRingHom (StableAdams.ArithmeticFractureSquare.PLocal.R p)).toAddMonoidHom

theorem coefP_injective : Function.Injective (coefP p) := by
  have h := IsLocalization.injective (M := (StableAdams.ArithmeticFractureSquare.PLocal.P p).primeCompl) (StableAdams.ArithmeticFractureSquare.PLocal.R p)
    (Ideal.primeCompl_le_nonZeroDivisors (StableAdams.ArithmeticFractureSquare.PLocal.P p))
  intro m n hmn
  change (Int.castRingHom _) m = (Int.castRingHom _) n at hmn
  have e : ∀ k : ℤ, (Int.castRingHom (StableAdams.ArithmeticFractureSquare.PLocal.R p)) k = algebraMap ℤ (StableAdams.ArithmeticFractureSquare.PLocal.R p) k :=
    fun k => RingHom.congr_fun (RingHom.ext_int _ _) k
  exact h ((e m).symm.trans (hmn.trans (e n)))

end PLocal

end StableAdams.AlgebraicPermutativeCategories.RankLocal
