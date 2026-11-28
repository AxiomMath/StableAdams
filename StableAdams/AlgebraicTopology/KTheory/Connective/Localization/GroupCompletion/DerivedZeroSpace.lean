module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WithRankZeroSpecial
public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.GroupCompletion.RankFiberFiniteType
public import StableAdams.AlgebraicTopology.KTheory.Telescope.HomologyDirectSum
import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Special
import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Localization
import StableAdams.AlgebraicTopology.AdamsConjecture.FractureSquare.SectionedFibration.FiberType.Localization
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.FramedTelescope.WeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Level one of the `𝒫_p`-localized virtual target: trivial `π₁` and the zigzag to `𝒫_p(Sing BU_st)`

For the grouplike special `sLocV 𝒫_p`:

* `PiOneTriv K`: `π₁(|K|, y)` is trivial at EVERY point `y`; **`piOneTriv_fwd`**, **`piOneTriv_bwd`** (transfer
  along a weak equivalence in either direction, `bijective_changeBasePt`), **`piOneTriv_coprod`**,
  **`piOneTriv_sigmaSS`** (`realizationSigmaHom`, `bijective_homotopyGroupMap_sigmaMk`);
* **`piOneTriv_pU`**, **`piOneTriv_fib_sLocV`**, **`piOneTriv_sLocV_one`**: `𝒫_p` of a good
  simplicial set, every rank fibre of `sLocV`, and level one `sLocV(𝟏)` have trivial `π₁` at every
  point;
* the space-level zigzag `zz1`, …, `zz4`, every leg a weak equivalence (`zz1_weak`, …, `zz4_weak`)
  and every sum indexed by the integral rank:
  `∐_w fib(locRankV) w ← ∐_w 𝒫_p(fib sRank w) → ∐_w 𝒫_p(rfib ρ₁ w)
   ← ∐_w 𝒫_p(rfib ρ₂ w) → ∐_w 𝒫_p(Sing BU_st)`, the last from the zigzag
  `sGamma(𝟏) ≅ B_sing S⁻¹𝒰 ← B_sing 𝒯fr → Sing T` and `fibreStableHomeo`;
* `fibSigmaIso_rank`: the level-one decomposition `sLocV(𝟏) ≅ ∐_w fib(locRankV) w` (`fibSigmaIso`)
  is indexed by the rank.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ConnectiveComplexKTheory.KGeom
  StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv StableAdams.ArithmeticFractureSquare.ModP StableAdams.ConnectiveComplexKTheory StableAdams.SectionedFibrationClassification
  StableAdams.ConnectiveComplexKTheory.SphereZigzagCoordinates
open scoped Topology.Homotopy

noncomputable section

attribute [-instance] CategoryTheory.catToReflQuiver

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

/-! ### Trivial fundamental groups at every point -/

/-- `π₁(|K|, y)` is trivial at every point `y` of the realization. -/
def PiOneTriv (K : SSet.{0}) : Prop :=
  ∀ y : SSet.toTop.obj K, Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj K) y)

theorem piOneTriv_bwd {K L : SSet.{0}} (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence f) (h : PiOneTriv L) :
    PiOneTriv K := fun x => by
  have := h ((SSet.toTop.map f).hom x)
  exact ⟨fun a b => (hf.2 0 x).1 (Subsingleton.elim _ _)⟩

theorem piOneTriv_fwd {K L : SSet.{0}} (f : K ⟶ L) (hf : SSetW.IsWeakEquivalence f) (h : PiOneTriv K) :
    PiOneTriv L := fun y => by
  obtain ⟨c, hc⟩ := hf.1.2 (ZerothHomotopy.mk y)
  induction c using ZerothHomotopy.rec with
  | mk x =>
    have hj : Joined ((SSet.toTop.map f).hom x) y := Quotient.exact (s := pathSetoid _) hc
    have := h x
    have : Subsingleton (HomotopyGroup (Fin 1) (SSet.toTop.obj L) ((SSet.toTop.map f).hom x)) :=
      (hf.2 0 x).2.subsingleton
    exact (bijective_changeBasePt 1 hj.somePath).2.subsingleton

theorem piOneTriv_of_iso {K L : SSet.{0}} (e : K ≅ L) (h : PiOneTriv L) : PiOneTriv K :=
  piOneTriv_bwd e.hom (SSetW.isWeakEquivalence_of_isIso _) h

theorem piOneTriv_of_sc (K : SSet.{0}) [SimplyConnectedSpace (SSet.toTop.obj K)] : PiOneTriv K := fun y =>
  (HomotopyGroup.pi1EquivFundamentalGroup (X := SSet.toTop.obj K) (x := y)).subsingleton

theorem piOneTriv_coprod {I : Type} (X : I → SSet.{0}) (h : ∀ i, PiOneTriv (X i)) : PiOneTriv (∐ X) := fun y => by
  open StableAdams.ArithmeticFractureSquare.SimplicialModel in
  obtain ⟨⟨i, x⟩, rfl⟩ := (ConcreteCategory.bijective_of_isIso (realizationSigmaHom X)).2 y
  have := h i x
  have : Subsingleton (HomotopyGroup (Fin 1) (Σ j, SSet.toTop.obj (X j)) ⟨i, x⟩) :=
    (bijective_homotopyGroupMap_sigmaMk (T := fun j => SSet.toTop.obj (X j)) (Fin 1) i x).2.subsingleton
  exact ((isWeakHomotopyEquivalence_of_isIso (realizationSigmaHom X)).2 0 ⟨i, x⟩).2.subsingleton

theorem piOneTriv_sigmaSS {I : Type} (X : I → SSet.{0}) (h : ∀ i, PiOneTriv (X i)) :
    PiOneTriv (TwoSidedGrothendieckInvariance.FixedObj.SigmaSS X) :=
  piOneTriv_of_iso (colimit.isoColimitCocone ⟨_, TwoSidedGrothendieckInvariance.FixedObj.sigmaCoconeSS_isColimit X⟩).symm
    (piOneTriv_coprod X h)

variable (p : ℕ) [Fact p.Prime]

/-- **`𝒫_p` of a good simplicial set has trivial `π₁` everywhere** (`pU_endpoint_general`, `sc_sing`). -/
theorem piOneTriv_pU (K : SSet.{0}) (hK : HasGoodFib K) : PiOneTriv ((pUFunctor p).obj K) := by
  obtain ⟨⟨x⟩, hsc, hH⟩ := hK
  have := (pU_endpoint_general p K x hH).2.1
  exact @piOneTriv_of_sc _ (StableAdams.ArithmeticFractureSquare.RigidReedyU.PlTop.sc_sing (PUp p K))

/-! ### `π₁ = 0` -/

/-- Every rank fibre of the corrected target has trivial `π₁` everywhere. -/
theorem piOneTriv_fib_sLocV (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) (w : Vec ℤ X) :
    PiOneTriv (fib (locRankV sRank (pUFunctor p)) X w) :=
  piOneTriv_fwd _ (facV_weak sRank (pUFunctor p) X (contractible_pU_ptS p) w)
    (piOneTriv_pU p _ (hasGoodFib_sRank X w))

/-- **Level one of the corrected target has trivial `π₁` at every point.** -/
theorem piOneTriv_sLocV_one : PiOneTriv (PtSSet.toSSet.obj ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))) :=
  piOneTriv_of_iso (fibSigmaIso (locRankV sRank (pUFunctor p)) (FinPt.of 1))
    (piOneTriv_sigmaSS _ fun w => piOneTriv_fib_sLocV p _ w)

/-! ### The space-level zigzag to `ℤ`-indexed `𝒫_p(BU_st)` -/

open TwoSidedGrothendieckInvariance.FixedObj

/-- The rank vectors of `𝟏` are the integers (the value at the non-base point). -/
def vecOneEquiv : Vec ℤ (FinPt.of 1) ≃ ℤ where
  toFun w := w.1 1
  invFun z := ⟨fun i => if i = 0 then 0 else z, by simp⟩
  left_inv w := vec_one_ext ℤ (by simp)
  right_inv z := by simp

/-- The actual rank fibres of `sGamma(𝟏)` as rank fibres of `B_sing S⁻¹𝒰`. -/
def fibRho1Iso (w : Vec ℤ (FinPt.of 1)) : fib sRank (FinPt.of 1) w ≅ rfib rho1 (w.1 1) :=
  fibSIso w ≪≫ rfibIso I1 (Iso.hom_inv_id_assoc _ _) (w.1 1)

/-- The virtual-rank fibres of `Sing T` are `Sing BU_st` (`fibreStableHomeo`). -/
def rho3BUIso (z : ℤ) : rfib rho3 z ≅ TopCat.toSSet.obj (TopCat.of BUst) :=
  rfibIso jT.symm (by rfl) z ≪≫ (rfibSIso z).symm ≪≫
    TopCat.toSSet.mapIso (TopCat.isoOfHomeo (fibreStableHomeo z))

/-- `∐_w 𝒫_p(fib sRank w) ⟶ ∐_w fib(locRankV) w`, the factor maps. -/
abbrev zz1 : SigmaSS (fun w => (pUFunctor p).obj (fib sRank (FinPt.of 1) w)) ⟶
    SigmaSS (fib (locRankV sRank (pUFunctor p)) (FinPt.of 1)) :=
  sigmaMapSS fun w => facV sRank (pUFunctor p) (FinPt.of 1) w

/-- `∐_w 𝒫_p(fib sRank w) ⟶ ∐_w 𝒫_p(rfib ρ₁ w)`. -/
abbrev zz2 : SigmaSS (fun w => (pUFunctor p).obj (fib sRank (FinPt.of 1) w)) ⟶
    SigmaSS (fun w : Vec ℤ (FinPt.of 1) => (pUFunctor p).obj (rfib rho1 (w.1 1))) :=
  sigmaMapSS fun w => (pUFunctor p).map (fibRho1Iso w).hom

/-- `∐_w 𝒫_p(rfib ρ₂ w) ⟶ ∐_w 𝒫_p(rfib ρ₁ w)`, from `B_sing(𝒯fr ⟶ S⁻¹𝒰)`. -/
abbrev zz3 : SigmaSS (fun w : Vec ℤ (FinPt.of 1) => (pUFunctor p).obj (rfib rho2 (w.1 1))) ⟶
    SigmaSS (fun w : Vec ℤ (FinPt.of 1) => (pUFunctor p).obj (rfib rho1 (w.1 1))) :=
  sigmaMapSS fun w => (pUFunctor p).map (rfibMap gL rfl (w.1 1))

/-- `∐_w 𝒫_p(rfib ρ₂ w) ⟶ ∐_w 𝒫_p(Sing BU_st)`, from `B_sing 𝒯fr ⟶ Sing T`. -/
abbrev zz4 : SigmaSS (fun w : Vec ℤ (FinPt.of 1) => (pUFunctor p).obj (rfib rho2 (w.1 1))) ⟶
    SigmaSS (fun _ : Vec ℤ (FinPt.of 1) => (pUFunctor p).obj (TopCat.toSSet.obj (TopCat.of BUst))) :=
  sigmaMapSS fun w => (pUFunctor p).map (rfibMap frTelMap frTelMap_rank (w.1 1) ≫ (rho3BUIso (w.1 1)).hom)

theorem zz1_weak : SSetW.IsWeakEquivalence (zz1 p) :=
  weak_sigmaMapSS _ fun w => facV_weak sRank (pUFunctor p) _ (contractible_pU_ptS p) w

theorem zz2_weak : SSetW.IsWeakEquivalence (zz2 p) :=
  weak_sigmaMapSS _ fun _ => weak_pU_map p _ (SSetW.isWeakEquivalence_of_isIso _)

theorem zz3_weak : SSetW.IsWeakEquivalence (zz3 p) :=
  weak_sigmaMapSS _ fun _ => weak_pU_map p _ (rfibMap_weak gL rfl frZigzag_weak.2 _)

theorem zz4_weak : SSetW.IsWeakEquivalence (zz4 p) :=
  weak_sigmaMapSS _ fun _ => weak_pU_map p _
    ((rfibMap_weak frTelMap frTelMap_rank frZigzag_weak.1 _).comp (SSetW.isWeakEquivalence_of_isIso _))

/-- The level-one decomposition is the actual rank. -/
theorem fibSigmaIso_rank {K : SimplexCategoryᵒᵖ}
    (σ : (PtSSet.toSSet.obj ((sLocV (pUFunctor p)).obj.obj (FinPt.of 1))).obj K) :
    ((fibSigmaIso (locRankV sRank (pUFunctor p)) (FinPt.of 1)).hom.app K σ).1 =
      rk (locRankV sRank (pUFunctor p)) σ := rfl

end StableAdams.AlgebraicPermutativeCategories.RankLocal
