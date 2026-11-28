module

public import Mathlib.Topology.Homotopy.Contractible
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.FieldCohomology
public import StableAdams.Topology.Homotopy.SerreFibration.HomotopySequence
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.SerreFibration.WeaklyContractibleBase
import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Descent.Realization
import StableAdams.Topology.Homotopy.SerreFibration.LocallyTrivial
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CubeLiftingProperty
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Fibre inclusions of a Serre fibration over contractible sets

For a Serre fibration `p : X → V` and a contractible `N ∋ v`, the fibre inclusion
`p⁻¹ v ⊆ p⁻¹ N` (`fibIncl`) is a `ConstCoh` isomorphism in every degree
(**`Hmap_bijective_fibIncl`**; `isCubical_fiberIncl`, `isWeak_iff_cubical`, `sing_weq`).
`contrBasis V` is the family of nonempty contractible open subsets of `V`.
-/

noncomputable section

open Set Topology CategoryTheory StableAdams.ArithmeticFractureSquare.Serre StableAdams.EtaleHomotopyType

namespace StableAdams.AlgebraicPermutativeCategories.HigherKilling

variable {X V : Type} [TopologicalSpace X] [TopologicalSpace V] (p : C(X, V))

/-- The fibre of the restricted map is the fibre. -/
def resFibHomeo' (N : Set V) (w : N) :
    fiber (⟨N.restrictPreimage p, p.continuous.restrictPreimage⟩ : C(p ⁻¹' N, N)) w ≃ₜ fiber p w.1 where
  toFun x := ⟨x.1.1, congrArg Subtype.val x.2⟩
  invFun y := ⟨⟨y.1, show p y.1 ∈ N by rw [y.2]; exact w.2⟩, Subtype.ext y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := (continuous_subtype_val.comp continuous_subtype_val).subtype_mk _
  continuous_invFun := ((continuous_subtype_val.subtype_mk _).subtype_mk _)

lemma fiber_mem {N : Set V} {v : V} (hv : v ∈ N) (x : fiber p v) : x.1 ∈ p ⁻¹' N := by
  show p x.1 ∈ N
  rw [x.2]; exact hv

/-- The fibre inclusion over `N`. -/
def fibIncl {N : Set V} {v : V} (hv : v ∈ N) : TopCat.of (fiber p v) ⟶ TopCat.of (p ⁻¹' N) :=
  TopCat.ofHom ⟨fun x => ⟨x.1, fiber_mem p hv x⟩, continuous_subtype_val.subtype_mk _⟩

variable (k : Type) [Field k]

/-- **Fibre inclusions over contractible sets are cohomology isomorphisms.** -/
theorem Hmap_bijective_fibIncl (hp : IsSerreFibration p) (N : Set V) [ContractibleSpace N] {v : V} (hv : v ∈ N)
    (n : ℕ) : Function.Bijective (ConstCoh.Hmap k (TopCat.toSSet.map (fibIncl p hv)) n) := by
  let q : C(p ⁻¹' N, N) := ⟨N.restrictPreimage p, p.continuous.restrictPreimage⟩
  have hq := serre_restrict hp N
  have hwc := isCubicalWeakEquivalence_toUnit_of_contractible N
  let w : N := ⟨v, hv⟩
  have hincl := (StableAdams.SimplicialSpaceRealization.isWeak_iff_cubical (fiberIncl q w)).2 (isCubical_fiberIncl hq hwc w)
  let f : TopCat.of (fiber q w) ⟶ TopCat.of (p ⁻¹' N) := TopCat.ofHom (fiberIncl q w)
  have hf := ConstCoh.Hmap_bijective_of_isWeakEquivalence k _ (AnalyticMiddle.sing_weq f hincl) n
  let e := TopCat.isoOfHomeo (X := TopCat.of (fiber q w)) (Y := TopCat.of (fiber p v)) (resFibHomeo' p N w)
  have hfac : fibIncl p hv = e.inv ≫ f := rfl
  rw [hfac, Functor.map_comp]
  have he := ConstCoh.Hmap_bijective_of_isIso k (TopCat.toSSet.map e.inv) n
  have : ⇑(ConstCoh.Hmap k (TopCat.toSSet.map e.inv ≫ TopCat.toSSet.map f) n) =
      ⇑(ConstCoh.Hmap k (TopCat.toSSet.map e.inv) n) ∘ ⇑(ConstCoh.Hmap k (TopCat.toSSet.map f) n) :=
    funext fun c => ConstCoh.Hmap_comp_apply k _ _ n c
  rw [this]
  exact he.comp hf

/-- The basic sets: nonempty contractible opens. -/
def contrBasis (V : Type) [TopologicalSpace V] : Set (Set V) := {N | IsOpen N ∧ N.Nonempty ∧ ContractibleSpace N}

end StableAdams.AlgebraicPermutativeCategories.HigherKilling
