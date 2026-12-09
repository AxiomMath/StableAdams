module

public import StableAdams.AlgebraicTopology.KTheory.Connective.Localization.Unitary
public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Naturality
import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The componentwise localization of the literal block-sum Γ-space `BGL^top(ℂ)` and its unitary comparison

For the block-sum Γ-space `BGLnat = ∐ₙ BGLₙ(ℂ)` of complex vector spaces (dimension
`dimHom : BGLnat ⟶ Γ(ℕ)`) and an endofunctor `L` of simplicial sets with unit `η`:

* **`BLoc L = loc dimHom L`**, rank grading `ℕ` unchanged; **`buLoc L = ∇(BLoc L)`**, with the actual integral rank
  **`buLocToHZ`**;
* the unitary comparison **`klToBl : KLoc L ⟶ BLoc L`** (`locHom` of `inclΓ`, over `Γ(ℕ)`:
  **`klToBl_rank`**), on spectra **`klToBlSpec`** with the rank square
  **`klToBlSpec_rank`**; **`klToBl_weak`**: it is a levelwise weak equivalence when `L` preserves weak equivalences
  and `inclΓ` is a weak equivalence on every nonzero-rank fibre.
-/

open CategoryTheory Opposite Simplicial HomologicalComplex StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma
 StableAdams.ConnectiveComplexKTheory.KGeom

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

variable (L : SSet.{0} ⥤ SSet.{0}) {L} (η : 𝟭 SSet.{0} ⟶ L)

variable (L) in
/-- **The componentwise localization of the block-sum Γ-space `BGL^top(ℂ)`.** -/
abbrev BLoc : GammaSpace.{0} := loc dimHom L

variable (L) in
abbrev bRank : BLoc L ⟶ natGammaSpace := locRank dimHom L

variable (L) in
/-- **Its associated connective spectrum.** -/
abbrev buLoc : Spectrum.{0} := (BLoc L).nabla

variable (L) in
/-- **The actual integral rank.** -/
abbrev buLocToHZ : buLoc L ⟶ HZ := GammaSpace.nablaMap (bRank L ≫ natToInt)

/-! ### The unitary comparison -/

variable (L) in
/-- **The localized unitary inclusion `KLoc L ⟶ BLoc L`.** -/
abbrev klToBl : KLoc L ⟶ BLoc L := locHom L inclΓ incl_rank

theorem klToBl_rank : klToBl L ≫ bRank L = kLocRank L := locHom_rank L inclΓ incl_rank

variable (L) in
abbrev klToBlSpec : kuLoc L ⟶ buLoc L := GammaSpace.nablaMap (klToBl L)

/-- **The rank square of the unitary comparison on spectra.** -/
theorem klToBlSpec_rank : klToBlSpec L ≫ buLocToHZ L = kuLocToHZ L := by
  change nablaFunctor.map (klToBl L) ≫ nablaFunctor.map (bRank L ≫ natToInt) =
    nablaFunctor.map (kLocRank L ≫ natToInt)
  rw [← Functor.map_comp, ← Category.assoc, klToBl_rank]

/-- **The localized unitary comparison is a levelwise weak equivalence** when `L` preserves weak equivalences and
`inclΓ` is a weak equivalence on every nonzero-rank fibre. -/
theorem klToBl_weak (hW : ∀ {F G : SSet.{0}} (f : F ⟶ G), SSetW.IsWeakEquivalence f → SSetW.IsWeakEquivalence (L.map f))
    (hf : ∀ X (v : Vec ℕ X), v ≠ zv X → SSetW.IsWeakEquivalence (fibHom inclΓ incl_rank X v)) (X : FinPt) :
    SSetW.IsWeakEquivalence (PtSSet.toSSet.map ((klToBl L).hom.app X)) :=
  locHom_weak L hW inclΓ incl_rank hf X

end StableAdams.AlgebraicPermutativeCategories.RankLocal
