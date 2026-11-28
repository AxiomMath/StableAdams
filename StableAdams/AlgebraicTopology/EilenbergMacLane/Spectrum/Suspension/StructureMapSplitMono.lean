module

public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.PrismMap
public import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.HomologyIso
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.Suspension.ColumnOne
import StableAdams.AlgebraicTopology.EilenbergMacLane.Spectrum.LevelHomology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Moore homology of the curried structure map is split injective in positive degrees

From the chain identity `jCol ≫ truncate (shuffle ≫ diag) = alt(curry) ≫ Ψ` (`jCol_shuffle`), the
quasi-isomorphisms `jCol` and `shuffle`, and the degree shift of the truncation, the composite
`H_{k+1}(alt curry) ≫ H_{k+1}(Ψ)` is an isomorphism; transporting along the Moore inclusion,
**`isSplitMono_homologyMap_curryMod`**: `H_{k+1}(N(curryMod M n))` is a split monomorphism, for every
abelian group `M` and all `n k`.
-/

noncomputable section

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology HomologicalComplex

namespace StableAdams.ConnectiveComplexKTheory.HZ

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma StableAdams.ArithmeticFractureSquare.SimplicialModel
open SimplicialSerreSpectralSequence.EilenbergZilber SimplicialSerreSpectralSequence.EilenbergZilber.BisimplicialObject

/-- The truncation shifts quasi-isomorphisms down by one degree, in positive degrees. -/
theorem quasiIsoAt_truncate_succ {C D : ChainComplex (ModuleCat.{0} ℤ) ℕ} (φ : C ⟶ D) (j : ℕ)
    [QuasiIsoAt φ (j + 2)] : QuasiIsoAt (ChainComplex.truncate.map φ) (j + 1) := by
  rw [quasiIsoAt_iff' _ (j + 2) (j + 1) j (by simp) (by simp)]
  exact (quasiIsoAt_iff' φ (j + 3) (j + 2) (j + 1) (by simp) (by simp)).1 inferInstance

variable (M : Type) [AddCommGroup M]

/-- The shuffle-diagonal comparison `Tot D ⟶ alt G_{N+1}`. -/
abbrev shufDiag (N : ℕ) : (susD M N).total (ComplexShape.down ℕ) ⟶ (alternatingFaceMapComplex _).obj (levelModule M (N + 1)) :=
  shuffleMap (susBis M N) ≫ (alternatingFaceMapComplex _).map (susBisDiagIso M N).hom

instance quasiIso_shufDiag (N : ℕ) : QuasiIso (shufDiag M N) := by
  have h1 : QuasiIso (shuffleMap (susBis M N)) := StableAdams.ConnectiveComplexKTheory.quasiIso_shuffleMap (susBis M N)
  have h2 : QuasiIso ((alternatingFaceMapComplex (ModuleCat.{0} ℤ)).map (susBisDiagIso M N).hom) := quasiIso_of_isIso _
  exact @quasiIso_comp _ _ _ _ _ _ _ _ _ _ _ _ _ h1 h2

/-- **`H_{k+1}(alt curry) ≫ H_{k+1}(Ψ)` is an isomorphism.** -/
instance isIso_homologyMap_curry_psi (N k : ℕ) :
    IsIso (homologyMap ((alternatingFaceMapComplex _).map (curryMod M N)) (k + 1) ≫
      homologyMap (psiChain M (N + 1)) (k + 1)) := by
  rw [← homologyMap_comp, ← jCol_shuffle, homologyMap_comp]
  have : QuasiIsoAt (ChainComplex.truncate.map (shufDiag M N)) (k + 1) := quasiIsoAt_truncate_succ _ k
  have h1 : IsIso (homologyMap (ChainComplex.truncate.map (shufDiag M N)) (k + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 this
  have h2 : IsIso (homologyMap (jCol M N) (k + 1)) := (quasiIsoAt_iff_isIso_homologyMap _ _).1 inferInstance
  exact IsIso.comp_isIso

instance isSplitMono_homologyMap_alt_curryMod (N k : ℕ) :
    IsSplitMono (homologyMap ((alternatingFaceMapComplex _).map (curryMod M N)) (k + 1)) :=
  IsSplitMono.mk' ⟨homologyMap (psiChain M (N + 1)) (k + 1) ≫ inv (homologyMap ((alternatingFaceMapComplex _).map
    (curryMod M N)) (k + 1) ≫ homologyMap (psiChain M (N + 1)) (k + 1)), by rw [← Category.assoc, IsIso.hom_inv_id]⟩

/-- **`H_{k+1}(N(curryMod M n))` is a split monomorphism.** -/
instance isSplitMono_homologyMap_curryMod (N k : ℕ) :
    IsSplitMono (homologyMap ((normalizedMooreComplex _).map (curryMod M N)) (k + 1)) := by
  have nat : (normalizedMooreComplex _).map (curryMod M N) ≫ inclusionOfMooreComplexMap (loopModule M (N + 1)) =
      inclusionOfMooreComplexMap (levelModule M N) ≫ (alternatingFaceMapComplex _).map (curryMod M N) :=
    (inclusionOfMooreComplex (ModuleCat.{0} ℤ)).naturality (curryMod M N)
  have hA : IsIso (homologyMap (inclusionOfMooreComplexMap (levelModule M N)) (k + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (HomotopyEquiv.quasiIsoAt_hom (mooreHE (levelModule M N)) _)
  have hB : IsIso (homologyMap (inclusionOfMooreComplexMap (loopModule M (N + 1))) (k + 1)) :=
    (quasiIsoAt_iff_isIso_homologyMap _ _).1 (HomotopyEquiv.quasiIsoAt_hom (mooreHE (loopModule M (N + 1))) _)
  have : homologyMap ((normalizedMooreComplex _).map (curryMod M N)) (k + 1) =
      (homologyMap (inclusionOfMooreComplexMap (levelModule M N)) (k + 1) ≫
        homologyMap ((alternatingFaceMapComplex _).map (curryMod M N)) (k + 1)) ≫
        inv (homologyMap (inclusionOfMooreComplexMap (loopModule M (N + 1))) (k + 1)) := by
    rw [IsIso.eq_comp_inv, ← homologyMap_comp, ← homologyMap_comp, nat]
  rw [this]
  infer_instance

end StableAdams.ConnectiveComplexKTheory.HZ
