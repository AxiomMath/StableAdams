module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.StageMap
public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TransitionHom
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits
open scoped Topology.Homotopy Simplicial

namespace StableAdams.LevelToStableHomotopyGroup

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks

universe u
noncomputable section

def twoSusp (E : Spectrum.{u}) (n m : ℕ) :
    HomotopyGroup (Fin m) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n) →
      HomotopyGroup (Fin (m + 2)) (|PtSSet.toSSet.obj (E.E (n + 2))|) (E.rb (n + 2)) :=
  E.suspMap (n + 1) (m + 1) ∘ E.suspMap n m

theorem twoSusp_bijective {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) (n m : ℕ) :
    Function.Bijective (twoSusp E n m) :=
  (bijective_suspMap_all hE (n + 1) (m + 1)).comp (bijective_suspMap_all hE n m)

theorem twoSusp_natural {E F : Spectrum.{u}} (f : E ⟶ F) (n m : ℕ)
    (a : HomotopyGroup (Fin m) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    twoSusp F n m (lev f n m a) =
      lev f (n + 2) (m + 2) (twoSusp E n m a) := by
  exact (congrArg (F.suspMap (n + 1) (m + 1))
    (congrFun (suspMap_naturality f n m) a)).trans
      (congrFun (suspMap_naturality f (n + 1) (m + 1)) (E.suspMap n m a))

def twoSuspHom (E : Spectrum.{u}) (n k : ℕ) :
    HomotopyGroup (Fin (k + 1)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n) →*
      HomotopyGroup (Fin (k + 3)) (|PtSSet.toSSet.obj (E.E (n + 2))|) (E.rb (n + 2)) :=
  (positiveSuspHom E (n + 1) (k + 1)).comp (positiveSuspHom E n k)

theorem twoSuspHom_apply (E : Spectrum.{u}) (n k : ℕ)
    (a : HomotopyGroup (Fin (k + 1)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    twoSuspHom E n k a = twoSusp E n (k + 1) a := by
  change positiveSuspHom E (n + 1) (k + 1) (positiveSuspHom E n k a) = _
  rw [positiveSuspHom_apply, positiveSuspHom_apply]
  rfl

def levelToOrdered (E : Spectrum.{u}) (n m : ℕ)
    (a : HomotopyGroup (Fin m) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    E.stableHomotopyGroup (orderedDegree n m) :=
  tailLeg E n m (Additive.ofMul (twoSusp E n m a))

theorem levelToOrdered_bijective {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) (n m : ℕ) :
    Function.Bijective (levelToOrdered E n m) :=
  (tailLeg_bijective hE n m).comp (Additive.ofMul.bijective.comp (twoSusp_bijective hE n m))

def levelOrderedEquiv {E : Spectrum.{u}} (hE : E.IsOmegaSpectrum) (n m : ℕ) :
    HomotopyGroup (Fin m) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n) ≃
      E.stableHomotopyGroup (orderedDegree n m) :=
  Equiv.ofBijective _ (levelToOrdered_bijective hE n m)

theorem levelToOrdered_natural {E F : Spectrum.{u}} (f : E ⟶ F) (n m : ℕ)
    (a : HomotopyGroup (Fin m) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    stableHomotopyGroupMap f (orderedDegree n m) (levelToOrdered E n m a) =
      levelToOrdered F n m (lev f n m a) := by
  unfold levelToOrdered
  rw [tailLeg_natural, twoSusp_natural]

theorem levelToOrdered_mul (E : Spectrum.{u}) (n k : ℕ)
    (a b : HomotopyGroup (Fin (k + 1)) (|PtSSet.toSSet.obj (E.E n)|) (E.rb n)) :
    levelToOrdered E n (k + 1) (a * b) =
      levelToOrdered E n (k + 1) a + levelToOrdered E n (k + 1) b := by
  unfold levelToOrdered
  rw [← twoSuspHom_apply E n k, map_mul, twoSuspHom_apply, twoSuspHom_apply]
  exact (tailLeg E n (k + 1)).map_add _ _

end
end StableAdams.LevelToStableHomotopyGroup
