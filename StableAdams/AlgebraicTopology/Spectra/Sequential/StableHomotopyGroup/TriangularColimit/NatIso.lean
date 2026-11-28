module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.TriangularColimit.Naturality
import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Functor
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Identity maps on iterated suspensions

If a based self-map `g` of a pointed space is pointwise the identity, so is every iterated
suspension `g.iter k` (`iter_id_pt`); the realized level map `gHom (𝟙 E) n` of the identity of a
spectrum is pointwise the identity (`gHom_id_pt`).
-/

open CategoryTheory Limits
open scoped unitInterval Topology Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit

open StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp StableAdams.GammaSpaceHomotopyTheory.Spectrum
open StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup

theorem iter_id_pt {P : PtSp.{u}} (g : P.Hom P) (h : ∀ x, g.1 x = x) :
    ∀ (k : ℕ) (x : (P.iter k).X), (g.iter k).1 x = x
  | 0, x => h x
  | k + 1, x => by
    obtain ⟨p, rfl⟩ := Susp.mk_surjective _ x
    change Susp.mk _ (show KSpace (I × (P.iter k).X) from
      ((show I × (P.iter k).X from p).1, (g.iter k).1 (show I × (P.iter k).X from p).2)) = _
    rw [iter_id_pt g h k]
    rfl

variable {E E' E'' : StableAdams.GammaSpaceHomotopyTheory.Spectrum.{u}}

theorem gHom_id_pt (n : ℕ) (x : (realPtSp E n).X) : (gHom (𝟙 E) n).1 x = x :=
  congrArg (fun φ : E.realPt n ⟶ E.realPt n => φ.f x) (realMap_id n)

end StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionColimit
