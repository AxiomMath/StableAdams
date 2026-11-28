module

public import StableAdams.Topology.Homotopy.SerreFibration.SingularSet.Fiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Topology
open StableAdams.GammaSpaceHomotopyTheory StableAdams.ArithmeticFractureSquare.SerreSingularTransport

noncomputable section
universe u

namespace StableAdams.ArithmeticFractureSquare.CanonicalFibreSource

variable {E B : TopCat.{u}} (p : E ⟶ B) (b : B)

abbrev VertexFibre :=
  {x : SSet.toTop.obj (TopCat.toSSet.obj E) //
    SSet.toTop.map (TopCat.toSSet.map p) x =
      RealizationPiZero.vertex (TopCat.toSSetObj₀Equiv.symm b)}

def pointFibreHomeo :
    SSet.toTop.obj (TopCat.toSSet.obj (fiberTop p b)) ≃ₜ VertexFibre p b :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (fibreIsoPoint (p := p) b).symm)).trans
    (Serre.QuillenFibre.fibreHomeo (TopCat.toSSet.map p)
      (TopCat.toSSetObj₀Equiv.symm b))

theorem pointFibreHomeo_val (x : SSet.toTop.obj (TopCat.toSSet.obj (fiberTop p b))) :
    (pointFibreHomeo p b x).1 =
      SSet.toTop.map (TopCat.toSSet.map (fiberTopι p b)) x := by
  change SSet.toTop.map (KanQuillen.fibre (TopCat.toSSet.map p)
    (TopCat.toSSetObj₀Equiv.symm b)).ι
    (SSet.toTop.map (fibreIsoPoint (p := p) b).inv x) = _
  rw [Serre.QuillenFibre.toTop_map_comp_apply', fibreIsoPoint, Iso.symm_inv,
    fibreIso_hom_ι]

variable {E' B' : TopCat.{u}} {p' : E' ⟶ B'} (φ : E ⟶ E') (g : B ⟶ B')
  (w : φ ≫ p' = p ≫ g)

end StableAdams.ArithmeticFractureSquare.CanonicalFibreSource
