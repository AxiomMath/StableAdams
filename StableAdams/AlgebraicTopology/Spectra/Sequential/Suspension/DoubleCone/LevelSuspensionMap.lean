module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.CubeTransposition
public import StableAdams.AlgebraicTopology.Spectra.Sequential.Suspension.DoubleCone.Chart
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Points
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Topology.Homotopy.RelativeHomotopyGroup.Naturality
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Set Simplicial Topology StableAdams.GammaSpaceHomotopyTheory
open scoped unitInterval Topology.Homotopy

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.OrderedStableSuspension

open SequentialCone PtSSet StableAdams.GammaSpaceHomotopyTheory.Whitehead StableAdams.GammaSpaceHomotopyTheory.RelativeHomotopyGroupStructure.RelGroup
  StableAdams.GammaSpaceHomotopyTheory.TriangularSuspensionDiagram StableAdams.GammaSpaceHomotopyTheory.ReducedCylinderSpanComparison StableAdams.GammaSpaceHomotopyTheory.ReducedSuspensionCWStructure.Susp

variable (E : Spectrum.{u}) (n : ℕ)

theorem continuous_positiveChart : Continuous fun p : KSpace (I × |toSSet.obj (E.E n)|) ↦
    suspensionChart E n (show I × _ from p).2 (show I × _ from p).1 :=
  (realizationSmashHomeo (E.E n) ptCircle).symm.continuous.comp
    (TopSmash.continuous_mk.comp (continuous_toKSpace_of
      (Y := |toSSet.obj (E.E n)| × |toSSet.obj ptCircle|) _
      ((continuous_snd.comp (continuous_ofKSpace _)).prodMk
        (CircleRealization.edge.continuous.comp (continuous_fst.comp (continuous_ofKSpace _))))))

theorem positiveChart_collapsed (p : KSpace (I × |toSSet.obj (E.E n)|))
    (hp : InColl (E.rb n) (show I × _ from p)) :
    suspensionChart E n (show I × _ from p).2 (show I × _ from p).1 =
      (suspension E).rb n := by
  rcases hp with (h | h) | h
  · exact suspensionChart_endpoint E n _ (Or.inl h)
  · exact suspensionChart_endpoint E n _ (Or.inr h)
  · rw [h]
    exact suspensionChart_base E n _

def positiveSuspensionMap : C(Susp (E.rb n), |toSSet.obj ((suspension E).E n)|) where
  toFun := Quot.lift (fun p : KSpace (I × |toSSet.obj (E.E n)|) ↦
    suspensionChart E n (show I × _ from p).2 (show I × _ from p).1) (by
      rintro p q ⟨hp, hq⟩
      exact (positiveChart_collapsed E n p hp).trans (positiveChart_collapsed E n q hq).symm)
  continuous_toFun := continuous_quot_lift _ (continuous_positiveChart E n)

theorem positiveSuspensionMap_sm (s : I) (a : |toSSet.obj (E.E n)|) :
    positiveSuspensionMap E n (sm (E.rb n) s a) = suspensionChart E n a s := rfl

theorem positiveSuspensionMap_base :
    positiveSuspensionMap E n (Susp.pt (E.rb n)) = (suspension E).rb n :=
  suspensionChart_base E n 0

theorem positiveSuspension_eq_map {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    positiveSuspension E n a =
      GenLoop.map (positiveSuspensionMap E n) (positiveSuspensionMap_base E n) (sAbs a) := rfl

def positiveSuspensionHom (t : ℕ) :
    π_ (t + 1) (|toSSet.obj (E.E n)|) (E.rb n) →*
      π_ (t + 2) (|toSSet.obj ((suspension E).E n)|) ((suspension E).rb n) :=
  (HomotopyGroup.mapHom (positiveSuspensionMap E n) (positiveSuspensionMap_base E n)).comp
    (sAbsHom t)

theorem positiveSuspensionHom_mk (t : ℕ)
    (a : Ω^ (Fin (t + 1)) (|toSSet.obj (E.E n)|) (E.rb n)) :
    positiveSuspensionHom E n t ⟦a⟧ = ⟦positiveSuspension E n a⟧ := rfl

theorem positive_structure_transpose {d : ℕ}
    (a : Ω^ (Fin d) (|toSSet.obj (E.E n)|) (E.rb n)) :
    (suspension E).suspLoop n (d + 1) (positiveSuspension E n a) =
      transposeLoop (Fin.last d).castSucc (Fin.last (d + 1))
        (positiveSuspension E (n + 1) (E.suspLoop n d a)) := by
  apply GenLoop.ext
  intro y
  rw [transposeLoop_apply]
  change (suspension E).realStruct n
    (suspensionChart E n (a (Fin.init (Fin.init y))) (Fin.init y (Fin.last d)),
      y (Fin.last (d + 1))) =
    suspensionChart E (n + 1)
      (E.realStruct n
        (a (Fin.init (Fin.init (y ∘ Equiv.swap (Fin.last d).castSucc (Fin.last (d + 1))))),
          Fin.init (y ∘ Equiv.swap (Fin.last d).castSucc (Fin.last (d + 1))) (Fin.last d)))
      ((y ∘ Equiv.swap (Fin.last d).castSucc (Fin.last (d + 1))) (Fin.last (d + 1)))
  rw [external_realStruct]
  have hv : Fin.init (Fin.init (y ∘ Equiv.swap (Fin.last d).castSucc (Fin.last (d + 1)))) =
      Fin.init (Fin.init y) := by
    funext i
    change y (Equiv.swap (Fin.last d).castSucc (Fin.last (d + 1)) i.castSucc.castSucc) = _
    rw [Equiv.swap_apply_of_ne_of_ne
      (by intro h; exact (Fin.castSucc_lt_last i).ne (Fin.castSucc_injective _ h))
      (Fin.castSucc_lt_last i.castSucc).ne]
    rfl
  rw [hv]
  change suspensionChart E (n + 1) (E.realStruct n (a (Fin.init (Fin.init y)),
    y (Fin.last (d + 1)))) (y (Fin.last d).castSucc) =
    suspensionChart E (n + 1) (E.realStruct n (a (Fin.init (Fin.init y)),
      y (Equiv.swap (Fin.last d).castSucc (Fin.last (d + 1)) (Fin.last d).castSucc)))
      (y (Equiv.swap (Fin.last d).castSucc (Fin.last (d + 1)) (Fin.last (d + 1))))
  rw [Equiv.swap_apply_left, Equiv.swap_apply_right]

theorem positive_transition_sign (t : ℕ)
    (a : π_ (t + 2) (|toSSet.obj (E.E n)|) (E.rb n)) :
    (suspension E).suspHom n (t + 1) (positiveSuspensionHom E n (t + 1) a) =
      (positiveSuspensionHom E (n + 1) (t + 2) (E.suspHom n t a))⁻¹ := by
  induction a using Quotient.inductionOn with | h a => ?_
  change ⟦(suspension E).suspLoop n (t + 3) (positiveSuspension E n a)⟧ = _
  rw [positive_structure_transpose]
  exact transposeLoop_inv (Fin.castSucc_lt_last (Fin.last (t + 2))).ne _

end StableAdams.SequentialMappingCone.OrderedStableSuspension
