module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Unitor
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial Topology MonoidalCategory StableAdams.GammaSpaceHomotopyTheory

set_option backward.isDefEq.respectTransparency false

universe u

noncomputable section

namespace StableAdams.SequentialMappingCone.RealizationSmashRetained

open PtSSet RealizationPiZero ProdSimplex

abbrev discreteUnit : TopCat.{u} := TopCat.of (ULift.{u} Bool)

def unitToDiscrete : SSet.toTop.obj (toSSet.obj ptS0.{u}) ⟶ discreteUnit :=
  (sSetTopAdj.homEquiv _ _).symm (TopCat.toSSetIsoConst discreteUnit).inv

theorem unitToDiscrete_simplex {n : ℕ} (s : (toSSet.obj ptS0.{u}) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) : unitToDiscrete (simplex s t) = s := by
  have h : (sSetTopAdj.homEquiv (toSSet.obj ptS0.{u}) discreteUnit) unitToDiscrete =
      (TopCat.toSSetIsoConst discreteUnit.{u}).inv :=
    (sSetTopAdj.homEquiv _ _).apply_symm_apply _
  exact (adjunct_apply unitToDiscrete s t).symm.trans (by rw [h]; rfl)

def unitVertex (s : ULift.{u} Bool) : |toSSet.obj ptS0.{u}| :=
  simplex (K := toSSet.obj ptS0) (n := 0) s (default : stdSimplex ℝ (Fin 1))

theorem unit_simplex {n : ℕ} (s : (toSSet.obj ptS0.{u}) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) : simplex s t = unitVertex s := by
  have h := simplex_map (K := toSSet.obj ptS0.{u}) (SimplexCategory.const ⦋n⦌ ⦋0⦌ 0) s t
  change simplex s t = simplex (K := toSSet.obj ptS0) (n := 0) s _ at h
  exact h.trans (congrArg (simplex (K := toSSet.obj ptS0) (n := 0) s) (Subsingleton.elim _ _))

def unitHomeo : |toSSet.obj ptS0.{u}| ≃ₜ ULift.{u} Bool where
  toFun := unitToDiscrete
  invFun := unitVertex
  left_inv z := by
    obtain ⟨n,s,t,rfl⟩ := exists_simplex z
    rw [unitToDiscrete_simplex]
    exact (unit_simplex s t).symm
  right_inv s := unitToDiscrete_simplex s (default : stdSimplex ℝ (Fin 1))
  continuous_toFun := unitToDiscrete.hom.continuous
  continuous_invFun := continuous_of_discreteTopology

theorem unitHomeo_one : unitHomeo.{u} realOne = ULift.up true := by
  have h := simplex_naturality (oneS0.{u}) (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))
    (default : stdSimplex ℝ (Fin 1))
  rw [simplex_stdSimplex] at h
  change unitHomeo (SSet.toTop.map oneS0 ((stdSimplexHomeo 0) (default : stdSimplex ℝ (Fin 1)))) = _
  have hs : SSet.toTop.map oneS0 ((stdSimplexHomeo 0) (default : stdSimplex ℝ (Fin 1))) =
    simplex (K := toSSet.obj ptS0.{u}) (n := 0) (ULift.up true) (default : stdSimplex ℝ (Fin 1)) := by
    convert h using 2
    · exact Subsingleton.elim _ _
    · rfl
  rw [hs]
  exact unitToDiscrete_simplex _ _

end StableAdams.SequentialMappingCone.RealizationSmashRetained
