module

public import Mathlib.AlgebraicTopology.SimplicialSet.PiZero
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularCubicalEquiv
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Homotopy groups of singular complexes: from topological to simplicial bijectivity

* `bijective_kanPi_of_bijective`: a based continuous map that is bijective on the topological `π_j`
  at `t` is bijective on the simplicial `π_j` of the singular complexes at the vertex `t`
  (`singularCubicalEquiv_naturality`);
* `subsingleton_singPi0`: the singular complex of a path-connected space has at most one component.
-/

noncomputable section

open CategoryTheory Simplicial Set Function Topology StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.ConnectiveComplexKTheory.KGeom

/-- **Topological bijectivity on `π_j` gives simplicial bijectivity on the singular complexes.** -/
theorem bijective_kanPi_of_bijective {X Y : Type} [TopologicalSpace X] [TopologicalSpace Y] (f : C(X, Y)) (t : X)
    (j : ℕ) (hf : Bijective (StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin j) f t)) :
    Bijective (KanCx.mapπ (n := j) (TopCat.toSSet.map (TopCat.ofHom f))
      (rfl : (TopCat.toSSet.map (TopCat.ofHom f)).app _ (SingularCube.y0 (T := TopCat.of X) t) =
        (TopCat.toSSet.map (TopCat.ofHom f)).app _ (SingularCube.y0 (T := TopCat.of X) t))) := by
  have hsq : (SingularCube.singularCubicalEquiv (T := TopCat.of Y) (t := f t) (n := j)) ∘
      KanCx.mapπ (n := j) (TopCat.toSSet.map (TopCat.ofHom f)) rfl =
      StableAdams.GammaSpaceHomotopyTheory.homotopyGroupMap (Fin j) f t ∘ SingularCube.singularCubicalEquiv (T := TopCat.of X) (t := t) (n := j) :=
    funext fun a => SingularCube.singularCubicalEquiv_naturality (TopCat.ofHom f) a
  have h := hf.comp (SingularCube.singularCubicalEquiv (T := TopCat.of X) (t := t) (n := j)).bijective
  rw [← hsq] at h
  exact (Bijective.of_comp_iff' (SingularCube.singularCubicalEquiv (T := TopCat.of Y) (t := f t) (n := j)).bijective _).1 h

theorem subsingleton_singPi0 (X : Type) [TopologicalSpace X] [PathConnectedSpace X] :
    Subsingleton (TopCat.toSSet.obj (TopCat.of X)).π₀ :=
  (singularPiZeroEquiv (TopCat.of X)).subsingleton

end StableAdams.ConnectiveComplexKTheory.KGeom
