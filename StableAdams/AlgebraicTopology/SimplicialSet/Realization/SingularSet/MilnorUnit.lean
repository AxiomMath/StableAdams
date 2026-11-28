module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.PathFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.PiZero
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Milnor's theorem: the unit `X ⟶ Sing |X|` of a Kan complex is a homotopy equivalence test map

`kanW_unit`: for a Kan complex `X`, the unit `X ⟶ Sing |X|` is bijective on `π₀` and on every
simplicial homotopy group at every vertex. Proof by induction on the degree, simultaneously for
all Kan complexes and vertices: degree `0` is the identification of `π₀` of `X`, of `|X|` and of
`Sing |X|`; the induction step compares the long exact sequences of the path fibration
`P ⟶ X` (contractible total space) and of `Sing |P| ⟶ Sing |X|` (a Kan fibration by theorem, contractible total space), whose connecting maps are bijective, through the fibre
comparison `Sing |fibre| ≅ fibre (Sing |p|)`.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen RealizationPiZero

namespace Milnor

/-- The unit is bijective on simplicial components (for every simplicial set). -/
theorem bijective_mapπ₀_unit (X : SSet.{u}) :
    Function.Bijective (SSet.mapπ₀ (sSetTopAdj.unit.app X)) := by
  have h : singularPiZeroEquiv (SSet.toTop.obj X) ∘ SSet.mapπ₀ (sSetTopAdj.unit.app X) =
      (piZeroRealizationEquiv X).symm := by
    funext a
    induction a with | mk x => ?_
    rw [Function.comp_apply, SSet.mapπ₀_mk, piZeroRealizationEquiv_symm_mk]
    exact singularPiZeroEquiv_mk _ _
  rw [← (singularPiZeroEquiv (SSet.toTop.obj X)).bijective.of_comp_iff', h]
  exact (piZeroRealizationEquiv X).symm.bijective

/-- **Milnor's theorem, degreewise.** -/
theorem bijective_mapπ_unit (n : ℕ) :
    ∀ (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌),
      Function.Bijective (KanCx.mapπ (n := n) (sSetTopAdj.unit.app X)
        (rfl : _ = (sSetTopAdj.unit.app X).app _ x)) := by
  induction n with
  | zero =>
    intro X _ x
    rw [bijective_mapπ_zero_iff]
    exact bijective_mapπ₀_unit X
  | succ n ih =>
    intro X _ x
    let q := pathEnd X x
    let c := pathBase X x
    have hqc : q.app _ c = x := pathEnd_app_pathBase X x
    let q' := TopCat.toSSet.map (SSet.toTop.map q)
    have hP : ∀ k, Subsingleton (KanCx.π (pathSpace X x : SSet.{u}) k c) :=
      fun k => subsingleton_π_pathSpace k c
    have hP' : ∀ k, Subsingleton (KanCx.π (TopCat.toSSet.obj |(pathSpace X x : SSet.{u})|) k
        ((sSetTopAdj.unit.app _).app _ c)) :=
      fun k => subsingleton_π_sing_of_rlp_I (rlp_I_pathSpace _) k _
    have hconn := connecting_bijective (p := q) (e := c) hP n
    have hconn' := connecting_bijective (p := q') (e := (sSetTopAdj.unit.app _).app _ c) hP' n
    have hF := bijective_mapπ_fibreMap_unit q c n (ih _ (fibreBase q c))
    have hsq := bijective_of_square
      (g := KanCx.mapπ (n := n + 1) (sSetTopAdj.unit.app X) (base_eq c (unit_square q)))
      (fun a => (mapπ_fibreMap_connecting (unit_square q) a).symm) hconn hconn' hF
    rw [bijective_mapπ_iff_of_eq _ _ rfl] at hsq
    exact bijective_mapπ_of_basepoint _ hqc hsq

end Milnor

/-- **Milnor's theorem**: the realization unit of a Kan complex is a `KanW`. -/
theorem kanW_unit (X : SSet.{u}) [KanComplex X] : KanW (sSetTopAdj.unit.app X) :=
  ⟨Milnor.bijective_mapπ₀_unit X, fun n x => Milnor.bijective_mapπ_unit (n + 1) X x⟩

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
