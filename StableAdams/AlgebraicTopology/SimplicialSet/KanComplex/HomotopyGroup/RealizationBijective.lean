module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.HomotopyGroup.UnionOfComponents
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.EdgeLoopGenerators
public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit

@[expose] public section

open CategoryTheory Simplicial Opposite SSet
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.GammaSpaceHomotopyTheory.SingularCube
open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift StableAdams.GammaSpaceHomotopyTheory.OmegaSpectrumReplacement
open StableAdams.SectionedFibrationClassification.StrPrism

noncomputable section

namespace StableAdams.PLocalStableAdamsConjecture.CoherentEndBar

universe u

/-- The exact cubical homotopy-group map induced by realization of a simplicial map at a vertex. -/
def realVertexMapPi {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) :
    HomotopyGroup (Fin n) |X| (vertex x) →
      HomotopyGroup (Fin n) |Y| (vertex (f.app (op ⦋0⦌) x)) :=
  hgMap (SSet.toTop.map f).hom ((vertex_naturality f x).symm)

/-- Kan pointed-simplex bijectivity and realized cubical bijectivity are
equivalent for the original map at the original vertex. -/
theorem realVertexMapPi_bijective_iff {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) (x : X _⦋0⦌) (n : ℕ) :
    Function.Bijective (realVertexMapPi f x n) ↔
      Function.Bijective (mapπ (n := n) f (rfl : f.app (op ⦋0⦌) x = _)) := by
  let y := f.app (op ⦋0⦌) x
  let uX := sSetTopAdj.unit.app X
  let uY := sSetTopAdj.unit.app Y
  let g := SSet.toTop.map f
  let s := TopCat.toSSet.map g
  have hx : uX.app (op ⦋0⦌) x = y0 (vertex x) := ComponentMonoidGroupCompletion.EdgePath.unit_vertex X x
  have hy : uY.app (op ⦋0⦌) y = y0 (vertex y) := ComponentMonoidGroupCompletion.EdgePath.unit_vertex Y y
  have hn : g (vertex x) = vertex y := (vertex_naturality f x).symm
  have hs : s.app (op ⦋0⦌) (y0 (vertex x)) = y0 (vertex y) :=
    (SingularCube.y0_map g).trans (congrArg y0 hn)
  let a := mapπ (n := n) uX hx
  let b := mapπ (n := n) uY hy
  let c := mapπ (n := n) s hs
  let d := mapπ (n := n) f (rfl : f.app (op ⦋0⦌) x = y)
  have ha : Function.Bijective a := (Milnor.bijective_mapπ_iff_of_eq uX rfl hx).1
    (Milnor.bijective_mapπ_unit n X x)
  have hb : Function.Bijective b := (Milnor.bijective_mapπ_iff_of_eq uY rfl hy).1
    (Milnor.bijective_mapπ_unit n Y y)
  have square : c ∘ a = b ∘ d := by
    funext q
    change mapπ s hs (mapπ uX hx q) = mapπ uY hy (mapπ f rfl q)
    rw [mapπ_comp, mapπ_comp]
    exact OmegaSpectrumReplacement.mapπ_congr n (sSetTopAdj.unit.naturality f).symm _ _ q
  have axis : Function.Bijective c ↔ Function.Bijective d := by
    rw [← Function.Bijective.of_comp_iff c ha, square]
    exact Function.Bijective.of_comp_iff' hb d
  have conjugate : Function.Bijective c ↔ Function.Bijective (realVertexMapPi f x n) := by
    apply StableAdams.GammaSpaceHomotopyTheory.bijective_iff_of_conj singularCubicalEquiv singularCubicalEquiv
    exact fun q => OmegaSpectrumReplacement.singularCubicalEquiv_natural' n g hn hs q
  exact conjugate.symm.trans axis

variable {O : Type u} [EnrichedCategory SSet.{u} O] (Y : O) [KanComplex (Hm Y Y)]

end StableAdams.PLocalStableAdamsConjecture.CoherentEndBar
