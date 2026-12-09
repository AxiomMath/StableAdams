module

public import StableAdams.AlgebraicTopology.LocalCoefficient.KanFibration.Transport
public import StableAdams.AlgebraicTopology.FractureSquare.FracturePullback.Exactness.LocalizationFiber
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The insertion scalar at a strictly fixed fibre

A commuting square with a fixed base vertex induces an endomorphism of the
mapping-path fibre at that vertex. The inclusion by constant paths
intertwines this endomorphism with the given endomorphism of its source.
-/

open CategoryTheory StableAdams.ArithmeticFractureSquare StableAdams.ArithmeticFractureSquare.Serre
open StableAdams.ArithmeticFractureSquare.RigidReedyU.AbsFib StableAdams.ArithmeticFractureSquare.SimplicialModel

noncomputable section
set_option backward.isDefEq.respectTransparency false

universe u

namespace StableAdams.RankOneFiberDegree

variable {F E B : Type u} [TopologicalSpace F] [TopologicalSpace E] [TopologicalSpace B]

/-- The induced endomorphism of the mapping-path fibre at a strictly fixed point. -/
def fixedHomotopyFibreMap {p : C(E, B)} (aE : C(E, E)) (aB : C(B, B))
    (hp : p.comp aE = aB.comp p) {b : B} (hb : aB b = b) :
    C(fiber (endpointMap p) b, fiber (endpointMap p) b) :=
  ⟨fun z => ⟨(mappingPathFiberMap aE aB hp b z).1,
      (mappingPathFiberMap aE aB hp b z).2.trans hb⟩,
    ((mappingPathFiberMap aE aB hp b).continuous.comp continuous_id).subtype_val.subtype_mk _⟩

/-- The two endomorphisms commute through the literal constant-path insertion. -/
theorem constantFibreInclusion_fixedSquare (j : C(F, E)) (p : C(E, B))
    (aF : C(F, F)) (aE : C(E, E)) (aB : C(B, B))
    (b : B) (hz : ∀ x, p (j x) = b)
    (hj : aE.comp j = j.comp aF) (hp : p.comp aE = aB.comp p) (hb : aB b = b) :
    (cmp₀ j p b hz).comp aF =
      (fixedHomotopyFibreMap aE aB hp hb).comp (cmp₀ j p b hz) := by
  ext z
  · exact (DFunLike.congr_fun hj z).symm
  · change p (j (aF z)) = aB (p (j z))
    rw [hz, hz, hb]

/-- A source scalar gives the same scalar on the image of the constant-path
insertion in homology, at the exact fixed vertex. -/
theorem constantFibreInclusion_fixedScalar (R : Type u) [CommRing R] (k c : ℕ)
    (j : C(F, E)) (p : C(E, B)) (aF : C(F, F)) (aE : C(E, E)) (aB : C(B, B))
    (b : B) (hz : ∀ x, p (j x) = b)
    (hj : aE.comp j = j.comp aF) (hp : p.comp aE = aB.comp p) (hb : aB b = b)
    (hc : nH R k (TopCat.toSSet.map (TopCat.ofHom aF)) = c • 𝟙 _) :
    nH R k (TopCat.toSSet.map (TopCat.ofHom (cmp₀ j p b hz))) ≫
      nH R k (TopCat.toSSet.map (TopCat.ofHom (fixedHomotopyFibreMap aE aB hp hb))) =
    c • nH R k (TopCat.toSSet.map (TopCat.ofHom (cmp₀ j p b hz))) := by
  have h := congrArg (fun f => nH R k (TopCat.toSSet.map (TopCat.ofHom f)))
    (constantFibreInclusion_fixedSquare j p aF aE aB b hz hj hp hb)
  simp only [TopCat.ofHom_comp, Functor.map_comp, nH_comp] at h
  rw [← h, hc, Preadditive.nsmul_comp, Category.id_comp]

end StableAdams.RankOneFiberDegree
