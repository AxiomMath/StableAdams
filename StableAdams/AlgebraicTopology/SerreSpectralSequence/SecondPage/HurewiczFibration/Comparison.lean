module



public import StableAdams.AlgebraicTopology.SerreSpectralSequence.SecondPage.HurewiczFibration.Trivialization
import Mathlib.Tactic.ContinuousFunctionalCalculus

/-!
# Comparison of the `E²`-pages of two fibrations with trivial local systems

Let `p : E → B` and `p' : E' → B` be continuous maps with lifting functions `L`, `L'` over the
*same* base `B`.  Suppose that the homology of the fibres of `p` in degree `q` (with coefficients
`A`) and that of the fibres of `p'` in degree `q'` (with coefficients `A'`) are both trivialized by
transport invariant families of isomorphisms `T b : H_q(F_b) ≅ N`, `T' b : H_{q'}(F'_b) ≅ N` onto
one module `N`.  Then the `E¹`-pages are identified,
`E¹_{d,q}(p) ≅ ⨁_{σ ∈ ND_d(Sing B)} N ≅ E¹_{d,q'}(p')` (`e1CompareIso`), compatibly with `d¹`
(`e1CompareIso_comm`; both differentials are the cellular boundary `nondegBoundary` after
`trivMap`, see `d1_comp_trivMap`), hence the `E²`-pages are isomorphic (`e2CompareIso`).
-/

@[expose] public section

open CategoryTheory Limits Simplicial Opposite
open StableAdams.EtaleHomotopyType.OddSphere.Fibration StableAdams.EtaleHomotopyType.OddSphere.Serre.FiberTriv StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv

noncomputable section

universe u

namespace StableAdams.EtaleHomotopyType.OddSphere.Serre

open StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre StableAdams.ConnectiveComplexKTheory.SimplicialSerreSpectralSequence.Serre.FiberTriv
local notation "Sing" W:max => TopCat.toSSet.obj (TopCat.of W)
local notation "singMap" g:max => TopCat.toSSet.map (TopCat.ofHom g)

section Compare

variable {R : Type u} [Ring R] {E E' B : Type u} [TopologicalSpace E] [TopologicalSpace E']
  [TopologicalSpace B] {p : C(E, B)} {p' : C(E', B)} (A A' : ModuleCat.{u} R)
  (L : LiftingFunction p) (L' : LiftingFunction p') (q q' : ℕ) {N : ModuleCat.{u} R}
  (T : ∀ b : B, SSet.homology (Sing (fiber p b)) A q ⟶ N)
  (T' : ∀ b : B, SSet.homology (Sing (fiber p' b)) A' q' ⟶ N)
  [∀ b, IsIso (T b)] [∀ b, IsIso (T' b)]

/-- **Identification of the `E¹`-pages** of two fibrations over the same base whose fibre
homologies are trivialized by isomorphisms `T`, `T'` onto a common module `N`: both are the direct
sum, over the nondegenerate `d`-simplices of `Sing B`, of copies of `N`. -/
def e1CompareIso (d : ℕ) :
    E1 A (fil (singMap p)) (fil_mono (singMap p)) d q ≅
      E1 A' (fil (singMap p')) (fil_mono (singMap p')) d q' :=
  asIso (trivMap A L q T d) ≪≫ (asIso (trivMap A' L' q' T' d)).symm

variable {A A' L L' q q' T T'}

/-- The identification of the `E¹`-pages is compatible with `d¹`, if the trivializations are
transport invariant. -/
theorem e1CompareIso_comm (hT : IsTransportInvariant A L q T)
    (hT' : IsTransportInvariant A' L' q' T') (d : ℕ) :
    (e1CompareIso A A' L L' q q' T T' (d + 1)).hom ≫
        d1 A' (fil (singMap p')) (fil_mono (singMap p')) d q' =
      d1 A (fil (singMap p)) (fil_mono (singMap p)) d q ≫
        (e1CompareIso A A' L L' q q' T T' d).hom := by
  have h1 := d1_comp_trivMap hT d
  have h2 := d1_comp_trivMap hT' d
  simp only [e1CompareIso, Iso.trans_hom, asIso_hom, Iso.symm_hom, asIso_inv, Category.assoc]
  rw [← Category.assoc (d1 A _ _ d q), h1, Category.assoc]
  refine congrArg (trivMap A L q T (d + 1) ≫ ·) ?_
  rw [IsIso.inv_comp_eq, ← Category.assoc, ← h2, Category.assoc, IsIso.hom_inv_id, Category.comp_id]

variable (A A' L L' q q' T T')

/-- The identification `e1CompareIso` of the `E¹`-pages induces an isomorphism of the complexes
`E¹_{d+1,q} ⟶ E¹_{d,q} ⟶ E¹_{d-1,q}` whose homology is `E²_{d,q}`. -/
def e2ComplexIso (hT : IsTransportInvariant A L q T) (hT' : IsTransportInvariant A' L' q' T')
    (d : ℕ) :
    E2complex A (fil (singMap p)) (fil_mono (singMap p)) d q ≅
      E2complex A' (fil (singMap p')) (fil_mono (singMap p')) d q' :=
  ShortComplex.isoMk (e1CompareIso A A' L L' q q' T T' (d + 1))
    (e1CompareIso A A' L L' q q' T T' d) (e1CompareIso A A' L L' q q' T T' (d - 1))
    (e1CompareIso_comm hT hT' d)
    (by
      cases d with
      | zero =>
        erw [E2complex_g, E2complex_g, d1Out_zero, d1Out_zero, comp_zero, zero_comp]
      | succ d => exact e1CompareIso_comm hT hT' d)

/-- **The `E²`-pages of two fibrations over the same base with trivial local systems are
isomorphic**: the isomorphism of complexes `e2ComplexIso` induces an isomorphism on homology. -/
def e2CompareIso (hT : IsTransportInvariant A L q T) (hT' : IsTransportInvariant A' L' q' T')
    (d : ℕ) :
    E2 A (fil (singMap p)) (fil_mono (singMap p)) d q ≅
      E2 A' (fil (singMap p')) (fil_mono (singMap p')) d q' :=
  ShortComplex.homologyMapIso (e2ComplexIso A A' L L' q q' T T' hT hT' d)

end Compare

end StableAdams.EtaleHomotopyType.OddSphere.Serre
