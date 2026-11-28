module

public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.RowFibrationReplacement
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.LatchingCube
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.SkeletalFiltration.FinitePosetLatching
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.FiniteDirectCocone
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharpness of the outer latching map

The first step of the proof of sharp diagonal descent: for a bisimplicial map
`p : E ⟶ Y` with every row `p_j` sharp and every outer operator square homotopy cartesian, the
induced map of outer latching objects `L_n p : L_n E ⟶ L_n Y` is sharp, and the latching square
`L_n p → p_n` is homotopy cartesian (`latch_sharp_hc`).

Proof: the proper-subset cube `T ↦ E_{|T|}` (`SkeletalCoendPresentation.Cube.cube`), reindexed in `Type u`
(`cubeU`), is a finite direct diagram with mono latching maps (`SkeletalCoendPresentation.Cube.mono_cubeLatchMap`);
finite direct sharp gluing gives sharpness of `L_n p` and fixed-base comparison over `p_n` gives
the latching square.
-/

open CategoryTheory Limits Opposite Simplicial MorphismProperty HomotopicalAlgebra

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.Bisimplicial
  StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents StableAdams.GammaSpaceHomotopyTheory.SkeletalCoendPresentation.Cube StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.Reedy
  StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization.SimplexReedy

attribute [local instance] KanQuillen.modelCategory

variable (n : ℕ)

/-- The cardinality degree on proper subsets. -/
def cardDeg : PS n → ℕ := fun T => T.1.card

lemma cardDeg_strictMono : StrictMono (cardDeg n) := fun _ _ h => Finset.card_lt_card h

/-- The direct degree on `PL (PS n)`. -/
abbrev cdeg : PL.{u} (PS n) → ℕ := pdeg (cardDeg n)

lemma cdeg_lt : ∀ ⦃X Y : PL.{u} (PS n)⦄ (g : X ⟶ Y), ¬ identities _ g → cdeg n X < cdeg n Y :=
  pdeg_lt (cardDeg n) (cardDeg_strictMono n)

/-- `Below n T ≃o {T' ∈ PS n // T' < T}`. -/
def belowIso (x : PL.{u} (PS n)) : Below n x.down.1 ≃o {y : PS n // y < x.down} where
  toFun T := ⟨⟨T.1, fun h => absurd T.2 (by rw [h]; exact not_lt_of_ge (Finset.subset_univ _))⟩,
    T.2⟩
  invFun y := ⟨y.1.1, y.2⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

variable (E Y : BisSet.{u})

/-- **The proper-subset cube in `Type u`.** -/
noncomputable def cubeU : PL.{u} (PS n) ⥤ SSet.{u} := downF ⋙ cube n E

theorem mono_latchMap_cubeU (x : PL.{u} (PS n)) :
    Mono (latchMap (SimplicialModelFunctionComplex.directReedy (cdeg n) (cdeg_lt n)) (cubeU n E) x) :=
  mono_latchMap_of_final _ _ _ x (belowFunOf x (belowIso n x)) (mono_cubeLatchMap n E x.down.1)

/-- The cube cocone with point the outer latching object. -/
noncomputable def cubeUCocone : Cocone (cubeU n E) :=
  ((colimit.cocone (latchDiagE n E)).whisker (Φ n)).whisker downF

noncomputable def cubeUIsColimit : IsColimit (cubeUCocone n E) :=
  (Functor.Final.isColimitWhiskerEquiv downF _).symm (cubeIsColimit n E)

lemma cubeUCocone_ι_latchMap (x : PL.{u} (PS n)) :
    (cubeUCocone n E).ι.app x ≫ outerLatchMap E n = E.map (sig x.down.1).op :=
  cubeι_latchMap n E x.down

variable {E Y} (p : E ⟶ Y)

/-- The map of latching diagrams. -/
noncomputable abbrev latchNat : latchDiagE n E ⟶ latchDiagE n Y :=
  Functor.whiskerLeft (latchDiag reedyOp (le_refl (reedyOp.deg (op ⦋n⦌))))
    (Functor.whiskerLeft (lt reedyOp (reedyOp.deg (op ⦋n⦌))).ι p)

/-- The map of cubes. -/
noncomputable def cubeUMap : cubeU n E ⟶ cubeU n Y :=
  Functor.whiskerLeft downF (Functor.whiskerLeft (Φ n) (latchNat n p))

lemma cubeUMap_app (x : PL.{u} (PS n)) :
    (cubeUMap n p).app x = p.app (op ⦋x.down.1.card⦌) := rfl

lemma cubeUCocone_ι_latchFMap (x : PL.{u} (PS n)) :
    (cubeUCocone n E).ι.app x ≫ latchFMap reedyOp p (op ⦋n⦌) =
      (cubeUMap n p).app x ≫ (cubeUCocone n Y).ι.app x :=
  ι_colimMap (latchNat n p) _

/-- The cocone `E_{|T|} ⟶ E_n`, `E(σ_T)`. -/
noncomputable def cubeUToTop : cubeU n E ⟶ (Functor.const _).obj (E.obj (op ⦋n⦌)) where
  app x := E.map (sig x.down.1).op
  naturality x y g := by
    change E.map (rho x.down.1 y.down.1).op ≫ E.map (sig y.down.1).op = E.map (sig x.down.1).op ≫ 𝟙 _
    rw [Category.comp_id, ← E.map_comp, ← op_comp, sig_rho (show x.down.1 ≤ y.down.1 from PL.le g)]

/-- **The latching map of `p` is sharp and the latching square is homotopy cartesian.** -/
theorem latch_sharp_hc (hp : ∀ q, IsSharp (p.app q))
    (hsq : ∀ ⦃q q' : SimplexCategoryᵒᵖ⦄ (θ : q ⟶ q'), OuterHC p θ) :
    IsSharp (latchFMap reedyOp p (op ⦋n⦌)) ∧
      IsHomotopyCartesian sSetFact (outerLatchMap Y n) (p.app (op ⦋n⦌))
        (latchFMap reedyOp p (op ⦋n⦌)) (outerLatchMap E n)
        (latchMap_comm reedyOp p (op ⦋n⦌)).symm := by
  have hA := mono_latchMap_cubeU n E
  have hB := mono_latchMap_cubeU n Y
  have hsq' : ∀ ⦃j j' : PL.{u} (PS n)⦄ (g : j ⟶ j'), IsHomotopyCartesian sSetFact
      ((cubeU n Y).map g) ((cubeUMap n p).app j') ((cubeUMap n p).app j) ((cubeU n E).map g)
      ((cubeUMap n p).naturality g).symm := fun j j' g => hsq _
  refine ⟨(directGluing (cdeg n) (cdeg_lt n) (cubeUMap n p) hA hB (cubeUIsColimit n E)
    (cubeUIsColimit n Y) _ (cubeUCocone_ι_latchFMap n p) (fun _ => hp _) hsq').1, ?_⟩
  refine baseCmp (cdeg n) (cdeg_lt n) (cubeUMap n p) hA hB (cubeUIsColimit n E)
    (cubeUIsColimit n Y) _ (cubeUCocone_ι_latchFMap n p) (p.app (op ⦋n⦌)) (hp _)
    (cubeUToTop n (E := E)) (cubeUToTop n (E := Y)) (fun x => (p.naturality _).symm) (fun x => hsq _) _ _
    (cubeUCocone_ι_latchMap n E) (cubeUCocone_ι_latchMap n Y) _

end StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement
