module

public import StableAdams.AlgebraicTopology.SimplicialCategory.MappingComplexEdge
public import Mathlib.RingTheory.WittVector.IsPoly
public import Mathlib.Tactic.ReduceModChar
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.FiberSequence.HomotopyFiber
public import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FiniteProduct
import Mathlib.Topology.Homotopy.Product
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.FractureHypotheses
import StableAdams.AlgebraicTopology.AdamsConjecture.DiskModel.ArithmeticInputs.SphereSimplyConnected
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.FiberSequence.CWComplex
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section


/-!
# Localization hypotheses for the actual compactified universal bundles

`universal-bundle-localization-hypotheses` for the actual rigid models `E(I, S) = |ULift B(X_S^I × GL_I^+, GL^I × GL_I^+)|`
(every `n`, `I` including zero ranks, `S` including `∅`, so `B_I = E(I, ∅)` included):

* `higherEquiv`, `isWeakEquivalence_higherRetr`: removing the free factor `GL_I^+` is a simplicial homotopy
  equivalence `B(G × K, X × K) ≃ B(G, X)` — the retraction `ρ`, the inclusion `ι` (`ρ ι = 𝟙`) and the continuous natural
  transformation `ι ρ ⇒ 𝟙` with components `((x, 1), (1, k))` (`higherTau`, `ContNatTrans.singHomotopy`);
* **`goodU_rigidGL`**: every `E(I, S)` is simply connected with finitely generated integral homology in every degree,
  from `goodU_piβ`, `sc_fGL_all` and Matrix `finite_singH_fGL` (through `matrixFactorFin`);
* `sc_sphSet`, `sc_pi`, `sc_FibX`, `sc_Fpt`: the fibre `∏_t V_t` (spheres `𝕊^{i_t}`, points for zero ranks and outside
  `S`, the empty product) and its realized model are simply connected;
* **`isCubicalWeakEquivalence_rigidLocalization`**: for every `L ⊆ ℤ`, the existing `StrictLocalizationFiber`
  comparison `L_S F → hofib(L_S p)` of the actual fibre sequence `F → E(I, S) → E(I, ∅)` is a cubical weak
  equivalence; the CW hypotheses are the actual CW structures of the realizations (`RealizationCW.instCWComplex`, T2).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory StableAdams.SectionedFibrationClassification StableAdams.ConnectiveComplexKTheory

noncomputable section

set_option linter.unusedSectionVars false

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

section Higher

variable {G K : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [TopologicalSpace.MetrizableSpace G] [Group K] [TopologicalSpace K] [IsTopologicalGroup K]
  [TopologicalSpace.MetrizableSpace K]
  {X : Type} [TopologicalSpace X] [TopologicalSpace.MetrizableSpace X]
  (α : ContRightAction X G) (hα : Continuous fun p : X × G => α.act p.1 p.2)

/-- The inclusion functor `X ⋊ G ⥤ (X × K) ⋊ (G × K)`, `x ↦ (x, 1)`. -/
abbrev higherInclF : ContArrowFunctor α.actionCat (higherAction (K := K) α hα).actionCat :=
  actHomFunctor α (higherAction (K := K) α hα) (fun x => (x, (1 : K))) continuous_higherObj
    (MonoidHom.inl G K) continuous_higherHom (higherIncl_equiv α hα)

/-- **The retraction functor** `(X × K) ⋊ (G × K) ⥤ X ⋊ G`, `(x, k) ↦ x`, `(g, h) ↦ g`. -/
abbrev higherRetrF : ContArrowFunctor (higherAction (K := K) α hα).actionCat α.actionCat :=
  actHomFunctor (higherAction (K := K) α hα) α Prod.fst continuous_fst (MonoidHom.fst G K) continuous_fst
    (fun _ _ => rfl)

/-- The retraction `B(G × K, X × K) ⟶ B(G, X)`. -/
abbrev higherRetr : (higherAction (K := K) α hα).actionCat.singNerve ⟶ α.actionCat.singNerve :=
  (higherRetrF α hα).singNerveMap

/-- **The contraction of the free factor**: `ι ρ ⇒ 𝟙`, component `((x, 1), (1, k)) : (x, 1) → (x, k)`. -/
def higherTau : ContArrowFunctor.ContNatTrans ((higherRetrF (K := K) α hα).comp (higherInclF α hα))
    (ContArrowFunctor.id _) where
  app c := show (X × K) × (G × K) from (((show X × K from c).1, 1), (1, (show X × K from c).2))
  continuous_app := by
    have := (higherAction (K := K) α hα).cgX
    exact (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (X × K) ((X × K) × (G × K)) _).1
      ((continuous_fst.prodMk continuous_const).prodMk (continuous_const.prodMk continuous_snd))
  src_app _ := rfl
  tgt_app c := Prod.ext (α.act_one _) (one_mul _)
  naturality f := by
    refine Prod.ext rfl (Prod.ext ?_ ?_)
    · exact (mul_one _).trans (one_mul _).symm
    · exact one_mul _

theorem higherIncl_retr : higherIncl (K := K) α hα ≫ higherRetr α hα = 𝟙 _ := by
  rw [← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_id]
  rfl

/-- **`B(G × K, X × K) ≃ B(G, X)`**: a simplicial homotopy equivalence (`ρ`, `ι`). -/
def higherEquiv : StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents.SHomotopyEquiv (higherAction (K := K) α hα).actionCat.singNerve
    α.actionCat.singNerve where
  hom := higherRetr α hα
  inv := higherIncl α hα
  homInvHomotopy := by
    have H := (higherTau (K := K) α hα).singHomotopy
    rw [ContArrowFunctor.singNerveMap_comp, ContArrowFunctor.singNerveMap_id] at H
    exact H
  invHomHomotopy := by
    rw [higherIncl_retr]
    exact SSet.RelativeMorphism.Homotopy.refl _

theorem isWeakEquivalence_higherRetr : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (higherRetr (K := K) α hα) :=
  (higherEquiv α hα).isWeakEquivalence

end Higher

/-! ### The actual models: simple connectivity and finite integral homology -/

section Actual

open StableAdams.ArithmeticFractureSquare.DiskSphere

variable (n : ℕ) (I : Fin n → ℕ)

/-- **`E(I, S)` (and `B_I = E(I, ∅)`) are simply connected with finitely generated integral homology**: the higher
retraction `E(I, S) → |ULift B(X_S^I, GL^I)|` is a weak equivalence (`higherEquiv`), and the latter is the finite
product of single factors (`goodU_piβ`, `sc_fGL_all`, Matrix `finite_singH_fGL`). -/
theorem goodU_rigidGL (S : Finset (Fin n)) : GoodU (rigidGL n I S).actionCat.singNerve :=
  goodU_of_weq (SSet.uliftFunctor.{1, 0}.map (higherRetr (K := GLPlus n I) (rigidFam n I S).piβ
      (continuous_piAction _ _)))
    (StableAdams.GammaSpaceHomotopyTheory.MixedVarianceBarComparison.ULiftReal.isWeakEquivalence_ulift _ (isWeakEquivalence_higherRetr _ _))
    (goodU_piβ (rigidFam n I S) fun _ => ⟨sc_fGL_all _ _, fun k => matrixFactorFin _ _ k⟩)

theorem sc_sphSet (i : ℕ) (b : Bool) : SimplyConnectedSpace (sphSet i b) := by
  have hsub : ∀ (i : ℕ) (b : Bool), (b = false ∨ i = 0) → Subsingleton (sphSet i b) := by
    intro i b h
    rcases h with rfl | rfl
    · exact ⟨fun x y => Subtype.ext (x.2.trans y.2.symm)⟩
    · exact ⟨fun x y => Subtype.ext (Subsingleton.elim (α := PUnit) _ _)⟩
  have hc : ∀ (i : ℕ) (b : Bool), (b = false ∨ i = 0) → SimplyConnectedSpace (sphSet i b) := by
    intro i b h
    have := hsub i b h
    have : Unique (sphSet i b) := uniqueOfSubsingleton ⟨sphBase i, sphBase_mem i b⟩
    infer_instance
  cases b with
  | false => exact hc i false (Or.inl rfl)
  | true =>
    cases i with
    | zero => exact hc 0 true (Or.inr rfl)
    | succ k => exact sc_sphSet_succ_true k

theorem sc_pi {ι : Type} {Z : ι → Type} [∀ i, TopologicalSpace (Z i)] [∀ i, SimplyConnectedSpace (Z i)] :
    SimplyConnectedSpace (∀ i, Z i) := by
  rw [simply_connected_iff_paths_homotopic]
  refine ⟨inferInstance, fun x y => ⟨fun p q => ?_⟩⟩
  rw [← Path.Homotopic.pi_proj p, ← Path.Homotopic.pi_proj q]
  congr 1
  funext i
  exact Subsingleton.elim _ _

/-- **The fibre model is simply connected**: `∏_t V_t` is a product of simply connected spheres and points. -/
theorem sc_FibX (S : Finset (Fin n)) : SimplyConnectedSpace (FibX n I S) := by
  have : ∀ t, SimplyConnectedSpace ((rigidFam n I S).X t) := fun _ => sc_sphSet _ _
  exact sc_pi

theorem sc_Fpt (S : Finset (Fin n)) : SimplyConnectedSpace (Fpt n I S).carrier := by
  have := sc_FibX n I S
  have : SimplyConnectedSpace |Untwist.singF (FibX n I S)| :=
    @StableAdams.ArithmeticFractureSquare.DiskSphere.scRev _ (FibX n I S) _ _ (sc_FibX n I S)
      (sSetTopAdj.counit.app (TopCat.of (FibX n I S))).hom
      (StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isCubicalWeakEquivalence_counit _)
  exact (hU (Untwist.singF (FibX n I S))).toHomotopyEquiv.simplyConnectedSpace

end Actual

/-! ### Localization of the actual fibre sequence -/

section Localize

open StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber StableAdams.ArithmeticFractureSquare.Serre

variable (n : ℕ) (I : Fin n → ℕ) (S : Finset (Fin n))

/-- **`universe-bundle-localization` for the actual rigid bundle**: for every `L ⊆ ℤ` (in particular the `p`-local
`S = ℤ ∖ pℤ`), the strict localization of the actual fibre sequence `F → E(I, S) → E(I, ∅)` is a fibre sequence:
`c : L_S F → hofib(L_S p)` is a cubical weak equivalence. The CW hypotheses are the actual CW structures of the
realizations (`RealizationCW.instCWComplex`), Hausdorff, with simple connectivity from `goodU_rigidGL`, `sc_Fpt`. -/
theorem isCubicalWeakEquivalence_rigidLocalization (L : Submonoid ℤ) :
    IsCubicalWeakEquivalence (comparison ((rigidUntwist n I S).jPt (y₀ n I) (bpt n I S))
      ((rigidUntwist n I S).pPt (y₀ n I) (bpt n I S)) L (rigid_zero n I S)) := by
  exact @isCubicalWeakEquivalence_comparison_of_cwComplex L _ _ _ _ _ (sc_Fpt n I S) _ _
    (goodU_rigidGL n I S).1 _ _ (goodU_rigidGL n I ∅).1 _ _ (rigid_zero n I S)
    (isCubicalWeakEquivalence_rigidFiberComparison n I S)

end Localize

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
