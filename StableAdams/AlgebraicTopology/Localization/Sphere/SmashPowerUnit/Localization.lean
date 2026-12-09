module

public import StableAdams.AlgebraicTopology.Localization.HomologyCriterion.IntegralHomology
import all Mathlib.Analysis.InnerProductSpace.Orientation
import all Mathlib.LinearAlgebra.Determinant
import all Mathlib.LinearAlgebra.Dimension.Basic
import all TauCeti.Topology.CWComplex.Classical.Sphere.Basic
public import StableAdams.Topology.Category.CGWH.Smash.Sphere
public import StableAdams.AlgebraicTopology.SingularHomology.Smash.RelativeHomology
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.Torsion
public import StableAdams.AlgebraicTopology.SingularHomology.Smash.Product
public import StableAdams.AlgebraicTopology.Localization.Sphere.SmashPowerUnit.HomologyIso
import Mathlib.Tactic.Basify
import Mathlib.Topology.ExtremallyDisconnected
import StableAdams.AlgebraicTopology.SingularHomology.Smash.SimplyConnected
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.HomotopyType.Attachment
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Topology.CWComplex.HomotopyType.Pointed
import StableAdams.AlgebraicTopology.Localization.Acyclicity.HomologyEquivalence
import StableAdams.AlgebraicTopology.SingularHomology.Smash.FactorComparison
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.UnitHomology
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Topology
import StableAdams.AlgebraicTopology.Localization.SimplyConnected.Extension
import StableAdams.Topology.Homotopy.Cube.DiskCubeHomeomorph
import Std.Tactic.BVDecide.Normalize.Prop
import TauCeti.Algebra.Category.ModuleCat.Monoidal.Unit
import StableAdams.Tactic.Extensions

@[expose] public section

noncomputable section
universe u v

open CategoryTheory MonoidalCategory Topology Set
open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.OperadicCoendMonad.SmashCoh StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SmashPerm
  StableAdams.GammaSpaceHomotopyTheory.VerticalGridNerveResolution.SmashPower
open TauCeti

namespace StableAdams.ArithmeticFractureSquare.LocalizedSmashUnit

open CWFlatSmash CWFlatSmashMaps

/-- Simple connectivity of every actual positive flat power, with no finite-cell assumption. -/
theorem flatPower_simplyConnected (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] [SimplyConnectedSpace P.X] :
    ∀ n : ℕ, SimplyConnectedSpace (Q P (n + 1))
  | 0 => by
      have : SimplyConnectedSpace (comb P 0).eval.X := by
        change SimplyConnectedSpace P.X
        infer_instance
      exact (positiveHomeo P 0).toHomotopyEquiv.simplyConnectedSpace
  | n + 1 => by
      have hprev : SimplyConnectedSpace (Q P (n + 1)) :=
        flatPower_simplyConnected P n
      have hfirst : SimplyConnectedSpace (Q P (0 + 1)) :=
        flatPower_simplyConnected P 0
      obtain ⟨ht, ⟨hc⟩⟩ := positive_t2_cw P n
      letI : T2Space (Q P (n + 1)) := ht
      letI : CWComplex (univ : Set (Q P (n + 1))) := hc
      obtain ⟨ht₁, ⟨hc₁⟩⟩ := positive_t2_cw P 0
      letI : T2Space (Q P (0 + 1)) := ht₁
      letI : CWComplex (univ : Set (Q P (0 + 1))) := hc₁
      let A : PSpace.{u} := ⟨Q P (n + 1), base P (n + 1)⟩
      let B : PSpace.{u} := ⟨Q P (0 + 1), base P (0 + 1)⟩
      haveI : SimplyConnectedSpace A.X := hprev
      haveI : SimplyConnectedSpace B.X := hfirst
      haveI : UCompactlyGeneratedSpace.{u} A.X :=
        STree.allCG_of_allCW (.leaf A) (leaf_allCW A)
      haveI : UCompactlyGeneratedSpace.{u} B.X :=
        STree.allCG_of_allCW (.leaf B) (leaf_allCW B)
      have hsmash : SimplyConnectedSpace
          (TopSmash (base P (n + 1)) (base P (0 + 1))) :=
        BinarySmashSimplyConnected.smash_simplyConnected A B
          (CWCat.isClosedHEP_singleton_univ A.pt)
          (CWCat.isClosedHEP_singleton_univ B.pt)
      haveI : SimplyConnectedSpace
          (TopSmash (positiveBase P n) (positiveBase P 0)) := by
        exact hsmash
      have hflat : SimplyConnectedSpace (Q P ((n + 1) + (0 + 1))) :=
        (blockHomeo P n 0).toHomotopyEquiv.simplyConnectedSpace
      simpa [Nat.add_assoc] using hflat

/-- The flat powers of the specified model of the retained localized sphere are simply
connected in every positive rank. -/
theorem modelPower_simplyConnected (S : Submonoid ℤ) (d : ℕ) (hd : 2 ≤ d)
    (a : TopCat.sphere.{u} d) (B : PSpace.{u}) [T2Space B.X]
    [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (n : ℕ) : SimplyConnectedSpace (Q B (n + 1)) := by
  letI : SimplyConnectedSpace
      (TransportedSphereUnitHomology.pointedSphere d a).carrier :=
    TransportedSphereUnitHomology.sphere_simplyConnected d hd
  letI : SimplyConnectedSpace B.X :=
    TransportedSphereUnitHomology.model_simplyConnected S
      (TransportedSphereUnitHomology.pointedSphere d a) e
  exact flatPower_simplyConnected B n

/-- The literal map used in every rank: the flat power of the transported original unit. -/
def originalUnitPower (S : Submonoid ℤ) (d : ℕ) (a : TopCat.sphere.{u} d)
    {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (n : ℕ) :
    C(Q (sourcePSpace (TransportedSphereUnitHomology.pointedSphere d a)) (n + 1),
      Q B (n + 1)) :=
  transportedUnitPower S (TransportedSphereUnitHomology.pointedSphere d a) e (n + 1)

theorem originalUnitPower_base (S : Submonoid ℤ) (d : ℕ)
    (a : TopCat.sphere.{u} d) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (n : ℕ) :
    originalUnitPower S d a e n
      (base (sourcePSpace (TransportedSphereUnitHomology.pointedSphere d a)) (n + 1)) =
      base B (n + 1) :=
  power_base _ _ _

theorem originalUnitPower_mk (S : Submonoid ℤ) (d : ℕ)
    (a : TopCat.sphere.{u} d) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (n : ℕ) (v : Fin (n + 1) → TopCat.sphere.{u} d) :
    originalUnitPower S d a e n (Flat.mk v) =
      Flat.mk (fun i => e.invFun (SphereDegree.eta S
        (TransportedSphereUnitHomology.pointedSphere d a) (v i))) :=
  transportedUnitPower_mk S (TransportedSphereUnitHomology.pointedSphere d a) e (n + 1) v

/-- Every flat tuple decomposes into its ordered first and second blocks. -/
theorem concat_surjective (P : PSpace.{u}) (i j : ℕ) :
    Function.Surjective
      (fun p : Q P i × Q P j => concat P i j p.1 p.2) := by
  intro z
  obtain ⟨v, rfl⟩ := Quot.mk_surjective z
  change (Fin (i + j) → P.X) at v
  refine ⟨(Flat.mk (fun k => v (Fin.castAdd j k)),
    Flat.mk (fun k => v (Fin.natAdd i k))), ?_⟩
  change Flat.mk (Fin.append (fun k => v (Fin.castAdd j k))
    (fun k => v (Fin.natAdd i k))) = Flat.mk v
  rw [Fin.append_castAdd_natAdd]

def blockMap (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] (i j : ℕ) :
    C(Q P ((i + 1) + (j + 1)),
      TopSmash (positiveBase P i) (positiveBase P j)) :=
  ⟨blockHomeo P i j, (blockHomeo P i j).continuous⟩

theorem power_positiveBase {A B : PSpace.{u}}
    (f : C(A.X, B.X)) (hf : f A.pt = B.pt) (i : ℕ) :
    power f hf (i + 1) (positiveBase A i) = positiveBase B i := by
  exact power_base f hf (i + 1)

/-- The square relating the actual flat power to the binary smash map commutes.
The block homeomorphisms retain the ordered quotient coordinates. -/
theorem power_block_natural {A B : PSpace.{u}}
    [T2Space A.X] [CWComplex (univ : Set A.X)]
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (f : C(A.X, B.X)) (hf : f A.pt = B.pt) (i j : ℕ) :
    (blockMap B i j).comp (power f hf ((i + 1) + (j + 1))) =
      (BinarySmashRelativeHomology.smashMap
        (A := ⟨positive A i, positiveBase A i⟩)
        (B := ⟨positive A j, positiveBase A j⟩)
        (A' := ⟨positive B i, positiveBase B i⟩)
        (B' := ⟨positive B j, positiveBase B j⟩)
        (power f hf (i + 1)) (power f hf (j + 1))
        (power_positiveBase f hf i) (power_positiveBase f hf j)).comp
        (blockMap A i j) := by
  apply ContinuousMap.ext
  intro z
  obtain ⟨⟨x, y⟩, rfl⟩ := concat_surjective A (i + 1) (j + 1) z
  change blockMap B i j
      (power f hf ((i + 1) + (j + 1)) (concat A (i + 1) (j + 1) x y)) =
    BinarySmashRelativeHomology.smashMap
      (A := ⟨positive A i, positiveBase A i⟩)
      (B := ⟨positive A j, positiveBase A j⟩)
      (A' := ⟨positive B i, positiveBase B i⟩)
      (B' := ⟨positive B j, positiveBase B j⟩)
      (power f hf (i + 1)) (power f hf (j + 1))
      (power_positiveBase f hf i) (power_positiveBase f hf j)
      (blockMap A i j (concat A (i + 1) (j + 1) x y))
  rw [power_concat f hf (i + 1) (j + 1) x y]
  rw [concat_eq_block B i j, concat_eq_block A i j]
  change blockHomeo B i j ((blockHomeo B i j).symm
      (TopSmash.mk (kPair ((power f hf (i + 1)) x) ((power f hf (j + 1)) y)))) =
    TopSmash.map (power f hf (i + 1)) (power f hf (j + 1))
      (power_positiveBase f hf i) (power_positiveBase f hf j)
      (blockHomeo A i j ((blockHomeo A i j).symm (TopSmash.mk (kPair x y))))
  rw [Homeomorph.apply_symm_apply, Homeomorph.apply_symm_apply]
  rfl

/-- The flat/tree comparison uses compact generation of the leaves; it also applies to
the retained Euclidean sphere carrier without choosing a CW structure on its `ULift` subtype. -/
theorem allCG_constant (P : PSpace.{u}) [UCompactlyGeneratedSpace.{u} P.X]
    (T : STree.{u}) (h : ∀ j, T.fam j = P) : T.AllCG := by
  induction T with
  | leaf Q =>
      have hQ : Q = P := h PUnit.unit
      subst Q
      change UCompactlyGeneratedSpace.{u} P.X
      exact inferInstance
  | node l r ihl ihr =>
      exact ⟨ihl (fun j => h (.inl j)), ihr (fun j => h (.inr j))⟩

def treeHomeoCG (P : PSpace.{u}) [UCompactlyGeneratedSpace.{u} P.X]
    (T : STree.{u}) (n : ℕ) (e : T.Leaves ≃ Fin n)
    (h : ∀ j, T.fam j = P) :
    Flat (fun _ : Fin n => P) ≃ₜ T.eval.X :=
  (Flat.permHomeo (fun _ : Fin n => P) e).trans
    ((Flat.congrHomeo (funext fun j => (h j).symm)).trans
      (STree.flatHomeo T (allCG_constant P T h)))

def positiveHomeoCG (P : PSpace.{u}) [UCompactlyGeneratedSpace.{u} P.X]
    (n : ℕ) : positive P n ≃ₜ (comb P n).eval.X :=
  treeHomeoCG P (comb P n) (n + 1) (leafEquiv P n) (famEq P n)

theorem euclideanSphere_cg (d : ℕ) :
    UCompactlyGeneratedSpace.{u} (TopCat.sphere.{u} d) := by
  change UCompactlyGeneratedSpace.{u}
    (ULift.{u} (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
  infer_instance

/-- Lift a characteristic partial equivalence that lands in a closed carrier to the
carrier subtype. The lifted target retains the original open cell. -/
def partialEquivToSubtype {D : Type v} {X : Type u} [TopologicalSpace X]
    (C : Set X) (e : PartialEquiv D X) (h : ∀ x, e x ∈ C) :
    PartialEquiv D C where
  toFun x := ⟨e x, h x⟩
  invFun y := e.symm y.1
  source := e.source
  target := {y | y.1 ∈ e.target}
  map_source' _ hx := e.map_source' hx
  map_target' _ hy := e.map_target' hy
  left_inv' _ hx := e.left_inv' hx
  right_inv' _ hy := Subtype.ext (e.right_inv' hy)

theorem partialEquivToSubtype_image {D : Type v} {X : Type u} [TopologicalSpace X]
    (C : Set X) (e : PartialEquiv D X) (h : ∀ x, e x ∈ C) (s : Set D) :
    Subtype.val '' ((partialEquivToSubtype C e h) '' s) = e '' s := by
  ext y
  simp only [mem_image]
  constructor
  · rintro ⟨z, ⟨x, hx, rfl⟩, rfl⟩
    exact ⟨x, hx, rfl⟩
  · rintro ⟨x, hx, rfl⟩
    exact ⟨⟨e x, h x⟩, ⟨x, hx, rfl⟩, rfl⟩

theorem partialEquivToSubtype_image_inter {D : Type v} {X : Type u}
    [TopologicalSpace X] (C : Set X) (e : PartialEquiv D X)
    (h : ∀ x, e x ∈ C) (A : Set C) (s : Set D) :
    Subtype.val '' (A ∩ (partialEquivToSubtype C e h) '' s) =
      (Subtype.val '' A) ∩ (e '' s) := by
  rw [Set.image_inter Subtype.val_injective, partialEquivToSubtype_image]

theorem partialEquivToSubtype_continuousOn {D : Type v} {X : Type u}
    [TopologicalSpace D] [TopologicalSpace X]
    (C : Set X) (e : PartialEquiv D X) (h : ∀ x, e x ∈ C) (s : Set D)
    (he : ContinuousOn e s) : ContinuousOn (partialEquivToSubtype C e h) s := by
  apply continuousOn_iff_continuous_domRestrict.mpr
  exact ((continuousOn_iff_continuous_domRestrict.mp he).subtype_mk
    (fun x => h x.1))

theorem partialEquivToSubtype_continuousOn_symm {D : Type v} {X : Type u}
    [TopologicalSpace D] [TopologicalSpace X]
    (C : Set X) (e : PartialEquiv D X) (h : ∀ x, e x ∈ C)
    (he : ContinuousOn e.symm e.target) :
    ContinuousOn (partialEquivToSubtype C e h).symm
      (partialEquivToSubtype C e h).target := by
  exact he.comp continuous_subtype_val.continuousOn (fun _ hy => hy)

theorem partialEquivToSubtype_disjoint {D E : Type v} {X : Type u} [TopologicalSpace X]
    (C : Set X) (e : PartialEquiv D X) (f : PartialEquiv E X)
    (he : ∀ x, e x ∈ C) (hf : ∀ y, f y ∈ C) (s : Set D) (t : Set E)
    (hd : Disjoint (e '' s) (f '' t)) :
    Disjoint ((partialEquivToSubtype C e he) '' s)
      ((partialEquivToSubtype C f hf) '' t) := by
  apply (disjoint_image_iff Subtype.val_injective).1
  simpa only [partialEquivToSubtype_image] using hd

theorem cwComplexSubtype_pairwise {X : Type u} [TopologicalSpace X]
    {C : Set X} [CWComplex C]
    (h : ∀ n (i : Topology.RelCWComplex.cell C n) x,
      (Topology.RelCWComplex.map n i) x ∈ C) :
    (univ : Set (Σ n, Topology.RelCWComplex.cell C n)).PairwiseDisjoint
      (fun ni => (partialEquivToSubtype C
        (Topology.RelCWComplex.map ni.1 ni.2) (h ni.1 ni.2)) ''
          Metric.ball 0 1) := by
  intro a _ b _ hab
  exact partialEquivToSubtype_disjoint C
    (Topology.RelCWComplex.map a.1 a.2)
    (Topology.RelCWComplex.map b.1 b.2)
    (h a.1 a.2) (h b.1 b.2) _ _
    (Topology.RelCWComplex.pairwiseDisjoint
      (C := C) (mem_univ a) (mem_univ b) hab)

theorem cwComplexSubtype_mapsTo {X : Type u} [TopologicalSpace X]
    {C : Set X} [CWComplex C]
    (h : ∀ n (i : Topology.RelCWComplex.cell C n) x,
      (Topology.RelCWComplex.map n i) x ∈ C)
    (n : ℕ) (i : Topology.RelCWComplex.cell C n) :
    ∃ I : Π m, Finset (Topology.RelCWComplex.cell C m),
      MapsTo (partialEquivToSubtype C (Topology.RelCWComplex.map n i) (h n i))
        (Metric.sphere 0 1)
        (⋃ m, ⋃ (_ : m < n), ⋃ j ∈ I m,
          (partialEquivToSubtype C (Topology.RelCWComplex.map m j) (h m j)) ''
            Metric.closedBall 0 1) := by
  obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo (C := C) n i
  refine ⟨I, fun x hx => ?_⟩
  have this := hI hx
  simp only [mem_iUnion] at this ⊢
  obtain ⟨m, hm, j, hj, p, hp, he⟩ := this
  exact ⟨m, hm, j, hj, p, hp, Subtype.ext he⟩

theorem cwComplexSubtype_closed {X : Type u} [TopologicalSpace X]
    [T2Space X] {C : Set X} [CWComplex C]
    (h : ∀ n (i : Topology.RelCWComplex.cell C n) x,
      (Topology.RelCWComplex.map n i) x ∈ C)
    (A : Set C)
    (hA : ∀ n (i : Topology.RelCWComplex.cell C n),
      IsClosed (A ∩ (partialEquivToSubtype C
        (Topology.RelCWComplex.map n i) (h n i)) '' Metric.closedBall 0 1)) :
    IsClosed A := by
  have hC : IsClosed C := Topology.CWComplex.isClosed (C := C)
  have hAC : Subtype.val '' A ⊆ C := by
    rintro _ ⟨x, _, rfl⟩
    exact x.2
  have hClosed : IsClosed (Subtype.val '' A) := by
    apply Topology.CWComplex.closed' (C := C) _ hAC
    intro n i
    change IsClosed ((Subtype.val '' A) ∩
      (Topology.RelCWComplex.map (C := C) n i) '' Metric.closedBall 0 1)
    rw [← partialEquivToSubtype_image_inter C
      (Topology.RelCWComplex.map (C := C) n i) (h n i) A (Metric.closedBall 0 1)]
    exact (hC.isClosedMap_subtype_val) _ (hA n i)
  have hpre : IsClosed ((Subtype.val : C → X) ⁻¹' (Subtype.val '' A)) :=
    hClosed.preimage (continuous_subtype_val : Continuous (Subtype.val : C → X))
  rwa [Subtype.val_injective.preimage_image] at hpre

theorem cwComplexSubtype_union {X : Type u} [TopologicalSpace X]
    {C : Set X} [CWComplex C]
    (h : ∀ n (i : Topology.RelCWComplex.cell C n) x,
      (Topology.RelCWComplex.map n i) x ∈ C) :
    (⋃ n, ⋃ i : Topology.RelCWComplex.cell C n,
      (partialEquivToSubtype C (Topology.RelCWComplex.map n i) (h n i)) ''
        Metric.closedBall 0 1) = univ := by
  ext y
  simp only [mem_iUnion, mem_univ, iff_true]
  have hy : (y : X) ∈ ⋃ n, ⋃ i : Topology.RelCWComplex.cell C n,
      (Topology.RelCWComplex.map n i) '' Metric.closedBall 0 1 :=
    (Topology.CWComplex.union (C := C)).symm.subset y.2
  simp only [mem_iUnion] at hy
  obtain ⟨n, i, x, hx, he⟩ := hy
  exact ⟨n, i, x, hx, Subtype.ext he⟩

/-- Transfer an ambient CW structure to its carrier subtype when each characteristic
map takes values in that carrier, as happens for the supplied Euclidean sphere cells. -/
@[instance_reducible]
noncomputable def cwComplexSubtypeOfMapsTo {X : Type u} [TopologicalSpace X]
    [T2Space X] {C : Set X} [CWComplex C]
    (h : ∀ n (i : Topology.RelCWComplex.cell C n) x,
      (Topology.RelCWComplex.map n i) x ∈ C) :
    CWComplex (univ : Set C) where
  cell n := Topology.RelCWComplex.cell C n
  map n i := partialEquivToSubtype C (Topology.RelCWComplex.map n i) (h n i)
  source_eq n i := Topology.RelCWComplex.source_eq n i
  continuousOn n i := partialEquivToSubtype_continuousOn C
    (Topology.RelCWComplex.map n i) (h n i) _
    (Topology.RelCWComplex.continuousOn n i)
  continuousOn_symm n i := partialEquivToSubtype_continuousOn_symm C
    (Topology.RelCWComplex.map n i) (h n i)
    (Topology.RelCWComplex.continuousOn_symm n i)
  pairwiseDisjoint' := cwComplexSubtype_pairwise h
  mapsTo' := cwComplexSubtype_mapsTo h
  closed' A _ hA := cwComplexSubtype_closed h A hA
  union' := cwComplexSubtype_union h

/-- The supplied two-cell sphere structure also gives a CW structure on the
Euclidean sphere as a subtype, the carrier used by `TopCat.sphere`. -/
theorem euclideanSphereSubtype_cw (d : ℕ) :
    Nonempty (CWComplex (univ : Set
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))) := by
  letI := sphereCWComplex (ι := Fin (d + 1)) (n := d) (by simp)
  have h : ∀ n (i : Topology.RelCWComplex.cell
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1) n) x,
      (Topology.RelCWComplex.map n i) x ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1 := by
    intro n i x
    rcases i with ⟨⟨⟨rfl⟩⟩ | ⟨⟨rfl⟩⟩⟩
    · change spherePole (ι := Fin (d + 1)) (n := d) (by simp) ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1
      exact spherePole_mem_sphere (ι := Fin (d + 1)) (n := d) (by simp)
    · change sphereTopCellMap (ι := Fin (n + 1)) (n := n) (by simp) x ∈
        Metric.sphere (0 : EuclideanSpace ℝ (Fin (n + 1))) 1
      exact sphereTopCellMap_mem_sphere (ι := Fin (n + 1)) (n := n) (by simp) x
  exact ⟨cwComplexSubtypeOfMapsTo h⟩

/-- Transport a CW structure across a homeomorphism whose carriers live in different
universes. The cell indices and characteristic maps are the original ones. -/
@[instance_reducible]
noncomputable def transportCWAcrossUniverses {X : Type} {Y : Type u}
    [TopologicalSpace X] [TopologicalSpace Y]
    [CWComplex (univ : Set X)] (h : Y ≃ₜ X) :
    CWComplex (univ : Set Y) where
  cell n := ULift.{u} (Topology.RelCWComplex.cell (univ : Set X) n)
  map n i := (Topology.RelCWComplex.map (C := (univ : Set X)) n i.down).transEquiv
    h.symm.toEquiv
  source_eq n i := Topology.RelCWComplex.source_eq (C := (univ : Set X)) n i.down
  continuousOn n i := h.symm.continuous.comp_continuousOn
    (Topology.RelCWComplex.continuousOn (C := (univ : Set X)) n i.down)
  continuousOn_symm n i := by
    refine (Topology.RelCWComplex.continuousOn_symm (C := (univ : Set X)) n i.down).comp
      h.continuous.continuousOn ?_
    intro y hy
    simpa using hy
  pairwiseDisjoint' := by
    intro a _ b _ hab
    have hab' : (⟨a.1, a.2.down⟩ : Σ n, Topology.RelCWComplex.cell (univ : Set X) n) ≠
        ⟨b.1, b.2.down⟩ := by
      intro he
      apply hab
      rcases a with ⟨na, ia⟩
      rcases b with ⟨nb, ib⟩
      obtain ⟨hn, hv⟩ := Sigma.mk.inj_iff.mp he
      change na = nb at hn
      cases hn
      change ia.down ≍ ib.down at hv
      exact congrArg (Sigma.mk na) (ULift.ext (eq_of_heq hv))
    have this := Topology.RelCWComplex.pairwiseDisjoint (C := (univ : Set X))
      (mem_univ (⟨a.1, a.2.down⟩ : Σ n, Topology.RelCWComplex.cell (univ : Set X) n))
      (mem_univ (⟨b.1, b.2.down⟩ : Σ n, Topology.RelCWComplex.cell (univ : Set X) n)) hab'
    simp only [Function.onFun, PartialEquiv.coe_transEquiv, image_comp] at this ⊢
    exact (disjoint_image_iff h.symm.injective).2 this
  mapsTo' n i := by
    classical
    obtain ⟨I, hI⟩ := Topology.CWComplex.mapsTo (C := (univ : Set X)) n i.down
    refine ⟨fun m => (I m).image ULift.up, fun x hx => ?_⟩
    have this := hI hx
    simp only [mem_iUnion] at this ⊢
    obtain ⟨m, hm, j, hj, p, hp, he⟩ := this
    refine ⟨m, hm, ULift.up j, Finset.mem_image.mpr ⟨j, hj, rfl⟩, p, hp, ?_⟩
    simp only [PartialEquiv.coe_transEquiv, Function.comp_apply]
    rw [he]
  closed' A _ hA := by
    have hA' : IsClosed (h.symm ⁻¹' A) := by
      refine Topology.RelCWComplex.closed' (C := (univ : Set X)) _ (subset_univ _)
        ⟨fun n j => ?_, by simp⟩
      have this := (hA n (ULift.up j)).preimage h.symm.continuous
      convert this using 1
      simp only [PartialEquiv.coe_transEquiv, image_comp, preimage_inter]
      rw [show ⇑h.symm.toEquiv = ⇑h.symm from rfl, h.symm.preimage_image]
    simpa using hA'.preimage h.symm.symm.continuous
  union' := by
    have this := Topology.RelCWComplex.union' (C := (univ : Set X))
    rw [empty_union] at this
    simp only [PartialEquiv.coe_transEquiv, image_comp]
    have hu :
        (⋃ n, ⋃ j : ULift.{u} (Topology.RelCWComplex.cell (univ : Set X) n),
          ⇑h.symm.toEquiv ''
            ↑(Topology.RelCWComplex.map (C := (univ : Set X)) n j.down) ''
              Metric.closedBall 0 1) =
        (⋃ n, ⋃ j : Topology.RelCWComplex.cell (univ : Set X) n,
          ⇑h.symm.toEquiv ''
            ↑(Topology.RelCWComplex.map (C := (univ : Set X)) n j) ''
              Metric.closedBall 0 1) := by
      ext z
      simp only [mem_iUnion]
      constructor
      · rintro ⟨n, j, hj⟩
        exact ⟨n, j.down, hj⟩
      · rintro ⟨n, j, hj⟩
        exact ⟨n, ULift.up j, hj⟩
    rw [hu]
    rw [← image_iUnion₂, this, image_univ, h.symm.toEquiv.range_eq_univ]

theorem ulift_cw (X : Type) [TopologicalSpace X]
    [CWComplex (univ : Set X)] :
    Nonempty (CWComplex (univ : Set (ULift.{u} X))) :=
  ⟨transportCWAcrossUniverses (Homeomorph.ulift : ULift.{u} X ≃ₜ X)⟩

/-- The retained arbitrary-universe Euclidean sphere carrier has an actual
whole-space CW structure, transported from the supplied two-cell sphere data. -/
theorem euclideanSphere_cw (d : ℕ) :
    Nonempty (CWComplex (univ : Set (TopCat.sphere.{u} d))) := by
  obtain ⟨hc⟩ := euclideanSphereSubtype_cw d
  letI : CWComplex (univ : Set
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)) := hc
  exact ulift_cw (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1)

/-- Strict functoriality of precomposition on the imported compact-test mapping spaces. -/
theorem precomp_comp {A B C : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace C] {a₀ : A} {b₀ : B} {c₀ : C}
    {Z : Type v} [TopologicalSpace Z]
    (f : C(A, B)) (hf : f a₀ = b₀) (g : C(B, C)) (hg : g b₀ = c₀) (z₀ : Z) :
    (CompactTest.precompStar.{u} f hf z₀).comp
      (CompactTest.precompStar.{u} g hg z₀) =
      CompactTest.precompStar.{u} (g.comp f)
        (by rw [ContinuousMap.comp_apply, hf, hg]) z₀ := by
  ext φ : 1
  exact CompactTest.mapStar_ext fun a => rfl

theorem precomp_id {A : Type u} [TopologicalSpace A] (a₀ : A)
    {Z : Type v} [TopologicalSpace Z] (z₀ : Z) :
    CompactTest.precompStar.{u} (ContinuousMap.id A) (a₀ := a₀) (b₀ := a₀) rfl z₀ =
      ContinuousMap.id (CompactTest.MapStar.{u} a₀ z₀) := by
  ext φ : 1
  exact CompactTest.mapStar_ext fun a => rfl

/-- A specified based homotopy equivalence acts on the actual compact-test based mapping
spaces by precomposition. Its inverse and both homotopies are induced by the specified ones. -/
def precompBasedEquiv {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    {a₀ : A} {b₀ : B} (e : Telescope.BasedHomotopyEquiv A B a₀ b₀)
    {Z : Type v} [TopologicalSpace Z] (z₀ : Z) :
    ContinuousMap.HomotopyEquiv
      (CompactTest.MapStar.{u} b₀ z₀) (CompactTest.MapStar.{u} a₀ z₀) where
  toFun := CompactTest.precompStar.{u} e.toFun e.map_base z₀
  invFun := CompactTest.precompStar.{u} e.invFun e.inv_map_base z₀
  left_inv := by
    rw [← precomp_id b₀ z₀]
    rw [precomp_comp]
    exact SphereDegreeGen.precompStar_homotopic
      (by rw [ContinuousMap.comp_apply, e.inv_map_base, e.map_base]; rfl)
      rfl e.right z₀
  right_inv := by
    rw [← precomp_id a₀ z₀]
    rw [precomp_comp]
    exact SphereDegreeGen.precompStar_homotopic
      (by rw [ContinuousMap.comp_apply, e.map_base, e.inv_map_base]; rfl)
      rfl e.left z₀

/-- The specified CW model of the strict localized sphere has local positive integral
homology. This uses the completed integral criterion on the strict localization and
transports its conclusion along the specified model equivalence. -/
theorem model_positive_integral_local (S : Submonoid ℤ) (d : ℕ) (hd : 2 ≤ d)
    (a : TopCat.sphere.{u} d) (B : PSpace.{u}) [T2Space B.X]
    [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (n : ℕ) :
    LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology B.X (n + 1)) := by
  let A := TransportedSphereUnitHomology.pointedSphere d a
  letI : SimplyConnectedSpace A.carrier :=
    TransportedSphereUnitHomology.sphere_simplyConnected d hd
  letI : SimplyConnectedSpace (SphereDegree.LS S A) :=
    StrictLocalization.simplyConnectedSpace_LS S A
  have hBcw : Telescope.HasPointedCWType B.X B.pt :=
    CWCat.hasPointedCWType_of_cw inferInstance B.pt
  have hLcw : Telescope.HasPointedCWType (SphereDegree.LS S A)
      (SphereDegree.lsBase S A) :=
    hBcw.of_basedHomotopyEquiv e
  have hL := StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.reverse
    S (SphereDegree.LS S A) (SphereDegree.lsBase S A) hLcw
    (StrictLocalization.isSLocalHigh_LS S A) n
  exact StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.ForwardProof.local_homology_of_homotopyEquiv S
      (TransportedSphereUnitHomology.modelEquiv S A e).symm (n + 1) hL

/-- Every actual positive flat quotient has pointed CW type at its quotient basepoint. -/
theorem flatPower_pointedCWType (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] (n : ℕ) :
    Telescope.HasPointedCWType (Q P (n + 1)) (base P (n + 1)) := by
  obtain ⟨ht, ⟨hc⟩⟩ := positive_t2_cw P n
  letI : T2Space (Q P (n + 1)) := ht
  letI : CWComplex (univ : Set (Q P (n + 1))) := hc
  exact CWCat.hasPointedCWType_of_cw inferInstance (base P (n + 1))

/-- The actual quotient basepoint remains a closed HEP point at every positive rank. -/
theorem flatPower_pointHEP (P : PSpace.{u}) [T2Space P.X]
    [CWComplex (univ : Set P.X)] (n : ℕ) :
    StableAdams.ArithmeticFractureSquare.NDR.IsClosedHEP.{u}
      ({base P (n + 1)} : Set (Q P (n + 1))) := by
  obtain ⟨ht, ⟨hc⟩⟩ := positive_t2_cw P n
  letI : T2Space (Q P (n + 1)) := ht
  letI : CWComplex (univ : Set (Q P (n + 1))) := hc
  exact CWCat.isClosedHEP_singleton_univ (base P (n + 1))

/-- A connected space acyclic in positive degrees over a ring has an all-degree
homology equivalence to a point over that same ring. -/
theorem homology_to_point_isIso {K : Type u} [CommRing K]
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    (hX : ∀ n : ℕ, CategoryTheory.Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K)
        (n + 1)).obj (ModuleCat.of K K)).obj (TopCat.of X)))
    (n : ℕ) :
    CategoryTheory.IsIso
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K)
        n).obj (ModuleCat.of K K)).map
        (TopCat.ofHom (ContinuousMap.const X PUnit.unit))) := by
  cases n with
  | zero =>
      exact SmashHomologyCompleteComparison.isIso_homologyMap_zero
        (ModuleCat.of K K) _
  | succ n =>
      exact (hX n).isIso
        (AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
          (ModuleCat.{u} K) (n + 1)
          (ModuleCat.of K K) (TopCat.of PUnit.{u + 1}) (by omega)) _

/-- The binary smash of two one-point spaces has a unique point. -/
theorem pointSmash_subsingleton :
    Subsingleton (TopSmash (PUnit.unit : PUnit.{u + 1}) PUnit.unit) := by
  constructor
  intro x y
  obtain ⟨a, rfl⟩ := Quot.mk_surjective x
  obtain ⟨b, rfl⟩ := Quot.mk_surjective y
  have hab : a = b := by
    rcases a with ⟨a₁, a₂⟩
    rcases b with ⟨b₁, b₂⟩
    cases a₁
    cases a₂
    cases b₁
    cases b₂
    rfl
  exact congrArg (Quot.mk (topWedgeRel (PUnit.unit : PUnit.{u + 1}) PUnit.unit))
    hab

theorem pointSmash_positive_homology_zero {K : Type u} [CommRing K]
    (n : ℕ) : CategoryTheory.Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K)
        (n + 1)).obj (ModuleCat.of K K)).obj
          (TopCat.of (TopSmash (PUnit.unit : PUnit.{u + 1}) PUnit.unit))) := by
  letI : Subsingleton (TopSmash (PUnit.unit : PUnit.{u + 1}) PUnit.unit) :=
    pointSmash_subsingleton
  letI : TotallyDisconnectedSpace
      (TopSmash (PUnit.unit : PUnit.{u + 1}) PUnit.unit) :=
    totallyDisconnectedSpace_iff_connectedComponent_subsingleton.mpr
      (fun _ _ _ _ _ => Subsingleton.elim _ _)
  exact AlgebraicTopology.isZero_singularHomologyFunctor_of_totallyDisconnectedSpace
    (ModuleCat.{u} K) (n + 1) (ModuleCat.of K K)
    (TopCat.of (TopSmash (PUnit.unit : PUnit.{u + 1}) PUnit.unit)) (by omega)

theorem point_homology_free {K : Type u} [CommRing K] (n : ℕ) :
    Module.Free K (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K))
      (TopCat.of PUnit.{u + 1}) n) := by
  infer_instance

/-- All-degree freeness over the coefficient ring for a connected positive-acyclic
space. The degree-zero case uses the actual map to a point. -/
theorem homology_free_of_acyclic {K : Type u} [CommRing K]
    (X : Type u) [TopologicalSpace X] [PathConnectedSpace X]
    (hX : ∀ n : ℕ, Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K)
        (n + 1)).obj (ModuleCat.of K K)).obj (TopCat.of X)))
    (n : ℕ) : Module.Free K
      (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of X) n) := by
  let f : TopCat.of X ⟶ TopCat.of PUnit.{u + 1} :=
    TopCat.ofHom (ContinuousMap.const X PUnit.unit)
  have hf : IsIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) f n) :=
    homology_to_point_isIso X hX n
  exact Module.Free.of_equiv' (point_homology_free n)
    ((asIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) f n)).symm.toLinearEquiv)

/-- Positive coefficient-ring acyclicity is preserved by the actual binary smash
of simply connected Hausdorff CW spaces. -/
theorem smash_positive_acyclic {K : Type u} [CommRing K]
    (A B : PSpace.{u}) [T2Space A.X] [CWComplex (univ : Set A.X)]
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    [SimplyConnectedSpace A.X] [SimplyConnectedSpace B.X]
    (hA : ∀ n : ℕ, Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K)
        (n + 1)).obj (ModuleCat.of K K)).obj (TopCat.of A.X)))
    (hB : ∀ n : ℕ, Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K)
        (n + 1)).obj (ModuleCat.of K K)).obj (TopCat.of B.X)))
    (n : ℕ) : Limits.IsZero
      (((AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K)
        (n + 1)).obj (ModuleCat.of K K)).obj (TopCat.of (TopSmash A.pt B.pt))) := by
  letI : UCompactlyGeneratedSpace.{u} A.X :=
    STree.allCG_of_allCW (.leaf A) (leaf_allCW A)
  letI : UCompactlyGeneratedSpace.{u} B.X :=
    STree.allCG_of_allCW (.leaf B) (leaf_allCW B)
  let U : PSpace.{u} := ⟨PUnit.{u + 1}, PUnit.unit⟩
  let f : C(A.X, U.X) := ContinuousMap.const A.X PUnit.unit
  let g : C(B.X, U.X) := ContinuousMap.const B.X PUnit.unit
  have hf : f A.pt = U.pt := rfl
  have hg : g B.pt = U.pt := rfl
  letI : ∀ j, Module.Free K
      (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of A.X) j) :=
    homology_free_of_acyclic A.X hA
  letI : ∀ j, Module.Free K
      (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K)) (TopCat.of B.X) j) :=
    homology_free_of_acyclic B.X hB
  letI : ∀ j, IsIso
      (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom f) j) :=
    homology_to_point_isIso A.X hA
  letI : ∀ j, IsIso
      (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K)) (TopCat.ofHom g) j) :=
    homology_to_point_isIso B.X hB
  have hIso := SmashHomologyCompleteComparison.isIso_homologyMap_smash_of_free
    (K := K)
    f g hf hg
    (CWCat.isClosedHEP_singleton_univ A.pt)
    (CWCat.isClosedHEP_singleton_univ B.pt)
    (CWCat.isClosedHEP_singleton_univ U.pt)
    (CWCat.isClosedHEP_singleton_univ U.pt) (n + 1)
  exact (pointSmash_positive_homology_zero (K := K) n).of_iso
    (asIso (SmashHomologyInputs.Hmap (𝟙_ (ModuleCat.{u} K))
      (TopCat.ofHom (BinarySmashRelativeHomology.smashMap f g hf hg)) (n + 1)))

/-- Local positive integral homology is closed under the actual binary smash for
simply connected Hausdorff CW factors. -/
theorem smash_positive_integral_local (S : Submonoid ℤ)
    (A B : PSpace.{u}) [T2Space A.X] [CWComplex (univ : Set A.X)]
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    [SimplyConnectedSpace A.X] [SimplyConnectedSpace B.X]
    (hA : ∀ n : ℕ, LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology A.X (n + 1)))
    (hB : ∀ n : ℕ, LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology B.X (n + 1)))
    (n : ℕ) : LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology
        (TopSmash A.pt B.pt) (n + 1)) := by
  letI : UCompactlyGeneratedSpace.{u} A.X :=
    STree.allCG_of_allCW (.leaf A) (leaf_allCW A)
  letI : UCompactlyGeneratedSpace.{u} B.X :=
    STree.allCG_of_allCW (.leaf B) (leaf_allCW B)
  have hsmash : SimplyConnectedSpace (TopSmash A.pt B.pt) :=
    BinarySmashSimplyConnected.smash_simplyConnected A B
      (CWCat.isClosedHEP_singleton_univ A.pt)
      (CWCat.isClosedHEP_singleton_univ B.pt)
  letI : SimplyConnectedSpace (TopSmash A.pt B.pt) := hsmash
  by_cases hz : (0 : ℤ) ∈ S
  · have hAz : ∀ j : ℕ, Limits.IsZero
        (((AlgebraicTopology.singularHomologyFunctor
          (ModuleCat.{u} (ULift.{u} ℤ)) (j + 1)).obj
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of A.X)) := by
      intro j
      apply ModuleCat.isZero_iff_subsingleton.mpr
      constructor
      intro x y
      apply ((hA j) 0 hz).1
      simp
    have hBz : ∀ j : ℕ, Limits.IsZero
        (((AlgebraicTopology.singularHomologyFunctor
          (ModuleCat.{u} (ULift.{u} ℤ)) (j + 1)).obj
          (ModuleCat.of (ULift.{u} ℤ) (ULift.{u} ℤ))).obj (TopCat.of B.X)) := by
      intro j
      apply ModuleCat.isZero_iff_subsingleton.mpr
      constructor
      intro x y
      apply ((hB j) 0 hz).1
      simp
    have hZ := smash_positive_acyclic (K := ULift.{u} ℤ) A B hAz hBz n
    haveI : Subsingleton
        (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology
          (TopSmash A.pt B.pt) (n + 1)) :=
      ModuleCat.subsingleton_of_isZero hZ
    intro s hs
    exact ⟨fun _ _ _ => Subsingleton.elim _ _,
      fun y => ⟨0, Subsingleton.elim _ _⟩⟩
  · apply (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.ForwardProof.local_integral_iff_quotientRing_acyclic S hz
        (TopCat.of (TopSmash A.pt B.pt))).2
    intro s hs j
    let R := ULift.{u} ℤ
    let I : Ideal R := Ideal.span {(s : R)}
    let K := R ⧸ I
    have hAq := (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.ForwardProof.local_integral_iff_quotientRing_acyclic S hz (TopCat.of A.X)).1 hA s hs
    have hBq := (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.ForwardProof.local_integral_iff_quotientRing_acyclic S hz (TopCat.of B.X)).1 hB s hs
    exact smash_positive_acyclic (K := K) A B hAq hBq j

/-- Positive integral-homology locality propagates to every actual positive flat
smash power, using the ordered block homeomorphism at each step. -/
theorem flatPower_positive_integral_local (S : Submonoid ℤ)
    (P : PSpace.{u}) [T2Space P.X] [CWComplex (univ : Set P.X)]
    [SimplyConnectedSpace P.X]
    (hP : ∀ j : ℕ, LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology P.X (j + 1))) :
    ∀ n j : ℕ, LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology
        (Q P (n + 1)) (j + 1)) := by
  intro n
  induction n with
  | zero =>
      intro j
      exact StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.ForwardProof.local_homology_of_homotopyEquiv
        S (positiveHomeo P 0).toHomotopyEquiv.symm (j + 1) (hP j)
  | succ n ih =>
      intro j
      obtain ⟨ht, ⟨hc⟩⟩ := positive_t2_cw P n
      letI : T2Space (Q P (n + 1)) := ht
      letI : CWComplex (univ : Set (Q P (n + 1))) := hc
      obtain ⟨ht₁, ⟨hc₁⟩⟩ := positive_t2_cw P 0
      letI : T2Space (Q P (0 + 1)) := ht₁
      letI : CWComplex (univ : Set (Q P (0 + 1))) := hc₁
      let A : PSpace.{u} := ⟨Q P (n + 1), base P (n + 1)⟩
      let B : PSpace.{u} := ⟨Q P (0 + 1), base P (0 + 1)⟩
      haveI : SimplyConnectedSpace A.X := flatPower_simplyConnected P n
      haveI : SimplyConnectedSpace B.X := flatPower_simplyConnected P 0
      have hS : ∀ k : ℕ, LocalizationCalculus.IsLocal S
          (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology
            (TopSmash (positiveBase P n) (positiveBase P 0)) (k + 1)) := by
        intro k
        exact smash_positive_integral_local S A B ih (fun t =>
          StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.ForwardProof.local_homology_of_homotopyEquiv
            S (positiveHomeo P 0).toHomotopyEquiv.symm (t + 1) (hP t)) k
      have hQ := StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.ForwardProof.local_homology_of_homotopyEquiv
        S (blockHomeo P n 0).toHomotopyEquiv.symm (j + 1) (hS j)
      simpa [Nat.add_assoc] using hQ

/-- Every positive actual flat power of the specified localized sphere model has
local positive integral homology, without a finite-cell assumption. -/
theorem modelPower_positive_integral_local (S : Submonoid ℤ) (d : ℕ)
    (hd : 2 ≤ d) (a : TopCat.sphere.{u} d) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (n j : ℕ) : LocalizationCalculus.IsLocal S
      (StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.IntegralHomology
        (Q B (n + 1)) (j + 1)) := by
  letI : SimplyConnectedSpace
      (TransportedSphereUnitHomology.pointedSphere d a).carrier :=
    TransportedSphereUnitHomology.sphere_simplyConnected d hd
  letI : SimplyConnectedSpace B.X :=
    TransportedSphereUnitHomology.model_simplyConnected S
      (TransportedSphereUnitHomology.pointedSphere d a) e
  exact flatPower_positive_integral_local S B
    (model_positive_integral_local S d hd a B e) n j

/-- The higher homotopy groups of every actual positive model power are local;
this is a direct application of the completed integral criterion to the proved
positive integral-homology locality. -/
theorem modelPower_localHigh (S : Submonoid ℤ) (d : ℕ)
    (hd : 2 ≤ d) (a : TopCat.sphere.{u} d) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (n : ℕ) : SphereDegree.IsSLocalHigh S (base B (n + 1)) := by
  letI : SimplyConnectedSpace (Q B (n + 1)) :=
    modelPower_simplyConnected S d hd a B e n
  exact StableAdams.ArithmeticFractureSquare.IntegralLocalHomologyAssignment.forward
    S (Q B (n + 1)) (base B (n + 1))
      (flatPower_pointedCWType B n)
      (modelPower_positive_integral_local S d hd a B e n)

/-- The one-coordinate flat quotient is homeomorphic to its compactly generated
leaf, including for the retained Euclidean sphere subtype. -/
def singleMapCG (P : PSpace.{u}) [UCompactlyGeneratedSpace.{u} P.X] :
    C(Q P 1, P.X) :=
  ⟨positiveHomeoCG P 0, (positiveHomeoCG P 0).continuous⟩

/-- The literal one-coordinate flat power of the original unit is an all-degree
localized-integer homology equivalence. -/
theorem originalUnitPower_one_isIso (S : Submonoid ℤ) (d : ℕ)
    (a : TopCat.sphere.{u} d) (B : PSpace.{u}) [T2Space B.X]
    [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (n : ℕ) : IsIso
      (((AlgebraicTopology.singularHomologyFunctor
        (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))) n).obj
        (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))).map
        (TopCat.ofHom (originalUnitPower S d a e 0))) := by
  let A := sourcePSpace (TransportedSphereUnitHomology.pointedSphere d a)
  letI : UCompactlyGeneratedSpace.{u} A.X := by
    change UCompactlyGeneratedSpace.{u} (TopCat.sphere.{u} d)
    exact euclideanSphere_cg d
  letI : UCompactlyGeneratedSpace.{u} B.X :=
    STree.allCG_of_allCW (.leaf B) (leaf_allCW B)
  let f := transportedUnit S (TransportedSphereUnitHomology.pointedSphere d a) e
  let F := (AlgebraicTopology.singularHomologyFunctor
    (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))) n).obj
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))
  let hAiso : TopCat.of (Q A 1) ≅ TopCat.of A.X :=
    TopCat.isoOfHomeo (positiveHomeoCG A 0)
  let hBiso : TopCat.of (Q B 1) ≅ TopCat.of B.X :=
    TopCat.isoOfHomeo (positiveHomeoCG B 0)
  haveI : IsIso (TopCat.ofHom (singleMapCG A)) := by
    change IsIso hAiso.hom
    infer_instance
  haveI : IsIso (TopCat.ofHom (singleMapCG B)) := by
    change IsIso hBiso.hom
    infer_instance
  haveI : IsIso (F.map (TopCat.ofHom f)) :=
    TransportedSphereUnitHomology.transportedUnit_isIso S
      (TransportedSphereUnitHomology.pointedSphere d a) e n
  haveI : IsIso (F.map (TopCat.ofHom (singleMapCG A))) := inferInstance
  haveI : IsIso (F.map (TopCat.ofHom (singleMapCG B))) := inferInstance
  have hEq : TopCat.ofHom (originalUnitPower S d a e 0) ≫
      TopCat.ofHom (singleMapCG B) =
      TopCat.ofHom (singleMapCG A) ≫ TopCat.ofHom f := by
    change TopCat.ofHom ((singleMapCG B).comp (originalUnitPower S d a e 0)) =
      TopCat.ofHom (f.comp (singleMapCG A))
    have hNat : (singleMapCG B).comp (originalUnitPower S d a e 0) =
        f.comp (singleMapCG A) := by
      apply ContinuousMap.ext
      intro z
      obtain ⟨v, rfl⟩ := Quot.mk_surjective z
      change (Fin 1 → A.X) at v
      rfl
    exact congrArg TopCat.ofHom hNat
  haveI : IsIso (F.map (TopCat.ofHom (originalUnitPower S d a e 0)) ≫
      F.map (TopCat.ofHom (singleMapCG B))) := by
    rw [← F.map_comp, hEq, F.map_comp]
    exact IsIso.comp_isIso'
      (inferInstanceAs (IsIso (F.map (TopCat.ofHom (singleMapCG A)))))
      (inferInstanceAs (IsIso (F.map (TopCat.ofHom f))))
  exact IsIso.of_isIso_comp_right
    (F.map (TopCat.ofHom (originalUnitPower S d a e 0)))
    (F.map (TopCat.ofHom (singleMapCG B)))

/-- The actual flat quotient agrees with the ordinary finite smash quotient when
its product is already compactly generated.  Both maps preserve tuple order. -/
def flatFinSmashHomeo (P : PSpace.{u}) (r : ℕ)
    [UCompactlyGeneratedSpace.{u} (Fin r → P.X)] :
    Q P r ≃ₜ StableAdams.AlgebraicPermutativeCategories.FinSmash (fun _ : Fin r => P.X) (fun _ => P.pt) where
  toFun := Quot.lift (fun x : KSpace (Fin r → P.X) =>
      (Quotient.mk _ ((kSpaceSelfHomeo (Fin r → P.X)) x) :
        StableAdams.AlgebraicPermutativeCategories.FinSmash (fun _ : Fin r => P.X) (fun _ => P.pt))) (by
    intro x y h
    apply Quotient.sound
    exact Or.inr h)
  invFun := Quotient.lift (fun x : Fin r → P.X =>
      Flat.mk ((kSpaceSelfHomeo (Fin r → P.X)).symm x)) (by
    intro x y h
    rcases h with rfl | ⟨hx, hy⟩
    · rfl
    · exact Quot.sound ⟨hx, hy⟩)
  left_inv := by
    intro x
    induction x using Quot.ind with
    | mk x => exact congrArg Flat.mk ((kSpaceSelfHomeo (Fin r → P.X)).symm_apply_apply x)
  right_inv := by
    intro x
    induction x using Quotient.ind with
    | _ x => exact congrArg (Quotient.mk _) ((kSpaceSelfHomeo (Fin r → P.X)).apply_symm_apply x)
  continuous_toFun := by
    apply continuous_quot_lift
    exact continuous_quotient_mk'.comp (kSpaceSelfHomeo (Fin r → P.X)).continuous
  continuous_invFun := by
    apply continuous_quot_lift
    exact Flat.continuous_mk.comp (kSpaceSelfHomeo (Fin r → P.X)).symm.continuous

theorem flatFinSmashHomeo_mk (P : PSpace.{u}) (r : ℕ)
    [UCompactlyGeneratedSpace.{u} (Fin r → P.X)] (x : Fin r → P.X) :
    flatFinSmashHomeo P r (Flat.mk x) =
      (Quotient.mk _ x : StableAdams.AlgebraicPermutativeCategories.FinSmash
        (fun _ : Fin r => P.X) (fun _ => P.pt)) := rfl

/-- A reflection sends any specified Euclidean sphere basepoint to the canonical
last pole while preserving the actual sphere topology. -/
def spherePointToPole (d : ℕ) (a : TopCat.sphere.{u} d) :
    TopCat.sphere.{u} d ≃ₜ TopCat.sphere.{u} d := by
  let E := EuclideanSpace ℝ (Fin (d + 1))
  let v : E := a.down.1
  let w : E := (StableAdams.AlgebraicPermutativeCategories.spherePole d).1
  let e : E ≃ₗᵢ[ℝ] E := (ℝ ∙ (v - w))ᗮ.reflection
  have hv : ‖v‖ = 1 := by simpa [v] using a.down.2
  have hw : ‖w‖ = 1 := by simpa [w] using (StableAdams.AlgebraicPermutativeCategories.spherePole d).2
  have he : e v = w := Submodule.reflection_sub (by rw [hv, hw])
  have hs : (Metric.sphere (0 : E) 1) =
      e.toHomeomorph ⁻¹' (Metric.sphere (0 : E) 1) := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_sphere, dist_zero_right]
    change ‖x‖ = 1 ↔ ‖e x‖ = 1
    rw [e.norm_map]
  let h : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 :=
    Homeomorph.sets e.toHomeomorph hs
  exact Homeomorph.ulift.trans (h.trans Homeomorph.ulift.symm)

theorem spherePointToPole_base (d : ℕ) (a : TopCat.sphere.{u} d) :
    spherePointToPole d a a = ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole d) := by
  apply ULift.ext
  apply Subtype.ext
  change ((ℝ ∙ ((a.down : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).1 -
      (StableAdams.AlgebraicPermutativeCategories.spherePole d).1))ᗮ.reflection)
        (a.down : Metric.sphere
          (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).1 =
      (StableAdams.AlgebraicPermutativeCategories.spherePole d).1
  apply Submodule.reflection_sub
  have ha : ‖(a.down : Metric.sphere
      (0 : EuclideanSpace ℝ (Fin (d + 1))) 1).1‖ = 1 := by
    simpa using a.down.2
  have hp : ‖(StableAdams.AlgebraicPermutativeCategories.spherePole d).1‖ = 1 := by
    simpa using (StableAdams.AlgebraicPermutativeCategories.spherePole d).2
  exact ha.trans hp.symm

/-- Reflection in the hyperplane perpendicular to the first Euclidean basis
vector. Its reflecting hyperplane contains the chosen last pole of `S²`. -/
def poleFixedReflectionLinear :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) :=
  (ℝ ∙ (EuclideanSpace.basisFun (Fin 3) ℝ 0))ᗮ.reflection

theorem poleFixedReflectionLinear_pole :
    poleFixedReflectionLinear (StableAdams.AlgebraicPermutativeCategories.spherePole 2).1 =
      (StableAdams.AlgebraicPermutativeCategories.spherePole 2).1 := by
  apply Submodule.reflection_mem_subspace_eq_self
  rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
  rw [EuclideanSpace.basisFun_inner]
  change (StableAdams.AlgebraicPermutativeCategories.appendCoord (0 : EuclideanSpace ℝ (Fin 2)) 1)
    (Fin.castSucc (0 : Fin 2)) = 0
  rw [StableAdams.AlgebraicPermutativeCategories.appendCoord_castSucc]
  rfl

/-- An orientation-preserving linear point mover for the retained two-sphere.
At the pole it is the identity; elsewhere it composes two reflections. -/
def spherePointToPolePositiveLinear (a : TopCat.sphere.{u} 2) :
    EuclideanSpace ℝ (Fin 3) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin 3) := by
  classical
  exact if a = ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2) then
    LinearIsometryEquiv.refl ℝ _
  else
    ((ℝ ∙ (a.down.1 - (StableAdams.AlgebraicPermutativeCategories.spherePole 2).1))ᗮ.reflection).trans
      poleFixedReflectionLinear

theorem spherePointToPolePositiveLinear_base (a : TopCat.sphere.{u} 2) :
    spherePointToPolePositiveLinear a a.down.1 =
      (StableAdams.AlgebraicPermutativeCategories.spherePole 2).1 := by
  classical
  change (if a = ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2) then
      LinearIsometryEquiv.refl ℝ (EuclideanSpace ℝ (Fin 3))
    else ((ℝ ∙ (a.down.1 - (StableAdams.AlgebraicPermutativeCategories.spherePole 2).1))ᗮ.reflection).trans
      poleFixedReflectionLinear) a.down.1 = _
  split_ifs with ha
  · subst a
    rfl
  · change poleFixedReflectionLinear
        (((ℝ ∙ (a.down.1 - (StableAdams.AlgebraicPermutativeCategories.spherePole 2).1))ᗮ.reflection)
          a.down.1) = _
    have hv : ‖a.down.1‖ = 1 := by simpa using a.down.2
    have hw : ‖(StableAdams.AlgebraicPermutativeCategories.spherePole 2).1‖ = 1 := by
      simpa using (StableAdams.AlgebraicPermutativeCategories.spherePole 2).2
    rw [Submodule.reflection_sub (hv.trans hw.symm),
      poleFixedReflectionLinear_pole]

private abbrev NonzeroSphereNormal :=
  {v : EuclideanSpace ℝ (Fin 3) // v ≠ 0}

/-- The sphere restriction of the orientation-preserving point mover. -/
def spherePointToPolePositive (a : TopCat.sphere.{u} 2) :
    TopCat.sphere.{u} 2 ≃ₜ TopCat.sphere.{u} 2 := by
  let E := EuclideanSpace ℝ (Fin 3)
  let e := spherePointToPolePositiveLinear a
  have hs : (Metric.sphere (0 : E) 1) =
      e.toHomeomorph ⁻¹' (Metric.sphere (0 : E) 1) := by
    ext x
    simp only [Set.mem_preimage, Metric.mem_sphere, dist_zero_right]
    change ‖x‖ = 1 ↔ ‖e x‖ = 1
    rw [e.norm_map]
  let h : Metric.sphere (0 : E) 1 ≃ₜ Metric.sphere (0 : E) 1 :=
    Homeomorph.sets e.toHomeomorph hs
  exact Homeomorph.ulift.trans (h.trans Homeomorph.ulift.symm)

theorem spherePointToPolePositive_base (a : TopCat.sphere.{u} 2) :
    spherePointToPolePositive a a =
      ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2) := by
  apply ULift.ext
  apply Subtype.ext
  change spherePointToPolePositiveLinear a a.down.1 =
    (StableAdams.AlgebraicPermutativeCategories.spherePole 2).1
  exact spherePointToPolePositiveLinear_base a

theorem spherePointToPolePositive_pole (x : TopCat.sphere.{u} 2) :
    spherePointToPolePositive (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)) x = x := by
  classical
  apply ULift.ext
  apply Subtype.ext
  change spherePointToPolePositiveLinear
    (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)) x.down.1 = x.down.1
  simp only [spherePointToPolePositiveLinear]
  split_ifs with h
  · rfl
  · exact (h rfl).elim

/-- Coordinatewise pointed homeomorphisms descend to homeomorphisms of the
ordinary finite smash quotient. -/
def finSmashMapHomeo {ι : Type} {X : ι → Type u} {Y : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i)
    (h : ∀ i, X i ≃ₜ Y i) (hh : ∀ i, h i (x₀ i) = y₀ i) :
    StableAdams.AlgebraicPermutativeCategories.FinSmash X x₀ ≃ₜ StableAdams.AlgebraicPermutativeCategories.FinSmash Y y₀ :=
  Homeomorph.Quotient.congr (Homeomorph.piCongrRight h) (by
    intro x y
    change (x = y ∨ ((∃ i, x i = x₀ i) ∧ ∃ i, y i = x₀ i)) ↔
      ((fun i => h i (x i)) = (fun i => h i (y i)) ∨
        ((∃ i, h i (x i) = y₀ i) ∧ ∃ i, h i (y i) = y₀ i))
    constructor
    · rintro (rfl | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      · exact Or.inl rfl
      · exact Or.inr ⟨⟨i, hi ▸ hh i⟩, ⟨j, hj ▸ hh j⟩⟩
    · rintro (he | ⟨⟨i, hi⟩, ⟨j, hj⟩⟩)
      · left
        funext i
        exact (h i).injective (congrFun he i)
      · right
        exact ⟨⟨i, (h i).injective (hi.trans (hh i).symm)⟩,
          ⟨j, (h j).injective (hj.trans (hh j).symm)⟩⟩)

theorem finSmashMapHomeo_mk {ι : Type} {X : ι → Type u} {Y : ι → Type v}
    [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
    (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i)
    (h : ∀ i, X i ≃ₜ Y i) (hh : ∀ i, h i (x₀ i) = y₀ i)
    (x : ∀ i, X i) :
    finSmashMapHomeo x₀ y₀ h hh (Quotient.mk _ x) =
      (Quotient.mk _ (fun i => h i (x i)) : StableAdams.AlgebraicPermutativeCategories.FinSmash Y y₀) := rfl

private def sphereTwoBlockIndex (n : ℕ) :
    (Σ _ : Fin (n + 1), Fin 2) ≃ Fin ((2 * n + 1) + 1) :=
  finSigmaFinEquiv.trans (finCongr (by simp; omega))

private theorem sphereTwoBlockData (n : ℕ) :
    ∃ h : StableAdams.AlgebraicPermutativeCategories.FinSmash
        (fun _ : Fin (n + 1) => StableAdams.AlgebraicPermutativeCategories.Sph 2)
        (fun _ => StableAdams.AlgebraicPermutativeCategories.spherePole 2) ≃ₜ
          StableAdams.AlgebraicPermutativeCategories.Sph ((2 * n + 1) + 1),
      h (Quotient.mk _ fun _ : Fin (n + 1) => StableAdams.AlgebraicPermutativeCategories.spherePole 2) =
        StableAdams.AlgebraicPermutativeCategories.spherePole ((2 * n + 1) + 1) ∧
      ∀ y : Fin ((2 * n + 1) + 1) → unitInterval,
        h (Quotient.mk _ fun j : Fin (n + 1) =>
          StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
            (StableAdams.AlgebraicPermutativeCategories.SphereSmash.blk
              (fun _ : Fin (n + 1) => 1) (sphereTwoBlockIndex n) y j)) =
          StableAdams.NorthPoleCubeCollapse.northCubeToSphere ((2 * n + 1) + 1) y :=
  StableAdams.AlgebraicPermutativeCategories.sphere_smash_block (fun _ : Fin (n + 1) => 1)
    (sphereTwoBlockIndex n)

/-- The ordered Euclidean two-sphere smash homeomorphism of `sphere_smash_block`, with its
chosen last-pole point equation retained. -/
def sphereTwoSmashHomeo (n : ℕ) :
    StableAdams.AlgebraicPermutativeCategories.FinSmash (fun _ : Fin (n + 1) => StableAdams.AlgebraicPermutativeCategories.Sph 2)
      (fun _ => StableAdams.AlgebraicPermutativeCategories.spherePole 2) ≃ₜ
        StableAdams.AlgebraicPermutativeCategories.Sph (2 * (n + 1)) :=
  Classical.choose (sphereTwoBlockData n)

theorem sphereTwoSmashHomeo_base (n : ℕ) :
    sphereTwoSmashHomeo n (Quotient.mk _ fun _ : Fin (n + 1) =>
      StableAdams.AlgebraicPermutativeCategories.spherePole 2) =
        StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1)) :=
  (Classical.choose_spec (sphereTwoBlockData n)).1

/-- The chosen ordered homeomorphism sends the tuple of block cube images to
the image of the concatenated cube point. This retains the
coordinate convention of `sphere_smash_block`, which a plain existence statement omits. -/
theorem sphereTwoSmashHomeo_cube (n : ℕ)
    (y : Fin (2 * (n + 1)) → unitInterval) :
    sphereTwoSmashHomeo n (Quotient.mk _ fun j : Fin (n + 1) =>
      StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
        (StableAdams.AlgebraicPermutativeCategories.SphereSmash.blk
          (fun _ : Fin (n + 1) => 1) (sphereTwoBlockIndex n) y j)) =
      StableAdams.NorthPoleCubeCollapse.northCubeToSphere (2 * (n + 1)) y :=
  (Classical.choose_spec (sphereTwoBlockData n)).2 y

/-- Compactness makes each finite product of the actual lifted Euclidean
two-sphere compactly generated in the fixed universe. -/
theorem euclideanSpherePower_two_product_cg (a : TopCat.sphere.{u} 2) (n : ℕ) :
    UCompactlyGeneratedSpace.{u}
      (Fin (n + 1) → (sourcePSpace
        (TransportedSphereUnitHomology.pointedSphere 2 a)).X) := by
  let P := sourcePSpace (TransportedSphereUnitHomology.pointedSphere 2 a)
  letI : T2Space P.X := by
    change T2Space (ULift.{u}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    infer_instance
  letI : CompactSpace P.X := by
    change CompactSpace (ULift.{u}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin 3)) 1))
    infer_instance
  letI : CompactSpace (Fin (n + 1) → P.X) := inferInstance
  letI : T2Space (Fin (n + 1) → P.X) := inferInstance
  apply uCompactlyGeneratedSpace_of_isClosed
  intro s hs
  simpa using hs (CompHaus.of (Fin (n + 1) → P.X))
    (ContinuousMap.id _)

def sphereLeafToPole (a : TopCat.sphere.{u} 2) :
    TopCat.sphere.{u} 2 ≃ₜ StableAdams.AlgebraicPermutativeCategories.Sph 2 :=
  (spherePointToPolePositive a).trans Homeomorph.ulift

theorem sphereLeafToPole_base (a : TopCat.sphere.{u} 2) :
    sphereLeafToPole a a = StableAdams.AlgebraicPermutativeCategories.spherePole 2 := by
  change (spherePointToPolePositive a a).down = _
  rw [spherePointToPolePositive_base]

theorem sphereLeafToPole_pole (x : TopCat.sphere.{u} 2) :
    sphereLeafToPole (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)) x = x.down := by
  change (spherePointToPolePositive
    (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)) x).down = x.down
  rw [spherePointToPolePositive_pole]

theorem sphereLeafToPole_pole_symm (z : StableAdams.AlgebraicPermutativeCategories.Sph 2) :
    (sphereLeafToPole (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2))).symm z =
      ULift.up z := by
  apply (sphereLeafToPole (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2))).injective
  rw [Homeomorph.apply_symm_apply]
  exact (sphereLeafToPole_pole (ULift.up z)).symm

/-- The actual ordered flat power of the retained Euclidean two-sphere is
homeomorphic to the Euclidean sphere of twice the rank. -/
def euclideanSpherePower_two_homeo (a : TopCat.sphere.{u} 2) (n : ℕ) :
    Q (sourcePSpace (TransportedSphereUnitHomology.pointedSphere 2 a)) (n + 1) ≃ₜ
      TopCat.sphere.{u} (2 * (n + 1)) := by
  letI := euclideanSpherePower_two_product_cg a n
  exact (flatFinSmashHomeo
      (sourcePSpace (TransportedSphereUnitHomology.pointedSphere 2 a)) (n + 1)).trans
    ((finSmashMapHomeo (fun _ : Fin (n + 1) => a)
      (fun _ : Fin (n + 1) => StableAdams.AlgebraicPermutativeCategories.spherePole 2)
      (fun _ => sphereLeafToPole a) (fun _ => sphereLeafToPole_base a)).trans
        ((sphereTwoSmashHomeo n).trans Homeomorph.ulift.symm))

/-- The ordered source homeomorphism carries the block cube, after moving
each leaf's chosen basepoint to the pole, to the concatenated cube. -/
theorem euclideanSpherePower_two_homeo_cube
    (a : TopCat.sphere.{u} 2) (n : ℕ)
    (y : Fin (2 * (n + 1)) → unitInterval) :
    euclideanSpherePower_two_homeo a n
      (Flat.mk (fun j : Fin (n + 1) =>
        (sphereLeafToPole a).symm
          (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
            (StableAdams.AlgebraicPermutativeCategories.SphereSmash.blk
              (fun _ : Fin (n + 1) => 1) (sphereTwoBlockIndex n) y j)))) =
      ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere
        (2 * (n + 1)) y) := by
  let P := sourcePSpace (TransportedSphereUnitHomology.pointedSphere 2 a)
  letI := euclideanSpherePower_two_product_cg a n
  change ULift.up ((sphereTwoSmashHomeo n)
    ((finSmashMapHomeo (fun _ : Fin (n + 1) => a)
      (fun _ : Fin (n + 1) => StableAdams.AlgebraicPermutativeCategories.spherePole 2)
      (fun _ => sphereLeafToPole a) (fun _ => sphereLeafToPole_base a))
        ((flatFinSmashHomeo P (n + 1))
          (Flat.mk (fun j : Fin (n + 1) =>
            (sphereLeafToPole a).symm
              (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
                (StableAdams.AlgebraicPermutativeCategories.SphereSmash.blk
                  (fun _ : Fin (n + 1) => 1) (sphereTwoBlockIndex n) y j))))))) = _
  change ULift.up ((sphereTwoSmashHomeo n)
    ((finSmashMapHomeo (fun _ : Fin (n + 1) => a)
      (fun _ : Fin (n + 1) => StableAdams.AlgebraicPermutativeCategories.spherePole 2)
      (fun _ => sphereLeafToPole a) (fun _ => sphereLeafToPole_base a))
        (Quotient.mk _ (fun j : Fin (n + 1) =>
          (sphereLeafToPole a).symm
            (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
              (StableAdams.AlgebraicPermutativeCategories.SphereSmash.blk
                (fun _ : Fin (n + 1) => 1) (sphereTwoBlockIndex n) y j)))))) = _
  rw [finSmashMapHomeo_mk]
  simp only [Homeomorph.apply_symm_apply]
  exact congrArg ULift.up (sphereTwoSmashHomeo_cube n y)

theorem euclideanSpherePower_two_homeo_base
    (a : TopCat.sphere.{u} 2) (n : ℕ) :
    euclideanSpherePower_two_homeo a n
      (base (sourcePSpace (TransportedSphereUnitHomology.pointedSphere 2 a))
        (n + 1)) =
      ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))) := by
  let P := sourcePSpace (TransportedSphereUnitHomology.pointedSphere 2 a)
  letI := euclideanSpherePower_two_product_cg a n
  change ULift.up ((sphereTwoSmashHomeo n)
      ((finSmashMapHomeo (fun _ : Fin (n + 1) => a)
        (fun _ : Fin (n + 1) => StableAdams.AlgebraicPermutativeCategories.spherePole 2)
        (fun _ => sphereLeafToPole a) (fun _ => sphereLeafToPole_base a))
          ((flatFinSmashHomeo P (n + 1)) (Flat.base (fun _ : Fin (n + 1) => P))))) = _
  simp only [Flat.base]
  rw [flatFinSmashHomeo_mk]
  dsimp only [P, sourcePSpace, TransportedSphereUnitHomology.pointedSphere]
  rw [finSmashMapHomeo_mk]
  simp only [sphereLeafToPole_base]
  exact congrArg ULift.up (sphereTwoSmashHomeo_base n)

/-- The homology induction for the literal unit.  Its explicit input is freeness of
the actual source flat powers; the ordered source-sphere calculation will supply it. -/
theorem originalUnitPower_isIso_of_source_free (S : Submonoid ℤ) (d : ℕ)
    (hd : 2 ≤ d) (a : TopCat.sphere.{u} d) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere d a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere d a)))
    (hfree : ∀ n j : ℕ, Module.Free (ULift.{u} (LocalizationCalculus.R S))
      (SmashHomologyInputs.H
        (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))
        (TopCat.of (Q (sourcePSpace
          (TransportedSphereUnitHomology.pointedSphere d a)) (n + 1))) j)) :
    ∀ n j : ℕ, IsIso (SmashHomologyInputs.Hmap
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))
      (TopCat.ofHom (originalUnitPower S d a e n)) j) := by
  let A := sourcePSpace (TransportedSphereUnitHomology.pointedSphere d a)
  obtain ⟨hAcw⟩ := euclideanSphere_cw d
  letI : CWComplex (univ : Set A.X) := hAcw
  letI : T2Space A.X := by
    change T2Space (ULift.{u}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (d + 1))) 1))
    infer_instance
  letI : SimplyConnectedSpace
      (TransportedSphereUnitHomology.pointedSphere d a).carrier :=
    TransportedSphereUnitHomology.sphere_simplyConnected d hd
  letI : SimplyConnectedSpace A.X := by
    change SimplyConnectedSpace
      (TransportedSphereUnitHomology.pointedSphere d a).carrier
    infer_instance
  letI : SimplyConnectedSpace B.X :=
    TransportedSphereUnitHomology.model_simplyConnected S
      (TransportedSphereUnitHomology.pointedSphere d a) e
  let K := ULift.{u} (LocalizationCalculus.R S)
  let R := 𝟙_ (ModuleCat.{u} K)
  let f := transportedUnit S (TransportedSphereUnitHomology.pointedSphere d a) e
  have hf : f A.pt = B.pt :=
    transportedUnit_base S (TransportedSphereUnitHomology.pointedSphere d a) e
  intro n
  induction n with
  | zero =>
      intro j
      exact originalUnitPower_one_isIso S d a B e j
  | succ n ih =>
      intro j
      obtain ⟨htA, ⟨hcA⟩⟩ := positive_t2_cw A n
      obtain ⟨htA₁, ⟨hcA₁⟩⟩ := positive_t2_cw A 0
      obtain ⟨htB, ⟨hcB⟩⟩ := positive_t2_cw B n
      obtain ⟨htB₁, ⟨hcB₁⟩⟩ := positive_t2_cw B 0
      let A₁ : PSpace.{u} := ⟨Q A (n + 1), base A (n + 1)⟩
      let A₂ : PSpace.{u} := ⟨Q A 1, base A 1⟩
      let B₁ : PSpace.{u} := ⟨Q B (n + 1), base B (n + 1)⟩
      let B₂ : PSpace.{u} := ⟨Q B 1, base B 1⟩
      letI : T2Space A₁.X := htA
      letI : CWComplex (univ : Set A₁.X) := hcA
      letI : T2Space A₂.X := htA₁
      letI : CWComplex (univ : Set A₂.X) := hcA₁
      letI : T2Space B₁.X := htB
      letI : CWComplex (univ : Set B₁.X) := hcB
      letI : T2Space B₂.X := htB₁
      letI : CWComplex (univ : Set B₂.X) := hcB₁
      letI : UCompactlyGeneratedSpace.{u} A₁.X :=
        STree.allCG_of_allCW (.leaf A₁) (leaf_allCW A₁)
      letI : UCompactlyGeneratedSpace.{u} A₂.X :=
        STree.allCG_of_allCW (.leaf A₂) (leaf_allCW A₂)
      letI : UCompactlyGeneratedSpace.{u} B₁.X :=
        STree.allCG_of_allCW (.leaf B₁) (leaf_allCW B₁)
      letI : UCompactlyGeneratedSpace.{u} B₂.X :=
        STree.allCG_of_allCW (.leaf B₂) (leaf_allCW B₂)
      letI : SimplyConnectedSpace A₁.X := flatPower_simplyConnected A n
      letI : SimplyConnectedSpace A₂.X := flatPower_simplyConnected A 0
      letI : SimplyConnectedSpace B₁.X := flatPower_simplyConnected B n
      letI : SimplyConnectedSpace B₂.X := flatPower_simplyConnected B 0
      letI : ∀ k, Module.Free K
          (SmashHomologyInputs.H R (TopCat.of A₁.X) k) := hfree n
      letI : ∀ k, Module.Free K
          (SmashHomologyInputs.H R (TopCat.of A₂.X) k) := hfree 0
      letI : ∀ k, IsIso (SmashHomologyInputs.Hmap R
          (TopCat.ofHom (originalUnitPower S d a e n)) k) := ih
      letI : ∀ k, IsIso (SmashHomologyInputs.Hmap R
          (TopCat.ofHom (originalUnitPower S d a e 0)) k) :=
        originalUnitPower_one_isIso S d a B e
      let smashF := BinarySmashRelativeHomology.smashMap
        (A := A₁) (B := A₂) (A' := B₁) (B' := B₂)
        (originalUnitPower S d a e n) (originalUnitPower S d a e 0)
        (power_positiveBase (A := A) (B := B) f hf n)
        (power_positiveBase (A := A) (B := B) f hf 0)
      haveI : IsIso (SmashHomologyInputs.Hmap R (TopCat.ofHom smashF) j) :=
        SmashHomologyCompleteComparison.isIso_homologyMap_smash_of_free
          (K := K) (A := A₁) (B := A₂) (A' := B₁) (B' := B₂)
          (originalUnitPower S d a e n) (originalUnitPower S d a e 0)
          (power_positiveBase (A := A) (B := B) f hf n)
          (power_positiveBase (A := A) (B := B) f hf 0)
          (CWCat.isClosedHEP_singleton_univ A₁.pt)
          (CWCat.isClosedHEP_singleton_univ A₂.pt)
          (CWCat.isClosedHEP_singleton_univ B₁.pt)
          (CWCat.isClosedHEP_singleton_univ B₂.pt) j
      let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) j).obj R
      let hAiso : TopCat.of (Q A ((n + 1) + (0 + 1))) ≅
          TopCat.of (TopSmash (positiveBase A n) (positiveBase A 0)) :=
        TopCat.isoOfHomeo (blockHomeo A n 0)
      let hBiso : TopCat.of (Q B ((n + 1) + (0 + 1))) ≅
          TopCat.of (TopSmash (positiveBase B n) (positiveBase B 0)) :=
        TopCat.isoOfHomeo (blockHomeo B n 0)
      haveI : IsIso (TopCat.ofHom (blockMap A n 0)) := by
        change IsIso hAiso.hom
        infer_instance
      haveI : IsIso (TopCat.ofHom (blockMap B n 0)) := by
        change IsIso hBiso.hom
        infer_instance
      haveI : IsIso (F.map (TopCat.ofHom (blockMap A n 0))) := by
        infer_instance
      haveI : IsIso (F.map (TopCat.ofHom (blockMap B n 0))) := by
        infer_instance
      haveI : IsIso (F.map (TopCat.ofHom smashF)) := by
        exact ‹IsIso (SmashHomologyInputs.Hmap R (TopCat.ofHom smashF) j)›
      have hEq : TopCat.ofHom (originalUnitPower S d a e (n + 1)) ≫
          TopCat.ofHom (blockMap B n 0) =
          TopCat.ofHom (blockMap A n 0) ≫ TopCat.ofHom smashF := by
        exact congrArg TopCat.ofHom
          (power_block_natural (A := A) (B := B) f hf n 0)
      haveI : IsIso (F.map (TopCat.ofHom
          (originalUnitPower S d a e (n + 1))) ≫
          F.map (TopCat.ofHom (blockMap B n 0))) := by
        rw [← F.map_comp]
        rw [hEq]
        have hMap := F.map_comp (TopCat.ofHom (blockMap A n 0))
          (TopCat.ofHom smashF)
        exact hMap.symm ▸
          (IsIso.comp_isIso'
            (inferInstanceAs (IsIso (F.map (TopCat.ofHom (blockMap A n 0)))))
            (inferInstanceAs (IsIso (F.map (TopCat.ofHom smashF)))))
      exact IsIso.of_isIso_comp_right
        (F.map (TopCat.ofHom (originalUnitPower S d a e (n + 1))))
        (F.map (TopCat.ofHom (blockMap B n 0)))

/-- Every actual positive flat source power of the retained two-sphere has
free homology in every degree over any commutative coefficient ring. -/
theorem euclideanSpherePower_two_free (a : TopCat.sphere.{u} 2)
    (K : Type u) [CommRing K] (n j : ℕ) :
    Module.Free K (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K))
      (TopCat.of (Q (sourcePSpace
        (TransportedSphereUnitHomology.pointedSphere 2 a)) (n + 1))) j) := by
  let h := euclideanSpherePower_two_homeo a n
  let hIso : TopCat.sphere.{u} (2 * (n + 1)) ≅
      TopCat.of (Q (sourcePSpace
        (TransportedSphereUnitHomology.pointedSphere 2 a)) (n + 1)) :=
    TopCat.isoOfHomeo h.symm
  haveI : Module.Free K (SmashHomologyInputs.H (𝟙_ (ModuleCat.{u} K))
      (TopCat.sphere.{u} (2 * (n + 1))) j) := inferInstance
  haveI : IsIso (SmashHomologyInputs.Hmap
      (𝟙_ (ModuleCat.{u} K)) hIso.hom j) := inferInstance
  exact SmashHomologyInputs.free_of_homology_iso _ hIso.hom j

/-- The literal flat power of the transported original localization unit of
the retained two-sphere is an all-degree localized-integer homology equivalence
in every positive rank. -/
theorem originalUnitPower_two_isIso (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n j : ℕ) : IsIso (SmashHomologyInputs.Hmap
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))
      (TopCat.ofHom (originalUnitPower S 2 a e n)) j) := by
  exact originalUnitPower_isIso_of_source_free S 2 (by decide) a B e
    (fun k l => euclideanSpherePower_two_free a
      (ULift.{u} (LocalizationCalculus.R S)) k l) n j

/-- The sphere-source representative obtained from the ordered finite smash
homeomorphism and the literal flat power of the original localization unit. -/
def reflectedOriginalUnitSpherePower (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) : C(TopCat.sphere.{u} (2 * (n + 1)), Q B (n + 1)) :=
  (originalUnitPower S 2 a e n).comp
    ⟨(euclideanSpherePower_two_homeo a n).symm,
      (euclideanSpherePower_two_homeo a n).symm.continuous⟩

theorem reflectedOriginalUnitSpherePower_base (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    reflectedOriginalUnitSpherePower S a e n
      (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1)))) =
        base B (n + 1) := by
  change originalUnitPower S 2 a e n
    ((euclideanSpherePower_two_homeo a n).symm
      (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))) = _
  rw [← euclideanSpherePower_two_homeo_base a n,
    Homeomorph.symm_apply_apply]
  exact originalUnitPower_base S 2 a e n

/-- On every ordered tuple the sphere-source representative is precisely the
flat smash of copies of the transported original localization unit. -/
theorem reflectedOriginalUnitSpherePower_mk (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) (v : Fin (n + 1) → TopCat.sphere.{u} 2) :
    reflectedOriginalUnitSpherePower S a e n
      (euclideanSpherePower_two_homeo a n (Flat.mk v)) =
      Flat.mk (fun i => e.invFun (SphereDegree.eta S
        (TransportedSphereUnitHomology.pointedSphere 2 a) (v i))) := by
  change originalUnitPower S 2 a e n
    ((euclideanSpherePower_two_homeo a n).symm
      (euclideanSpherePower_two_homeo a n (Flat.mk v))) = _
  rw [Homeomorph.symm_apply_apply]
  exact originalUnitPower_mk S 2 a e n v

/-- On the ordered cube representative, the actual sphere-source map is the
flat tuple of original units applied after the leaf point movers. -/
theorem reflectedOriginalUnitSpherePower_cube (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) (y : Fin (2 * (n + 1)) → unitInterval) :
    reflectedOriginalUnitSpherePower S a e n
      (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere
        (2 * (n + 1)) y)) =
      Flat.mk (fun j : Fin (n + 1) =>
        e.invFun (SphereDegree.eta S
          (TransportedSphereUnitHomology.pointedSphere 2 a)
          ((sphereLeafToPole a).symm
            (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
              (StableAdams.AlgebraicPermutativeCategories.SphereSmash.blk
                (fun _ : Fin (n + 1) => 1) (sphereTwoBlockIndex n) y j))))) := by
  rw [← euclideanSpherePower_two_homeo_cube a n y]
  exact reflectedOriginalUnitSpherePower_mk S a e n _

/-- At the canonical pole, the sphere-source map on the ordered block cube is
literally the tuple of the original strict units, with no point-mover term. -/
theorem reflectedOriginalUnitSpherePower_cube_pole (S : Submonoid ℤ)
    {B : PSpace.{u}}
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2
        (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)))) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2
        (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)))))
    (n : ℕ) (y : Fin (2 * (n + 1)) → unitInterval) :
    reflectedOriginalUnitSpherePower S
      (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)) e n
      (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere
        (2 * (n + 1)) y)) =
      Flat.mk (fun j : Fin (n + 1) =>
        e.invFun (SphereDegree.eta S
          (TransportedSphereUnitHomology.pointedSphere 2
            (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)))
          (ULift.up (StableAdams.NorthPoleCubeCollapse.northCubeToSphere 2
            (StableAdams.AlgebraicPermutativeCategories.SphereSmash.blk
              (fun _ : Fin (n + 1) => 1) (sphereTwoBlockIndex n) y j))))) := by
  simpa only [sphereLeafToPole_pole_symm] using
    reflectedOriginalUnitSpherePower_cube S
      (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole 2)) e n y

theorem reflectedOriginalUnitSpherePower_isIso (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n j : ℕ) : IsIso (SmashHomologyInputs.Hmap
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))
      (TopCat.ofHom (reflectedOriginalUnitSpherePower S a e n)) j) := by
  let K := ULift.{u} (LocalizationCalculus.R S)
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) j).obj
    (𝟙_ (ModuleCat.{u} K))
  let hIso : TopCat.sphere.{u} (2 * (n + 1)) ≅
      TopCat.of (Q (sourcePSpace
        (TransportedSphereUnitHomology.pointedSphere 2 a)) (n + 1)) :=
    TopCat.isoOfHomeo (euclideanSpherePower_two_homeo a n).symm
  haveI : IsIso (F.map hIso.hom) := inferInstance
  haveI : IsIso (F.map (TopCat.ofHom (originalUnitPower S 2 a e n))) :=
    originalUnitPower_two_isIso S a B e n j
  have hEq : TopCat.ofHom (reflectedOriginalUnitSpherePower S a e n) =
      hIso.hom ≫ TopCat.ofHom (originalUnitPower S 2 a e n) := rfl
  change IsIso (F.map (TopCat.ofHom (reflectedOriginalUnitSpherePower S a e n)))
  rw [hEq]
  exact (F.map_comp hIso.hom
    (TopCat.ofHom (originalUnitPower S 2 a e n))).symm ▸
      (IsIso.comp_isIso'
        (inferInstanceAs (IsIso (F.map hIso.hom)))
        (inferInstanceAs (IsIso (F.map
          (TopCat.ofHom (originalUnitPower S 2 a e n))))))

/-- The strict localization unit of the reflected sphere source has a specified
strict extension to the actual flat power. -/
theorem exists_reflectedOriginalUnitSpherePower_extension (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    ∃ g : C(SphereDegree.LS S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))),
        Q B (n + 1)),
      g (SphereDegree.lsBase S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1)))))) =
        base B (n + 1) ∧
      g.comp (SphereDegree.eta S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1)))))) =
        reflectedOriginalUnitSpherePower S a e n := by
  exact StrictLocalizationUniversality.exists_extension S (base B (n + 1))
    (TransportedSphereUnitHomology.pointedSphere
      (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1)))))
    (modelPower_localHigh S 2 (by decide) a B e n)
    (reflectedOriginalUnitSpherePower S a e n)
    (reflectedOriginalUnitSpherePower_base S a e n)

/-- A chosen strict extension of the sphere-source representative. -/
def reflectedUnitExtension (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    C(SphereDegree.LS S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))),
      Q B (n + 1)) :=
  Classical.choose (exists_reflectedOriginalUnitSpherePower_extension S a B e n)

theorem reflectedUnitExtension_base (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    reflectedUnitExtension S a B e n
      (SphereDegree.lsBase S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1)))))) =
      base B (n + 1) :=
  (Classical.choose_spec
    (exists_reflectedOriginalUnitSpherePower_extension S a B e n)).1

theorem reflectedUnitExtension_comp (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    (reflectedUnitExtension S a B e n).comp
      (SphereDegree.eta S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1)))))) =
      reflectedOriginalUnitSpherePower S a e n :=
  (Classical.choose_spec
    (exists_reflectedOriginalUnitSpherePower_extension S a B e n)).2

/-- The strict extension is itself an all-degree localized-integer homology
equivalence, by its strict factorization through the original localization unit. -/
theorem reflectedUnitExtension_isIso (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n j : ℕ) : IsIso (SmashHomologyInputs.Hmap
      (𝟙_ (ModuleCat.{u} (ULift.{u} (LocalizationCalculus.R S))))
      (TopCat.ofHom (reflectedUnitExtension S a B e n)) j) := by
  let A := TransportedSphereUnitHomology.pointedSphere
    (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))
  let K := ULift.{u} (LocalizationCalculus.R S)
  let F := (AlgebraicTopology.singularHomologyFunctor (ModuleCat.{u} K) j).obj
    (𝟙_ (ModuleCat.{u} K))
  haveI : IsIso (F.map (TopCat.ofHom (SphereDegree.eta S A))) :=
    StrictLocalization.isIso_homology_eta S A j
  haveI : IsIso (F.map
      (TopCat.ofHom (reflectedOriginalUnitSpherePower S a e n))) :=
    reflectedOriginalUnitSpherePower_isIso S a B e n j
  have hEq : TopCat.ofHom (SphereDegree.eta S A) ≫
      TopCat.ofHom (reflectedUnitExtension S a B e n) =
      TopCat.ofHom (reflectedOriginalUnitSpherePower S a e n) :=
    congrArg TopCat.ofHom (reflectedUnitExtension_comp S a B e n)
  haveI : IsIso (F.map (TopCat.ofHom (SphereDegree.eta S A)) ≫
      F.map (TopCat.ofHom (reflectedUnitExtension S a B e n))) := by
    rw [← F.map_comp, hEq]
    exact reflectedOriginalUnitSpherePower_isIso S a B e n j
  exact IsIso.of_isIso_comp_left
    (F.map (TopCat.ofHom (SphereDegree.eta S A)))
    (F.map (TopCat.ofHom (reflectedUnitExtension S a B e n)))

/-- The strict extension induces an isomorphism on every localized higher
homotopy group. This is the actual map from the retained strict localization
to the actual flat power. -/
theorem reflectedUnitExtension_tensorPi_bijective (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n k : ℕ) :
    Function.Bijective ((MonoidHom.toAdditive
      (HomotopyGroup.mapHom (N := Fin (k + 2))
        (reflectedUnitExtension S a B e n)
        (reflectedUnitExtension_base S a B e n))).toIntLinearMap.lTensor
          (LocalizationCalculus.R S)) := by
  let A := TransportedSphereUnitHomology.pointedSphere
    (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))
  have hd : 2 ≤ 2 * (n + 1) := by omega
  haveI : SimplyConnectedSpace A.carrier :=
    TransportedSphereUnitHomology.sphere_simplyConnected _ hd
  haveI : SimplyConnectedSpace (SphereDegree.LS S A) :=
    StrictLocalization.simplyConnectedSpace_LS S A
  haveI : SimplyConnectedSpace (Q B (n + 1)) :=
    modelPower_simplyConnected S 2 (by decide) a B e n
  obtain ⟨hc⟩ := euclideanSphere_cw (2 * (n + 1))
  letI : CWComplex (univ : Set A.carrier) := hc
  letI : T2Space A.carrier := by
    change T2Space (ULift.{u}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 1))) 1))
    infer_instance
  have hAcw : Telescope.HasPointedCWType A.carrier A.base :=
    CWCat.hasPointedCWType_of_cw inferInstance A.base
  have hLcw : Telescope.HasPointedCWType (SphereDegree.LS S A)
      (SphereDegree.lsBase S A) :=
    (StrictLocalization.hasPointedCWType_LS S A
      (TransportedSphereUnitHomology.sphere_pointHEP _ A.base) hAcw).1
  exact SimplyConnectedRComparison.bijective_lTensor_homotopyGroup S
    (reflectedUnitExtension S a B e n)
    (SphereDegree.lsBase S A) (base B (n + 1))
    (reflectedUnitExtension_base S a B e n) hLcw
    (flatPower_pointedCWType B n)
    (fun j => reflectedUnitExtension_isIso S a B e n j) k

/-- The localized homotopy comparison descends to an actual isomorphism on
higher homotopy groups because both spaces are already local. -/
theorem reflectedUnitExtension_pi_bijective (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n k : ℕ) :
    Function.Bijective (HomotopyGroup.map (N := Fin (k + 2))
      (reflectedUnitExtension S a B e n)
      (reflectedUnitExtension_base S a B e n)) := by
  let A := TransportedSphereUnitHomology.pointedSphere
    (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))
  let f := reflectedUnitExtension S a B e n
  let hf := reflectedUnitExtension_base S a B e n
  have hL : LocalizationCalculus.IsLocal S
      (Additive (π_ (k + 2) (SphereDegree.LS S A)
        (SphereDegree.lsBase S A))) :=
    (StrictLocalizationFiber.isLocalMul_iff S _).1
      (fun s hs => StrictLocalization.isSLocalHigh_LS S A s hs k)
  have hQ : LocalizationCalculus.IsLocal S
      (Additive (π_ (k + 2) (Q B (n + 1)) (base B (n + 1)))) :=
    (StrictLocalizationFiber.isLocalMul_iff S _).1
      (fun s hs => modelPower_localHigh S 2 (by decide) a B e n s hs k)
  have hb := StrictLocalizationFiber.bijective_of_bijective_lTensor hL hQ
    (MonoidHom.toAdditive (HomotopyGroup.mapHom (N := Fin (k + 2)) f hf)).toIntLinearMap
    (reflectedUnitExtension_tensorPi_bijective S a B e n k)
  exact (Additive.toMul.bijective.comp hb).comp Additive.ofMul.bijective

/-- The actual strict extension is a cubical weak equivalence. -/
theorem reflectedUnitExtension_weak (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    Serre.IsCubicalWeakEquivalence (reflectedUnitExtension S a B e n) := by
  let A := TransportedSphereUnitHomology.pointedSphere
    (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))
  have hd : 2 ≤ 2 * (n + 1) := by omega
  haveI : SimplyConnectedSpace A.carrier :=
    TransportedSphereUnitHomology.sphere_simplyConnected _ hd
  haveI : SimplyConnectedSpace (SphereDegree.LS S A) :=
    StrictLocalization.simplyConnectedSpace_LS S A
  haveI : SimplyConnectedSpace (Q B (n + 1)) :=
    modelPower_simplyConnected S 2 (by decide) a B e n
  apply StrictLocalizationHomotopy.isCubicalWeakEquivalence_of_simplyConnected
    (reflectedUnitExtension S a B e n) (SphereDegree.lsBase S A)
  intro k
  exact StrictLocalizationHomotopy.bijective_sffc01_of_bijective_map
    (reflectedUnitExtension S a B e n)
    (reflectedUnitExtension_base S a B e n)
    (reflectedUnitExtension_pi_bijective S a B e n k)

/-- The actual strict extension has a specified based homotopy inverse, with
both composites homotopic to the identities relative to their basepoints. -/
theorem exists_reflectedUnitBasedEquiv (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    ∃ h : Telescope.BasedHomotopyEquiv
      (SphereDegree.LS S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))))
      (Q B (n + 1))
      (SphereDegree.lsBase S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))))
      (base B (n + 1)),
      h.toFun = reflectedUnitExtension S a B e n := by
  let A := TransportedSphereUnitHomology.pointedSphere
    (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))
  obtain ⟨hc⟩ := euclideanSphere_cw (2 * (n + 1))
  letI : CWComplex (univ : Set A.carrier) := hc
  letI : T2Space A.carrier := by
    change T2Space (ULift.{u}
      (Metric.sphere (0 : EuclideanSpace ℝ (Fin (2 * (n + 1) + 1))) 1))
    infer_instance
  have hAcw : Telescope.HasPointedCWType A.carrier A.base :=
    CWCat.hasPointedCWType_of_cw inferInstance A.base
  obtain ⟨hLcw, hLhep⟩ := StrictLocalization.hasPointedCWType_LS S A
    (TransportedSphereUnitHomology.sphere_pointHEP _ A.base) hAcw
  exact CWHEP.exists_basedHomotopyEquiv_of_weakEquivalence_cwType
    hLhep (flatPower_pointHEP B n)
    (CWHEP.PointedCWHomotopyType.hasCWType_of_hasPointedCWType hLcw)
    (CWHEP.PointedCWHomotopyType.hasCWType_of_hasPointedCWType (flatPower_pointedCWType B n))
    (reflectedUnitExtension S a B e n)
    (reflectedUnitExtension_base S a B e n)
    (reflectedUnitExtension_weak S a B e n)

/-- A selected based equivalence between the retained strict localization and
the actual positive flat power. -/
def reflectedUnitBasedEquiv (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    Telescope.BasedHomotopyEquiv
      (SphereDegree.LS S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))))
      (Q B (n + 1))
      (SphereDegree.lsBase S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1))))))
      (base B (n + 1)) :=
  Classical.choose (exists_reflectedUnitBasedEquiv S a B e n)

theorem reflectedUnitBasedEquiv_toFun (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    (reflectedUnitBasedEquiv S a B e n).toFun =
      reflectedUnitExtension S a B e n :=
  Classical.choose_spec (exists_reflectedUnitBasedEquiv S a B e n)

/-- The chosen based equivalence identifies the actual sphere map with the
original strict localization unit by an exact composite of forward maps. -/
theorem reflectedUnitBasedEquiv_comp_eta (S : Submonoid ℤ)
    (a : TopCat.sphere.{u} 2) (B : PSpace.{u})
    [T2Space B.X] [CWComplex (univ : Set B.X)]
    (e : Telescope.BasedHomotopyEquiv B.X
      (SphereDegree.LS S (TransportedSphereUnitHomology.pointedSphere 2 a)) B.pt
      (SphereDegree.lsBase S (TransportedSphereUnitHomology.pointedSphere 2 a)))
    (n : ℕ) :
    (reflectedUnitBasedEquiv S a B e n).toFun.comp
      (SphereDegree.eta S
        (TransportedSphereUnitHomology.pointedSphere
          (2 * (n + 1)) (ULift.up (StableAdams.AlgebraicPermutativeCategories.spherePole (2 * (n + 1)))))) =
      reflectedOriginalUnitSpherePower S a e n := by
  rw [reflectedUnitBasedEquiv_toFun]
  exact reflectedUnitExtension_comp S a B e n

end StableAdams.ArithmeticFractureSquare.LocalizedSmashUnit
