module

public import StableAdams.Topology.CWComplex.Abstract.HomotopyPushout
public import StableAdams.Topology.Homotopy.MappingCylinder.Gluing
import StableAdams.Topology.CWComplex.Abstract.SequentialAttachment
import StableAdams.Topology.Homotopy.MappingCylinder.AttachingMapChange

@[expose] public section

/-!
# Homotopy invariance of actual attachments under change of the old space

For categorical relative CW pairs `j_i : A_i → B_i`, a homotopy equivalence `e : X' → X` and a
homotopy `H : e a' ≃ a` (on `A = Σ i, A_i`), `catAttach_homotopyEquiv` gives a homotopy
equivalence `CatAttach a' → CatAttach a` whose forward map is `e` on the old space. It is the
composite

  `Y' ≃ M(a') ≅ Cyl(a', i) ≃ Cyl(a, i) ≅ M(a) ≃ Y`

of the inverse of the actual collapse `dcHomotopyEquiv`,
the homeomorphism `dcHomeo` between the two-step double cylinder `DoubleCyl` and the one-step
ordinary double mapping cylinder `PathModels.Cyl`, and the coherence interface
`PathModels.double_cylinder_equivalence_coherence` (unbased clause). `diskAttach_homotopyEquiv` is the concrete disk-family case.
-/

open CategoryTheory Topology Set unitInterval Metric
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### Sums of maps and homotopies -/

section Sigma

variable {ι : Type u} {A B : ι → TopCat.{u}} {X : Type u} [TopologicalSpace X]

/-- The disjoint union `Σ i, A_i → X` of the attaching maps. -/
def sigmaMap (a : ∀ i, C(A i, X)) : C(Σ i, A i, X) :=
  ⟨fun p => a p.1 p.2, continuous_sigma fun i => (a i).continuous⟩

/-- The disjoint union `Σ i, A_i → Σ i, B_i` of the relative inclusions. -/
def sigmaIncl (j : ∀ i, A i ⟶ B i) : C(Σ i, A i, Σ i, B i) :=
  ⟨fun p => ⟨p.1, j p.1 p.2⟩, continuous_sigma fun i =>
    (@continuous_sigmaMk ι (fun k => B k) _ i).comp (j i).hom.continuous⟩

/-- A homotopy on a disjoint union from homotopies on the summands. -/
def sigmaHomotopy {P : ι → Type u} [∀ i, TopologicalSpace (P i)] {Y : Type u} [TopologicalSpace Y]
    (f g : C(Σ i, P i, Y))
    (H : ∀ i, I × P i → Y) (hH : ∀ i, Continuous (H i))
    (h0 : ∀ i z, H i (0, z) = f ⟨i, z⟩) (h1 : ∀ i z, H i (1, z) = g ⟨i, z⟩) :
    ContinuousMap.Homotopy f g where
  toFun q := H q.2.1 (q.1, q.2.2)
  continuous_toFun := by
    have e : (fun q : I × (Σ i, P i) => H q.2.1 (q.1, q.2.2)) =
        (fun r : Σ i, P i × I => H r.1 (r.2.2, r.2.1)) ∘ Homeomorph.sigmaProdDistrib ∘ Prod.swap := by
      funext ⟨t, i, z⟩; rfl
    rw [e]
    exact (continuous_sigma fun i => (hH i).comp continuous_swap).comp
      (Homeomorph.sigmaProdDistrib.continuous.comp continuous_swap)
  map_zero_left q := h0 q.1 q.2
  map_one_left q := h1 q.1 q.2

end Sigma

/-! ### The two double-cylinder models agree -/

section Models

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i)) {X : Type u} [TopologicalSpace X]
  (a : ∀ i, C(A i, X))

local notation "hj" => isEmbedding_of_relCW c

/-- The ordinary one-step double mapping cylinder `X ∪ (A × I) ∪ B` of `Σ a_i` and `Σ j_i`. -/
abbrev PCyl : Type u := PathModels.Cyl (sigmaMap a) (sigmaIncl j)

/-- `Cyl(a, i) → M`. -/
def toDC : C(PCyl (j := j) a, DoubleCyl c a) :=
  PathModels.Cyl.desc (dcInX c a)
    ⟨fun p => catInCell hj (cylTop a) p.1 p.2,
      continuous_sigma fun i => (catInCell hj (cylTop a) i).continuous⟩
    ((dcInN c a).comp (Pushout.inB (cylBotMap a)))
    (fun z => by
      change dcInN c a (cylPt a z 0) = _
      rw [cylPt_zero]
      rfl)
    (fun z => (catInCell_j hj (cylTop a) z.1 z.2).symm)

/-- `N → Cyl(a, i)`. -/
def nToPCyl : C(CWCat.Cyl a, PCyl (j := j) a) :=
  ⟨Pushout.desc (fun q => PathModels.cyl (sigmaMap a) (sigmaIncl j) q)
      (PathModels.jX (sigmaMap a) (sigmaIncl j)) (by
        rintro ⟨⟨p, s⟩, hs⟩
        change s = 0 at hs
        subst hs
        exact Quot.sound (PathModels.CylRel.bot p)),
    Pushout.continuous_of (PathModels.cyl _ _).continuous (PathModels.jX _ _).continuous⟩

/-- `M → Cyl(a, i)`. -/
def fromDC : C(DoubleCyl c a, PCyl (j := j) a) :=
  catAttachDesc hj (cylTop a) (nToPCyl (j := j) a)
    (fun i => (PathModels.jB (sigmaMap a) (sigmaIncl j)).comp
      ⟨fun b => (⟨i, b⟩ : Σ k, B k), @continuous_sigmaMk ι (fun k => B k) _ i⟩)
    (fun i z => (Quot.sound (PathModels.CylRel.top (a := sigmaMap a) (i := sigmaIncl j)
      ⟨i, z⟩)).symm)

theorem fromDC_toDC (m : PCyl (j := j) a) : fromDC c a (toDC c a m) = m := by
  induction m using Quot.ind with
  | mk p => rcases p with x | q | b <;> rfl

theorem toDC_fromDC (d : DoubleCyl c a) : toDC c a (fromDC c a d) = d := by
  induction d using catAttach_induction with
  | hB i b => rfl
  | hX n =>
    induction n using Pushout.ind with
    | hB q => rfl
    | hX x => rfl

/-- **The two double-cylinder models are homeomorphic**: the two-step `M = (X ∪ A × I) ∪ B`
and the one-step ordinary double mapping cylinder, compatibly with `X`. -/
def dcHomeo : PCyl (j := j) a ≃ₜ DoubleCyl c a where
  toFun := toDC c a
  invFun := fromDC c a
  left_inv := fromDC_toDC c a
  right_inv := toDC_fromDC c a
  continuous_toFun := (toDC c a).continuous
  continuous_invFun := (fromDC c a).continuous

theorem dcHomeo_jX (x : X) :
    dcHomeo c a (PathModels.jX (sigmaMap a) (sigmaIncl j) x) = dcInX c a x := rfl

theorem dcHomeo_symm_dcInX (x : X) :
    (dcHomeo c a).symm (dcInX c a x) = PathModels.jX (sigmaMap a) (sigmaIncl j) x := rfl

end Models

/-! ### Invariance of attachments -/

section Invariance

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i)) {X X' : Type u} [TopologicalSpace X]
  [TopologicalSpace X'] (a : ∀ i, C(A i, X)) (a' : ∀ i, C(A i, X'))

local notation "hj" => isEmbedding_of_relCW c

/-- **Homotopy invariance of actual attachments.** A homotopy equivalence `e : X' → X` and a
homotopy `e ∘ a' ≃ a` (on `Σ i, A_i`) give an actual homotopy equivalence
`X' ∪_{a'} ⊔ B_i → X ∪_a ⊔ B_i` equal to `e` on the old space. -/
theorem catAttach_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X' X)
    (H : ContinuousMap.Homotopy (e.toFun.comp (sigmaMap a')) (sigmaMap a)) :
    ∃ Φ : ContinuousMap.HomotopyEquiv (CatAttach hj a') (CatAttach hj a),
      ∀ x, Φ.toFun (catInBase hj a' x) = catInBase hj a (e.toFun x) := by
  obtain ⟨Ψ, -, hΨ, -, -, -⟩ :=
    (PathModels.double_cylinder_equivalence_coherence (a := sigmaMap a) (a' := sigmaMap a')
      (i := sigmaIncl j)).1 e H
  refine ⟨(dcHomotopyEquiv c a').symm.trans ((dcHomeo c a').symm.toHomotopyEquiv.trans
    (Ψ.trans ((dcHomeo c a).toHomotopyEquiv.trans (dcHomotopyEquiv c a)))), fun x => ?_⟩
  have h1 : (dcHomotopyEquiv c a').invFun (catInBase hj a' x) = dcInX c a' x := rfl
  change (dcHomotopyEquiv c a).toFun ((dcHomeo c a) (Ψ.toFun ((dcHomeo c a').symm
    ((dcHomotopyEquiv c a').invFun (catInBase hj a' x))))) = _
  rw [h1, dcHomeo_symm_dcInX, hΨ, dcHomeo_jX]
  exact DFunLike.congr_fun (dc_formulas c a).1 _

end Invariance

/-! ### Disk attachments -/

section Disk

variable {ι : Type u} (n : ι → ℕ) {X X' : Type u} [TopologicalSpace X] [TopologicalSpace X']
  (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, X)) (a' : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, X'))

/-- **Homotopy invariance of disk attachments.** A homotopy equivalence `e : X' → X` and
homotopies `e ∘ a'_i ≃ a_i` give an actual homotopy equivalence
`DiskAttach n a' → DiskAttach n a` equal to `e` on the old space. -/
theorem diskAttach_homotopyEquiv (e : ContinuousMap.HomotopyEquiv X' X)
    (H : ∀ i, ContinuousMap.Homotopy (e.toFun.comp (a' i)) (a i)) :
    ∃ Φ : ContinuousMap.HomotopyEquiv (DiskAttach n a') (DiskAttach n a),
      ∀ x, Φ.toFun (diskBase a' x) = diskBase a (e.toFun x) := by
  let Hs : ContinuousMap.Homotopy (e.toFun.comp (sigmaMap (catDiskMaps n a')))
      (sigmaMap (catDiskMaps n a)) :=
    sigmaHomotopy _ _ (fun i q => H i (q.1, (sphereHomeo.{u} (n i)).symm q.2))
      (fun i => (H i).continuous.comp (continuous_fst.prodMk
        ((sphereHomeo.{u} (n i)).symm.continuous.comp continuous_snd)))
      (fun i z => (H i).apply_zero _) (fun i z => (H i).apply_one _)
  obtain ⟨Φ, hΦ⟩ := catAttach_homotopyEquiv (diskPairs n) (catDiskMaps n a)
    (catDiskMaps n a') e Hs
  refine ⟨(catDiskAttachHomeo n a').toHomotopyEquiv.trans
    (Φ.trans (catDiskAttachHomeo n a).symm.toHomotopyEquiv), fun x => ?_⟩
  change (catDiskAttachHomeo n a).symm (Φ.toFun (catDiskAttachHomeo n a' (diskBase a' x))) = _
  rw [catDiskAttachHomeo_base, hΦ, Homeomorph.symm_apply_eq, catDiskAttachHomeo_base]

end Disk

end StableAdams.ArithmeticFractureSquare.CWCat
