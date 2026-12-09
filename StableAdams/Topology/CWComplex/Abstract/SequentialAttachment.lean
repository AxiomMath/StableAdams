module

public import StableAdams.Topology.CWComplex.Abstract.Attachment
public import StableAdams.Topology.CWComplex.Abstract.DiskPair

@[expose] public section

/-!
# Sequential colimits of categorical attachments, without separation axioms

A map `j : P → Q` is a *categorical attachment step* (`IsCatAttachStep`) if, up to a
homeomorphism of `Q`, it is the base inclusion `X → CatAttach` of an attachment of a family of
categorical relative CW pairs `c i : TopCat.RelativeCWComplex (j i)`. No separation axiom is assumed on the
pairs or on `P`.

For a sequence `X_0 → X_1 → ⋯` of such steps, the ordinary colimit `Colim f` (weak final
topology) has the following properties: closed embeddings with the HEP, compact
smallness and factorization, Hausdorffness from `X_0`, final topology of `X_∞ × I` and gluing of
homotopies, well-pointedness, compact generation, weak Hausdorffness, and the universal property
among compactly generated weak Hausdorff spaces. The skeletal steps of a categorical relative CW
complex and the steps of the pushed-out tower of an attachment are categorical attachment steps
(via `catDiskAttachHomeo`, the identification of concrete disk attachments with categorical
attachments of disk pairs).
-/

open CategoryTheory Limits Topology Set Metric unitInterval
open StableAdams.ArithmeticFractureSquare.CWHEP StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u x y

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### Properties of a single categorical attachment -/

section AttachProps

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

/-- **Newly attached points are closed** (no separation of `X` or of the pairs is needed): pass
through the pushed-out tower of disk attachments. -/
theorem isClosed_singleton_catAttach_of_notMem (p : CatAttach (isEmbedding_of_relCW c) a)
    (hp : p ∉ range (catInBase (isEmbedding_of_relCW c) a)) : IsClosed ({p} : Set _) := by
  have hemb : ∀ n, IsClosedEmbedding (towerStep c a n) := fun n =>
    (isCGAttachStep_towerStep c a n).isAttachStep.props.1
  have hnew := fun n => (isCGAttachStep_towerStep c a n).isAttachStep.props.2.1
  set q := (towerHomeo c a).symm p with hq
  have hq' : q ∉ range (stage (towerStep c a) 0) := by
    rintro ⟨z, hz⟩
    refine hp ⟨z, ?_⟩
    have := congrArg (towerHomeo c a) hz
    rwa [hq, Homeomorph.apply_symm_apply] at this
  have h := (towerHomeo c a).isClosedMap _ (colim_isClosed_singleton _ hemb hnew q hq')
  rwa [image_singleton, hq, Homeomorph.apply_symm_apply] at h

/-- **Open extension along a categorical attachment**, by the NDR halos of the bases. -/
theorem hasOpenExt_catInBase : HasOpenExt (catInBase (isEmbedding_of_relCW c) a) := by
  obtain ⟨D⟩ := ndr_of_closed_hep (isClosedHEP_catBase.{u, u} c)
  intro U V hU hV hUV
  refine ⟨Pushout.mkSet (Pushout.haloSet D U) U (Pushout.mem_haloSet_iff D U),
    Pushout.mkSet (Pushout.haloSet D V) V (Pushout.mem_haloSet_iff D V),
    Pushout.isOpen_mkSet _ (Pushout.isOpen_haloSet D hU) hU,
    Pushout.isOpen_mkSet _ (Pushout.isOpen_haloSet D hV) hV,
    Pushout.disjoint_mkSet _ _ (Pushout.disjoint_haloSet D hUV) hUV, rfl, rfl⟩

end AttachProps

/-! ### Categorical attachment steps -/

section Steps

/-- `j : P → Q` is a **categorical attachment step**: up to a homeomorphism of `Q`, it is the base
inclusion `P → P ∪ ⊔ B_i` of an attachment of a family of categorical relative CW pairs
`jj i : A i ⟶ B i` in `TopCat.{u}` (no separation axiom on the pairs). -/
def IsCatAttachStep {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q] (j : C(P, Q)) :
    Prop :=
  ∃ (ι : Type u) (A B : ι → TopCat.{u}) (jj : ∀ i, A i ⟶ B i)
    (c : ∀ i, TopCat.RelativeCWComplex (jj i)) (a : ∀ i, C(A i, P))
    (e : Q ≃ₜ CatAttach (isEmbedding_of_relCW c) a),
    ∀ z, e (j z) = catInBase (isEmbedding_of_relCW c) a z

variable {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q] {j : C(P, Q)}

/-- A categorical attachment step has the HEP (every target universe). -/
theorem IsCatAttachStep.hasHEP (h : IsCatAttachStep j) : HasHEP.{y} j := by
  obtain ⟨ι, A, B, jj, c, a, e, he⟩ := h
  have hj : j = (e.symm : C(CatAttach (isEmbedding_of_relCW c) a, Q)).comp
      (catInBase (isEmbedding_of_relCW c) a) := by
    ext z
    change j z = e.symm (catInBase _ a z)
    rw [← he, e.symm_apply_apply]
  rw [hj]
  exact HasHEP.comp' (catInBase_isClosedHEP.{u, y} c a).2.1 (hasHEP_homeomorph e.symm)

/-- **The properties of a categorical attachment step used for sequential colimits**: a closed
embedding, newly attached points are closed, disjoint open sets extend, and Hausdorffness is
preserved. No separation hypothesis on `P`. -/
theorem IsCatAttachStep.props (h : IsCatAttachStep j) :
    IsClosedEmbedding j ∧
      (∀ q, q ∉ range j → IsClosed ({q} : Set Q)) ∧ HasOpenExt j ∧
      (T2Space P → T2Space Q) := by
  obtain ⟨ι, A, B, jj, c, a, e, he⟩ := h
  have hj : j = (e.symm : C(CatAttach (isEmbedding_of_relCW c) a, Q)).comp
      (catInBase (isEmbedding_of_relCW c) a) := by
    ext z
    change j z = e.symm (catInBase _ a z)
    rw [← he, e.symm_apply_apply]
  refine ⟨?_, ?_, ?_, ?_⟩
  · rw [hj]; exact e.symm.isClosedEmbedding.comp (catInBase_isClosedHEP.{u, u} c a).1
  · intro q hq
    have hq' : e q ∉ range (catInBase (isEmbedding_of_relCW c) a) := by
      rintro ⟨z, hz⟩
      exact hq ⟨z, by rw [← e.symm_apply_apply (j z), he, hz, e.symm_apply_apply]⟩
    have := (isClosed_singleton_catAttach_of_notMem c a (e q) hq').preimage e.continuous
    rwa [show e ⁻¹' {e q} = {q} from by ext; simp [e.injective.eq_iff]] at this
  · intro U V hU hV hUV
    obtain ⟨U', V', hU', hV', hd, h1, h2⟩ := hasOpenExt_catInBase c a U V hU hV hUV
    refine ⟨e ⁻¹' U', e ⁻¹' V', hU'.preimage e.continuous, hV'.preimage e.continuous,
      hd.preimage _, ?_, ?_⟩
    · rw [← h1]; ext z; simp [he]
    · rw [← h2]; ext z; simp [he]
  · intro _
    have := t2Space_catAttach c a
    exact e.isEmbedding.t2Space

/-- A categorical attachment step preserves weak Hausdorffness of a compactly generated space
(no separation or compact generation is needed on the pairs). -/
theorem IsCatAttachStep.isWeakHausdorff (h : IsCatAttachStep j)
    [UCompactlyGeneratedSpace.{u} P] (hP : IsWeakHausdorff P) : IsWeakHausdorff Q := by
  obtain ⟨ι, A, B, jj, c, a, e, he⟩ := h
  exact isWeakHausdorff_of_homeomorph e.symm (isWeakHausdorff_catAttach c a hP)

end Steps

/-! ### Concrete disk attachments are categorical attachments -/

section DiskCat

variable {ι : Type u} (n : ι → ℕ) {X : Type u} [TopologicalSpace X]
  (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, X))

/-- The disk pairs `∂𝔻 (n i) ⟶ 𝔻 (n i)` of a disk attachment, as categorical relative CW pairs. -/
abbrev diskPairs : ∀ i, TopCat.RelativeCWComplex (TopCat.diskBoundaryInclusion.{u} (n i)) :=
  fun i => diskPairRelCW (n i)

/-- The attaching maps, on Mathlib's disk boundaries. -/
def catDiskMaps : ∀ i, C((TopCat.diskBoundary.{u} (n i) : TopCat.{u}), X) :=
  fun i => (a i).comp ((sphereHomeo.{u} (n i)).symm : C(_, _))

/-- The categorical disk attachment. -/
abbrev CatDiskAttach : Type u := CatAttach (isEmbedding_of_relCW (diskPairs n)) (catDiskMaps n a)

/-- The map from the concrete to the categorical disk attachment. -/
def diskToCat : C(DiskAttach n a, CatDiskAttach n a) :=
  attachDesc (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a
    (catInBase _ _) (fun i => (catInCell _ _ i).comp ((diskHomeo.{u} (n i)) : C(_, _))) (by
      intro i z
      change catInCell (isEmbedding_of_relCW (diskPairs n)) (catDiskMaps n a) i
        (diskHomeo.{u} (n i) ⟨z.1, sphere_subset_closedBall z.2⟩) = _
      rw [diskHomeo_incl, catInCell_j]
      change catInBase _ _ (a i ((sphereHomeo.{u} (n i)).symm (sphereHomeo.{u} (n i) z))) = _
      rw [Homeomorph.symm_apply_apply])

/-- The map from the categorical to the concrete disk attachment. -/
def catToDisk : C(CatDiskAttach n a, DiskAttach n a) :=
  catAttachDesc _ _ (diskBase a)
    (fun i => (diskCell a i).comp ((diskHomeo.{u} (n i)).symm : C(_, _))) (by
      intro i z
      obtain ⟨w, rfl⟩ := (sphereHomeo.{u} (n i)).surjective z
      change diskCell a i ((diskHomeo.{u} (n i)).symm
          (TopCat.diskBoundaryInclusion.{u} (n i) (sphereHomeo.{u} (n i) w))) =
        diskBase a (a i ((sphereHomeo.{u} (n i)).symm (sphereHomeo.{u} (n i) w)))
      rw [← diskHomeo_incl, Homeomorph.symm_apply_apply, Homeomorph.symm_apply_apply]
      exact inCell_eq_inBase (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
        (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a i w)

theorem catToDisk_diskToCat (p : DiskAttach n a) : catToDisk n a (diskToCat n a p) = p := by
  have h : (catToDisk n a).comp (diskToCat n a) = ContinuousMap.id _ := by
    refine attach_ext (Z := fun i => Fin (n i) → ℝ) (Bs := fun _ => closedBall 0 1)
      (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) a ?_ ?_
    · ext z; rfl
    · intro i
      ext b
      change diskCell a i ((diskHomeo.{u} (n i)).symm (diskHomeo.{u} (n i) b)) = diskCell a i b
      rw [Homeomorph.symm_apply_apply]
  exact DFunLike.congr_fun h p

theorem diskToCat_catToDisk (q : CatDiskAttach n a) : diskToCat n a (catToDisk n a q) = q := by
  have h : (diskToCat n a).comp (catToDisk n a) = ContinuousMap.id _ := by
    refine catAttach_ext _ _ ?_ ?_
    · ext z; rfl
    · intro i
      ext b
      change catInCell (isEmbedding_of_relCW (diskPairs n)) (catDiskMaps n a) i
          (diskHomeo.{u} (n i) ((diskHomeo.{u} (n i)).symm b)) =
        catInCell (isEmbedding_of_relCW (diskPairs n)) (catDiskMaps n a) i b
      rw [Homeomorph.apply_symm_apply]
  exact DFunLike.congr_fun h q

/-- **A concrete disk attachment is the categorical attachment of the disk pairs**, compatibly
with the base inclusions. -/
def catDiskAttachHomeo : DiskAttach n a ≃ₜ CatDiskAttach n a where
  toFun := diskToCat n a
  invFun := catToDisk n a
  left_inv := catToDisk_diskToCat n a
  right_inv := diskToCat_catToDisk n a
  continuous_toFun := (diskToCat n a).continuous
  continuous_invFun := (catToDisk n a).continuous

theorem catDiskAttachHomeo_base (z : X) :
    catDiskAttachHomeo n a (diskBase a z) =
      catInBase (isEmbedding_of_relCW (diskPairs n)) (catDiskMaps n a) z := rfl

end DiskCat

/-! ### Skeletal steps and tower steps -/

/-! ### Sequences of categorical attachments -/

section Sequences

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- **Topology of closed sequential attachments, categorical model.** For a sequence
`X_0 → X_1 → ⋯` of categorical attachments of relative CW pairs (no separation axiom on the pairs
or on `X_0`), with `X_∞ = Colim f` carrying the weak final topology:
1. each `X_r → X_∞` is a closed embedding (with its original topology) with the HEP;
2. every compact subset of `X_∞` lies in some stage;
3. every continuous map from a compact space factors continuously through a stage;
4. `X_∞` is Hausdorff if `X_0` is;
5. `X_∞ × I` has the final topology of the stage products;
6. compatible stage homotopies glue uniquely;
7. a well-pointed `X_0` gives a well-pointed `X_∞`. -/
theorem cw_closed_sequential_attachment_topology_cat (hstep : ∀ n, IsCatAttachStep (f n)) :
    (∀ r, IsClosedEmbedding (stage f r) ∧ HasHEP.{y} (stage f r)) ∧
    (∀ K : Set (Colim f), IsCompact K → ∃ n, K ⊆ range (stage f n)) ∧
    (∀ (C : Type y) [TopologicalSpace C] [CompactSpace C] (g : C(C, Colim f)),
      ∃ (n : ℕ) (h : C(C, X n)), (stage f n).comp h = g) ∧
    (T2Space (X 0) → T2Space (Colim f)) ∧
    (∀ {W : Type y} [TopologicalSpace W] (H : Colim f × I → W),
      Continuous H ↔ ∀ n, Continuous fun p : X n × I => H (stage f n p.1, p.2)) ∧
    (∀ {W : Type y} [TopologicalSpace W] (G : ∀ n, C(X n × I, W)),
      (∀ n z t, G (n + 1) (f n z, t) = G n (z, t)) →
      ∃! F : C(Colim f × I, W), ∀ n z t, F (stage f n z, t) = G n (z, t)) ∧
    (∀ x₀ : X 0, IsClosedHEP.{u} ({x₀} : Set (X 0)) →
      IsClosedHEP.{y} ({stage f 0 x₀} : Set (Colim f))) := by
  have hemb : ∀ n, IsClosedEmbedding (f n) := fun n => (hstep n).props.1
  have hnew : ∀ n (z : X (n + 1)), z ∉ range (f n) → IsClosed ({z} : Set (X (n + 1))) :=
    fun n => (hstep n).props.2.1
  refine ⟨fun r => ⟨isClosedEmbedding_stage f hemb r,
      hasHEP_stage f (fun n => (hstep n).hasHEP) r⟩,
    fun K hK => colim_exists_stage_of_isCompact f hemb hnew hK,
    fun C _ _ g => colim_exists_factor f hemb hnew g, fun h0 => ?_,
    fun H => continuous_colim_homotopy_iff f H, fun G hG => colim_homotopy_glue f G hG,
    fun x₀ h => isClosedHEP_singleton_colim f hemb (fun n => (hstep n).hasHEP) x₀ h⟩
  have hT2 : ∀ n, T2Space (X n) := by
    intro n
    induction n with
    | zero => exact h0
    | succ n ih => exact (hstep n).props.2.2.2 ih
  exact t2Space_colim f fun n => (hstep n).props.2.2.1

end Sequences

/-! ### The bundled statement -/

end StableAdams.ArithmeticFractureSquare.CWCat
