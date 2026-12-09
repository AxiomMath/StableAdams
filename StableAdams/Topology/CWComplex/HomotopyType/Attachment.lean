module

public import StableAdams.Topology.CWComplex.Abstract.SequentialAttachment
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import StableAdams.Topology.CWComplex.HomotopyExtension.Point
import StableAdams.Topology.CWComplex.HomotopyType.SequentialColimit
import StableAdams.Topology.CWComplex.Attachment.DiskAttachment
import StableAdams.Topology.CWComplex.HomotopyType.AttachmentInvariance
import StableAdams.Topology.CWComplex.CellularApproximation.SphereMap
import StableAdams.Topology.Homotopy.Telescope.CofibrationSequence
import StableAdams.Topology.Homotopy.Cofibration.WellPointedHomotopyEquiv

@[expose] public section

/-!
# Pointed CW type of actual attachments and their weak unions

Throughout, "well-pointed" is `IsClosedHEP.{u} {x₀}` (the singleton is closed with the ordinary
HEP) and "pointed Hausdorff CW homotopy type" is `HasPointedCWType`. All conclusions are about the
actual quotient spaces: `DiskAttach` (disk-family attachment), `CatAttach` (attachment of a family
of categorical relative CW pairs over arbitrary bases, no separation or finiteness), and `Colim`
(the ordinary sequential colimit with the weak final topology).

* `hasPointedCWType_diskAttach`: disk families. A pointed CW model `e : W → X` is chosen; each
  `e a_i` is made cellular (`exists_cellular_sphere_map`); `K = W ∪_{a'} ⊔ D` is a Hausdorff CW
  complex (`diskAttachCW`); the double-cylinder coherence interface gives an actual homotopy
  equivalence `K → X ∪_a ⊔ D` equal to `e` on the old space (`diskAttach_homotopyEquiv`); the
  well-pointed upgrade (`exists_basedHomotopyEquiv_of_homotopyEquiv`) makes it based.
* `hasPointedCWType_catAttach`: relative CW pairs over arbitrary bases, by the dimension tower
  (`towerHomeo`: the actual attachment is the colimit of disk attachments) and the telescope
  interface (`hasPointedCWType_colim`).
* `hasPointedCWType_colim_catAttachSteps`: sequential unions of actual attachments.
-/

open CategoryTheory Topology Set Metric StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### Disk families -/

section Disk

/-- A point of a Hausdorff CW complex (structured on its whole space) is well-pointed. -/
theorem isClosedHEP_singleton_univ {W : Type u} [TopologicalSpace W] [T2Space W]
    [Topology.CWComplex (univ : Set W)] (w₀ : W) : IsClosedHEP.{u} ({w₀} : Set W) := by
  refine isClosedHEP_of_homeomorph (Homeomorph.Set.univ W) (T := {⟨w₀, trivial⟩}) ?_
    (isClosedHEP_singleton_cw.{u, u} (C := (univ : Set W)) ⟨w₀, trivial⟩)
  ext p
  simp [Subtype.ext_iff]

/-- **Disk-family case.** If `(X, x₀)` is well-pointed and has pointed Hausdorff CW homotopy type,
then so does every actual disk attachment `X ∪_a ⊔_i D^{n_i}` (any dimensions, including
zero-cells, any number of cells), at the image of `x₀`. -/
theorem hasPointedCWType_diskAttach {ι : Type u} (n : ι → ℕ) {X : Type u} [TopologicalSpace X]
    {x₀ : X} (hX : IsClosedHEP.{u} ({x₀} : Set X)) (hXc : HasPointedCWType X x₀)
    (a : ∀ i, C(sphere (0 : Fin (n i) → ℝ) 1, X)) :
    HasPointedCWType (DiskAttach n a) (diskBase a x₀) := by
  obtain ⟨W, tW, hW, cW, w₀, ⟨E⟩⟩ := hXc
  choose a' ha' hh using fun i => exists_cellular_sphere_map (W := W) (E.toFun.comp (a i))
  let e : ContinuousMap.HomotopyEquiv W X :=
    { toFun := E.invFun
      invFun := E.toFun
      left_inv := ⟨E.right.toHomotopy⟩
      right_inv := ⟨E.left.toHomotopy⟩ }
  have H : ∀ i, (e.toFun.comp (a' i)).Homotopic (a i) := fun i => by
    have h1 : (E.invFun.comp (a' i)).Homotopic (E.invFun.comp (E.toFun.comp (a i))) :=
      (ContinuousMap.Homotopic.refl E.invFun).comp (hh i)
    have h2 : ((E.invFun.comp E.toFun).comp (a i)).Homotopic ((ContinuousMap.id X).comp (a i)) :=
      (ContinuousMap.Homotopic.comp ⟨E.left.toHomotopy⟩ (ContinuousMap.Homotopic.refl (a i)))
    exact h1.trans h2
  let _ : Topology.CWComplex (univ : Set (DiskAttach n a')) := diskAttachCW a' ha'
  obtain ⟨Φ, hΦ⟩ := diskAttach_homotopyEquiv n a a' e fun i => (H i).some
  have hK : IsClosedHEP.{u} ({diskBase a' w₀} : Set (DiskAttach n a')) :=
    (diskAttach_props.{u, u, u} n a').2.2.2.2.2 w₀ (isClosedHEP_singleton_univ w₀)
  have hY : IsClosedHEP.{u} ({diskBase a x₀} : Set (DiskAttach n a)) :=
    (diskAttach_props.{u, u, u} n a).2.2.2.2.2 x₀ hX
  have hf : Φ.toFun (diskBase a' w₀) = diskBase a x₀ := by
    rw [hΦ]
    exact congrArg (diskBase a) E.inv_map_base
  obtain ⟨Ψ, -⟩ := exists_basedHomotopyEquiv_of_homotopyEquiv hK hY Φ.toFun hf Φ rfl
  exact (hasPointedCWType_of_cw (diskAttachCW a' ha') (diskBase a' w₀)).of_basedHomotopyEquiv Ψ

end Disk

/-! ### Sequences of well-pointed steps -/

section Stages

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] (f : ∀ n, C(X n, X (n + 1)))

/-- Inductive propagation of well-pointed CW type along the stages of a sequence. -/
theorem stages_wellPointed_cwType
    (step : ∀ n (p : X n), IsClosedHEP.{u} ({p} : Set (X n)) → HasPointedCWType (X n) p →
      IsClosedHEP.{u} ({f n p} : Set (X (n + 1))) ∧ HasPointedCWType (X (n + 1)) (f n p))
    (x₀ : X 0) (h0 : IsClosedHEP.{u} ({x₀} : Set (X 0))) (h0c : HasPointedCWType (X 0) x₀) :
    ∀ n, IsClosedHEP.{u} ({emb f (Nat.zero_le n) x₀} : Set (X n)) ∧
      HasPointedCWType (X n) (emb f (Nat.zero_le n) x₀) := by
  intro n
  induction n with
  | zero => rw [emb_self]; exact ⟨h0, h0c⟩
  | succ n ih =>
    rw [emb_succ f (Nat.zero_le n) (Nat.zero_le (n + 1))]
    exact step n _ ih.1 ih.2

end Stages

/-! ### Relative CW pairs over arbitrary bases -/

section Pairs

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i)) {X : Type u} [TopologicalSpace X]
  (a : ∀ i, C(A i, X))

/-- **Relative CW pairs.** If `(X, x₀)` is well-pointed and has pointed Hausdorff CW homotopy type,
then so does the actual attachment `X ∪_a ⊔_i B_i` of any family of categorical relative CW pairs
`A_i → B_i` (arbitrary bases `A_i`, no separation, any number of cells), at the image of `x₀`. -/
theorem hasPointedCWType_catAttach {x₀ : X} (hX : IsClosedHEP.{u} ({x₀} : Set X))
    (hXc : HasPointedCWType X x₀) :
    HasPointedCWType (CatAttach (isEmbedding_of_relCW c) a) (catInBase (isEmbedding_of_relCW c) a x₀) := by
  have hst := stages_wellPointed_cwType (X := fun n => (tower c a n).1) (towerStep c a)
    (fun n p hp hpc => ⟨(diskAttach_props.{u, u, u} (fun _ => n)
        (towerAtt c n (tower c a n))).2.2.2.2.2 p hp,
      hasPointedCWType_diskAttach (fun _ => n) hp hpc (towerAtt c n (tower c a n))⟩)
    x₀ hX hXc
  have hC := hasPointedCWType_colim (towerStep c a)
    (fun n => (diskAttach_props.{u, u, u} (fun _ => n) (towerAtt c n (tower c a n))).1)
    (fun n => (diskAttach_props.{u, u, u} (fun _ => n) (towerAtt c n (tower c a n))).2.1)
    x₀ fun n => (hst n).2
  exact hasPointedCWType_of_homeomorph hC (towerHomeo c a) (towerHomeo_stage_zero c a x₀)

/-- The attachment remains well-pointed. -/
theorem isClosedHEP_catAttach_base {x₀ : X} (hX : IsClosedHEP.{u} ({x₀} : Set X)) :
    IsClosedHEP.{u} ({catInBase (isEmbedding_of_relCW c) a x₀} :
      Set (CatAttach (isEmbedding_of_relCW c) a)) :=
  isClosedHEP_singleton_catAttach c a x₀ hX

end Pairs


/-! ### Disk steps and attachments of Hausdorff relative CW pairs -/

/-! ### Sequential unions of actual attachments -/

section Sequential

variable {Y : ℕ → Type u} [∀ n, TopologicalSpace (Y n)] (f : ∀ n, C(Y n, Y (n + 1)))

/-- One categorical attachment step preserves well-pointed pointed CW type. -/
theorem IsCatAttachStep.wellPointed_cwType {P Q : Type u} [TopologicalSpace P] [TopologicalSpace Q]
    {g : C(P, Q)} (hg : IsCatAttachStep g) {p : P} (hp : IsClosedHEP.{u} ({p} : Set P))
    (hpc : HasPointedCWType P p) :
    IsClosedHEP.{u} ({g p} : Set Q) ∧ HasPointedCWType Q (g p) := by
  obtain ⟨ι, A, B, jj, c, a, e, he⟩ := hg
  refine ⟨isClosedHEP_of_homeomorph e.symm (T := {catInBase (isEmbedding_of_relCW c) a p}) ?_
    (isClosedHEP_catAttach_base c a hp), ?_⟩
  · ext q
    simp only [mem_preimage, mem_singleton_iff]
    rw [Homeomorph.symm_apply_eq, he]
  · refine hasPointedCWType_of_homeomorph (hasPointedCWType_catAttach c a hp hpc) e.symm ?_
    rw [← he, Homeomorph.symm_apply_apply]

/-- **Sequential unions.** For a sequence of actual categorical attachment steps
`Y₀ → Y₁ → ⋯` starting at a well-pointed `(Y₀, y₀)` of pointed Hausdorff CW homotopy type, the
actual sequential union `Colim f` (weak final topology) has pointed Hausdorff CW homotopy type at
`y₀`, and is well-pointed there. -/
theorem hasPointedCWType_colim_catAttachSteps (hstep : ∀ n, IsCatAttachStep (f n)) (y₀ : Y 0)
    (h0 : IsClosedHEP.{u} ({y₀} : Set (Y 0))) (h0c : HasPointedCWType (Y 0) y₀) :
    HasPointedCWType (Colim f) (stage f 0 y₀) ∧ IsClosedHEP.{u} ({stage f 0 y₀} : Set (Colim f)) := by
  have hst := stages_wellPointed_cwType f
    (fun n p hp hpc => (hstep n).wellPointed_cwType hp hpc) y₀ h0 h0c
  have hf : ∀ n, IsClosedEmbedding (f n) := fun n => (hstep n).props.1
  have hh : ∀ n, HasHEP.{u} (f n) := fun n => (hstep n).hasHEP
  exact ⟨hasPointedCWType_colim f hf hh y₀ fun n => (hst n).2,
    isClosedHEP_singleton_colim f hf hh y₀ h0⟩

end Sequential



end StableAdams.ArithmeticFractureSquare.CWCat
