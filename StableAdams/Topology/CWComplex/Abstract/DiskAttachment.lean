module

public import StableAdams.Topology.CWComplex.Abstract.RadialDiskComparison
public import StableAdams.Topology.CWComplex.Attachment.HighCellConnectivity
public import Mathlib.AlgebraicTopology.RelativeCellComplex.AttachCells

@[expose] public section

/-!
# Categorical cell attachments are concrete disk attachments

Let `φ : P ⟶ Q` in `TopCat.{u}` carry an `AttachCells.{u}` structure for the single cell
`∂𝔻 d ⟶ 𝔻 d`: a `TopCat` pushout square of arbitrary colimit cofans of disk boundaries and
disks. Then `Q` is homeomorphic, compatibly with `φ`, to the concrete quotient
`DiskAttach` of `(Σ i, D^d) ⊕ P`. No separation axiom is assumed on `P` or `Q`.

Consequently `φ` is a disk step (`IsDiskStep`) and a compactly generated attachment step
(`IsCGAttachStep`), so all the no-separation step theorems apply.
-/

open CategoryTheory Limits HomotopicalAlgebra Topology Metric
open StableAdams.ArithmeticFractureSquare.CWHEP

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

section Step

variable {P Q : TopCat.{u}} {φ : P ⟶ Q} {d : ℕ}
  (A : AttachCells.{u} (fun _ : Unit => TopCat.diskBoundaryInclusion.{u} d) φ)

/-- The attaching maps `S^{d-1} → P` (sup-norm model) of the cells. -/
def attachMaps (i : A.ι) : C(sphere (0 : Fin ((fun _ : A.ι => d) i) → ℝ) 1, P) :=
  (A.cofan₁.inj i ≫ A.g₁).hom.comp (sphereHomeo.{u} d : C(_, _))

/-- The characteristic map `𝔻 d → DiskAttach` of a cell, as a `TopCat` morphism. -/
def cellHom (i : A.ι) :
    TopCat.disk.{u} d ⟶ TopCat.of (DiskAttach (fun _ : A.ι => d) (attachMaps A)) :=
  TopCat.ofHom ((diskCell (attachMaps A) i).comp
    ((diskHomeo.{u} d).symm : C((TopCat.disk.{u} d : Type u), closedBall (0 : Fin d → ℝ) 1)))

/-- The map `Q → DiskAttach`, from the pushout property of the categorical square. -/
def toDiskAttach : Q ⟶ TopCat.of (DiskAttach (fun _ : A.ι => d) (attachMaps A)) :=
  A.isPushout.desc (TopCat.ofHom (diskBase (attachMaps A)))
    (Cofan.IsColimit.desc A.isColimit₂ fun i => cellHom A i)
    (by
      refine Cofan.IsColimit.hom_ext A.isColimit₁ _ _ fun i => ?_
      rw [← Category.assoc, A.hm_assoc, Cofan.IsColimit.fac]
      ext x
      change diskBase (attachMaps A) ((A.cofan₁.inj i ≫ A.g₁) x) =
        diskCell (attachMaps A) i ((diskHomeo.{u} d).symm (TopCat.diskBoundaryInclusion d x))
      obtain ⟨z, rfl⟩ := (sphereHomeo.{u} d).surjective x
      rw [← diskHomeo_incl, Homeomorph.symm_apply_apply]
      exact (inCell_eq_inBase (Z := fun _ : A.ι => Fin d → ℝ) (Bs := fun _ => closedBall 0 1)
        (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) (attachMaps A) i z).symm)

/-- The map `DiskAttach → Q`, from the concrete pushout property. -/
def fromDiskAttach : C(DiskAttach (fun _ : A.ι => d) (attachMaps A), Q) :=
  attachDesc (Z := fun _ : A.ι => Fin d → ℝ) (Bs := fun _ => closedBall 0 1)
    (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) (attachMaps A) φ.hom
    (fun i => (A.cofan₂.inj i ≫ A.g₂).hom.comp ((diskHomeo.{u} d) : C(_, _))) (by
      intro i z
      change (A.cofan₂.inj i ≫ A.g₂) (diskHomeo.{u} d ⟨z.1, sphere_subset_closedBall z.2⟩) =
        φ ((A.cofan₁.inj i ≫ A.g₁) (sphereHomeo.{u} d z))
      rw [diskHomeo_incl, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply]
      congr 1
      rw [← Category.assoc, ← A.hm, Category.assoc, Category.assoc, A.isPushout.w])

theorem toDiskAttach_base (z : P) :
    toDiskAttach A (φ z) = diskBase (attachMaps A) z := by
  rw [← ConcreteCategory.comp_apply, toDiskAttach, IsPushout.inl_desc]
  rfl

theorem fromDiskAttach_comp_toDiskAttach (q : Q) :
    fromDiskAttach A (toDiskAttach A q) = q := by
  have h : toDiskAttach A ≫ (TopCat.ofHom (fromDiskAttach A) :
      TopCat.of (DiskAttach (fun _ : A.ι => d) (attachMaps A)) ⟶ Q) = 𝟙 Q := by
    refine A.isPushout.hom_ext ?_ ?_
    · ext z
      change fromDiskAttach A (toDiskAttach A (φ z)) = φ z
      rw [toDiskAttach_base]
      rfl
    · refine Cofan.IsColimit.hom_ext A.isColimit₂ _ _ fun i => ?_
      rw [toDiskAttach, Category.comp_id, ← Category.assoc A.g₂,
        IsPushout.inr_desc, ← Category.assoc, Cofan.IsColimit.fac]
      ext x
      change fromDiskAttach A (diskCell (attachMaps A) i ((diskHomeo.{u} d).symm x)) =
        (A.cofan₂.inj i ≫ A.g₂) x
      change (A.cofan₂.inj i ≫ A.g₂) (diskHomeo.{u} d ((diskHomeo.{u} d).symm x)) = _
      rw [Homeomorph.apply_symm_apply]
  exact congrArg (fun k : Q ⟶ Q => k q) h

theorem toDiskAttach_comp_fromDiskAttach (p : DiskAttach (fun _ : A.ι => d) (attachMaps A)) :
    toDiskAttach A (fromDiskAttach A p) = p := by
  have h : (toDiskAttach A).hom.comp (fromDiskAttach A) = ContinuousMap.id _ := by
    refine attach_ext (Z := fun _ : A.ι => Fin d → ℝ) (Bs := fun _ => closedBall 0 1)
      (As := fun _ => sphere 0 1) (fun _ => sphere_subset_closedBall) (attachMaps A) ?_ ?_
    · ext z
      change toDiskAttach A (φ z) = diskBase (attachMaps A) z
      exact toDiskAttach_base A z
    · intro i
      ext b
      change toDiskAttach A ((A.cofan₂.inj i ≫ A.g₂) (diskHomeo.{u} d b)) = diskCell _ i b
      rw [← ConcreteCategory.comp_apply, Category.assoc, toDiskAttach, IsPushout.inr_desc,
        Cofan.IsColimit.fac]
      change diskCell (attachMaps A) i ((diskHomeo.{u} d).symm (diskHomeo.{u} d b)) = _
      rw [Homeomorph.symm_apply_apply]
  exact DFunLike.congr_fun h p

/-- **The categorical attachment is the concrete one.** -/
def diskAttachHomeo : Q ≃ₜ DiskAttach (fun _ : A.ι => d) (attachMaps A) where
  toFun := toDiskAttach A
  invFun := fromDiskAttach A
  left_inv := fromDiskAttach_comp_toDiskAttach A
  right_inv := toDiskAttach_comp_fromDiskAttach A
  continuous_toFun := (toDiskAttach A).hom.continuous
  continuous_invFun := (fromDiskAttach A).continuous

theorem diskAttachHomeo_base (z : P) :
    diskAttachHomeo A (φ z) = diskBase (attachMaps A) z := toDiskAttach_base A z

/-- A categorical attachment of `d`-cells is an attachment step with compactly generated bases. -/
theorem isCGAttachStep_of_attachCells
    (A : AttachCells.{u} (fun _ : Unit => TopCat.diskBoundaryInclusion.{u} d) φ) : IsCGAttachStep.{u, 0} φ.hom :=
  ⟨A.ι, fun _ => Fin d → ℝ, fun _ => inferInstance, fun _ => inferInstance,
    fun _ => closedBall 0 1, fun _ => sphere 0 1, fun _ => diskRelCW d,
    fun _ => inferInstance, fun _ => sphere_subset_closedBall, attachMaps A, diskAttachHomeo A,
    diskAttachHomeo_base A⟩

end Step

end StableAdams.ArithmeticFractureSquare.CWCat
