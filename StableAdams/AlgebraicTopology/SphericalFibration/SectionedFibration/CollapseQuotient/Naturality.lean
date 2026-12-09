module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.CollapseQuotient.Basic
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Category

@[expose] public section

/-!
# Naturality of the rigid collapse quotient and of `p d^E` in morphisms of Γ-spaces with rigid sections

For a morphism `h : RigSHom X Y` of Γ-spaces with rigid sections (the morphisms of the sectioned-fibration
definition; e.g. the forward comparisons between the May models), a pointed `d : 𝐦 → 𝐧`, a grade `I` and a block `U`:

* `rUnion_le`: `h` carries the collapse union `L_X ⊆ E^U_X` into `L_Y` (checked simplex by simplex: zero section
  and every collapsed piece, through the strict naturality `φ_natural`);
* `rUnionMap`, `rQuotMapH : Q_X ⟶ Q_Y` (pushout map of the collapse spans), with
  `quotMap_rQuotMapH`, `quotSec_rQuotMapH`, **`rQuotMapH_proj`** (over `h` on the bases);
* **`rQuotMapH_pd`**: `p d^E` is natural: `Q_X → Q_Y → E_Y` equals `Q_X → E_X → E_Y` (from `φ_lift`).
-/

open CategoryTheory Limits Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

variable {G G' G'' : GradedGamma.{u}} {X : RigS G} {Y : RigS G'} {Z : RigS G''} (h : RigSHom X Y)
  {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) (U : RS m)

/-- **`h` carries the collapse union into the collapse union.** -/
theorem rUnion_le :
    SSet.Subcomplex.range ((rUnion X d I U).ι ≫ h.φ m I U) ≤ rUnion Y d I U := by
  intro k y hy
  obtain ⟨⟨x, hx⟩, rfl⟩ := hy
  change x ∈ (SSet.Subcomplex.range (rzsec X I U)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U},
      SSet.Subcomplex.range ((X.sec m I).map (incl T.2.1.1))).obj _ at hx
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion] at hx
  change (h.φ m I U).app k x ∈ (SSet.Subcomplex.range (rzsec Y I U)).obj _ ∪
    (⨆ T : {T : RS m // T ∈ rCollapse d I U},
      SSet.Subcomplex.range ((Y.sec m I).map (incl T.2.1.1))).obj _
  rw [Set.mem_union, CategoryTheory.Subfunctor.iSup_obj, Set.mem_iUnion]
  rcases hx with ⟨b, rfl⟩ | ⟨T, z, rfl⟩
  · exact Or.inl ⟨(h.φ m I (zeroRS m)).app k b,
      (congrArg (fun f => f.app k b) (h.φ_natural m I (incl (zeroRS_le m U)))).symm⟩
  · exact Or.inr ⟨T, (h.φ m I T.1).app k z,
      (congrArg (fun f => f.app k z) (h.φ_natural m I (incl T.2.1.1))).symm⟩

/-- The induced map of collapse unions. -/
def rUnionMap : (rUnion X d I U : SSet.{u}) ⟶ (rUnion Y d I U : SSet.{u}) :=
  SSet.Subcomplex.lift ((rUnion X d I U).ι ≫ h.φ m I U) (rUnion_le h d I U)

theorem rUnionMap_ι : rUnionMap h d I U ≫ (rUnion Y d I U).ι = (rUnion X d I U).ι ≫ h.φ m I U := rfl

theorem rretr_natural : rretr X I U ≫ h.φ m I (zeroRS m) = h.φ m I U ≫ rretr Y I U :=
  h.φ_natural m I (retr (zeroRS_le m U))

/-- **The induced map of rigid quotients** `Q_X ⟶ Q_Y`. -/
def rQuotMapH : rQuot X d I U ⟶ rQuot Y d I U :=
  pushout.map _ _ _ _ (h.φ m I U) (h.φ m I (zeroRS m)) (rUnionMap h d I U) (rUnionMap_ι h d I U).symm
    (by rw [rUnionRetr, Category.assoc, rretr_natural, ← Category.assoc, ← rUnionMap_ι, Category.assoc])

theorem quotMap_rQuotMapH :
    rQuotMap X d I U ≫ rQuotMapH h d I U = h.φ m I U ≫ rQuotMap Y d I U := pushout.inl_desc _ _ _

theorem quotSec_rQuotMapH :
    rQuotSec X d I U ≫ rQuotMapH h d I U = h.φ m I (zeroRS m) ≫ rQuotSec Y d I U := pushout.inr_desc _ _ _

/-- **The induced map lies over `h` on the bases.** -/
theorem rQuotMapH_proj :
    rQuotMapH h d I U ≫ rQuotProj Y d I U = rQuotProj X d I U ≫ h.φ m I (zeroRS m) := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, quotMap_rQuotMapH, Category.assoc, rQuotMap_proj, ← Category.assoc, rQuotMap_proj,
      rretr_natural]
  · rw [← Category.assoc, quotSec_rQuotMapH, Category.assoc, rQuotSec_proj, Category.comp_id,
      ← Category.assoc, rQuotSec_proj, Category.id_comp]

/-- **Naturality of the factorization `p d^E`.** -/
theorem rQuotMapH_pd :
    rQuotMapH h d I U ≫ pd Y d I U = pd X d I U ≫ h.φ n (MonoidGamma.push d I) (imageRS d I U) := by
  refine pushout.hom_ext ?_ ?_
  · rw [← Category.assoc, quotMap_rQuotMapH, Category.assoc, quotMap_pd, ← Category.assoc, quotMap_pd,
      h.φ_lift]
  · change rQuotSec X d I U ≫ rQuotMapH h d I U ≫ pd Y d I U =
      rQuotSec X d I U ≫ pd X d I U ≫ h.φ n (MonoidGamma.push d I) (imageRS d I U)
    rw [← Category.assoc, quotSec_rQuotMapH, Category.assoc, quotSec_pd, ← Category.assoc (rQuotSec X d I U),
      quotSec_pd, Category.assoc, tgtSec, h.φ_natural, ← Category.assoc (X.lift d I (zeroRS m)), h.φ_lift]
    simp only [Category.assoc]

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
