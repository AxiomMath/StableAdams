module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Category
public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.ZeroSectionNaturality
public import Mathlib.Combinatorics.Quiver.ReflQuiver
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Presentation.Idempotents
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Constant-section objects and the zero-section retraction

`cstObj G` is the Γ-space with rigid sections in which every section is the whole grading fibre (lifts are the
fibre actions); `cstHom` sends graded maps to maps (`cstHom_id`, `cstHom_comp`); rigid maps act by identities
(`Psi_cst_rig`). For `A : RigSObj`, **`retr0 A : A → cstObj A.X.zeroGraded`** is the zero-section retraction
`x ↦ ι₀ r₀ x` as an actual morphism (`φ_natural` from the rigid-map identities `emb_proj'`), natural in `A`
(`retr0_natural`, from `RigSHom.zeroNat_proj`).
-/

open CategoryTheory StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.RigidReedyU

/-- **Constant rigid sections**: every section is the whole grading fibre. -/
def cstRigS (G : GradedGamma.{u}) : RigS G where
  sec n I := (Functor.const (RS n)).obj (G.fiber n I)
  emb _ _ _ := 𝟙 _
  mono_emb _ _ _ := inferInstance
  emb_incl _ _ _ _ _ := Category.id_comp _
  full _ _ := inferInstance
  lift d I _ := G.fiberAct d I
  lift_emb _ _ _ := by rw [Category.comp_id, Category.id_comp]
  lift_raise _ _ _ _ _ := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]
  lift_lower _ _ _ _ _ := by
    change 𝟙 _ ≫ _ = _ ≫ 𝟙 _
    rw [Category.comp_id, Category.id_comp]

/-- The constant-section object of a graded Γ-space. -/
def cstObj (G : GradedGamma.{u}) : RigSObj.{u} := ⟨G, cstRigS G⟩

/-- A graded map as a map of constant-section objects. -/
def cstHom {G G' : GradedGamma.{u}} (φ : GradedHom G G') : cstObj G ⟶ cstObj G' :=
  show RigSHom (cstRigS G) (cstRigS G') from
  { base := φ
    φ := fun n I _ => φ.fiberMap n I
    φ_emb := fun _ _ _ => (Category.comp_id _).trans (Category.id_comp _).symm
    φ_natural := fun _ _ _ _ _ => (Category.id_comp _).trans (Category.comp_id _).symm }

theorem cstHom_id (G : GradedGamma.{u}) : cstHom (GradedHom.id G) = 𝟙 (cstObj G) := RigSHom.ext rfl

theorem cstHom_comp {G G' G'' : GradedGamma.{u}} (φ : GradedHom G G') (ψ : GradedHom G' G'') :
    cstHom (φ.comp ψ) = cstHom φ ≫ cstHom ψ := RigSHom.ext rfl

theorem Psi_cst_rig (G : GradedGamma.{u}) {n : ℕ} (I : Vec n) {U T : RS n} (g : U ⟶ T) :
    (Psi (cstObj G)).map (rigC I g) = 𝟙 _ := by
  rw [Psi_rig]
  rfl

/-! ### The zero-section retraction `A → cst(𝓑_A)` -/

section Retr

variable (A : RigSObj.{u})

/-- The fibre map of the zero-section inclusion. -/
abbrev ziF (n : ℕ) (I : Vec n) : A.X.zeroGraded.fiber n I ⟶ A.G.fiber n I := A.X.zeroInclGraded.fiberMap n I

instance mono_ziF (n : ℕ) (I : Vec n) : Mono (ziF A n I) :=
  (NatTrans.mono_iff_mono_app _).2 fun _ => (mono_iff_injective _).2 fun x y h => by
    have h' := congrArg Subtype.val h
    exact Subtype.ext (Subtype.ext h')

/-- The fibre map of the zero-section projection. -/
abbrev zpF (n : ℕ) (I : Vec n) : A.G.fiber n I ⟶ A.X.zeroGraded.fiber n I := A.X.zeroProjGraded.fiberMap n I

theorem zpF_ziF (n : ℕ) (I : Vec n) :
    zpF A n I ≫ ziF A n I = A.X.proj n I (zeroRS n) ≫ A.X.emb n I (zeroRS n) := by
  ext K x
  exact Subtype.ext (A.X.zeroProjVal_fiber n I K x)

/-- **The zero-section retraction** as an actual map of Γ-spaces with rigid sections. -/
def retr0 : A ⟶ cstObj A.X.zeroGraded :=
  show RigSHom A.X (cstRigS A.X.zeroGraded) from
  { base := A.X.zeroProjGraded
    φ := fun n I S => A.X.emb n I S ≫ zpF A n I
    φ_emb := fun _ _ _ => Category.comp_id _
    φ_natural := fun n I S T g => by
      change (A.X.sec n I).map g ≫ A.X.emb n I T ≫ zpF A n I = (A.X.emb n I S ≫ zpF A n I) ≫ 𝟙 _
      rw [Category.comp_id, ← cancel_mono (ziF A n I), Category.assoc, Category.assoc, Category.assoc, zpF_ziF,
        ← Category.assoc (A.X.emb n I T), RigSIdem.emb_proj', ← Category.assoc, ← CategoryTheory.Functor.map_comp,
        ← Category.assoc (A.X.emb n I S), RigSIdem.emb_proj']
      congr 2
      refine RigidSubset.hom_ext ?_
      simp only [comp_supp]
      change g.supp ∩ (T.carrier ∩ {0}) = S.carrier ∩ {0}
      ext x
      simp only [Finset.mem_inter, Finset.mem_singleton]
      constructor
      · rintro ⟨-, -, rfl⟩; exact ⟨S.base_mem, rfl⟩
      · rintro ⟨-, rfl⟩; exact ⟨g.base_mem, T.base_mem, rfl⟩ }

/-- **Naturality of the zero-section retraction.** -/
theorem retr0_natural {A B : RigSObj.{u}} (h : A ⟶ B) :
    retr0 A ≫ cstHom (RigSHom.zeroNatGraded (show RigSHom A.X B.X from h)) = h ≫ retr0 B :=
  RigSHom.ext (GradedHom.ext (RigSHom.zeroNat_proj (show RigSHom A.X B.X from h)).symm)

end Retr

end StableAdams.ArithmeticFractureSquare.RigidReedyU
