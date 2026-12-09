module

public import StableAdams.CategoryTheory.Sites.Hypercover.AugmentedCechNerve
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidHypercover.Basic
public import Mathlib.AlgebraicTopology.SimplicialObject.Coskeletal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Basic
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Čech nerves are `0`-coskeletal: all their matching maps are isomorphisms

Let `f : U ⟶ X` be a morphism of schemes. Its Čech nerve, lifted to `Sch/X` (`cechOver`), is
`0`-coskeletal. Hence the unit `W ⟶ cosk_n W` is an isomorphism for every `n` (Stacks 018B), and
every matching map `W_{n+1} ⟶ M_{n+1} W` is an isomorphism of schemes.

* `cechNerveTerminalFrom_isCoskeletal`: the self-product simplicial object `n ↦ Y^{n+1}` of an
  object of `Sch/X` is `0`-coskeletal. The argument is the one of the Stacks Project port
  `Stacks.CategoryTheory.Hypercovering.cech_isCoskeletal` (Tag 0GMA; AxiomMath/stacks-project at
  cb8adde2807a287278af6fc53e566f57d64789a2, the Stacks Project Lean formalization authors), applied
  to Mathlib's `cechNerveTerminalFrom` instead of `FormalCoproduct.cech`.
* `isIso_coskAdj_unit_cechOver`, `isIso_matchingHom_cechOver`: the consequences for `cechOver f`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite Simplicial

namespace StableAdams.EtaleHomotopyType

namespace CechCosk

/-- A natural transformation whose postcomposition is bijective on morphisms out of every functor
exhibits its source as a right Kan extension. -/
lemma isRightKanExtension_of_bijective {A B D : Type*}
    [Category A] [Category B] [Category D] (L : A ⥤ B) (F : A ⥤ D)
    (F' : B ⥤ D) (α : L ⋙ F' ⟶ F)
    (hα : ∀ G : B ⥤ D,
      Function.Bijective (fun φ : G ⟶ F' ↦ Functor.whiskerLeft L φ ≫ α)) :
    F'.IsRightKanExtension α where
  nonempty_isUniversal := ⟨IsTerminal.ofUniqueHom
    (fun E ↦ CostructuredArrow.homMk ((Equiv.ofBijective _ (hα E.left)).symm E.hom)
      ((Equiv.ofBijective _ (hα E.left)).apply_symm_apply E.hom))
    fun E φ ↦ CostructuredArrow.hom_ext _ _ <| (hα E.left).injective <|
      (CostructuredArrow.w φ).trans
        ((Equiv.ofBijective _ (hα E.left)).apply_symm_apply E.hom).symm⟩

variable {X : Scheme.{u}}

/-- **The self-product simplicial object `n ↦ Y^{n+1}` is `0`-coskeletal.** -/
theorem cechNerveTerminalFrom_isCoskeletal (Y : Over X) :
    (cechNerveTerminalFrom Y).IsCoskeletal 0 := by
  let K := cechNerveTerminalFrom Y
  let π : ∀ n : ℕ, Fin (n + 1) → (K.obj (op ⦋n⦌) ⟶ Y) :=
    fun n i ↦ Pi.π (fun _ : Fin (n + 1) => Y) i
  have hU : ∀ n : ℕ, IsLimit (Fan.mk (K.obj (op ⦋n⦌)) (π n)) :=
    fun n ↦ productIsProduct (fun _ : Fin (n + 1) => Y)
  have hπ : ∀ {n m : ℕ} (φ : ⦋n⦌ ⟶ ⦋m⦌) (i : Fin (n + 1)),
      K.map φ.op ≫ π n i = π m (φ.toOrderHom i) := by
    intro n m φ i
    exact Pi.lift_comp_π _ _
  have hbij (V : SimplicialObject (Over X)) :
      Function.Bijective (fun g : V ⟶ K ↦ g.app (op ⦋0⦌) ≫ π 0 0) :=
    SimplicialObject.bijective_app_zero_comp_π π hU hπ V
  change K.IsCoskeletal 0
  rw [SimplicialObject.isCoskeletal_iff]
  let L := (SimplexCategory.Truncated.inclusion 0).op
  let α : L ⋙ K ⟶ L ⋙ K := 𝟙 _
  have hα (V : SimplicialObject (Over X)) :
      Function.Bijective (fun g : V ⟶ K ↦ Functor.whiskerLeft L g ≫ α) := by
    have hsub : ∀ z : (SimplexCategory.Truncated 0)ᵒᵖ, z = op ⟨⦋0⦌, le_refl 0⟩ := by
      rintro ⟨⟨⟨k⟩, hk⟩⟩
      have : k = 0 := Nat.le_zero.mp hk
      subst this
      rfl
    have hiso : IsIso (π 0 0) := by
      refine ⟨⟨Pi.lift fun _ => 𝟙 Y, ?_, Pi.lift_comp_π _ _⟩⟩
      refine Pi.hom_ext _ _ fun j => ?_
      have hj : j = 0 := Fin.ext (Nat.lt_one_iff.mp j.isLt)
      subst hj
      erw [Category.assoc, Pi.lift_comp_π, Category.comp_id]
    constructor
    · intro g h hEq
      apply (hbij V).injective
      have h0 := congrArg (fun η ↦ η.app (op ⟨⦋0⦌, le_refl 0⟩)) hEq
      simpa [L, α] using congrArg (fun q ↦ q ≫ π 0 0) h0
    · intro η
      let x := η.app (op ⟨⦋0⦌, le_refl 0⟩) ≫ π 0 0
      let p := (hbij V).surjective x
      let g := p.choose
      have hg : g.app (op ⦋0⦌) ≫ π 0 0 = η.app (op ⟨⦋0⦌, le_refl 0⟩) ≫ π 0 0 := by
        change p.choose.app (op ⦋0⦌) ≫ π 0 0 = x
        exact p.choose_spec
      have hg0 : g.app (op ⦋0⦌) = η.app (op ⟨⦋0⦌, le_refl 0⟩) := (cancel_mono (π 0 0)).1 hg
      refine ⟨g, ?_⟩
      apply NatTrans.ext
      funext z
      obtain rfl := hsub z
      simpa [L, α] using hg0
  have := isRightKanExtension_of_bijective L (L ⋙ K) K α hα
  exact inferInstance

variable (F : Arrow Scheme.{u})

/-- **The lifted Čech nerve is `n`-coskeletal for every `n`**: the unit `W ⟶ cosk_n W` is an
isomorphism. -/
theorem isIso_coskAdj_unit_cechOver (n : ℕ) :
    IsIso ((SimplicialObject.coskAdj n).unit.app (cechOver F)) := by
  let e := cechOverIso F
  have hK : IsIso ((SimplicialObject.coskAdj 0).unit.app (cechNerveTerminalFrom (Over.mk F.hom))) :=
    (SimplicialObject.isCoskeletal_iff_isIso _ 0).mp (cechNerveTerminalFrom_isCoskeletal _)
  have hnat := (SimplicialObject.coskAdj 0).unit.naturality e.hom
  have hzero : IsIso ((SimplicialObject.coskAdj 0).unit.app (cechOver F)) := by
    have hcomp : IsIso ((SimplicialObject.coskAdj 0).unit.app (cechOver F) ≫
        (SimplicialObject.truncation 0 ⋙ SimplicialObject.Truncated.cosk 0).map e.hom) := by
      rw [← hnat]
      infer_instance
    exact IsIso.of_isIso_comp_right _ ((SimplicialObject.truncation 0 ⋙
      SimplicialObject.Truncated.cosk 0).map e.hom)
  exact (SimplicialObject.nonempty_truncCoskAdj_and_isIso_coskAdj_unit_app
    (Nat.zero_le n)).2.2 _ hzero

/-- **Every matching map of a Čech nerve is an isomorphism of schemes.** -/
instance isIso_matchingHom_cechOver (n : ℕ) : IsIso (matchingHom (cechOver F) n) := by
  have := isIso_coskAdj_unit_cechOver F n
  exact inferInstanceAs (IsIso ((Over.forget F.right).map
    (((SimplicialObject.coskAdj n).unit.app (cechOver F)).app (op ⦋n + 1⦌))))

end CechCosk

end StableAdams.EtaleHomotopyType
