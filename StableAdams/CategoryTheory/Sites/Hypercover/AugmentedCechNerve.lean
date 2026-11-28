module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.CategoryTheory.Sites.Hypercover.Augmentation
import Mathlib.Tactic.Continuity.Init
import StableAdams.CategoryTheory.Sites.Hypercover.CechAugmentation

@[expose] public section

/-!
# The Čech nerve of a covering arrow is a hypercovering augmentation

For an arrow `f : U ⟶ X` of a category with pullbacks, the Čech nerve `n ↦ U ×_X ⋯ ×_X U`
(`n + 1` factors, Mathlib's `Arrow.cechNerve`) lifted to `C / X` is isomorphic to the
Čech nerve `n ↦ (U → X)^{n+1}` of products in `C / X`. Hence if `{f}` is a covering for a
pretopology, the augmented Čech nerve of `f` is a hypercovering of `X` (Stacks 09X8).
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial
open Stacks.CategoryTheory.Hypercovering

namespace StableAdams.EtaleHomotopyType

variable {C : Type u} [Category.{v} C] (F : Arrow C)

section Fan

variable [∀ n : ℕ, HasWidePullback F.right (fun _ : Fin (n + 1) => F.left) fun _ => F.hom]

/-- The fan in `C / X` exhibiting the wide pullback `U ×_X ⋯ ×_X U` as a product of copies of
`U → X`. -/
noncomputable def cechFan (n : ℕ) : Fan (fun _ : Fin (n + 1) => Over.mk F.hom) :=
  Fan.mk (Over.mk (WidePullback.base (fun _ : Fin (n + 1) => F.hom)))
    (fun i => Over.homMk (WidePullback.π (fun _ : Fin (n + 1) => F.hom) i)
      (WidePullback.π_arrow _ i))

/-- The wide pullback over `X` is the product in `C / X`. -/
noncomputable def cechFanIsLimit (n : ℕ) : IsLimit (cechFan F n) :=
  Fan.IsLimit.mk _
    (fun s => Over.homMk
      (WidePullback.lift s.pt.hom (fun i => (s.proj i).left) (fun i => Over.w (s.proj i)))
      (WidePullback.lift_base _ _ _ _))
    (fun s i => by
      ext
      exact WidePullback.lift_π _ _ _ _ _)
    (fun s m hm => by
      ext
      apply WidePullback.hom_ext
      · intro i
        exact (congrArg CommaMorphism.left (hm i)).trans (by erw [WidePullback.lift_π])
      · exact (Over.w m).trans (by erw [WidePullback.lift_base]))

end Fan

/-- Composing two one-member covering families gives a one-member covering family.
(Same statement and proof as the private `singleton_comp_mem` of Stacks'
`CechOfCovering.lean`, AxiomMath/stacks-project@cb8adde2807a287278af6fc53e566f57d64789a2.) -/
theorem singleton_comp_mem [HasPullbacks C] (J : Pretopology C) {A B Y : C} (f : A ⟶ B) (e : B ⟶ Y)
    (hf : Presieve.singleton f ∈ J.coverings B) (he : Presieve.singleton e ∈ J.coverings Y) :
    Presieve.singleton (f ≫ e) ∈ J.coverings Y := by
  let T : ∀ ⦃Z : C⦄ ⦃g : Z ⟶ Y⦄, Presieve.singleton e g → Presieve Z :=
    fun {_} _ h ↦ by
      cases h
      exact Presieve.singleton f
  have ht : ∀ ⦃Z : C⦄ (g : Z ⟶ Y) (h : Presieve.singleton e g), T h ∈ J.coverings Z := by
    intro Z g h
    cases h
    exact hf
  have hbind : Presieve.bind (Presieve.singleton e) T = Presieve.singleton (f ≫ e) := by
    funext Z
    funext g
    apply propext
    constructor
    · rintro ⟨W, a, b, hb, ha, rfl⟩
      cases hb
      cases ha
      exact Presieve.singleton.mk
    · intro h
      cases h
      exact ⟨B, f, e, Presieve.singleton.mk, Presieve.singleton.mk, rfl⟩
  rw [← hbind]
  exact J.transitive (Presieve.singleton e) T he ht

variable [HasPullbacks C] [HasFiniteProducts (Over F.right)]
  [∀ n : ℕ, HasWidePullback F.right (fun _ : Fin (n + 1) => F.left) fun _ => F.hom]

/-- The Čech nerve of `f`, lifted to `C / X` along its augmentation. -/
noncomputable abbrev cechOver : SimplicialObject (Over F.right) :=
  Over.lift F.cechNerve F.augmentedCechNerve.hom

/-- The lifted Čech nerve of `f` is the Čech nerve of products of `U → X` in `C / X`. -/
noncomputable def cechOverIso : cechOver F ≅ cechNerveTerminalFrom (Over.mk F.hom) :=
  NatIso.ofComponents
    (fun n => (cechFanIsLimit F n.unop.len).conePointUniqueUpToIso (limit.isLimit _))
    (fun {n m} φ => by
      have key : ∀ (p : ℕ) (j : Fin (p + 1)),
          ((cechFanIsLimit F p).conePointUniqueUpToIso (limit.isLimit _)).hom ≫
            Pi.π (fun _ => Over.mk F.hom) j = (cechFan F p).proj j :=
        fun p j => IsLimit.conePointUniqueUpToIso_hom_comp _ _ (Discrete.mk j)
      refine Limits.Pi.hom_ext _ _ fun k => ?_
      erw [Category.assoc, Category.assoc, key, Limits.Pi.lift_comp_π, key]
      ext
      exact WidePullback.lift_π _ _ _ _ _)

/-- **The augmented Čech nerve of a covering arrow is a hypercovering.** If `{f : U ⟶ X}` is a
covering for the pretopology `J`, the augmented Čech nerve `n ↦ U ×_X ⋯ ×_X U` of `f` is a
hypercovering of `X` in the sense of Stacks 09X8. -/
theorem isHypercoveringAugmentation_augmentedCechNerve (J : Pretopology C)
    (hf : Presieve.singleton F.hom ∈ J F.right) :
    IsHypercoveringAugmentation J F.cechNerve F.augmentedCechNerve.hom :=
  isHypercoveringAugmentation_of_iso_cechNerveTerminalFrom J (cechOver F) (Over.mk F.hom)
    (cechOverIso F) (by
      change Presieve.singleton (WidePullback.base (fun _ : Fin 1 => F.hom)) ∈ J F.right
      have h₁ : WidePullback.base (fun _ : Fin 1 => F.hom) =
          WidePullback.π (fun _ : Fin 1 => F.hom) 0 ≫ F.hom := (WidePullback.π_arrow _ 0).symm
      have : IsIso (WidePullback.π (fun _ : Fin 1 => F.hom) 0) := by
        refine ⟨⟨WidePullback.lift F.hom (fun _ => 𝟙 F.left) (fun _ => by simp), ?_, ?_⟩⟩
        · apply WidePullback.hom_ext
          · intro i
            obtain rfl := Subsingleton.elim i 0
            rw [Category.assoc, WidePullback.lift_π, Category.comp_id, Category.id_comp]
          · rw [Category.assoc, WidePullback.lift_base, Category.id_comp, h₁]
        · exact WidePullback.lift_π _ _ _ _ _
      rw [h₁]
      exact singleton_comp_mem J _ _ (J.has_isos _) hf)

end StableAdams.EtaleHomotopyType
