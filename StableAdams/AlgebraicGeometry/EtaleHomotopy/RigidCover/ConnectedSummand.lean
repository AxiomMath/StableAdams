module

public import StableAdams.AlgebraicGeometry.EtaleHomotopy.RigidCech.Basic
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Morphisms.Etale.Rigidity
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Maps from connected schemes into total spaces of rigid covers

A map from a nonempty preconnected scheme into a coproduct of schemes lands in a single summand,
the summand of the image of any point, and factors through it. For the total space of a rigid
cover this gives the uniqueness statement used for degeneracies of rigid hypercoverings: two maps
from a preconnected scheme into `∐ₓ Uₓ` over the base which agree at one geometric point are
equal (each `Uₓ → T` is étale and separated, so [Fri82, Prop. 4.1]
(`StableAdams.AlgebraicPermutativeCategories.separated_etale_pointed_rigidity`) applies in the common summand).
-/

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Topology

namespace StableAdams.EtaleHomotopyType

section Coproduct

variable {I : Type u} (F : I → Scheme.{u})

/-- The index of the summand containing a point of a coproduct of schemes. -/
noncomputable def sumIdx (z : (∐ F : Scheme.{u})) : I := ((sigmaMk F).symm z).1

lemma sumIdx_ι (i : I) (z : F i) : sumIdx F (Sigma.ι F i z) = i := by
  rw [sumIdx, ← sigmaMk_mk, Homeomorph.symm_apply_apply]

lemma continuous_sumIdx :
    letI : TopologicalSpace I := ⊥
    Continuous (sumIdx F) := by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  exact (continuous_sigma fun _ => continuous_const).comp (sigmaMk F).symm.continuous

lemma mem_range_ι_sumIdx (z : (∐ F : Scheme.{u})) :
    z ∈ Set.range (Sigma.ι F (sumIdx F z)) := by
  obtain ⟨⟨i, y⟩, rfl⟩ := (sigmaMk F).surjective z
  rw [sigmaMk_mk, sumIdx_ι]
  exact ⟨y, rfl⟩

variable {F}

lemma sumIdx_eq_of_preconnected {W : Scheme.{u}} [PreconnectedSpace W] (g : W ⟶ ∐ F)
    (a b : W) : sumIdx F (g a) = sumIdx F (g b) := by
  let _ : TopologicalSpace I := ⊥
  have : DiscreteTopology I := ⟨rfl⟩
  exact (PreconnectedSpace.constant inferInstance ((continuous_sumIdx F).comp g.continuous) : _)

lemma range_subset_range_ι_sumIdx {W : Scheme.{u}} [PreconnectedSpace W] (g : W ⟶ ∐ F)
    (a : W) : Set.range g ⊆ Set.range (Sigma.ι F (sumIdx F (g a))) := by
  rintro _ ⟨b, rfl⟩
  rw [sumIdx_eq_of_preconnected g a b]
  exact mem_range_ι_sumIdx F _

/-- The factorization of a map from a preconnected scheme through the summand of a point. -/
noncomputable def sumLift {W : Scheme.{u}} [PreconnectedSpace W] (g : W ⟶ ∐ F) (a : W) :
    W ⟶ F (sumIdx F (g a)) :=
  IsOpenImmersion.lift _ g (range_subset_range_ι_sumIdx g a)

@[reassoc (attr := simp)]
lemma sumLift_fac {W : Scheme.{u}} [PreconnectedSpace W] (g : W ⟶ ∐ F) (a : W) :
    sumLift g a ≫ Sigma.ι F (sumIdx F (g a)) = g :=
  IsOpenImmersion.lift_fac _ _ _

/-- A map from a preconnected scheme into a coproduct which sends one point into the `i`-th
summand factors through it. -/
lemma exists_fac_of_mem {W : Scheme.{u}} [PreconnectedSpace W] (g : W ⟶ ∐ F) (a : W) (i : I)
    (h : sumIdx F (g a) = i) : ∃ g' : W ⟶ F i, g' ≫ Sigma.ι F i = g := by
  subst h
  exact ⟨_, sumLift_fac g a⟩

end Coproduct

variable {Ω : Type u} [Field Ω]

/-- The structure map of the total space of a rigid cover is étale. -/
instance RigidCover.etale_totalMap {T : Scheme.{u}} (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T) :
    Etale A.totalMap := by
  have := HasRingHomProperty.instIsZariskiLocalAtSource (P := @Etale)
  exact IsZariskiLocalAtSource.sigmaDesc (P := @Etale) fun x => inferInstance

/-- **Pointed maps into the total space of a rigid cover are unique.** Two maps from a
preconnected scheme into `∐ₓ Uₓ` over `T` which agree at a geometric point are equal. -/
theorem RigidCover.eq_of_pt {T W : Scheme.{u}} [PreconnectedSpace W]
    (A : StableAdams.AlgebraicPermutativeCategories.RigidCover Ω T) (g h : W ⟶ A.total)
    (hgh : g ≫ A.totalMap = h ≫ A.totalMap) (s : Spec (.of Ω) ⟶ W) (hs : s ≫ g = s ≫ h) :
    g = h := by
  let p : Spec (.of Ω) := Classical.arbitrary _
  have hi : sumIdx _ (h (s p)) = sumIdx _ (g (s p)) := by
    rw [← Scheme.Hom.comp_apply, ← Scheme.Hom.comp_apply, hs]
  obtain ⟨g', hg⟩ := exists_fac_of_mem g (s p) _ rfl
  obtain ⟨h', hh⟩ := exists_fac_of_mem h (s p) _ hi
  rw [← hg, ← hh] at hgh hs ⊢
  congr 1
  refine StableAdams.AlgebraicPermutativeCategories.separated_etale_pointed_rigidity (A.nbhd _).p g' h' ?_ (Spec (.of Ω)) s
    ((cancel_mono (Sigma.ι (fun x => (A.nbhd x).U) _)).1 (by simpa only [Category.assoc] using hs))
  simpa only [Category.assoc, StableAdams.AlgebraicPermutativeCategories.RigidCover.ι_totalMap] using hgh

end StableAdams.EtaleHomotopyType
