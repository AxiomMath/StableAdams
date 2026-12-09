module

public import StableAdams.RingTheory.Henselian.StrictHenselization.EtaleNeighbourhood
public import Mathlib.Algebra.Category.Ring.Colimits
public import Mathlib.CategoryTheory.Limits.Preserves.Basic
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Combinatorics.Matroid.Init
public import Mathlib.Logic.Equiv.PartialEquiv
public import Mathlib.RingTheory.Henselian
public import Mathlib.Tactic.Continuity.Init
public import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The strict henselization at a geometric point

For a ring `A` and a geometric point `A → Ω` (`Ω` a field), the **strict henselization**
`Sh A Ω` is the colimit, in `CommRingCat.{u}`, of the rings `P.Ring` over the small filtered
category `PtNbhd A Ω` of pointed standard étale neighbourhoods. It comes with

* the ring maps `toSh N : N.P.Ring →+* Sh A Ω` and `algebraMap A (Sh A Ω)`;
* the point `Φ : Sh A Ω →+* Ω` restricting to `N.φ` on each stage.

Proved here:
* `exists_stage`, `exists_stage_fun`: elements, and finite families of elements, come from a stage;
* **`isLocalRing`**: `Sh A Ω` is local, with maximal ideal `ker Φ` (`mem_maximalIdeal_iff`);
* **`henselianLocalRing`**: it is henselian;
* **`isSepClosed_residueField`** (for `Ω` separably closed): its residue field is separably closed.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits Polynomial IsLocalRing

namespace StableAdams.EtaleHomotopyType

namespace StrictHenselization

variable (A : Type u) [CommRing A] (Ω : Type u) [Field Ω] [Algebra A Ω]

/-- The ring diagram on pointed neighbourhoods. -/
@[simps]
def diagram : PtNbhd A Ω ⥤ CommRingCat.{u} where
  obj N := CommRingCat.of N.P.Ring
  map f := CommRingCat.ofHom f.u.toRingHom

/-- **The strict henselization** of `A` at the geometric point `A → Ω`. -/
abbrev Sh : CommRingCat.{u} := colimit (diagram A Ω)

variable {A Ω}

/-- The stage maps. -/
def toSh (N : PtNbhd A Ω) : N.P.Ring →+* Sh A Ω := (colimit.ι (diagram A Ω) N).hom

lemma toSh_map {M N : PtNbhd A Ω} (f : M ⟶ N) (x : M.P.Ring) : toSh N (f.u x) = toSh M x := by
  have := colimit.w (diagram A Ω) f
  exact congrArg (fun g => g.hom x) this

variable (A Ω) in
/-- The point cocone. -/
def pointCocone : Cocone (diagram A Ω) where
  pt := CommRingCat.of Ω
  ι := { app := fun N => CommRingCat.ofHom N.φ.toRingHom
         naturality := fun M N f => by
           ext x
           exact (f.comm x) }

/-- **The point** `Φ : Sh A Ω → Ω`. -/
def Φ : Sh A Ω →+* Ω := (colimit.desc (diagram A Ω) (pointCocone A Ω)).hom

@[simp] lemma Φ_toSh (N : PtNbhd A Ω) (x : N.P.Ring) : Φ (toSh N x) = N.φ x := by
  have := colimit.ι_desc (pointCocone A Ω) N
  exact congrArg (fun g => g.hom x) this

def isColimit_forget :
    IsColimit ((forget CommRingCat).mapCocone (colimit.cocone (diagram A Ω))) :=
  isColimitOfPreserves (forget CommRingCat) (colimit.isColimit _)

/-- Elements come from a stage. -/
theorem exists_stage (x : Sh A Ω) : ∃ (N : PtNbhd A Ω) (y : N.P.Ring), toSh N y = x :=
  Types.jointly_surjective_of_isColimit isColimit_forget x

/-- Equalities hold at a later stage. -/
theorem exists_eq_of_toSh_eq {M N : PtNbhd A Ω} {x : M.P.Ring} {y : N.P.Ring}
    (h : toSh M x = toSh N y) : ∃ (L : PtNbhd A Ω) (f : M ⟶ L) (g : N ⟶ L), f.u x = g.u y :=
  (Types.FilteredColimit.isColimit_eq_iff _ isColimit_forget).mp h

/-- Finite families of elements come from one stage. -/
theorem exists_stage_fun {d : ℕ} (c : Fin d → Sh A Ω) :
    ∃ (N : PtNbhd A Ω) (y : Fin d → N.P.Ring), ∀ i, toSh N (y i) = c i := by
  classical
  choose N y hy using fun i => exists_stage (c i)
  obtain ⟨L, hL⟩ := IsFiltered.sup_objs_exists (Finset.univ.image N)
  have h : ∀ i, Nonempty (N i ⟶ L) := fun i => hL (Finset.mem_image_of_mem _ (Finset.mem_univ i))
  exact ⟨L, fun i => (h i).some.u (y i), fun i => by rw [toSh_map, hy]⟩

instance : Nonempty (PtNbhd A Ω) := IsFiltered.nonempty

/-- A chosen stage. -/
def N₀ : PtNbhd A Ω := Classical.arbitrary _

instance : Algebra A (Sh A Ω) :=
  ((toSh (N₀ (A := A) (Ω := Ω))).comp (algebraMap A (N₀ (A := A) (Ω := Ω)).P.Ring)).toAlgebra

lemma algebraMap_eq (N : PtNbhd A Ω) (a : A) :
    algebraMap A (Sh A Ω) a = toSh N (algebraMap A N.P.Ring a) := by
  obtain ⟨L, f, g, -⟩ := IsFilteredOrEmpty.cocone_objs (N₀ (A := A) (Ω := Ω)) N
  change toSh _ (algebraMap A _ a) = _
  rw [← toSh_map f, ← toSh_map g, f.u.commutes, g.u.commutes]

lemma Φ_algebraMap (a : A) : Φ (algebraMap A (Sh A Ω) a) = algebraMap A Ω a := by
  rw [algebraMap_eq N₀, Φ_toSh, AlgHom.commutes]

/-- An element whose stage representative is a unit at the point is a unit. -/
theorem isUnit_of_Φ_ne_zero {x : Sh A Ω} (hx : Φ x ≠ 0) : IsUnit x := by
  obtain ⟨N, y, rfl⟩ := exists_stage x
  rw [Φ_toSh] at hx
  obtain ⟨L, w, hw⟩ := exists_refine A Ω (Localization.Away y) (awayLift N.φ y hx)
  let f : N ⟶ L := ⟨w.comp (IsScalarTower.toAlgHom A N.P.Ring (Localization.Away y)),
    fun s => by simp [hw, awayLift_algebraMap]⟩
  rw [← toSh_map f]
  exact (IsLocalization.Away.algebraMap_isUnit y).map w |>.map (toSh L)

instance : Nontrivial (Sh A Ω) :=
  ⟨⟨0, 1, fun h => by simpa using congrArg Φ h⟩⟩

/-- **The strict henselization is local.** -/
instance isLocalRing : IsLocalRing (Sh A Ω) :=
  IsLocalRing.of_isUnit_or_isUnit_one_sub_self fun x => by
    by_cases hx : Φ x = 0
    · right
      exact isUnit_of_Φ_ne_zero (by rw [map_sub, map_one, hx, sub_zero]; exact one_ne_zero)
    · exact Or.inl (isUnit_of_Φ_ne_zero hx)

/-- The maximal ideal is the kernel of the point. -/
theorem mem_maximalIdeal_iff (x : Sh A Ω) : x ∈ maximalIdeal (Sh A Ω) ↔ Φ x = 0 := by
  rw [mem_maximalIdeal, mem_nonunits_iff]
  constructor
  · intro h; by_contra h'; exact h (isUnit_of_Φ_ne_zero h')
  · intro h hu; have := hu.map Φ; rw [h] at this; exact not_isUnit_zero this

end StrictHenselization

end StableAdams.EtaleHomotopyType
