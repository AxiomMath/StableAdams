module

public import Mathlib.RingTheory.Spectrum.Prime.Topology
public import Mathlib.Algebra.Category.Ring.Basic
public import Mathlib.CategoryTheory.Limits.Types.Filtered
public import Mathlib.Tactic.Linter.HaveILetI
public import Mathlib.Algebra.Category.Ring.FilteredColimits
public import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The connected-component rings of a commutative ring

For a ring `A` and a point `x ∈ Spec A`, the *component ring* of `A` at `x` is
`CompRing x = S⁻¹A`, where `S` is the multiplicative set of idempotents `e ∉ x`
(Hübner–Schmidt, *The tame site of a scheme*, §6: the colimit of the rings `A/(1-e)A`).

* `algebraMap_surjective`: every idempotent of `S` becomes `1`, so `A ⟶ CompRing x` is surjective.
* `isIdempotentElem_iff`: the only idempotents of `CompRing x` are `0` and `1`, so its spectrum is
  connected (`connectedSpace`).
* `range_comap`: the image of `Spec (CompRing x)` in `Spec A` is the connected component of `x`;
  `connectedComponent_eq_iInter_isClopen`: components of `Spec A` are quasi-components.
* `idemSubmonoid_eq_of_mem`: the component ring only depends on the connected component.
* `isColimit`: `CompRing x` is the filtered colimit of the clopen localizations `A_e`, `e ∈ S`.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.EtaleHomotopyType

namespace Component

variable {A : Type u} [CommRing A] (x : PrimeSpectrum A)

/-- The idempotents not in `x`. -/
def idemSubmonoid : Submonoid A where
  carrier := {e | IsIdempotentElem e ∧ e ∉ x.asIdeal}
  one_mem' := ⟨IsIdempotentElem.one, (Ideal.ne_top_iff_one _).mp x.isPrime.ne_top⟩
  mul_mem' := fun ⟨ha, ha'⟩ ⟨hb, hb'⟩ =>
    ⟨ha.mul hb, fun h => (x.isPrime.mem_or_mem h).elim ha' hb'⟩

lemma mem_idemSubmonoid {e : A} : e ∈ idemSubmonoid x ↔ IsIdempotentElem e ∧ e ∉ x.asIdeal :=
  Iff.rfl

/-- **The component ring** of `A` at `x`. -/
abbrev CompRing : Type u := Localization (idemSubmonoid x)

lemma algebraMap_eq_one {e : A} (he : e ∈ idemSubmonoid x) :
    algebraMap A (CompRing x) e = 1 := by
  have hu := IsLocalization.map_units (CompRing x) (⟨e, he⟩ : idemSubmonoid x)
  have hi : IsIdempotentElem (algebraMap A (CompRing x) e) := he.1.map _
  exact hu.mul_left_cancel (by rw [mul_one]; exact hi)

theorem algebraMap_surjective : Function.Surjective (algebraMap A (CompRing x)) := by
  intro z
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (idemSubmonoid x) z
  refine ⟨a, ?_⟩
  have h := IsLocalization.mk'_spec (CompRing x) a s
  rw [algebraMap_eq_one x s.2, mul_one] at h
  exact h.symm

lemma algebraMap_eq_zero_iff (a : A) :
    algebraMap A (CompRing x) a = 0 ↔ ∃ e ∈ idemSubmonoid x, e * a = 0 := by
  rw [IsLocalization.map_eq_zero_iff (idemSubmonoid x)]
  exact ⟨fun ⟨m, hm⟩ => ⟨m, m.2, hm⟩, fun ⟨e, he, h⟩ => ⟨⟨e, he⟩, h⟩⟩

instance : Nontrivial (CompRing x) := by
  refine nontrivial_of_ne 1 0 fun h => ?_
  rw [← map_one (algebraMap A (CompRing x)), algebraMap_eq_zero_iff, ] at h
  obtain ⟨e, he, h⟩ := h
  rw [mul_one] at h
  exact he.2 (h ▸ x.asIdeal.zero_mem)

lemma one_sub_mem {e : A} (he : IsIdempotentElem e) (hx : e ∈ x.asIdeal) :
    1 - e ∈ idemSubmonoid x :=
  ⟨he.one_sub, fun h => (Ideal.ne_top_iff_one _).mp x.isPrime.ne_top (by
    simpa using x.asIdeal.add_mem hx h)⟩

/-- **The component ring has no nontrivial idempotents.** -/
theorem isIdempotentElem_iff {z : CompRing x} : IsIdempotentElem z ↔ z = 0 ∨ z = 1 := by
  refine ⟨fun hz => ?_, by rintro (rfl | rfl); exacts [.zero, .one]⟩
  obtain ⟨a, rfl⟩ := algebraMap_surjective x z
  have h0 : algebraMap A (CompRing x) (a * a - a) = 0 := by
    rw [map_sub, map_mul, hz.eq, sub_self]
  obtain ⟨e, he, hea⟩ := (algebraMap_eq_zero_iff x _).mp h0
  have hb : IsIdempotentElem (e * a) := by
    change e * a * (e * a) = e * a
    have : e * (a * a - a) = 0 := hea
    calc e * a * (e * a) = (e * e) * (a * a) := by ring
      _ = e * (a * a - a) + e * a := by rw [he.1.eq]; ring
      _ = e * a := by rw [this, zero_add]
  have hza : algebraMap A (CompRing x) (e * a) = algebraMap A (CompRing x) a := by
    rw [map_mul, algebraMap_eq_one x he, one_mul]
  by_cases hbx : e * a ∈ x.asIdeal
  · left
    have h1 := algebraMap_eq_one x (one_sub_mem x hb hbx)
    have : algebraMap A (CompRing x) ((1 - e * a) * (e * a)) = 0 := by
      rw [sub_mul, one_mul, hb.eq, sub_self, map_zero]
    rw [map_mul, h1, one_mul, hza] at this
    exact this
  · right
    rw [← hza]
    exact algebraMap_eq_one x ⟨hb, hbx⟩

instance connectedSpace : ConnectedSpace (PrimeSpectrum (CompRing x)) := by
  rw [connectedSpace_iff_clopen]
  refine ⟨inferInstance, fun s hs => ?_⟩
  obtain ⟨e, he, rfl⟩ := PrimeSpectrum.isClopen_iff.mp hs
  rcases (isIdempotentElem_iff x).mp he with rfl | rfl
  · left; rw [PrimeSpectrum.basicOpen_zero]; rfl
  · right; rw [PrimeSpectrum.basicOpen_one]; rfl

lemma isClopen_basicOpen {e : A} (he : IsIdempotentElem e) :
    IsClopen (PrimeSpectrum.basicOpen e : Set (PrimeSpectrum A)) :=
  PrimeSpectrum.isClopen_iff.mpr ⟨e, he, rfl⟩

lemma connectedComponent_subset_basicOpen {e : A} (he : e ∈ idemSubmonoid x) :
    connectedComponent x ⊆ PrimeSpectrum.basicOpen e :=
  (isClopen_basicOpen he.1).connectedComponent_subset he.2

lemma range_comap_eq :
    Set.range (PrimeSpectrum.comap (algebraMap A (CompRing x))) =
      {p | ∀ e ∈ idemSubmonoid x, e ∉ p.asIdeal} := by
  rw [PrimeSpectrum.localization_comap_range (CompRing x) (idemSubmonoid x)]
  ext p
  simp only [ Set.disjoint_left, SetLike.mem_coe]

theorem isEmbedding_comap :
    Topology.IsEmbedding (PrimeSpectrum.comap (algebraMap A (CompRing x))) :=
  PrimeSpectrum.localization_comap_isEmbedding (CompRing x) (idemSubmonoid x)

/-- **The spectrum of the component ring is the connected component.** -/
theorem range_comap :
    Set.range (PrimeSpectrum.comap (algebraMap A (CompRing x))) = connectedComponent x := by
  apply le_antisymm
  · refine (isPreconnected_range (isEmbedding_comap x).continuous).subset_connectedComponent ?_
    rw [range_comap_eq]
    exact fun e he => he.2
  · intro p hp
    rw [range_comap_eq]
    exact fun e he => connectedComponent_subset_basicOpen x he hp

/-- The component ring only depends on the connected component. -/
theorem idemSubmonoid_eq_of_mem {y : PrimeSpectrum A} (hy : y ∈ connectedComponent x) :
    idemSubmonoid y = idemSubmonoid x := by
  ext e
  refine ⟨fun he => ⟨he.1, ?_⟩, fun he => ⟨he.1, connectedComponent_subset_basicOpen x he hy⟩⟩
  have hx : x ∈ connectedComponent y := (connectedComponent_eq hy) ▸ mem_connectedComponent
  exact connectedComponent_subset_basicOpen y he hx

/-! ### The component ring as a filtered colimit of clopen localizations -/

/-- The idempotents not in `x`, ordered by `e ≤ f ↔ e * f = f` (i.e. `D(f) ⊆ D(e)`). -/
def Idem : Type u := idemSubmonoid x

instance : Preorder (Idem x) where
  le e f := (e.1 : A) * f.1 = f.1
  le_refl e := e.2.1.eq
  le_trans e f g hef hfg := by
    calc (e.1 : A) * g.1 = e.1 * (f.1 * g.1) := by rw [hfg]
      _ = g.1 := by rw [← mul_assoc, hef, hfg]

instance : IsDirected (Idem x) (· ≤ ·) where
  directed e f := ⟨⟨e.1 * f.1, mul_mem e.2 f.2⟩, by
    change (e.1 : A) * (e.1 * f.1) = e.1 * f.1; rw [← mul_assoc, e.2.1.eq], by
    change (f.1 : A) * (e.1 * f.1) = e.1 * f.1; rw [mul_left_comm, f.2.1.eq]⟩

instance : Nonempty (Idem x) := ⟨⟨1, one_mem _⟩⟩

lemma algebraMap_away_eq_one {e f : A} (h : e * f = f) :
    algebraMap A (Localization.Away f) e = 1 := by
  have hu : IsUnit (algebraMap A (Localization.Away f) f) := IsLocalization.Away.algebraMap_isUnit f
  apply hu.mul_right_cancel
  rw [← map_mul, h, one_mul]

lemma isUnit_away {e f : A} (h : e * f = f) : IsUnit (algebraMap A (Localization.Away f) e) := by
  rw [algebraMap_away_eq_one h]; exact isUnit_one

/-- The transition map `A_e ⟶ A_f` for `e ≤ f`. -/
def awayMap {e f : A} (h : e * f = f) : Localization.Away e →+* Localization.Away f :=
  Localization.awayLift (algebraMap A _) e (isUnit_away h)

lemma awayMap_comp {e f : A} (h : e * f = f) :
    (awayMap h).comp (algebraMap A (Localization.Away e)) = algebraMap A (Localization.Away f) :=
  IsLocalization.Away.lift_comp e (isUnit_away h)

lemma awayMap_algebraMap {e f : A} (h : e * f = f) (a : A) :
    awayMap h (algebraMap A _ a) = algebraMap A (Localization.Away f) a :=
  RingHom.congr_fun (awayMap_comp h) a

/-- The diagram `e ↦ A_e` of clopen localizations. -/
@[simps]
def diagram : Idem x ⥤ CommRingCat.{u} where
  obj e := CommRingCat.of (Localization.Away e.1)
  map {e f} h := CommRingCat.ofHom (awayMap (leOfHom h))
  map_id e := by
    ext1
    refine IsLocalization.ringHom_ext (Submonoid.powers e.1) ?_
    change (awayMap (e := e.1) (f := e.1) e.2.1.eq).comp (algebraMap A (Localization.Away e.1)) =
      (RingHom.id _).comp (algebraMap A (Localization.Away e.1))
    rw [awayMap_comp, RingHom.id_comp]
  map_comp {e f g} h h' := by
    ext1
    refine IsLocalization.ringHom_ext (Submonoid.powers e.1) ?_
    change (awayMap (e := e.1) (f := g.1) (leOfHom (h ≫ h'))).comp
        (algebraMap A (Localization.Away e.1)) =
      ((awayMap (leOfHom h')).comp (awayMap (leOfHom h))).comp (algebraMap A _)
    rw [RingHom.comp_assoc, awayMap_comp, awayMap_comp, awayMap_comp]

lemma isUnit_comp (e : Idem x) : IsUnit (algebraMap A (CompRing x) e.1) := by
  rw [algebraMap_eq_one x e.2]; exact isUnit_one

/-- The map `A_e ⟶ CompRing x`. -/
def toComp (e : Idem x) : Localization.Away e.1 →+* CompRing x :=
  Localization.awayLift (algebraMap A _) e.1 (isUnit_comp x e)

lemma toComp_comp (e : Idem x) :
    (toComp x e).comp (algebraMap A _) = algebraMap A (CompRing x) :=
  IsLocalization.Away.lift_comp e.1 (isUnit_comp x e)

lemma toComp_algebraMap (e : Idem x) (a : A) :
    toComp x e (algebraMap A _ a) = algebraMap A (CompRing x) a :=
  RingHom.congr_fun (toComp_comp x e) a

/-- The cocone of clopen localizations. -/
@[simps]
def cocone : Cocone (diagram x) where
  pt := CommRingCat.of (CompRing x)
  ι :=
    { app e := CommRingCat.ofHom (toComp x e)
      naturality {e f} h := by
        apply CommRingCat.hom_ext
        change (toComp x f).comp (awayMap (leOfHom h)) = (RingHom.id (CompRing x)).comp (toComp x e)
        refine IsLocalization.ringHom_ext (Submonoid.powers e.1) ?_
        rw [RingHom.comp_assoc, awayMap_comp, toComp_comp, RingHom.id_comp, toComp_comp] }

lemma away_surjective {e : A} (he : IsIdempotentElem e) :
    Function.Surjective (algebraMap A (Localization.Away e)) := by
  intro z
  obtain ⟨⟨a, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Submonoid.powers e) z
  obtain ⟨n, hn⟩ := s.2
  refine ⟨a, ?_⟩
  have h1 : algebraMap A (Localization.Away e) e = 1 := algebraMap_away_eq_one he.eq
  have h := IsLocalization.mk'_spec (Localization.Away e) a s
  rw [← hn] at h
  simp only [map_pow, h1, one_pow, mul_one] at h
  exact h.symm

/-- **`CompRing x` is the filtered colimit of the clopen localizations `A_e`.** -/
def isColimit : IsColimit (cocone x) := by
  haveI := reflectsColimit_of_reflectsIsomorphisms (diagram x) (forget CommRingCat.{u})
  refine isColimitOfReflects (forget CommRingCat.{u}) ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun z => ?_) (fun e a b hab => ?_)
  · obtain ⟨a, rfl⟩ := algebraMap_surjective x z
    exact ⟨⟨1, one_mem _⟩, (algebraMap A (Localization.Away (1 : A)) a : Localization.Away (1 : A)),
      (toComp_algebraMap x ⟨1, one_mem _⟩ a).symm⟩
  · obtain ⟨a, rfl⟩ := away_surjective e.2.1 a
    obtain ⟨b, rfl⟩ := away_surjective e.2.1 b
    have hab' : algebraMap A (CompRing x) (a - b) = 0 := by
      have : toComp x e (algebraMap A _ a) = toComp x e (algebraMap A _ b) := hab
      rw [toComp_algebraMap, toComp_algebraMap] at this
      rw [map_sub, this, sub_self]
    obtain ⟨m, hm, hmab⟩ := (algebraMap_eq_zero_iff x _).mp hab'
    let k : Idem x := ⟨e.1 * m, mul_mem e.2 hm⟩
    have hek : e ≤ k := by
      change (e.1 : A) * (e.1 * m) = e.1 * m; rw [← mul_assoc, e.2.1.eq]
    refine ⟨k, homOfLE hek, ?_⟩
    change awayMap hek (algebraMap A _ a) = awayMap hek (algebraMap A _ b)
    rw [awayMap_algebraMap, awayMap_algebraMap, ← sub_eq_zero, ← map_sub]
    have hmk : m * (e.1 * m) = e.1 * m := by rw [mul_left_comm, hm.1.eq]
    have h1 := algebraMap_away_eq_one (f := e.1 * m) hmk
    have : algebraMap A (Localization.Away (e.1 * m)) (m * (a - b)) = 0 := by
      rw [hmab, map_zero]
    rwa [map_mul, h1, one_mul] at this

end Component

end StableAdams.EtaleHomotopyType
