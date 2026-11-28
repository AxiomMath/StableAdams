module

public import StableAdams.RingTheory.Etale.ComponentRing.QuasiAcyclic
import Mathlib.Algebra.Category.Ring.FilteredColimits
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicGeometry.Limits.FilteredColimitDescent

@[expose] public section

/-!
# Component rings of ind-étale algebras are ind-étale

Let `B = colim_j F_j` be ind-étale over `A` (`IsIndEtale A B`), and `y ∈ Spec B`. The component
ring `CompRing y` is the filtered colimit of the étale `A`-algebras `(F_j)_f`, indexed by pairs
`(j, f)` with `f ∈ F_j` idempotent and its image an idempotent of `B` not in `y`
(`IndEtaleComp.Obj`). Hence **`isIndEtale_compRing`**.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits

namespace StableAdams.EtaleHomotopyType

namespace IndEtaleComp

variable {B : Type u} [CommRing B] {J : Type u} [SmallCategory J]
  (F : J ⥤ CommRingCat.{u}) (ι : ∀ j, F.obj j →+* B)
  (M : Submonoid B)

/-- Pairs `(j, f)` with `f` an idempotent of `F j` mapping into `M`. -/
structure Obj where
  j : J
  f : F.obj j
  idem : IsIdempotentElem f
  mem : ι j f ∈ M

variable {F ι M}

/-- Morphisms: transition maps under which `D(f')` lies in the image of `D(f)`. -/
abbrev Hom (X Y : Obj F ι M) : Type u := {u : X.j ⟶ Y.j // (F.map u).hom X.f * Y.f = Y.f}

instance : Category (Obj F ι M) where
  Hom := Hom
  id X := ⟨𝟙 X.j, by rw [F.map_id]; exact X.idem.eq⟩
  comp {X Y Z} u v := ⟨u.1 ≫ v.1, by
    have hu : (F.map u.1).hom X.f * Y.f = Y.f := u.2
    have hv : (F.map v.1).hom Y.f * Z.f = Z.f := v.2
    rw [F.map_comp, CommRingCat.comp_apply]
    calc (F.map v.1).hom ((F.map u.1).hom X.f) * Z.f
        = (F.map v.1).hom ((F.map u.1).hom X.f) * ((F.map v.1).hom Y.f * Z.f) := by rw [hv]
      _ = (F.map v.1).hom ((F.map u.1).hom X.f * Y.f) * Z.f := by rw [map_mul, mul_assoc]
      _ = Z.f := by rw [hu, hv]⟩
  id_comp u := Subtype.ext (Category.id_comp _)
  comp_id u := Subtype.ext (Category.comp_id _)
  assoc u v w := Subtype.ext (Category.assoc _ _ _)

lemma hom_cond {X Y : Obj F ι M} (u : X ⟶ Y) : (F.map u.1).hom X.f * Y.f = Y.f := u.2

variable (hι : ∀ {i j} (u : i ⟶ j) (x : F.obj i), ι j ((F.map u).hom x) = ι i x)
include hι

/-- **The index category is filtered.** -/
theorem isFiltered [IsFiltered J] (hcoeq : ∀ {i j} (u v : i ⟶ j), ∃ (k : J) (w : j ⟶ k), u ≫ w = v ≫ w) :
    IsFiltered (Obj F ι M) := by
  refine
    { nonempty := ⟨⟨IsFiltered.nonempty.some, 1, .one, by rw [map_one]; exact one_mem M⟩⟩
      cocone_objs := fun X Y => ?_
      cocone_maps := fun X Y u v => ?_ }
  · obtain ⟨k, a, b, -⟩ := IsFilteredOrEmpty.cocone_objs X.j Y.j
    let Z : Obj F ι M := ⟨k, (F.map a).hom X.f * (F.map b).hom Y.f, (X.idem.map _).mul (Y.idem.map _),
      by rw [map_mul, hι, hι]; exact mul_mem X.mem Y.mem⟩
    refine ⟨Z, ⟨a, ?_⟩, ⟨b, ?_⟩, trivial⟩
    · change _ * (_ * _) = _ * _
      rw [← mul_assoc, (X.idem.map (F.map a).hom).eq]
    · change _ * (_ * _) = _ * _
      rw [mul_left_comm, (Y.idem.map (F.map b).hom).eq]
  · obtain ⟨k, w, hw⟩ := hcoeq u.1 v.1
    let Z : Obj F ι M := ⟨k, (F.map w).hom Y.f, Y.idem.map _, by rw [hι]; exact Y.mem⟩
    refine ⟨Z, ⟨w, (Y.idem.map (F.map w).hom).eq⟩, Subtype.ext hw⟩

omit hι in
lemma unit_map {X Y : Obj F ι M} (u : X ⟶ Y) :
    IsUnit ((algebraMap (F.obj Y.j) (Localization.Away Y.f)).comp (F.map u.1).hom X.f) := by
  rw [RingHom.comp_apply, Component.algebraMap_away_eq_one (hom_cond u)]; exact isUnit_one

/-- The transition maps `(F_j)_f ⟶ (F_k)_g`. -/
def gmap {X Y : Obj F ι M} (u : X ⟶ Y) : Localization.Away X.f →+* Localization.Away Y.f :=
  Localization.awayLift _ X.f (unit_map u)

omit hι in
lemma gmap_comp {X Y : Obj F ι M} (u : X ⟶ Y) :
    (gmap u).comp (algebraMap _ (Localization.Away X.f)) =
      (algebraMap (F.obj Y.j) (Localization.Away Y.f)).comp (F.map u.1).hom :=
  IsLocalization.Away.lift_comp X.f (unit_map u)

omit hι in
lemma gmap_id (X : Obj F ι M) : gmap (𝟙 X) = RingHom.id _ := by
  refine IsLocalization.ringHom_ext (Submonoid.powers X.f) ?_
  rw [gmap_comp, RingHom.id_comp]
  change (algebraMap _ _).comp (F.map (𝟙 X.j)).hom = _
  rw [F.map_id]; rfl

omit hι in
lemma gmap_comp_eq {X Y Z : Obj F ι M} (u : X ⟶ Y) (v : Y ⟶ Z) :
    gmap (u ≫ v) = (gmap v).comp (gmap u) := by
  refine IsLocalization.ringHom_ext (Submonoid.powers X.f) ?_
  rw [RingHom.comp_assoc, gmap_comp, gmap_comp, ← RingHom.comp_assoc, gmap_comp,
    RingHom.comp_assoc]
  change (algebraMap _ _).comp (F.map (u.1 ≫ v.1)).hom = _
  rw [F.map_comp]; rfl

omit hι in
/-- The diagram of étale stages `(F_j)_f`. -/
def diagram : Obj F ι M ⥤ CommRingCat.{u} where
  obj X := CommRingCat.of (Localization.Away X.f)
  map u := CommRingCat.ofHom (gmap u)
  map_id X := by apply CommRingCat.hom_ext; exact gmap_id X
  map_comp u v := by apply CommRingCat.hom_ext; exact gmap_comp_eq u v

section Comp

variable (y : PrimeSpectrum B)

omit hι in
lemma unit_cone (X : Obj F ι (Component.idemSubmonoid y)) :
    IsUnit ((algebraMap B (Component.CompRing y)).comp (ι X.j) X.f) := by
  rw [RingHom.comp_apply, Component.algebraMap_eq_one y X.mem]; exact isUnit_one

/-- The maps `(F_j)_f ⟶ CompRing y`. -/
def coneMap (X : Obj F ι (Component.idemSubmonoid y)) :
    Localization.Away X.f →+* Component.CompRing y :=
  Localization.awayLift _ X.f (unit_cone y X)

omit hι in
lemma coneMap_comp (X : Obj F ι (Component.idemSubmonoid y)) :
    (coneMap y X).comp (algebraMap _ (Localization.Away X.f)) =
      (algebraMap B (Component.CompRing y)).comp (ι X.j) :=
  IsLocalization.Away.lift_comp X.f (unit_cone y X)

/-- The cocone to the component ring. -/
def cocone : Cocone (diagram (F := F) (ι := ι) (M := Component.idemSubmonoid y)) where
  pt := CommRingCat.of (Component.CompRing y)
  ι :=
    { app X := CommRingCat.ofHom (coneMap y X)
      naturality X Y u := by
        apply CommRingCat.hom_ext
        change (coneMap y Y).comp (gmap u) = (RingHom.id (Component.CompRing y)).comp (coneMap y X)
        refine IsLocalization.ringHom_ext (Submonoid.powers X.f) ?_
        rw [RingHom.comp_assoc, gmap_comp, ← RingHom.comp_assoc, coneMap_comp, RingHom.id_comp,
          coneMap_comp]
        ext x
        exact congrArg (algebraMap B (Component.CompRing y)) (hι u.1 x) }

variable (hstage : ∀ b : B, ∃ (j : J) (x : F.obj j), ι j x = b)
  (heq : ∀ (j : J) (x x' : F.obj j), ι j x = ι j x' → ∃ (k : J) (u : j ⟶ k),
    (F.map u).hom x = (F.map u).hom x')
  (hcoeq : ∀ {i j : J} (u v : i ⟶ j), ∃ (k : J) (w : j ⟶ k), u ≫ w = v ≫ w)

include hstage heq hcoeq in
/-- **The component ring is the filtered colimit of the étale stages `(F_j)_f`.** -/
def isColimit [IsFiltered J] : IsColimit (cocone (F := F) (ι := ι) (hι := hι) (y := y)) := by
  haveI := isFiltered (M := Component.idemSubmonoid y) hι hcoeq
  haveI := reflectsColimit_of_reflectsIsomorphisms
    (diagram (F := F) (ι := ι) (M := Component.idemSubmonoid y)) (forget CommRingCat.{u})
  refine isColimitOfReflects (forget CommRingCat.{u}) ?_
  refine Types.FilteredColimit.isColimitOf' _ _ (fun (z : Component.CompRing y) => ?_)
    (fun X x x' hxx => ?_)
  · obtain ⟨b, rfl⟩ := Component.algebraMap_surjective y z
    obtain ⟨j, x, rfl⟩ := hstage b
    let X₀ : Obj F ι (Component.idemSubmonoid y) :=
      ⟨j, 1, .one, by rw [map_one]; exact one_mem _⟩
    refine ⟨X₀, (algebraMap _ (Localization.Away X₀.f) x : Localization.Away X₀.f), ?_⟩
    change _ = coneMap y X₀ (algebraMap _ _ x)
    exact (RingHom.congr_fun (coneMap_comp y X₀) x).symm
  · obtain ⟨c, rfl⟩ := Component.away_surjective X.idem x
    obtain ⟨c', rfl⟩ := Component.away_surjective X.idem x'
    have hcc : coneMap y X (algebraMap _ _ c) = coneMap y X (algebraMap _ _ c') := hxx
    rw [← RingHom.comp_apply, coneMap_comp, ← RingHom.comp_apply, coneMap_comp] at hcc
    have h0 : algebraMap B (Component.CompRing y) (ι X.j (c - c')) = 0 := by
      rw [map_sub, map_sub, sub_eq_zero]; exact hcc
    obtain ⟨m, hm, hmc⟩ := (Component.algebraMap_eq_zero_iff y _).mp h0
    obtain ⟨k, g, rfl⟩ := hstage m
    obtain ⟨l, a, b, -⟩ := IsFilteredOrEmpty.cocone_objs X.j k
    let g' := (F.map b).hom g
    let d := (F.map a).hom (c - c')
    have hg' : ι l g' = ι k g := hι b g
    have hd : ι l d = ι X.j (c - c') := hι a _
    obtain ⟨l₁, w₁, hw₁⟩ := heq l (g' * g') g' (by rw [map_mul, hg']; exact hm.1.eq)
    obtain ⟨n, w₂, hw₂⟩ := heq l₁ ((F.map w₁).hom (g' * d)) 0 (by
      rw [hι, map_mul, hg', hd, map_zero]; exact hmc)
    let w : X.j ⟶ n := a ≫ w₁ ≫ w₂
    let gn := (F.map (w₁ ≫ w₂)).hom g'
    have hgn : IsIdempotentElem gn := by
      change (F.map (w₁ ≫ w₂)).hom g' * (F.map (w₁ ≫ w₂)).hom g' = (F.map (w₁ ≫ w₂)).hom g'
      rw [← map_mul]
      simp only [F.map_comp, CommRingCat.comp_apply]
      rw [hw₁]
    have hgnd : gn * (F.map w).hom (c - c') = 0 := by
      have : (F.map w).hom (c - c') = (F.map (w₁ ≫ w₂)).hom d := by
        change (F.map (a ≫ w₁ ≫ w₂)).hom (c - c') = _
        rw [F.map_comp, CommRingCat.comp_apply]
      rw [this, ← map_mul, F.map_comp, CommRingCat.comp_apply, hw₂, map_zero]
    let Y : Obj F ι (Component.idemSubmonoid y) :=
      ⟨n, (F.map w).hom X.f * gn, (X.idem.map _).mul hgn, by
        rw [map_mul, hι]
        refine mul_mem X.mem ?_
        change ι n ((F.map (w₁ ≫ w₂)).hom g') ∈ _
        rw [hι, hg']; exact hm⟩
    let mor : X ⟶ Y := ⟨w, by
      change _ * (_ * _) = _ * _
      rw [← mul_assoc, (X.idem.map (F.map w).hom).eq]⟩
    refine ⟨Y, mor, ?_⟩
    change gmap mor (algebraMap _ _ c) = gmap mor (algebraMap _ _ c')
    rw [← RingHom.comp_apply, gmap_comp, ← RingHom.comp_apply, gmap_comp, ← sub_eq_zero,
      ← map_sub]
    change algebraMap (F.obj n) (Localization.Away Y.f) ((F.map w).hom (c - c')) = 0
    rw [← one_mul (algebraMap (F.obj n) (Localization.Away Y.f) _),
      ← Component.algebraMap_away_eq_one Y.idem.eq, ← map_mul]
    change algebraMap _ _ ((F.map w).hom X.f * gn * (F.map w).hom (c - c')) = 0
    rw [mul_assoc, hgnd, mul_zero, map_zero]

end Comp

end IndEtaleComp

open IndEtaleComp in
/-- **Component rings of ind-étale algebras are ind-étale.** -/
theorem isIndEtale_compRing {A B : Type u} [CommRing A] [CommRing B] [Algebra A B]
    (h : IsIndEtale A B) (y : PrimeSpectrum B) : IsIndEtale A (Component.CompRing y) := by
  obtain ⟨J, hJ₁, hJ₂, F, α, e, hαe, hαc, hαB⟩ := h
  let := hJ₁
  have := hJ₂
  let ι : ∀ j, F.obj j →+* B := fun j => (colimit.ι F j ≫ e.hom).hom
  have hι : ∀ {i j} (u : i ⟶ j) (x : F.obj i), ι j ((F.map u).hom x) = ι i x := fun u x => by
    change (colimit.ι F _ ≫ e.hom).hom ((F.map u).hom x) = (colimit.ι F _ ≫ e.hom).hom x
    rw [← CommRingCat.comp_apply, ← Category.assoc, colimit.w]
  have hstage : ∀ b : B, ∃ (j : J) (x : F.obj j), ι j x = b := fun b => by
    obtain ⟨j, x, hx⟩ := ColimitDescent.exists_stage F (e.inv.hom b)
    refine ⟨j, x, ?_⟩
    change e.hom.hom ((colimit.ι F j).hom x) = b
    change e.hom.hom (ColimitDescent.ιc F j x) = b
    rw [hx, ← CommRingCat.comp_apply, e.inv_hom_id]; rfl
  have heq : ∀ (j : J) (x x' : F.obj j), ι j x = ι j x' → ∃ (k : J) (u : j ⟶ k),
      (F.map u).hom x = (F.map u).hom x' := fun j x x' hxx => by
    refine ColimitDescent.exists_eq_of_eq F ?_
    have h1 : ∀ z : (colimit F : CommRingCat.{u}), e.inv.hom (e.hom.hom z) = z := fun z => by
      rw [← CommRingCat.comp_apply, e.hom_inv_id]; rfl
    have := congrArg e.inv.hom hxx
    change e.inv.hom (e.hom.hom ((colimit.ι F j).hom x)) =
      e.inv.hom (e.hom.hom ((colimit.ι F j).hom x')) at this
    rw [h1, h1] at this
    exact this
  have hcoeq : ∀ {i j : J} (u v : i ⟶ j), ∃ (k : J) (w : j ⟶ k), u ≫ w = v ≫ w :=
    fun u v => let ⟨k, w, hw⟩ := IsFilteredOrEmpty.cocone_maps u v; ⟨k, w, hw⟩
  have := isFiltered (M := Component.idemSubmonoid y) hι hcoeq
  let G := diagram (F := F) (ι := ι) (M := Component.idemSubmonoid y)
  have hc := isColimit (hι := hι) (y := y) hstage heq hcoeq
  have hιB : ∀ j, α j ≫ CommRingCat.ofHom (ι j) = CommRingCat.ofHom (algebraMap A B) :=
    fun j => hαB j
  let β : ∀ X, CommRingCat.of A ⟶ G.obj X := fun X =>
    α X.j ≫ (CommRingCat.ofHom (algebraMap (F.obj X.j) (Localization.Away X.f)) :
      F.obj X.j ⟶ G.obj X)
  refine ⟨Obj F ι (Component.idemSubmonoid y), inferInstance, inferInstance, G, β,
    (colimit.isColimit G).coconePointUniqueUpToIso hc, fun X => ?_, fun {X Y} u => ?_,
    fun X => ?_⟩
  · exact RingHom.Etale.stableUnderComposition _ _ (hαe X.j)
      ((RingHom.etale_algebraMap (R := F.obj X.j) (S := Localization.Away X.f)).mpr inferInstance)
  · apply CommRingCat.hom_ext
    change (gmap u).comp ((algebraMap _ (Localization.Away X.f)).comp (α X.j).hom) =
      (algebraMap _ (Localization.Away Y.f)).comp (α Y.j).hom
    rw [← RingHom.comp_assoc, gmap_comp, RingHom.comp_assoc, ← hαc u.1]
    rfl
  · have hX : colimit.ι G X ≫ ((colimit.isColimit G).coconePointUniqueUpToIso hc).hom =
        (cocone (hι := hι) y).ι.app X := (colimit.isColimit G).comp_coconePointUniqueUpToIso_hom hc X
    refine (congrArg (β X ≫ ·) hX).trans ?_
    apply CommRingCat.hom_ext
    change (coneMap y X).comp ((algebraMap _ (Localization.Away X.f)).comp (α X.j).hom) = _
    rw [← RingHom.comp_assoc, coneMap_comp, RingHom.comp_assoc]
    have := congrArg CommRingCat.Hom.hom (hιB X.j)
    change (ι X.j).comp (α X.j).hom = algebraMap A B at this
    rw [this, ← IsScalarTower.algebraMap_eq]
    rfl

end StableAdams.EtaleHomotopyType
