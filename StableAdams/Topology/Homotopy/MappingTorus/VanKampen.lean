module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import StableAdams.Topology.Homotopy.MappingTorus.Basic
import Mathlib.Tactic.TypeStar
import StableAdams.Topology.Homotopy.MappingTorus.Collapse
import TauCeti.AlgebraicTopology.FundamentalGroupoid.Pushout

@[expose] public section

/-!
# The collapse on the fundamental groupoid

Compare the two-set van Kampen pushouts for a mapping torus and for the torus of a point.
The common basepoints include one in each of the two disjoint overlap strips.
-/

open Set Topology unitInterval CategoryTheory Limits
open TauCeti (FundamentalGroupoidOn isPushout_fundamentalGroupoidOn)

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus

universe u

private def isoOfFunctor {G H : Type u} [Groupoid.{u} G] [Groupoid.{u} H]
    (F : G ⥤ H) [F.IsIso] : Grpd.of G ≅ Grpd.of H where
  hom := F
  inv := F.strictInv
  hom_inv_id := F.asIsomorphism.unit_eq.symm
  inv_hom_id := F.asIsomorphism.counit_eq

/-- A commuting comparison of pushouts is invertible if all three span maps are invertible. -/
private theorem isIso_of_pushout_comparison {C : Type*} [Category* C]
    {Z L R P Z' L' R' P' : C}
    {a : Z ⟶ L} {b : Z ⟶ R} {l : L ⟶ P} {r : R ⟶ P}
    {a' : Z' ⟶ L'} {b' : Z' ⟶ R'} {l' : L' ⟶ P'} {r' : R' ⟶ P'}
    (h : IsPushout a b l r) (h' : IsPushout a' b' l' r')
    (z : Z ≅ Z') (s : L ≅ L') (t : R ≅ R') (p : P ⟶ P')
    (ha : a ≫ s.hom = z.hom ≫ a') (hb : b ≫ t.hom = z.hom ≫ b')
    (hl : l ≫ p = s.hom ≫ l') (hr : r ≫ p = t.hom ≫ r') : IsIso p := by
  have w : a' ≫ s.inv ≫ l = b' ≫ t.inv ≫ r := by
    rw [← cancel_epi z.hom, ← Category.assoc z.hom, ← Category.assoc z.hom, ← ha, ← hb]
    simpa only [Category.assoc, Iso.hom_inv_id_assoc] using h.w
  let q := h'.desc (s.inv ≫ l) (t.inv ≫ r) w
  have ql : l' ≫ q = s.inv ≫ l := h'.inl_desc _ _ _
  have qr : r' ≫ q = t.inv ≫ r := h'.inr_desc _ _ _
  refine ⟨⟨q, h.hom_ext ?_ ?_, h'.hom_ext ?_ ?_⟩⟩
  · simp [← Category.assoc l, hl, ql]
  · simp [← Category.assoc r, hr, qr]
  · simp [← Category.assoc l', ql, Category.assoc s.inv, hl]
  · simp [← Category.assoc r', qr, Category.assoc t.inv, hr]

section CoverComparison

variable {M N : Type u} [TopologicalSpace M] [TopologicalSpace N]
variable (g : C(M, N)) {S : Set M} {T : Set N} (hg : MapsTo g S T)
variable {U : Set M} {U' : Set N} (hU : ∀ x, g x ∈ U' ↔ x ∈ U)

private def subMap : C(U, U') where
  toFun x := ⟨g x, (hU x).2 x.property⟩
  continuous_toFun := (g.continuous.comp continuous_subtype_val).subtype_mk _

private abbrev pieceMap :
    FundamentalGroupoidOn (Subtype.val ⁻¹' S : Set U) ⥤
      FundamentalGroupoidOn (Subtype.val ⁻¹' T : Set U') :=
  FundamentalGroupoidOn.map (subMap g hU) (fun _ hx => hg hx)

private theorem pieceMap_bijective (hinj : InjOn g S) (hsurj : SurjOn g S T) :
    Function.Bijective (pieceMap g hg hU).obj := by
  constructor
  · intro x y e
    exact Subtype.ext (Subtype.ext (hinj x.property y.property
      (congrArg (fun z => z.val.val) e)))
  · intro y
    obtain ⟨x, hx, he⟩ := hsurj y.property
    exact ⟨⟨⟨x, (hU x).1 (he.symm ▸ y.val.property)⟩, hx⟩,
      Subtype.ext (Subtype.ext he)⟩

private theorem pieceMap_isIso [SimplyConnectedSpace U] [SimplyConnectedSpace U']
    (hinj : InjOn g S) (hsurj : SurjOn g S T) : (pieceMap g hg hU).IsIso where
  bijective_obj := pieceMap_bijective g hg hU hinj hsurj
  faithful := ⟨fun _ => Subsingleton.elim _ _⟩
  full := ⟨fun {x y} _ => ⟨InducedCategory.homMk
    ⟦PathConnectedSpace.somePath (x.val : U) y.val⟧, Subsingleton.elim _ _⟩⟩

private theorem pieceMap_natural {V : Set M} {V' : Set N} (hV : ∀ x, g x ∈ V' ↔ x ∈ V)
    (hs : U ⊆ V) (hs' : U' ⊆ V') :
    FundamentalGroupoidOn.map (ContinuousMap.inclusion hs) (fun _ h => h) ⋙
      pieceMap g hg hV = pieceMap g hg hU ⋙
        FundamentalGroupoidOn.map (ContinuousMap.inclusion hs') (fun _ h => h) := by
  exact (FundamentalGroupoidOn.map_comp (subMap g hV) (ContinuousMap.inclusion hs)
    (fun _ h => hg h) (fun _ h => h)).symm.trans
      (FundamentalGroupoidOn.map_comp (ContinuousMap.inclusion hs') (subMap g hU)
        (fun _ h => h) (fun _ h => hg h))

private theorem pieceMap_natural_total :
    FundamentalGroupoidOn.map (ContinuousMap.subtypeVal U) (fun _ h => h) ⋙
      FundamentalGroupoidOn.map g hg = pieceMap g hg hU ⋙
        FundamentalGroupoidOn.map (ContinuousMap.subtypeVal U') (fun _ h => h) := by
  exact (FundamentalGroupoidOn.map_comp g (ContinuousMap.subtypeVal U) hg
    (fun _ h => h)).symm.trans
      (FundamentalGroupoidOn.map_comp (ContinuousMap.subtypeVal U') (subMap g hU)
        (fun _ h => h) (fun _ h => hg h))

private theorem path_mem_left {A B : Set M} {x y : M} (hA : IsOpen A) (hB : IsOpen B)
    (hAB : Disjoint A B) (hx : x ∈ A) (p : Path x y) (hp : ∀ t, p t ∈ A ∪ B) :
    ∀ t, p t ∈ A := by
  have h := (isPreconnected_range p.continuous).subset_left_of_subset_union hA hB hAB
    (show range p ⊆ A ∪ B by rintro _ ⟨t, rfl⟩; exact hp t)
    (show (range p ∩ A).Nonempty from ⟨x, ⟨0, p.source⟩, hx⟩)
  exact fun t => h (mem_range_self t)

private theorem union_hom_subsingleton {A B : Set M}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    [SimplyConnectedSpace A] [SimplyConnectedSpace B] (x y : ↥(A ∪ B)) :
    Subsingleton (Path.Homotopic.Quotient x y) := by
  constructor
  intro p q
  induction p using Path.Homotopic.Quotient.ind with
  | mk p =>
    induction q using Path.Homotopic.Quotient.ind with
    | mk q =>
      apply Quotient.sound
      have aux {D E : Set M} (hD : IsOpen D) (hE : IsOpen E) (hDE : Disjoint D E)
          [SimplyConnectedSpace D] (hUnion : A ∪ B = D ∪ E) (hx : x.val ∈ D) :
          p.Homotopic q := by
        have inside (r : Path x y) : ∀ t, (r t).val ∈ D := path_mem_left hD hE hDE hx
          (r.map continuous_subtype_val) (fun t => hUnion ▸ (r t).property)
        have hy : y.val ∈ D := by simpa using inside p 1
        let restrict (r : Path x y) : Path (⟨x.val, hx⟩ : D) ⟨y.val, hy⟩ :=
          ⟨⟨fun t => ⟨(r t).val, inside r t⟩,
            (continuous_subtype_val.comp r.continuous).subtype_mk _⟩,
            Subtype.ext (congrArg (fun z : ↥(A ∪ B) => z.val) r.source),
            Subtype.ext (congrArg (fun z : ↥(A ∪ B) => z.val) r.target)⟩
        have hsub : D ⊆ A ∪ B := hUnion.symm ▸ subset_union_left
        let incl := ContinuousMap.inclusion hsub
        have eq (r : Path x y) : (restrict r).map incl.continuous = r :=
          Path.ext (funext fun _ => Subtype.ext rfl)
        have hh := (SimplyConnectedSpace.paths_homotopic (restrict p) (restrict q)).map incl
        change ((restrict p).map incl.continuous).Homotopic ((restrict q).map incl.continuous) at hh
        exact (eq p) ▸ (eq q) ▸ hh
      exact x.property.elim (aux hA hB hAB rfl) (aux hB hA hAB.symm (union_comm _ _))

private theorem pieceMap_overlap_isIso {A B : Set M} {A' B' : Set N}
    (hA : IsOpen A) (hB : IsOpen B) (hAB : Disjoint A B)
    (hA' : IsOpen A') (hB' : IsOpen B') (hAB' : Disjoint A' B')
    [SimplyConnectedSpace A] [SimplyConnectedSpace B]
    [SimplyConnectedSpace A'] [SimplyConnectedSpace B']
    (hgA : ∀ x, g x ∈ A' ↔ x ∈ A) (hgB : ∀ x, g x ∈ B' ↔ x ∈ B)
    (hinj : InjOn g S) (hsurj : SurjOn g S T) :
    (pieceMap g hg (U := A ∪ B) (U' := A' ∪ B')
      (fun x => or_congr (hgA x) (hgB x))).IsIso := by
  refine ⟨?_, ?_, pieceMap_bijective g hg _ hinj hsurj⟩
  · constructor
    intro x y p q _
    exact InducedCategory.hom_ext ((union_hom_subsingleton hA hB hAB x.val y.val).elim p.hom q.hom)
  · constructor
    intro x y q
    have aux {D E : Set M} {D' E' : Set N}
        (hD' : IsOpen D') (hE' : IsOpen E') (hD'E' : Disjoint D' E')
        [SimplyConnectedSpace D]
        (hUnion : A ∪ B = D ∪ E) (hUnion' : A' ∪ B' = D' ∪ E')
        (hgD : ∀ z, g z ∈ D' ↔ z ∈ D) (hx : x.val.val ∈ D) :
        Nonempty (Path x.val y.val) := by
      let q₀ : Path _ _ := q.hom.out
      have hq : ∀ t, (q₀ t).val ∈ D' := path_mem_left hD' hE' hD'E' ((hgD _).2 hx)
        (q₀.map continuous_subtype_val) (fun t => hUnion' ▸ (q₀ t).property)
      have hy' : g y.val.val ∈ D' := by
        have h := hq 1
        rw [q₀.target] at h
        exact h
      have hy := (hgD _).1 hy'
      let hsub : D ⊆ A ∪ B := hUnion.symm ▸ subset_union_left
      exact ⟨(PathConnectedSpace.somePath (⟨x.val.val, hx⟩ : D) ⟨y.val.val, hy⟩).map
        (continuous_inclusion hsub)⟩
    obtain ⟨p⟩ := x.val.property.elim (aux hA' hB' hAB' rfl rfl hgA)
      (aux hB' hA' hAB'.symm (union_comm _ _) (union_comm _ _) hgB)
    exact ⟨InducedCategory.homMk ⟦p⟧, InducedCategory.hom_ext
      ((union_hom_subsingleton hA' hB' hAB' _ _).elim _ _)⟩

private theorem coverMap_isIso {V : Set M} {V' : Set N} (hV : ∀ x, g x ∈ V' ↔ x ∈ V)
    (hCover : interior U ∪ interior V = univ) (hCover' : interior U' ∪ interior V' = univ)
    (hS₁ : ∀ x ∈ U, ∃ y ∈ S, JoinedIn U x y) (hS₂ : ∀ x ∈ V, ∃ y ∈ S, JoinedIn V x y)
    (hS₁₂ : ∀ x ∈ U ∩ V, ∃ y ∈ S, JoinedIn (U ∩ V) x y)
    (hT₁ : ∀ x ∈ U', ∃ y ∈ T, JoinedIn U' x y) (hT₂ : ∀ x ∈ V', ∃ y ∈ T, JoinedIn V' x y)
    (hT₁₂ : ∀ x ∈ U' ∩ V', ∃ y ∈ T, JoinedIn (U' ∩ V') x y)
    [(pieceMap g hg hU).IsIso] [(pieceMap g hg hV).IsIso]
    [(pieceMap g hg (U := U ∩ V) (U' := U' ∩ V') (fun x => and_congr (hU x) (hV x))).IsIso] :
    IsIso (C := Grpd.{u, u}) (X := Grpd.of (FundamentalGroupoidOn S))
      (Y := Grpd.of (FundamentalGroupoidOn T)) (FundamentalGroupoidOn.map g hg) := by
  exact isIso_of_pushout_comparison
    (isPushout_fundamentalGroupoidOn hS₁ hS₂ hS₁₂ hCover)
    (isPushout_fundamentalGroupoidOn hT₁ hT₂ hT₁₂ hCover')
    (isoOfFunctor (pieceMap g hg (fun x => and_congr (hU x) (hV x))))
    (isoOfFunctor (pieceMap g hg hU)) (isoOfFunctor (pieceMap g hg hV))
    (FundamentalGroupoidOn.map g hg)
    (pieceMap_natural g hg _ hU inter_subset_left inter_subset_left)
    (pieceMap_natural g hg _ hV inter_subset_right inter_subset_right)
    (pieceMap_natural_total g hg hU) (pieceMap_natural_total g hg hV)

end CoverComparison

variable {X : Type u} [TopologicalSpace X] (f : C(X, X))

private def leftT : I := ⟨1 / 6, by constructor <;> norm_num⟩
private def rightT : I := ⟨5 / 6, by constructor <;> norm_num⟩

private def basepoints (x : X) : Set (Torus f) :=
  {vertex f x, cylinder f (leftT, x), cylinder f (rightT, x)}

private theorem left_mem (x : X) : cylinder f (leftT, x) ∈ strip f 0 (1 / 3) :=
  ⟨(leftT, x), by change 0 < (1 / 6 : ℝ) ∧ (1 / 6 : ℝ) < 1 / 3; constructor <;> norm_num, rfl⟩

private theorem right_mem (x : X) : cylinder f (rightT, x) ∈ strip f (2 / 3) 1 :=
  ⟨(rightT, x), by change (2 / 3 : ℝ) < 5 / 6 ∧ (5 / 6 : ℝ) < 1; constructor <;> norm_num, rfl⟩

private theorem basepoints_inj (x : X) : InjOn (toPointTorus f) (basepoints f x) := by
  have notVertex {t : I} (h₀ : (0 : ℝ) < t) (h₁ : (t : ℝ) < 1) :
      vertex (pointId.{u}) PUnit.unit ≠ cylinder pointId (t, PUnit.unit) :=
    not_vertex_of_interior _ (ne_of_gt (show (0 : I) < t from h₀))
      (ne_of_lt (show t < (1 : I) from h₁)) _ _
  have leftNe := notVertex (t := leftT) (by change (0 : ℝ) < 1 / 6; norm_num)
    (by change (1 / 6 : ℝ) < 1; norm_num)
  have rightNe := notVertex (t := rightT) (by change (0 : ℝ) < 5 / 6; norm_num)
    (by change (5 / 6 : ℝ) < 1; norm_num)
  have lrNe : cylinder (pointId.{u}) (leftT, PUnit.unit) ≠ cylinder pointId (rightT, PUnit.unit) :=
    fun e => disjoint_left.1 (disjoint_strips pointId) (e ▸ left_mem pointId PUnit.unit)
      (right_mem pointId PUnit.unit)
  intro y hy z hz e
  rcases hy with (rfl | rfl | rfl) <;> rcases hz with (rfl | rfl | rfl) <;>
    simp_all only [toPointTorus_vertex, toPointTorus_cylinder, ne_eq, eq_comm]

private theorem basepoints_mapsTo (x : X) :
    MapsTo (toPointTorus f) (basepoints f x) (basepoints (pointId.{u}) PUnit.unit) := by
  rintro _ (rfl | rfl | rfl) <;> simp [basepoints]

private theorem basepoints_surj (x : X) :
    SurjOn (toPointTorus f) (basepoints f x) (basepoints (pointId.{u}) PUnit.unit) := by
  rintro _ (rfl | rfl | rfl)
  · exact ⟨vertex f x, by simp [basepoints], rfl⟩
  · exact ⟨cylinder f (leftT, x), by simp [basepoints], rfl⟩
  · exact ⟨cylinder f (rightT, x), by simp [basepoints], rfl⟩

private theorem cover_eq : interior (seamOpen f) ∪ interior (interiorOpen f) = univ := by
  rw [(isOpen_seamOpen f).interior_eq, (isOpen_interiorOpen f).interior_eq,
    seamOpen_union_interiorOpen]

private theorem basepoints_meet [SimplyConnectedSpace X] (x : X) :
    (∀ z ∈ seamOpen f, ∃ y ∈ basepoints f x, JoinedIn (seamOpen f) z y) ∧
    (∀ z ∈ interiorOpen f, ∃ y ∈ basepoints f x, JoinedIn (interiorOpen f) z y) ∧
    (∀ z ∈ seamOpen f ∩ interiorOpen f,
      ∃ y ∈ basepoints f x, JoinedIn (seamOpen f ∩ interiorOpen f) z y) := by
  let : SimplyConnectedSpace (seamOpen f) := (seamOpenEquiv f).simplyConnectedSpace
  let : SimplyConnectedSpace (interiorOpen f) := interiorOpen_eq_strip f ▸
    strip_simplyConnected f le_rfl zero_lt_one le_rfl
  let : SimplyConnectedSpace (strip f 0 (1 / 3)) :=
    strip_simplyConnected f le_rfl (by norm_num) (by norm_num)
  let : SimplyConnectedSpace (strip f (2 / 3) 1) :=
    strip_simplyConnected f (by norm_num) (by norm_num) le_rfl
  have joined {s : Set (Torus f)} [PathConnectedSpace s] {a b : Torus f} (ha : a ∈ s) (hb : b ∈ s) :
      JoinedIn s a b := (joinedIn_iff_joined ha hb).2
        ⟨PathConnectedSpace.somePath (⟨a, ha⟩ : s) (⟨b, hb⟩ : s)⟩
  have hl : strip f 0 (1 / 3) ⊆ seamOpen f ∩ interiorOpen f :=
    (inter_eq_strips f).symm ▸ subset_union_left
  have hr : strip f (2 / 3) 1 ⊆ seamOpen f ∩ interiorOpen f :=
    (inter_eq_strips f).symm ▸ subset_union_right
  refine ⟨fun z hz => ⟨vertex f x, by simp [basepoints], joined hz (vertex_mem_seamOpen f x)⟩,
    fun z hz => ⟨cylinder f (leftT, x), by simp [basepoints], joined hz (hl (left_mem f x)).2⟩, ?_⟩
  intro z hz
  rcases inter_eq_strips f ▸ hz with h | h
  · exact ⟨cylinder f (leftT, x), by simp [basepoints], (joined h (left_mem f x)).mono hl⟩
  · exact ⟨cylinder f (rightT, x), by simp [basepoints], (joined h (right_mem f x)).mono hr⟩

private theorem toPointTorus_groupoid_isIso [SimplyConnectedSpace X] (x : X) :
    IsIso (C := Grpd.{u, u})
      (X := Grpd.of (FundamentalGroupoidOn (basepoints f x)))
      (Y := Grpd.of (FundamentalGroupoidOn (basepoints (pointId.{u}) PUnit.unit)))
      (FundamentalGroupoidOn.map (toPointTorus f) (basepoints_mapsTo f x)) := by
  have pieceInstances {Y : Type u} [TopologicalSpace Y] [SimplyConnectedSpace Y] (g : C(Y, Y)) :
      SimplyConnectedSpace (seamOpen g) ∧ SimplyConnectedSpace (interiorOpen g) ∧
        SimplyConnectedSpace (strip g 0 (1 / 3)) ∧ SimplyConnectedSpace (strip g (2 / 3) 1) :=
    ⟨(seamOpenEquiv g).simplyConnectedSpace,
      interiorOpen_eq_strip g ▸ strip_simplyConnected g le_rfl zero_lt_one le_rfl,
      strip_simplyConnected g le_rfl (by norm_num) (by norm_num),
      strip_simplyConnected g (by norm_num) (by norm_num) le_rfl⟩
  obtain ⟨hs, hi, hl, hr⟩ := pieceInstances f
  obtain ⟨hs', hi', hl', hr'⟩ := pieceInstances (pointId.{u})
  let g := toPointTorus f
  let hg := basepoints_mapsTo f x
  let hS := toPointTorus_mem_seamOpen f
  let hI := toPointTorus_mem_interiorOpen f
  let _ := hs
  let _ := hi
  let _ := hl
  let _ := hr
  let _ := hs'
  let _ := hi'
  let _ := hl'
  let _ := hr'
  let _ := pieceMap_isIso g hg hS (basepoints_inj f x) (basepoints_surj f x)
  let _ := pieceMap_isIso g hg hI (basepoints_inj f x) (basepoints_surj f x)
  have overlap (U : Set (Torus f)) (V : Set (Torus (pointId.{u})))
      (h : ∀ z, g z ∈ V ↔ z ∈ U)
      (e : U = strip f 0 (1 / 3) ∪ strip f (2 / 3) 1)
      (e' : V = strip pointId 0 (1 / 3) ∪ strip pointId (2 / 3) 1) :
      (pieceMap g hg h).IsIso := by
    subst U V
    exact pieceMap_overlap_isIso g hg
      (isOpen_strip f le_rfl (by norm_num)) (isOpen_strip f (by norm_num) le_rfl) (disjoint_strips f)
      (isOpen_strip pointId le_rfl (by norm_num)) (isOpen_strip pointId (by norm_num) le_rfl)
      (disjoint_strips pointId)
      (toPointTorus_mem_strip f le_rfl (by norm_num))
      (toPointTorus_mem_strip f (by norm_num) le_rfl)
      (basepoints_inj f x) (basepoints_surj f x)
  let _ := overlap _ _ (fun z => and_congr (hS z) (hI z)) (inter_eq_strips f)
    (inter_eq_strips pointId)
  obtain ⟨h₁, h₂, h₁₂⟩ := basepoints_meet f x
  obtain ⟨h₁', h₂', h₁₂'⟩ := basepoints_meet (pointId.{u}) PUnit.unit
  exact coverMap_isIso g hg hS hI (cover_eq f) (cover_eq pointId) h₁ h₂ h₁₂ h₁' h₂' h₁₂'

private theorem toPointTorus_fundamentalGroup_bijective [SimplyConnectedSpace X] (x : X) :
    Function.Bijective (FundamentalGroup.map (toPointTorus f) (vertex f x)) := by
  let S := Grpd.of (FundamentalGroupoidOn (basepoints f x))
  let T := Grpd.of (FundamentalGroupoidOn (basepoints (pointId.{u}) PUnit.unit))
  let F : S ⟶ T := FundamentalGroupoidOn.map (toPointTorus f) (basepoints_mapsTo f x)
  let : IsIso F := toPointTorus_groupoid_isIso f x
  let e : IsoCat (FundamentalGroupoidOn (basepoints f x))
      (FundamentalGroupoidOn (basepoints (pointId.{u}) PUnit.unit)) :=
    ⟨F, inv F, (IsIso.hom_inv_id F).symm, IsIso.inv_hom_id F⟩
  let b : FundamentalGroupoidOn (basepoints f x) := ⟨vertex f x, by simp [basepoints]⟩
  have he := e.isIso_functor
  let h := (Functor.FullyFaithful.ofFullyFaithful e.functor).map_bijective b b
  constructor
  · intro p q hp
    have hh : e.functor.map (InducedCategory.homMk p.asHom : b ⟶ b) =
        e.functor.map (InducedCategory.homMk q.asHom : b ⟶ b) :=
      InducedCategory.hom_ext (congrArg CategoryTheory.End.asHom hp)
    exact CategoryTheory.End.ext (congrArg (fun a : b ⟶ b => a.hom) (h.1 hh))
  · intro q
    obtain ⟨p, hp⟩ := h.2 (InducedCategory.homMk q.asHom)
    exact ⟨.of p.hom, CategoryTheory.End.ext
      (congrArg (fun a : e.functor.obj b ⟶ e.functor.obj b => a.hom) hp)⟩

private theorem homeo_fundamentalGroup_bijective {M N : Type*}
    [TopologicalSpace M] [TopologicalSpace N] (e : M ≃ₜ N) (b : M) :
    Function.Bijective (FundamentalGroup.map ⟨e, e.continuous⟩ b) := by
  let g : C(M, N) := ⟨e, e.continuous⟩
  let i : C(N, M) := ⟨e.symm, e.symm.continuous⟩
  let h : i (g b) = b := e.symm_apply_apply b
  let F := FundamentalGroup.map g b
  let G := FundamentalGroup.mapOfEq i h
  have left : Function.LeftInverse G F := by
    intro p
    obtain ⟨p⟩ := p
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      rw [FundamentalGroup.mapOfEq_apply]
      apply CategoryTheory.End.ext
      change ⟦((p.map g.continuous).map i.continuous).cast h.symm h.symm⟧ = ⟦p⟧
      congr 1
      exact Path.ext (funext fun t => e.symm_apply_apply (p t))
  have right : Function.RightInverse G F := by
    intro p
    obtain ⟨p⟩ := p
    induction p using Path.Homotopic.Quotient.ind with
    | mk p =>
      change F (FundamentalGroup.mapOfEq i h _) = _
      rw [FundamentalGroup.mapOfEq_apply]
      apply CategoryTheory.End.ext
      change ⟦((p.map i.continuous).cast h.symm h.symm).map g.continuous⟧ = ⟦p⟧
      congr 1
      exact Path.ext (funext fun t => e.apply_symm_apply (p t))
  exact ⟨left.injective, right.surjective⟩

/-- The literal collapse onto the endpoint quotient induces a bijection on based loop classes. -/
theorem collapse_fundamentalGroup_bijective [SimplyConnectedSpace X] (x : X) :
    Function.Bijective (FundamentalGroup.map (collapse f) (vertex f x)) := by
  let e : C(Torus (pointId.{u}), IntervalCircle) :=
    ⟨pointTorusHomeo, pointTorusHomeo.continuous⟩
  have he : e.comp (toPointTorus f) = collapse f :=
    ContinuousMap.ext (pointTorusHomeo_toPointTorus f)
  rw [← he]
  have hmap : (FundamentalGroup.map (e.comp (toPointTorus f)) (vertex f x) :
      FundamentalGroup (Torus f) (vertex f x) → _) =
      (FundamentalGroup.map e (toPointTorus f (vertex f x))) ∘
        (FundamentalGroup.map (toPointTorus f) (vertex f x)) :=
    funext fun p => CategoryTheory.End.ext
      (Path.Homotopic.Quotient.map_comp (p := p.asHom) (f := toPointTorus f) (g := e))
  rw [hmap]
  exact (homeo_fundamentalGroup_bijective pointTorusHomeo
    (toPointTorus f (vertex f x))).comp (toPointTorus_fundamentalGroup_bijective f x)

/-- The collapse-induced isomorphism, with basepoint the identified endpoint of the interval. -/
def collapseFundamentalGroupEquiv [SimplyConnectedSpace X] (x : X) :
    FundamentalGroup (Torus f) (vertex f x) ≃* FundamentalGroup IntervalCircle (intervalQuot 0) :=
  MulEquiv.ofBijective (FundamentalGroup.map (collapse f) (vertex f x))
    (collapse_fundamentalGroup_bijective f x)

/-- The isomorphism carries the closed cylinder path to the increasing interval class. -/
theorem collapseFundamentalGroupEquiv_loop [SimplyConnectedSpace X] (x : X) (c : Path (f x) x) :
    collapseFundamentalGroupEquiv f x (FundamentalGroup.fromPath ⟦loop f x c⟧) =
      FundamentalGroup.fromPath ⟦positiveLoop⟧ :=
  CategoryTheory.End.ext (Quotient.sound (collapse_loop f x c))

end StableAdams.ArithmeticFractureSquare.ClassicalAdams.ClosedMappingTorus
