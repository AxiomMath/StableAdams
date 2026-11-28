module

public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.AlgebraicTopology.SimplicialNerve.TriangleComponentComposite
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Coherent edges of vertices (universe-general)

For an `SSet`-enriched category `O` (objects in `Type u`, homs in `SSet.{v}`) and `N_hc O`:

* `nhc1_ext'`: a `1`-simplex of `N_hc O` is determined by its objects and its arrow vertex;
* `Ev w`: the coherent `1`-simplex of a vertex `w ∈ O(a, b)₀`, built from the compatible cube
  family `eData w`, with arrow vertex `w` (`av_Ev`).
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory CartesianMonoidalCategory

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CubeNerve SimplicialThickening
  StableAdams.GammaSpaceHomotopyTheory.CoherentNerveTriangleComposite.Face StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve

variable {O : Type u} [EnrichedCategory SSet.{v} O]

/-! ### Extensionality of low simplices -/

lemma map_self_eq' {n : ℕ} (F : EnrichedFunctor SSet.{v} (Binerve.T.{v} n) O) (i : Binerve.T.{v} n)
    [Subsingleton (i ⟶ i)] (p : (EnrichedCategory.Hom (V := SSet.{v}) i i) _⦋0⦌) :
    (F.map i i).app _ p = (eId SSet.{v} (F.obj i)).app _ PUnit.unit := by
  have hp : p = (eId SSet.{v} i).app _ PUnit.unit :=
    CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => thick_hom_thin _ _ _ _
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id i) (op ⦋0⦌)) PUnit.unit
  rw [hp]
  exact this

/-- **A `1`-simplex of `N_hc O` is determined by its objects and its arrow vertex.** -/
theorem nhc1_ext' (F G : EnrichedFunctor SSet.{v} (Binerve.T.{v} 1) O) (hobj : F.obj = G.obj)
    (h01 : HEq ((F.map s0 s1).app _ q01) ((G.map s0 s1).app _ q01)) : F = G := by
  obtain ⟨Fo, Fm, Fi, Fc⟩ := F
  obtain ⟨Go, Gm, Gi, Gc⟩ := G
  change Fo = Go at hobj
  subst hobj
  have hm : Fm = Gm := by
    funext i j
    by_cases hij : i.as ≤ j.as
    · have := fin2_path_subsingleton.{v} i j
      obtain ⟨⟨i, hi⟩⟩ := i
      obtain ⟨⟨j, hj⟩⟩ := j
      change i ≤ j at hij
      by_cases hij' : i = j
      · subst hij'
        exact nerve_map_ext (fun a b f g => thick_hom_thin a b f g) _ _
          ((eId SSet.{v} (⟨⟨⟨i, hi⟩⟩⟩ : Binerve.T.{v} 1)).app (op ⦋0⦌) PUnit.unit)
          ((map_self_eq' ⟨Fo, Fm, Fi, Fc⟩ _ _).trans (map_self_eq' ⟨Fo, Gm, Gi, Gc⟩ _ _).symm)
      · obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        exact nerve_map_ext (fun a b f g => thick_hom_thin a b f g) _ _ q01 (eq_of_heq h01)
    · exact hom_ext_empty hij _ _
  subst hm
  rfl

/-! ### Edges of vertices -/

/-- `ULift (Fin 2)`. -/
abbrev J2 : Type v := ULift.{v} (Fin 2)

/-- The two objects. -/
def ob2 (a b : O) (i : Fin 2) : O :=
  match i.val with
  | 0 => a
  | _ + 1 => b

/-- The map `𝟙 → K` of a vertex. -/
abbrev ptv {K : SSet.{v}} (w : K _⦋0⦌) : 𝟙_ SSet.{v} ⟶ K := (SSet.unitHomEquiv K).symm w

lemma ulift_le' {n : ℕ} {s t : ULift.{v} (Fin n)} (h : s ≤ t) : s.down.val ≤ t.down.val := h

variable {a b : O}

/-- The cube maps of the edge of a vertex. -/
def cf2 (w : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋0⦌) : (s t : J2.{v}) → s ≤ t →
    (Cube (Int s t) ⟶ (EnrichedCategory.Hom (V := SSet.{v}) (ob2 a b s.down) (ob2 a b t.down))) :=
  fun s t h => match s, t, h with
  | ⟨⟨0, _⟩⟩, ⟨⟨0, _⟩⟩, _ => toUnit _ ≫ eId SSet.{v} a
  | ⟨⟨0, _⟩⟩, ⟨⟨_ + 1, _⟩⟩, _ => toUnit _ ≫ ptv w
  | ⟨⟨_ + 1, _⟩⟩, ⟨⟨0, _⟩⟩, h => absurd (ulift_le' h) (by simp)
  | ⟨⟨_ + 1, _⟩⟩, ⟨⟨_ + 1, _⟩⟩, _ => toUnit _ ≫ eId SSet.{v} b

/-- The compatible cube family of the edge of a vertex. -/
def eData (w : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋0⦌) : CubeData J2.{v} O where
  x t := ob2 a b t.as.down
  f s t h := cf2 w s.as t.as h
  f_id s := by
    obtain ⟨⟨⟨s, hs⟩⟩⟩ := s
    match s, hs with
    | 0, _ => rfl
    | n + 1, _ => rfl
  comp s c t h1 h2 := by
    obtain ⟨⟨⟨s, hs⟩⟩⟩ := s
    obtain ⟨⟨⟨c, hc⟩⟩⟩ := c
    obtain ⟨⟨⟨t, ht⟩⟩⟩ := t
    change s < c at h1
    change c < t at h2
    omega

/-- **The coherent `1`-simplex of a vertex** `w ∈ O(a, b)₀`. -/
def Ev (w : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋0⦌) : (hcNerve.{v, u} O) _⦋1⦌ :=
  ofData J2.{v} O (eData w)

lemma ofData_map_app' {J : Type v} [LinearOrder J] (D : CubeData J O)
    (s t : SimplicialThickening J) (h : s.as ≤ t.as) (U : SimplexCategoryᵒᵖ)
    (p : (EnrichedCategory.Hom (V := SSet.{v}) s t).obj U) :
    ((ofData J O D).map s t).app U p = (D.f s t h).app U ((toCube s.as t.as).app U p) := by
  simp only [ofData]
  rw [dite_eq_left h]
  rfl

lemma av_Ev (w : (EnrichedCategory.Hom (V := SSet.{v}) a b) _⦋0⦌) : av (Ev w) = w := by
  change ((ofData J2.{v} O (eData w)).map s0 s1).app _ q01 = w
  rw [ofData_map_app' (eData w) s0 s1 (Fin.zero_le _)]
  exact (SSet.unitHomEquiv _).apply_symm_apply _

/-! ### The index type `J3'` of triangles -/

/-- `ULift (Fin 3)`. -/
abbrev J3' : Type v := ULift.{v} (Fin 3)

variable (x y z : O)

variable {x y z} (f : (EnrichedCategory.Hom (V := SSet.{v}) x y) _⦋0⦌)
  (g : (EnrichedCategory.Hom (V := SSet.{v}) y z) _⦋0⦌) (e : (EnrichedCategory.Hom (V := SSet.{v}) x z) _⦋1⦌)

variable (he0 : (EnrichedCategory.Hom (V := SSet.{v}) x z).δ 0 e = lcomp 0 f g)

variable (h : (EnrichedCategory.Hom (V := SSet.{v}) x z) _⦋0⦌)
  (he1 : (EnrichedCategory.Hom (V := SSet.{v}) x z).δ 1 e = h)

end StableAdams.GammaSpaceHomotopyTheory.CoherentNerveEdgeClass
