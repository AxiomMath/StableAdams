module

public import Mathlib.AlgebraicTopology.SimplicialNerve
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialNerve.Thickening.CubeFamily

@[expose] public section

/-!
# Low simplices of the coherent nerve

For a simplicial category `C` (`C : Type u`, `Category.{u} C`), a `0`-simplex of `N_hc C` is
determined by its object (`nhc0_ext`), and a `1`-simplex by its two objects and the vertex of its
unique arrow (`nhc1_ext`). The auxiliary lemmas show that in the thickenings of `Fin 1` and
`Fin 2` there is at most one path between two objects.
-/

open CategoryTheory Opposite Simplicial MonoidalCategory EnrichedCategory SimplicialCategory
  CartesianMonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve

open SimplicialThickening StableAdams.SectionedFibrationClassification.CubeNerve

/-! ### Paths in short intervals -/

lemma path_subsingleton {J : Type*} [LinearOrder J] {i j : J}
    (hJ : ∀ k, i ≤ k → k ≤ j → k = i ∨ k = j) : Subsingleton (Path i j) := by
  constructor
  intro p p'
  apply Path.ext
  ext k
  constructor
  · intro hk
    rcases hJ k (p.left_le k hk) (p.le_right k hk) with rfl | rfl
    · exact p'.left
    · exact p'.right
  · intro hk
    rcases hJ k (p'.left_le k hk) (p'.le_right k hk) with rfl | rfl
    · exact p.left
    · exact p.right

/-- **Maps out of the nerve of a subsingleton thin category are determined by one vertex.** -/
lemma nerve_map_ext {P : Type u} [Category.{u} P] [Subsingleton P]
    (hP : ∀ (a b : P) (f g : a ⟶ b), f = g) {Z : SSet.{u}} (F G : nerve P ⟶ Z)
    (p : (nerve P) _⦋0⦌) (h : F.app _ p = G.app _ p) : F = G := by
  ext K y
  have hy : y = (nerve P).map (SimplexCategory.const K.unop ⦋0⦌ 0).op p := by
    refine CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => hP _ _ _ _
  rw [hy]
  have h1 := ConcreteCategory.congr_hom (F.naturality (SimplexCategory.const K.unop ⦋0⦌ 0).op) p
  have h2 := ConcreteCategory.congr_hom (G.naturality (SimplexCategory.const K.unop ⦋0⦌ 0).op) p
  refine h1.trans ?_
  refine Eq.trans ?_ h2.symm
  change Z.map _ (F.app _ p) = Z.map _ (G.app _ p)
  rw [h]

/-! ### Short thickenings -/

/-- The objects `0, 1` of `T[1]`. -/
abbrev t0 : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨⟨0⟩⟩
abbrev t1 : SimplicialThickening (ULift.{u} (Fin 2)) := ⟨⟨1⟩⟩

lemma fin2_path_subsingleton (i j : SimplicialThickening (ULift.{u} (Fin 2))) :
    Subsingleton (i ⟶ j) :=
  path_subsingleton (i := i.as) (j := j.as) fun k hik hkj => by
    obtain ⟨⟨i, hi⟩⟩ := i
    obtain ⟨⟨j, hj⟩⟩ := j
    obtain ⟨⟨k, hk⟩⟩ := k
    change i ≤ k at hik
    change k ≤ j at hkj
    rcases (show k = i ∨ k = j by omega) with h | h
    · left; subst h; rfl
    · right; subst h; rfl

lemma fin1_path_subsingleton (i j : SimplicialThickening (ULift.{u} (Fin 1))) :
    Subsingleton (i ⟶ j) :=
  path_subsingleton (i := i.as) (j := j.as) fun k _ _ => by
    left; exact Subsingleton.elim _ _

lemma thick_hom_thin {J : Type*} [LinearOrder J] {i j : SimplicialThickening J} (a b : i ⟶ j)
    (f g : a ⟶ b) : f = g := path_hom_ext f g

variable {C : Type u} [Category.{u} C] [SimplicialCategory C]

/-- A map out of an empty hom simplicial set. -/
lemma hom_ext_empty {J : Type u} [LinearOrder J] {i j : SimplicialThickening J}
    (h : ¬ i.as ≤ j.as) {Z : SSet.{u}} (F G : (EnrichedCategory.Hom i j : SSet.{u}) ⟶ Z) :
    F = G :=
  StableAdams.SectionedFibrationClassification.CubeNerve.hom_ext_of_empty (nerve_path_empty h) F G

/-- The value of an identity hom map. -/
lemma map_self_eq {n : ℕ}
    (F : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin (n + 1)))) C)
    (i : SimplicialThickening (ULift.{u} (Fin (n + 1)))) [Subsingleton (i ⟶ i)]
    (p : (sHom i i : SSet.{u}) _⦋0⦌) :
    (F.map i i).app _ p = (eId SSet.{u} (F.obj i)).app _ PUnit.unit := by
  have hp : p = (eId SSet.{u} i).app _ PUnit.unit :=
    CategoryTheory.Functor.ext (fun _ => Subsingleton.elim _ _) fun _ _ _ => thick_hom_thin _ _ _ _
  have := ConcreteCategory.congr_hom (NatTrans.congr_app (F.map_id i) (op ⦋0⦌)) PUnit.unit
  rw [hp]
  exact this

/-- **A `1`-simplex of `N_hc C` is determined by its objects and the vertex of its arrow.** -/
theorem nhc1_ext (F G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 2))) C)
    (hobj : F.obj = G.obj) (p : (sHom t0 t1 : SSet.{u}) _⦋0⦌)
    (h01 : HEq ((F.map t0 t1).app _ p) ((G.map t0 t1).app _ p)) : F = G := by
  obtain ⟨Fo, Fm, Fi, Fc⟩ := F
  obtain ⟨Go, Gm, Gi, Gc⟩ := G
  change Fo = Go at hobj
  subst hobj
  have hm : Fm = Gm := by
    funext i j
    by_cases hij : i.as ≤ j.as
    · have := fin2_path_subsingleton i j
      obtain ⟨⟨i, hi⟩⟩ := i
      obtain ⟨⟨j, hj⟩⟩ := j
      change i ≤ j at hij
      by_cases hij' : i = j
      · subst hij'
        exact nerve_map_ext (fun a b f g => thick_hom_thin a b f g) _ _
          ((eId SSet.{u} (⟨⟨⟨i, hi⟩⟩⟩ : SimplicialThickening (ULift.{u} (Fin 2)))).app (op ⦋0⦌)
            PUnit.unit)
          ((map_self_eq ⟨Fo, Fm, Fi, Fc⟩ _ _).trans (map_self_eq ⟨Fo, Gm, Gi, Gc⟩ _ _).symm)
      · obtain rfl : i = 0 := by omega
        obtain rfl : j = 1 := by omega
        exact nerve_map_ext (fun a b f g => thick_hom_thin a b f g) _ _ p (eq_of_heq h01)
    · exact hom_ext_empty hij _ _
  subst hm
  rfl

/-- **A `0`-simplex of `N_hc C` is determined by its object.** -/
theorem nhc0_ext (F G : EnrichedFunctor SSet.{u} (SimplicialThickening (ULift.{u} (Fin 1))) C)
    (hobj : F.obj = G.obj) : F = G := by
  obtain ⟨Fo, Fm, Fi, Fc⟩ := F
  obtain ⟨Go, Gm, Gi, Gc⟩ := G
  change Fo = Go at hobj
  subst hobj
  have hm : Fm = Gm := by
    funext i j
    have hij : i = j := by
      obtain ⟨⟨i⟩⟩ := i; obtain ⟨⟨j⟩⟩ := j
      congr; exact Subsingleton.elim _ _
    subst hij
    have := fin1_path_subsingleton i i
    exact nerve_map_ext (fun a b f g => thick_hom_thin a b f g) _ _
      ((eId SSet.{u} i).app (op ⦋0⦌) PUnit.unit)
      ((map_self_eq ⟨Fo, Fm, Fi, Fc⟩ _ _).trans (map_self_eq ⟨Fo, Gm, Gi, Gc⟩ _ _).symm)
  subst hm
  rfl

end StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.CohNerve
