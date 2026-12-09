module

public import StableAdams.AlgebraicTopology.SimplicialNerve.HornThickening.Basic
public import StableAdams.AlgebraicTopology.SimplicialNerve.ConstantEnrichment
import Mathlib.Algebra.Order.Algebra
import Mathlib.Geometry.Convex.ConvexSpace.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.FunctorExtension

@[expose] public section

/-!
# Uniqueness: enriched functors out of `B_k` are determined by their horn

Every simplex of a hom of `B_k` either lies in the image of an included face `T(δ_j)` (`j ≠ k`) —
a proper interval through the faces `δ_0`/`δ_m`, or a point of a negative face `t_j = 0` of
`H_k` — or is a composite through an interior vertex (a point of a positive face `t_c = 1`). Hence
`G ↦ iH ≫ N_hc G` is injective (`Gh_unique`), and with `iH_comp_Gh`, bijective:
`hornEquiv : (B_k ⥤ C) ≃ (Λ^k[m] ⟶ N_hc C)` for every `SSet`-enriched `C`.
-/

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Simplicial Opposite SimplicialThickening

namespace StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification

universe u

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.CubeNerve StableAdams.SectionedFibrationClassification.CoherentHorn

/-! ### Preimages along faces -/

lemma toCube_injective {J : Type u} [LinearOrder J] {i j : J} (hij : i ≤ j) {U : SimplexCategoryᵒᵖ}
    {F G : (nerve (SimplicialThickening.Path i j)).obj U} (h : (toCube i j).app U F = (toCube i j).app U G) :
    F = G := by
  have e := congrArg ((cubeIso hij).inv.app U) h
  rwa [← cubeIso_hom hij, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← NatTrans.comp_app,
    Iso.hom_inv_id, NatTrans.id_app, ConcreteCategory.id_apply, ConcreteCategory.id_apply] at e

lemma not_mem_of_cv_zero {J : Type u} [LinearOrder J] {i j : J} {U : SimplexCategoryᵒᵖ}
    (F : (nerve (SimplicialThickening.Path i j)).obj U) (w : Int i j) (hw : cv ((toCube i j).app U F) w = cst 0 U)
    (t : Fin (U.unop.len + 1)) : w.1 ∉ (F.obj t).I := by
  classical
  intro hm
  have := congrArg (fun s => (stdSimplex.objEquiv s).toOrderHom t) hw
  simp only at this
  rw [toCube_app, ite_eq_left hm] at this
  change (1 : Fin 2) = 0 at this
  exact absurd this (by decide)

lemma toCube_inv_app {J : Type u} [LinearOrder J] {i j : J} (hij : i ≤ j) {U : SimplexCategoryᵒᵖ}
    (y : (Cube (Int i j)).obj U) : (toCube i j).app U ((cubeIso hij).inv.app U y) = y := by
  have := congrArg (fun F => F.app U y) (cubeIso hij).inv_hom_id
  simpa only [NatTrans.comp_app, ConcreteCategory.comp_apply, NatTrans.id_app, ConcreteCategory.id_apply,
    cubeIso_hom] using this

/-- **Simplices avoiding a vertex `j` come from the face `δ_j`.** -/
lemma face_preimage {n : ℕ} (j : Fin (n + 3)) (a₁ b₁ : Fin (n + 2)) {U : SimplexCategoryᵒᵖ}
    (z : (EnrichedCategory.Hom (V := SSet.{u}) (⟨ULift.up (j.succAbove a₁)⟩ : T.{u} (n + 2))
      ⟨ULift.up (j.succAbove b₁)⟩).obj U)
    (hz : ∀ t, ULift.up j ∉ ((z : ComposableArrows (SimplicialThickening.Path _ _) _).obj t).I) :
    ∃ z' : (EnrichedCategory.Hom (V := SSet.{u}) (⟨ULift.up a₁⟩ : T.{u} (n + 1)) ⟨ULift.up b₁⟩).obj U,
      ((RigidificationAdjunction.tf (SimplexCategory.δ j)).map _ _).app U z' = z := by
  classical
  have hsm := Fin.strictMono_succAbove j
  have hab : ULift.up.{u} (j.succAbove a₁) ≤ ULift.up (j.succAbove b₁) :=
    (show SimplicialThickening.Path _ _ from (z : ComposableArrows (SimplicialThickening.Path _ _) _).obj 0).le
  have hab₁ : (ULift.up.{u} a₁) ≤ ULift.up b₁ := (hsm.le_iff_le).1 hab
  let φ := (SimplexCategory.δ j).toOrderHom.uliftMap
  have hφ : Function.Injective φ := fun x y e => ULift.ext (hsm.injective (congrArg ULift.down e))
  let x := (toCube _ _).app U z
  let y : (Cube (Int (ULift.up.{u} a₁) (ULift.up b₁))).obj U :=
    mkC fun s => cv x (imCoord φ hφ ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ s)
  refine ⟨(cubeIso hab₁).inv.app U y, toCube_injective hab ?_⟩
  change (dir φ ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab₁).app U y = x
  refine funext fun w => ?_
  change cv ((dir φ ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ hab₁).app U y) w = cv x w
  by_cases hw : ∃ s : Fin (n + 2), j.succAbove s = w.1.down
  · obtain ⟨s, hs⟩ := hw
    have h1 : ULift.up.{u} a₁ < ULift.up s := hsm.lt_iff_lt.1 (by rw [hs]; exact w.2.1)
    have h2 : ULift.up.{u} s < ULift.up b₁ := hsm.lt_iff_lt.1 (by rw [hs]; exact w.2.2)
    rw [dir_val_of_injective φ hφ _ _ hab₁ y ⟨ULift.up s, h1, h2⟩ w (ULift.ext hs)]
    change cv x _ = cv x w
    congr 1
    exact Subtype.ext (ULift.ext hs)
  · simp only [not_exists] at hw
    have hwj : w.1.down = j := by
      by_contra hne
      obtain ⟨s, hs⟩ := Fin.exists_succAbove_eq hne
      exact hw s hs
    rw [dir_val_notMem φ _ _ hab₁ y w (fun s e => hw s.down (congrArg ULift.down e))]
    refine (cv_toCube_zero _ _ fun t ht => hz t ?_).symm
    have : w.1 = ULift.up j := ULift.ext hwj
    rwa [← this]

/-! ### Heterogeneous congruence helpers -/

lemma fmap_heq_congr {A B : Type*} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    (G : EnrichedFunctor SSet.{u} A B) {x x' y y' : A} (hx : x = x') (hy : y = y') {U : SimplexCategoryᵒᵖ}
    {z : (EnrichedCategory.Hom (V := SSet.{u}) x y).obj U} {z' : (EnrichedCategory.Hom (V := SSet.{u}) x' y').obj U}
    (hz : HEq z z') : HEq ((G.map x y).app U z) ((G.map x' y').app U z') := by
  subst hx hy; cases hz; rfl

lemma eComp_heq {A : Type*} [EnrichedCategory SSet.{u} A] {a b c a' b' c' : A} (ha : a = a') (hb : b = b')
    (hc : c = c') {U : SimplexCategoryᵒᵖ}
    {f : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj U} {f' : (EnrichedCategory.Hom (V := SSet.{u}) a' b').obj U}
    {g : (EnrichedCategory.Hom (V := SSet.{u}) b c).obj U} {g' : (EnrichedCategory.Hom (V := SSet.{u}) b' c').obj U}
    (hf : HEq f f') (hg : HEq g g') :
    HEq ((eComp SSet.{u} a b c).app U (f, g)) ((eComp SSet.{u} a' b' c').app U (f', g')) := by
  subst ha hb hc; cases hf; cases hg; rfl

lemma fmap_eComp_app {A B : Type*} [EnrichedCategory SSet.{u} A] [EnrichedCategory SSet.{u} B]
    (G : EnrichedFunctor SSet.{u} A B) (x y z : A) {U : SimplexCategoryᵒᵖ}
    (f : (EnrichedCategory.Hom (V := SSet.{u}) x y).obj U) (g : (EnrichedCategory.Hom (V := SSet.{u}) y z).obj U) :
    (G.map x z).app U ((eComp SSet.{u} x y z).app U (f, g)) =
      (eComp SSet.{u} _ _ _).app U ((G.map x y).app U f, (G.map y z).app U g) :=
  congrArg (fun F => F.app U (f, g)) (G.map_comp x y z)

/-! ### Uniqueness -/

variable {n : ℕ} {k : Fin (n + 3)} (hk0 : 0 < k) (hkm : k < Fin.last (n + 2))
  {O : Type u} [EnrichedCategory SSet.{u} O]

section Unique

variable {G G' : EnrichedFunctor SSet.{u} (Bk hk0 hkm) O}
  (hface : ∀ (j : Fin (n + 3)) (hj : j ≠ k), (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).comp SSet.{u} G =
    (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).comp SSet.{u} G')

include hface in
lemma obj_eq (x : Bk hk0 hkm) : G.obj x = G'.obj x := by
  obtain ⟨⟨⟨a⟩⟩⟩ := x
  obtain ⟨a₁, ha₁⟩ := Fin.exists_succAbove_eq (ne_j₀_left (n := n) a)
  have e := congrArg (fun F => EnrichedFunctor.obj F (⟨ULift.up a₁⟩ : T.{u} (n + 1)))
    (hface _ (j₀_ne_k hk0 hkm a))
  change G.obj ⟨⟨ULift.up ((j₀ a).succAbove a₁)⟩⟩ = G'.obj ⟨⟨ULift.up ((j₀ a).succAbove a₁)⟩⟩ at e
  rwa [ha₁] at e

include hface in
/-- Simplices avoiding an included vertex are mapped alike. -/
lemma map_heq_of_avoid (j : Fin (n + 3)) (hj : j ≠ k) (x y : Bk hk0 hkm) {U : SimplexCategoryᵒᵖ}
    (z : (EnrichedCategory.Hom (V := SSet.{u}) x y).obj U)
    (hz : ∀ t, ULift.up j ∉ ((z.1 : ComposableArrows (SimplicialThickening.Path _ _) _).obj t).I) :
    HEq ((G.map x y).app U z) ((G'.map x y).app U z) := by
  obtain ⟨⟨⟨a⟩⟩⟩ := x
  obtain ⟨⟨⟨b⟩⟩⟩ := y
  have ha : a ≠ j := fun e => hz 0 (e ▸ (show SimplicialThickening.Path _ _ from
    (z.1 : ComposableArrows (SimplicialThickening.Path _ _) _).obj 0).left)
  have hb : b ≠ j := fun e => hz 0 (e ▸ (show SimplicialThickening.Path _ _ from
    (z.1 : ComposableArrows (SimplicialThickening.Path _ _) _).obj 0).right)
  obtain ⟨a₁, rfl⟩ := Fin.exists_succAbove_eq ha
  obtain ⟨b₁, rfl⟩ := Fin.exists_succAbove_eq hb
  obtain ⟨z', hz'⟩ := face_preimage j a₁ b₁ z.1 hz
  have hzz : ((hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).map ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩).app U z' = z :=
    Subtype.ext hz'
  rw [← hzz]
  exact RigidificationAdjunction.fmap_heq_of_eq (hface j hj) ⟨ULift.up a₁⟩ ⟨ULift.up b₁⟩ z'

include hface in
/-- Proper intervals avoid `δ_0` or `δ_m`. -/
lemma map_heq_of_proper (x y : Bk hk0 hkm) (hp : ¬ NP x.as y.as) {U : SimplexCategoryᵒᵖ}
    (z : (EnrichedCategory.Hom (V := SSet.{u}) x y).obj U) :
    HEq ((G.map x y).app U z) ((G'.map x y).app U z) := by
  refine map_heq_of_avoid hk0 hkm hface (j₀ x.as.as.down) (j₀_ne_k hk0 hkm _) x y z fun t ht => ?_
  have hl := (show SimplicialThickening.Path _ _ from
    (z.1 : ComposableArrows (SimplicialThickening.Path _ _) _).obj t).left_le _ ht
  have hr := (show SimplicialThickening.Path _ _ from
    (z.1 : ComposableArrows (SimplicialThickening.Path _ _) _).obj t).le_right _ ht
  change x.as.as.down ≤ j₀ x.as.as.down at hl
  change j₀ x.as.as.down ≤ y.as.as.down at hr
  unfold j₀ at hl hr
  split_ifs at hl hr with h0
  · exact hp ⟨h0, le_antisymm (Fin.le_last _) hr⟩
  · exact h0 (le_antisymm hl (Fin.zero_le _))

include hface in
/-- The hom over `(0, m)`: negative faces avoid a vertex, positive faces are composites. -/
lemma map_heq_np {U : SimplexCategoryᵒᵖ}
    (z : (EnrichedCategory.Hom (V := SSet.{u}) (⟨⟨ULift.up 0⟩⟩ : Bk hk0 hkm) ⟨⟨ULift.up (Fin.last (n + 2))⟩⟩).obj U) :
    HEq ((G.map _ _).app U z) ((G'.map _ _).app U z) := by
  have hz := z.2 ⟨rfl, rfl⟩
  rw [mem_hornK] at hz
  rcases hz with ⟨c, hc⟩ | ⟨w, hwk, hw⟩
  · have h₁ : ULift.up.{u} (0 : Fin (n + 3)) < c.1 := c.2.1
    have h₂ : c.1 < ULift.up.{u} (Fin.last (n + 2)) := c.2.2
    let x := (toCube _ _).app U z.1
    have hxc : cv x ⟨c.1, h₁, h₂⟩ = cst 1 U := hc
    have hp₁ : ¬ NP (⟨ULift.up 0⟩ : T.{u} (n + 2)) ⟨c.1⟩ := fun hh => (ne_of_lt h₂) (ULift.ext hh.2)
    have hp₂ : ¬ NP (⟨c.1⟩ : T.{u} (n + 2)) ⟨ULift.up (Fin.last (n + 2))⟩ := fun hh =>
      (ne_of_lt h₁) (ULift.ext hh.1.symm)
    let z₁ : (EnrichedCategory.Hom (V := SSet.{u}) (⟨⟨ULift.up 0⟩⟩ : Bk hk0 hkm) ⟨⟨c.1⟩⟩).obj U :=
      ⟨(cubeIso h₁.le).inv.app U ((rdL _ _ _ h₂).app U x), mem_SB_of_proper hk0 hkm hp₁ _⟩
    let z₂ : (EnrichedCategory.Hom (V := SSet.{u}) (⟨⟨c.1⟩⟩ : Bk hk0 hkm) ⟨⟨ULift.up (Fin.last (n + 2))⟩⟩).obj U :=
      ⟨(cubeIso h₂.le).inv.app U ((rdR _ _ _ h₁).app U x), mem_SB_of_proper hk0 hkm hp₂ _⟩
    have hsplit : (eComp SSet.{u} _ _ _).app U (z₁, z₂) = z := by
      refine Subtype.ext (toCube_injective (h₁.le.trans h₂.le) ?_)
      change (toCube _ _).app U ((eComp SSet.{u} (⟨ULift.up 0⟩ : T.{u} (n + 2)) ⟨c.1⟩ _).app U (z₁.1, z₂.1)) = x
      rw [toCube_eComp_app]
      change (glue _ _ _).app U (((toCube _ _).app U ((cubeIso h₁.le).inv.app U ((rdL _ _ _ h₂).app U x)),
        (toCube _ _).app U ((cubeIso h₂.le).inv.app U ((rdR _ _ _ h₁).app U x))) :
          (Cube (Int _ _) ⊗ Cube (Int _ _) : SSet.{u}).obj U) = x
      rw [toCube_inv_app, toCube_inv_app]
      exact glue_split _ _ _ h₁ h₂ x hxc
    rw [← hsplit, fmap_eComp_app G, fmap_eComp_app G']
    exact eComp_heq (obj_eq hk0 hkm hface _) (obj_eq hk0 hkm hface _) (obj_eq hk0 hkm hface _)
      (map_heq_of_proper hk0 hkm hface _ _ hp₁ z₁) (map_heq_of_proper hk0 hkm hface _ _ hp₂ z₂)
  · refine map_heq_of_avoid hk0 hkm hface w.1.down (down_ne_k hk0 hkm hwk) _ _ z fun t => ?_
    exact not_mem_of_cv_zero z.1 ⟨w.1, w.2.1, w.2.2⟩ hw t

end Unique

/-- **Enriched functors out of `B_k` are determined by their horn.** -/
theorem Gh_unique {G G' : EnrichedFunctor SSet.{u} (Bk hk0 hkm) O}
    (hG : iH hk0 hkm ≫ DiscreteHc.hcMap G = iH hk0 hkm ≫ DiscreteHc.hcMap G') : G = G' := by
  have hface : ∀ (j : Fin (n + 3)) (hj : j ≠ k), (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).comp SSet.{u} G =
      (hornFun hk0 hkm (SimplexCategory.δ j) (adm_δ j hj)).comp SSet.{u} G' := fun j hj =>
    congrArg (fun φ => φ.app _ (horn.face k j hj)) hG
  refine RigidificationAdjunction.enrFun_ext_heq (obj_eq hk0 hkm hface) fun x y U z => ?_
  by_cases hp : NP x.as y.as
  · obtain ⟨⟨⟨a⟩⟩⟩ := x
    obtain ⟨⟨⟨b⟩⟩⟩ := y
    obtain ⟨ha, hb⟩ := hp
    change a = 0 at ha
    change b = Fin.last (n + 2) at hb
    subst ha hb
    exact map_heq_np hk0 hkm hface z
  · exact map_heq_of_proper hk0 hkm hface x y hp z

end StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification
