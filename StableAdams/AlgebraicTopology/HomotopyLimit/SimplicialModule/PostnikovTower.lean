module

public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.PostnikovQuotient
public import StableAdams.AlgebraicTopology.HomotopyLimit.SimplicialModule.TowerAcyclic
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The homotopy limit is the limit of the homotopy limits of the Postnikov quotients

* `towerLim_mooreAcyclic_of_fibration`: the tower lemma of `TowerAcyclic` with Kan fibrations in
  place of levelwise surjections (the transition maps of `holimM` of a surjection are fibrations,
  not surjections).
* `mooreAcyclic_of_bijective`: acyclicity pulls back along levelwise bijective maps.
* `postTowerMap K`: `holimM K ⟶ towerLim (n ↦ holimM (postDiag K n))`, and
  **`postTowerMap_bijective`**: it is levelwise bijective (the quotient maps are injective in the
  degrees where they are evaluated; the inverse chooses representatives at the matching stage).
* **`holimM_acyclic_of_postnikov`**: if `holimM (postDiag K n)` is acyclic for every `n`, so is
  `holimM K`.
-/

noncomputable section

universe u w v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicTopology HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
  SSet.modelCategoryQuillen

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.SimplicialModel HoLim

variable {R : Type u} [Ring R]

section tower

variable {X : ℕ → SimplicialObject (ModuleCat.{w} R)} {p : ∀ n, X (n + 1) ⟶ X n}
  (hX : ∀ n, MooreAcyclic (X n)) (hp : ∀ n, Fibration (Umap (p n)))

include hX hp in
lemma tower_step' {k : ℕ} (n : ℕ) (x : (X (n + 1)) _⦋k + 1⦌)
    (hx : ∀ i : Fin (k + 2), ((X (n + 1)).δ i).hom x = 0) (v : (X n) _⦋k + 2⦌)
    (hv : ∀ i : Fin (k + 2), ((X n).δ i.succ).hom v = 0)
    (hv0 : ((X n).δ 0).hom v = ((p n).app _).hom x) :
    ∃ v' : (X (n + 1)) _⦋k + 2⦌, (∀ i : Fin (k + 2), ((X (n + 1)).δ i.succ).hom v' = 0) ∧
      ((X (n + 1)).δ 0).hom v' = x ∧ ((p n).app _).hom v' = v := by
  have := hp n
  obtain ⟨u, hu, hu0⟩ := (hX (n + 1)).2 k x hx
  have hc : ∀ i : Fin (k + 3), ((X n).δ i).hom (((p n).app _).hom u - v) = 0 := fun i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rw [map_sub, app_δ_apply, hu0, hv0, sub_self]
    · rw [map_sub, app_δ_apply, hu i, map_zero, hv i, sub_zero]
  obtain ⟨w, hw, hw0⟩ := (hX n).2 (k + 1) _ hc
  obtain ⟨w', hw', rfl⟩ := lift_normalized (p n) (k + 2) w hw
  refine ⟨u - ((X (n + 1)).δ 0).hom w', fun i => ?_, ?_, ?_⟩
  · rw [map_sub, hu i, δ_succ_δ_zero, hw', map_zero, sub_zero]
  · rw [map_sub, hu0, δ_zero_δ_zero, show ((X (n + 1)).δ (1 : Fin (k + 4))).hom w' = 0 from hw' 0,
      map_zero, sub_zero]
  · rw [map_sub, ← app_δ_apply, hw0, sub_sub_cancel]

include hX hp in
lemma tower_step₀' (n : ℕ) (x : (X (n + 1)) _⦋0⦌) (v : (X n) _⦋1⦌)
    (hv : ((X n).δ 1).hom v = 0) (hv0 : ((X n).δ 0).hom v = ((p n).app _).hom x) :
    ∃ v' : (X (n + 1)) _⦋1⦌, ((X (n + 1)).δ 1).hom v' = 0 ∧
      ((X (n + 1)).δ 0).hom v' = x ∧ ((p n).app _).hom v' = v := by
  have := hp n
  obtain ⟨u, hu1, hu0⟩ := (hX (n + 1)).1 x
  have hc : ∀ i : Fin 2, ((X n).δ i).hom (((p n).app _).hom u - v) = 0 := fun i => by
    rcases Fin.eq_zero_or_eq_succ i with rfl | ⟨i, rfl⟩
    · rw [map_sub, app_δ_apply, hu0, hv0, sub_self]
    · rw [Fin.fin_one_eq_zero i]
      change ((X n).δ 1).hom (((p n).app _).hom u - v) = 0
      rw [map_sub, app_δ_apply, hu1, map_zero, hv, sub_zero]
  obtain ⟨w, hw, hw0⟩ := (hX n).2 0 _ hc
  obtain ⟨w', hw', rfl⟩ := lift_normalized (p n) 1 w hw
  refine ⟨u - ((X (n + 1)).δ 0).hom w', ?_, ?_, ?_⟩
  · rw [map_sub, hu1, show ((X (n + 1)).δ (1 : Fin 2)).hom (((X (n + 1)).δ 0).hom w') = 0 from
      (δ_succ_δ_zero (G := X (n + 1)) (n := 0) 0 w').trans ((congrArg _ (hw' 1)).trans (map_zero _)),
      sub_zero]
  · rw [map_sub, hu0, δ_zero_δ_zero, show ((X (n + 1)).δ (1 : Fin 3)).hom w' = 0 from hw' 0,
      map_zero, sub_zero]
  · rw [map_sub, ← app_δ_apply, hw0, sub_sub_cancel]

include hX hp in
/-- **Towers of acyclic simplicial modules along Kan fibrations have acyclic limits.** -/
theorem towerLim_mooreAcyclic_of_fibration : MooreAcyclic (towerLim X p) := by
  refine ⟨fun x => ?_, fun k x hx => ?_⟩
  · let P : ∀ n, (X n) _⦋1⦌ → Prop := fun n v =>
      ((X n).δ 1).hom v = 0 ∧ ((X n).δ 0).hom v = x.1 n
    let f : ∀ n, {v // P n v} := fun n => Nat.rec (motive := fun n => {v // P n v})
      ⟨((hX 0).1 (x.1 0)).choose, ((hX 0).1 (x.1 0)).choose_spec⟩
      (fun n v => ⟨(tower_step₀' hX hp n (x.1 (n + 1)) v.1 v.2.1 (v.2.2.trans (x.2 n).symm)).choose,
        (tower_step₀' hX hp n (x.1 (n + 1)) v.1 v.2.1 (v.2.2.trans (x.2 n).symm)).choose_spec.1,
        (tower_step₀' hX hp n (x.1 (n + 1)) v.1 v.2.1 (v.2.2.trans (x.2 n).symm)).choose_spec.2.1⟩) n
    have hf : ∀ n, ((p n).app _).hom (f (n + 1)).1 = (f n).1 := fun n =>
      (tower_step₀' hX hp n (x.1 (n + 1)) (f n).1 (f n).2.1
        ((f n).2.2.trans (x.2 n).symm)).choose_spec.2.2
    exact ⟨⟨fun n => (f n).1, hf⟩, Subtype.ext (funext fun n => (f n).2.1),
      Subtype.ext (funext fun n => (f n).2.2)⟩
  · have hxn : ∀ n (i : Fin (k + 2)), ((X n).δ i).hom (x.1 n) = 0 := fun n i =>
      congrArg (fun s : (towerLim X p) _⦋k⦌ => s.1 n) (hx i)
    let P : ∀ n, (X n) _⦋k + 2⦌ → Prop := fun n v =>
      (∀ i : Fin (k + 2), ((X n).δ i.succ).hom v = 0) ∧ ((X n).δ 0).hom v = x.1 n
    let f : ∀ n, {v // P n v} := fun n => Nat.rec (motive := fun n => {v // P n v})
      ⟨((hX 0).2 k (x.1 0) (hxn 0)).choose, ((hX 0).2 k (x.1 0) (hxn 0)).choose_spec⟩
      (fun n v => ⟨(tower_step' hX hp n (x.1 (n + 1)) (hxn (n + 1)) v.1 v.2.1
          (v.2.2.trans (x.2 n).symm)).choose,
        (tower_step' hX hp n (x.1 (n + 1)) (hxn (n + 1)) v.1 v.2.1
          (v.2.2.trans (x.2 n).symm)).choose_spec.1,
        (tower_step' hX hp n (x.1 (n + 1)) (hxn (n + 1)) v.1 v.2.1
          (v.2.2.trans (x.2 n).symm)).choose_spec.2.1⟩) n
    have hf : ∀ n, ((p n).app _).hom (f (n + 1)).1 = (f n).1 := fun n =>
      (tower_step' hX hp n (x.1 (n + 1)) (hxn (n + 1)) (f n).1 (f n).2.1
        ((f n).2.2.trans (x.2 n).symm)).choose_spec.2.2
    exact ⟨⟨fun n => (f n).1, hf⟩, fun i => Subtype.ext (funext fun n => (f n).2.1 i),
      Subtype.ext (funext fun n => (f n).2.2)⟩

end tower

/-- **Acyclicity pulls back along levelwise bijective maps.** -/
theorem mooreAcyclic_of_bijective {A B : SimplicialObject (ModuleCat.{w} R)} (φ : A ⟶ B)
    (hφ : ∀ m, Function.Bijective (φ.app m).hom) (hB : MooreAcyclic B) : MooreAcyclic A := by
  have hz : ∀ {m} (a : A.obj m), (φ.app m).hom a = 0 → a = 0 := fun a ha =>
    (hφ _).1 (by rw [ha, map_zero])
  refine ⟨fun x => ?_, fun k x hx => ?_⟩
  · obtain ⟨v, hv1, hv0⟩ := hB.1 ((φ.app _).hom x)
    obtain ⟨w, rfl⟩ := (hφ _).2 v
    refine ⟨w, hz _ ?_, (hφ _).1 ?_⟩
    · rw [← app_δ_apply]; exact hv1
    · rw [← app_δ_apply]; exact hv0
  · obtain ⟨v, hv, hv0⟩ := hB.2 k ((φ.app _).hom x) fun i => by rw [app_δ_apply, hx i, map_zero]
    obtain ⟨w, rfl⟩ := (hφ _).2 v
    refine ⟨w, fun i => hz _ ?_, (hφ _).1 ?_⟩
    · rw [← app_δ_apply]; exact hv i
    · rw [← app_δ_apply]; exact hv0

/-- In degrees `≤ n` the quotient map is injective, for an arbitrary object of `SimplexCategoryᵒᵖ`. -/
lemma postq_injective' (G : SimplicialObject (ModuleCat.{w} R)) (n : ℕ) (l : SimplexCategoryᵒᵖ)
    (hl : l.unop.len ≤ n) : Function.Injective ((postq G n).app l).hom := by
  intro x y hxy
  have := (Submodule.Quotient.eq _).1 hxy
  have h := this l.unop.len hl (𝟙 l)
  rw [G.map_id] at h
  exact sub_eq_zero.1 h

section diagram

variable {J : Type u₁} [Category.{v₁} J] (K : J ⥤ SimplicialObject (ModuleCat.{w} R))

/-- The stages of the tower. -/
abbrev postX (n : ℕ) : SimplicialObject (ModuleCat.{max u₁ v₁ w} R) := (holimM R J).obj (postDiag K n)

/-- The transition maps. -/
abbrev postP (n : ℕ) : postX K (n + 1) ⟶ postX K n := (holimM R J).map (postDiagπ K n)

/-- **The comparison map to the tower limit.** -/
def postTowerMap : (holimM R J).obj K ⟶ towerLim (postX K) (postP K) where
  app m := ModuleCat.ofHom
    { toFun := fun s => ⟨fun n => (((holimM R J).map (postDiagq K n)).app m).hom s, fun _ => rfl⟩
      map_add' := fun _ _ => Subtype.ext (funext fun _ => map_add _ _ _)
      map_smul' := fun _ _ => Subtype.ext (funext fun _ => map_smul _ _ _) }
  naturality _ _ _ := rfl

variable {K}

/-- The values of an element of the tower limit. -/
abbrev tv {m : SimplexCategoryᵒᵖ} (t : (towerLim (postX K) (postP K)).obj m) (n : ℕ) (j : J)
    (l : SimplexCategoryᵒᵖ) (x : ((cyl.{w} (J := J) m.unop).obj j).obj l) :
    (postQ (K.obj j) n).obj l :=
  ((t.1 n).1 j l x).down

lemma tv_succ {m : SimplexCategoryᵒᵖ} (t : (towerLim (postX K) (postP K)).obj m) (n : ℕ) (j : J)
    (l : SimplexCategoryᵒᵖ) (x : ((cyl.{w} (J := J) m.unop).obj j).obj l) :
    ((postπ (K.obj j) n).app l).hom (tv t (n + 1) j l x) = tv t n j l x :=
  congrArg (fun r : famSub (postDiag K n) m.unop => (r.1 j l x).down) (t.2 n)

lemma tv_down {m : SimplexCategoryᵒᵖ} (t : (towerLim (postX K) (postP K)).obj m) (j : J)
    (l : SimplexCategoryᵒᵖ) (x : ((cyl.{w} (J := J) m.unop).obj j).obj l) (a : (K.obj j).obj l)
    {n M : ℕ} (hnM : n ≤ M) (h : ((postq (K.obj j) M).app l).hom a = tv t M j l x) :
    ((postq (K.obj j) n).app l).hom a = tv t n j l x := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hnM
  clear hnM
  induction d with
  | zero => exact h
  | succ d ih =>
    apply ih
    have h' : ((postq (K.obj j) (n + d + 1)).app l).hom a = tv t (n + d + 1) j l x := h
    rw [← tv_succ t (n + d) j l x, ← h']
    rfl

/-- The chosen representative at the matching stage. -/
def tRep {m : SimplexCategoryᵒᵖ} (t : (towerLim (postX K) (postP K)).obj m) (j : J)
    (l : SimplexCategoryᵒᵖ) (x : ((cyl.{w} (J := J) m.unop).obj j).obj l) : (K.obj j).obj l :=
  Function.surjInv (postq_surjective (K.obj j) l.unop.len l) (tv t l.unop.len j l x)

lemma tRep_spec {m : SimplexCategoryᵒᵖ} (t : (towerLim (postX K) (postP K)).obj m) (j : J)
    (l : SimplexCategoryᵒᵖ) (x : ((cyl.{w} (J := J) m.unop).obj j).obj l) (n : ℕ) :
    ((postq (K.obj j) n).app l).hom (tRep t j l x) = tv t n j l x := by
  have h0 := Function.surjInv_eq (postq_surjective (K.obj j) l.unop.len l) (tv t l.unop.len j l x)
  rcases le_total n l.unop.len with h | h
  · exact tv_down t j l x _ h h0
  · obtain ⟨a, ha⟩ := postq_surjective (K.obj j) n l (tv t n j l x)
    have h1 := tv_down t j l x a h ha
    have := postq_injective' (K.obj j) l.unop.len l le_rfl (h0.trans h1.symm)
    rw [show tRep t j l x = a from this, ha]

/-- **The comparison map is levelwise bijective.** -/
theorem postTowerMap_bijective (m : SimplexCategoryᵒᵖ) :
    Function.Bijective ((postTowerMap K).app m).hom := by
  refine ⟨fun s s' h => ?_, fun t => ?_⟩
  · apply Subtype.ext
    funext j l x
    have h' := congrArg (fun r : (towerLim (postX K) (postP K)).obj m =>
      ((r.1 l.unop.len).1 j l x).down) h
    exact ULift.ext (postq_injective' (K.obj j) l.unop.len l le_rfl h')
  · refine ⟨⟨fun j l x => ⟨tRep t j l x⟩, fun j l l' g x => ?_, fun {j j'} g l x => ?_⟩, ?_⟩
    · apply postq_injective' (K.obj j) l'.unop.len l' le_rfl
      change _ = ((postq (K.obj j) l'.unop.len).app l').hom (((K.obj j).map g).hom (tRep t j l x))
      rw [tRep_spec, app_map_apply, tRep_spec]
      exact (t.1 l'.unop.len).2.1 j g x
    · apply postq_injective' (K.obj j') l.unop.len l le_rfl
      change _ = ((postq (K.obj j') l.unop.len).app l).hom (((K.map g).app l).hom (tRep t j l x))
      rw [tRep_spec]
      change _ = ((postMap l.unop.len (K.map g)).app l).hom
        (((postq (K.obj j) l.unop.len).app l).hom (tRep t j l x))
      rw [tRep_spec]
      exact (t.1 l.unop.len).2.2 g l x
    · apply Subtype.ext
      funext n
      apply Subtype.ext
      funext j l x
      exact ULift.ext (tRep_spec t j l x n)

/-- **Passage to the limit**: Postnikov acyclicity of all stages gives acyclicity of `holimM K`. -/
theorem holimM_acyclic_of_postnikov (h : ∀ n, MooreAcyclic (postX K n)) :
    MooreAcyclic ((holimM R J).obj K) :=
  mooreAcyclic_of_bijective (postTowerMap K) postTowerMap_bijective
    (towerLim_mooreAcyclic_of_fibration h fun n =>
      holimM_fibration (postDiagπ K n) fun j =>
        fibration_of_surjective _ (postDiagπ_surjective K n j))

end diagram

end HolimTot

end StableAdams.EtaleHomotopyType
