module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Basic
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.BitVec
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Necklaces of a list of beads and gluing maps out of them

For a list of bead dimensions `m₁ + 1, …, m_k + 1` (`l : List ℕ` of the `mᵢ`), `shL l` is the
necklace shape `Δ[m₁ + 1] ∨ ⋯ ∨ Δ[m_k + 1]` (`N = Σ (mᵢ + 1)`, joints the partial sums). For a list
of simplices `σᵢ ∈ X_{mᵢ+1}` chaining from `x` (last vertex of `σᵢ` = first vertex of `σᵢ₊₁`),
**`glue`** is the map `neck (shL l) ⟶ X` restricting to `σᵢ` on the `i`-th bead; it sends `α` to `x`
and `ω` to the end of the chain.
-/

open CategoryTheory Opposite

namespace StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory

universe u

/-- **A chain of beads** `σᵢ ∈ X_{mᵢ+1}` with prescribed dimensions `l = (m₁, …, m_k)`. -/
inductive BD (X : SSet.{u}) : List ℕ → Type u where
  | nil : BD X []
  | cons {m : ℕ} {l : List ℕ} (σ : X.obj (op (SimplexCategory.mk (m + 1)))) (bs : BD X l) :
      BD X (m :: l)

open Simplicial

/-! ### List shapes -/

/-- The total length `Σ (mᵢ + 1)`. -/
def tot (l : List ℕ) : ℕ := match l with
  | List.nil => 0
  | m :: l => m + 1 + tot l

/-- The joints of a list shape (as natural numbers). -/
def isJ (l : List ℕ) (v : ℕ) : Bool := match l with
  | List.nil => v == 0
  | m :: l => v == 0 || (decide (m + 1 ≤ v) && isJ l (v - (m + 1)))

lemma isJ_zero (l : List ℕ) : isJ l 0 = true := by
  cases l <;> simp [isJ]

lemma isJ_cons (m : ℕ) (l : List ℕ) (v : ℕ) :
    isJ (m :: l) v = true ↔ v = 0 ∨ (m + 1 ≤ v ∧ isJ l (v - (m + 1)) = true) := by
  simp [isJ]

lemma isJ_tot (l : List ℕ) : isJ l (tot l) = true := by
  induction l with
  | nil => rfl
  | cons m l ih =>
    change isJ (m :: l) (m + 1 + tot l) = true
    rw [isJ_cons]
    right
    refine ⟨by omega, ?_⟩
    rw [show m + 1 + tot l - (m + 1) = tot l by omega]
    exact ih

/-- **The shape `Δ[m₁ + 1] ∨ ⋯ ∨ Δ[m_k + 1]`.** -/
def shL (l : List ℕ) : NShape where
  N := tot l
  J := Finset.univ.filter fun v => isJ l v.val = true
  h0 := by simp [isJ_zero]
  hN := by simp [isJ_tot]

lemma mem_J_shL (l : List ℕ) (v : Fin (tot l + 1)) : v ∈ (shL l).J ↔ isJ l v.val = true := by
  change v ∈ Finset.univ.filter _ ↔ _
  rw [Finset.mem_filter]
  simp

/-! ### Simplices of a list shape -/

section Shape

variable {m : ℕ} {l : List ℕ} {U : SimplexCategory}

/-- First and last values of an ordinal map, as natural numbers. -/
abbrev gF {N : ℕ} (g : U ⟶ ⦋N⦌) : ℕ := (g.toOrderHom 0).val

abbrev gL {N : ℕ} (g : U ⟶ ⦋N⦌) : ℕ := (g.toOrderHom (Fin.last U.len)).val

lemma gF_le {N : ℕ} (g : U ⟶ ⦋N⦌) (t : Fin (U.len + 1)) : gF g ≤ (g.toOrderHom t).val :=
  g.toOrderHom.monotone (Fin.zero_le t)

lemma le_gL {N : ℕ} (g : U ⟶ ⦋N⦌) (t : Fin (U.len + 1)) : (g.toOrderHom t).val ≤ gL g :=
  g.toOrderHom.monotone (Fin.le_last t)

lemma nok_iff {N : ℕ} (l : List ℕ) (hN : N = tot l) (g : U ⟶ ⦋tot l⦌) :
    NOk (shL l) g ↔ ∀ v, isJ l v = true → ¬ (gF g < v ∧ v < gL g) := by
  constructor
  · intro h v hv hlt
    have hvN : v < tot l + 1 := by
      have : (g.toOrderHom (Fin.last U.len)).val < tot l + 1 := (g.toOrderHom (Fin.last U.len)).isLt
      have h2 : v < (g.toOrderHom (Fin.last U.len)).val := hlt.2
      omega
    exact h ⟨v, hvN⟩ ((mem_J_shL l _).2 hv) ⟨Fin.lt_def.2 hlt.1, Fin.lt_def.2 hlt.2⟩
  · intro h j hj hlt
    exact h j.val ((mem_J_shL l j).1 hj) ⟨Fin.lt_def.1 hlt.1, Fin.lt_def.1 hlt.2⟩

/-- In the first bead: the last value is at most `m + 1`. -/
lemma nok_head {g : U ⟶ ⦋tot (m :: l)⦌} (hg : NOk (shL (m :: l)) g) (ha : gF g < m + 1) :
    gL g ≤ m + 1 := by
  by_contra hb
  exact (nok_iff (m :: l) rfl g).1 hg (m + 1) ((isJ_cons m l _).2 (Or.inr ⟨le_rfl, by
    rw [Nat.sub_self]; exact isJ_zero l⟩)) ⟨ha, by omega⟩

/-- An ordinal map into the first bead. -/
def cut (g : U ⟶ ⦋tot (m :: l)⦌) (hb : gL g ≤ m + 1) : U ⟶ ⦋m + 1⦌ :=
  SimplexCategory.mkHom ⟨fun t => ⟨(g.toOrderHom t).val, by have := le_gL g t; omega⟩,
    fun s t hst => Fin.le_def.2 (Fin.le_def.1 (g.toOrderHom.monotone hst))⟩

lemma cut_val (g : U ⟶ ⦋tot (m :: l)⦌) (hb : gL g ≤ m + 1) (t : Fin (U.len + 1)) :
    ((cut g hb).toOrderHom t).val = (g.toOrderHom t).val := rfl

/-- An ordinal map beyond the first bead, shifted into the rest. -/
def shift (g : U ⟶ ⦋tot (m :: l)⦌) (ha : m + 1 ≤ gF g) : U ⟶ ⦋tot l⦌ :=
  SimplexCategory.mkHom ⟨fun t => ⟨(g.toOrderHom t).val - (m + 1), by
      have : (g.toOrderHom t).val < m + 1 + tot l + 1 := (g.toOrderHom t).isLt
      omega⟩,
    fun s t hst => Fin.le_def.2 (by
      have := Fin.le_def.1 (g.toOrderHom.monotone hst)
      simp only; omega)⟩

lemma shift_val (g : U ⟶ ⦋tot (m :: l)⦌) (ha : m + 1 ≤ gF g) (t : Fin (U.len + 1)) :
    ((shift g ha).toOrderHom t).val = (g.toOrderHom t).val - (m + 1) := rfl

lemma nok_shift {g : U ⟶ ⦋tot (m :: l)⦌} (hg : NOk (shL (m :: l)) g) (ha : m + 1 ≤ gF g) :
    NOk (shL l) (shift g ha) := by
  rw [nok_iff l rfl]
  intro v hv hlt
  refine (nok_iff (m :: l) rfl g).1 hg (v + (m + 1)) ((isJ_cons m l _).2 (Or.inr ⟨by omega, by
    rw [Nat.add_sub_cancel]; exact hv⟩)) ⟨?_, ?_⟩
  · have h1 : (g.toOrderHom 0).val - (m + 1) < v := hlt.1
    have : m + 1 ≤ (g.toOrderHom 0).val := ha
    change (g.toOrderHom 0).val < v + (m + 1)
    omega
  · have h2 : v < (g.toOrderHom (Fin.last U.len)).val - (m + 1) := hlt.2
    change v + (m + 1) < (g.toOrderHom (Fin.last U.len)).val
    omega

lemma cut_comp {V : SimplexCategory} (θ : V ⟶ U) (g : U ⟶ ⦋tot (m :: l)⦌) (hb : gL g ≤ m + 1)
    (hb' : gL (θ ≫ g) ≤ m + 1) : cut (θ ≫ g) hb' = θ ≫ cut g hb := by
  ext t : 3; rfl

lemma shift_comp {V : SimplexCategory} (θ : V ⟶ U) (g : U ⟶ ⦋tot (m :: l)⦌) (ha : m + 1 ≤ gF g)
    (ha' : m + 1 ≤ gF (θ ≫ g)) : shift (θ ≫ g) ha' = θ ≫ shift g ha := by
  ext t : 3; rfl

end Shape

/-! ### Gluing -/

section Glue

variable {X : SSet.{u}}

/-- The first vertex of a simplex of positive dimension. -/
abbrev v0 {m : ℕ} (σ : X _⦋m + 1⦌) : X _⦋0⦌ := X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ 0).op σ

/-- The last vertex of a simplex of positive dimension. -/
abbrev v1 {m : ℕ} (σ : X _⦋m + 1⦌) : X _⦋0⦌ :=
  X.map (SimplexCategory.const ⦋0⦌ ⦋m + 1⦌ (Fin.last _)).op σ

/-- The beads chain from `x` to `y`. -/
def ChS (x y : X _⦋0⦌) {l : List ℕ} (bs : BD X l) : Prop := match bs with
  | .nil => x = y
  | .cons σ bs => v0 σ = x ∧ ChS (v1 σ) y bs

/-- The constant simplex at a vertex. -/
abbrev cstU (U : SimplexCategory) (x : X _⦋0⦌) : X.obj (op U) :=
  X.map (SimplexCategory.const U ⦋0⦌ 0).op x

lemma map_map_eq {U V W : SimplexCategory} (σ : X.obj (op W)) (φ : U ⟶ V) (ψ : V ⟶ W)
    (χ : U ⟶ W) (h : φ ≫ ψ = χ) : X.map φ.op (X.map ψ.op σ) = X.map χ.op σ := by
  rw [← h, op_comp, Functor.map_comp_apply]

lemma map_eq_of {U W : SimplexCategory} (σ : X.obj (op W)) {φ ψ : U ⟶ W} (h : φ = ψ) :
    X.map φ.op σ = X.map ψ.op σ := by rw [h]

/-- The value of the glued map on a simplex of the necklace. -/
def gval {l : List ℕ} (bs : BD X l) (x : X _⦋0⦌) {U : SimplexCategory} (g : U ⟶ ⦋tot l⦌)
    (hg : NOk (shL l) g) : X.obj (op U) := match l, bs, g, hg with
  | _, .nil, _, _ => cstU U x
  | _, .cons (m := m) (l := l) σ bs, g, hg =>
      if ha : gF g < m + 1 then X.map (cut (m := m) (l := l) g (nok_head hg ha)).op σ
      else gval bs (v1 σ) (shift (m := m) (l := l) g (by omega))
        (nok_shift (m := m) (l := l) hg (by omega))

lemma gval_nil (x : X _⦋0⦌) {U : SimplexCategory} (g : U ⟶ ⦋tot []⦌) (hg) :
    gval (BD.nil : BD X []) x g hg = cstU U x := rfl

lemma gval_cons_lt {m : ℕ} {l : List ℕ} (σ : X _⦋m + 1⦌) (bs : BD X l) (x : X _⦋0⦌)
    {U : SimplexCategory} (g : U ⟶ ⦋tot (m :: l)⦌) (hg : NOk (shL (m :: l)) g)
    (ha : gF g < m + 1) :
    gval (BD.cons σ bs) x g hg = X.map (cut (m := m) (l := l) g (nok_head hg ha)).op σ := by
  simp only [gval, ha, ↓reduceDIte]

lemma gval_cons_ge {m : ℕ} {l : List ℕ} (σ : X _⦋m + 1⦌) (bs : BD X l) (x : X _⦋0⦌)
    {U : SimplexCategory} (g : U ⟶ ⦋tot (m :: l)⦌) (hg : NOk (shL (m :: l)) g)
    (ha : m + 1 ≤ gF g) :
    gval (BD.cons σ bs) x g hg = gval bs (v1 σ) (shift (m := m) (l := l) g ha) (nok_shift hg ha) := by
  simp only [gval, show ¬ gF g < m + 1 by omega, ↓reduceDIte]

lemma cstU_map {U V : SimplexCategory} (θ : V ⟶ U) (x : X _⦋0⦌) :
    X.map θ.op (cstU U x) = cstU V x :=
  map_map_eq x _ _ _ (by ext t : 3; simp)

/-- On a map constant at the start, the glued value is constant at the start vertex. -/
lemma gval_start {l : List ℕ} (bs : BD X l) (x y : X _⦋0⦌) (h : ChS x y bs) {U : SimplexCategory}
    (g : U ⟶ ⦋tot l⦌) (hg : NOk (shL l) g) (h0 : gL g = 0) :
    gval bs x g hg = cstU U x := by
  cases bs with
  | nil => rfl
  | @cons m l σ bs =>
    have h0' : (g.toOrderHom (Fin.last U.len)).val = 0 := h0
    have ha : gF g < m + 1 := by
      have : (g.toOrderHom 0).val ≤ (g.toOrderHom (Fin.last U.len)).val := gF_le g (Fin.last _)
      change (g.toOrderHom 0).val < m + 1
      omega
    refine (gval_cons_lt σ bs x g hg ha).trans ?_
    rw [← (h.1 : v0 σ = x)]
    refine (map_map_eq σ _ _ _ ?_).symm
    ext t : 3
    have := le_gL g t
    exact Fin.ext (by rw [cut_val]; simp; omega)

/-- **Naturality of the glued values.** -/
theorem gval_comp {l : List ℕ} (bs : BD X l) (x y : X _⦋0⦌) (h : ChS x y bs)
    {U V : SimplexCategory} (θ : V ⟶ U) (g : U ⟶ ⦋tot l⦌) (hg : NOk (shL l) g) :
    gval bs x (θ ≫ g) (hg.comp θ) = X.map θ.op (gval bs x g hg) := by
  induction bs generalizing x y U V with
  | nil => exact (cstU_map θ x).symm
  | @cons m l σ bs ih =>
    by_cases ha : gF g < m + 1
    · refine Eq.trans ?_ (congrArg (X.map θ.op) (gval_cons_lt σ bs x g hg ha)).symm
      by_cases ha' : gF (θ ≫ g) < m + 1
      · refine (gval_cons_lt σ bs x (θ ≫ g) _ ha').trans ?_
        exact (map_map_eq σ _ _ _ (cut_comp θ g (nok_head (m := m) (l := l) hg ha) _).symm).symm
      · refine (gval_cons_ge σ bs x (θ ≫ g) _ (by omega)).trans ?_
        have hb := nok_head (m := m) (l := l) hg ha
        have hc : ∀ t, ((θ ≫ g).toOrderHom t).val = m + 1 := fun t => by
          have h1 := gF_le (θ ≫ g) t
          have h2 := le_gL g (θ.toOrderHom t)
          have h3 : ¬ ((θ ≫ g).toOrderHom 0).val < m + 1 := ha'
          have h4 : (g.toOrderHom (Fin.last U.len)).val ≤ m + 1 := hb
          change ((g.toOrderHom (θ.toOrderHom t))).val = m + 1
          change ((θ ≫ g).toOrderHom 0).val ≤ ((g.toOrderHom (θ.toOrderHom t))).val at h1
          omega
        refine (gval_start bs (v1 σ) y h.2 _ _ ?_).trans ?_
        · change ((θ ≫ g).toOrderHom (Fin.last V.len)).val - (m + 1) = 0
          rw [hc]; omega
        refine (map_map_eq σ _ _ _ rfl).trans (Eq.trans (map_eq_of σ ?_) (map_map_eq σ _ _ _ rfl).symm)
        ext t : 3
        exact Fin.ext ((by simp : _ = m + 1).trans (hc t).symm)
    · have ha' : ¬ gF (θ ≫ g) < m + 1 := fun h' =>
        ha (lt_of_le_of_lt (gF_le g (θ.toOrderHom 0)) h')
      refine (gval_cons_ge σ bs x (θ ≫ g) _ (by omega)).trans ?_
      refine Eq.trans ?_ (congrArg (X.map θ.op) (gval_cons_ge σ bs x g hg (by omega))).symm
      refine Eq.trans ?_ (ih (v1 σ) y h.2 θ (shift (m := m) (l := l) g (by omega))
        (nok_shift (m := m) (l := l) hg (by omega)))
      congr 1

/-- **The glued map** `neck (shL l) ⟶ X` of a chain of beads. -/
def glue {l : List ℕ} (bs : BD X l) (x y : X _⦋0⦌) (h : ChS x y bs) : neck.{u} (shL l) ⟶ X where
  app U := ↾fun a => gval bs x a.g a.ok
  naturality U V θ := by
    ext a
    exact gval_comp bs x y h θ.unop a.g a.ok

lemma glue_app {l : List ℕ} (bs : BD X l) (x y : X _⦋0⦌) (h : ChS x y bs) {U : SimplexCategoryᵒᵖ}
    (a : (neck.{u} (shL l)).obj U) : (glue bs x y h).app U a = gval bs x a.g a.ok := rfl

lemma cstU_zero (x : X _⦋0⦌) : cstU ⦋0⦌ x = x := by
  unfold cstU
  rw [show SimplexCategory.const ⦋0⦌ ⦋0⦌ 0 = 𝟙 _ from SimplexCategory.const_eq_id, op_id,
    Functor.map_id_apply]

lemma glue_α {l : List ℕ} (bs : BD X l) (x y : X _⦋0⦌) (h : ChS x y bs) :
    (glue bs x y h).app _ (nα (shL l)) = x :=
  (gval_start bs x y h _ _ rfl).trans (cstU_zero x)

lemma gval_end {l : List ℕ} (bs : BD X l) (x y : X _⦋0⦌) (h : ChS x y bs) {U : SimplexCategory}
    (g : U ⟶ ⦋tot l⦌) (hg : NOk (shL l) g) (h0 : gF g = tot l) :
    gval bs x g hg = cstU U y := by
  induction bs generalizing x y U with
  | nil => exact congrArg (cstU U) (h : x = y)
  | @cons m l σ bs ih =>
    have ht : tot (m :: l) = m + 1 + tot l := rfl
    have h0' : (g.toOrderHom 0).val = m + 1 + tot l := h0.trans ht
    by_cases ha : gF g < m + 1
    · have hz : tot l = 0 := by change (g.toOrderHom 0).val < m + 1 at ha; omega
      refine (gval_cons_lt σ bs x g hg ha).trans ?_
      have hy : v1 σ = y := by
        have e1 := gval_start bs (v1 σ) y h.2 (U := ⦋0⦌) (SimplexCategory.const _ _ 0)
          (fun _ _ h => (lt_irrefl _ (h.1.trans h.2)).elim) rfl
        have e2 := ih (v1 σ) y h.2 (U := ⦋0⦌) (SimplexCategory.const _ _ 0)
          (fun _ _ h => (lt_irrefl _ (h.1.trans h.2)).elim) (by simp [hz])
        rw [cstU_zero] at e1 e2
        exact e1.symm.trans e2
      rw [← hy]
      refine Eq.trans ?_ (map_map_eq σ _ _ _ rfl).symm
      refine map_eq_of σ ?_
      ext t : 3
      have h1 := gF_le g t
      have h2 : (g.toOrderHom t).val < m + 1 + tot l + 1 := (g.toOrderHom t).isLt
      change (g.toOrderHom 0).val ≤ (g.toOrderHom t).val at h1
      exact Fin.ext (by rw [cut_val]; simp; omega)
    · refine (gval_cons_ge σ bs x g hg (by omega)).trans ?_
      exact ih (v1 σ) y h.2 _ _ (by
        change (g.toOrderHom 0).val - (m + 1) = tot l
        omega)

lemma glue_ω {l : List ℕ} (bs : BD X l) (x y : X _⦋0⦌) (h : ChS x y bs) :
    (glue bs x y h).app _ (nω (shL l)) = y :=
  (gval_end bs x y h _ _ rfl).trans (cstU_zero y)

end Glue

end StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
