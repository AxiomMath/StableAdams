module

public import Mathlib.AlgebraicTopology.CechNerve
public import Mathlib.AlgebraicTopology.SimplicialObject.Homotopy
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Refinement maps of Čech nerves are simplicially homotopic

Let `φ ψ : F ⟶ G` be two maps of arrows with the same base component. The induced maps of Čech
nerves `C(F) ⟶ C(G)` are simplicially homotopic. The homotopy in degree `n` is
`h_i(u₀, …, u_n) = (φ u₀, …, φ u_i, ψ u_i, …, ψ u_n)`.

Consequently two refinement maps between covers induce homotopic maps of Čech nerves, and of
any functor applied degreewise (for example `π₀` of schemes): the Čech type of a covering is
well defined up to homotopy, independently of the chosen refinement.
-/

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial SimplexCategory

namespace StableAdams.EtaleHomotopyType

variable {C : Type u} [Category.{v} C] {F G : Arrow C} (φ ψ : F ⟶ G) (hr : φ.right = ψ.right)
  [∀ n : ℕ, HasWidePullback F.right (fun _ : Fin (n + 1) => F.left) fun _ => F.hom]
  [∀ n : ℕ, HasWidePullback G.right (fun _ : Fin (n + 1) => G.left) fun _ => G.hom]

namespace CechHomotopy

/-- The map of Čech nerves sending `(u₀, …, u_n)` to the tuple whose `k`-th entry is `φ u_{c k}`
or `ψ u_{c k}` according to `ε k`. -/
noncomputable def gen {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1)) (ε : Fin (m + 1) → Bool) :
    F.cechNerve.obj (op ⦋n⦌) ⟶ G.cechNerve.obj (op ⦋m⦌) :=
  WidePullback.lift (WidePullback.base _ ≫ φ.right)
    (fun k => WidePullback.π _ (c k) ≫ (if ε k then φ.left else ψ.left)) (fun k => by
      cases ε k
      · simp only [Bool.false_eq_true, ↓reduceIte, Category.assoc, Arrow.w, ← hr,
          WidePullback.π_arrow_assoc]
      · simp only [↓reduceIte, Category.assoc, Arrow.w, WidePullback.π_arrow_assoc])

variable {φ ψ hr}

@[reassoc (attr := simp)]
lemma gen_π {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1)) (ε : Fin (m + 1) → Bool) (k : Fin (m + 1)) :
    gen φ ψ hr c ε ≫ WidePullback.π _ k =
      WidePullback.π _ (c k) ≫ (if ε k then φ.left else ψ.left) :=
  WidePullback.lift_π _ _ _ _ _

@[reassoc (attr := simp)]
lemma gen_base {m n : ℕ} (c : Fin (m + 1) → Fin (n + 1)) (ε : Fin (m + 1) → Bool) :
    gen φ ψ hr c ε ≫ WidePullback.base _ = WidePullback.base _ ≫ φ.right :=
  WidePullback.lift_base _ _ _ _

lemma gen_congr {m n : ℕ} {c c' : Fin (m + 1) → Fin (n + 1)} {ε ε' : Fin (m + 1) → Bool}
    (hc : c = c') (hε : ε = ε') : gen φ ψ hr c ε = gen φ ψ hr c' ε' := by
  subst hc hε; rfl

@[reassoc]
lemma cechNerve_map_π {H : Arrow C}
    [∀ n : ℕ, HasWidePullback H.right (fun _ : Fin (n + 1) => H.left) fun _ => H.hom]
    {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (k : Fin (m + 1)) :
    H.cechNerve.map θ.op ≫ WidePullback.π _ k = WidePullback.π _ (θ.toOrderHom k) :=
  WidePullback.lift_π _ _ _ _ _

@[reassoc]
lemma cechNerve_map_base {H : Arrow C}
    [∀ n : ℕ, HasWidePullback H.right (fun _ : Fin (n + 1) => H.left) fun _ => H.hom]
    {m n : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) :
    H.cechNerve.map θ.op ≫ WidePullback.base _ = WidePullback.base _ :=
  WidePullback.lift_base _ _ _ _

lemma gen_comp_map {m m' n : ℕ} (c : Fin (m + 1) → Fin (n + 1)) (ε : Fin (m + 1) → Bool)
    (θ : ⦋m'⦌ ⟶ ⦋m⦌) :
    gen φ ψ hr c ε ≫ G.cechNerve.map θ.op = gen φ ψ hr (c ∘ θ.toOrderHom) (ε ∘ θ.toOrderHom) := by
  apply WidePullback.hom_ext
  · intro k
    rw [Category.assoc, cechNerve_map_π, gen_π, gen_π]
    rfl
  · rw [Category.assoc, cechNerve_map_base, gen_base, gen_base]

lemma map_comp_gen {m n n' : ℕ} (c : Fin (m + 1) → Fin (n + 1)) (ε : Fin (m + 1) → Bool)
    (θ : ⦋n⦌ ⟶ ⦋n'⦌) :
    F.cechNerve.map θ.op ≫ gen φ ψ hr c ε = gen φ ψ hr (θ.toOrderHom ∘ c) ε := by
  apply WidePullback.hom_ext
  · intro k
    rw [Category.assoc, gen_π, gen_π, cechNerve_map_π_assoc]
    rfl
  · rw [Category.assoc, gen_base, gen_base, cechNerve_map_base_assoc]

lemma mapCechNerve_φ (n : ℕ) :
    (Arrow.mapCechNerve φ).app (op ⦋n⦌) = gen φ ψ hr id (fun _ => true) := by
  apply WidePullback.hom_ext
  · intro k
    rw [gen_π]
    exact WidePullback.lift_π _ _ _ _ _
  · rw [gen_base]
    exact WidePullback.lift_base _ _ _ _

lemma mapCechNerve_ψ (n : ℕ) :
    (Arrow.mapCechNerve ψ).app (op ⦋n⦌) = gen φ ψ hr id (fun _ => false) := by
  apply WidePullback.hom_ext
  · intro k
    rw [gen_π]
    exact WidePullback.lift_π _ _ _ _ _
  · rw [gen_base, hr]
    exact WidePullback.lift_base _ _ _ _

lemma δ_toOrderHom_apply {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (SimplexCategory.δ i).toOrderHom k = i.succAbove k := rfl

lemma σ_toOrderHom_apply {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (SimplexCategory.σ i).toOrderHom k = i.predAbove k := rfl

/-- The `i`-th homotopy component `C(F)_n ⟶ C(G)_{n+1}`:
`(u₀, …, u_n) ↦ (φ u₀, …, φ u_i, ψ u_i, …, ψ u_n)`. -/
noncomputable def hom (φ ψ : F ⟶ G) (hr : φ.right = ψ.right) {n : ℕ} (i : Fin (n + 1)) :
    F.cechNerve.obj (op ⦋n⦌) ⟶ G.cechNerve.obj (op ⦋n + 1⦌) :=
  gen φ ψ hr (SimplexCategory.σ i).toOrderHom (fun k => decide (k.val ≤ i.val))

end CechHomotopy

open CechHomotopy

lemma val_succAbove' {n : ℕ} (i : Fin (n + 2)) (k : Fin (n + 1)) :
    (i.succAbove k).val = if k.val < i.val then k.val else k.val + 1 := by
  rcases lt_or_ge k.val i.val with h | h
  · rw [Fin.succAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; simp [h]
  · rw [Fin.succAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp [Nat.not_lt.mpr h]

lemma val_predAbove' {n : ℕ} (i : Fin (n + 1)) (k : Fin (n + 2)) :
    (i.predAbove k).val = if i.val < k.val then k.val - 1 else k.val := by
  rcases lt_or_ge i.val k.val with h | h
  · rw [Fin.predAbove_of_castSucc_lt _ _ (by simpa [Fin.lt_def] using h)]; simp [h]
  · rw [Fin.predAbove_of_le_castSucc _ _ (by simpa [Fin.le_def] using h)]
    simp [Nat.not_lt.mpr h]

/-- Index computations closing the homotopy identities. -/
syntax "cech_idx" : tactic
macro_rules
  | `(tactic| cech_idx) => `(tactic|
      (apply gen_congr <;> funext k <;>
        (try simp only [Function.comp_apply, δ_toOrderHom_apply, σ_toOrderHom_apply, id_eq]) <;>
        (try simp only [Fin.le_def, Fin.lt_def, Fin.val_castSucc, Fin.val_succ] at *) <;>
        first
        | (apply Fin.ext; (try simp only [val_succAbove', val_predAbove', Fin.val_castSucc,
            Fin.val_succ, Fin.val_last, Fin.val_zero]); (try split_ifs) <;> omega)
        | ((try simp only [val_succAbove', val_predAbove', Fin.val_castSucc, Fin.val_succ,
            Fin.val_last, Fin.val_zero, decide_eq_decide, decide_eq_true_eq,
            decide_eq_false_iff_not, Bool.decide_iff_dist]);
           (try split_ifs) <;> first | omega | (constructor <;> intro <;> omega) | simp <;> omega)))

/-- **Refinement maps of Čech nerves are simplicially homotopic.** Two maps of arrows with the
same base component induce simplicially homotopic maps of Čech nerves. -/
noncomputable def cechNerveHomotopy :
    SimplicialObject.Homotopy (Arrow.mapCechNerve φ) (Arrow.mapCechNerve ψ) where
  h i := hom φ ψ hr i
  h_zero_comp_δ_zero n := by
    rw [hom, SimplicialObject.δ, gen_comp_map, mapCechNerve_ψ (φ := φ) (hr := hr)]
    cech_idx
  h_last_comp_δ_last n := by
    rw [hom, SimplicialObject.δ, gen_comp_map, mapCechNerve_φ (ψ := ψ) (hr := hr)]
    cech_idx
  h_succ_comp_δ_castSucc_of_lt i j hij := by
    rw [hom, hom, SimplicialObject.δ, SimplicialObject.δ, gen_comp_map, map_comp_gen]
    cech_idx
  h_succ_comp_δ_castSucc_succ j := by
    rw [hom, hom, SimplicialObject.δ, gen_comp_map, gen_comp_map]
    cech_idx
  h_castSucc_comp_δ_succ_of_lt i j hji := by
    rw [hom, hom, SimplicialObject.δ, SimplicialObject.δ, gen_comp_map, map_comp_gen]
    cech_idx
  h_comp_σ_castSucc_of_le i j hij := by
    rw [hom, hom, SimplicialObject.σ, SimplicialObject.σ, gen_comp_map, map_comp_gen]
    cech_idx
  h_comp_σ_succ_of_lt i j hji := by
    rw [hom, hom, SimplicialObject.σ, SimplicialObject.σ, gen_comp_map, map_comp_gen]
    cech_idx

end StableAdams.EtaleHomotopyType
