module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.MarkedBead
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RightCone.HomIsoNaturality
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Counting marked beads; injectivity of the composition maps off the horn part

* `cnt l`: the number of marked beads (simplex not in the image of `f`) of a bead list;
* `nfB`: the normal form of a simplex of `𝔖B(u, v)`; it is additive on composites;
* `nf_rigMap_f`: the normal form of an image under `𝔖 f` is the pushed normal form; no marks;
* `cnt_κ`: a cube element in the horn gives no mark (`fac`), one off the horn gives one mark;
* **`cnt_π_le`**, **`cnt_π_eq`**: `π α t` has at most `|α|` marks, exactly `|α|` off the horn part;
* **`π_inj`**: off the horn parts, the composition maps are jointly injective (the decomposition
  of a normal word at its marked beads is unique).
-/

open CategoryTheory Limits Simplicial Opposite MonoidalCategory

namespace StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification

universe u

open SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

namespace CellData

variable {A B : SSet.{u}} {f : A ⟶ B} (D : CellData f)

/-- A bead of `B` is marked when its simplex is not in the image of `f`. -/
def Mk (f : A ⟶ B) {q : ℕ} (b : NB B q) : Prop := b.τ ∉ Set.range (f.app _)

open Classical in
/-- The number of marked beads. -/
noncomputable def cnt (f : A ⟶ B) {q : ℕ} (l : List (NB B q)) : ℕ := l.countP fun b => decide (Mk f b)

lemma cnt_nil {q : ℕ} : cnt f ([] : List (NB B q)) = 0 := rfl

lemma cnt_append {q : ℕ} (l₁ l₂ : List (NB B q)) : cnt f (l₁ ++ l₂) = cnt f l₁ + cnt f l₂ := by
  unfold cnt; exact List.countP_append

lemma cnt_cons_mk {q : ℕ} (b : NB B q) (l : List (NB B q)) (hb : Mk f b) :
    cnt f (b :: l) = cnt f l + 1 := by
  unfold cnt; rw [List.countP_cons_of_pos]; simpa using hb

lemma cnt_singleton_mk {q : ℕ} (b : NB B q) (hb : Mk f b) : cnt f [b] = 1 := by
  rw [cnt_cons_mk b [] hb]; rfl

lemma cnt_eq_zero {q : ℕ} (l : List (NB B q)) (h : ∀ b ∈ l, ¬ Mk f b) : cnt f l = 0 := by
  unfold cnt
  rw [List.countP_eq_zero]
  intro b hb
  simpa using h b hb

lemma cnt_push {q : ℕ} (l : List (NB A q)) : cnt f (l.map (NB.push f)) = 0 :=
  cnt_eq_zero _ fun b hb hmk => by
    obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
    exact hmk ⟨_, rfl⟩

/-- The normal form of a simplex of a hom of `𝔖B`. -/
noncomputable abbrev nfB {q : ℕ} {u v : B _⦋0⦌} (g : (HB u v).obj (op ⦋q⦌)) : List (NB B q) :=
  (nfF q).map (X := mkO B q u) (Y := mkO B q v) g

/-- Composition of simplices of homs of `𝔖B`. -/
abbrev cmpE {q : ℕ} {u v w : B _⦋0⦌} (g : (HB u v).obj (op ⦋q⦌)) (h : (HB v w).obj (op ⦋q⦌)) :
    (HB u w).obj (op ⦋q⦌) :=
  (g : mkO B q u ⟶ mkO B q v) ≫ (h : mkO B q v ⟶ mkO B q w)

lemma nfB_cmpE {q : ℕ} {u v w : B _⦋0⦌} (g : (HB u v).obj (op ⦋q⦌)) (h : (HB v w).obj (op ⦋q⦌)) :
    nfB (cmpE g h) = nfB g ++ nfB h :=
  (nfF q).map_comp (X := mkO B q u) (Y := mkO B q v) (Z := mkO B q w) g h

/-- **The normal form of an image under `𝔖 f`.** -/
lemma nf_rigMap_f [Mono f] {q : ℕ} {x y : A _⦋0⦌} (w : (HA x y).obj (op ⦋q⦌)) :
    nfB (((rigMap f).map (Rig.mk x) (Rig.mk y)).app _ w) =
      ((nfF q).map (X := mkO A q x) (Y := mkO A q y) w).map (NB.push f) := by
  obtain ⟨l', rfl⟩ := (nfEquiv q x y).surjective w
  obtain ⟨l, hn, h⟩ := l'
  exact (nf_rigMap_mono f l x y h hn).trans
    (congrArg (List.map (NB.push f)) (nfF_rz l x y h hn).symm)

lemma cnt_rigMap [Mono f] {q : ℕ} {x y : A _⦋0⦌} (w : (HA x y).obj (op ⦋q⦌)) :
    cnt f (nfB (((rigMap f).map (Rig.mk x) (Rig.mk y)).app _ w)) = 0 := by
  rw [nf_rigMap_f]; exact cnt_push _

lemma unmarked_rigMap [Mono f] {q : ℕ} {x y : A _⦋0⦌} (w : (HA x y).obj (op ⦋q⦌)) :
    ∀ b ∈ nfB (((rigMap f).map (Rig.mk x) (Rig.mk y)).app _ w), ¬ Mk f b := by
  rw [nf_rigMap_f]
  intro b hb hmk
  obtain ⟨b', -, rfl⟩ := List.mem_map.1 hb
  exact hmk ⟨_, rfl⟩

/-- A cube element in the horn comes from `A`. -/
lemma κ_of_H {q : ℕ} (i : D.I) (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∈ (D.H i).obj _) :
    ∃ w : (HA (D.s0 i) (D.s1 i)).obj (op ⦋q⦌),
      ((rigMap f).map (Rig.mk (D.s0 i)) (Rig.mk (D.s1 i))).app _ w = (D.κ i).app _ c :=
  D.fac i _ _ c hc

lemma cnt_κ_H {q : ℕ} (i : D.I) (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∈ (D.H i).obj _) :
    cnt f (nfB ((D.κ i).app _ c)) = 0 := by
  have := D.mono
  obtain ⟨w, hw⟩ := D.κ_of_H i c hc
  rw [← hw]
  exact cnt_rigMap w

lemma nf_κ_notH' {q : ℕ} (i : D.I) (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∉ (D.H i).obj _) :
    nfB ((D.κ i).app _ c) = [D.mb i c] := D.nf_κ_notH i c hc

lemma cnt_κ_notH {q : ℕ} (i : D.I) (c : (D.Cub i).obj (op ⦋q⦌)) (hc : c ∉ (D.H i).obj _) :
    cnt f (nfB ((D.κ i).app _ c)) = 1 := by
  rw [D.nf_κ_notH' i c hc]
  exact cnt_singleton_mk _ (D.mb_marked i c)

lemma cnt_κ_le {q : ℕ} (i : D.I) (c : (D.Cub i).obj (op ⦋q⦌)) :
    cnt f (nfB ((D.κ i).app _ c)) ≤ 1 := by
  by_cases hc : c ∈ (D.H i).obj _
  · rw [D.cnt_κ_H i c hc]; omega
  · rw [D.cnt_κ_notH i c hc]

lemma π_cons_app' (x y : A _⦋0⦌) (i : D.I) (α : List D.I) {q : ℕ}
    (t : (HA x (D.s0 i) ⊗ (D.Cub i ⊗ D.Pr (D.s1 i) y α)).obj (op ⦋q⦌)) :
    (D.π x y (i :: α)).app _ t = cmpE (((rigMap f).map (Rig.mk x) (Rig.mk (D.s0 i))).app _ t.1)
      (cmpE ((D.κ i).app _ t.2.1) ((D.π (D.s1 i) y α).app _ t.2.2)) := rfl

lemma nfB_π_cons {q : ℕ} (x y : A _⦋0⦌) (i : D.I) (α : List D.I)
    (t : (HA x (D.s0 i) ⊗ (D.Cub i ⊗ D.Pr (D.s1 i) y α)).obj (op ⦋q⦌)) :
    nfB ((D.π x y (i :: α)).app _ t) =
      nfB (((rigMap f).map (Rig.mk x) (Rig.mk (D.s0 i))).app _ t.1) ++
      (nfB ((D.κ i).app _ t.2.1) ++ nfB ((D.π (D.s1 i) y α).app _ t.2.2)) := by
  exact (nfB_cmpE _ _).trans (congrArg (nfB _ ++ ·) (nfB_cmpE _ _))

/-- **At most `|α|` marks.** -/
theorem cnt_π_le {q : ℕ} (α : List D.I) : ∀ (x y : A _⦋0⦌) (t : (D.Pr x y α).obj (op ⦋q⦌)),
    cnt f (nfB ((D.π x y α).app _ t)) ≤ α.length := by
  have := D.mono
  induction α with
  | nil => intro x y t; exact (cnt_rigMap (f := f) (x := x) (y := y) t).le
  | cons i α ih =>
    intro x y t
    refine (congrArg (cnt f) (D.nfB_π_cons x y i α t)).le.trans ?_
    rw [cnt_append, cnt_append, cnt_rigMap]
    have h1 := D.cnt_κ_le i t.2.1
    have h2 := ih (D.s1 i) y t.2.2
    simp only [List.length_cons]
    omega

/-- **Exactly `|α|` marks off the horn part.** -/
theorem cnt_π_eq {q : ℕ} (α : List D.I) : ∀ (x y : A _⦋0⦌) (t : (D.Pr x y α).obj (op ⦋q⦌)),
    t ∉ (D.Qr x y α).obj _ →
    cnt f (nfB ((D.π x y α).app _ t)) = α.length := by
  have := D.mono
  induction α with
  | nil => intro x y t _; exact cnt_rigMap (f := f) (x := x) (y := y) t
  | cons i α ih =>
    intro x y t ht
    have ht' : ¬ (t.2.1 ∈ (D.H i).obj _ ∨ t.2.2 ∈ (D.Qr (D.s1 i) y α).obj _) :=
      fun h => ht ((D.mem_Qr_cons x y i α t).2 h)
    push_neg at ht'
    refine (congrArg (cnt f) (D.nfB_π_cons x y i α t)).trans ?_
    rw [cnt_append, cnt_append, cnt_rigMap, D.cnt_κ_notH i t.2.1 ht'.1,
      ih (D.s1 i) y t.2.2 ht'.2]
    simp only [List.length_cons]
    omega

/-! ### Unique decomposition at the marks -/

lemma split_mk {q : ℕ} : ∀ (l₁ l₂ : List (NB B q)) (a b : NB B q) (r₁ r₂ : List (NB B q)),
    (∀ e ∈ l₁, ¬ Mk f e) → (∀ e ∈ l₂, ¬ Mk f e) → Mk f a → Mk f b →
    l₁ ++ a :: r₁ = l₂ ++ b :: r₂ → l₁ = l₂ ∧ a = b ∧ r₁ = r₂ := by
  intro l₁
  induction l₁ with
  | nil =>
    intro l₂ a b r₁ r₂ _ h₂ ha _ h
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons.injEq] at h
      exact ⟨rfl, h.1, h.2⟩
    | cons e l₂ =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ ha) (h₂ e List.mem_cons_self)
  | cons e l₁ ih =>
    intro l₂ a b r₁ r₂ h₁ h₂ ha hb h
    cases l₂ with
    | nil =>
      simp only [List.nil_append, List.cons_append, List.cons.injEq] at h
      exact absurd (h.1 ▸ hb) (h₁ e List.mem_cons_self)
    | cons e' l₂ =>
      simp only [List.cons_append, List.cons.injEq] at h
      obtain ⟨rfl, h⟩ := h
      obtain ⟨rfl, rfl, rfl⟩ := ih l₂ a b r₁ r₂ (fun c hc => h₁ c (List.mem_cons_of_mem _ hc))
        (fun c hc => h₂ c (List.mem_cons_of_mem _ hc)) ha hb h
      exact ⟨rfl, rfl, rfl⟩

lemma rigMap_app_inj [Mono f] {q : ℕ} {x y : A _⦋0⦌} {w w' : (HA x y).obj (op ⦋q⦌)}
    (h : ((rigMap f).map (Rig.mk x) (Rig.mk y)).app _ w = ((rigMap f).map (Rig.mk x) (Rig.mk y)).app _ w') :
    w = w' := by
  have := mono_app_aux f x y q
  exact (mono_iff_injective _).1 this h

/-- **Joint injectivity off the horn parts.** -/
theorem π_inj {q : ℕ} (α : List D.I) : ∀ (β : List D.I) (x y : A _⦋0⦌)
    (t : (D.Pr x y α).obj (op ⦋q⦌)) (t' : (D.Pr x y β).obj (op ⦋q⦌)),
    t ∉ (D.Qr x y α).obj _ → t' ∉ (D.Qr x y β).obj _ →
    (D.π x y α).app _ t = (D.π x y β).app _ t' →
    α = β ∧ HEq t t' := by
  have := D.mono
  induction α with
  | nil =>
    intro β x y t t' ht ht' h
    have hl := (D.cnt_π_eq [] x y t ht).symm.trans
      ((congrArg (fun g => cnt f (nfB g)) h).trans (D.cnt_π_eq β x y t' ht'))
    cases β with
    | nil => exact ⟨rfl, heq_of_eq (rigMap_app_inj h)⟩
    | cons _ _ => exact absurd hl (by simp)
  | cons i α ih =>
    intro β x y t t' ht ht' h
    have hl := (D.cnt_π_eq _ x y t ht).symm.trans
      ((congrArg (fun g => cnt f (nfB g)) h).trans (D.cnt_π_eq β x y t' ht'))
    cases β with
    | nil => exact absurd hl (by simp)
    | cons i' β =>
      have hq : ¬ (t.2.1 ∈ (D.H i).obj _ ∨ t.2.2 ∈ (D.Qr (D.s1 i) y α).obj _) :=
        fun h => ht ((D.mem_Qr_cons x y i α t).2 h)
      have hq' : ¬ (t'.2.1 ∈ (D.H i').obj _ ∨ t'.2.2 ∈ (D.Qr (D.s1 i') y β).obj _) :=
        fun h => ht' ((D.mem_Qr_cons x y i' β t').2 h)
      push_neg at hq hq'
      have hn := (D.nfB_π_cons x y i α t).symm.trans ((congrArg (fun g => nfB g) h).trans
        (D.nfB_π_cons x y i' β t'))
      rw [D.nf_κ_notH' i t.2.1 hq.1, D.nf_κ_notH' i' t'.2.1 hq'.1, List.singleton_append,
        List.singleton_append] at hn
      obtain ⟨e1, e2, e3⟩ := split_mk _ _ _ _ _ _ (unmarked_rigMap _) (unmarked_rigMap _)
        (D.mb_marked i _) (D.mb_marked i' _) hn
      obtain ⟨rfl, hc⟩ := D.mb_inj i _ _ hq.1 hq'.1 e2
      obtain ⟨rfl, ht2⟩ := ih β (D.s1 i) y t.2.2 t'.2.2 hq.2 hq'.2 (nfF_inj e3)
      rw [nf_rigMap_f, nf_rigMap_f] at e1
      have hw := nfF_inj (map_push_inj f e1)
      refine ⟨rfl, heq_of_eq ?_⟩
      obtain ⟨w, c, t2⟩ := t
      obtain ⟨w', c', t2'⟩ := t'
      simp only at hw hc ht2
      rw [hw, eq_of_heq hc, eq_of_heq ht2]

end CellData

end StableAdams.GammaSpaceHomotopyTheory.HomwiseAnodyneRigidification
