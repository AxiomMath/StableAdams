module

public import Mathlib.Combinatorics.Quiver.Covering
public import StableAdams.Combinatorics.Quiver.SignedWalk
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Combinatorics.Quiver.ReducedWalkGroupoid

@[expose] public section

/-!
# The reduced-walk cover is an oriented tree with unique path lifting

For the cover
`DegreewiseHammockComparison.SignedPath.Cover V x` of an arbitrary quiver (loops, parallel generators and disconnected
quivers included):

* `vl`: a cover vertex is determined by its list of signed letters (`vl_injective`);
* `edge_vl`: every cover edge `P → Q` labelled `e` appends `e⁺` to `P` or deletes a final `e⁻`
  from `P`; `adj_parent`: a vertex is adjacent to its parent (delete the last letter);
* **`isOrientedTree`**: the cover is an oriented tree in the stipulated multiplicity-sensitive
  sense (no loops, no parallel or antiparallel generators, connected and acyclic underlying
  graph);
* `isCovering`: the projection is a covering of quivers (bijective on stars and costars);
* **`lift_start`** (`pathStar_bijective`) and **`lift_end`** (`pathCostar_bijective`): every
  positive path has a unique lift with a given starting lift, and a unique lift with a given
  ending lift.

The generic `pathCostar_bijective` for prefunctors with bijective costars is proved here (Mathlib
has the star version `Prefunctor.pathStar_bijective`).
-/

open CategoryTheory Quiver

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathCover

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.SignedPath StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathRed

/-! ### Lifting of paths ending at a given vertex -/

section Costar

variable {U : Type*} [Quiver U] {W : Type*} [Quiver W] (φ : U ⥤q W)

/-- Paths ending at `v`. -/
abbrev PathCostar (v : U) : Type _ := Σ u : U, Path u v

/-- A prefunctor induces a map of path costars. -/
def pathCostar (v : U) : PathCostar v → PathCostar (φ.obj v) := fun p =>
  ⟨φ.obj p.1, φ.mapPath p.2⟩

lemma length_of_heq {a a' b : W} (p : Path a b) (p' : Path a' b) (h : a = a') (hh : p ≍ p') :
    p.length = p'.length := by
  subst h
  rw [eq_of_heq hh]

theorem pathCostar_injective (hφ : ∀ v, Function.Injective (φ.costar v)) (v : U) :
    Function.Injective (pathCostar φ v) := by
  rintro ⟨u₁, p₁⟩
  induction p₁ with
  | nil =>
    rintro ⟨u₂, p₂⟩ h
    cases p₂ with
    | nil => rfl
    | cons p₂ e₂ =>
      simp only [pathCostar, Prefunctor.mapPath_nil, Prefunctor.mapPath_cons,
        Sigma.mk.inj_iff] at h
      have := length_of_heq _ _ h.1 h.2
      simp at this
  | cons p₁ e₁ ih =>
    rename_i w₁ v₁
    rintro ⟨u₂, p₂⟩ h
    cases p₂ with
    | nil =>
      simp only [pathCostar, Prefunctor.mapPath_nil, Prefunctor.mapPath_cons,
        Sigma.mk.inj_iff] at h
      have := length_of_heq _ _ h.1 h.2
      simp at this
    | cons p₂ e₂ =>
      rename_i w₂
      simp only [pathCostar, Prefunctor.mapPath_cons, Sigma.mk.inj_iff] at h
      obtain ⟨h1, h2⟩ := h
      rw [← Path.cast_eq_iff_heq h1 rfl, Path.cast_cons] at h2
      have hw := Path.obj_eq_of_cons_eq_cons h2
      have hp := Path.heq_of_cons_eq_cons h2
      have he := HEq.trans (Hom.cast_heq rfl rfl _).symm (Path.hom_heq_of_cons_eq_cons h2)
      have hc : φ.costar v₁ ⟨w₁, e₁⟩ = φ.costar v₁ ⟨w₂, e₂⟩ := by
        simp only [Prefunctor.costar_apply, Sigma.mk.inj_iff]
        exact ⟨hw, he⟩
      cases hφ v₁ hc
      have hpc : pathCostar φ w₁ ⟨u₁, p₁⟩ = pathCostar φ w₁ ⟨u₂, p₂⟩ := by
        simp only [pathCostar, Sigma.mk.inj_iff]
        exact ⟨h1, HEq.trans (Path.cast_heq h1 rfl _).symm hp⟩
      cases ih hpc
      rfl

theorem pathCostar_surjective (hφ : ∀ v, Function.Surjective (φ.costar v)) (v : U) :
    Function.Surjective (pathCostar φ v) := by
  suffices H : ∀ (a b : W) (π : Path a b) (v : U) (hv : φ.obj v = b),
      ∃ (u : U) (p : Path u v), φ.obj u = a ∧ φ.mapPath p ≍ π by
    rintro ⟨a, π⟩
    obtain ⟨u, p, hu, hp⟩ := H a _ π v rfl
    exact ⟨⟨u, p⟩, by simp only [pathCostar, Sigma.mk.inj_iff]; exact ⟨hu, hp⟩⟩
  intro a b π
  induction π with
  | nil =>
    intro v hv
    subst hv
    exact ⟨v, Path.nil, rfl, HEq.rfl⟩
  | cons π e ih =>
    rename_i c b
    intro v hv
    subst hv
    obtain ⟨⟨w, f⟩, hf⟩ := hφ v ⟨c, e⟩
    simp only [Prefunctor.costar_apply, Sigma.mk.inj_iff] at hf
    obtain ⟨hw, hfe⟩ := hf
    obtain ⟨u, p, hu, hp⟩ := ih w hw
    refine ⟨u, p.cons f, hu, ?_⟩
    rw [Prefunctor.mapPath_cons]
    subst hu hw
    rw [eq_of_heq hp, eq_of_heq hfe]

/-- **Paths lift uniquely with a prescribed ending lift** along a prefunctor with bijective
costars. -/
theorem pathCostar_bijective (hφ : ∀ v, Function.Bijective (φ.costar v)) (v : U) :
    Function.Bijective (pathCostar φ v) :=
  ⟨pathCostar_injective φ (fun v => (hφ v).1) v, pathCostar_surjective φ (fun v => (hφ v).2) v⟩

end Costar

variable {V : Type u} [Quiver.{v} V] {x : V}

/-! ### Letter lists -/

/-- A signed letter with its endpoints. -/
abbrev Sig (V : Type u) [Quiver.{v} V] : Type (max u v) := Σ a b : V, Letter a b

/-- The list of letters of a walk. -/
def wl : {y : V} → Walk V x y → List (Sig V)
  | _, .nil => []
  | _, .cons p l => wl p ++ [⟨_, _, l⟩]

lemma wl_cast {y y' : V} (h : y = y') (p : Walk V x y) : wl (p.cast h) = wl p := by
  subst h; rfl

lemma wl_inj : ∀ {y y' : V} (p : Walk V x y) (p' : Walk V x y'), wl p = wl p' → y = y' ∧ p ≍ p'
  | _, _, .nil, .nil, _ => ⟨rfl, HEq.rfl⟩
  | _, _, .nil, .cons _ _, h => by simp [wl] at h
  | _, _, .cons _ _, .nil, h => by simp [wl] at h
  | _, _, .cons p l, .cons p' l', h => by
    simp only [wl] at h
    obtain ⟨h1, h2⟩ := List.append_inj' h rfl
    obtain ⟨hy, hp⟩ := wl_inj p p' h1
    subst hy
    cases eq_of_heq hp
    have h3 := List.singleton_inj.1 h2
    cases h3
    exact ⟨rfl, HEq.rfl⟩

/-- The letters of a cover vertex. -/
def vl (P : Cover V x) : List (Sig V) := wl P.1.2

lemma vl_injective : Function.Injective (vl (V := V) (x := x)) := by
  rintro ⟨⟨y, p⟩, hp⟩ ⟨⟨y', p'⟩, hp'⟩ h
  obtain ⟨hy, hpp⟩ := wl_inj p p' h
  subst hy
  cases eq_of_heq hpp
  rfl

lemma wl_push {b c : V} (p : Walk V x b) (l : Letter b c) :
    wl (push p l) = wl p ++ [⟨_, _, l⟩] ∨ wl p = wl (push p l) ++ [⟨_, _, l.inv⟩] := by
  cases p with
  | nil => exact Or.inl rfl
  | cons q l' =>
    rw [push_cons]
    split_ifs with h
    · obtain ⟨hca, hl⟩ := h
      subst hca
      change l = l'.inv at hl
      subst hl
      right
      rw [wl_cast, Letter.inv_inv]
      rfl
    · exact Or.inl rfl

lemma red_cons_of_reduced {b c : V} {p : Walk V x b} (hp : Reduced p) (l : Letter b c) :
    red (p.cons l) = push p l := by
  change push (red p) l = _
  rw [red_of_reduced p hp]

/-- **Cover edges append a positive letter or delete a final negative letter.** -/
theorem edge_vl {P Q : Cover V x} (f : P ⟶ Q) :
    vl Q = vl P ++ [⟨_, _, Letter.pos f.e⟩] ∨ vl P = vl Q ++ [⟨_, _, Letter.neg f.e⟩] := by
  obtain ⟨z, e, hf⟩ := f
  subst hf
  change wl (red (P.1.2.cons (Letter.pos e))) = _ ∨ _ = wl (red (P.1.2.cons (Letter.pos e))) ++ _
  rw [red_cons_of_reduced P.2]
  exact wl_push _ _

lemma length_vl_of_edge {P Q : Cover V x} (f : P ⟶ Q) :
    (vl Q).length = (vl P).length + 1 ∨ (vl P).length = (vl Q).length + 1 := by
  rcases edge_vl f with h | h
  · left; rw [h]; simp
  · right; rw [h]; simp

/-- The sign of a letter. -/
def sgn {a b : V} : Letter a b → Bool
  | .pos _ => true
  | .neg _ => false

/-! ### Parents -/

/-- The parent of a nonroot vertex: delete the last letter. -/
def parentOf {b c : V} (q : Walk V x b) (l : Letter b c) (h : Reduced (q.cons l)) : Cover V x :=
  ⟨⟨b, q⟩, h.1⟩

lemma vl_cons {b c : V} (q : Walk V x b) (l : Letter b c) (h : Reduced (q.cons l)) :
    vl (⟨⟨c, q.cons l⟩, h⟩ : Cover V x) = vl (parentOf q l h) ++ [⟨_, _, l⟩] := rfl

/-- **A vertex is adjacent to its parent.** -/
theorem adj_parent {b c : V} (q : Walk V x b) (l : Letter b c) (h : Reduced (q.cons l)) :
    (undirected (Cover V x)).Adj (parentOf q l h) ⟨⟨c, q.cons l⟩, h⟩ := by
  refine ⟨fun heq => ?_, ?_⟩
  · have := congrArg (fun P => (vl P).length) heq
    simp [vl_cons] at this
  · cases l with
    | pos e =>
      left
      refine ⟨⟨_, e, ?_⟩⟩
      refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
      exact red_of_reduced _ h
    | neg e =>
      right
      refine ⟨⟨_, e, ?_⟩⟩
      refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
      change red ((q.cons (Letter.neg e)).cons (Letter.pos e)) = q
      rw [red_cons_of_reduced h, push_cons, dite_eq_left ⟨rfl, rfl⟩]
      rfl

lemma adj_vl {P Q : Cover V x} (h : (undirected (Cover V x)).Adj P Q) :
    (∃ σ, vl Q = vl P ++ [σ]) ∨ (∃ σ, vl P = vl Q ++ [σ]) := by
  rcases h.2 with hf | hf
  · obtain ⟨f⟩ := hf
    rcases edge_vl f with h | h
    · exact Or.inl ⟨_, h⟩
    · exact Or.inr ⟨_, h⟩
  · obtain ⟨f⟩ := hf
    rcases edge_vl f with h | h
    · exact Or.inr ⟨_, h⟩
    · exact Or.inl ⟨_, h⟩

/-! ### The tree -/

lemma reachable_root : ∀ {y : V} (p : Walk V x y) (hp : Reduced p),
    (undirected (Cover V x)).Reachable (Cover.root x) ⟨⟨y, p⟩, hp⟩
  | _, .nil, _ => SimpleGraph.Reachable.refl _
  | _, .cons q l, h => (reachable_root q h.1).trans (adj_parent q l h).reachable

theorem connected : (undirected (Cover V x)).Connected := by
  have : Nonempty (Cover V x) := ⟨Cover.root x⟩
  refine SimpleGraph.Connected.mk fun P Q => ?_
  have hP := reachable_root P.1.2 P.2
  have hQ := reachable_root Q.1.2 Q.2
  exact hP.symm.trans hQ

lemma lower_unique {P Q R : Cover V x} (hQ : ∃ σ, vl P = vl Q ++ [σ])
    (hR : ∃ σ, vl P = vl R ++ [σ]) : Q = R := by
  obtain ⟨σ, hσ⟩ := hQ
  obtain ⟨τ, hτ⟩ := hR
  exact vl_injective (List.append_inj' (hσ.symm.trans hτ) rfl).1

theorem acyclic : (undirected (Cover V x)).IsAcyclic := by
  classical
  intro v c hc
  obtain ⟨w, hw, hmax⟩ := c.support.toFinset.exists_max_image (fun P => (vl P).length)
    ⟨v, by simp⟩
  rw [List.mem_toFinset] at hw
  set c' := c.rotate w hw
  have hc' : c'.IsCycle := (SimpleGraph.Walk.isCycle_rotate hw).2 hc
  have hnil := hc'.not_nil
  have ha := c'.adj_snd hnil
  have hb := c'.adj_penultimate hnil
  have hab := hc'.snd_ne_penultimate
  have hsa : c'.snd ∈ c.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff c w hw).1 (c'.getVert_mem_support 1)
  have hsb : c'.penultimate ∈ c.support :=
    (SimpleGraph.Walk.mem_support_rotate_iff c w hw).1 (c'.getVert_mem_support _)
  have ma := hmax _ (List.mem_toFinset.2 hsa)
  have mb := hmax _ (List.mem_toFinset.2 hsb)
  have la : ∃ σ, vl w = vl c'.snd ++ [σ] := by
    rcases adj_vl ha with ⟨σ, h⟩ | h
    · rw [h] at ma; simp at ma
    · exact h
  have lb : ∃ σ, vl w = vl c'.penultimate ++ [σ] := by
    rcases adj_vl hb.symm with ⟨σ, h⟩ | h
    · rw [h] at mb; simp at mb
    · exact h
  exact hab (lower_unique la lb)

/-- **The cover is an oriented tree** in the stipulated multiplicity-sensitive sense. -/
theorem isOrientedTree : IsOrientedTree (Cover V x) where
  no_loops P f := by
    rcases length_vl_of_edge f with h | h <;> omega
  no_parallel P Q f g := by
    obtain ⟨z, e, hf⟩ := f
    obtain ⟨z', e', hg⟩ := g
    have hf' := edge_vl (⟨z, e, hf⟩ : P ⟶ Q)
    have hg' := edge_vl (⟨z', e', hg⟩ : P ⟶ Q)
    simp only at hf' hg'
    rcases hf' with h1 | h1 <;> rcases hg' with h2 | h2
    · have := List.singleton_inj.1 (List.append_inj' (h1.symm.trans h2) rfl).2
      cases this
      rfl
    · have := congrArg List.length h1; have := congrArg List.length h2; simp at *; omega
    · have := congrArg List.length h1; have := congrArg List.length h2; simp at *; omega
    · have := List.singleton_inj.1 (List.append_inj' (h1.symm.trans h2) rfl).2
      cases this
      rfl
  no_antiparallel P Q f g := by
    rcases edge_vl f with h1 | h1 <;> rcases edge_vl g with h2 | h2
    · have := congrArg List.length h1; have := congrArg List.length h2; simp at *; omega
    · have := List.singleton_inj.1 (List.append_inj' (h1.symm.trans h2) rfl).2
      have := congrArg (fun s : Sig V => sgn s.2.2) this
      simp [sgn] at this
    · have := List.singleton_inj.1 (List.append_inj' (h1.symm.trans h2) rfl).2
      have := congrArg (fun s : Sig V => sgn s.2.2) this
      simp [sgn] at this
    · have := congrArg List.length h1; have := congrArg List.length h2; simp at *; omega
  isTree := ⟨connected, acyclic⟩

/-! ### The projection is a covering -/

lemma proj_star_injective (P : Cover V x) : Function.Injective ((Cover.proj x).star P) := by
  rintro ⟨Q, ⟨z, e, hf⟩⟩ ⟨Q', ⟨z', e', hf'⟩⟩ h
  subst hf hf'
  simp only [Prefunctor.star_apply, Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  change z = z' at h1
  subst h1
  have he : e ≍ e' := (Cover.proj_map _).symm.trans (h2.trans (Cover.proj_map _))
  cases eq_of_heq he
  rfl

lemma proj_star_surjective (P : Cover V x) : Function.Surjective ((Cover.proj x).star P) := by
  rintro ⟨z, e⟩
  refine ⟨⟨Cover.tgt P e, ⟨z, e, rfl⟩⟩, ?_⟩
  simp only [Prefunctor.star_apply]
  exact Sigma.ext rfl (Cover.proj_map (⟨z, e, rfl⟩ : P ⟶ Cover.tgt P e))

lemma Cover.ext' {P P' : Cover V x} (h1 : P.1.1 = P'.1.1) (h2 : P.1.2 ≍ P'.1.2) : P = P' :=
  Subtype.ext (Sigma.ext h1 h2)

lemma push_pos_inj {a a' z : V} {p : Walk V x a} {p' : Walk V x a'} (hp : Reduced p)
    (hp' : Reduced p') {e : a ⟶ z} {e' : a' ⟶ z} (ha : a = a') (he : e ≍ e')
    (h : push p (Letter.pos e) = push p' (Letter.pos e')) : p ≍ p' := by
  subst ha
  cases eq_of_heq he
  have := congrArg (fun w => push w (Letter.pos e).inv) h
  simp only [push_push_inv hp, push_push_inv hp'] at this
  rw [this]

lemma proj_costar_injective (Q : Cover V x) : Function.Injective ((Cover.proj x).costar Q) := by
  rintro ⟨P, ⟨z, e, hf⟩⟩ ⟨P', ⟨z', e', hf'⟩⟩ h
  subst hf
  have hz : z' = z := congrArg (fun R : Cover V x => R.1.1) hf'
  subst hz
  simp only [Prefunctor.costar_apply, Sigma.mk.inj_iff] at h
  obtain ⟨h1, h2⟩ := h
  have he : e ≍ e' := (Cover.proj_map _).symm.trans (h2.trans (Cover.proj_map _))
  have hw : push P.1.2 (Letter.pos e) = push P'.1.2 (Letter.pos e') := by
    have h3 := congrArg (fun R : Cover V x => (R.1 : Σ y, Walk V x y)) hf'
    have h4 := eq_of_heq (Sigma.mk.inj_iff.1 h3).2
    rw [red_cons_of_reduced P.2, red_cons_of_reduced P'.2] at h4
    exact h4.symm
  have hP : P = P' := Cover.ext' h1 (push_pos_inj P.2 P'.2 h1 he hw)
  subst hP
  cases eq_of_heq he
  rfl

lemma proj_costar_surjective (Q : Cover V x) : Function.Surjective ((Cover.proj x).costar Q) := by
  rintro ⟨a, e⟩
  let S : Cover V x := ⟨⟨a, push Q.1.2 (Letter.neg e)⟩, reduced_push Q.2 _⟩
  have hS : Cover.tgt S e = Q := by
    refine Subtype.ext (Sigma.ext rfl (heq_of_eq ?_))
    change red ((push Q.1.2 (Letter.neg e)).cons (Letter.pos e)) = Q.1.2
    rw [red_cons_of_reduced (reduced_push Q.2 _)]
    exact push_push_inv Q.2 (Letter.neg e)
  refine ⟨⟨S, ⟨_, e, hS⟩⟩, ?_⟩
  simp only [Prefunctor.costar_apply]
  refine Sigma.ext rfl ?_
  exact Cover.proj_map (⟨_, e, hS⟩ : S ⟶ Q)

/-- **The projection is a covering of quivers.** -/
theorem isCovering : Prefunctor.IsCovering (Cover.proj (V := V) x) :=
  ⟨fun P => ⟨proj_star_injective P, proj_star_surjective P⟩,
    fun Q => ⟨proj_costar_injective Q, proj_costar_surjective Q⟩⟩

/-- **Unique lifting with a prescribed starting lift**: positive paths of `G` starting at the
endpoint of `P` correspond bijectively to paths of the cover starting at `P`. -/
theorem lift_start (P : Cover V x) : Function.Bijective ((Cover.proj x).pathStar P) :=
  isCovering.pathStar_bijective P

/-- **Unique lifting with a prescribed ending lift.** -/
theorem lift_end (Q : Cover V x) : Function.Bijective (pathCostar (Cover.proj x) Q) :=
  pathCostar_bijective _ isCovering.costar_bijective Q

end StableAdams.GammaSpaceHomotopyTheory.ReducedFreeAlgebraMonad.SignedPathCover

end
