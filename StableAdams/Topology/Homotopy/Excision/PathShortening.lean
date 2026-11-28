/-
Copyright (c) 2026 AxiomMath. All rights reserved.
-/
module

public import StableAdams.Topology.Homotopy.Excision.TriadInclusion
import all Mathlib.Basic.Real.Basic
import all TauCeti.AlgebraicTopology.Homotopy.Relative.Basic
import Mathlib.Tactic.TypeStar
import Mathlib.Topology.UrysohnsLemma

@[expose] public section

/-!
# The final step of Puppe's proof of homotopy excision

Let `X ⊇ A, B` with `c ∈ A ∩ B`. A relative cube `Ψ : I × I^N → X` of `(X, B, c)` is a family of
paths `s ↦ Ψ (s, t)`, parametrized by `t ∈ I^N`, from `B` (at `s = 0`) to `c` (at `s = 1`). Suppose the parameters
of the paths that leave `A` and of the paths that leave `B` lie in disjoint closed sets `P`
and `Q`. Then `Ψ` can be pushed, through relative cubes of `(X, B, c)`, into `A`. Take a Urysohn function
`τ` with `τ = 0` on `P` and `τ = 1` on `Q`, and shorten the path at `t` to its final segment of length
`τ t`. The result is the image of a relative cube of `(A, A ∩ B, c)` (tom Dieck, *Algebraic
Topology*, proof of (6.9.3), after D. Puppe). On the sides `t ∈ ∂I^N` the paths are constant at
`c`, so no condition on `τ` is needed there.

* **`exists_homotopic_map_of_separated`**: the surjectivity step;
* **`homotopic_of_separated`**: the injectivity step, for a homotopy `Ψ` through relative cubes
  of `(X, B, c)` joining the images of two relative cubes of `(A, A ∩ B, c)`. The parameters are
  now `(h, t) ∈ I × I^N`.

Helpers: `tgtLoop` and `srcLoop` build relative cubes from continuous maps satisfying the face
conditions. `homotopic_tgt_of` and `homotopic_src_of` build homotopies through relative cubes.
-/

noncomputable section

open CategoryTheory TauCeti Set
open scoped unitInterval Topology Topology.Homotopy

universe u

namespace StableAdams.PLocalPicardGroup.HomotopyExcision

variable {X : Type u} [TopologicalSpace X] {A B : Set X} {N : Type*}

section Helpers

variable (c : ↥(A ∩ B))

/-- A relative cube of the target pair `(X, B, c)` from a map with the face conditions. -/
def tgtLoop (p : C(I × (I^N), X)) (h₀ : ∀ t, p (0, t) ∈ B)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = c) : RelGenLoop N (tgtPair A B c) :=
  RelGenLoop.mk (X := tgtPair A B c) p (fun t => (mem_range_tgtPair_map c _).2 (h₀ t)) h₁

@[simp]
theorem tgtLoop_apply (p : C(I × (I^N), X)) (h₀ : ∀ t, p (0, t) ∈ B)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = c) (y : I × (I^N)) :
    tgtLoop c p h₀ h₁ y = p y := (rfl)

/-- A relative cube of the source pair `(A, A ∩ B, c)` from a map into `X` with values in `A` and
the face conditions. -/
def srcLoop (p : C(I × (I^N), X)) (hA : ∀ y, p y ∈ A) (h₀ : ∀ t, p (0, t) ∈ B)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = c) : RelGenLoop N (srcPair A B c) :=
  RelGenLoop.mk (X := srcPair A B c) (show C(I × (I^N), ↥A) from ⟨fun y => ⟨p y, hA y⟩, by fun_prop⟩)
    (fun t => (mem_range_srcPair_map c _).2 (h₀ t))
    (fun s t h => Subtype.ext (h₁ s t h))

theorem srcLoop_apply (p : C(I × (I^N), X)) (hA : ∀ y, p y ∈ A) (h₀ : ∀ t, p (0, t) ∈ B)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = c) (y : I × (I^N)) :
    ((show ↥A from srcLoop c p hA h₀ h₁ y) : X) = p y := (rfl)

theorem map_srcLoop (p : C(I × (I^N), X)) (hA : ∀ y, p y ∈ A) (h₀ : ∀ t, p (0, t) ∈ B)
    (h₁ : ∀ s t, (s = 1 ∨ t ∈ Cube.boundary N) → p (s, t) = c) :
    RelGenLoop.map (inclHom A B c) (srcLoop c p hA h₀ h₁) = tgtLoop c p h₀ h₁ := by
  ext y
  exact rfl

/-- A homotopy through relative cubes of `(X, B, c)` from a continuous map with the face
conditions at every time. -/
theorem homotopic_tgt_of {p q : RelGenLoop N (tgtPair A B c)} (F : C(I × (I × (I^N)), X))
    (hF₀ : ∀ y, F (0, y) = p y) (hF₁ : ∀ y, F (1, y) = q y) (hB : ∀ u t, F (u, (0, t)) ∈ B)
    (hc : ∀ u s t, (s = 1 ∨ t ∈ Cube.boundary N) → F (u, (s, t)) = c) :
    RelGenLoop.Homotopic p q :=
  ⟨{ toFun := F
     continuous_toFun := F.continuous
     map_zero_left := hF₀
     map_one_left := hF₁
     prop' u := ⟨fun t => (mem_range_tgtPair_map c _).2 (hB u t), fun s t h => hc u s t h⟩ }⟩

/-- A homotopy through relative cubes of `(A, A ∩ B, c)` from a continuous map into `X` with values
in `A` and the face conditions at every time. -/
theorem homotopic_src_of {p q : RelGenLoop N (srcPair A B c)} (F : C(I × (I × (I^N)), X))
    (hA : ∀ z, F z ∈ A) (hF₀ : ∀ y, F (0, y) = ((show ↥A from p y) : X))
    (hF₁ : ∀ y, F (1, y) = ((show ↥A from q y) : X)) (hB : ∀ u t, F (u, (0, t)) ∈ B)
    (hc : ∀ u s t, (s = 1 ∨ t ∈ Cube.boundary N) → F (u, (s, t)) = c) :
    RelGenLoop.Homotopic p q :=
  ⟨{ toFun := fun z => (⟨F z, hA z⟩ : ↥A)
     continuous_toFun := by fun_prop
     map_zero_left := fun y => Subtype.ext (hF₀ y)
     map_one_left := fun y => Subtype.ext (hF₁ y)
     prop' u := ⟨fun t => (mem_range_srcPair_map c _).2 (hB u t),
       fun s t h => Subtype.ext (hc u s t h)⟩ }⟩

end Helpers

section Shorten

/-- The shortened path time `1 - (1 - s) (1 - u (1 - τ))`. At `u = 0` it is `s`; at `u = 1` it is
`1 - (1 - s) τ`; at `s = 1` it is `1`. -/
def shortTime (u s τ : I) : I :=
  ⟨1 - (1 - (s : ℝ)) * (1 - u * (1 - τ)), by
    have hu := u.2
    have hs := s.2
    have hτ := τ.2
    simp only [mem_Icc] at hu hs hτ ⊢
    constructor
    · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hτ.2), mul_le_of_le_one_left (sub_nonneg.2 hτ.2) hu.2]
    · nlinarith [mul_nonneg hu.1 (sub_nonneg.2 hτ.2), mul_le_of_le_one_left (sub_nonneg.2 hτ.2) hu.2]⟩

theorem continuous_shortTime : Continuous fun p : I × I × I => shortTime p.1 p.2.1 p.2.2 := by
  unfold shortTime
  fun_prop

@[simp] theorem shortTime_zero (s τ : I) : shortTime 0 s τ = s := by
  ext; simp [shortTime]

@[simp] theorem shortTime_one_right (u τ : I) : shortTime u 1 τ = 1 := by
  ext; simp [shortTime]

theorem shortTime_one_of_tau_zero (s : I) : shortTime 1 s 0 = 1 := by
  ext; simp [shortTime]

theorem shortTime_zero_left_of_tau_one (u : I) : shortTime u 0 1 = 0 := by
  ext; simp [shortTime]

end Shorten

/-- A Urysohn function on a normal space with values in `I`. -/
theorem exists_unitInterval_urysohn {Z : Type*} [TopologicalSpace Z] [NormalSpace Z] {P Q : Set Z}
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q) :
    ∃ τ : C(Z, I), (∀ z ∈ P, τ z = 0) ∧ ∀ z ∈ Q, τ z = 1 := by
  obtain ⟨f, hf0, hf1, hf⟩ := exists_continuous_zero_one_of_isClosed hP hQ hPQ
  refine ⟨⟨fun z => ⟨f z, hf z⟩, by fun_prop⟩, fun z hz => ?_, fun z hz => ?_⟩
  · ext; exact hf0 hz
  · ext; exact hf1 hz

variable [Finite N] (c : ↥(A ∩ B))

/-- **The surjectivity step.** A relative cube of `(X, B, c)` whose paths leaving `A` and whose paths
leaving `B` have parameters in disjoint closed sets is homotopic, through relative cubes of
`(X, B, c)`, to the image of a relative cube of `(A, A ∩ B, c)`. -/
theorem exists_homotopic_map_of_separated (Ψ : RelGenLoop N (tgtPair A B c)) {P Q : Set (I^N)}
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q)
    (hA : ∀ s t, (Ψ (s, t) : X) ∉ A → t ∈ P) (hB : ∀ s t, (Ψ (s, t) : X) ∉ B → t ∈ Q) :
    ∃ q : RelGenLoop N (srcPair A B c),
      RelGenLoop.Homotopic (RelGenLoop.map (inclHom A B c) q) Ψ := by
  obtain ⟨τ, hτP, hτQ⟩ := exists_unitInterval_urysohn hP hQ hPQ
  let ψ : C(I × (I^N), X) := Ψ.1
  have hψ (y : I × (I^N)) : ψ y = Ψ y := rfl
  -- The homotopy `u ↦ Ψ (shortTime u s (τ t), t)`.
  let F : C(I × (I × (I^N)), X) :=
    ⟨fun z => ψ (shortTime z.1 z.2.1 (τ z.2.2), z.2.2), by
      refine ψ.continuous.comp (Continuous.prodMk ?_ (continuous_snd.comp continuous_snd))
      exact continuous_shortTime.comp (f := fun z : I × (I × (I^N)) => (z.1, z.2.1, τ z.2.2))
        (continuous_fst.prodMk ((continuous_fst.comp continuous_snd).prodMk
        (τ.continuous.comp (continuous_snd.comp continuous_snd))))⟩
  have hF (u s : I) (t : I^N) : F (u, (s, t)) = Ψ (shortTime u s (τ t), t) := rfl
  -- Paths not leaving `A` (resp. `B`) stay in `A` (resp. `B`).
  have hlineA (t : I^N) (ht : t ∉ P) (s : I) : (Ψ (s, t) : X) ∈ A := by
    by_contra h; exact ht (hA s t h)
  have hlineB (t : I^N) (ht : t ∉ Q) (s : I) : (Ψ (s, t) : X) ∈ B := by
    by_contra h; exact ht (hB s t h)
  have hface (u : I) (t : I^N) : F (u, (0, t)) ∈ B := by
    rw [hF]
    by_cases ht : t ∈ Q
    · rw [hτQ t ht, shortTime_zero_left_of_tau_one]
      exact (mem_range_tgtPair_map c _).1 (RelGenLoop.apply_zero_mem_range Ψ t)
    · exact hlineB t ht _
  have hc (u s : I) (t : I^N) (h : s = 1 ∨ t ∈ Cube.boundary N) : F (u, (s, t)) = c := by
    rw [hF]
    rcases h with rfl | ht
    · rw [shortTime_one_right]; exact RelGenLoop.apply_one Ψ t
    · exact RelGenLoop.apply_of_mem_boundary Ψ _ ht
  -- The end of the homotopy has values in `A`.
  let G : C(I × (I^N), X) := ⟨fun y => F (1, y), by fun_prop⟩
  have hGA (y : I × (I^N)) : G y ∈ A := by
    obtain ⟨s, t⟩ := y
    change F (1, (s, t)) ∈ A
    rw [hF]
    by_cases ht : t ∈ P
    · rw [hτP t ht, shortTime_one_of_tau_zero]
      rw [RelGenLoop.apply_one Ψ t]; exact c.2.1
    · exact hlineA t ht _
  refine ⟨srcLoop c G hGA (fun t => hface 1 t) (fun s t h => hc 1 s t h), ?_⟩
  rw [map_srcLoop]
  refine RelGenLoop.Homotopic.symm ?_
  exact homotopic_tgt_of c F (fun y => by obtain ⟨s, t⟩ := y; rw [hF, shortTime_zero]) (fun y => rfl)
    hface hc

/-- **The injectivity step.** Let `Ψ` be a homotopy, through relative cubes of `(X, B, c)`, from the
image of `q₀` to the image of `q₁`, two relative cubes of `(A, A ∩ B, c)`. Suppose the parameters
`(h, t)` of the paths that leave `A` and of the paths that leave `B` lie in disjoint closed sets.
Then `q₀` and `q₁` are homotopic through relative cubes of `(A, A ∩ B, c)`. -/
theorem homotopic_of_separated (Ψ : C(I × (I × (I^N)), X))
    (hface : ∀ h t, Ψ (h, (0, t)) ∈ B)
    (hc : ∀ h s t, (s = 1 ∨ t ∈ Cube.boundary N) → Ψ (h, (s, t)) = c)
    (q₀ q₁ : RelGenLoop N (srcPair A B c)) (h₀ : ∀ y, Ψ (0, y) = ((show ↥A from q₀ y) : X))
    (h₁ : ∀ y, Ψ (1, y) = ((show ↥A from q₁ y) : X)) {P Q : Set (I × (I^N))}
    (hP : IsClosed P) (hQ : IsClosed Q) (hPQ : Disjoint P Q)
    (hA : ∀ h s t, Ψ (h, (s, t)) ∉ A → (h, t) ∈ P) (hB : ∀ h s t, Ψ (h, (s, t)) ∉ B → (h, t) ∈ Q) :
    RelGenLoop.Homotopic q₀ q₁ := by
  obtain ⟨τ, hτP, hτQ⟩ := exists_unitInterval_urysohn hP hQ hPQ
  -- `G (u, h, s, t) = Ψ (h, shortTime u s (τ (h, t)), t)`.
  let G : C(I × (I × (I × (I^N))), X) :=
    ⟨fun z => Ψ (z.2.1, (shortTime z.1 z.2.2.1 (τ (z.2.1, z.2.2.2)), z.2.2.2)), by
      have h1 : Continuous fun z : I × (I × (I × (I^N))) => z.2.1 := continuous_fst.comp continuous_snd
      have h2 : Continuous fun z : I × (I × (I × (I^N))) => z.2.2.2 :=
        continuous_snd.comp (continuous_snd.comp continuous_snd)
      have h3 : Continuous fun z : I × (I × (I × (I^N))) => z.2.2.1 :=
        continuous_fst.comp (continuous_snd.comp continuous_snd)
      refine Ψ.continuous.comp (h1.prodMk (Continuous.prodMk ?_ h2))
      exact continuous_shortTime.comp
        (f := fun z : I × (I × (I × (I^N))) => (z.1, z.2.2.1, τ (z.2.1, z.2.2.2)))
        (continuous_fst.prodMk (h3.prodMk (τ.continuous.comp (h1.prodMk h2))))⟩
  have hG (u h s : I) (t : I^N) :
      G (u, (h, (s, t))) = Ψ (h, (shortTime u s (τ (h, t)), t)) := rfl
  have hlineA (h : I) (t : I^N) (ht : (h, t) ∉ P) (s : I) : Ψ (h, (s, t)) ∈ A := by
    by_contra hn; exact ht (hA h s t hn)
  have hlineB (h : I) (t : I^N) (ht : (h, t) ∉ Q) (s : I) : Ψ (h, (s, t)) ∈ B := by
    by_contra hn; exact ht (hB h s t hn)
  have hGface (u h : I) (t : I^N) : G (u, (h, (0, t))) ∈ B := by
    rw [hG]
    by_cases ht : (h, t) ∈ Q
    · rw [hτQ _ ht, shortTime_zero_left_of_tau_one]; exact hface h t
    · exact hlineB h t ht _
  have hGc (u h s : I) (t : I^N) (hst : s = 1 ∨ t ∈ Cube.boundary N) : G (u, (h, (s, t))) = c := by
    rw [hG]
    rcases hst with rfl | ht
    · rw [shortTime_one_right]; exact hc h 1 t (Or.inl rfl)
    · exact hc h _ t (Or.inr ht)
  -- On the faces `h = 0, 1` the paths lie in `A`.
  have hq₀A (y : I × (I^N)) : Ψ (0, y) ∈ A := by rw [h₀]; exact (q₀ y).2
  have hq₁A (y : I × (I^N)) : Ψ (1, y) ∈ A := by rw [h₁]; exact (q₁ y).2
  -- The end map at `u = 1` has values in `A`.
  have hEA (h s : I) (t : I^N) : G (1, (h, (s, t))) ∈ A := by
    rw [hG]
    by_cases ht : (h, t) ∈ P
    · rw [hτP _ ht, shortTime_one_of_tau_zero, hc h 1 t (Or.inl rfl)]; exact c.2.1
    · exact hlineA h t ht _
  -- The faces of the end map, as relative cubes of the source pair.
  let e (h : I) : C(I × (I^N), X) := ⟨fun y => G (1, (h, y)), by fun_prop⟩
  have heA (h : I) (y : I × (I^N)) : e h y ∈ A := hEA h y.1 y.2
  let E (h : I) : RelGenLoop N (srcPair A B c) :=
    srcLoop c (e h) (heA h) (fun t => hGface 1 h t) (fun s t hst => hGc 1 h s t hst)
  -- `q₀ ∼ E 0`, `E 0 ∼ E 1`, `E 1 ∼ q₁`.
  have k₀ : RelGenLoop.Homotopic q₀ (E 0) := by
    refine homotopic_src_of c (⟨fun z => G (z.1, (0, z.2)), by fun_prop⟩)
      (fun z => ?_) (fun y => ?_) (fun y => rfl) (fun u t => hGface u 0 t)
      (fun u s t hst => hGc u 0 s t hst)
    · obtain ⟨u, s, t⟩ := z
      change G (u, (0, (s, t))) ∈ A
      rw [hG]; exact hq₀A _
    · obtain ⟨s, t⟩ := y
      change G (0, (0, (s, t))) = _
      rw [hG, shortTime_zero, h₀]
  have k₁ : RelGenLoop.Homotopic q₁ (E 1) := by
    refine homotopic_src_of c (⟨fun z => G (z.1, (1, z.2)), by fun_prop⟩)
      (fun z => ?_) (fun y => ?_) (fun y => rfl) (fun u t => hGface u 1 t)
      (fun u s t hst => hGc u 1 s t hst)
    · obtain ⟨u, s, t⟩ := z
      change G (u, (1, (s, t))) ∈ A
      rw [hG]; exact hq₁A _
    · obtain ⟨s, t⟩ := y
      change G (0, (1, (s, t))) = _
      rw [hG, shortTime_zero, h₁]
  have kE : RelGenLoop.Homotopic (E 0) (E 1) :=
    homotopic_src_of c (⟨fun z => G (1, z), by fun_prop⟩) (fun z => hEA z.1 z.2.1 z.2.2)
      (fun y => rfl) (fun y => rfl) (fun h t => hGface 1 h t) (fun h s t hst => hGc 1 h s t hst)
  exact (k₀.trans kE).trans k₁.symm

end StableAdams.PLocalPicardGroup.HomotopyExcision
