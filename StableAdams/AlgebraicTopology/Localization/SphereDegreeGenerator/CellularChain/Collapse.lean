module

public import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.CubicalSphereCW
import StableAdams.AlgebraicTopology.Localization.SphereDegreeGenerator.CellularChain.Basic
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The collapse `S₁ → S^{n+k}` and the attaching map of the second cell

Supporting API for the degree computation of the cellular differential of `j_{s,n,k}`.

* `collapse s n k : S₁ → S^{n+k}` collapses the source `range j` of `j_{s,n,k}` to the basepoint
  and reads the `(n + k)`-cell `χ₁` as the top cell `sphereChar` of `S^{n+k}`;
* `collapse_χ₂`: on the boundary sphere of the `(n + k + 1)`-cell, the collapse of `χ₂` is the
  degree map `d_{s,n+k}` applied to the corresponding collapse for `j_{1,n+k,0}`; the input is the
  slice formula `Serre.pinchZ_slice` for the pinch-fold.
-/

open CategoryTheory Limits Topology Set Metric TauCeti StableAdams.ArithmeticFractureSquare.Serre StableAdams.ArithmeticFractureSquare.CWHEP
open scoped Topology.Homotopy

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

section Collapse

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

theorem χ₁_eq_imp_sphereChar_eq {b b' : closedBall (0 : Fin (n + k) → ℝ) 1}
    (h : χ₁.{u} s n k b = χ₁.{u} s n k b') : sphereChar (n + k) b = sphereChar (n + k) b' := by
  have hb := mem_closedBall_zero_iff.1 b.2
  have hb' := mem_closedBall_zero_iff.1 b'.2
  rcases hb.lt_or_eq with hlt | heq
  · rcases hb'.lt_or_eq with hlt' | heq'
    · rw [χ₁_inj.{u} s n k b b' hlt hlt' h]
    · exact absurd (h ▸ χ₁_mem_range_of_bd.{u} s n k b' heq') (χ₁_notMem_range.{u} s n k b hlt)
  · rcases hb'.lt_or_eq with hlt' | heq'
    · exact absurd (h.symm ▸ χ₁_mem_range_of_bd.{u} s n k b heq)
        (χ₁_notMem_range.{u} s n k b' hlt')
    · obtain ⟨_, h₁⟩ := sphereChar_bd (n + k) b heq
      obtain ⟨_, h₂⟩ := sphereChar_bd (n + k) b' heq'
      exact h₁.symm.trans h₂

open Classical in
/-- The collapse function `S₁ → S^{n+k}`. -/
def collapseFun (p : S₁.{u} s n k) : CubeSphere (n + k) :=
  if h : ∃ b, χ₁'.{u} s n k b = p then sphereChar (n + k) h.choose else sphereBase (n + k)

theorem collapseFun_χ₁ (b : closedBall (0 : Fin (n + k) → ℝ) 1) :
    collapseFun.{u} s n k (χ₁'.{u} s n k b) = sphereChar (n + k) b := by
  have h : ∃ b', χ₁'.{u} s n k b' = χ₁'.{u} s n k b := ⟨b, rfl⟩
  rw [collapseFun, dite_eq_left h]
  exact χ₁_eq_imp_sphereChar_eq.{u} s n k (congrArg Subtype.val h.choose_spec)

theorem collapseFun_f₁ (a : SphereDegree.jSource.{u} s n k) :
    collapseFun.{u} s n k (f₁.{u} s n k a) = sphereBase (n + k) := by
  by_cases h : ∃ b, χ₁'.{u} s n k b = f₁.{u} s n k a
  · obtain ⟨b, hb⟩ := h
    rw [← hb, collapseFun_χ₁]
    have hb1 : ‖(b : Fin (n + k) → ℝ)‖ = 1 := by
      rcases (mem_closedBall_zero_iff.1 b.2).lt_or_eq with hlt | heq
      · exact absurd ⟨a, congrArg Subtype.val hb.symm⟩ (χ₁_notMem_range.{u} s n k b hlt)
      · exact heq
    obtain ⟨_, h₁⟩ := sphereChar_bd (n + k) b hb1
    exact h₁.symm
  · rw [collapseFun, dite_eq_right h]

theorem continuous_collapseFun : Continuous (collapseFun.{u} s n k) := by
  let Q : SphereDegree.jSource.{u} s n k ⊕ closedBall (0 : Fin (n + k) → ℝ) 1 → S₁.{u} s n k :=
    Sum.elim (f₁.{u} s n k) (χ₁'.{u} s n k)
  have hQ : IsQuotientMap Q := by
    refine IsQuotientMap.of_surjective_continuous (fun p => ?_)
      ((f₁.{u} s n k).continuous.sumElim (χ₁'.{u} s n k).continuous)
    rcases hcov₁.{u} s n k p with ⟨a, rfl⟩ | ⟨b, rfl⟩
    · exact ⟨Sum.inl a, rfl⟩
    · exact ⟨Sum.inr b, rfl⟩
  rw [hQ.continuous_iff]
  have : collapseFun.{u} s n k ∘ Q =
      Sum.elim (fun _ => sphereBase (n + k)) (sphereChar (n + k)) := by
    funext q
    rcases q with a | b
    · exact collapseFun_f₁.{u} s n k a
    · exact collapseFun_χ₁.{u} s n k b
  rw [this]
  exact continuous_const.sumElim (sphereChar (n + k)).continuous

/-- **The collapse** `S₁ → S^{n+k}`: `range j` goes to the basepoint, `χ₁ b ↦ sphereChar b`. -/
def collapse : C(S₁.{u} s n k, CubeSphere (n + k)) :=
  ⟨collapseFun.{u} s n k, continuous_collapseFun.{u} s n k⟩

theorem collapse_χ₁ (b : closedBall (0 : Fin (n + k) → ℝ) 1) :
    collapse.{u} s n k (χ₁'.{u} s n k b) = sphereChar (n + k) b :=
  collapseFun_χ₁.{u} s n k b

theorem collapse_of_mem_range (p : S₁.{u} s n k)
    (hp : (p : SphereDegree.jTarget.{u} s n k) ∈ range (SphereDegree.jMap.{u} s n k)) :
    collapse.{u} s n k p = sphereBase (n + k) := by
  obtain ⟨a, ha⟩ := hp
  have : p = f₁.{u} s n k a := Subtype.ext ha.symm
  rw [this]
  exact collapseFun_f₁.{u} s n k a

end Collapse

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### The slice formula for the degree map -/

section Slice

variable {n k : ℕ}

/-- The cube point with first coordinates `y` and last coordinates `t`. -/
def combine (y : Cube n) (t : Cube k) : Cube (n + k) :=
  fun i => Fin.addCases (motive := fun _ => unitInterval) (fun a => y a) (fun b => t b) i

theorem combine_castAdd (y : Cube n) (t : Cube k) (a : Fin n) :
    combine y t (Fin.castAdd k a) = y a := by
  simp [combine]

theorem combine_natAdd (y : Cube n) (t : Cube k) (b : Fin k) :
    combine y t (Fin.natAdd n b) = t b := by
  simp [combine]

theorem combine_split (y : Cube (n + k)) :
    combine (fun a => y (Fin.castAdd k a)) (fun b => y (Fin.natAdd n b)) = y := by
  funext i
  induction i using Fin.addCases with
  | left a => exact combine_castAdd _ _ a
  | right b => exact combine_natAdd _ _ b

theorem combine_mem_boundary {y : Cube n} (hy : y ∈ cubeBoundary n) (t : Cube k) :
    combine y t ∈ cubeBoundary (n + k) := by
  obtain ⟨a, ha⟩ := hy
  exact ⟨Fin.castAdd k a, by rw [combine_castAdd]; exact ha⟩

theorem continuous_combine (t : Cube k) : Continuous fun y : Cube n => combine y t :=
  continuous_pi fun i => by
    induction i using Fin.addCases with
    | left a => simpa [combine_castAdd] using continuous_apply a
    | right b => simpa [combine_natAdd] using continuous_const

variable [NeZero n]

/-- The slice inclusion `S^n → S^{n+k}`, `[y] ↦ [(y, t)]`. -/
def sliceMap (t : Cube k) : C(CubeSphere n, CubeSphere (n + k)) :=
  ⟨Quot.lift (fun y => sphereMk (n + k) (combine y t)) (by
      rintro y y' ⟨hy, hy'⟩
      rw [sphereMk_boundary (combine_mem_boundary hy t),
        sphereMk_boundary (combine_mem_boundary hy' t)]),
    continuous_quot_lift _ ((sphereMk (n + k)).continuous.comp (continuous_combine t))⟩

theorem sliceMap_sphereMk (t : Cube k) (y : Cube n) :
    sliceMap t (sphereMk n y) = sphereMk (n + k) (combine y t) := rfl

theorem sliceMap_base (t : Cube k) : sliceMap t (sphereBase n) = sphereBase (n + k) := by
  change sliceMap t (sphereMk n (cubeCorner n)) = _
  rw [sliceMap_sphereMk]
  exact sphereMk_boundary (combine_mem_boundary (cubeCorner_mem n) t)

theorem castAdd_zero_eq_zero : (Fin.castAdd k (0 : Fin n) : Fin (n + k)) =
    (@OfNat.ofNat (Fin (n + k)) 0 (@Fin.instOfNat (n + k) ⟨by have := NeZero.ne n; omega⟩ 0)) :=
  Fin.ext rfl

/-- **The slice formula**: `d_{s,n+k}([(y, t)]) = [(d_{s,n} [y], t)]`. -/
theorem degreeMap_combine (s : ℤ) (y : Cube n) (t : Cube k) :
      SphereDegree.degreeMap s (n + k) (sphereMk (n + k) (combine y t)) =
      sliceMap t (SphereDegree.degreeMap s n (sphereMk n y)) := by
  rw [SphereDegree.degreeMap_sphereMk, SphereDegree.degreeMap_sphereMk]
  let P : Cube k → Ω^ (Fin n) (CubeSphere (n + k)) (sphereBase (n + k)) := fun t =>
    StableAdams.CubicalRelativeHomotopy.GenLoop.map (sliceMap t) (sliceMap_base t) (tautLoop n)
  have hL : ∀ y : Cube (n + k), tautLoop (n + k) y =
      P (fun a => y (Fin.natAdd n a)) (fun b => y (Fin.castAdd k b)) := by
    intro y
    change sphereMk (n + k) y = sphereMk (n + k) (combine _ _)
    rw [combine_split]
  have h := pinchZ_slice (tautLoop (n + k)) P hL s (combine y t)
  rw [castAdd_zero_eq_zero] at h
  rw [h]
  have h1 : (fun a => combine y t (Fin.natAdd n a)) = t := funext fun b => combine_natAdd y t b
  have h2 : (fun b => combine y t (Fin.castAdd k b)) = y := funext fun a => combine_castAdd y t a
  rw [h1, h2]
  change pinchZ 0 s (StableAdams.CubicalRelativeHomotopy.GenLoop.map (sliceMap t) (sliceMap_base t) (tautLoop n)) y = _
  rw [← map_pinchZ]
  rfl

end Slice

theorem degreeMap_one (m : ℕ) [NeZero m] (x : CubeSphere m) : SphereDegree.degreeMap 1 m x = x := by
  induction x using Quot.ind with
  | mk y => rfl

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen

namespace StableAdams.ArithmeticFractureSquare.SphereDegreeGen

/-! ### The collapse of the attaching map of the second cell -/

section Attaching

variable (s : ℤ) (n : ℕ) [NeZero n] (k : ℕ)

omit [NeZero n] in
theorem cubeOfBall_eq_combine (b : closedBall (0 : Fin (n + k) → ℝ) 1) :
    cubeOfBall (n + k) b = combine (y₁ n k b) (t₁ n k b) := by
  funext i
  induction i using Fin.addCases with
  | left a => rw [combine_castAdd]; rfl
  | right c => rw [combine_natAdd]; rfl

theorem combine_zero {m : ℕ} (y : Cube m) (t : Cube 0) : combine y t = y := by
  funext i
  exact combine_castAdd y t i

/-- On the top face `τ = 1`, the collapse of `χ₂` is the degree map. -/
theorem collapse_χ₂_top (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1) (hτ : τ₂ n k b = 1)
    (hS : χ₂.{u} s n k b ∈ S₁.{u} s n k) :
    collapse.{u} s n k ⟨χ₂.{u} s n k b, hS⟩ =
      SphereDegree.degreeMap s (n + k) (sphereMk (n + k) (combine (y₂ n k b) (t₂ n k b))) := by
  obtain ⟨y', hy'⟩ := Quot.exists_rep (SphereDegree.degreeMap s n (sphereMk n (y₂ n k b)))
  have hχ : (⟨χ₂.{u} s n k b, hS⟩ : S₁.{u} s n k) = χ₁'.{u} s n k (ballOf₁ n k y' (t₂ n k b)) := by
    apply Subtype.ext
    change χ₂.{u} s n k b = χ₁.{u} s n k _
    rw [χ₂_apply, hτ, cpt_one, χ₁_apply, y₁_ballOf₁, t₁_ballOf₁]
    change _ = tpt.{u} s n k (top s n (Quot.mk _ y')) _
    rw [hy']
  rw [hχ, collapse_χ₁, sphereChar_apply, cubeOfBall_eq_combine, y₁_ballOf₁, t₁_ballOf₁,
    degreeMap_combine, ← hy']
  rfl

theorem χ₂_mem_range_of_ne (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ = 1) (hτ : τ₂ n k b ≠ 1) :
    χ₂.{u} s n k b ∈ range (SphereDegree.jMap.{u} s n k) := by
  rw [χ₂_apply]
  rcases bd₂ n k b hb with hy | h0 | h1 | ht
  · rw [mem_range_jMap_iff, sphereMk_boundary hy, cpt_base]
    exact Or.inl (smk_base.{u} _ _)
  · rw [h0, cpt_zero]
    exact ⟨_, jMap_srcR.{u} s n k _ _⟩
  · exact absurd h1 hτ
  · rw [mem_range_jMap_iff]
    exact Or.inr (Or.inl ⟨_, _, ht, rfl⟩)

/-- **The collapse of the attaching map of the second cell** is the degree map `d_{s,n+k}` applied
to the corresponding collapse for `j_{1,n+k,0}`. -/
theorem collapse_χ₂ (b : closedBall (0 : Fin (n + k + 1) → ℝ) 1)
    (hb : ‖(b : Fin (n + k + 1) → ℝ)‖ = 1) (hS : χ₂.{u} s n k b ∈ S₁.{u} s n k)
    (hS' : χ₂.{u} 1 (n + k) 0 b ∈ S₁.{u} 1 (n + k) 0) :
    collapse.{u} s n k ⟨χ₂.{u} s n k b, hS⟩ =
      SphereDegree.degreeMap s (n + k) (collapse.{u} 1 (n + k) 0 ⟨χ₂.{u} 1 (n + k) 0 b, hS'⟩) := by
  by_cases hτ : τ₂ n k b = 1
  · rw [collapse_χ₂_top.{u} s n k b hτ, collapse_χ₂_top.{u} 1 (n + k) 0 b hτ, combine_zero,
      degreeMap_one]
    congr 2
    funext i
    induction i using Fin.addCases with
    | left a => rw [combine_castAdd]; rfl
    | right c => rw [combine_natAdd]; rfl
  · rw [collapse_of_mem_range.{u} s n k _ (χ₂_mem_range_of_ne.{u} s n k b hb hτ),
      collapse_of_mem_range.{u} 1 (n + k) 0 _ (χ₂_mem_range_of_ne.{u} 1 (n + k) 0 b hb hτ)]
    exact (SphereDegree.degreeMap_base s (n + k)).symm

end Attaching

end StableAdams.ArithmeticFractureSquare.SphereDegreeGen
