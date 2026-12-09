module

public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Horn fillers in simplicial abelian groups

Moore's argument: the underlying simplicial set of a simplicial abelian group (or simplicial
module) is a Kan complex, and a morphism with a simplicial additive (linear) section is a Kan
fibration.
-/

open CategoryTheory Opposite Simplicial

universe u v

namespace StableAdams.ArithmeticFractureSquare.HornFillers

variable (G : SimplicialObject AddCommGrpCat.{u})

/-- The face map `d_i : G_{n+1} → G_n`, indexed by a natural number. -/
abbrev d (n i : ℕ) (h : i < n + 2) : G _⦋n + 1⦌ →+ G _⦋n⦌ := (G.δ ⟨i, h⟩).hom

/-- The degeneracy map `s_i : G_n → G_{n+1}`, indexed by a natural number. -/
abbrev s (n i : ℕ) (h : i < n + 1) : G _⦋n⦌ →+ G _⦋n + 1⦌ := (G.σ ⟨i, h⟩).hom

variable {G}

lemma d_s_self (n i : ℕ) (h : i < n + 1) (z : G _⦋n⦌) :
    d G n i (by omega) (s G n i h z) = z := by
  have := congrArg (fun φ => φ.hom z) (SimplicialObject.δ_comp_σ_self (X := G) (i := ⟨i, h⟩))
  simpa using this

lemma d_s_succ (n i : ℕ) (h : i < n + 1) (z : G _⦋n⦌) :
    d G n (i + 1) (by omega) (s G n i h z) = z := by
  have := congrArg (fun φ => φ.hom z) (SimplicialObject.δ_comp_σ_succ (X := G) (i := ⟨i, h⟩))
  simpa using this

lemma d_s_lt (n i r : ℕ) (hir : i < r) (hr : r < n + 2) (z : G _⦋n + 1⦌) :
    d G (n + 1) i (by omega) (s G (n + 1) r hr z) =
      s G n (r - 1) (by omega) (d G n i (by omega) z) := by
  have := congrArg (fun φ => φ.hom z) (SimplicialObject.δ_comp_σ_of_le (X := G)
    (i := ⟨i, by omega⟩) (j := ⟨r - 1, by omega⟩) (by simp [Fin.le_def]; omega))
  have e : (Fin.succ (⟨r - 1, by omega⟩ : Fin (n + 1))) = ⟨r, hr⟩ := by ext; simp; omega
  simp only [e] at this
  simpa using this

lemma d_s_gt (n i r : ℕ) (hri : r + 1 < i) (hi : i < n + 3) (z : G _⦋n + 1⦌) :
    d G (n + 1) i hi (s G (n + 1) r (by omega) z) =
      s G n r (by omega) (d G n (i - 1) (by omega) z) := by
  have := congrArg (fun φ => φ.hom z) (SimplicialObject.δ_comp_σ_of_gt (X := G)
    (i := ⟨i - 1, by omega⟩) (j := ⟨r, by omega⟩) (by simp [Fin.lt_def]; omega))
  have e : (Fin.succ (⟨i - 1, by omega⟩ : Fin (n + 2))) = ⟨i, hi⟩ := by ext; simp; omega
  simp only [e] at this
  simpa using this

lemma d_d (n i j : ℕ) (hij : i < j) (hj : j < n + 3) (y : G _⦋n + 2⦌) :
    d G n i (by omega) (d G (n + 1) j hj y) =
      d G n (j - 1) (by omega) (d G (n + 1) i (by omega) y) := by
  have := congrArg (fun φ => φ.hom y) (SimplicialObject.δ_comp_δ (X := G)
    (i := ⟨i, by omega⟩) (j := ⟨j - 1, by omega⟩) (by simp [Fin.le_def]; omega))
  have e : (Fin.succ (⟨j - 1, by omega⟩ : Fin (n + 2))) = ⟨j, hj⟩ := by ext; simp; omega
  simp only [e] at this
  simpa using this

section Fill

variable {m k : ℕ} (hk : k < m + 3) (x : ℕ → G _⦋m + 1⦌)
  (hx : ∀ i j (hij : i < j) (hj : j < m + 3), i ≠ k → j ≠ k →
    d G m (j - 1) (by omega) (x i) = d G m i (by omega) (x j))

include hk hx in
lemma exists_fill_asc : ∀ r (hr : r ≤ k), ∃ y : G _⦋m + 2⦌,
    ∀ i (hi : i < r), d G (m + 1) i (by omega) y = x i := by
  intro r
  induction r with
  | zero => exact fun _ => ⟨0, fun i hi => absurd hi (Nat.not_lt_zero _)⟩
  | succ r ih =>
    intro hr
    obtain ⟨y, hy⟩ := ih (by omega)
    refine ⟨y + s G (m + 1) r (by omega) (x r - d G (m + 1) r (by omega) y), fun i hi => ?_⟩
    rw [map_add]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hi with hi | rfl
    · rw [d_s_lt m i r hi (by omega), map_sub, d_d m i r hi (by omega), hy i hi,
        hx i r hi (by omega) (by omega) (by omega), sub_self, map_zero, add_zero]
    · rw [d_s_self (m + 1) i (by omega)]
      abel

include hk hx in
lemma exists_fill_desc : ∀ q t, t + q = m + 3 → k < t → ∃ y : G _⦋m + 2⦌,
    (∀ i (hi : i < k), d G (m + 1) i (by omega) y = x i) ∧
    ∀ i (hi : i < m + 3), t ≤ i → d G (m + 1) i hi y = x i := by
  intro q
  induction q with
  | zero =>
    intro t ht _
    obtain ⟨y, hy⟩ := exists_fill_asc hk x hx k le_rfl
    exact ⟨y, hy, fun i hi hti => by omega⟩
  | succ q ih =>
    intro t ht hkt
    obtain ⟨t, rfl⟩ : ∃ t', t = t' + 1 := ⟨t - 1, by omega⟩
    obtain ⟨y, hy₁, hy₂⟩ := ih (t + 2) (by omega) (by omega)
    refine ⟨y + s G (m + 1) t (by omega) (x (t + 1) - d G (m + 1) (t + 1) (by omega) y),
      fun i hi => ?_, fun i hi hti => ?_⟩
    · rw [map_add, d_s_lt m i t (by omega) (by omega), map_sub,
        d_d m i (t + 1) (by omega) (by omega)]
      have h2 := hx i (t + 1) (by omega) (by omega) (by omega) (by omega)
      simp only [Nat.add_sub_cancel] at h2 ⊢
      rw [hy₁ i hi, h2, sub_self, map_zero, add_zero]
    · rw [map_add]
      rcases Nat.lt_or_eq_of_le hti with hti | rfl
      · rw [d_s_gt m i t (by omega) hi, map_sub, ← d_d m (t + 1) i (by omega) hi,
          hy₂ i hi (by omega), hx (t + 1) i (by omega) hi (by omega) (by omega)]
        simp only [sub_self, map_zero, add_zero]
      · rw [d_s_succ (m + 1) t (by omega)]
        abel

include hk hx in
/-- Moore's additive horn filling in a simplicial abelian group, dimension `m + 2`. -/
theorem exists_fill : ∃ y : G _⦋m + 2⦌,
    ∀ i (hi : i < m + 3), i ≠ k → d G (m + 1) i hi y = x i := by
  obtain ⟨y, hy₁, hy₂⟩ := exists_fill_desc hk x hx (m + 2 - k) (k + 1) (by omega) (by omega)
  refine ⟨y, fun i hi hik => ?_⟩
  rcases Nat.lt_or_gt_of_ne hik with h | h
  · exact hy₁ i h
  · exact hy₂ i hi h

end Fill

open SSet in
/-- The underlying simplicial set of a simplicial abelian group is a Kan complex. -/
theorem kanComplex (G : SimplicialObject AddCommGrpCat.{u}) :
    KanComplex (G ⋙ forget AddCommGrpCat.{u}) := by
  rw [KanComplex.iff]
  intro n k f hf
  cases n with
  | zero =>
    have key : ∀ (j : Fin 2) (hj : j ≠ k) (j' : Fin 2) (hj' : j' ≠ k),
        stdSimplex.δ j ≫ yonedaEquiv.symm (s G 0 0 (by omega) (yonedaEquiv (f j' hj'))) =
          f j hj := by
      intro j hj j' hj'
      obtain rfl : j = j' := by omega
      rw [stdSimplex.δ_comp_yonedaEquiv_symm]
      conv_rhs => rw [← yonedaEquiv.symm_apply_apply (f j hj)]
      congr 1
      fin_cases j
      · exact d_s_self 0 0 (by omega) _
      · exact d_s_succ 0 0 (by omega) _
    have hk' : (if k = 0 then (1 : Fin 2) else 0) ≠ k := by
      fin_cases k <;> simp
    exact ⟨_, fun j hj => key j hj _ hk'⟩
  | succ m =>
    let x : ℕ → G _⦋m + 1⦌ := fun i =>
      if h : i < m + 3 ∧ i ≠ k.val then
        yonedaEquiv (f ⟨i, h.1⟩ (fun e => h.2 (by rw [← e]))) else 0
    have hxj : ∀ (j : Fin (m + 3)) (hj : j ≠ k), x j.val = yonedaEquiv (f j hj) := by
      intro j hj
      simp only [x, dite_eq_left (show j.val < m + 3 ∧ j.val ≠ k.val from ⟨j.isLt, Fin.val_ne_of_ne hj⟩)]
    have hx : ∀ i j (hij : i < j) (hj : j < m + 3), i ≠ k.val → j ≠ k.val →
        d G m (j - 1) (by omega) (x i) = d G m i (by omega) (x j) := by
      intro i j hij hj hik hjk
      rw [hxj ⟨i, by omega⟩ (fun e => hik (by rw [← e])),
        hxj ⟨j, hj⟩ (fun e => hjk (by rw [← e]))]
      have h := congrArg yonedaEquiv (hf.δ_pred_comp ⟨i, by omega⟩ ⟨j, hj⟩
        (fun e => hik (by rw [← e])) (fun e => hjk (by rw [← e])) (by simpa [Fin.lt_def]))
      rw [stdSimplex.yonedaEquiv_δ_comp, stdSimplex.yonedaEquiv_δ_comp] at h
      have e1 : (⟨j, hj⟩ : Fin (m + 3)).pred (by simp [Fin.ext_iff]; omega) =
          ⟨j - 1, by omega⟩ := by ext; simp
      have e2 : (⟨i, by omega⟩ : Fin (m + 3)).castPred (by simp [Fin.ext_iff]; omega) =
          ⟨i, by omega⟩ := by ext; simp
      simp only [e1, e2] at h
      exact h
    obtain ⟨y, hy⟩ := exists_fill (k := k.val) k.isLt x hx
    refine ⟨yonedaEquiv.symm y, fun j hj => ?_⟩
    rw [stdSimplex.δ_comp_yonedaEquiv_symm]
    conv_rhs => rw [← yonedaEquiv.symm_apply_apply (f j hj)]
    congr 1
    rw [← hxj j hj, ← hy j.val j.isLt (Fin.val_ne_of_ne hj)]
    rfl

lemma app_δ {G H : SimplicialObject AddCommGrpCat.{u}} (α : G ⟶ H) {n : ℕ} (j : Fin (n + 2))
    (w : G _⦋n + 1⦌) : (H.δ j).hom ((α.app _).hom w) = (α.app _).hom ((G.δ j).hom w) := by
  have := congrArg (fun φ => φ.hom w) (α.naturality (SimplexCategory.δ j).op)
  simp only [SimplicialObject.δ] at this ⊢
  exact this.symm

lemma app_app_of_comp_eq_id {G H : SimplicialObject AddCommGrpCat.{u}} {p : G ⟶ H} {σ : H ⟶ G}
    (hσ : σ ≫ p = 𝟙 H) {n : ℕ} (w : H _⦋n⦌) : (p.app _).hom ((σ.app _).hom w) = w := by
  have := congrArg (fun φ => (φ.app (op ⦋n⦌)).hom w) hσ
  simp at this
  exact this

open SSet modelCategoryQuillen HomotopicalAlgebra in
/-- A morphism of simplicial abelian groups with a simplicial additive section is a Kan
fibration on underlying simplicial sets. -/
theorem fibration_of_section {G H : SimplicialObject AddCommGrpCat.{u}} (p : G ⟶ H)
    (σ : H ⟶ G) (hσ : σ ≫ p = 𝟙 H) :
    Fibration (Functor.whiskerRight p (forget AddCommGrpCat.{u})) := by
  rw [fibration_iff]
  intro A B ι hι
  simp only [J, MorphismProperty.iSup_iff] at hι
  obtain ⟨n, ⟨i⟩⟩ := hι
  refine ⟨fun {t b} sq => ?_⟩
  have := kanComplex G
  obtain ⟨φ, hφ⟩ := (horn.IsCompatible.of_hom t).exists_lift_of_kanComplex
  let y : G _⦋n + 1⦌ := yonedaEquiv φ
  let bb : H _⦋n + 1⦌ := yonedaEquiv b
  let z : G _⦋n + 1⦌ := y - (σ.app _).hom ((p.app _).hom y) + (σ.app _).hom bb
  refine ⟨⟨{ l := yonedaEquiv.symm z, fac_left := ?_, fac_right := ?_ }⟩⟩
  · refine horn.hom_ext' fun j hj => ?_
    rw [← Category.assoc, horn.ι_ι, stdSimplex.δ_comp_yonedaEquiv_symm]
    conv_rhs => rw [← yonedaEquiv.symm_apply_apply (horn.ι i j hj ≫ t)]
    congr 1
    have h1 : (G.δ j).hom y = yonedaEquiv (horn.ι i j hj ≫ t) := by
      rw [← hφ j hj]
      exact (stdSimplex.yonedaEquiv_δ_comp φ j).symm
    have h2 : (p.app _).hom (yonedaEquiv (horn.ι i j hj ≫ t)) = (H.δ j).hom bb := by
      have := congrArg yonedaEquiv (horn.ι i j hj ≫= sq.w)
      rw [← Category.assoc, ← Category.assoc, horn.ι_ι, stdSimplex.yonedaEquiv_δ_comp,
        SSet.yonedaEquiv_comp] at this
      exact this
    change (G.δ j).hom z = _
    simp only [z, map_add, map_sub, app_δ, h1, h2]
    exact sub_add_cancel _ _
  · apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    change (p.app _).hom z = bb
    simp only [z, map_add, map_sub, app_app_of_comp_eq_id hσ]
    abel

section ModuleCat

variable {R : Type u} [Ring R]

open SSet in
/-- The underlying simplicial set of a simplicial `R`-module is a Kan complex. -/
theorem kanComplex_moduleCat (G : SimplicialObject (ModuleCat.{v} R)) :
    KanComplex (G ⋙ forget (ModuleCat.{v} R)) :=
  kanComplex (G ⋙ forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v})

open SSet modelCategoryQuillen HomotopicalAlgebra in
/-- A morphism of simplicial `R`-modules with a simplicial `R`-linear section is a Kan
fibration on underlying simplicial sets. -/
theorem fibration_of_section_moduleCat {G H : SimplicialObject (ModuleCat.{v} R)} (p : G ⟶ H)
    (σ : H ⟶ G) (hσ : σ ≫ p = 𝟙 H) :
    Fibration (Functor.whiskerRight p (forget (ModuleCat.{v} R))) :=
  fibration_of_section (Functor.whiskerRight p (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))
    (Functor.whiskerRight σ (forget₂ (ModuleCat.{v} R) AddCommGrpCat.{v}))
    (by rw [← Functor.whiskerRight_comp, hσ, Functor.whiskerRight_id'])

end ModuleCat

end StableAdams.ArithmeticFractureSquare.HornFillers
