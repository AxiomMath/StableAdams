module

public import StableAdams.Topology.Homotopy.Path.BoundarySquare
public import StableAdams.Topology.Homotopy.Telescope.Basic
public import Mathlib.Tactic.TypeStar
public import StableAdams.Topology.Homotopy.Telescope.QuotientTopology

@[expose] public section

/-!
# Collapse of the telescope of HEP inclusions

For an increasing sequence `Xₙ ⊂ Xₙ₊₁` whose inclusions have the homotopy extension property
(into the universe of the spaces), the collapse `q : T(X) → X_∞` has an inverse `r` and
homotopies `1 ≃ qr`, `1 ≃ rq`, all under `X₀`, compatible with the finite stages and prefixes.
-/

open unitInterval Topology StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.Telescope

/-- The homotopy extension property of `j : A → B` for targets in the universe `w`, with exact
time-zero and restriction equations. -/
def HasHEP.{w, a, b} {A : Type a} {B : Type b} [TopologicalSpace A] [TopologicalSpace B]
    (j : C(A, B)) : Prop :=
  ∀ (Z : Type w) [TopologicalSpace Z] (g : C(B, Z)) (H : C(A × I, Z)),
    (∀ a, H (a, 0) = g (j a)) →
      ∃ G : C(B × I, Z), (∀ b, G (b, 0) = g b) ∧ ∀ a t, G (j a, t) = H (a, t)

/-- A continuous map landing in the range of an embedding, lifted through it. -/
def liftOfRange {A B W : Type*} [TopologicalSpace A] [TopologicalSpace B] [TopologicalSpace W]
    (e : C(A, B)) (he : IsEmbedding e) (g : C(W, B)) (hg : ∀ w, g w ∈ Set.range e) :
    C(W, A) where
  toFun w := (hg w).choose
  continuous_toFun := by
    rw [he.continuous_iff]
    convert g.continuous using 1
    funext w
    exact (hg w).choose_spec

theorem liftOfRange_spec {A B W : Type*} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace W] (e : C(A, B)) (he : IsEmbedding e) (g : C(W, B))
    (hg : ∀ w, g w ∈ Set.range e) (w : W) : e (liftOfRange e he g hg w) = g w :=
  (hg w).choose_spec

/-! ### Clocks -/

/-- The schedule `aₙ = 2^{-(n+1)}`. -/
def sched (n : ℕ) : ℝ := (1 / 2 : ℝ) ^ (n + 1)

theorem sched_pos (n : ℕ) : 0 < sched n := by unfold sched; positivity

theorem sched_succ (n : ℕ) : sched (n + 1) = sched n / 2 := by unfold sched; ring

theorem sched_succ_lt (n : ℕ) : sched (n + 1) < sched n := by
  rw [sched_succ]; linarith [sched_pos n]

theorem sched_le_half (n : ℕ) : sched n ≤ 1 / 2 := by
  unfold sched
  rw [pow_succ]
  have : (1 / 2 : ℝ) ^ n ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
  nlinarith

theorem sched_lt_one (n : ℕ) : sched n < 1 := by linarith [sched_le_half n]

theorem projI_of_one_le {x : ℝ} (h : 1 ≤ x) : projI x = 1 := by
  unfold projI; rw [Set.projIcc_of_right_le _ h]; rfl

theorem projI_of_nonpos {x : ℝ} (h : x ≤ 0) : projI x = 0 := by
  unfold projI; rw [Set.projIcc_of_le_left _ h]; rfl

/-- The clock running from `1` at `aₙ₊₁` down to `0` at `aₙ`. -/
def clock (n : ℕ) (t : I) : I := projI ((sched n - t) / sched (n + 1))

@[fun_prop]
theorem continuous_clock (n : ℕ) : Continuous (clock n) := by unfold clock; fun_prop

theorem clock_of_le {n : ℕ} {t : I} (h : (t : ℝ) ≤ sched (n + 1)) : clock n t = 1 := by
  apply projI_of_one_le
  rw [le_div_iff₀ (sched_pos _)]
  have := sched_succ n
  linarith

theorem clock_of_ge {n : ℕ} {t : I} (h : sched n ≤ t) : clock n t = 0 :=
  projI_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith) (sched_pos _).le)

/-- The product `s · c` in the interval. -/
def scale (s c : I) : I := projI ((s : ℝ) * c)

@[fun_prop]
theorem continuous_scale : Continuous fun p : I × I => scale p.1 p.2 := by
  unfold scale; fun_prop

@[simp] theorem scale_one (s : I) : scale s 1 = s := projI_eq (by simp)

@[simp] theorem scale_zero (s : I) : scale s 0 = 0 := projI_eq (by simp)

@[simp] theorem zero_scale (c : I) : scale 0 c = 0 := projI_eq (by simp)

/-- The affine clock `[aₙ₊₁, 1] → I`, clamped. -/
def reparam (n : ℕ) (t : I) : I := projI ((t - sched (n + 1)) / (1 - sched (n + 1)))

/-- The affine clock `I → [aₙ₊₁, 1]`. -/
def expand (n : ℕ) (u : I) : I := projI (sched (n + 1) + u * (1 - sched (n + 1)))

@[fun_prop]
theorem continuous_reparam (n : ℕ) : Continuous (reparam n) := by unfold reparam; fun_prop

@[fun_prop]
theorem continuous_expand (n : ℕ) : Continuous (expand n) := by unfold expand; fun_prop

theorem reparam_of_le {n : ℕ} {t : I} (h : (t : ℝ) ≤ sched (n + 1)) : reparam n t = 0 :=
  projI_of_nonpos (div_nonpos_of_nonpos_of_nonneg (by linarith)
    (by linarith [sched_lt_one (n + 1)]))

theorem expand_reparam {n : ℕ} {t : I} (h : sched (n + 1) ≤ t) : expand n (reparam n t) = t := by
  have h1 := sched_lt_one (n + 1)
  have hd : 0 < 1 - sched (n + 1) := by linarith
  have ht := t.2.2
  apply projI_eq
  unfold reparam
  rw [coe_projI (div_nonneg (by linarith) hd.le) ((div_le_one hd).2 (by linarith))]
  field_simp
  ring

theorem expand_zero_le (n : ℕ) : (expand n 0 : ℝ) ≤ sched (n + 1) := by
  unfold expand
  rw [coe_projI] <;> simp <;> linarith [sched_lt_one (n + 1), sched_pos (n + 1)]

/-! ### Prefix ranges -/

section Prefixes

variable {X : ℕ → Type u} [∀ n, TopologicalSpace (X n)] {f : ∀ n, C(X n, X (n + 1))}

/-- The last copy `Xₙ → Tₙ`. -/
def lastIncl (n : ℕ) : C(X n, Prefix X f n) :=
  ⟨fun x => Quot.mk _ (Sum.inr x), continuous_quot_mk.comp continuous_inr⟩

@[simp] theorem prefixIncl_lastIncl (n : ℕ) (x : X n) :
    prefixIncl (f := f) n (lastIncl n x) = incl n x := rfl

theorem incl_mem_range (n : ℕ) (x : X n) : incl (f := f) n x ∈ Set.range (prefixIncl n) :=
  ⟨lastIncl n x, rfl⟩

theorem strip_mem_range (k : ℕ) (p : X k × I) :
    strip (f := f) k p ∈ Set.range (prefixIncl (k + 1)) :=
  ⟨_, (strip_eq_prefixIncl k p).symm⟩

theorem range_prefixIncl_mono {k n : ℕ} (h : k ≤ n) :
    Set.range (prefixIncl (f := f) k) ⊆ Set.range (prefixIncl n) := by
  rintro _ ⟨c, rfl⟩
  induction c using Quot.ind with
  | mk a =>
    rcases a with ⟨⟨j, hj⟩, p⟩ | x
    · exact ⟨Quot.mk _ (Sum.inl ⟨⟨j, by omega⟩, p⟩), rfl⟩
    · rcases h.lt_or_eq with h | rfl
      · exact ⟨Quot.mk _ (Sum.inl ⟨⟨k, h⟩, x, 0⟩), rfl⟩
      · exact ⟨_, rfl⟩

end Prefixes

/-! ### Gluing over the union -/

section UnionLift

variable {Y : Type u} (S : ℕ → Set Y) (hS : Monotone S) {W : Type*}

theorem compat_le (g : ∀ n, S n → W)
    (hg : ∀ n (x : S n), g (n + 1) ⟨x.1, hS (Nat.le_succ n) x.2⟩ = g n x) {k m : ℕ}
    (h : k ≤ m) (z : S k) : g m ⟨z.1, hS h z.2⟩ = g k z := by
  induction m, h using Nat.le_induction with
  | base => rfl
  | succ m hkm ih => rw [← ih]; exact hg m ⟨z.1, hS hkm z.2⟩

/-- A compatible family on the stages, glued to a function on `X_∞`. -/
def unionLift (g : ∀ n, S n → W)
    (_hg : ∀ n (x : S n), g (n + 1) ⟨x.1, hS (Nat.le_succ n) x.2⟩ = g n x) : Union S → W :=
  fun y => g (Set.mem_iUnion.mp y.2).choose ⟨y.1, (Set.mem_iUnion.mp y.2).choose_spec⟩

theorem unionLift_apply (g : ∀ n, S n → W)
    (hg : ∀ n (x : S n), g (n + 1) ⟨x.1, hS (Nat.le_succ n) x.2⟩ = g n x) (n : ℕ) (x : S n) :
    unionLift S hS g hg (toUnionOf S n x) = g n x := by
  have key : ∀ (m : ℕ) (hm : x.1 ∈ S m), g m ⟨x.1, hm⟩ = g n x := by
    intro m hm
    rcases le_total m n with h | h
    · exact (compat_le S hS g hg h ⟨x.1, hm⟩).symm
    · exact compat_le S hS g hg h x
  exact key _ _

end UnionLift

/-! ### The inductive construction -/

section Collapse

variable {Y : Type u} (S : ℕ → Set Y) [∀ n, TopologicalSpace (S n)] (hS : Monotone S)
  (hcont : ∀ n : ℕ, Continuous (Set.inclusion (hS (Nat.le_succ n))))

local notation "𝕋" => Tel (fun n => S n) (inclusions S hS hcont)

/-- A stage `Kₙ : Xₙ × I → T(X)`: constant at `iₙ` up to time `aₙ`, landing in `Tₙ`. -/
structure Stage (n : ℕ) where
  /-- the stage homotopy -/
  K : C(S n × I, 𝕋)
  const : ∀ x (t : I), (t : ℝ) ≤ sched n → K (x, t) = incl n x
  mem : ∀ p, K p ∈ Set.range (prefixIncl (f := inclusions S hS hcont) n)

variable {S hS hcont}

namespace Stage

variable {n : ℕ} (s : Stage S hS hcont n)

/-- The strip homotopy `J(vₙ(x, v), t)`. -/
def J : C((S n × I) × I, 𝕋) where
  toFun p := if (p.2 : ℝ) ≤ sched n then strip n (p.1.1, scale p.1.2 (clock n p.2))
    else s.K (p.1.1, p.2)
  continuous_toFun := by
    refine Continuous.if_le ?_ ?_ (by fun_prop) continuous_const ?_
    · exact (strip n).continuous.comp (by fun_prop)
    · exact s.K.continuous.comp (by fun_prop)
    · intro p hp
      rw [clock_of_ge hp.symm.le, scale_zero]
      exact (s.const _ _ hp.le).symm

theorem J_of_le {x : S n} {v t : I} (h : (t : ℝ) ≤ sched n) :
    s.J ((x, v), t) = strip n (x, scale v (clock n t)) := by
  simp only [J, ContinuousMap.coe_mk, h, ite_true]

theorem J_of_gt {x : S n} {v t : I} (h : sched n < t) : s.J ((x, v), t) = s.K (x, t) := by
  simp only [J, ContinuousMap.coe_mk, not_le.2 h, ite_false]

theorem J_zero (x : S n) (t : I) : s.J ((x, 0), t) = s.K (x, t) := by
  by_cases h : (t : ℝ) ≤ sched n
  · rw [s.J_of_le h, zero_scale, s.const _ _ h]; rfl
  · exact s.J_of_gt (not_le.1 h)

theorem J_time_zero (x : S n) (v : I) : s.J ((x, v), 0) = strip n (x, v) := by
  rw [s.J_of_le (by simp [(sched_pos n).le]), clock_of_le (by simp [(sched_pos _).le]),
    scale_one]

theorem J_time_one (x : S n) (v : I) : s.J ((x, v), 1) = s.K (x, 1) :=
  s.J_of_gt (by simp [sched_lt_one])

theorem J_mem (p : (S n × I) × I) :
    s.J p ∈ Set.range (prefixIncl (f := inclusions S hS hcont) (n + 1)) := by
  obtain ⟨⟨x, v⟩, t⟩ := p
  by_cases h : (t : ℝ) ≤ sched n
  · rw [s.J_of_le h]; exact strip_mem_range _ _
  · rw [s.J_of_gt (not_le.1 h)]; exact range_prefixIncl_mono (Nat.le_succ n) (s.mem _)

theorem toUnion_J (x : S n) (v t : I) :
    toUnion S hS hcont (s.J ((x, v), t)) = toUnion S hS hcont (s.K (x, t)) := by
  by_cases h : (t : ℝ) ≤ sched n
  · rw [s.J_of_le h, s.const _ _ h]; rfl
  · rw [s.J_of_gt (not_le.1 h)]

/-- The prescribed homotopy `Lₙ` on the old subspace `Xₙ ⊂ Xₙ₊₁`. -/
def L : C(S n × I, 𝕋) := s.J.comp ⟨fun p => ((p.1, 1), p.2), by fun_prop⟩

theorem L_apply (x : S n) (t : I) : s.L (x, t) = s.J ((x, 1), t) := rfl

theorem L_of_le_succ {x : S n} {t : I} (h : (t : ℝ) ≤ sched (n + 1)) :
    s.L (x, t) = incl (n + 1) (inclusions S hS hcont n x) := by
  rw [L_apply, s.J_of_le (h.trans (sched_succ_lt n).le), clock_of_le h, scale_one]
  exact strip_one (f := inclusions S hS hcont) n x

/-- `Lₙ` restricted to `[aₙ₊₁, 1]`, reparametrized to `I`, lifted into `Tₙ₊₁`. -/
def H' : C(S n × I, Prefix (fun n => S n) (inclusions S hS hcont) (n + 1)) :=
  liftOfRange (prefixIncl (n + 1)) (isClosedEmbedding_prefixIncl (n + 1)).toIsEmbedding
    (s.L.comp ⟨fun p => (p.1, expand n p.2), by fun_prop⟩) (fun _ => s.J_mem _)

theorem prefixIncl_H' (x : S n) (u : I) :
    prefixIncl (n + 1) (s.H' (x, u)) = s.L (x, expand n u) :=
  liftOfRange_spec _ _ _ _ _

theorem H'_zero (x : S n) :
    s.H' (x, 0) = lastIncl (n + 1) (inclusions S hS hcont n x) := by
  apply prefixIncl_injective (n + 1)
  rw [prefixIncl_H', s.L_of_le_succ (expand_zero_le n)]
  rfl

variable (hhep : ∀ n, HasHEP.{u} (inclusions S hS hcont n))

/-- The HEP extension of `H'` starting at the last copy. -/
def extn : C(S (n + 1) × I, Prefix (fun n => S n) (inclusions S hS hcont) (n + 1)) :=
  (hhep n _ (lastIncl (f := inclusions S hS hcont) (n + 1)) s.H' s.H'_zero).choose

theorem extn_zero (b : S (n + 1)) : s.extn hhep (b, 0) = lastIncl (n + 1) b :=
  (hhep n _ (lastIncl (f := inclusions S hS hcont) (n + 1)) s.H' s.H'_zero).choose_spec.1 b

theorem extn_restrict (x : S n) (u : I) :
    s.extn hhep (inclusions S hS hcont n x, u) = s.H' (x, u) :=
  (hhep n _ (lastIncl (f := inclusions S hS hcont) (n + 1)) s.H' s.H'_zero).choose_spec.2 x u

/-- The next stage `Kₙ₊₁`. -/
def step : Stage S hS hcont (n + 1) where
  K := (prefixIncl (n + 1)).comp ((s.extn hhep).comp ⟨fun p => (p.1, reparam n p.2), by fun_prop⟩)
  const x t h := by
    change prefixIncl (n + 1) (s.extn hhep (x, reparam n t)) = _
    rw [reparam_of_le h, extn_zero]
    rfl
  mem _ := ⟨_, rfl⟩

theorem step_K_incl (x : S n) (t : I) :
    (s.step hhep).K (inclusions S hS hcont n x, t) = s.L (x, t) := by
  change prefixIncl (n + 1) (s.extn hhep (inclusions S hS hcont n x, reparam n t)) = _
  rw [extn_restrict, prefixIncl_H']
  by_cases h : (t : ℝ) ≤ sched (n + 1)
  · rw [reparam_of_le h, s.L_of_le_succ (expand_zero_le n), s.L_of_le_succ h]
  · rw [expand_reparam (not_le.1 h).le]

end Stage

variable (S hS hcont)

/-- `K₀(x, t) = i₀(x)`. -/
def stage0 : Stage S hS hcont 0 where
  K := (incl 0).comp ContinuousMap.fst
  const _ _ _ := rfl
  mem p := incl_mem_range (f := inclusions S hS hcont) 0 p.1

variable (hhep : ∀ n, HasHEP.{u} (inclusions S hS hcont n))

/-- The compatible stages `Kₙ`. -/
def stage : ∀ n, Stage S hS hcont n
  | 0 => stage0 S hS hcont
  | n + 1 => (stage n).step hhep

/-- The stage homotopy `Kₙ : Xₙ × I → T(X)` from `iₙ` to `rₙ`. -/
def collapseStage (n : ℕ) : C(S n × I, 𝕋) := (stage S hS hcont hhep n).K

theorem collapseStage_const (n : ℕ) (x : S n) {t : I} (h : (t : ℝ) ≤ sched n) :
    collapseStage S hS hcont hhep n (x, t) = incl n x := (stage S hS hcont hhep n).const x t h

theorem collapseStage_zero_time (n : ℕ) (x : S n) :
    collapseStage S hS hcont hhep n (x, 0) = incl n x :=
  collapseStage_const S hS hcont hhep n x (by simp [(sched_pos n).le])

theorem collapseStage_zero (x : S 0) (t : I) :
    collapseStage S hS hcont hhep 0 (x, t) = incl 0 x := rfl

theorem collapseStage_succ (n : ℕ) (x : S n) (t : I) :
    collapseStage S hS hcont hhep (n + 1) (inclusions S hS hcont n x, t) =
      (stage S hS hcont hhep n).L (x, t) :=
  (stage S hS hcont hhep n).step_K_incl hhep x t

theorem collapseStage_succ_of_gt (n : ℕ) (x : S n) {t : I} (h : sched n < t) :
    collapseStage S hS hcont hhep (n + 1) (inclusions S hS hcont n x, t) =
      collapseStage S hS hcont hhep n (x, t) := by
  rw [collapseStage_succ, Stage.L_apply, Stage.J_of_gt _ h]; rfl

theorem collapseStage_succ_one (n : ℕ) (x : S n) :
    collapseStage S hS hcont hhep (n + 1) (inclusions S hS hcont n x, 1) =
      collapseStage S hS hcont hhep n (x, 1) :=
  collapseStage_succ_of_gt S hS hcont hhep n x (by simp [sched_lt_one])

theorem toUnion_collapseStage_succ (n : ℕ) (x : S n) (t : I) :
    toUnion S hS hcont (collapseStage S hS hcont hhep (n + 1) (inclusions S hS hcont n x, t)) =
      toUnion S hS hcont (collapseStage S hS hcont hhep n (x, t)) := by
  rw [collapseStage_succ, Stage.L_apply, Stage.toUnion_J]; rfl

/-! ### The inverse and the homotopies -/

/-- The collapse inverse `r : X_∞ → T(X)`, `r|Xₙ = Kₙ(·, 1)`. -/
def collapseInv : C(Union S, 𝕋) where
  toFun := unionLift S hS (fun n x => collapseStage S hS hcont hhep n (x, 1))
    (fun n x => collapseStage_succ_one S hS hcont hhep n x)
  continuous_toFun := by
    rw [continuous_union_iff]
    intro n
    convert (collapseStage S hS hcont hhep n).continuous.comp
      (continuous_id.prodMk continuous_const) using 1
    funext x
    exact unionLift_apply S hS _ _ n x

theorem collapseInv_apply (n : ℕ) (x : S n) :
    collapseInv S hS hcont hhep (toUnionOf S n x) = collapseStage S hS hcont hhep n (x, 1) :=
  unionLift_apply S hS (fun n x => collapseStage S hS hcont hhep n (x, 1))
    (fun n x => collapseStage_succ_one S hS hcont hhep n x) n x

/-- Under `X₀`: `r ∘ (X₀ → X_∞) = i₀`. -/
theorem collapseInv_toUnionOf_zero (x : S 0) :
    collapseInv S hS hcont hhep (toUnionOf S 0 x) = incl 0 x :=
  collapseInv_apply S hS hcont hhep 0 x

/-- The stage functions of the union homotopy, `t ↦ q Kₙ(x, t)`. -/
def unionHomotopyFun : Union S → I → Union S :=
  unionLift S hS (fun n x t => toUnion S hS hcont (collapseStage S hS hcont hhep n (x, t)))
    (fun n x => funext fun t => toUnion_collapseStage_succ S hS hcont hhep n x t)

theorem unionHomotopyFun_apply (n : ℕ) (x : S n) (t : I) :
    unionHomotopyFun S hS hcont hhep (toUnionOf S n x) t =
      toUnion S hS hcont (collapseStage S hS hcont hhep n (x, t)) := by
  unfold unionHomotopyFun
  rw [unionLift_apply]

/-- The homotopy `1 ≃ q r` on `X_∞`, given on `Xₙ` by `q ∘ Kₙ`. -/
def collapseHomotopyUnion :
    ContinuousMap.Homotopy (ContinuousMap.id (Union S))
      ((toUnion S hS hcont).comp (collapseInv S hS hcont hhep)) where
  toFun p := unionHomotopyFun S hS hcont hhep p.2 p.1
  continuous_toFun := by
    have : Continuous fun p : Union S × I => unionHomotopyFun S hS hcont hhep p.1 p.2 := by
      rw [continuous_union_homotopy_iff]
      intro n
      convert (toUnion S hS hcont).continuous.comp (collapseStage S hS hcont hhep n).continuous
        using 1
      funext p
      exact unionHomotopyFun_apply S hS hcont hhep n p.1 p.2
    exact this.comp continuous_swap
  map_zero_left y := by
    obtain ⟨n, x, rfl⟩ := toUnionOf_surjective S y
    change unionHomotopyFun S hS hcont hhep _ 0 = _
    rw [unionHomotopyFun_apply, collapseStage_zero_time]
    rfl
  map_one_left y := by
    obtain ⟨n, x, rfl⟩ := toUnionOf_surjective S y
    change unionHomotopyFun S hS hcont hhep _ 1 = _
    rw [unionHomotopyFun_apply, ContinuousMap.comp_apply, collapseInv_apply]

theorem collapseHomotopyUnion_apply (n : ℕ) (x : S n) (t : I) :
    collapseHomotopyUnion S hS hcont hhep (t, toUnionOf S n x) =
      toUnion S hS hcont (collapseStage S hS hcont hhep n (x, t)) :=
  unionHomotopyFun_apply S hS hcont hhep n x t

/-- Under `X₀`: the union homotopy is constant on `X₀`. -/
theorem collapseHomotopyUnion_zero (x : S 0) (t : I) :
    collapseHomotopyUnion S hS hcont hhep (t, toUnionOf S 0 x) = toUnionOf S 0 x :=
  collapseHomotopyUnion_apply S hS hcont hhep 0 x t

theorem stage_J_seam (n : ℕ) (x : S n) (t : I) :
    (stage S hS hcont hhep n).J ((x, 1), t) =
      (stage S hS hcont hhep (n + 1)).J ((inclusions S hS hcont n x, 0), t) := by
  rw [Stage.J_zero]
  exact (collapseStage_succ S hS hcont hhep n x t).symm

/-- The homotopy `1 ≃ r q` on the telescope, given on the `n`-th strip by `J`. -/
def collapseHomotopyTel :
    ContinuousMap.Homotopy (ContinuousMap.id 𝕋)
      ((collapseInv S hS hcont hhep).comp (toUnion S hS hcont)) where
  toFun q := Quot.lift (fun p : Σ n, S n × I => (stage S hS hcont hhep p.1).J (p.2, q.1))
    (by rintro _ _ ⟨n, x⟩; exact stage_J_seam S hS hcont hhep n x q.1) q.2
  continuous_toFun := by
    have h : Continuous fun q : 𝕋 × I =>
        Quot.lift (fun p : Σ n, S n × I => (stage S hS hcont hhep p.1).J (p.2, q.2))
          (by rintro _ _ ⟨n, x⟩; exact stage_J_seam S hS hcont hhep n x q.2) q.1 := by
      rw [continuous_homotopy_iff]
      intro n
      exact (stage S hS hcont hhep n).J.continuous
    exact h.comp continuous_swap
  map_zero_left y := by
    induction y using Quot.ind with
    | mk p => exact (stage S hS hcont hhep p.1).J_time_zero p.2.1 p.2.2
  map_one_left y := by
    induction y using Quot.ind with
    | mk p =>
      refine ((stage S hS hcont hhep p.1).J_time_one p.2.1 p.2.2).trans ?_
      exact (collapseInv_apply S hS hcont hhep p.1 p.2.1).symm

theorem collapseHomotopyTel_strip (n : ℕ) (p : S n × I) (t : I) :
    collapseHomotopyTel S hS hcont hhep (t, strip n p) = (stage S hS hcont hhep n).J (p, t) :=
  rfl

theorem collapseHomotopyTel_incl (n : ℕ) (x : S n) (t : I) :
    collapseHomotopyTel S hS hcont hhep (t, incl n x) = collapseStage S hS hcont hhep n (x, t) :=
  (stage S hS hcont hhep n).J_zero x t

/-- Under `X₀`: the telescope homotopy is constant on `i₀(X₀)`. -/
theorem collapseHomotopyTel_incl_zero (x : S 0) (t : I) :
    collapseHomotopyTel S hS hcont hhep (t, incl 0 x) = incl 0 x :=
  collapseHomotopyTel_incl S hS hcont hhep 0 x t

/-- `rq ≃ 1` relative to any subset of `i₀(X₀)`. -/
def collapseHomotopyRelTel (A : Set 𝕋) (hA : A ⊆ Set.range (incl 0)) :
    ContinuousMap.HomotopyRel (ContinuousMap.id 𝕋)
      ((collapseInv S hS hcont hhep).comp (toUnion S hS hcont)) A where
  toHomotopy := collapseHomotopyTel S hS hcont hhep
  prop' t y hy := by
    obtain ⟨x, rfl⟩ := hA hy
    exact collapseHomotopyTel_incl_zero S hS hcont hhep x t

/-- `qr ≃ 1` relative to any subset of `X₀`. -/
def collapseHomotopyRelUnion (A : Set (Union S)) (hA : A ⊆ Set.range (toUnionOf S 0)) :
    ContinuousMap.HomotopyRel (ContinuousMap.id (Union S))
      ((toUnion S hS hcont).comp (collapseInv S hS hcont hhep)) A where
  toHomotopy := collapseHomotopyUnion S hS hcont hhep
  prop' t y hy := by
    obtain ⟨x, rfl⟩ := hA hy
    exact collapseHomotopyUnion_zero S hS hcont hhep x t

/-- The based homotopy equivalence `q : (T(X), i₀ x₀) → (X_∞, x₀)` for any `x₀ ∈ X₀`. -/
def collapseBasedEquiv (x₀ : S 0) :
    BasedHomotopyEquiv 𝕋 (Union S) (basepoint x₀) (toUnionOf S 0 x₀) where
  toFun := toUnion S hS hcont
  invFun := collapseInv S hS hcont hhep
  map_base := rfl
  inv_map_base := collapseInv_toUnionOf_zero S hS hcont hhep x₀
  left := (collapseHomotopyRelTel S hS hcont hhep {basepoint x₀}
    (Set.singleton_subset_iff.2 ⟨x₀, rfl⟩)).symm
  right := (collapseHomotopyRelUnion S hS hcont hhep {toUnionOf S 0 x₀}
    (Set.singleton_subset_iff.2 ⟨x₀, rfl⟩)).symm

end Collapse

end StableAdams.ArithmeticFractureSquare.Telescope
