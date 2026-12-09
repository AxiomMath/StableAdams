module

public import StableAdams.AlgebraicTopology.KTheory.Telescope.LineStabilization
public import StableAdams.Topology.VectorBundle.Tautological.VectorBundle
public import Mathlib.Tactic.Linter.Style
public import StableAdams.Topology.VectorBundle.Classification.NearbyPullback
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Complements: every class has a complement with trivial sum

For a compact space `X`:

* `cplProj P = 1 - P ∈ G(K - n, K)` (`cplProj_mem`, by `rank = trace`), `idGrass : G(K, K)`;
* **`trivPres`**: for `f : X → G(n, K)` the Whitney sum of the Mathlib pullbacks `f *ᵖ Taut` and `(1 - f) *ᵖ Taut`
  is presented along the constant identity projection, `(x, (a, b)) ↦ (x, a + b)` with inverse
  `(x, w) ↦ (x, (f w, (1 - f) w))`;
* `trivPlane_eq`: the trivial `K`-plane of the telescope is the identity projection of `G(K, K)`;
  `nsmul_vline`: `K • [ℂ] = [ℂᴷ]`;
* **`vclass_complement`**: `[f] + [1 - f] = K • [ℂ]`; **`exists_complement`**: every class `v` has `w` with
  `v + w = K • [ℂ]`.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology Bundle

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {n K : ℕ}

/-! ### Complementary projections -/

theorem grass_le (P : Grass n K) : n ≤ K := by
  have h := Matrix.rank_le_width P.1
  rw [P.2.2] at h
  simpa using h

theorem cplProj_mem (P : Grass n K) : 1 - P.1 ∈ Grass (K - n) K := by
  have hp : IsStarProjection (1 - P.1) := P.2.1.one_sub
  refine ⟨hp, ?_⟩
  apply Nat.cast_injective (R := ℂ)
  rw [rank_eq_trace hp.isIdempotentElem, Matrix.trace_sub, Matrix.trace_one, Fintype.card_fin,
    ← rank_eq_trace P.2.1.isIdempotentElem, P.2.2, Nat.cast_sub (grass_le P)]

/-- The complementary projection. -/
def cplProj (P : Grass n K) : Grass (K - n) K := ⟨1 - P.1, cplProj_mem P⟩

/-- The identity projection, of rank `r = K`. -/
def idGrass {r : ℕ} (h : r = K) : Grass r K :=
  ⟨1, IsStarProjection.one _, by rw [Matrix.rank_one, Fintype.card_fin, h]⟩

/-- **The trivial `K`-plane is the identity projection of `G(K, K)`.** -/
theorem trivPlane_eq (K : ℕ) : trivPlane K = stgG K K (idGrass rfl) := by
  induction K with
  | zero =>
    apply Subtype.ext; funext i j
    show zeroG.1 i j = padG 0 0 (idGrass rfl) i j
    simp [zeroG_val, padG]
  | succ K ih =>
    rw [trivPlane_succ, ih, sInf_stg]
    congr 1
    exact Subtype.ext pre_one

/-! ### The trivial presentation of the Whitney sum -/

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

/-- `x ↦ 1 - f(x)`. -/
def cplProjC (f : C(X, Grass n K)) : C(X, Grass (K - n) K) :=
  ⟨fun x => cplProj (f x), ((continuous_const.sub (continuous_subtype_val.comp f.continuous))).subtype_mk _⟩

/-- The constant identity projection. -/
def oneC (h : n + (K - n) = K) : C(X, Grass (n + (K - n)) K) := ContinuousMap.const X (idGrass h)

attribute [local instance] sumTop

variable (f : C(X, Grass n K))

/-- The Whitney sum of the pullbacks along `f` and `1 - f`. -/
abbrev CSum : X → Type := fun x => (⇑f *ᵖ (TautF n K)) x × (⇑(cplProjC f) *ᵖ (TautF (K - n) K)) x

theorem fix_add_comp (x : X) (a b : Fin K → ℂ) (ha : (f x).1 *ᵥ a = a) (hb : (1 - (f x).1) *ᵥ b = b) :
    (f x).1 *ᵥ (a + b) = a ∧ (1 - (f x).1) *ᵥ (a + b) = b := by
  have hfb : (f x).1 *ᵥ b = 0 := by
    rw [← hb, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, grass_idem, sub_self, Matrix.zero_mulVec]
  have hca : (1 - (f x).1) *ᵥ a = 0 := by rw [Matrix.sub_mulVec, Matrix.one_mulVec, ha, sub_self]
  refine ⟨?_, ?_⟩
  · rw [Matrix.mulVec_add, ha, hfb, add_zero]
  · rw [Matrix.mulVec_add, hca, hb, zero_add]

/-- The module structure of the fibres of the Whitney sum (through the additive groups of the factors). -/
instance (priority := high) csModule (x : X) :
    @Module ℂ (CSum f x) _ (inferInstance : AddCommGroup (CSum f x)).toAddCommMonoid :=
  @Prod.instModule ℂ _ _ _ (pbAddCommGroup (E := TautF n K) f x).toAddCommMonoid
    (pbAddCommGroup (E := TautF (K - n) K) (cplProjC f) x).toAddCommMonoid (pbModule (E := TautF n K) f x)
    (pbModule (E := TautF (K - n) K) (cplProjC f) x)

/-- The fibre value of the first summand. -/
def csA (v : TotalSpace (Fin (n + (K - n)) → ℂ) (CSum f)) : Fin K → ℂ :=
  (show ↥(tautSub (f v.1)) from v.2.1).1

/-- The fibre value of the second summand. -/
def csB (v : TotalSpace (Fin (n + (K - n)) → ℂ) (CSum f)) : Fin K → ℂ :=
  (show ↥(tautSub (cplProjC f v.1)) from v.2.2).1

theorem continuous_csA : Continuous (csA f) := by
  have h1 : Continuous fun v : TotalSpace (Fin (n + (K - n)) → ℂ) (CSum f) => (sumPair _ _ _ _ v).1 :=
    continuous_fst.comp continuous_induced_dom
  exact (continuous_snd.comp (continuous_tautTv.comp ((Pullback.continuous_lift (Fin n → ℂ) (TautF n K) f).comp h1))).congr
    fun _ => rfl

theorem continuous_csB : Continuous (csB f) := by
  have h1 : Continuous fun v : TotalSpace (Fin (n + (K - n)) → ℂ) (CSum f) => (sumPair _ _ _ _ v).2 :=
    continuous_snd.comp continuous_induced_dom
  exact (continuous_snd.comp (continuous_tautTv.comp
    ((Pullback.continuous_lift (Fin (K - n) → ℂ) (TautF (K - n) K) (cplProjC f)).comp h1))).congr fun _ => rfl

/-- The inverse of the trivial presentation. -/
def csInv (h : n + (K - n) = K) (q : PbOf (oneC (X := X) h)) : TotalSpace (Fin (n + (K - n)) → ℂ) (CSum f) :=
  ⟨q.1.1, ((⟨(f q.1.1).1 *ᵥ q.1.2, grass_mulVec_idem _ _⟩ : tautSub (f q.1.1)),
    (⟨(cplProjC f q.1.1).1 *ᵥ q.1.2, grass_mulVec_idem _ _⟩ : tautSub (cplProjC f q.1.1)))⟩

theorem continuous_csInv (h : n + (K - n) = K) : Continuous (csInv f h) := by
  have hx : Continuous fun q : PbOf (oneC (X := X) h) => q.1.1 := continuous_fst.comp continuous_subtype_val
  have hw : Continuous fun q : PbOf (oneC (X := X) h) => q.1.2 := continuous_snd.comp continuous_subtype_val
  refine continuous_induced_rng.2 (Continuous.prodMk ?_ ?_)
  · refine (inducing_pullbackTotalSpaceEmbedding (Fin n → ℂ) (TautF n K) f).continuous_iff.2 ?_
    refine hx.prodMk (continuous_induced_rng.2 ((f.continuous.comp hx).prodMk ?_))
    exact ((continuous_subtype_val.comp f.continuous).comp hx).matrix_mulVec hw
  · refine (inducing_pullbackTotalSpaceEmbedding (Fin (K - n) → ℂ) (TautF (K - n) K) (cplProjC f)).continuous_iff.2 ?_
    refine hx.prodMk (continuous_induced_rng.2 (((cplProjC f).continuous.comp hx).prodMk ?_))
    exact ((continuous_subtype_val.comp (cplProjC f).continuous).comp hx).matrix_mulVec hw

/-- **The trivial presentation of `f *ᵖ Taut ⊕ (1 - f) *ᵖ Taut`.** -/
def trivPres (h : n + (K - n) = K) : Presentation (E := CSum f) (oneC (X := X) h) where
  Ψ :=
    { toFun := fun v => ⟨(v.1, csA f v + csB f v), Matrix.one_mulVec _⟩
      invFun := csInv f h
      left_inv := fun v => by
        obtain ⟨x, a, b⟩ := v
        have hh := fix_add_comp f x a.1 b.1 a.2 b.2
        change (⟨x, ((⟨(f x).1 *ᵥ (a.1 + b.1), _⟩ : tautSub (f x)),
          (⟨(1 - (f x).1) *ᵥ (a.1 + b.1), _⟩ : tautSub (cplProjC f x)))⟩ : TotalSpace _ (CSum f)) = ⟨x, (a, b)⟩
        congr 2
        · exact Subtype.ext hh.1
        · exact Subtype.ext hh.2
      right_inv := fun q => Subtype.ext (Prod.ext rfl (by
        change (f q.1.1).1 *ᵥ q.1.2 + (1 - (f q.1.1).1) *ᵥ q.1.2 = q.1.2
        rw [Matrix.sub_mulVec, Matrix.one_mulVec, add_sub_cancel]))
      continuous_toFun := by
        have hp : Continuous fun v : TotalSpace (Fin (n + (K - n)) → ℂ) (CSum f) => v.1 :=
          ((Pullback.continuous_proj (Fin n → ℂ) (TautF n K) f).comp
            (continuous_fst.comp continuous_induced_dom)).congr fun _ => rfl
        exact (hp.prodMk ((continuous_csA f).add (continuous_csB f))).subtype_mk _
      continuous_invFun := continuous_csInv f h }
  fst _ := rfl
  add x v w := by
    change csA f ⟨x, v + w⟩ + csB f ⟨x, v + w⟩ = (csA f ⟨x, v⟩ + csB f ⟨x, v⟩) + (csA f ⟨x, w⟩ + csB f ⟨x, w⟩)
    rw [show csA f ⟨x, v + w⟩ = csA f ⟨x, v⟩ + csA f ⟨x, w⟩ from rfl,
      show csB f ⟨x, v + w⟩ = csB f ⟨x, v⟩ + csB f ⟨x, w⟩ from rfl]
    abel
  smul x c v := by
    change csA f ⟨x, c • v⟩ + csB f ⟨x, c • v⟩ = c • (csA f ⟨x, v⟩ + csB f ⟨x, v⟩)
    rw [show csA f ⟨x, c • v⟩ = c • csA f ⟨x, v⟩ from rfl, show csB f ⟨x, c • v⟩ = c • csB f ⟨x, v⟩ from rfl,
      smul_add]

/-! ### Complements in the monoid of classes -/

/-- The constant trivial plane. -/
def trivC (k : ℕ) : C(X, Ginf k) := ContinuousMap.const X (trivPlane k)

theorem nsmul_vline (k : ℕ) : k • (vline : VectC X) = ⟨k, ⟦trivC k⟧⟩ := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [succ_nsmul', ih, ← vclass_sInf]
    rfl

/-- **`[f] + [1 - f] = K • [ℂ]`.** -/
theorem vclass_complement (hnK : n ≤ K) :
    (⟨n, ⟦ginfC f⟧⟩ : VectC X) + ⟨K - n, ⟦ginfC (cplProjC f)⟧⟩ = K • vline := by
  have h : n + (K - n) = K := Nat.add_sub_cancel' hnK
  obtain ⟨L, g, P, hP⟩ := vclass_sum (pullbackTautPres f) (pullbackTautPres (cplProjC f))
  have e := vclass_eq P (trivPres f h)
  rw [nsmul_vline]
  change vclass (pullbackTautPres f) + vclass (pullbackTautPres (cplProjC f)) = _
  rw [← hP, e]
  change (⟨n + (K - n), ⟦ginfC (oneC h)⟧⟩ : VectC X) = _
  rw [sigma_re h]
  congr 2
  ext1 x
  apply Subtype.ext
  rw [trivC, ContinuousMap.const_apply, trivPlane_eq]
  rfl

/-- **Every class has a complement**: `v + w = K • [ℂ]`. -/
theorem exists_complement (v : VectC X) : ∃ (K : ℕ) (w : VectC X), v + w = K • vline := by
  obtain ⟨n, q⟩ := v
  induction q using Quotient.inductionOn with | h g => ?_
  by_cases hX : Nonempty X
  · obtain ⟨K, f, hf⟩ := exists_liftG_of_compact g
    refine ⟨K, ⟨K - n, ⟦ginfC (cplProjC f)⟧⟩, ?_⟩
    have : g = ginfC f := ContinuousMap.ext fun x => (hf x).symm
    rw [this]
    exact vclass_complement f (grass_le (f hX.some))
  · have hX' : IsEmpty X := not_nonempty_iff.1 hX
    refine ⟨n, 0, ?_⟩
    rw [add_zero, nsmul_vline]
    exact congrArg (Sigma.mk n) (congrArg _ (ContinuousMap.ext fun x => (hX'.false x).elim))

end StableAdams.ConnectiveComplexKTheory.KGeom
