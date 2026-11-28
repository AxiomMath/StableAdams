module

public import StableAdams.Topology.VectorBundle.Classification.Uniqueness
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.VectorBundle.Classification.AmbientIndependence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Whitney sums are classified by interleaved block sums

* `ilv a b = (a ⊕ b) ∘ ilEquiv`: the interleaving of vectors; `ilGrass P Q · ilv a b = ilv (P a) (Q b)`
  (`ilGrass_mulVec_ilv`) and every fixed vector of `ilGrass P Q` is an interleaving of fixed vectors (`il_decomp`);
* `ilC f g = x ↦ ilGrass (f x) (g x)` and **`pbSum : Pb f ×_X Pb g ≃ₜ Pb (ilC f g)`**;
* `sumTop`: the topology on the total space of `x ↦ E₁ x × E₂ x` induced by the two projections to the total spaces
  of `E₁`, `E₂` (the formula of Mathlib's `FiberBundle.Prod.topologicalSpace`), and `fpHomeo` identifying it with the
  fibred product of the total spaces;
* **`Presentation.sum`**: presentations of `E₁` along `f` and of `E₂` along `g` give a presentation of `E₁ ⊕ E₂` along
  `ilC f g`, and `ginfC (ilC f g) = sumGinf (ginfC f) (ginfC g)` pointwise (`ginfC_ilC`);
* **`exists_sum_presentation`**: for presentations through any two ambient spaces, the Whitney sum has a presentation
  whose map to `G(n+m)∞` is the interleaved sum of the two classifying maps.
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology Bundle

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X : Type} [TopologicalSpace X] {n m K : ℕ}

/-! ### Interleaved vectors -/

theorem append_addNat (a b : Fin K → ℂ) (i : Fin K) : Fin.append a b (i.addNat K) = b i := by
  rw [← Fin.natAdd_eq_addNat]; exact Fin.append_right a b i

theorem bsum_cA (A B : Matrix (Fin K) (Fin K) ℂ) (i j : Fin K) : bsum A B (Fin.castAdd K i) (j.addNat K) = 0 := by
  rw [← Fin.natAdd_eq_addNat]; exact bsum_cn A B i j

theorem bsum_Ac (A B : Matrix (Fin K) (Fin K) ℂ) (i j : Fin K) : bsum A B (i.addNat K) (Fin.castAdd K j) = 0 := by
  rw [← Fin.natAdd_eq_addNat]; exact bsum_nc A B i j

theorem bsum_AA (A B : Matrix (Fin K) (Fin K) ℂ) (i j : Fin K) : bsum A B (i.addNat K) (j.addNat K) = B i j := by
  rw [← Fin.natAdd_eq_addNat, ← Fin.natAdd_eq_addNat]; exact bsum_nn A B i j

/-- The interleaving of two vectors. -/
def ilv (a b : Fin K → ℂ) : Fin (K * 2) → ℂ := fun r => Fin.append a b (ilEquiv K r)

/-- The even part of a vector. -/
def fstv (u : Fin (K * 2) → ℂ) : Fin K → ℂ := fun a => u ((ilEquiv K).symm (Fin.castAdd K a))

/-- The odd part of a vector. -/
def sndv (u : Fin (K * 2) → ℂ) : Fin K → ℂ := fun b => u ((ilEquiv K).symm (Fin.natAdd K b))

theorem ilAppend_split (u : Fin (K * 2) → ℂ) : Fin.append (fstv u) (sndv u) = fun j => u ((ilEquiv K).symm j) := by
  funext j
  refine Fin.addCases (fun a => ?_) (fun b => ?_) j
  · simp [fstv]
  · simp [sndv, append_addNat]

theorem ilv_split (u : Fin (K * 2) → ℂ) : ilv (fstv u) (sndv u) = u := by
  funext r
  simp only [ilv, ilAppend_split, Equiv.symm_apply_apply]

theorem fstv_ilv (a b : Fin K → ℂ) : fstv (ilv a b) = a := by
  funext i; simp [fstv, ilv]

theorem sndv_ilv (a b : Fin K → ℂ) : sndv (ilv a b) = b := by
  funext i; simp [sndv, ilv, append_addNat]

theorem append_add (a a' b b' : Fin K → ℂ) : Fin.append (a + a') (b + b') = Fin.append a b + Fin.append a' b' := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [append_addNat]

theorem append_smul (c : ℂ) (a b : Fin K → ℂ) : Fin.append (c • a) (c • b) = c • Fin.append a b := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;> simp [append_addNat]

theorem ilv_add (a a' b b' : Fin K → ℂ) : ilv (a + a') (b + b') = ilv a b + ilv a' b' := by
  funext r; simp only [ilv, append_add, Pi.add_apply]

theorem ilv_smul (c : ℂ) (a b : Fin K → ℂ) : ilv (c • a) (c • b) = c • ilv a b := by
  funext r; simp only [ilv, append_smul, Pi.smul_apply]

theorem continuous_ilv : Continuous fun p : (Fin K → ℂ) × (Fin K → ℂ) => ilv p.1 p.2 := by
  refine continuous_pi fun r => ?_
  change Continuous fun p : (Fin K → ℂ) × (Fin K → ℂ) => Fin.append p.1 p.2 (ilEquiv K r)
  refine Fin.addCases (motive := fun j => Continuous fun p : (Fin K → ℂ) × (Fin K → ℂ) => Fin.append p.1 p.2 j)
    (fun i => ?_) (fun i => ?_) (ilEquiv K r)
  · simp only [Fin.append_left]; exact (continuous_apply i).comp continuous_fst
  · simp only [Fin.append_right]; exact (continuous_apply i).comp continuous_snd

theorem bsum_mulVec_append (A B : Matrix (Fin K) (Fin K) ℂ) (a b : Fin K → ℂ) :
    bsum A B *ᵥ Fin.append a b = Fin.append (A *ᵥ a) (B *ᵥ b) := by
  funext j
  refine Fin.addCases (fun i => ?_) (fun i => ?_) j <;>
    simp [Matrix.mulVec, dotProduct, Fin.sum_univ_add, append_addNat, bsum_cA, bsum_Ac, bsum_AA]

theorem ilGrass_mulVec_ilv (P : Grass n K) (Q : Grass m K) (a b : Fin K → ℂ) :
    (ilGrass P Q).1 *ᵥ ilv a b = ilv (P.1 *ᵥ a) (Q.1 *ᵥ b) := by
  change (bsum P.1 Q.1).submatrix (ilEquiv K) (ilEquiv K) *ᵥ ilv a b = _
  have e : ilv a b ∘ (ilEquiv K).symm = Fin.append a b := funext fun j => by simp [ilv]
  rw [Matrix.submatrix_mulVec_equiv, e, bsum_mulVec_append]
  rfl

theorem il_decomp (P : Grass n K) (Q : Grass m K) (u : Fin (K * 2) → ℂ) (hu : (ilGrass P Q).1 *ᵥ u = u) :
    P.1 *ᵥ fstv u = fstv u ∧ Q.1 *ᵥ sndv u = sndv u := by
  rw [← ilv_split u, ilGrass_mulVec_ilv] at hu
  have h1 := congrArg fstv hu
  have h2 := congrArg sndv hu
  rw [fstv_ilv, fstv_ilv] at h1
  rw [sndv_ilv, sndv_ilv] at h2
  exact ⟨h1, h2⟩

/-! ### The pullback along the interleaved sum -/

/-- `x ↦ f(x) ⊕ g(x)`, interleaved. -/
def ilC (f : C(X, Grass n K)) (g : C(X, Grass m K)) : C(X, Grass (n + m) (K * 2)) :=
  ⟨fun x => ilGrass (f x) (g x), continuous_ilGrass.comp (f.continuous.prodMk g.continuous)⟩

theorem ginfC_ilC (f : C(X, Grass n K)) (g : C(X, Grass m K)) (x : X) :
    ginfC (ilC f g) x = sumGinf (ginfC f x) (ginfC g x) := (sumGinf_stg (f x) (g x)).symm

/-- The fibred product of the pullbacks. -/
abbrev SumPb (f : C(X, Grass n K)) (g : C(X, Grass m K)) : Type :=
  {pq : PbOf f × PbOf g // pq.1.1.1 = pq.2.1.1}

/-- **The pullback along the interleaved sum is the fibred product of the pullbacks.** -/
def pbSum (f : C(X, Grass n K)) (g : C(X, Grass m K)) : SumPb f g ≃ₜ PbOf (ilC f g) where
  toFun pq := ⟨(pq.1.1.1.1, ilv pq.1.1.1.2 pq.1.2.1.2), by
    change (ilGrass (f _) (g _)).1 *ᵥ _ = _
    rw [ilGrass_mulVec_ilv, pq.1.1.2, (congrArg (fun y => (g y).1 *ᵥ pq.1.2.1.2) pq.2).trans pq.1.2.2]⟩
  invFun u := ⟨(⟨(u.1.1, fstv u.1.2), (il_decomp (f u.1.1) (g u.1.1) u.1.2 u.2).1⟩,
    ⟨(u.1.1, sndv u.1.2), (il_decomp (f u.1.1) (g u.1.1) u.1.2 u.2).2⟩), rfl⟩
  left_inv pq := by
    obtain ⟨⟨⟨⟨x, a⟩, ha⟩, ⟨⟨y, b⟩, hb⟩⟩, hxy⟩ := pq
    change x = y at hxy
    subst hxy
    refine Subtype.ext (Prod.ext (Subtype.ext (Prod.ext rfl ?_)) (Subtype.ext (Prod.ext rfl ?_)))
    · exact fstv_ilv a b
    · exact sndv_ilv a b
  right_inv u := Subtype.ext (Prod.ext rfl (ilv_split u.1.2))
  continuous_toFun := by
    refine Continuous.subtype_mk ((continuous_fst.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk ?_) _
    exact continuous_ilv.comp ((continuous_snd.comp (continuous_subtype_val.comp
      (continuous_fst.comp continuous_subtype_val))).prodMk (continuous_snd.comp (continuous_subtype_val.comp
      (continuous_snd.comp continuous_subtype_val))))
  continuous_invFun := by
    have hx : Continuous fun u : PbOf (ilC f g) => u.1.1 := continuous_fst.comp continuous_subtype_val
    have hw : Continuous fun u : PbOf (ilC f g) => u.1.2 := continuous_snd.comp continuous_subtype_val
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk (hx.prodMk ?_) _)
      (Continuous.subtype_mk (hx.prodMk ?_) _)) _
    · exact continuous_pi fun a => (continuous_apply _).comp hw
    · exact continuous_pi fun b => (continuous_apply _).comp hw

theorem pbSum_fst (f : C(X, Grass n K)) (g : C(X, Grass m K)) (pq : SumPb f g) :
    (pbSum f g pq).1.1 = pq.1.1.1.1 := rfl

theorem pbSum_snd (f : C(X, Grass n K)) (g : C(X, Grass m K)) (pq : SumPb f g) :
    (pbSum f g pq).1.2 = ilv pq.1.1.1.2 pq.1.2.1.2 := rfl

/-! ### The Whitney sum -/

section Whitney

variable {E₁ E₂ : X → Type} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E₁)] [TopologicalSpace (TotalSpace (Fin m → ℂ) E₂)]

variable (n m E₁ E₂) in
/-- The pair of projections from the total space of the Whitney sum. -/
def sumPair (v : TotalSpace (Fin (n + m) → ℂ) fun x => E₁ x × E₂ x) :
    TotalSpace (Fin n → ℂ) E₁ × TotalSpace (Fin m → ℂ) E₂ := (⟨v.1, v.2.1⟩, ⟨v.1, v.2.2⟩)

variable (n m E₁ E₂) in
/-- **The topology of the Whitney sum**, induced by the two projections (Mathlib's
`FiberBundle.Prod.topologicalSpace` formula). -/
@[reducible] def sumTop : TopologicalSpace (TotalSpace (Fin (n + m) → ℂ) fun x => E₁ x × E₂ x) :=
  TopologicalSpace.induced (sumPair n m E₁ E₂) inferInstance

attribute [local instance] sumTop

/-- The fibred product of the total spaces. -/
abbrev TotFP : Type := {vw : TotalSpace (Fin n → ℂ) E₁ × TotalSpace (Fin m → ℂ) E₂ // vw.1.proj = vw.2.proj}

/-- The inverse of the pair map. -/
def fpInv (z : TotFP (n := n) (m := m) (E₁ := E₁) (E₂ := E₂)) : TotalSpace (Fin (n + m) → ℂ) fun x => E₁ x × E₂ x :=
  ⟨z.1.1.proj, (z.1.1.2, cast (congrArg E₂ z.2.symm) z.1.2.2)⟩

theorem sumPair_fpInv (z : TotFP (n := n) (m := m) (E₁ := E₁) (E₂ := E₂)) : sumPair n m E₁ E₂ (fpInv z) = z.1 := by
  obtain ⟨⟨⟨x, a⟩, ⟨y, b⟩⟩, h⟩ := z
  change x = y at h
  subst h
  rfl

/-- **The total space of the Whitney sum is the fibred product of the total spaces.** -/
def fpHomeo : (TotalSpace (Fin (n + m) → ℂ) fun x => E₁ x × E₂ x) ≃ₜ TotFP (n := n) (m := m) (E₁ := E₁) (E₂ := E₂) where
  toFun v := ⟨sumPair n m E₁ E₂ v, rfl⟩
  invFun := fpInv
  left_inv _ := rfl
  right_inv z := Subtype.ext (sumPair_fpInv z)
  continuous_toFun := continuous_induced_dom.subtype_mk _
  continuous_invFun := by
    refine continuous_induced_rng.2 ?_
    have : sumPair n m E₁ E₂ ∘ fpInv = fun z : TotFP (n := n) (m := m) (E₁ := E₁) (E₂ := E₂) => z.1 :=
      funext sumPair_fpInv
    rw [this]
    exact continuous_subtype_val

variable {f : C(X, Grass n K)} {g : C(X, Grass m K)}

theorem Presentation.symm_fst {F : X → Type} [∀ x, AddCommGroup (F x)] [∀ x, Module ℂ (F x)] {k : ℕ}
    [TopologicalSpace (TotalSpace (Fin k → ℂ) F)] {h : C(X, Grass k K)} (P : Presentation (E := F) h) (p : PbOf h) :
    (P.Ψ.symm p).proj = p.1.1 := by
  have := P.fst (P.Ψ.symm p)
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

/-- The two presentations on the fibred products. -/
def fpPres (P₁ : Presentation (E := E₁) f) (P₂ : Presentation (E := E₂) g) :
    TotFP (n := n) (m := m) (E₁ := E₁) (E₂ := E₂) ≃ₜ SumPb f g :=
  (P₁.Ψ.prodCongr P₂.Ψ).subtype fun vw => by
    change vw.1.proj = vw.2.proj ↔ (P₁.Ψ vw.1).1.1 = (P₂.Ψ vw.2).1.1
    rw [P₁.fst, P₂.fst]

/-- **The presentation of the Whitney sum along the interleaved sum.** -/
def Presentation.sum (P₁ : Presentation (E := E₁) f) (P₂ : Presentation (E := E₂) g) :
    Presentation (E := fun x => E₁ x × E₂ x) (ilC f g) where
  Ψ := (fpHomeo.trans (fpPres P₁ P₂)).trans (pbSum f g)
  fst v := P₁.fst ⟨v.1, v.2.1⟩
  add x v w := by
    change ilv (P₁.Ψ ⟨x, v.1 + w.1⟩).1.2 (P₂.Ψ ⟨x, v.2 + w.2⟩).1.2 =
      ilv (P₁.Ψ ⟨x, v.1⟩).1.2 (P₂.Ψ ⟨x, v.2⟩).1.2 + ilv (P₁.Ψ ⟨x, w.1⟩).1.2 (P₂.Ψ ⟨x, w.2⟩).1.2
    rw [P₁.add, P₂.add, ilv_add]
  smul x c v := by
    change ilv (P₁.Ψ ⟨x, c • v.1⟩).1.2 (P₂.Ψ ⟨x, c • v.2⟩).1.2 = c • ilv (P₁.Ψ ⟨x, v.1⟩).1.2 (P₂.Ψ ⟨x, v.2⟩).1.2
    rw [P₁.smul, P₂.smul, ilv_smul]

/-- **Whitney sums are classified by sums in `G∞`**, for presentations through any two ambient spaces. -/
theorem exists_sum_presentation {K₁ K₂ : ℕ} {f : C(X, Grass n K₁)} {g : C(X, Grass m K₂)}
    (P₁ : Presentation (E := E₁) f) (P₂ : Presentation (E := E₂) g) :
    ∃ (L : ℕ) (h : C(X, Grass (n + m) L)), Nonempty (Presentation (E := fun x => E₁ x × E₂ x) h) ∧
      ∀ x, ginfC h x = sumGinf (ginfC f x) (ginfC g x) := by
  obtain ⟨f', ⟨P₁'⟩, hf⟩ := exists_pad P₁ K₂
  obtain ⟨g₀, ⟨P₂₀⟩, hg₀⟩ := exists_pad P₂ K₁
  obtain ⟨g', ⟨P₂'⟩, hg'⟩ := exists_cast (Nat.add_comm K₂ K₁) g₀ P₂₀
  refine ⟨(K₁ + K₂) * 2, ilC f' g', ⟨P₁'.sum P₂'⟩, fun x => ?_⟩
  rw [ginfC_ilC, hf, hg', hg₀]

end Whitney

end StableAdams.ConnectiveComplexKTheory.KGeom
