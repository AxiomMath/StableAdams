module

public import Mathlib.GroupTheory.MonoidLocalization.GrothendieckGroup
public import StableAdams.Topology.VectorBundle.Classification.WhitneySum
import StableAdams.Topology.VectorBundle.Classification.AmbientIndependence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The monoid of classifying classes and its group completion

For a compact space `X`:

* `HCls X k`: homotopy classes of maps `X → G∞(k)`; `sumC f g = x ↦ f(x) ⊕ g(x)` (continuous on compact families,
  `continuous_sumGinf_compact`), compatible with homotopy (`sumC_homotopic`);
* **`VectC X = Σ k, HCls X k`** is a commutative monoid (`instAddCommMonoidVectC`) under the interleaved sum, with
  unit the rank-zero point: associativity from the odd-rotation homotopy and `gConj_assoc`, units from
  `unitRHomotopy`/`unitLHomotopy`, commutativity from the rotation homotopy `rotHomotopy` and `reGfun_sumGinf`;
* **`KZero X = GrothendieckAddGroup (VectC X)`**, its group completion;
* `vclass P`: the class of a presented bundle; it is independent of the presentation (`vclass_eq`)
  and additive under Whitney sums (`vclass_sum`).
-/

noncomputable section

set_option linter.unusedSectionVars false

open Matrix Set Function Topology Bundle
open scoped unitInterval

namespace StableAdams.ConnectiveComplexKTheory.KGeom

variable {X : Type} [TopologicalSpace X] [CompactSpace X]

variable (X) in
/-- The homotopy relation on maps `X → G∞(k)`. -/
def htSetoid (k : ℕ) : Setoid C(X, Ginf k) := ⟨ContinuousMap.Homotopic, ContinuousMap.Homotopic.equivalence⟩

variable (X) in
/-- Homotopy classes of maps `X → G∞(k)`. -/
abbrev HCls (k : ℕ) : Type := Quotient (htSetoid X k)

/-- The pointwise interleaved sum. -/
def sumC {n m : ℕ} (f : C(X, Ginf n)) (g : C(X, Ginf m)) : C(X, Ginf (n + m)) :=
  ⟨fun x => sumGinf (f x) (g x), continuous_sumGinf_compact f g⟩

theorem sumC_homotopic {n m : ℕ} {f f' : C(X, Ginf n)} {g g' : C(X, Ginf m)} (hf : f.Homotopic f')
    (hg : g.Homotopic g') : (sumC f g).Homotopic (sumC f' g') := by
  obtain ⟨F⟩ := hf
  obtain ⟨G⟩ := hg
  exact ⟨⟨⟨fun p => sumGinf (F p) (G p), continuous_sumGinf_compact F.toContinuousMap G.toContinuousMap⟩,
    fun x => by
      change sumGinf (F (0, x)) (G (0, x)) = sumGinf (f x) (g x)
      rw [F.apply_zero, G.apply_zero],
    fun x => by
      change sumGinf (F (1, x)) (G (1, x)) = sumGinf (f' x) (g' x)
      rw [F.apply_one, G.apply_one]⟩⟩

/-- Rank relabelling of maps. -/
def relabelC {a b : ℕ} (h : a = b) (f : C(X, Ginf a)) : C(X, Ginf b) := (⟨reG h, (reG h).continuous⟩ : C(Ginf a, Ginf b)).comp f

theorem htp_of {Y : Type} [TopologicalSpace Y] {g₀ g₁ : C(Y, Y)} (H : g₀.Homotopy g₁) (f : C(X, Y)) :
    (g₀.comp f).Homotopic (g₁.comp f) :=
  ContinuousMap.Homotopic.comp ⟨H⟩ (ContinuousMap.Homotopic.refl f)

theorem htp_id {Y : Type} [TopologicalSpace Y] {g : C(Y, Y)} (H : (ContinuousMap.id Y).Homotopy g)
    (f : C(X, Y)) : f.Homotopic (g.comp f) := by
  simpa using htp_of H f

variable (X) in
/-- **Classifying classes of all ranks.** -/
abbrev VectC : Type := Σ k, HCls X k

theorem sigma_re {a b : ℕ} (h : a = b) (f : C(X, Ginf a)) :
    (⟨a, ⟦f⟧⟩ : VectC X) = ⟨b, ⟦relabelC h f⟧⟩ := by
  subst h; rfl

/-- The constant rank-zero map. -/
def zeroC : C(X, Ginf 0) := ContinuousMap.const X zeroG

instance : Add (VectC X) :=
  ⟨fun a b => ⟨a.1 + b.1, Quotient.map₂ sumC (fun _ _ hf _ _ hg => sumC_homotopic hf hg) a.2 b.2⟩⟩

instance : Zero (VectC X) := ⟨⟨0, ⟦zeroC⟧⟩⟩

theorem vadd_mk {n m : ℕ} (f : C(X, Ginf n)) (g : C(X, Ginf m)) :
    (⟨n, ⟦f⟧⟩ : VectC X) + ⟨m, ⟦g⟧⟩ = ⟨n + m, ⟦sumC f g⟧⟩ := rfl

theorem vadd_assoc (u v w : VectC X) : u + v + w = u + (v + w) := by
  obtain ⟨a, qf⟩ := u
  obtain ⟨b, qg⟩ := v
  obtain ⟨c, qh⟩ := w
  induction qf using Quotient.inductionOn with | h f => ?_
  induction qg using Quotient.inductionOn with | h g => ?_
  induction qh using Quotient.inductionOn with | h h => ?_
  rw [vadd_mk, vadd_mk, vadd_mk, vadd_mk, sigma_re (Nat.add_assoc a b c).symm (sumC f (sumC g h))]
  refine congrArg (Sigma.mk _) (Quotient.sound ?_)
  change (sumC (sumC f g) h).Homotopic (relabelC _ (sumC f (sumC g h)))
  have h1 := htp_id (unitRHomotopy (a + b + c)) (sumC (sumC f g) h)
  have h2 := htp_of (oddRotHomotopy assocEmb (a + b + c)) (sumC (sumC f g) h)
  have e3 : (gConj assocEmb (a + b + c)).comp (sumC (sumC f g) h) =
      (unitL (a + b + c)).comp (relabelC (Nat.add_assoc a b c).symm (sumC f (sumC g h))) :=
    ContinuousMap.ext fun x => gConj_assoc (f x) (g x) (h x)
  rw [e3] at h2
  exact (h1.trans h2).trans (htp_id (unitLHomotopy _) _).symm

theorem vzero_add (u : VectC X) : 0 + u = u := by
  obtain ⟨n, qf⟩ := u
  induction qf using Quotient.inductionOn with | h f => ?_
  change (⟨0, ⟦zeroC⟧⟩ : VectC X) + ⟨n, ⟦f⟧⟩ = _
  rw [vadd_mk, sigma_re (Nat.zero_add n)]
  refine congrArg (Sigma.mk _) (Quotient.sound ?_)
  change (relabelC _ (sumC zeroC f)).Homotopic f
  have e : relabelC (Nat.zero_add n) (sumC zeroC f) = (unitL n).comp f := rfl
  rw [e]
  exact (htp_id (unitLHomotopy n) f).symm

theorem vadd_zero (u : VectC X) : u + 0 = u := by
  obtain ⟨n, qf⟩ := u
  induction qf using Quotient.inductionOn with | h f => ?_
  change (⟨n, ⟦f⟧⟩ : VectC X) + ⟨0, ⟦zeroC⟧⟩ = _
  rw [vadd_mk, sigma_re (Nat.add_zero n)]
  refine congrArg (Sigma.mk _) (Quotient.sound ?_)
  change (relabelC _ (sumC f zeroC)).Homotopic f
  have e : relabelC (Nat.add_zero n) (sumC f zeroC) = (unitR n).comp f := rfl
  rw [e]
  exact (htp_id (unitRHomotopy n) f).symm

theorem vadd_comm (u v : VectC X) : u + v = v + u := by
  obtain ⟨n, qf⟩ := u
  obtain ⟨m, qg⟩ := v
  induction qf using Quotient.inductionOn with | h f => ?_
  induction qg using Quotient.inductionOn with | h g => ?_
  rw [vadd_mk, vadd_mk, sigma_re (Nat.add_comm m n) (sumC g f)]
  refine congrArg (Sigma.mk _) (Quotient.sound ?_)
  change (sumC f g).Homotopic (relabelC _ (sumC g f))
  have e : relabelC (Nat.add_comm m n) (sumC g f) = (swapGC (n + m)).comp (sumC f g) :=
    ContinuousMap.ext fun x => reGfun_sumGinf (f x) (g x)
  rw [e]
  exact htp_id (rotHomotopy (n + m)) (sumC f g)

/-- **The commutative monoid of classifying classes under the interleaved sum.** -/
instance instAddCommMonoidVectC : AddCommMonoid (VectC X) where
  add_assoc := vadd_assoc
  zero_add := vzero_add
  add_zero := vadd_zero
  add_comm := vadd_comm
  nsmul := nsmulRec

variable (X) in
/-- **The group completion of the monoid of classifying classes.** -/
abbrev KZero : Type := Algebra.GrothendieckAddGroup (VectC X)

/-! ### Classes of presented bundles -/

section Bundle

variable {n : ℕ} {E : X → Type} [∀ x, AddCommGroup (E x)] [∀ x, Module ℂ (E x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E)]

/-- The classifying class of a presented bundle. -/
def vclass {K : ℕ} {f : C(X, Grass n K)} (_ : Presentation (E := E) f) : VectC X := ⟨n, ⟦ginfC f⟧⟩

/-- **The class does not depend on the presentation.** -/
theorem vclass_eq {K₁ K₂ : ℕ} {f : C(X, Grass n K₁)} {g : C(X, Grass n K₂)} (P₁ : Presentation (E := E) f)
    (P₂ : Presentation (E := E) g) : vclass P₁ = vclass P₂ :=
  congrArg (Sigma.mk n) (Quotient.sound (classifying_unique_amb P₁ P₂))

variable {E₂ : X → Type} [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E₂)]

end Bundle

section Whitney

variable {n m : ℕ} {E₁ E₂ : X → Type} [∀ x, AddCommGroup (E₁ x)] [∀ x, Module ℂ (E₁ x)]
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module ℂ (E₂ x)]
  [TopologicalSpace (TotalSpace (Fin n → ℂ) E₁)] [TopologicalSpace (TotalSpace (Fin m → ℂ) E₂)]

attribute [local instance] sumTop

/-- **Classes are additive under Whitney sums.** -/
theorem vclass_sum {K₁ K₂ : ℕ} {f : C(X, Grass n K₁)} {g : C(X, Grass m K₂)}
    (P₁ : Presentation (E := E₁) f) (P₂ : Presentation (E := E₂) g) :
    ∃ (L : ℕ) (h : C(X, Grass (n + m) L)) (P : Presentation (E := fun x => E₁ x × E₂ x) h),
      vclass P = vclass P₁ + vclass P₂ := by
  obtain ⟨L, h, ⟨P⟩, hP⟩ := exists_sum_presentation P₁ P₂
  refine ⟨L, h, P, ?_⟩
  change (⟨n + m, ⟦ginfC h⟧⟩ : VectC X) = ⟨n + m, ⟦sumC (ginfC f) (ginfC g)⟧⟩
  congr 2
  exact ContinuousMap.ext hP

end Whitney

end StableAdams.ConnectiveComplexKTheory.KGeom
