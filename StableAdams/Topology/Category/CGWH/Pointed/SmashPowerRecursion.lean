module

public import StableAdams.Topology.Category.CGWH.Pointed.SmashPower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Native smash-power recursion and the comparison of the two topological smash models

* `homeoOfIso` — an isomorphism of pointed CGWH spaces is a homeomorphism of carriers.
* `topSmashHomeo e f` — for pointed homeomorphisms `e : A ≃ₜ A'`, `f : B ≃ₜ B'` onto pointed CGWH
  spaces, the `StableAdams.GammaSpaceHomotopyTheory` smash `TopSmash a₀ b₀ = KSpace (A × B) / (A ∨ B)` (the target of
  `realizationSmashHomeo`) is homeomorphic to the native smash `A' ∧ B'`
  (`PtCGWH.smash`, the compact-test quotient `(A' ×ₖ B') / (A' ∨ B')`), by `[a, b] ↦ e a ∧ f b`.
* `powSnocIso X n : X^∧n ∧ X ≅ X^∧(n+1)` — the native smash power recursion, `powMk x ∧ y ↦
  powMk (Fin.snoc x y)`, built from the block concatenation `powAppend` and the one-factor class
  `powOne : X → X^∧1`.
-/

open CategoryTheory MonoidalCategory Topology StableAdams.ArithmeticFractureSquare.CompactTest

universe u

namespace StableAdams.SectionedFibrationClassification.RealizedSmashPower

open StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp

/-! ### Isomorphisms are homeomorphisms -/

/-- The homeomorphism underlying an isomorphism of pointed CGWH spaces. -/
def homeoOfIso {A B : PtCGWH.{u}} (e : A ≅ B) : A ≃ₜ B where
  toFun := e.hom
  invFun := e.inv
  left_inv a := by
    change (e.hom ≫ e.inv) a = a
    rw [e.hom_inv_id]
    rfl
  right_inv b := by
    change (e.inv ≫ e.hom) b = b
    rw [e.inv_hom_id]
    rfl
  continuous_toFun := continuous_hom e.hom
  continuous_invFun := continuous_hom e.inv

@[simp] lemma homeoOfIso_apply {A B : PtCGWH.{u}} (e : A ≅ B) (a : A) : homeoOfIso e a = e.hom a :=
  rfl

@[simp] lemma homeoOfIso_symm_apply {A B : PtCGWH.{u}} (e : A ≅ B) (b : B) :
    (homeoOfIso e).symm b = e.inv b := rfl

/-! ### Homeomorphisms of quotients -/

/-- A homeomorphism carrying one relation to another induces a homeomorphism of quotients. -/
def quotHomeo {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P'] {r : P → P → Prop}
    {r' : P' → P' → Prop} (E : P ≃ₜ P') (h : ∀ p q, r p q ↔ r' (E p) (E q)) :
    Quot r ≃ₜ Quot r' where
  toFun := Quot.lift (fun p => Quot.mk r' (E p)) fun p q hpq => Quot.sound ((h p q).1 hpq)
  invFun := Quot.lift (fun p' => Quot.mk r (E.symm p')) fun p q hpq =>
    Quot.sound ((h _ _).2 (by simpa using hpq))
  left_inv x := by
    induction x using Quot.ind
    simp
  right_inv x := by
    induction x using Quot.ind
    simp
  continuous_toFun := continuous_quot_lift _ (continuous_quot_mk.comp E.continuous)
  continuous_invFun := continuous_quot_lift _ (continuous_quot_mk.comp E.symm.continuous)

@[simp] lemma quotHomeo_mk {P P' : Type*} [TopologicalSpace P] [TopologicalSpace P']
    {r : P → P → Prop} {r' : P' → P' → Prop} (E : P ≃ₜ P') (h) (p : P) :
    quotHomeo (r := r) (r' := r') E h (Quot.mk r p) = Quot.mk r' (E p) := rfl

/-! ### `TopSmash` versus the native smash -/

section TopSmash

variable {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] {A' B' : PtCGWH.{u}}

/-- `KSpace (A × B) ≃ₜ A' ×ₖ B'` from homeomorphisms of the factors. -/
def kSpaceProdHomeo (e : A ≃ₜ A') (f : B ≃ₜ B') : StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B) ≃ₜ kProd.{u} A' B' :=
  (kifyHomeomorphKSpace (A × B)).symm.trans (kifyHomeomorph.{u} (e.prodCongr f))

lemma kSpaceProdHomeo_apply (e : A ≃ₜ A') (f : B ≃ₜ B') (p : StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B)) :
    kSpaceProdHomeo e f p =
      WithGeneratedByTopology.equiv.symm (e (show A × B from p).1, f (show A × B from p).2) := rfl

/-- **The two topological smash models agree**: `TopSmash a₀ b₀ ≃ₜ A' ∧ B'` along pointed
homeomorphisms `e : A ≃ₜ A'`, `f : B ≃ₜ B'`, by `[a, b] ↦ e a ∧ f b`. -/
def topSmashHomeo {a₀ : A} {b₀ : B} (e : A ≃ₜ A') (f : B ≃ₜ B') (he : e a₀ = A'.pt)
    (hf : f b₀ = B'.pt) : StableAdams.GammaSpaceHomotopyTheory.TopSmash a₀ b₀ ≃ₜ smash A' B' :=
  quotHomeo (kSpaceProdHomeo e f) fun p q => by
    have ea : ∀ a, e a = A'.pt ↔ a = a₀ := fun a => by rw [← he, e.injective.eq_iff]
    have fb : ∀ b, f b = B'.pt ↔ b = b₀ := fun b => by rw [← hf, f.injective.eq_iff]
    change _ ↔ (_ ∨ _) ∧ (_ ∨ _)
    simp only [kSpaceProdHomeo_apply, Equiv.apply_symm_apply, ea, fb]
    rfl

lemma topSmashHomeo_mk {a₀ : A} {b₀ : B} (e : A ≃ₜ A') (f : B ≃ₜ B') (he : e a₀ = A'.pt)
    (hf : f b₀ = B'.pt) (p : StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B)) :
    topSmashHomeo e f he hf (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk p) =
      sm (e (show A × B from p).1) (f (show A × B from p).2) := rfl

/-- The point `(a, b)` of `KSpace (A × B)`. -/
def kpair (a : A) (b : B) : StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B) := (a, b)

@[simp] lemma topSmashHomeo_kpair {a₀ : A} {b₀ : B} (e : A ≃ₜ A') (f : B ≃ₜ B') (he : e a₀ = A'.pt)
    (hf : f b₀ = B'.pt) (a : A) (b : B) :
    topSmashHomeo e f he hf (StableAdams.GammaSpaceHomotopyTheory.TopSmash.mk (kpair a b)) = sm (e a) (f b) := rfl

end TopSmash

/-! ### The native smash power recursion `X^∧n ∧ X ≅ X^∧(n+1)` -/

section Snoc

variable (X : PtCGWH.{u})

/-- The one-factor class `X → X^∧1`, `x ↦ powMk (fun _ => x)`. -/
def powOne : X ⟶ powObj X (Fin 1) :=
  homMk ⟨fun x => powMk (fun _ : Fin 1 => x),
    continuous_powMk.comp (continuous_symm_comp (Y := Fin 1 → X)
      (continuous_pi fun _ => continuous_id))⟩ (powMk_eq_pt ⟨0, rfl⟩)

@[simp] lemma powOne_apply (x : X) : powOne X x = powMk (fun _ : Fin 1 => x) := rfl

lemma sumElim_comp_finSumFinEquiv_symm {n : ℕ} (x : Fin n → X) (y : X) :
    (Sum.elim x (fun _ : Fin 1 => y) ∘ finSumFinEquiv.symm : Fin (n + 1) → X) = Fin.snoc x y := by
  funext i
  induction i using Fin.lastCases with
  | last =>
    have : (finSumFinEquiv.symm (Fin.last n) : Fin n ⊕ Fin 1) = Sum.inr 0 := by
      rw [Equiv.symm_apply_eq]; rfl
    simp [this]
  | cast j =>
    have : (finSumFinEquiv.symm (Fin.castSucc j) : Fin n ⊕ Fin 1) = Sum.inl j := by
      rw [Equiv.symm_apply_eq]; rfl
    simp [this]

/-- `X^∧n ∧ X → X^∧(n+1)`. -/
def powSnoc (n : ℕ) : smash (powObj X (Fin n)) X ⟶ powObj X (Fin (n + 1)) :=
  tensorHom' (𝟙 _) (powOne X) ≫ powAppend X (Fin n) (Fin 1) ≫ powReindex X finSumFinEquiv

lemma powSnoc_mk {n : ℕ} (x : Fin n → X) (y : X) :
    powSnoc X n (sm (powMk x) y) = powMk (Fin.snoc x y) := by
  change powReindex X finSumFinEquiv (powAppend X (Fin n) (Fin 1)
    (sm (powMk x) (powMk (fun _ : Fin 1 => y)))) = _
  rw [powAppend_mk, powReindex_mk, sumElim_comp_finSumFinEquiv_symm]

lemma continuous_init_kify (n : ℕ) :
    Continuous fun z : kify.{u} (Fin (n + 1) → X) =>
      powMk (X := X) (Fin.init (WithGeneratedByTopology.equiv z)) :=
  continuous_powMk.comp (continuous_symm_comp (Y := Fin n → X)
    (continuous_pi fun j => (continuous_apply (A := fun _ : Fin (n + 1) => (X : Type u))
      (Fin.castSucc j)).comp (WithGeneratedByTopology.continuous_equiv (X := tests.{u}))))

lemma continuous_last_kify (n : ℕ) :
    Continuous fun z : kify.{u} (Fin (n + 1) → X) =>
      (WithGeneratedByTopology.equiv z : Fin (n + 1) → X) (Fin.last n) :=
  (continuous_apply (A := fun _ : Fin (n + 1) => (X : Type u)) (Fin.last n)).comp
    (WithGeneratedByTopology.continuous_equiv (X := tests.{u}))

/-- `X^∧(n+1) → X^∧n ∧ X`, `powMk x ↦ powMk (init x) ∧ x (last n)`. -/
def powUnsnoc (n : ℕ) : powObj X (Fin (n + 1)) ⟶ smash (powObj X (Fin n)) X :=
  powLift (fun x => sm (powMk (Fin.init x)) (x (Fin.last n)))
    ((smashMk (powObj X (Fin n)) X).continuous.comp
      (kProdLift.{u} ⟨_, continuous_init_kify X n⟩ ⟨_, continuous_last_kify X n⟩).continuous)
    (by
      rintro x ⟨i, hi⟩
      induction i using Fin.lastCases with
      | last => exact mk_eq_pt_of (Or.inr hi)
      | cast j => exact mk_eq_pt_of (Or.inl (powMk_eq_pt ⟨j, hi⟩)))

@[simp] lemma powUnsnoc_mk {n : ℕ} (x : Fin (n + 1) → X) :
    powUnsnoc X n (powMk x) = sm (powMk (Fin.init x)) (x (Fin.last n)) :=
  powLift_mk _ _ _ _

/-- **`X^∧n ∧ X ≅ X^∧(n+1)`**. -/
def powSnocIso (n : ℕ) : smash (powObj X (Fin n)) X ≅ powObj X (Fin (n + 1)) where
  hom := powSnoc X n
  inv := powUnsnoc X n
  hom_inv_id := hom_ext2 fun a y => by
    induction a using pow_ind with
    | hpt =>
      rw [mk_pt_left]
      exact (map_pt' (powSnoc X n ≫ powUnsnoc X n)).trans rfl
    | hmk x =>
      change powUnsnoc X n (powSnoc X n (sm (powMk x) y)) = sm (powMk x) y
      rw [powSnoc_mk, powUnsnoc_mk, Fin.init_snoc, Fin.snoc_last]
  inv_hom_id := pow_hom_ext fun x => by
    change powSnoc X n (powUnsnoc X n (powMk x)) = powMk x
    rw [powUnsnoc_mk, powSnoc_mk, Fin.snoc_init_self]

lemma powSnocIso_hom_mk {n : ℕ} (x : Fin n → X) (y : X) :
    (powSnocIso X n).hom (sm (powMk x) y) = powMk (Fin.snoc x y) := powSnoc_mk X x y

end Snoc

end StableAdams.SectionedFibrationClassification.RealizedSmashPower
