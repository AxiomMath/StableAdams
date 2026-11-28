module

public import StableAdams.AlgebraicTopology.Localization.SimplyConnected.HomotopyGroup
public import StableAdams.Topology.Homotopy.SerreFibration.ChangeOfBaseComparison
import Mathlib.Algebra.FiveLemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Exact-sequence algebra for `strict-localization-fiber-preservation`

Generic ingredients of `proof-strict-localization-fiber-preservation`.

* `IsLocalMul`: multiplicative form of `S`-locality of a commutative group (bijectivity of every
  power map `g ↦ g ^ s`, `s ∈ S`), equivalent to `LocalizationCalculus.IsLocal` of `Additive G`;
  it transfers along bijective homomorphisms.
* The homotopy sequence of a Serre fibration (`StableAdams.ArithmeticFractureSquare.Serre`) as `Function.MulExact`
  rows of monoid homomorphisms in degrees `≥ 1`.
* **Locality in the middle of an exact row** (`isLocalMul_fiber`): if `π_{k+2}` and `π_{k+3}` of
  total space and base are `S`-local, so is `π_{k+2}` of the fiber (the five lemma applied to the
  power maps; this is the record's "local by closure under extensions").
* **The tensored five lemma** (`bijective_tens_fiberMapOver`): for a commuting square of Serre
  fibrations, if `R ⊗ -` of the total-space and base maps is bijective on `π_{k+2}` and
  `π_{k+3}`, then `R ⊗ -` of the fiber map is bijective on `π_{k+2}` (exactness of `R ⊗ -`).
* **Descent for local groups** (`bijective_of_bijective_lTensor`, `surjective_of_surjective_lTensor`):
  an additive map between `S`-local groups is bijective (surjective) when its scalar extension
  is.
-/

open TensorProduct
open StableAdams.ArithmeticFractureSquare.Serre
open scoped Topology Topology.Homotopy

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber

/-! ### Multiplicative locality -/

section Local

variable (S : Submonoid ℤ)

/-- A commutative group is `S`-local when every power map `g ↦ g ^ s`, `s ∈ S`, is bijective. -/
def IsLocalMul (G : Type*) [CommGroup G] : Prop :=
  ∀ s ∈ S, Function.Bijective fun g : G => g ^ s

theorem isLocalMul_iff (G : Type*) [CommGroup G] :
    IsLocalMul S G ↔ LocalizationCalculus.IsLocal S (Additive G) := by
  constructor
  · intro h s hs
    exact (Additive.ofMul.bijective.comp (h s hs)).comp Additive.toMul.bijective
  · intro h s hs
    exact (Additive.toMul.bijective.comp (h s hs)).comp Additive.ofMul.bijective

variable {S}

/-- Locality transfers backwards along a bijective homomorphism. -/
theorem IsLocalMul.of_bijective {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H)
    (hφ : Function.Bijective φ) (hH : IsLocalMul S H) : IsLocalMul S G := by
  intro s hs
  have h : (⇑φ ∘ fun g : G => g ^ s) = (fun h : H => h ^ s) ∘ ⇑φ :=
    funext fun g => map_zpow φ g s
  refine (Function.Bijective.of_comp_iff' hφ _).1 ?_
  rw [h]
  exact (hH s hs).comp hφ

/-- **Locality in the middle of an exact row**: the five lemma applied to the power maps. -/
theorem isLocalMul_five {M₁ M₂ M₃ M₄ M₅ : Type*} [CommGroup M₁] [CommGroup M₂] [CommGroup M₃]
    [CommGroup M₄] [CommGroup M₅] (f₁ : M₁ →* M₂) (f₂ : M₂ →* M₃) (f₃ : M₃ →* M₄)
    (f₄ : M₄ →* M₅) (hf₁ : Function.MulExact f₁ f₂) (hf₂ : Function.MulExact f₂ f₃)
    (hf₃ : Function.MulExact f₃ f₄) (h₁ : IsLocalMul S M₁) (h₂ : IsLocalMul S M₂)
    (h₄ : IsLocalMul S M₄) (h₅ : IsLocalMul S M₅) : IsLocalMul S M₃ := by
  intro s hs
  exact MonoidHom.bijective_of_surjective_of_bijective_of_bijective_of_injective
    f₁ f₂ f₃ f₄ f₁ f₂ f₃ f₄ (zpowGroupHom s) (zpowGroupHom s) (zpowGroupHom s) (zpowGroupHom s)
    (zpowGroupHom s) (MonoidHom.ext fun x => map_zpow f₁ x s)
    (MonoidHom.ext fun x => map_zpow f₂ x s) (MonoidHom.ext fun x => map_zpow f₃ x s)
    (MonoidHom.ext fun x => map_zpow f₄ x s) hf₁ hf₂ hf₃ hf₁ hf₂ hf₃
    (h₁ s hs).2 (h₂ s hs) (h₄ s hs) (h₅ s hs).1

end Local

/-! ### Scalar extension of homomorphisms of commutative groups -/

section Tensor

variable (S : Submonoid ℤ)

/-- `R ⊗ φ` for a homomorphism `φ` of commutative groups, on the additive groups. -/
abbrev tens {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H) :=
  (MonoidHom.toAdditive φ).toIntLinearMap.lTensor (LocalizationCalculus.R S)

@[simp]
theorem tens_tmul {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H)
    (r : LocalizationCalculus.R S) (a : Additive G) :
    tens S φ (r ⊗ₜ a) = r ⊗ₜ Additive.ofMul (φ (Additive.toMul a)) := rfl

theorem tens_comp {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K] (ψ : H →* K)
    (φ : G →* H) : tens S (ψ.comp φ) = (tens S ψ).comp (tens S φ) := by
  rw [tens, tens, tens, ← LinearMap.lTensor_comp]
  rfl

theorem tens_square {A B C D : Type*} [CommGroup A] [CommGroup B] [CommGroup C] [CommGroup D]
    {g : C →* D} {i : A →* C} {i' : B →* D} {f : A →* B} (h : g.comp i = i'.comp f) :
    (tens S g).comp (tens S i) = (tens S i').comp (tens S f) := by
  rw [← tens_comp, ← tens_comp, h]

/-- `R ⊗ -` preserves exactness, for any (the unique) `ℤ`-module structure on `R`. -/
theorem exact_lTensor [inst : Module ℤ (LocalizationCalculus.R S)] {A B C : Type*}
    [AddCommGroup A] [AddCommGroup B] [AddCommGroup C] {f : A →ₗ[ℤ] B} {g : B →ₗ[ℤ] C}
    (h : Function.Exact f g) :
    Function.Exact (f.lTensor (LocalizationCalculus.R S)) (g.lTensor (LocalizationCalculus.R S)) := by
  obtain rfl : inst = (OreLocalization.instModuleOfIsScalarTower :
      Module ℤ (LocalizationCalculus.R S)) := Subsingleton.elim _ _
  exact LocalizationCalculus.tensor_exact S h

/-- `R ⊗ -` preserves exactness. -/
theorem exact_tens {G H K : Type*} [CommGroup G] [CommGroup H] [CommGroup K] {φ : G →* H}
    {ψ : H →* K} (h : Function.MulExact φ ψ) : Function.Exact (tens S φ) (tens S ψ) := by
  refine exact_lTensor S (f := (MonoidHom.toAdditive φ).toIntLinearMap)
    (g := (MonoidHom.toAdditive ψ).toIntLinearMap) fun y => ?_
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h (Additive.toMul y)).1 hy
    exact ⟨Additive.ofMul x, hx⟩
  · rintro ⟨x, hx⟩
    exact (h (Additive.toMul y)).2 ⟨Additive.toMul x, hx⟩

/-- `R ⊗ φ` is bijective when `φ` is. -/
theorem bijective_tens {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H)
    (hφ : Function.Bijective φ) : Function.Bijective (tens S φ) :=
  ((LinearEquiv.ofBijective (MonoidHom.toAdditive φ).toIntLinearMap
    ((Additive.ofMul.bijective.comp hφ).comp Additive.toMul.bijective)).lTensor
      (LocalizationCalculus.R S)).bijective

/-- `R ⊗ φ` is surjective when `φ` is. -/
theorem surjective_tens {G H : Type*} [CommGroup G] [CommGroup H] (φ : G →* H)
    (hφ : Function.Surjective φ) : Function.Surjective (tens S φ) :=
  LinearMap.lTensor_surjective _
    ((Additive.ofMul.surjective.comp hφ).comp Additive.toMul.surjective)

/-! ### Descent for local groups -/

section Descent

variable {S} {A B : Type*} [AddCommGroup A] [AddCommGroup B]

theorem mu_natural (hA : LocalizationCalculus.IsLocal S A) (hB : LocalizationCalculus.IsLocal S B)
    (φ : A →ₗ[ℤ] B) :
    letI := LocalizationCalculus.localModule hA
    letI := LocalizationCalculus.localModule hB
    ⇑φ ∘ ⇑(StrictLocalizationHomotopy.mu S (B := A)) =
      ⇑(StrictLocalizationHomotopy.mu S (B := B)) ∘ ⇑(φ.lTensor (LocalizationCalculus.R S)) := by
  let _ := LocalizationCalculus.localModule hA
  let _ := LocalizationCalculus.localModule hB
  funext x
  induction x using TensorProduct.induction_on with
  | zero => simp
  | tmul r a =>
    change φ (r • a) = r • φ a
    exact LocalizationCalculus.map_smul_of_addMonoidHom S φ.toAddMonoidHom r a
  | add x y hx hy =>
    simp only [Function.comp_apply, map_add] at hx hy ⊢
    rw [hx, hy]

/-- **Descent of bijectivity**: an additive map between `S`-local groups is bijective when its
scalar extension to `R = S⁻¹ℤ` is. -/
theorem bijective_of_bijective_lTensor (hA : LocalizationCalculus.IsLocal S A)
    (hB : LocalizationCalculus.IsLocal S B) (φ : A →ₗ[ℤ] B)
    (h : Function.Bijective (φ.lTensor (LocalizationCalculus.R S))) : Function.Bijective φ := by
  let _ := LocalizationCalculus.localModule hA
  let _ := LocalizationCalculus.localModule hB
  have key := mu_natural hA hB φ
  refine (Function.Bijective.of_comp_iff φ
    (StrictLocalizationHomotopy.bijective_mu S (B := A))).1 ?_
  rw [key]
  exact (StrictLocalizationHomotopy.bijective_mu S (B := B)).comp h

/-- **Descent of surjectivity** for additive maps between `S`-local groups. -/
theorem surjective_of_surjective_lTensor (hA : LocalizationCalculus.IsLocal S A)
    (hB : LocalizationCalculus.IsLocal S B) (φ : A →ₗ[ℤ] B)
    (h : Function.Surjective (φ.lTensor (LocalizationCalculus.R S))) : Function.Surjective φ := by
  let _ := LocalizationCalculus.localModule hA
  let _ := LocalizationCalculus.localModule hB
  have key := mu_natural hA hB φ
  refine Function.Surjective.of_comp (g := ⇑(StrictLocalizationHomotopy.mu S (B := A))) ?_
  rw [key]
  exact (StrictLocalizationHomotopy.bijective_mu S (B := B)).2.comp h

/-- Descent of bijectivity in the multiplicative form used for homotopy groups. -/
theorem bijective_of_bijective_tens {G H : Type*} [CommGroup G] [CommGroup H]
    (hG : IsLocalMul S G) (hH : IsLocalMul S H) (φ : G →* H)
    (h : Function.Bijective (tens S φ)) : Function.Bijective φ := by
  have := bijective_of_bijective_lTensor ((isLocalMul_iff S G).1 hG) ((isLocalMul_iff S H).1 hH)
    (MonoidHom.toAdditive φ).toIntLinearMap h
  exact (Additive.toMul.bijective.comp this).comp Additive.ofMul.bijective

theorem surjective_of_surjective_tens {G H : Type*} [CommGroup G] [CommGroup H]
    (hG : IsLocalMul S G) (hH : IsLocalMul S H) (φ : G →* H)
    (h : Function.Surjective (tens S φ)) : Function.Surjective φ := by
  have := surjective_of_surjective_lTensor ((isLocalMul_iff S G).1 hG)
    ((isLocalMul_iff S H).1 hH) (MonoidHom.toAdditive φ).toIntLinearMap h
  exact (Additive.toMul.surjective.comp this).comp Additive.ofMul.surjective

end Descent

end Tensor

/-! ### The homotopy sequence of a Serre fibration as exact rows -/

section Rows

variable {E B : Type*} [TopologicalSpace E] [TopologicalSpace B] {p : C(E, B)} {b : B}
  (e : fiber p b)

/-- `π_{n+1}(E, e) → π_{n+1}(B, b)`. -/
abbrev projHom (n : ℕ) : HomotopyGroup (Fin (n + 1)) E e.1 →* HomotopyGroup (Fin (n + 1)) B b :=
  StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom p (fiber_spec e)

/-- `π_{n+1}(F, e) → π_{n+1}(E, e)`. -/
abbrev inclHom (n : ℕ) :
    HomotopyGroup (Fin (n + 1)) (fiber p b) e →* HomotopyGroup (Fin (n + 1)) E e.1 :=
  StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (fiberIncl p b) (rfl : fiberIncl p b e = e.1)

/-- Exactness at `π_{m+2}(B, b)`. -/
theorem mulExact_proj_boundary (hp : IsSerreFibration p) (m : ℕ) :
    Function.MulExact (projHom e (m + 1)) (fibBoundaryHom hp e m) := by
  intro g
  have h := Set.ext_iff.1 (range_map_eq_fibBoundary_preimage hp e (m + 1)) g
  rw [fibBoundaryHom_apply, ← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one]
  exact h.symm

/-- Exactness at `π_{m+1}(F, e)`. -/
theorem mulExact_boundary_incl (hp : IsSerreFibration p) (m : ℕ) :
    Function.MulExact (fibBoundaryHom hp e m) (inclHom e m) := by
  intro c
  have h := Set.ext_iff.1 (range_fibBoundary_eq hp e (m + 1)) c
  change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map (fiberIncl p b) rfl c = 1 ↔ _
  rw [← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one]
  refine h.symm.trans ?_
  constructor
  · rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩
  · rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩

/-- Exactness at `π_{n+1}(E, e)`. -/
theorem mulExact_incl_proj (hp : IsSerreFibration p) (n : ℕ) : Function.MulExact (inclHom e n) (projHom e n) := by
  intro α
  have h := Set.ext_iff.1 (range_fiberIncl_eq hp e (n + 1)) α
  change StableAdams.CubicalRelativeHomotopy.HomotopyGroup.map p (fiber_spec e) α = 1 ↔ _
  rw [← StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mk_const_eq_one]
  exact h.symm

/-- **`π_{k+2}` of the fiber is `S`-local** when `π_{k+2}` and `π_{k+3}` of total space and base
are. -/
theorem isLocalMul_fiber (hp : IsSerreFibration p) (S : Submonoid ℤ) (k : ℕ)
    (hE3 : IsLocalMul S (HomotopyGroup (Fin (k + 3)) E e.1))
    (hB3 : IsLocalMul S (HomotopyGroup (Fin (k + 3)) B b))
    (hE2 : IsLocalMul S (HomotopyGroup (Fin (k + 2)) E e.1))
    (hB2 : IsLocalMul S (HomotopyGroup (Fin (k + 2)) B b)) :
    IsLocalMul S (HomotopyGroup (Fin (k + 2)) (fiber p b) e) :=
  isLocalMul_five (projHom e (k + 2)) (fibBoundaryHom hp e (k + 1)) (inclHom e (k + 1))
    (projHom e (k + 1)) (mulExact_proj_boundary e hp (k + 1)) (mulExact_boundary_incl e hp (k + 1))
    (mulExact_incl_proj e hp (k + 1)) hE3 hB3 hE2 hB2

end Rows

/-! ### The tensored five lemma for a square of Serre fibrations -/

section Square

variable (S : Submonoid ℤ) {E B E' B' : Type*} [TopologicalSpace E] [TopologicalSpace B]
  [TopologicalSpace E'] [TopologicalSpace B'] {p : C(E, B)} {p' : C(E', B')}

/-- **The tensored five lemma.** In a commuting square of Serre fibrations, if `R ⊗ -` of the
total-space map `a` and of the base map `c` is bijective on `π_{k+2}` and on `π_{k+3}`, then
`R ⊗ -` of the fiber map is bijective on `π_{k+2}`. -/
theorem bijective_tens_fiberMapOver (hp : IsSerreFibration p) (hp' : IsSerreFibration p')
    (a : C(E, E')) (c : C(B, B')) (hsq : p'.comp a = c.comp p) {b : B} (e : fiber p b) (k : ℕ)
    (hE3 : Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 3)) a
      (rfl : a e.1 = (fiberMapOver a c hsq b e).1))))
    (hB3 : Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 3)) c
      (rfl : c b = c b))))
    (hE2 : Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) a
      (rfl : a e.1 = (fiberMapOver a c hsq b e).1))))
    (hB2 : Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) c
      (rfl : c b = c b)))) :
    Function.Bijective (tens S (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
      (fiberMapOver a c hsq b) (rfl : fiberMapOver a c hsq b e = fiberMapOver a c hsq b e))) := by
  set e' := fiberMapOver a c hsq b e
  have hc₁ : (projHom e' (k + 2)).comp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 3)) a
      (rfl : a e.1 = e'.1)) =
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 3)) c (rfl : c b = c b)).comp
        (projHom e (k + 2)) :=
    MonoidHom.ext fun α => map_proj_over a c hsq e (k + 3) α
  have hc₂ := fibBoundaryHom_over a c hsq hp hp' e (k + 1)
  have hc₃ : (inclHom e' (k + 1)).comp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2))
      (fiberMapOver a c hsq b) (rfl : e' = e')) =
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) a (rfl : a e.1 = e'.1)).comp
        (inclHom e (k + 1)) :=
    MonoidHom.ext fun x => map_fiberIncl_over a c hsq e (k + 2) x
  have hc₄ : (projHom e' (k + 1)).comp (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) a
      (rfl : a e.1 = e'.1)) =
      (StableAdams.CubicalRelativeHomotopy.HomotopyGroup.mapHom (N := Fin (k + 2)) c (rfl : c b = c b)).comp
        (projHom e (k + 1)) :=
    MonoidHom.ext fun α => map_proj_over a c hsq e (k + 2) α
  exact LinearMap.bijective_of_surjective_of_bijective_of_bijective_of_injective
    (tens S (projHom e (k + 2))) (tens S (fibBoundaryHom hp e (k + 1)))
    (tens S (inclHom e (k + 1))) (tens S (projHom e (k + 1)))
    (tens S (projHom e' (k + 2))) (tens S (fibBoundaryHom hp' e' (k + 1)))
    (tens S (inclHom e' (k + 1))) (tens S (projHom e' (k + 1)))
    _ _ _ _ _
    (tens_square S hc₁) (tens_square S hc₂) (tens_square S hc₃) (tens_square S hc₄)
    (exact_tens S (mulExact_proj_boundary e hp (k + 1)))
    (exact_tens S (mulExact_boundary_incl e hp (k + 1)))
    (exact_tens S (mulExact_incl_proj e hp (k + 1)))
    (exact_tens S (mulExact_proj_boundary e' hp' (k + 1)))
    (exact_tens S (mulExact_boundary_incl e' hp' (k + 1)))
    (exact_tens S (mulExact_incl_proj e' hp' (k + 1)))
    hE3.2 hB3 hE2 hB2.1

end Square

end StableAdams.ArithmeticFractureSquare.StrictLocalizationFiber
