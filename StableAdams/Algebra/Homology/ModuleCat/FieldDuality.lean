module

public import Mathlib.Algebra.Homology.HomologicalComplex
public import Mathlib.Algebra.Category.ModuleCat.Basic
public import Mathlib.LinearAlgebra.Isomorphisms
public import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Field coefficient duality

For a nonnegative chain complex `C` of vector spaces over a field `k`, restriction of cocycles of
`Hom_k(C, k)` to cycles induces `Hⁿ(Hom_k(C, k)) ≃ Hom_k(Hₙ(C), k)`, naturally in chain maps.
Consequently a chain map inducing isomorphisms on this cohomology in a degree induces a homology
isomorphism in that degree. Homology is the concrete `ker d / im d`.
-/

open CategoryTheory

universe u

namespace StableAdams.ArithmeticFractureSquare.FieldDuality

variable {k : Type u} [Field k]

/-- `Hom_k(V, k)`, as a type carrying only its group and module structures. -/
def Cochain (V : Type u) [AddCommGroup V] [Module k V] : Type u := V →ₗ[k] k

variable {V W : Type u} [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]

instance : AddCommGroup (Cochain (k := k) V) := inferInstanceAs (AddCommGroup (V →ₗ[k] k))
instance : Module k (Cochain (k := k) V) := inferInstanceAs (Module k (V →ₗ[k] k))

/-- View a cochain as a linear functional. -/
def Cochain.toLin : Cochain (k := k) V ≃ₗ[k] (V →ₗ[k] k) := LinearEquiv.refl k _

/-- Precomposition `Hom(W, k) → Hom(V, k)` along `f : V → W`. -/
def pull (f : V →ₗ[k] W) : Cochain (k := k) W →ₗ[k] Cochain (k := k) V where
  toFun φ := Cochain.toLin.symm (Cochain.toLin φ ∘ₗ f)
  map_add' _ _ := LinearMap.add_comp _ _ _
  map_smul' _ _ := LinearMap.smul_comp _ _ _

@[simp] theorem pull_apply (f : V →ₗ[k] W) (φ : Cochain (k := k) W) (v : V) :
    Cochain.toLin (pull f φ) v = Cochain.toLin φ (f v) := rfl

/-- `p / (p ∩ q)` for submodules `q, p`. -/
abbrev SubQuot {R M : Type*} [Ring R] [AddCommGroup M] [Module R M] (p q : Submodule R M) :
    Type _ :=
  ↥p ⧸ Submodule.comap p.subtype q

variable (C : ChainComplex (ModuleCat.{u} k) ℕ)

/-- `dₙ : Cₙ → Cₙ₋₁` (zero for `n = 0`). -/
abbrev dOut (n : ℕ) : C.X n →ₗ[k] C.X (n - 1) := (C.d n (n - 1)).hom

/-- `dₙ₊₁ : Cₙ₊₁ → Cₙ`. -/
abbrev dIn (n : ℕ) : C.X (n + 1) →ₗ[k] C.X n := (C.d (n + 1) n).hom

/-- Cycles `Zₙ`. -/
abbrev Z (n : ℕ) : Submodule k (C.X n) := LinearMap.ker (dOut C n)

/-- Boundaries `Bₙ`. -/
abbrev B (n : ℕ) : Submodule k (C.X n) := LinearMap.range (dIn C n)

theorem dOut_dIn (n : ℕ) (x : C.X (n + 1)) : dOut C n (dIn C n x) = 0 := by
  have h := congrArg (fun φ => ModuleCat.Hom.hom φ x) (C.d_comp_d (n + 1) n (n - 1))
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply, ModuleCat.hom_zero,
    LinearMap.zero_apply] at h
  exact h

/-- `dₙ₊₁ x` as a cycle. -/
def dInZ (n : ℕ) (x : C.X (n + 1)) : Z C n := ⟨dIn C n x, LinearMap.mem_ker.mpr (dOut_dIn C n x)⟩

/-- Concrete homology `Hₙ = Zₙ / Bₙ`. -/
abbrev H (n : ℕ) := SubQuot (Z C n) (B C n)

/-- Cocycles of `Hom_k(C, k)` in degree `n`. -/
abbrev coc (n : ℕ) : Submodule k (Cochain (k := k) (C.X n)) := LinearMap.ker (pull (dIn C n))

/-- Coboundaries of `Hom_k(C, k)` in degree `n`. -/
abbrev cob (n : ℕ) : Submodule k (Cochain (k := k) (C.X n)) := LinearMap.range (pull (dOut C n))

/-- `Hⁿ(Hom_k(C, k))`. -/
abbrev Hdual (n : ℕ) := SubQuot (coc C n) (cob C n)

theorem coc_apply {n : ℕ} (φ : coc C n) (x : C.X (n + 1)) : Cochain.toLin φ.1 (dIn C n x) = 0 :=
  congrArg (fun ψ => Cochain.toLin ψ x) φ.2

/-- Restriction of a cocycle to cycles, as a functional on homology. -/
def restrict (n : ℕ) : coc C n →ₗ[k] Module.Dual k (H C n) where
  toFun φ := Submodule.liftQ _ (Cochain.toLin φ.1 ∘ₗ (Z C n).subtype) (by
    rintro ⟨_, hz⟩ ⟨y, rfl⟩
    exact coc_apply C φ y)
  map_add' φ ψ := by ext; rfl
  map_smul' c φ := by ext; rfl

theorem restrict_mk (n : ℕ) (φ : coc C n) (z : Z C n) :
    restrict C n φ (Submodule.Quotient.mk z) = Cochain.toLin φ.1 z := rfl

theorem restrict_surjective (n : ℕ) : Function.Surjective (restrict C n) := by
  intro χ
  obtain ⟨φ, hφ⟩ := LinearMap.exists_extend (χ ∘ₗ ((B C n).comap (Z C n).subtype).mkQ)
  refine ⟨⟨Cochain.toLin.symm φ, ?_⟩, ?_⟩
  · refine LinearMap.ext fun x => ?_
    have : φ (dIn C n x) = (χ ∘ₗ ((B C n).comap (Z C n).subtype).mkQ) (dInZ C n x) :=
      congrArg (fun f => f (dInZ C n x)) hφ
    change φ (dIn C n x) = 0
    rw [this, LinearMap.comp_apply, Submodule.mkQ_apply,
      (Submodule.Quotient.mk_eq_zero ((B C n).comap (Z C n).subtype)).mpr
        (show ((dInZ C n x : Z C n) : C.X n) ∈ B C n from ⟨x, rfl⟩), map_zero]
  · ext z
    exact congrArg (fun f => f z) hφ

theorem ker_restrict (n : ℕ) :
    LinearMap.ker (restrict C n) = (cob C n).comap (coc C n).subtype := by
  ext ⟨φ, hφ⟩
  simp only [LinearMap.mem_ker, Submodule.mem_comap, Submodule.coe_subtype]
  constructor
  · intro h
    have hker : LinearMap.ker (dOut C n) ≤ LinearMap.ker (Cochain.toLin φ) := fun z hz => by
      have := congrArg (fun f => f (Submodule.Quotient.mk ⟨z, hz⟩)) h
      simpa [restrict_mk] using this
    let ψ₀ : LinearMap.range (dOut C n) →ₗ[k] k :=
      ((LinearMap.ker (dOut C n)).liftQ (Cochain.toLin φ) hker) ∘ₗ
        (dOut C n).quotKerEquivRange.symm.toLinearMap
    obtain ⟨ψ, hψ⟩ := LinearMap.exists_extend ψ₀
    refine ⟨Cochain.toLin.symm ψ, ?_⟩
    apply Cochain.toLin.injective
    ext x
    rw [pull_apply]
    have := congrArg (fun f => f ⟨dOut C n x, x, rfl⟩) hψ
    simp only [LinearMap.coe_comp, Function.comp_apply, Submodule.coe_subtype] at this
    change ψ (dOut C n x) = _
    rw [this]
    simp only [ψ₀, LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply]
    rw [show (dOut C n).quotKerEquivRange.symm ⟨dOut C n x, x, rfl⟩ =
      Submodule.Quotient.mk x from (dOut C n).quotKerEquivRange.symm_apply_eq.mpr rfl]
    rfl
  · rintro ⟨ψ, rfl⟩
    ext ⟨z, hz⟩
    change restrict C n ⟨_, hφ⟩ (Submodule.Quotient.mk ⟨z, hz⟩) = 0
    rw [restrict_mk, pull_apply]
    change Cochain.toLin ψ (dOut C n z) = 0
    rw [show dOut C n z = 0 from hz, map_zero]

/-- `Hⁿ(Hom_k(C, k)) ≃ Hom_k(Hₙ(C), k)`, induced by restricting cocycles to cycles. -/
noncomputable def dualityEquiv (n : ℕ) : Hdual C n ≃ₗ[k] Module.Dual k (H C n) :=
  (Submodule.quotEquivOfEq _ _ (ker_restrict C n).symm).trans
    ((restrict C n).quotKerEquivOfSurjective (restrict_surjective C n))

theorem dualityEquiv_mk (n : ℕ) (φ : coc C n) (z : Z C n) :
    dualityEquiv C n (Submodule.Quotient.mk φ) (Submodule.Quotient.mk z) =
      Cochain.toLin φ.1 z := rfl

/-! ### Naturality and detection -/

variable {C} {D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D)

theorem comm_apply (i j : ℕ) (x : C.X i) :
    (D.d i j).hom ((f.f i).hom x) = (f.f j).hom ((C.d i j).hom x) := by
  have := congrArg (fun φ => ModuleCat.Hom.hom φ x) (f.comm i j)
  simp only [ModuleCat.hom_comp, LinearMap.coe_comp, Function.comp_apply] at this
  exact this

/-- The map on cycles. -/
def Zmap (n : ℕ) : Z C n →ₗ[k] Z D n :=
  ((f.f n).hom).restrict fun x hx => by
    simp only [LinearMap.mem_ker] at hx ⊢
    change (D.d n (n - 1)).hom ((f.f n).hom x) = 0
    rw [comm_apply]
    change (f.f (n - 1)).hom (dOut C n x) = 0
    rw [hx, map_zero]

/-- The induced map `Hₙ(C) → Hₙ(D)`. -/
def Hmap (n : ℕ) : H C n →ₗ[k] H D n :=
  Submodule.mapQ _ _ (Zmap f n) (by
    rintro ⟨_, hz⟩ ⟨y, rfl⟩
    exact ⟨(f.f (n + 1)).hom y, comm_apply f (n + 1) n y⟩)

/-- Pulling back cocycles along `f`. -/
def cocMap (n : ℕ) : coc D n →ₗ[k] coc C n :=
  (pull (f.f n).hom).restrict fun φ hφ => by
    apply Cochain.toLin.injective
    ext x
    have h1 := congrArg (fun ψ => Cochain.toLin ψ ((f.f (n + 1)).hom x)) hφ
    simp only [pull_apply, map_zero, LinearMap.zero_apply] at h1 ⊢
    rw [← comm_apply f (n + 1) n x]
    exact h1

/-- The induced map `Hⁿ(Hom_k(D, k)) → Hⁿ(Hom_k(C, k))`. -/
def Hdualmap (n : ℕ) : Hdual D n →ₗ[k] Hdual C n :=
  Submodule.mapQ _ _ (cocMap f n) (by
    rintro ⟨φ, hφ⟩ ⟨ψ, hψ⟩
    refine ⟨pull (f.f (n - 1)).hom ψ, ?_⟩
    apply Cochain.toLin.injective
    ext x
    have h2 := congrArg (fun g => Cochain.toLin g ((f.f n).hom x)) hψ
    simp only [pull_apply] at h2 ⊢
    change Cochain.toLin ψ ((f.f (n - 1)).hom ((C.d n (n - 1)).hom x)) = _
    rw [← comm_apply f n (n - 1) x]
    exact h2)

theorem dualityEquiv_natural (n : ℕ) :
    (dualityEquiv C n).toLinearMap ∘ₗ Hdualmap f n =
      (Hmap f n).dualMap ∘ₗ (dualityEquiv D n).toLinearMap := by
  ext φ z
  rfl

/-- `field-cohomology-detects-homology`: a chain map inducing an isomorphism on field-dual
cohomology in a degree induces a homology isomorphism in that degree. -/
theorem bijective_Hmap_of_bijective_Hdualmap (n : ℕ)
    (h : Function.Bijective (Hdualmap f n)) : Function.Bijective (Hmap f n) := by
  rw [← LinearMap.dualMap_bijective_iff]
  have hnat := dualityEquiv_natural f n
  have : (Hmap f n).dualMap = (dualityEquiv C n).toLinearMap ∘ₗ Hdualmap f n ∘ₗ
      (dualityEquiv D n).symm.toLinearMap := by
    rw [← LinearMap.comp_assoc, hnat, LinearMap.comp_assoc]
    ext; simp
  rw [this]
  exact (dualityEquiv C n).bijective.comp (h.comp (dualityEquiv D n).symm.bijective)

end StableAdams.ArithmeticFractureSquare.FieldDuality
