module

public import StableAdams.AlgebraicTopology.AdamsConjecture.TeichmullerCharacter.Basic
public import Mathlib.GroupTheory.SemidirectProduct
public import Mathlib.Order.CompletePartialOrder
import Mathlib.Tactic.ReduceModChar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Normalizer groups `N_i(F) = GL₁(F)^{×i} ⋊ Σ_i` and Adams operations

The group `N_i(F)` is modeled as
the semidirect product `(Fin i → Fˣ) ⋊ Perm (Fin i)`, with `Perm (Fin i)` permuting the factors.
It acts on `GL₁(F)^{×i} = Fin i → Fˣ` by `(t, σ) • y = t · (σ • y)`; this is the reduction of the
action on `𝒮^i`.
-/

namespace StableAdams.ArithmeticFractureSquare

universe u v w

section General

variable (n : ℕ) (A : Type u) [CommGroup A]

/-- `Σ_n` acting on `A^n` by permuting coordinates: `(σ • t) k = t (σ⁻¹ k)`. -/
def permAction : Equiv.Perm (Fin n) →* MulAut (Fin n → A) where
  toFun σ :=
    { toFun := fun t => t ∘ σ.symm
      invFun := fun t => t ∘ σ
      left_inv := fun t => by ext; simp
      right_inv := fun t => by ext; simp
      map_mul' := fun _ _ => rfl }
  map_one' := by ext; rfl
  map_mul' _ _ := by ext; rfl

@[simp] theorem permAction_apply (σ : Equiv.Perm (Fin n)) (t : Fin n → A) (k : Fin n) :
    permAction n A σ t k = t (σ.symm k) := rfl

/-- The normalizer group `N_n(A) = A^n ⋊ Σ_n`; for a field `F`, `N_n(F) = N_n(Fˣ)`. -/
abbrev Normalizer : Type u := (Fin n → A) ⋊[permAction n A] Equiv.Perm (Fin n)

variable {n A}

/-- The canonical action of `N_n(A)` on `A^n`: `(t, σ) • y = t · (σ • y)`. -/
instance : MulAction (Normalizer n A) (Fin n → A) where
  smul x y := x.left * permAction n A x.right y
  one_smul y := by
    change (1 : Fin n → A) * permAction n A 1 y = y
    simp
  mul_smul x x' y := by
    change (x * x').left * permAction n A (x * x').right y =
      x.left * permAction n A x.right (x'.left * permAction n A x'.right y)
    simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, map_mul,
      MulAut.mul_apply]
    rw [mul_assoc]

theorem normalizer_smul_def (x : Normalizer n A) (y : Fin n → A) :
    x • y = x.left * permAction n A x.right y := rfl

variable {B : Type v} [CommGroup B] {C : Type w} [CommGroup C]

/-- The map `N_n(A) → N_n(B)` induced by a homomorphism `f : A → B`. -/
def normalizerMap (f : A →* B) : Normalizer n A →* Normalizer n B :=
  SemidirectProduct.map (MonoidHom.compLeft f (Fin n)) (MonoidHom.id _) fun _ => by
    ext; rfl

@[simp] theorem normalizerMap_left (f : A →* B) (x : Normalizer n A) :
    (normalizerMap f x).left = f ∘ x.left := rfl

@[simp] theorem normalizerMap_right (f : A →* B) (x : Normalizer n A) :
    (normalizerMap f x).right = x.right := rfl

/-! ### Topology

`N_n(A)` carries the topology induced from `A^n × Σ_n` (with `Σ_n` discrete), i.e. the product
topology on the underlying set of the semidirect product. -/

section Topology

variable [TopologicalSpace A] [TopologicalSpace B]

instance : TopologicalSpace (Equiv.Perm (Fin n)) := ⊥
instance : DiscreteTopology (Equiv.Perm (Fin n)) := ⟨rfl⟩

/-- The product topology on `N_n(A)`. -/
abbrev normalizerTopology : TopologicalSpace (Normalizer n A) :=
  TopologicalSpace.induced (fun x => (x.left, x.right)) inferInstance

theorem continuous_normalizerMap (f : A →* B) (hf : Continuous f) :
    @Continuous _ _ normalizerTopology normalizerTopology (normalizerMap (n := n) f) := by
  let _ := (normalizerTopology : TopologicalSpace (Normalizer n A))
  let _ := (normalizerTopology : TopologicalSpace (Normalizer n B))
  refine continuous_induced_rng.mpr ?_
  have h0 : Continuous fun x : Normalizer n A => (x.left, x.right) := continuous_induced_dom
  refine Continuous.prodMk ?_ (continuous_snd.comp h0)
  exact continuous_pi fun k => hf.comp ((continuous_apply k).comp (continuous_fst.comp h0))

end Topology

end General

/-! ### The three Adams operations and the Teichmüller zigzag -/

variable {q : ℕ} [Fact q.Prime]

/-- `ψ^q` on `GL₁(\overline{𝔽}_q)`: the Frobenius `Fr^q`. -/
noncomputable def adamsFqbar (q : ℕ) [Fact q.Prime] : (Fqbar q)ˣ →* (Fqbar q)ˣ :=
  Units.map (frobenius (Fqbar q) q).toMonoidHom

/-- `ψ^q` on `GL₁^{top}(ℂ)`: the `q`-power map. -/
def adamsTop (q : ℕ) : ℂˣ →* ℂˣ := powMonoidHom q

namespace ComplexEmbedding

variable (E : ComplexEmbedding q)

/-- `ψ^q` on `GL₁(ℂ)` (discrete): the Galois symmetry `ψ`. -/
def adamsDisc : ℂˣ →* ℂˣ := Units.map E.ψ.toMonoidHom

@[simp] theorem adamsFqbar_apply (a : (Fqbar q)ˣ) : adamsFqbar q a = a ^ q := by
  ext; simp [adamsFqbar, frobenius_def]

/-- `teichmuller-frobenius-compatibility`, discrete side: `ψ ∘ ι = ι ∘ Fr^q` on units. -/
theorem adamsDisc_comp_teich : E.adamsDisc.comp E.teich = E.teich.comp (adamsFqbar q) := by
  ext a
  simp only [MonoidHom.coe_comp, Function.comp_apply, adamsFqbar_apply]
  exact (E.ψ_teich a).1

end ComplexEmbedding

end StableAdams.ArithmeticFractureSquare
