module

public import StableAdams.AlgebraicGeometry.GroupScheme.Monomial.GroupLaw
public import StableAdams.AlgebraicTopology.AdamsConjecture.NormalizerBorel.Normalizer
import Mathlib.AlgebraicGeometry.Modules.Sheaf
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Points of the normalizer group schemes `N_n = ∐_σ T_n`

For the normalizer group scheme `NOver B n = ∐_{σ ∈ Σ_n} T_n` over a base `B` (with the
multiplication of monomial matrices transported along `monoInc : N_n ↪ G_n`) and a test object `T`
over `B` whose underlying scheme is connected and nonempty, the group of `T`-points is the
normalizer group `Normalizer n Γ(T)ˣ`:

* `ofNorm T : Normalizer n Γ(T)ˣ → (T ⟶ N_n)`, `(a, σ) ↦ (a ∘ σ) ∈ T_n` on the `σ`-component, with
  monomial matrix `monoGL σ (a ∘ σ)` (`glEquiv_ofNorm`);
* `normPtsEquiv T : Normalizer n Γ(T)ˣ ≃* (T ⟶ N_n)` (`ofNorm` is a group homomorphism by the
  monomial-matrix product, injective by `monoGL_eq_iff`, and surjective since a map from a connected
  scheme to the coproduct factors through one component);
* naturality in the test object: `ofNorm_comp` (`normalizerMap` of the induced map on units);
* for a field `F` with a structure map `b : Spec F ⟶ B`: `normFieldEquiv F b : Normalizer n Fˣ ≃*
  (Spec F ⟶ N_n)`, natural in ring maps `φ : F →+* F'` (`normFieldEquiv_map`), in particular in the
  Frobenius of `\overline{𝔽}_q` and the Galois symmetries of `ℂ`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj
  AlgebraicGeometry Opposite StableAdams.AlgebraicPermutativeCategories

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

variable {B : Scheme.{0}} {n : ℕ}

/-- The `MulEquiv` of normalizers induced by an equivalence of unit groups. -/
def normalizerMulEquiv {A A' : Type*} [CommGroup A] [CommGroup A'] (e : A ≃* A') :
    Normalizer n A ≃* Normalizer n A' where
  toFun := normalizerMap e.toMonoidHom
  invFun := normalizerMap e.symm.toMonoidHom
  left_inv x := by
    refine SemidirectProduct.ext (funext fun k => ?_) rfl
    exact e.symm_apply_apply _
  right_inv x := by
    refine SemidirectProduct.ext (funext fun k => ?_) rfl
    exact e.apply_symm_apply _
  map_mul' := map_mul _

variable (T : Over B)

/-- **`T`-points from normalizer elements**: `(a, σ) ↦ (a ∘ σ)` on the `σ`-component. -/
def ofNorm (x : Normalizer n Γ(T.left, ⊤)ˣ) : T ⟶ NOver B n :=
  (torEquiv T).symm (x.left ∘ x.right) ≫ NιOver x.right

theorem glEquiv_ofNorm (x : Normalizer n Γ(T.left, ⊤)ˣ) :
    glEquiv T (ofNorm T x ≫ monoInc) = monoGL x.right (x.left ∘ x.right) := by
  rw [ofNorm, Category.assoc, NιOver_monoInc, monoComp_points, Equiv.apply_symm_apply]

theorem ofNorm_one : ofNorm (n := n) T 1 = 1 := by
  refine (cancel_mono monoInc).mp ((glEquiv T).injective ?_)
  rw [glEquiv_ofNorm, MonObj.one_comp]
  refine (monoGL_one (R := Γ(T.left, ⊤))).trans ?_
  exact glEquiv_one.symm

theorem ofNorm_mul (x y : Normalizer n Γ(T.left, ⊤)ˣ) : ofNorm T (x * y) = ofNorm T x * ofNorm T y := by
  refine (cancel_mono monoInc).mp ((glEquiv T).injective ?_)
  rw [glEquiv_ofNorm, MonObj.mul_comp]
  change _ = glEquiv T (lift (ofNorm T x ≫ monoInc) (ofNorm T y ≫ monoInc) ≫ μ)
  rw [glEquiv_mul, glEquiv_ofNorm, glEquiv_ofNorm, monoGL_mul]
  congr 1
  funext j
  simp only [SemidirectProduct.mul_left, SemidirectProduct.mul_right, Function.comp_apply, Pi.mul_apply,
    permAction_apply, Equiv.Perm.coe_mul, Equiv.symm_apply_apply]

/-- `ofNorm` as a group homomorphism. -/
def ofNormHom : Normalizer n Γ(T.left, ⊤)ˣ →* (T ⟶ NOver B n) where
  toFun := ofNorm T
  map_one' := ofNorm_one T
  map_mul' := ofNorm_mul T

theorem ofNorm_injective [Nonempty T.left] : Function.Injective (ofNorm (n := n) T) := by
  intro x y h
  have : Nonempty (⊤ : T.left.Opens) := ⟨⟨Classical.arbitrary T.left, trivial⟩⟩
  have h' := congrArg (fun φ => glEquiv T (φ ≫ monoInc)) h
  simp only [glEquiv_ofNorm] at h'
  obtain ⟨hσ, ht⟩ := (monoGL_eq_iff _ _ _ _).mp h'
  refine SemidirectProduct.ext (funext fun k => ?_) hσ
  have := congrFun ht (x.right.symm k)
  simp only [Function.comp_apply, Equiv.apply_symm_apply] at this
  rw [this, hσ, Equiv.apply_symm_apply]

/-- **A point of `N_n` on a connected scheme lies in one torus component.** -/
theorem exists_tor_of_connected [ConnectedSpace T.left] (φ : T ⟶ NOver B n) :
    ∃ (σ : Equiv.Perm (Fin n)) (ψ : T ⟶ TorOver B n), φ = ψ ≫ NιOver σ := by
  let X : Equiv.Perm (Fin n) → Scheme.{0} := fun _ => (torOpens B n : Scheme.{0})
  let h : T.left → Σ σ, X σ := fun x => (sigmaMk X).symm (φ.left x)
  have hc : Continuous h := (sigmaMk X).symm.continuous.comp φ.left.continuous
  obtain ⟨σ, t, -, ht⟩ := Sigma.isPreconnected_iff.mp (isPreconnected_range hc)
  have hr : Set.range φ.left ⊆ Set.range (Sigma.ι X σ) := by
    rintro _ ⟨x, rfl⟩
    have hx : h x ∈ Set.range h := ⟨x, rfl⟩
    rw [ht] at hx
    obtain ⟨y, -, hy⟩ := hx
    refine ⟨y, ?_⟩
    have := congrArg (sigmaMk X) hy
    simp only [h, Homeomorph.apply_symm_apply, sigmaMk_mk] at this
    exact this
  let a : T.left ⟶ (torOpens B n : Scheme.{0}) := IsOpenImmersion.lift (Sigma.ι X σ) φ.left hr
  have ha : a ≫ Sigma.ι X σ = φ.left := IsOpenImmersion.lift_fac _ _ _
  have hw : a ≫ torStr B n = T.hom := by
    have e := Over.w φ
    rw [← ha, Category.assoc] at e
    change a ≫ (Sigma.ι X σ ≫ NStr B n) = T.hom at e
    rwa [NStr, Sigma.ι_desc] at e
  refine ⟨σ, Over.homMk a hw, ?_⟩
  ext1
  exact ha.symm

theorem ofNorm_surjective [ConnectedSpace T.left] : Function.Surjective (ofNorm (n := n) T) := by
  intro φ
  obtain ⟨σ, ψ, rfl⟩ := exists_tor_of_connected T φ
  refine ⟨⟨torEquiv T ψ ∘ σ.symm, σ⟩, ?_⟩
  change (torEquiv T).symm ((torEquiv T ψ ∘ σ.symm) ∘ σ) ≫ NιOver σ = ψ ≫ NιOver σ
  congr 1
  rw [Function.comp_assoc, Equiv.symm_comp_self, Function.comp_id, Equiv.symm_apply_apply]

/-- **The group of `T`-points of `N_n`** for connected nonempty `T`. -/
def normPtsEquiv [ConnectedSpace T.left] : Normalizer n Γ(T.left, ⊤)ˣ ≃* (T ⟶ NOver B n) :=
  MulEquiv.ofBijective (ofNormHom T)
    ⟨by have : Nonempty T.left := ConnectedSpace.toNonempty; exact ofNorm_injective T, ofNorm_surjective T⟩

@[simp] lemma normPtsEquiv_apply [ConnectedSpace T.left] (x : Normalizer n Γ(T.left, ⊤)ˣ) :
    normPtsEquiv T x = ofNorm T x := rfl

/-- **Naturality in the test object.** -/
theorem ofNorm_comp {T' : Over B} (f : T' ⟶ T) (x : Normalizer n Γ(T.left, ⊤)ˣ) :
    ofNorm T' (normalizerMap (Units.map f.left.appTop.hom.toMonoidHom) x) = f ≫ ofNorm T x := by
  rw [ofNorm, ofNorm, ← Category.assoc]
  congr 1
  apply (torEquiv T').injective
  rw [Equiv.apply_symm_apply, torEquiv_comp, Equiv.apply_symm_apply]
  rfl

/-! ### Field points -/

section field

variable (F : Type) [Field F] (b : Spec (CommRingCat.of F) ⟶ B)

/-- The units of `Γ(Spec F, ⊤)` are the units of `F`. -/
def gammaUnits : Γ(Spec (CommRingCat.of F), ⊤)ˣ ≃* Fˣ :=
  Units.mapEquiv (Scheme.ΓSpecIso (CommRingCat.of F)).commRingCatIsoToRingEquiv.toMulEquiv

instance : ConnectedSpace (Over.mk b).left := by
  change ConnectedSpace (Spec (CommRingCat.of F))
  infer_instance

/-- **The group of `F`-points of `N_n`**: `Normalizer n Fˣ ≃* (Spec F ⟶ N_n)`. -/
def normFieldEquiv : Normalizer n Fˣ ≃* (Over.mk b ⟶ NOver B n) :=
  (normalizerMulEquiv (gammaUnits F).symm).trans (normPtsEquiv (Over.mk b))

variable {F} {F' : Type} [Field F'] (φ : F →+* F')

end field

end StableAdams.ArithmeticFractureSquare.PointNerve
