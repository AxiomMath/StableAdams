module

public import StableAdams.AlgebraicTopology.Completion.Product.Pairing
public import StableAdams.Algebra.Homology.ModuleCat.FieldDuality
public import Mathlib.Algebra.Field.ULift
public import Mathlib.Algebra.Field.ZMod
public import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
public import Mathlib.AlgebraicTopology.SimplicialSet.Homology.Basic
public import Mathlib.AlgebraicTopology.SimplicialSet.KanComplex
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import Mathlib.GroupTheory.Nilpotent
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.AffineResolution.HomologyDetection
import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonadHomotopy
import StableAdams.AlgebraicTopology.Completion.AffineResolution.Levels
import StableAdams.AlgebraicTopology.HomotopyLimit.Tot.LiftingProperty
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.SingularFunctorModels
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bousfield–Kan completion of mod-`p` homology equivalences (`bk-completion-mod-p-equivalences`)

For a prime `p` and a pointed map `f : (X, x₀) → (Y, f x₀)` of simplicial sets inducing
isomorphisms on simplicial homology with `𝔽_p` coefficients in every degree, the Bousfield–Kan
completion `f^_p : X^_p → Y^_p` is a weak equivalence. No `p`-goodness of `X` or `Y` is assumed.

* `kanComplex_pw_succ`: every affine iterate `A_R^{n+1} X` of a pointed simplicial set is Kan;
* `isWeakEquivalence_pwMap_succ_of_homology`: every iterate `A_R^{n+1} f` is a weak equivalence
  (one-stage affine homology detection for `n = 0`, then induction through
  `affine-monad-preserves-kan-equivalences`, `AffineMonadHomotopy.isWeakEquivalence_map_of_kan`,
  using the Kan property of every affine iterate);
* `tot_resolutionMap_isWeakEquivalence_of_homology`: the generic statement for any commutative
  ring `R`, through `reedy-totalization-homotopy-invariance` and Reedy fibrancy of the affine
  resolution;
* `isIso_homologyMap_iff_bijective_Hmap`: Mathlib's homology map of a chain map of `k`-modules is
  an isomorphism iff the concrete `ker/im` homology map of `StableAdams.ArithmeticFractureSquare.FieldDuality` is bijective;
* `isIso_homologyMap_of_cohomology`: field-coefficient duality — a cohomology isomorphism in every
  degree (cochains `Hom_k(C_*(X; k), k)`) gives the homology isomorphisms;
* `bk_completion_mod_p_equivalences`: the package for the fixed model
  `StableAdams.ArithmeticFractureSquare.Totalization.completionFunctor p` on `SSet.{u}` (`R = ULift (ZMod p)`), for both
  the homology and the cohomology hypothesis, and for topological inputs through `TopCat.toSSet`;
* `bk_completion_mod_p_equivalences₀`: the same for the literal `ZMod p` model
  `completionFunctor₀ p` on `SSet.{0}`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory CartesianMonoidalCategory
  HomotopicalAlgebra

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKModP

/-! ### Concrete versus Mathlib homology -/

section Bridge

open StableAdams.ArithmeticFractureSquare.FieldDuality

variable {k : Type u} [Field k]

lemma down_next (n : ℕ) : (ComplexShape.down ℕ).next n = n - 1 := by
  cases n <;> simp

lemma comap_range_eq (S : ShortComplex (ModuleCat.{u} k)) :
    Submodule.comap (LinearMap.ker S.g.hom).subtype (LinearMap.range S.f.hom) =
      LinearMap.range S.moduleCatToCycles := by
  ext ⟨x, hx⟩
  simp only [Submodule.mem_comap, Submodule.subtype_apply, LinearMap.mem_range]
  constructor
  · rintro ⟨y, rfl⟩
    exact ⟨y, rfl⟩
  · rintro ⟨y, hy⟩
    exact ⟨y, congrArg Subtype.val hy⟩

/-- **Mathlib's homology map versus the concrete one.** -/
theorem isIso_homologyMap_iff_bijective_Hmap {C D : ChainComplex (ModuleCat.{u} k) ℕ}
    (f : C ⟶ D) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap f n) ↔ Function.Bijective (Hmap f n) := by
  rw [← quasiIsoAt_iff_isIso_homologyMap,
    quasiIsoAt_iff' f (n + 1) n (n - 1) (by simp) (down_next n)]
  let S₁ := C.sc' (n + 1) n (n - 1)
  let S₂ := D.sc' (n + 1) n (n - 1)
  let φ : S₁ ⟶ S₂ :=
    (HomologicalComplex.shortComplexFunctor' (ModuleCat.{u} k) (ComplexShape.down ℕ)
      (n + 1) n (n - 1)).map f
  let h₁ := S₁.moduleCatLeftHomologyData
  let h₂ := S₂.moduleCatLeftHomologyData
  let e₁ : H C n ≃ₗ[k] (LinearMap.ker S₁.g.hom ⧸ LinearMap.range S₁.moduleCatToCycles) :=
    Submodule.quotEquivOfEq _ _ (comap_range_eq S₁)
  let e₂ : H D n ≃ₗ[k] (LinearMap.ker S₂.g.hom ⧸ LinearMap.range S₂.moduleCatToCycles) :=
    Submodule.quotEquivOfEq _ _ (comap_range_eq S₂)
  let L := e₂.toLinearMap ∘ₗ Hmap f n ∘ₗ e₁.symm.toLinearMap
  let γ : ShortComplex.LeftHomologyMapData φ h₁ h₂ :=
    { φK := ModuleCat.ofHom (Zmap f n)
      φH := ModuleCat.ofHom L
      commi := by ext; rfl
      commf' := by
        ext x
        exact Subtype.ext (comm_apply f (n + 1) n x).symm
      commπ := by ext; rfl }
  rw [γ.quasiIso_iff]
  change IsIso (ModuleCat.ofHom L) ↔ _
  rw [ConcreteCategory.isIso_iff_bijective]
  change Function.Bijective (e₂ ∘ Hmap f n ∘ e₁.symm) ↔ _
  rw [Function.Bijective.of_comp_iff' e₂.bijective, Function.Bijective.of_comp_iff _
    e₁.symm.bijective]

/-- **Field coefficient duality, Mathlib form**: a chain map of `k`-vector-space complexes
inducing isomorphisms on the dual cohomology `Hⁿ(Hom_k(-, k))` in every degree induces
isomorphisms on homology in every degree. -/
theorem isIso_homologyMap_of_cohomology {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D)
    (h : ∀ n, Function.Bijective (Hdualmap f n)) (n : ℕ) :
    IsIso (HomologicalComplex.homologyMap f n) :=
  (isIso_homologyMap_iff_bijective_Hmap f n).2 (bijective_Hmap_of_bijective_Hdualmap f n (h n))

end Bridge

/-! ### The affine levels and the completion -/

open SSet StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.MonadResolution StableAdams.ArithmeticFractureSquare.Affine
  StableAdams.ArithmeticFractureSquare.BKCoefficient

section Generic

variable (R : Type u) [CommRing R]

/-- **Every affine iterate is Kan.** For a pointed simplicial set `(X, x₀)`, `A_R^{n+1} X` is a
Kan complex: translation by the iterated unit basepoint identifies it with the underlying
simplicial set of a simplicial `R`-module. -/
theorem kanComplex_pw_succ {X : SSet.{u}} (x₀ : X _⦋0⦌) (n : ℕ) :
    KanComplex (pw (simplicialMonad R) (n + 1) X) :=
  StableAdams.GammaSpaceHomotopyTheory.Models.kanComplex_of_iso
    (StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree.transl R (pw (simplicialMonad R) n X)
      (ptIter R x₀ n)).symm

/-- **Every iterate `A_R^{n+1} f` of an `R`-homology equivalence is a weak equivalence between
Kan complexes** (the route of `proof-bk-completion-mod-p-equivalences`). The case `n = 0` is
one-stage affine homology detection. Inductively, `A_R^{n+1} f` is a weak equivalence between the
Kan complexes `A_R^{n+1} X`, `A_R^{n+1} Y`, so `affine-monad-preserves-kan-equivalences`
(`AffineMonadHomotopy.isWeakEquivalence_map_of_kan`) makes `A_R^{n+2} f` a weak equivalence, and
`A_R^{n+2} X`, `A_R^{n+2} Y` are Kan as affine iterates. -/
theorem isWeakEquivalence_pwMap_succ_of_homology {X Y : SSet.{u}} (f : X ⟶ Y) (x₀ : X _⦋0⦌)
    (hH : ∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of R R) n)) (n : ℕ) :
    KanComplex (pw (simplicialMonad R) (n + 1) X) ∧
      KanComplex (pw (simplicialMonad R) (n + 1) Y) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pwMap (simplicialMonad R) (n + 1) f) := by
  induction n with
  | zero => exact StableAdams.ArithmeticFractureSquare.SimplicialModel.affine_free_module_homology_detection R f x₀ _ rfl hH
  | succ n ih =>
    obtain ⟨hX, hY, hw⟩ := ih
    exact ⟨kanComplex_pw_succ R x₀ (n + 1), kanComplex_pw_succ R (f.app _ x₀) (n + 1),
      StableAdams.ArithmeticFractureSquare.AffineMonadHomotopy.isWeakEquivalence_map_of_kan (R := R)
        (pwMap (simplicialMonad R) (n + 1) f) hw⟩

/-- **Generic form**: for any commutative ring `R` and a pointed map `f` inducing isomorphisms on
`R`-homology in every degree, `Tot` of the map of affine resolutions is a weak equivalence. -/
theorem tot_resolutionMap_isWeakEquivalence_of_homology {X Y : SSet.{u}} (f : X ⟶ Y)
    (x₀ : X _⦋0⦌) (hH : ∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of R R) n)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (Tot.map (resolutionMap (simplicialMonad R) f)) :=
  tot_weakEquivalence_of_reedy _
    (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma R X x₀).2.1
    (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma R Y
      (f.app _ x₀)).2.1
    (fun n => (isWeakEquivalence_pwMap_succ_of_homology R f x₀ hH n.len).2.2)

end Generic

/-- Cohomology over a field `k` in every degree (cochains `Hom_k(C_*(X; k), k)`) gives the
homology isomorphisms over `k` for a map of simplicial sets. -/
theorem isIso_homologyMap_of_cohomology_sSet {k : Type u} [Field k] {X Y : SSet.{u}} (f : X ⟶ Y)
    (h : ∀ n, Function.Bijective
      (FieldDuality.Hdualmap (SSet.chainComplexMap f (ModuleCat.of k k)) n)) (n : ℕ) :
    IsIso (SSet.homologyMap f (ModuleCat.of k k) n) :=
  isIso_homologyMap_of_cohomology _ h n

/-! ### The fixed model `completionFunctor p` on `SSet.{u}` -/

section Fixed

variable (p : ℕ) [Fact p.Prime]

/-- **`f^_p` is a weak equivalence for an `𝔽_p`-homology equivalence `f`** (fixed model
`completionFunctor p`, `𝔽_p = ULift (ZMod p)`). -/
theorem completion_map_isWeakEquivalence_of_homology {X Y : SSet.{u}} (f : X ⟶ Y)
    (x₀ : X _⦋0⦌)
    (hH : ∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of (Fp.{u} p) (Fp.{u} p)) n)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor p).map f) :=
  tot_resolutionMap_isWeakEquivalence_of_homology (Fp.{u} p) f x₀ hH

/-- The cohomology form. -/
theorem completion_map_isWeakEquivalence_of_cohomology {X Y : SSet.{u}} (f : X ⟶ Y)
    (x₀ : X _⦋0⦌)
    (hC : ∀ n : ℕ, Function.Bijective
      (FieldDuality.Hdualmap (SSet.chainComplexMap f (ModuleCat.of (Fp.{u} p) (Fp.{u} p))) n)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor p).map f) :=
  completion_map_isWeakEquivalence_of_homology p f x₀ (isIso_homologyMap_of_cohomology_sSet f hC)

/-- The topological form, through the singular simplicial sets. -/
theorem completionTop_map_isWeakEquivalence_of_homology {X Y : TopCat.{u}} (f : X ⟶ Y) (x₀ : X)
    (hH : ∀ n : ℕ, IsIso (SSet.homologyMap (TopCat.toSSet.map f)
      (ModuleCat.of (Fp.{u} p) (Fp.{u} p)) n)) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionTopFunctor p).map f) :=
  completion_map_isWeakEquivalence_of_homology p (TopCat.toSSet.map f)
    (TopCat.toSSetObj₀Equiv.symm x₀) hH

/-- **`bk-completion-mod-p-equivalences`** for the fixed model `completionFunctor p` on
`SSet.{u}`. Let `f : (X, x₀) → (Y, f x₀)` be a pointed map of simplicial sets inducing
isomorphisms on homology with `𝔽_p` coefficients in every degree. Then every `A_{𝔽_p}^{n+1} f` is a
weak equivalence of Kan complexes and `f^_p : X^_p → Y^_p` is a weak equivalence; no `p`-goodness
is assumed. The same holds under an `𝔽_p`-cohomology isomorphism in every degree, and for a pointed
continuous map of topological spaces through `TopCat.toSSet`. -/
theorem bk_completion_mod_p_equivalences :
    (∀ {X Y : SSet.{u}} (f : X ⟶ Y) (_x₀ : X _⦋0⦌),
      (∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of (Fp.{u} p) (Fp.{u} p)) n)) →
      (∀ n : ℕ, KanComplex (pw (Ap.{u} p) (n + 1) X) ∧ KanComplex (pw (Ap.{u} p) (n + 1) Y) ∧
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pwMap (Ap.{u} p) (n + 1) f)) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor p).map f)) ∧
    (∀ {X Y : SSet.{u}} (f : X ⟶ Y) (_x₀ : X _⦋0⦌),
      (∀ n : ℕ, Function.Bijective (FieldDuality.Hdualmap
        (SSet.chainComplexMap f (ModuleCat.of (Fp.{u} p) (Fp.{u} p))) n)) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor p).map f)) ∧
    (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (_x₀ : X),
      (∀ n : ℕ, IsIso (SSet.homologyMap (TopCat.toSSet.map f)
        (ModuleCat.of (Fp.{u} p) (Fp.{u} p)) n)) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionTopFunctor p).map f)) ∧
    (∀ {X Y : TopCat.{u}} (f : X ⟶ Y) (_x₀ : X),
      (∀ n : ℕ, Function.Bijective (FieldDuality.Hdualmap
        (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of (Fp.{u} p) (Fp.{u} p))) n)) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionTopFunctor p).map f)) :=
  ⟨fun f x₀ hH => ⟨isWeakEquivalence_pwMap_succ_of_homology (Fp.{u} p) f x₀ hH,
      completion_map_isWeakEquivalence_of_homology p f x₀ hH⟩,
    fun f x₀ hC => completion_map_isWeakEquivalence_of_cohomology p f x₀ hC,
    fun f x₀ hH => completionTop_map_isWeakEquivalence_of_homology p f x₀ hH,
    fun f x₀ hC => completion_map_isWeakEquivalence_of_cohomology p (TopCat.toSSet.map f)
      (TopCat.toSSetObj₀Equiv.symm x₀) hC⟩

end Fixed

/-! ### The literal `ZMod p` model `completionFunctor₀ p` on `SSet.{0}` -/

section Literal

variable (p : ℕ) [Fact p.Prime]

/-- **`bk-completion-mod-p-equivalences`** for the literal model `completionFunctor₀ p`
(`R = ZMod p`, `SSet.{0}`): the same four clauses. -/
theorem bk_completion_mod_p_equivalences₀ :
    (∀ {X Y : SSet.{0}} (f : X ⟶ Y) (_x₀ : X _⦋0⦌),
      (∀ n : ℕ, IsIso (SSet.homologyMap f (ModuleCat.of (ZMod p) (ZMod p)) n)) →
      (∀ n : ℕ, KanComplex (pw (simplicialMonad (ZMod p)) (n + 1) X) ∧
        KanComplex (pw (simplicialMonad (ZMod p)) (n + 1) Y) ∧
        StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pwMap (simplicialMonad (ZMod p)) (n + 1) f)) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor₀ p).map f)) ∧
    (∀ {X Y : SSet.{0}} (f : X ⟶ Y) (_x₀ : X _⦋0⦌),
      (∀ n : ℕ, Function.Bijective (FieldDuality.Hdualmap
        (SSet.chainComplexMap f (ModuleCat.of (ZMod p) (ZMod p))) n)) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor₀ p).map f)) ∧
    (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (_x₀ : X),
      (∀ n : ℕ, IsIso (SSet.homologyMap (TopCat.toSSet.map f)
        (ModuleCat.of (ZMod p) (ZMod p)) n)) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor₀ p).map (TopCat.toSSet.map f))) ∧
    (∀ {X Y : TopCat.{0}} (f : X ⟶ Y) (_x₀ : X),
      (∀ n : ℕ, Function.Bijective (FieldDuality.Hdualmap
        (SSet.chainComplexMap (TopCat.toSSet.map f) (ModuleCat.of (ZMod p) (ZMod p))) n)) →
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence ((completionFunctor₀ p).map (TopCat.toSSet.map f))) :=
  ⟨fun f x₀ hH => ⟨isWeakEquivalence_pwMap_succ_of_homology (ZMod p) f x₀ hH,
      tot_resolutionMap_isWeakEquivalence_of_homology (ZMod p) f x₀ hH⟩,
    fun f x₀ hC => tot_resolutionMap_isWeakEquivalence_of_homology (ZMod p) f x₀
      (isIso_homologyMap_of_cohomology_sSet f hC),
    fun f x₀ hH => tot_resolutionMap_isWeakEquivalence_of_homology (ZMod p) (TopCat.toSSet.map f)
      (TopCat.toSSetObj₀Equiv.symm x₀) hH,
    fun f x₀ hC => tot_resolutionMap_isWeakEquivalence_of_homology (ZMod p) (TopCat.toSSet.map f)
      (TopCat.toSSetObj₀Equiv.symm x₀) (isIso_homologyMap_of_cohomology_sSet _ hC)⟩

end Literal

end StableAdams.ArithmeticFractureSquare.BKModP
