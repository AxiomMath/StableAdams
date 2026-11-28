module

public import StableAdams.RingTheory.AdicCompletion.PadicCompletionMap
public import StableAdams.AlgebraicTopology.Completion.ModP.EilenbergMacLane.DerivedCompleteDegreeOne
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.AffineResolution.AffineMonadHomotopy
import StableAdams.AlgebraicTopology.Completion.Rational.KillingTower.ResolutionOfSurjection
import StableAdams.AlgebraicTopology.Completion.ModPHomologyEquivalence
import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.ArbitraryVertex
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `p`-adic completion of homotopy groups by the `𝔽_p`-completion

* `isWeakEquivalence_pwMap_succ_of_weq`, **`isWeakEquivalence_completion_map_of_weq`**: the
  completion `F_R = Tot ∘ C^•_{A_R}` sends weak equivalences between Kan complexes to weak
  equivalences (every affine iterate `A_R^{n+1} f` is a weak equivalence between Kan complexes,
  `AffineMonadHomotopy.isWeakEquivalence_map_of_kan`, and `Tot` is homotopy invariant on Reedy
  fibrant objects);
* `commGroupOf`: the commutative group structure on `π_{n+1}` given a commutativity proof;
* **`PCAt p X x n hX hC`**: the unit `X ⟶ X^∧_p` induces a `p`-adic completion map
  `π_{n+1}(X, x) ⊗ ℤ_p ≅ π_{n+1}(X^∧_p, unit x)` (`Zp.IsZpComp`);
* **`PCAt.of_weq`**: invariance under weak equivalences of Kan complexes;
* `PCAt.of_subsingleton`: the trivial case.
-/

open CategoryTheory Limits Opposite Simplicial

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.ModP

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKCompleteness
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Killing StableAdams.ArithmeticFractureSquare.AffineProducts StableAdams.ArithmeticFractureSquare.MonadResolution
  StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.BKCoefficient

/-! ### The completion preserves weak equivalences of Kan complexes -/

section Weq

variable (R : Type u) [CommRing R]

/-- Every affine iterate of a weak equivalence between Kan complexes is a weak equivalence between
Kan complexes. -/
theorem isWeakEquivalence_pwMap_succ_of_weq {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) (x₀ : X _⦋0⦌) (hf : SSetW.IsWeakEquivalence f) (n : ℕ) :
    KanComplex (pw (simplicialMonad R) (n + 1) X) ∧
      KanComplex (pw (simplicialMonad R) (n + 1) Y) ∧
      SSetW.IsWeakEquivalence (pwMap (simplicialMonad R) (n + 1) f) := by
  induction n with
  | zero =>
    exact ⟨StableAdams.ArithmeticFractureSquare.BKModP.kanComplex_pw_succ R x₀ 0,
      StableAdams.ArithmeticFractureSquare.BKModP.kanComplex_pw_succ R (f.app _ x₀) 0,
      StableAdams.ArithmeticFractureSquare.AffineMonadHomotopy.isWeakEquivalence_map_of_kan (R := R) f hf⟩
  | succ n ih =>
    obtain ⟨hX, hY, hw⟩ := ih
    exact ⟨StableAdams.ArithmeticFractureSquare.BKModP.kanComplex_pw_succ R x₀ (n + 1),
      StableAdams.ArithmeticFractureSquare.BKModP.kanComplex_pw_succ R (f.app _ x₀) (n + 1),
      StableAdams.ArithmeticFractureSquare.AffineMonadHomotopy.isWeakEquivalence_map_of_kan (R := R)
        (pwMap (simplicialMonad R) (n + 1) f) hw⟩

/-- **The completion preserves weak equivalences between Kan complexes.** -/
theorem isWeakEquivalence_completion_map_of_weq {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    (f : X ⟶ Y) (x₀ : X _⦋0⦌) (hf : SSetW.IsWeakEquivalence f) :
    SSetW.IsWeakEquivalence ((affineCompletion R).map f) :=
  tot_weakEquivalence_of_reedy _
    (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma R X x₀).2.1
    (StableAdams.ArithmeticFractureSquare.CosimplicialReedyFibrancy.Reedy.affine_resolution_reedy_fibrancy_gamma R Y
      (f.app _ x₀)).2.1
    (fun n => (isWeakEquivalence_pwMap_succ_of_weq R f x₀ hf n.len).2.2)

end Weq

/-! ### The predicate -/

/-- The commutative group structure on `π_{n+1}` from a commutativity proof. -/
abbrev commGroupOf (X : SSet.{u}) [KanComplex X] (x : X _⦋0⦌) (n : ℕ)
    (h : ∀ a b : KanCx.π X (n + 1) x, a * b = b * a) : CommGroup (KanCx.π X (n + 1) x) :=
  { (inferInstance : Group (KanCx.π X (n + 1) x)) with mul_comm := h }

variable (p : ℕ) [hp : Fact p.Prime]

/-- The completion unit, typed into `Cp p`. -/
abbrev unitC (X : SSet.{u}) : X ⟶ (Cp.{u} p).obj X := unitAff (Fp.{u} p) X

/-- The base vertex `unit x` of `X^∧_p`. -/
abbrev vC (X : SSet.{u}) (x : X _⦋0⦌) : ((Cp.{u} p).obj X) _⦋0⦌ := (unitC p X).app _ x

/-- The unit on `π_{n+1}`, as an additive map of the commutative groups. -/
def unitAdd (X : SSet.{u}) [KanComplex X] [KanComplex ((Cp.{u} p).obj X)] (x : X _⦋0⦌) (n : ℕ)
    (hX : ∀ a b : KanCx.π X (n + 1) x, a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x), a * b = b * a) :
    letI := commGroupOf X x n hX
    letI := commGroupOf ((Cp.{u} p).obj X) _ n hC
    Additive (KanCx.π X (n + 1) x) →+ Additive (KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x)) :=
  letI := commGroupOf X x n hX
  letI := commGroupOf ((Cp.{u} p).obj X) _ n hC
  AddMonoidHom.mk' (fun a => Additive.ofMul (KanCx.mapπ (unitC p X) rfl (Additive.toMul a)))
    fun _ _ => (KanCx.mapπHom (unitC p X) rfl).map_mul _ _

/-- **The unit induces `π_{n+1}(X, x) ⊗ ℤ_p ≅ π_{n+1}(X^∧_p, unit x)`.** -/
def PCAt (X : SSet.{u}) [KanComplex X] [KanComplex ((Cp.{u} p).obj X)] (x : X _⦋0⦌) (n : ℕ)
    (hX : ∀ a b : KanCx.π X (n + 1) x, a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x),
      a * b = b * a) : Prop :=
  letI := commGroupOf X x n hX
  letI := commGroupOf ((Cp.{u} p).obj X) _ n hC
  Zp.IsZpComp p (unitAdd p X x n hX hC)

/-- The trivial case. -/
lemma PCAt.of_subsingleton (X : SSet.{u}) [KanComplex X] [KanComplex ((Cp.{u} p).obj X)]
    (x : X _⦋0⦌) (n : ℕ) (hX : ∀ a b : KanCx.π X (n + 1) x, a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x),
      a * b = b * a) (h1 : Subsingleton (KanCx.π X (n + 1) x))
    (h2 : Subsingleton (KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x))) :
    PCAt p X x n hX hC := by
  let _ := commGroupOf X x n hX
  let _ := commGroupOf ((Cp.{u} p).obj X) _ n hC
  have : Subsingleton (Additive (KanCx.π X (n + 1) x)) := h1
  have : Subsingleton (Additive (KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x))) := h2
  exact Zp.isZpComp_of_subsingleton (p := p) (unitAdd p X x n hX hC)

omit hp in
lemma unitAff_naturality_app {X Y : SSet.{u}} (f : X ⟶ Y) (x : X _⦋0⦌) :
    ((Cp.{u} p).map f).app _ (vC p X x) = vC p Y (f.app _ x) :=
  completion_map_vertex (Fp.{u} p) f x

/-- **`PCAt` is invariant under weak equivalences of Kan complexes.** -/
theorem PCAt.of_weq {X Y : SSet.{u}} [KanComplex X] [KanComplex Y]
    [KanComplex ((Cp.{u} p).obj X)] [KanComplex ((Cp.{u} p).obj Y)]
    (f : X ⟶ Y) (hf : SSetW.IsWeakEquivalence f) (x : X _⦋0⦌) (n : ℕ)
    (hX : ∀ a b : KanCx.π X (n + 1) x, a * b = b * a)
    (hC : ∀ a b : KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x),
      a * b = b * a)
    (hY : ∀ a b : KanCx.π Y (n + 1) (f.app _ x), a * b = b * a)
    (hCY : ∀ a b : KanCx.π ((Cp.{u} p).obj Y) (n + 1) (vC p Y (f.app _ x)),
      a * b = b * a) :
    PCAt p X x n hX hC ↔ PCAt p Y (f.app _ x) n hY hCY := by
  let _ := commGroupOf X x n hX
  let _ := commGroupOf ((Cp.{u} p).obj X) _ n hC
  let _ := commGroupOf Y _ n hY
  let _ := commGroupOf ((Cp.{u} p).obj Y) _ n hCY
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) X)) :=
    ‹KanComplex ((Cp.{u} p).obj X)›
  let _ : KanComplex (Tot.obj (resolution (simplicialMonad (Fp.{u} p)) Y)) :=
    ‹KanComplex ((Cp.{u} p).obj Y)›
  have hb1 := bijective_mapπ_of_isWeakEquivalence f hf x n
  have hb2 := bijective_mapπ_of_eq _ _ (n + 1) (bijective_mapπ_of_isWeakEquivalence
    ((Cp.{u} p).map f) (isWeakEquivalence_completion_map_of_weq (Fp.{u} p) f x hf)
      (vC p X x) n) _ (unitAff_naturality_app p f x)
  let e1 : Additive (KanCx.π X (n + 1) x) ≃+ Additive (KanCx.π Y (n + 1) (f.app _ x)) :=
    { toFun := fun a => Additive.ofMul (KanCx.mapπ f rfl (Additive.toMul a))
      invFun := fun b => Additive.ofMul ((MulEquiv.ofBijective (KanCx.mapπHom f rfl) hb1).symm
        (Additive.toMul b))
      left_inv := fun a => (MulEquiv.ofBijective (KanCx.mapπHom f rfl) hb1).symm_apply_apply _
      right_inv := fun b => (MulEquiv.ofBijective (KanCx.mapπHom f rfl) hb1).apply_symm_apply _
      map_add' := fun _ _ => (KanCx.mapπHom f rfl).map_mul _ _ }
  let e2 : Additive (KanCx.π ((Cp.{u} p).obj X) (n + 1) (vC p X x)) ≃+
      Additive (KanCx.π ((Cp.{u} p).obj Y) (n + 1) (vC p Y (f.app _ x))) :=
    { toFun := fun a => Additive.ofMul (KanCx.mapπ _ (unitAff_naturality_app p f x)
        (Additive.toMul a))
      invFun := fun b => Additive.ofMul ((MulEquiv.ofBijective
        (KanCx.mapπHom _ (unitAff_naturality_app p f x)) hb2).symm (Additive.toMul b))
      left_inv := fun a => (MulEquiv.ofBijective
        (KanCx.mapπHom _ (unitAff_naturality_app p f x)) hb2).symm_apply_apply _
      right_inv := fun b => (MulEquiv.ofBijective
        (KanCx.mapπHom _ (unitAff_naturality_app p f x)) hb2).apply_symm_apply _
      map_add' := fun _ _ => (KanCx.mapπHom _ (unitAff_naturality_app p f x)).map_mul _ _ }
  have hsq : ∀ a : KanCx.π X (n + 1) x, KanCx.mapπ (unitC p Y) rfl (KanCx.mapπ f rfl a) =
      KanCx.mapπ ((Cp.{u} p).map f) (unitAff_naturality_app p f x)
        (KanCx.mapπ (unitC p X) rfl a) := fun a => by
    rw [KanCx.mapπ_comp, KanCx.mapπ_comp]
    exact StableAdams.ArithmeticFractureSquare.SimplicialModel.mapπ_congr (unitAff_naturality (Fp.{u} p) f) _ _ a
  constructor
  · intro h
    exact Zp.IsZpComp.congr h e1 e2 fun a => hsq (Additive.toMul a)
  · intro h
    refine Zp.IsZpComp.congr h e1.symm e2.symm fun b => ?_
    obtain ⟨a, rfl⟩ := e1.surjective b
    rw [AddEquiv.symm_apply_apply]
    apply e2.injective
    rw [AddEquiv.apply_symm_apply]
    exact (hsq (Additive.toMul a)).symm

end StableAdams.ArithmeticFractureSquare.ModP
