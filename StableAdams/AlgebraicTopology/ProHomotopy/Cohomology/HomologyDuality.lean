module

public import StableAdams.AlgebraicTopology.ProHomotopy.RealizationLemma.BoundedProCohomology
import Mathlib.Algebra.Module.StablyFree.Basic
import Mathlib.LinearAlgebra.Matrix.FiniteDimensional
import Mathlib.RingTheory.Coalgebra.IsFrobenius
import Mathlib.RingTheory.HopfAlgebra.Basic
import Mathlib.RingTheory.TotallySplit
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# From classwise pro-cohomology conditions to uniform pro-homology conditions

`ConstCoh.ProCohSurj`/`ProCohInj` are classwise conditions on cohomology (each class extends, or
dies, after a refinement depending on the class). The derived-limit theorem needs *uniform*
conditions on homology. Over a field and for finite-dimensional homology, field duality
(`StableAdams.ArithmeticFractureSquare.FieldDuality.dualityEquiv`, natural) converts the former into the latter, choosing
one refinement for a finite basis of the relevant dual space.

* `HH k X n`, `HHmap k f n`: homology of the chain complex `C_*(X; k)` (the dual of `ConstCoh.H`);
* `HProKerZero k α n`, `HProCokerZero k α n`: uniform pro-vanishing of the kernel and cokernel of
  `H_n(α)`;
* **`hProKerZero_of_proCohSurj`**: `ProCohSurj k α n` and finite-dimensional `H_n(F j)` give
  `HProKerZero k α n`.
-/

noncomputable section

universe u v₁ u₁

open CategoryTheory Opposite Simplicial AlgebraicGeometry

namespace StableAdams.EtaleHomotopyType

namespace HolimTot

open StableAdams.ArithmeticFractureSquare.FieldDuality ConstCoh

variable (k : Type u) [Field k]

/-- Homology of `C_*(X; k)`. -/
abbrev HH (X : SSet.{u}) (n : ℕ) : Type u := StableAdams.ArithmeticFractureSquare.FieldDuality.H (X.chainComplex (ModuleCat.of k k)) n

/-- The induced map on homology. -/
abbrev HHmap {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) : HH k X n →ₗ[k] HH k Y n :=
  StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap (SSet.chainComplexMap f (ModuleCat.of k k)) n

variable {k}

lemma fdHmap_comp {C D E : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D) (g : D ⟶ E) (n : ℕ) :
    StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap (f ≫ g) n =
      StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap g n ∘ₗ StableAdams.ArithmeticFractureSquare.FieldDuality.Hmap f n :=
  LinearMap.ext fun x => by
    obtain ⟨z, rfl⟩ := Submodule.Quotient.mk_surjective _ x
    rfl

lemma HHmap_comp_apply {X Y Z : SSet.{u}} (f : X ⟶ Y) (g : Y ⟶ Z) (n : ℕ) (c : HH k X n) :
    HHmap k (f ≫ g) n c = HHmap k g n (HHmap k f n c) := by
  rw [HHmap, SSet.chainComplexMap, Functor.map_comp, fdHmap_comp]
  rfl

/-- The duality isomorphism `Hⁿ(X; k) ≃ Hom(H_n(X; k), k)`. -/
abbrev dualE (X : SSet.{u}) (n : ℕ) : ConstCoh.H k X n ≃ₗ[k] Module.Dual k (HH k X n) :=
  dualityEquiv (X.chainComplex (ModuleCat.of k k)) n

lemma dualE_natural {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) (d : ConstCoh.H k Y n) (c : HH k X n) :
    dualE X n (ConstCoh.Hmap k f n d) c = dualE Y n d (HHmap k f n c) := by
  have := congrArg (fun φ => φ d c) (dualityEquiv_natural (SSet.chainComplexMap f (ModuleCat.of k k)) n)
  exact this

variable {J : Type u₁} [Category.{v₁} J]

/-- **Uniform pro-vanishing of the kernel of `H_n(α)`.** -/
def HProKerZero {F G : J ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ) : Prop :=
  ∀ j : J, ∃ (j' : J) (f : j' ⟶ j), ∀ c : HH k (F.obj j') n,
    HHmap k (α.app j') n c = 0 → HHmap k (F.map f) n c = 0

/-- **Uniform pro-vanishing of the cokernel of `H_n(α)`.** -/
def HProCokerZero {F G : J ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ) : Prop :=
  ∀ j : J, ∃ (j' : J) (f : j' ⟶ j), ∀ d : HH k (G.obj j') n,
    ∃ c : HH k (F.obj j) n, HHmap k (α.app j) n c = HHmap k (G.map f) n d

variable [Quiver.IsThin J] [IsCofiltered J] {F G : J ⥤ SSet.{u}} (α : F ⟶ G) (n : ℕ)

omit [Quiver.IsThin J] [IsCofiltered J] in
lemma HHmap_naturality {j j' : J} (g : j' ⟶ j) (c : HH k (F.obj j') n) :
    HHmap k (α.app j) n (HHmap k (F.map g) n c) = HHmap k (G.map g) n (HHmap k (α.app j') n c) := by
  rw [← HHmap_comp_apply, ← HHmap_comp_apply, α.naturality]

omit [Quiver.IsThin J] in
/-- A common refinement of finitely many refinements of `j`. -/
lemma exists_common {ι : Type*} [Fintype ι] (j : J) (j' : ι → J) :
    ∃ (j'' : J) (_ : j'' ⟶ j), ∀ i, Nonempty (j'' ⟶ j' i) := by
  classical
  obtain ⟨S, hS⟩ := IsCofiltered.inf_objs_exists (insert j (Finset.univ.image j'))
  exact ⟨S, (hS (Finset.mem_insert_self _ _)).some, fun i =>
    hS (Finset.mem_insert_of_mem (Finset.mem_image_of_mem _ (Finset.mem_univ i)))⟩

/-- **Classwise cohomological surjectivity gives uniform pro-vanishing of the homology kernel.** -/
theorem hProKerZero_of_proCohSurj (hfin : ∀ j, FiniteDimensional k (HH k (F.obj j) n))
    (h : ProCohSurj k α n) : HProKerZero (k := k) α n := by
  intro j
  let b := Module.finBasis k (Module.Dual k (HH k (F.obj j) n))
  have hc := fun i => h j ((dualE (F.obj j) n).symm (b i))
  choose j' f d hd using hc
  obtain ⟨j'', f'', hj''⟩ := exists_common j j'
  refine ⟨j'', f'', fun c hc0 => ?_⟩
  refine (Module.forall_dual_apply_eq_zero_iff k _).1 fun φ => ?_
  suffices hb : ∀ i, b i (HHmap k (F.map f'') n c) = 0 by
    have : φ = ∑ i, b.repr φ i • b i := (b.sum_repr φ).symm
    rw [this, LinearMap.sum_apply]
    exact Finset.sum_eq_zero fun i _ => by rw [LinearMap.smul_apply, hb i, smul_zero]
  intro i
  let g : j'' ⟶ j' i := (hj'' i).some
  have hf : f'' = g ≫ f i := Subsingleton.elim _ _
  rw [hf, Functor.map_comp, HHmap_comp_apply]
  have h1 := dualE_natural (F.map (f i)) n ((dualE (F.obj j) n).symm (b i)) (HHmap k (F.map g) n c)
  rw [LinearEquiv.apply_symm_apply] at h1
  rw [← h1, ← hd i, dualE_natural, HHmap_naturality, hc0, map_zero, map_zero]

end HolimTot

end StableAdams.EtaleHomotopyType
