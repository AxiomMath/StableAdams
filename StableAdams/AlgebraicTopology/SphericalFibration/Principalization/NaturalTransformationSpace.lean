module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Basic
public import StableAdams.Topology.Category.CGWH.WeakHausdorff.CompactImage
public import StableAdams.Topology.Homotopy.Pointed.HomotopyEquiv
public import Mathlib.Tactic.Linter.Style
public import StableAdams.Topology.CWComplex.Classical.CompactlyGenerated
public import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
public import StableAdams.Topology.Compactness.CompactlyGenerated.KProductCoherence
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
public import StableAdams.Topology.Category.CGWH.MappingSpace.WeakHausdorff
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The space of natural transformations `Nat_k(F, E)` and the equivalence subspace `P`

* `NatSet Yf E ⊆ ∏_S Hom_C(F S, E S)`: the compatible families (the finite equalizer);
  **`NE Yf E = Nat_k(F, E)`**, its `k`-ification (a `k`-subspace of the CGWH product of the
  compact-test mapping objects).
* `restr S : Nat_k(F, E) → [F S, E S]ₖ` (coordinate restriction), `evE S : F S ×ₖ Nat_k(F, E) → E S`
  (evaluation), `bOf : Nat_k(F, E) → B`, `p ↦ p_{0}(*)` (**the moving selected point**): all continuous.
* `pr_eval`, `eval_ptF`: `p_S` lands in `E(S)_b` and preserves basepoints.
* **`PSet`, `PE`**: the transformations whose every component `F(S) → E(S)_b` is a pointed homotopy
  equivalence, `b = p_{0}(*)` the point selected by the transformation itself; `PE` is its
  `k`-subspace. No point `b` is fixed in advance and no openness of the condition is claimed.
* CGWH: `isWeakHausdorff_natSet`, `isWeakHausdorff_PE` (for weak Hausdorff values of `E`).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

variable {n : ℕ} (Yf : CWFactors.{u} n) (E : Rig n ⥤ TopCat.{u})

instance isGeneratedBy_Fobj (S : Rig n) : IsGeneratedBy tests.{u} (Fobj Yf S) :=
  isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _

instance (i : Fin n) : UCompactlyGeneratedSpace.{u} (Yf.Y i) :=
  StableAdams.ArithmeticFractureSquare.compactlyGeneratedSpace_of_cwComplex_univ

instance isGeneratedBy_Y (i : Fin n) : IsGeneratedBy tests.{u} (Yf.Y i) :=
  isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _

/-- Compact-test maps out of a `k`-space are continuous. -/
def toCM {A Z : Type u} [TopologicalSpace A] [IsGeneratedBy tests.{u} A] [TopologicalSpace Z]
    (f : Hom.{u} A Z) : C(A, Z) := homEquivContinuousMap f

@[simp] theorem toCM_apply {A Z : Type u} [TopologicalSpace A] [IsGeneratedBy tests.{u} A]
    [TopologicalSpace Z] (f : Hom.{u} A Z) (a : A) : toCM f a = f a := rfl

/-- The compatible families of compact-test maps `F S → E S`. -/
def NatSet : Set (∀ S : Rig n, Hom.{u} (Fobj Yf S) (E.obj S)) :=
  {p | ∀ ⦃S T : Rig n⦄ (f : S ⟶ T) (x : Fobj Yf S), E.map f (p S x) = p T (Fmap Yf f x)}

/-- **`Nat_k(F, E)`**: the `k`-ification of the space of natural transformations. -/
abbrev NE : Type u := kify.{u} (NatSet Yf E)

variable {Yf E}

/-- The underlying family of a point of `Nat_k(F, E)`. -/
def nat (q : NE Yf E) : NatSet Yf E := WithGeneratedByTopology.equiv q

theorem nat_natural (q : NE Yf E) {S T : Rig n} (f : S ⟶ T) (x : Fobj Yf S) :
    E.map f ((nat q).1 S x) = (nat q).1 T (Fmap Yf f x) := (nat q).2 f x

theorem continuous_nat_apply (S : Rig n) : Continuous fun q : NE Yf E => (nat q).1 S :=
  (continuous_apply S).comp (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)

variable (Yf E)

/-- **Coordinate restriction** `Nat_k(F, E) → [F S, E S]ₖ`. -/
def restr (S : Rig n) : C(NE Yf E, kHom.{u} (Fobj Yf S) (E.obj S)) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ fun q => (nat q).1 S,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (continuous_nat_apply S)⟩

/-- **Evaluation** `F S ×ₖ Nat_k(F, E) → E S`, `(x, p) ↦ p_S(x)`. -/
def evE (S : Rig n) : C(kProd.{u} (Fobj Yf S) (NE Yf E), E.obj S) := expEquiv.symm (restr Yf E S)

@[simp] theorem evE_apply (S : Rig n) (x : Fobj Yf S) (q : NE Yf E) :
    evE Yf E S (WithGeneratedByTopology.equiv.symm (x, q)) = (nat q).1 S x := rfl

/-- **The moving selected point** `p ↦ p_{0}(*) ∈ B`. -/
def bOf : C(NE Yf E, Bse E) :=
  ⟨fun q => (nat q).1 (zero n) (ptF Yf (zero n)),
    (continuous_hom_eval (ptF Yf (zero n))).comp (continuous_nat_apply (zero n))⟩

variable {Yf E}

theorem bOf_apply (q : NE Yf E) : bOf Yf E q = (nat q).1 (zero n) (ptF Yf (zero n)) := rfl

/-- The selected point of a family. -/
def bF (p : NatSet Yf E) : Bse E := p.1 (zero n) (ptF Yf (zero n))

theorem pr_eval (p : NatSet Yf E) (S : Rig n) (x : Fobj Yf S) : pr E S (p.1 S x) = bF p := by
  show (E.map (retr0 S)) (p.1 S x) = _
  rw [p.2 (retr0 S) x]
  exact congrArg _ (Subsingleton.elim _ _)

theorem eval_ptF (p : NatSet Yf E) (S : Rig n) : p.1 S (ptF Yf S) = sec E S (bF p) := by
  show _ = (E.map (incl0 S)) (p.1 (zero n) (ptF Yf (zero n)))
  rw [p.2 (incl0 S), Fmap_ptF]

/-- The component `F(S) → E(S)_b`, corestricted to the strict fibre over the selected point. -/
def compF (p : NatSet Yf E) (S : Rig n) : C(Fobj Yf S, Fib E S (bF p)) :=
  ⟨fun x => ⟨p.1 S x, pr_eval p S x⟩, (toCM (p.1 S)).continuous.subtype_mk _⟩

theorem compF_ptF (p : NatSet Yf E) (S : Rig n) : compF p S (ptF Yf S) = secF E S (bF p) :=
  Subtype.ext (eval_ptF p S)

variable (Yf E)

/-- **The homotopy-equivalence subspace** `P ⊆ Nat_k(F, E)`: every component `F(S) → E(S)_b` is a
pointed homotopy equivalence, over the point `b = p_{0}(*)` selected by `p` itself. -/
def PSet : Set (NatSet Yf E) := {p | ∀ S, IsPtdHE (compF p S) (ptF Yf S) (secF E S (bF p))}

/-- **`P`**, the `k`-subspace of homotopy-equivalence transformations. -/
abbrev PE : Type u := kify.{u} (PSet Yf E)

/-- The inclusion `P → Nat_k(F, E)`. -/
def PtoNE : C(PE Yf E, NE Yf E) :=
  ⟨fun p => WithGeneratedByTopology.equiv.symm (WithGeneratedByTopology.equiv p).1,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp
      (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)⟩

/-- The projection `P → B`. -/
def bP : C(PE Yf E, Bse E) := (bOf Yf E).comp (PtoNE Yf E)

/-! ### CGWH -/

variable {Yf E}

theorem isWeakHausdorff_natSet (hE : ∀ S, IsWeakHausdorff (E.obj S)) :
    IsWeakHausdorff (NatSet Yf E) :=
  (isWeakHausdorff_pi₀' _ fun S => isWeakHausdorff_hom (hE S)).subtype _

/-- **`P` is CGWH.** -/
theorem isWeakHausdorff_PE (hE : ∀ S, IsWeakHausdorff (E.obj S)) : IsWeakHausdorff (PE Yf E) :=
  isWeakHausdorff_kify ((isWeakHausdorff_natSet hE).subtype _)

end StableAdams.ConnectiveComplexKTheory.Principalization
