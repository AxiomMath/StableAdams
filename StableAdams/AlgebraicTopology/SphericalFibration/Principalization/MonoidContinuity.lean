module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.Monoid
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.WellPointedMonoidBar
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Compactness.CompactlyGenerated.IsGeneratedBy
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Continuity of the monoid structure and of the actions

`rigid-mapping-objects-and-actions`, continuity clauses.

* `continuous_mulK`: multiplication `G ×ₖ G → G` is continuous; `kcont_mul`: in the
  `StableAdams.SectionedFibrationClassification.KSpace` convention of the bar library (`KContinuous₂`).
* `continuous_actFk`: the right action `F(S) ×ₖ G → F(S)`; `actHom S : G → [F S, F S]ₖ`.
* `actNat g p = p ∘ (· g)`: the left action on `Nat_k(F, E)` (`actNat_one`, `actNat_mul`), natural in
  `S` by `Fmap_actF`; `bF_actNat`: it fixes the selected point; **`actNat_mem_PSet`**: it preserves the
  homotopy-equivalence subspace; `continuous_actPk`: the action `G ×ₖ P → P` is continuous.
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

instance isGeneratedBy_kspace (X : Type u) [TopologicalSpace X] :
    IsGeneratedBy tests.{u} (StableAdams.SectionedFibrationClassification.KSpace X) :=
  isGeneratedBy_of_uCompactlyGeneratedSpace.{u} _

/-- The two `k`-product conventions agree. -/
def kspK (A B : Type u) [TopologicalSpace A] [TopologicalSpace B] :
    StableAdams.SectionedFibrationClassification.KSpace (A × B) ≃ₜ kProd.{u} A B :=
  StableAdams.SimplicialSpaceRealization.BarLatch.kspaceKifyHomeo (A × B)

theorem kspK_apply {A B : Type u} [TopologicalSpace A] [TopologicalSpace B]
    (z : StableAdams.SectionedFibrationClassification.KSpace (A × B)) :
    WithGeneratedByTopology.equiv (kspK A B z) = (show A × B from z) := rfl

variable {n : ℕ} {Yf : CWFactors.{u} n}

/-- `g ↦ gᵢ ∈ [Yᵢ, Yᵢ]ₖ`. -/
def gHom (i : Fin n) : C(GK Yf, kHom.{u} (Yf.Y i) (Yf.Y i)) :=
  ⟨WithGeneratedByTopology.equiv.symm ∘ fun g => gt g i,
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (continuous_gt i)⟩

/-- **Multiplication `G ×ₖ G → G` is continuous.** -/
theorem continuous_mulK :
    Continuous fun z : kProd.{u} (GK Yf) (GK Yf) =>
      (WithGeneratedByTopology.equiv z).1 * (WithGeneratedByTopology.equiv z).2 := by
  refine StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (g := fun z : kProd.{u} (GK Yf) (GK Yf) =>
    (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv z).1 *
      WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv z).2 : GSet Yf)) ?_
  refine Continuous.subtype_mk (continuous_pi fun i => ?_) _
  have h := WithGeneratedByTopology.continuous_equiv.comp
    ((compK.{u} (A := Yf.Y i) (B := Yf.Y i) (Z := Yf.Y i)).continuous.comp
      (kProdMap (gHom (Yf := Yf) i) (gHom i)).continuous)
  exact h.congr fun z => (compK_apply _ _).trans rfl

/-- **Multiplication is continuous** in the bar library's `KSpace` convention. -/
theorem kcont_mul : KContinuous₂ (fun g h : GK Yf => g * h) :=
  continuous_mulK.comp (kspK (GK Yf) (GK Yf)).continuous

/-! ### The action on `F(S)` -/

/-- **The right action `F(S) ×ₖ G → F(S)` is continuous.** -/
theorem continuous_actFk (S : Rig n) :
    Continuous fun z : kProd.{u} (Fobj Yf S) (GK Yf) =>
      actF (WithGeneratedByTopology.equiv z).1 (WithGeneratedByTopology.equiv z).2 := by
  refine continuous_toF Yf _ fun j => ?_
  have h := (evK.{u} (A := Yf.Y j.1) (Z := Yf.Y j.1)).continuous.comp
    (kProdMap ⟨fun x => coord Yf x j, continuous_coord Yf j⟩ (gHom (Yf := Yf) j.1)).continuous
  exact h.congr fun z => rfl

theorem kcont_actF (S : Rig n) :
    Continuous fun z : StableAdams.SectionedFibrationClassification.KSpace (Fobj Yf S × GK Yf) =>
      actF (show Fobj Yf S × GK Yf from z).1 (show Fobj Yf S × GK Yf from z).2 :=
  (continuous_actFk S).comp (kspK _ _).continuous

/-- `g ↦ (· g) ∈ [F S, F S]ₖ`. -/
def actHom (S : Rig n) : C(GK Yf, kHom.{u} (Fobj Yf S) (Fobj Yf S)) :=
  expEquiv ⟨_, continuous_actFk S⟩

theorem actHom_apply (S : Rig n) (g : GK Yf) (x : Fobj Yf S) :
    WithGeneratedByTopology.equiv (actHom S g) x = actF x g := rfl

/-! ### The left action on natural transformations -/

variable {E : Rig n ⥤ TopCat.{u}}

/-- **`g · p = p ∘ (· g)`.** -/
def actNat (g : GK Yf) (p : NatSet Yf E) : NatSet Yf E :=
  ⟨fun S => homComp (WithGeneratedByTopology.equiv (actHom S g)) (p.1 S), fun S T f x => by
    show E.map f (p.1 S (actF x g)) = p.1 T (actF (Fmap Yf f x) g)
    rw [p.2 f, Fmap_actF]⟩

@[simp] theorem actNat_apply (g : GK Yf) (p : NatSet Yf E) (S : Rig n) (x : Fobj Yf S) :
    (actNat g p).1 S x = p.1 S (actF x g) := rfl

theorem actNat_one (p : NatSet Yf E) : actNat 1 p = p := rfl

/-- **Left action law** `(g h) · p = g · (h · p)`. -/
theorem actNat_mul (g h : GK Yf) (p : NatSet Yf E) : actNat (g * h) p = actNat g (actNat h p) := rfl

/-- The action fixes the selected point. -/
theorem bF_actNat (g : GK Yf) (p : NatSet Yf E) : bF (actNat g p) = bF p := by
  show p.1 (zero n) (actF (ptF Yf (zero n)) g) = p.1 (zero n) (ptF Yf (zero n))
  rw [actF_ptF]

/-- Transport of pointed homotopy equivalences into strict fibres along an equality of points. -/
theorem isPtdHE_fib_congr {A : Type u} [TopologicalSpace A] (a₀ : A) (S : Rig n) {b b' : Bse E}
    (h : b = b') (f : C(A, Fib E S b)) (f' : C(A, Fib E S b')) (hff : ∀ a, (f a).1 = (f' a).1)
    (hf : IsPtdHE f a₀ (secF E S b)) : IsPtdHE f' a₀ (secF E S b') := by
  subst h
  have : f = f' := ContinuousMap.ext fun a => Subtype.ext (hff a)
  rwa [← this]

/-- **The action preserves the homotopy-equivalence subspace.** -/
theorem actNat_mem_PSet (g : GK Yf) {p : NatSet Yf E} (hp : p ∈ PSet Yf E) : actNat g p ∈ PSet Yf E :=
  fun S => isPtdHE_fib_congr _ S (bF_actNat g p).symm ((compF p S).comp (actFc S g)) _
    (fun _ => rfl) ((isPtdHE_actFc S g).comp (hp S))

/-- The action on `P`. -/
def actP (g : GK Yf) (p : PE Yf E) : PE Yf E :=
  WithGeneratedByTopology.equiv.symm
    ⟨actNat g (WithGeneratedByTopology.equiv p).1, actNat_mem_PSet g (WithGeneratedByTopology.equiv p).2⟩

theorem actP_one (p : PE Yf E) : actP 1 p = p := rfl

theorem actP_mul (g h : GK Yf) (p : PE Yf E) : actP (g * h) p = actP g (actP h p) := rfl

/-- **The left action `G ×ₖ P → P` is continuous.** -/
theorem continuous_actPk :
    Continuous fun z : kProd.{u} (GK Yf) (PE Yf E) =>
      actP (WithGeneratedByTopology.equiv z).1 (WithGeneratedByTopology.equiv z).2 := by
  refine StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp (g := fun z : kProd.{u} (GK Yf) (PE Yf E) =>
    (⟨actNat (WithGeneratedByTopology.equiv z).1 (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv z).2).1,
      actNat_mem_PSet _ (WithGeneratedByTopology.equiv (WithGeneratedByTopology.equiv z).2).2⟩ :
        PSet Yf E)) ?_
  refine Continuous.subtype_mk (Continuous.subtype_mk (continuous_pi fun S => ?_) _) _
  have hP : Continuous fun p : PE Yf E => WithGeneratedByTopology.equiv.symm
      ((WithGeneratedByTopology.equiv p).1.1 S) :=
    StableAdams.ArithmeticFractureSquare.CompactTest.continuous_symm_comp ((continuous_apply S).comp
      (continuous_subtype_val.comp (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)))
  have h := WithGeneratedByTopology.continuous_equiv.comp
    ((compK.{u} (A := Fobj Yf S) (B := Fobj Yf S) (Z := E.obj S)).continuous.comp
      (kProdMap (actHom (Yf := Yf) S) ⟨_, hP⟩).continuous)
  exact h.congr fun z => rfl

theorem kcont_actP :
    Continuous fun z : StableAdams.SectionedFibrationClassification.KSpace (GK Yf × PE Yf E) =>
      actP (show GK Yf × PE Yf E from z).1 (show GK Yf × PE Yf E from z).2 :=
  continuous_actPk.comp (kspK _ _).continuous

end StableAdams.ConnectiveComplexKTheory.Principalization
