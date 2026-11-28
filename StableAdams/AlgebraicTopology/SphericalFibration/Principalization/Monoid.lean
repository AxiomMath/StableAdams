module

public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.NaturalTransformationSpace
public import StableAdams.Topology.Category.CGWH.MappingSpace.Composition
import Mathlib.Tactic.Linter.Style
import StableAdams.Topology.Homotopy.Cofibration.NDRCoordinateUnion
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The monoid `G = ∏ᵢ hAut_*(Yᵢ)` and its actions

* `cg_I_prod`: `I × Z` is compactly generated for compactly generated `Z`.
* `piK f`, **`isPtdHE_piK`**: finite `k`-products of pointed homotopy equivalences are pointed homotopy
  equivalences.
* `hAutSet i`, `GSet`, **`GK`**: the `k`-subspace of tuples of based self homotopy equivalences.
  **Multiplication `g h = h ∘ g`** (`mul_apply`), unit the identities.
* **`actF S : F(S) → G → F(S)`**, `x · g = (g_j(x_j))_j` (right action, `actF_mul`); it commutes with
  every rigid map (`Fmap_actF`), and `x ↦ x · g` is a pointed homotopy equivalence
  (`isPtdHE_actFc`).
-/

open CategoryTheory Set Topology StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.RelativeCategoryHammocks.CWProduct StableAdams.ArithmeticFractureSquare.CompactTest
  StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage
open scoped unitInterval

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.Principalization

theorem cg_I_prod (Z : Type u) [TopologicalSpace Z] [UCompactlyGeneratedSpace.{u} Z] :
    UCompactlyGeneratedSpace.{u} (I × Z) := by
  have := StableAdams.ArithmeticFractureSquare.Bar.uCompactlyGeneratedSpace_prod_I Z
  let e := Homeomorph.prodComm Z I
  exact uCompactlyGeneratedSpace_of_coinduced e.continuous e.isQuotientMap.eq_coinduced

/-! ### Finite `k`-products of pointed homotopy equivalences -/

section PiK

set_option linter.unusedSectionVars false

variable {ι : Type} [Fintype ι] {X Y : ι → Type u} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)]

/-- The `k`-product of maps `k(∏ X) → k(∏ Y)`. -/
def piK (f : ∀ i, C(X i, Y i)) : C(StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, X i), StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, Y i)) :=
  ⟨fun x i => f i ((x : ∀ i, X i) i), StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace (Y := ∀ i, Y i) _
    (continuous_pi fun i => (f i).continuous.comp ((continuous_apply i).comp
      (StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace _)))⟩

theorem piK_comp {Z : ι → Type u} [∀ i, TopologicalSpace (Z i)] (f : ∀ i, C(X i, Y i))
    (g : ∀ i, C(Y i, Z i)) : (piK g).comp (piK f) = piK fun i => (g i).comp (f i) := rfl

theorem piK_id : piK (fun i => ContinuousMap.id (X i)) = ContinuousMap.id _ := rfl

/-- A family of relative homotopies gives a relative homotopy of the `k`-products. -/
theorem homotopicRel_piK {f g : ∀ i, C(X i, Y i)} (x₀ : ∀ i, X i)
    (h : ∀ i, (f i).HomotopicRel (g i) {x₀ i}) :
    (piK f).HomotopicRel (piK g) {(show StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, X i) from x₀)} := by
  have H := fun i => (h i).some
  have := cg_I_prod (StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, X i))
  refine ⟨{ toFun := fun q => (fun i => H i (q.1, (q.2 : ∀ i, X i) i) : ∀ i, Y i)
            continuous_toFun := StableAdams.GammaSpaceHomotopyTheory.continuous_toKSpace (Y := ∀ i, Y i) _
              (continuous_pi fun i => (H i).continuous.comp (continuous_fst.prodMk
                ((continuous_apply i).comp ((StableAdams.GammaSpaceHomotopyTheory.continuous_ofKSpace _).comp continuous_snd))))
            map_zero_left := fun x => funext fun i => (H i).apply_zero _
            map_one_left := fun x => funext fun i => (H i).apply_one _
            prop' := fun t x hx => by
              have hx' : x = x₀ := hx
              subst hx'
              funext i
              exact (H i).eq_fst t rfl }⟩

/-- **Finite `k`-products of pointed homotopy equivalences.** -/
theorem isPtdHE_piK (f : ∀ i, C(X i, Y i)) (x₀ : ∀ i, X i) (y₀ : ∀ i, Y i)
    (hf : ∀ i, IsPtdHE (f i) (x₀ i) (y₀ i)) :
    IsPtdHE (piK f) (show StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, X i) from x₀)
      (show StableAdams.GammaSpaceHomotopyTheory.KSpace (∀ i, Y i) from y₀) := by
  choose hf0 g hg0 h1 h2 using hf
  refine ⟨funext hf0, piK g, funext hg0, ?_, ?_⟩
  · rw [piK_comp, ← piK_id]; exact homotopicRel_piK x₀ h1
  · rw [piK_comp, ← piK_id]; exact homotopicRel_piK y₀ h2

end PiK

/-! ### The monoid of based self-equivalences -/

variable {n : ℕ} (Yf : CWFactors.{u} n)

/-- Based self homotopy equivalences of `Yᵢ`. -/
def hAutSet (i : Fin n) : Set (Hom.{u} (Yf.Y i) (Yf.Y i)) :=
  {g | IsPtdHE (toCM g) (Yf.y₀ i) (Yf.y₀ i)}

/-- Tuples of based self homotopy equivalences. -/
def GSet : Set (∀ i, Hom.{u} (Yf.Y i) (Yf.Y i)) := {g | ∀ i, g i ∈ hAutSet Yf i}

instance : Monoid (GSet Yf) where
  mul g h := ⟨fun i => homComp (g.1 i) (h.1 i), fun i => (g.2 i).comp (h.2 i)⟩
  one := ⟨fun i => ContinuousMapGeneratedBy.id, fun i => IsPtdHE.id _⟩
  mul_assoc _ _ _ := rfl
  one_mul _ := rfl
  mul_one _ := rfl

theorem gset_mul_apply (g h : GSet Yf) (i : Fin n) (y : Yf.Y i) : (g * h).1 i y = h.1 i (g.1 i y) :=
  rfl

/-- **`G = ∏ᵢ hAut_*(Yᵢ)`**, the `k`-subspace of based self-equivalence tuples. -/
abbrev GK : Type u := kify.{u} (GSet Yf)

instance : Monoid (GK Yf) := (WithGeneratedByTopology.equiv : GK Yf ≃ GSet Yf).monoid

variable {Yf}

/-- The underlying tuple of `g ∈ G`. -/
def gt (g : GK Yf) (i : Fin n) : Hom.{u} (Yf.Y i) (Yf.Y i) := (WithGeneratedByTopology.equiv g).1 i

/-- **Multiplication is `g h = h ∘ g`.** -/
@[simp] theorem mul_apply (g h : GK Yf) (i : Fin n) (y : Yf.Y i) : gt (g * h) i y = gt h i (gt g i y) :=
  rfl

@[simp] theorem one_apply (i : Fin n) (y : Yf.Y i) : gt (1 : GK Yf) i y = y := rfl

theorem gt_ptd (g : GK Yf) (i : Fin n) : IsPtdHE (toCM (gt g i)) (Yf.y₀ i) (Yf.y₀ i) :=
  (WithGeneratedByTopology.equiv g).2 i

theorem gt_y₀ (g : GK Yf) (i : Fin n) : gt g i (Yf.y₀ i) = Yf.y₀ i := (gt_ptd g i).1

theorem continuous_gt (i : Fin n) : Continuous fun g : GK Yf => gt g i :=
  (continuous_apply i).comp (continuous_subtype_val.comp WithGeneratedByTopology.continuous_equiv)

/-! ### The right action on `F(S)` -/

/-- **`x · g = (g_j(x_j))_j`.** -/
def actF {S : Rig n} (x : Fobj Yf S) (g : GK Yf) : Fobj Yf S := fun j => gt g j.1 (coord Yf x j)

theorem coord_actF {S : Rig n} (x : Fobj Yf S) (g : GK Yf) (j : Crd S) :
    coord Yf (actF x g) j = gt g j.1 (coord Yf x j) := rfl

theorem actF_one {S : Rig n} (x : Fobj Yf S) : actF x 1 = x := rfl

theorem actF_mul {S : Rig n} (x : Fobj Yf S) (g h : GK Yf) : actF x (g * h) = actF (actF x g) h := rfl

/-- **The action commutes with every rigid map.** -/
theorem Fmap_actF {S T : Rig n} (f : S ⟶ T) (x : Fobj Yf S) (g : GK Yf) :
    Fmap Yf f (actF x g) = actF (Fmap Yf f x) g := by
  funext j
  show coord Yf (Fmap Yf f (actF x g)) j = coord Yf (actF (Fmap Yf f x) g) j
  rw [coord_actF, coord_Fmap, coord_Fmap]
  split_ifs
  · rfl
  · exact (gt_y₀ g j.1).symm

theorem actF_ptF {S : Rig n} (g : GK Yf) : actF (ptF Yf S) g = ptF Yf S :=
  funext fun j => gt_y₀ g j.1

/-- `x ↦ x · g` as a continuous map. -/
def actFc (S : Rig n) (g : GK Yf) : C(Fobj Yf S, Fobj Yf S) :=
  piK (X := fun j : Crd S => Yf.Y j.1) (Y := fun j : Crd S => Yf.Y j.1) fun j => toCM (gt g j.1)

theorem actFc_apply (S : Rig n) (g : GK Yf) (x : Fobj Yf S) : actFc S g x = actF x g := rfl

/-- **`x ↦ x · g` is a pointed homotopy equivalence of `F(S)`.** -/
theorem isPtdHE_actFc (S : Rig n) (g : GK Yf) : IsPtdHE (actFc S g) (ptF Yf S) (ptF Yf S) :=
  isPtdHE_piK (X := fun j : Crd S => Yf.Y j.1) (Y := fun j : Crd S => Yf.Y j.1) _
    (fun j => Yf.y₀ j.1) (fun j => Yf.y₀ j.1) fun j => gt_ptd g j.1

end StableAdams.ConnectiveComplexKTheory.Principalization
