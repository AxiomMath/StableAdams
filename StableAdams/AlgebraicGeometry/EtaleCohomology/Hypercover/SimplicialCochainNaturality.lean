module

public import StableAdams.CategoryTheory.Sites.Hypercover.Verdier.CochainTransportNaturality
public import StableAdams.AlgebraicGeometry.EtaleCohomology.Hypercover.SimplicialCochain
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Naturality of the constant-coefficient identifications

For a map `h : S' ⟶ S` of simplicial sets and a field `k`:

* `map_genS`, `cochainFunEquiv_map`: the identification `cochainFunEquiv` of cochains with functions
  on simplices turns restriction along the chain map of `h` into precomposition with `h`;
* `simpD_naturality`: the differential `simpD` commutes with precomposition with `h`;
* **`concHEquivConstCoh_naturality`**: `concHEquivConstCoh` intertwines precomposition with `h` and
  `ConstCoh.Hmap k h`.

`concHEquivHdual_naturality` is the underlying statement for a map of chain complexes with
compatible cochain identifications.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology
open StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.EtaleHomotopyType

namespace SheafCech

section simplicial

variable (k : Type u) [Field k] {S' S : SSet.{u}} (h : S' ⟶ S)

lemma map_genS (m : ℕ) (s : S' _⦋m⦌) :
    ((SSet.chainComplexMap h (ModuleCat.of k k)).f m).hom (genS k S' s) = genS k S (h.app _ s) := by
  change (Sigma.ι (fun _ : S' _⦋m⦌ => ModuleCat.of k k) s ≫
    Sigma.map' (g := fun _ : S' _⦋m⦌ => ModuleCat.of k k)
      (f := fun _ : S _⦋m⦌ => ModuleCat.of k k) (fun s => h.app _ s) fun _ => 𝟙 _).hom 1 = _
  rw [Sigma.ι_comp_map', Category.id_comp]

lemma cochainFunEquiv_map (m : ℕ) (φ : Cochain (k := k) ((simpC k S).X m)) :
    cochainFunEquiv k S' m (pull ((SSet.chainComplexMap h (ModuleCat.of k k)).f m).hom φ) =
      precompK k (h.app _) (cochainFunEquiv k S m φ) := by
  funext s
  change Cochain.toLin φ (((SSet.chainComplexMap h (ModuleCat.of k k)).f m).hom (genS k S' s)) = _
  rw [map_genS]
  rfl

lemma simpD_naturality (m : ℕ) (x : S _⦋m⦌ → k) :
    precompK k (h.app _) (simpD k S m x) = simpD k S' m (precompK k (h.app _) x) := by
  rw [simpD, simpD, AddMonoidHom.finsetSum_apply, map_sum, AddMonoidHom.finsetSum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [AddMonoidHom.smul_apply, map_zsmul, AddMonoidHom.smul_apply]
  congr 1
  funext s
  change x (S.δ i (h.app _ s)) = x (h.app _ (S'.δ i s))
  congr 1
  exact (ConcreteCategory.congr_hom (h.naturality (SimplexCategory.δ i).op) s).symm

variable {k}

/-- Naturality of `concHEquivHdual`. -/
theorem concHEquivHdual_naturality {C D : ChainComplex (ModuleCat.{u} k) ℕ} (f : C ⟶ D)
    {A A' : ℕ → Type u} [∀ m, AddCommGroup (A m)] [∀ m, AddCommGroup (A' m)]
    (d : ∀ m, A m →+ A (m + 1)) (d' : ∀ m, A' m →+ A' (m + 1))
    (eD : ∀ m, Cochain (k := k) (D.X m) ≃+ A m)
    (heD : ∀ m φ, eD (m + 1) (pull (dIn D m) φ) = d m (eD m φ))
    (eC : ∀ m, Cochain (k := k) (C.X m) ≃+ A' m)
    (heC : ∀ m φ, eC (m + 1) (pull (dIn C m) φ) = d' m (eC m φ))
    (g : ∀ m, A m →+ A' m) (hg : ∀ m x, g (m + 1) (d m x) = d' m (g m x))
    (hf : ∀ m φ, eC m (pull (f.f m).hom φ) = g m (eD m φ)) (n : ℕ)
    (x : Resolution.concH A d (n + 1)) :
    concHEquivHdual C d' eC heC (n + 1) (Resolution.concHMap g hg n x) =
      Hdualmap f (n + 1) (concHEquivHdual D d eD heD (n + 1) x) := by
  induction x using QuotientAddGroup.induction_on with
  | H y =>
    change Submodule.Quotient.mk _ = Submodule.Quotient.mk _
    congr 1
    apply Subtype.ext
    apply (eC (n + 1)).injective
    change eC (n + 1) ((eC (n + 1)).symm (g (n + 1) y.1)) = eC (n + 1) (pull (f.f (n + 1)).hom
      ((eD (n + 1)).symm y.1))
    rw [AddEquiv.apply_symm_apply, hf, AddEquiv.apply_symm_apply]

variable (k)

/-- **Naturality of `concHEquivConstCoh`.** -/
theorem concHEquivConstCoh_naturality (n : ℕ)
    (x : Resolution.concH (fun m => S _⦋m⦌ → k) (simpD k S) (n + 1)) :
    concHEquivConstCoh k S' (n + 1)
        (Resolution.concHMap (A := fun m => S _⦋m⦌ → k) (A' := fun m => S' _⦋m⦌ → k)
          (d := simpD k S) (d' := simpD k S') (fun m => precompK k (h.app _))
          (simpD_naturality k h) n x) =
      ConstCoh.Hmap k h (n + 1) (concHEquivConstCoh k S (n + 1) x) :=
  concHEquivHdual_naturality (SSet.chainComplexMap h (ModuleCat.of k k)) _ _ _
    (cochainFunEquiv_pull k S) _ (cochainFunEquiv_pull k S') _ (simpD_naturality k h)
    (cochainFunEquiv_map k h) n x

end simplicial

end SheafCech

end StableAdams.EtaleHomotopyType
