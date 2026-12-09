module

public import StableAdams.Topology.Sheaves.SingularCohomology.DegreeZero
public import StableAdams.Topology.Sheaves.SingularCohomology.PositiveDegreeRestriction
import Mathlib.Tactic.Lemma
import StableAdams.Topology.Sheaves.SingularCohomology.ComplexPointsRestriction
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Restriction naturality of the comparison in degree zero

For opens `V ≤ U` of the actual
point space `AffPt A`, `affPtConstExtEquivZero` carries precomposition with `ℤ_V ⟶ ℤ_U` on
`Ext⁰(-, k_X)` to the singular restriction `ConstCoh.Hmap` along `Sing V ⟶ Sing U`.

* `concHEquivHdual_naturality_zero`, `concHEquivConstCoh_naturality_zero`: degree zero of `concHEquivHdual_naturality` and
  `concHEquivConstCoh_naturality` (which cover positive degrees);
* `cocycSecEquiv_natural_zero`, `kerQEquiv_symm_natural`, `singExtConstCohZero_natural`;
* **`affPtConstExtEquivZero_natural`**.
-/

noncomputable section

open CategoryTheory Limits Opposite TopologicalSpace Simplicial Abelian StableAdams.EtaleHomotopyType StableAdams.EtaleHomotopyType.SheafCech
  StableAdams.ArithmeticFractureSquare.FieldDuality

namespace StableAdams.AlgebraicPermutativeCategories.SheafComparison

section bridge

variable {k : Type} [Field k]

/-- **Degree zero of `concHEquivHdual_naturality`.** -/
theorem concHEquivHdual_naturality_zero {C D : ChainComplex (ModuleCat.{0} k) ℕ} (f : C ⟶ D)
    {A A' : ℕ → Type} [∀ m, AddCommGroup (A m)] [∀ m, AddCommGroup (A' m)]
    (d : ∀ m, A m →+ A (m + 1)) (d' : ∀ m, A' m →+ A' (m + 1))
    (eD : ∀ m, Cochain (k := k) (D.X m) ≃+ A m)
    (heD : ∀ m φ, eD (m + 1) (pull (dIn D m) φ) = d m (eD m φ))
    (eC : ∀ m, Cochain (k := k) (C.X m) ≃+ A' m)
    (heC : ∀ m φ, eC (m + 1) (pull (dIn C m) φ) = d' m (eC m φ))
    (g : ∀ m, A m →+ A' m) (hg : ∀ m x, g (m + 1) (d m x) = d' m (g m x))
    (hf : ∀ m φ, eC m (pull (f.f m).hom φ) = g m (eD m φ)) (x : Resolution.concH A d 0) :
    concHEquivHdual C d' eC heC 0 (Resolution.kerMap g hg 0 x) =
      Hdualmap f 0 (concHEquivHdual D d eD heD 0 x) := by
  change (Submodule.Quotient.mk _ : Hdual C 0) = (Submodule.Quotient.mk _ : Hdual C 0)
  congr 1
  apply Subtype.ext
  apply (eC 0).injective
  change eC 0 ((eC 0).symm (g 0 x.1)) = eC 0 (pull (f.f 0).hom ((eD 0).symm x.1))
  rw [AddEquiv.apply_symm_apply, hf, AddEquiv.apply_symm_apply]

variable (k)

/-- **Degree zero of `concHEquivConstCoh_naturality`.** -/
theorem concHEquivConstCoh_naturality_zero {S' S : SSet.{0}} (h : S' ⟶ S)
    (x : Resolution.concH (fun m => S _⦋m⦌ → k) (simpD k S) 0) :
    concHEquivConstCoh k S' 0
        (Resolution.kerMap (A := fun m => S _⦋m⦌ → k) (A' := fun m => S' _⦋m⦌ → k)
          (d := simpD k S) (d' := simpD k S') (fun _ => precompK k (h.app _)) (simpD_naturality k h) 0 x) =
      ConstCoh.Hmap k h 0 (concHEquivConstCoh k S 0 x) :=
  concHEquivHdual_naturality_zero (SSet.chainComplexMap h (ModuleCat.of k k)) _ _ _
    (cochainFunEquiv_pull k S) _ (cochainFunEquiv_pull k S') _ (simpD_naturality k h)
    (cochainFunEquiv_map k h) x

end bridge

variable (k : Type) [Field k] {X : TopCat.{0}}

/-- Degree-zero sections commute with restriction. -/
lemma cocycSecEquiv_natural_zero (R : CochainComplex (Sheaf (Opens.grothendieckTopology X) AddCommGrpCat.{0}) ℕ)
    {V U : Opens X} (h : V ⟶ U) (a : CoResolution.cocyc R (freeOpen U) 0) :
    cocycSecEquiv R V 0 (CoResolution.cocycPre (freeOpenMap h) 0 a) = secCocycRes R h 0 (cocycSecEquiv R U 0 a) := by
  apply Subtype.ext
  rw [cocycSecEquiv_apply]
  exact secEquiv_restr h _ a.1

variable (hpath : ∀ (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
    ∀ y ∈ N, JoinedIn (N : Set X) x y) (hX : OpensParaNormal X)

lemma kerQEquiv_symm_natural {V U : Opens X} (h : V ⟶ U) (z : secCocyc (qCx k hX) U 0) :
    (kerQEquiv k hpath hX V).symm (secCocycRes (qCx k hX) h 0 z) =
      Resolution.kerMap (singRes k h) (simpD_naturality k (TopCat.toSSet.map (inclOp h))) 0
        ((kerQEquiv k hpath hX U).symm z) := by
  apply (kerQEquiv k hpath hX V).injective
  rw [AddEquiv.apply_symm_apply]
  apply Subtype.ext
  have hz := congrArg Subtype.val ((kerQEquiv k hpath hX U).apply_symm_apply z)
  change (secCocycRes (qCx k hX) h 0 z).1 =
    (qMk (X := X) k 0).app (op V) (singRes k h 0 ((kerQEquiv k hpath hX U).symm z).1)
  change (qMk (X := X) k 0).app (op U) ((kerQEquiv k hpath hX U).symm z).1 = z.1 at hz
  change qRes k h 0 z.1 = _
  rw [← hz]
  rfl

variable (hloc : ∀ (n : ℕ) (x : X) (O : Opens X), x ∈ O → ∃ N : Opens X, x ∈ N ∧ N ≤ O ∧
      ∀ c : ConstCoh.H k (TopCat.toSSet.obj (TopCat.of N)) (n + 1), c = 0)

include hloc in
/-- **Degree-zero restriction naturality of the sheaf/singular comparison.** -/
theorem singExtConstCohZero_natural {V U : Opens X} (h : V ⟶ U) (x : Ext.{0} (freeOpen U) (zSheaf0 k hX) 0) :
    singExtConstCohZero k hpath hX hloc V ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)) =
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp h)) 0 (singExtConstCohZero k hpath hX hloc U x) := by
  have hA : (singExtEquivZero k hX hloc V).symm ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)) =
      CoResolution.cohPre (qCx k hX) (freeOpenMap h) 0 ((singExtEquivZero k hX hloc U).symm x) := by
    apply (singExtEquivZero k hX hloc V).injective
    rw [AddEquiv.apply_symm_apply]
    have := CoResolution.cohEquivExtZero_natural (freeOpenMap h) (mono_kIncl k hX) (kIncl_exact k hX)
      (qCx_exact k hX hloc) ((singExtEquivZero k hX hloc U).symm x)
    refine Eq.trans ?_ this.symm
    exact congrArg (CoResolution.pre (freeOpenMap h)) ((singExtEquivZero k hX hloc U).apply_symm_apply x).symm
  change concHEquivConstCoh k _ 0 ((kerQEquiv k hpath hX V).symm (cocycSecEquiv (qCx k hX) V 0
      ((singExtEquivZero k hX hloc V).symm ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _))))) =
    ConstCoh.Hmap k _ 0 (concHEquivConstCoh k _ 0 ((kerQEquiv k hpath hX U).symm (cocycSecEquiv (qCx k hX) U 0
      ((singExtEquivZero k hX hloc U).symm x))))
  rw [hA]
  let y : CoResolution.cocyc (qCx k hX) (freeOpen U) 0 := (singExtEquivZero k hX hloc U).symm x
  have h1 := cocycSecEquiv_natural_zero (qCx k hX) h y
  exact (congrArg (fun z => concHEquivConstCoh k _ 0 ((kerQEquiv k hpath hX V).symm z)) h1).trans
    ((congrArg (concHEquivConstCoh k _ 0) (kerQEquiv_symm_natural k hpath hX h _)).trans
      (concHEquivConstCoh_naturality_zero k _ _))

variable {A : Type} [CommRing A] [Algebra ℂ A]

/-- **Degree-zero restriction naturality on the actual point space**, for Mathlib's constant sheaf. -/
theorem affPtConstExtEquivZero_natural [Algebra.FiniteType ℂ A] {V U : Opens (TopCat.of (AffPt A))} (h : V ⟶ U)
    (x : Ext.{0} (freeOpen U) ((constantSheaf (Opens.grothendieckTopology (TopCat.of (AffPt A)))
      AddCommGrpCat.{0}).obj (AddCommGrpCat.of k)) 0) :
    affPtConstExtEquivZero k V ((Ext.mk₀ (freeOpenMap h)).comp x (zero_add _)) =
      ConstCoh.Hmap k (TopCat.toSSet.map (inclOp h)) 0 (affPtConstExtEquivZero k U x) := by
  change singExtConstCohZero k _ paraNormal_affPt _ V (extIsoEquiv _ _ 0 ((Ext.mk₀ (freeOpenMap h)).comp x _)) =
    ConstCoh.Hmap k _ 0 (singExtConstCohZero k _ paraNormal_affPt _ U (extIsoEquiv _ _ 0 x))
  rw [extIsoEquiv_pre]
  exact singExtConstCohZero_natural k _ paraNormal_affPt _ h _

end StableAdams.AlgebraicPermutativeCategories.SheafComparison
