module

public import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.CupProduct
import all TauCeti.Algebra.Homology.Kronecker
import all TauCeti.Algebra.Homology.Monoidal.Cup
import all TauCeti.Algebra.Homology.Monoidal.Homology.Cross
public import TauCeti.Algebra.Homology.Kronecker
public import TauCeti.Algebra.Homology.Monoidal.Homology.Cross
import Mathlib.Algebra.Category.ModuleCat.Injective
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.RingTheory.SimpleModule.InjectiveProjective
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset

@[expose] public section

/-!
# The Kronecker pairing and cross products of simplicial sets

Over `ℚ` the Kronecker map `H^n(K; ℚ) → Hom(H_n(K; ℚ), ℚ)` is an isomorphism (Tau Ceti,
injective coefficients). The cup product of the pull-backs of `α ∈ H^p(K)` and `β ∈ H^q(L)` along
the two projections of `K × L`, evaluated on the homology cross product of `a ∈ H_p(K)` and
`b ∈ H_q(L)` (the shuffle map applied to `a ⊗ b`), is `⟨α, a⟩ · ⟨β, b⟩`.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex Opposite
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

instance : CategoryTheory.Injective QU := by
  have := Module.injective_of_isSemisimpleRing ℚ ℚ
  exact Module.injective_object_of_injective_module ℚ ℚ

/-- Rational homology with the unit coefficient object. -/
abbrev HoQ (K : SSet.{0}) (n : ℕ) : ModuleCat.{0} ℚ := (K.chainComplex QU).homology n

/-- **The Kronecker pairing**, `H^n(K; ℚ) ≅ Hom(H_n(K; ℚ), ℚ)`. -/
def kronQ (K : SSet.{0}) (n : ℕ) : HQ K n ≃ₗ[ℚ] (HoQ K n ⟶ QU) :=
  TauCeti.ChainComplex.kroneckerEquiv ℚ (K.chainComplex QU) QU n

lemma kronQ_naturality {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ) (α : HQ L n) :
    kronQ K n (HQmap f n α) = homologyMap (SSet.chainComplexMap f QU) n ≫ kronQ L n α := by
  simp only [kronQ, TauCeti.ChainComplex.kroneckerEquiv_apply]
  exact TauCeti.ChainComplex.kronecker_naturality (SSet.chainComplexMap f QU) n α

/-! ### The pairing with a tensor product of complexes -/

section Tensor

variable (A B : ChainComplex (ModuleCat.{0} ℚ) ℕ)

lemma epi_tensorHom_moduleCat {X X' Y Y' : ModuleCat.{0} ℚ} (f : X ⟶ X') (g : Y ⟶ Y') [Epi f]
    [Epi g] : Epi (f ⊗ₘ g) := by
  have hf : Function.Surjective f := (ModuleCat.epi_iff_surjective f).1 inferInstance
  have hg : Function.Surjective g := (ModuleCat.epi_iff_surjective g).1 inferInstance
  rw [ModuleCat.epi_iff_surjective]
  intro z
  induction z using TensorProduct.induction_on with
  | zero => exact ⟨0, map_zero _⟩
  | tmul x y =>
    obtain ⟨x', rfl⟩ := hf x
    obtain ⟨y', rfl⟩ := hg y
    exact ⟨x' ⊗ₜ y', rfl⟩
  | add x y hx hy =>
    obtain ⟨x', rfl⟩ := hx
    obtain ⟨y', rfl⟩ := hy
    exact ⟨x' + y', map_add _ _ _⟩

lemma ιTensorObj_cupCochain_id (p q n : ℕ) (h : p + q = n) (φ : A.X p ⟶ QU) (ψ : B.X q ⟶ QU) :
    ιTensorObj A B p q n h ≫
        TauCeti.ChainComplex.cupCochain ℚ (𝟙 (HomologicalComplex.tensorObj A B)) (λ_ QU).hom
          p q n h φ ψ = (φ ⊗ₘ ψ) ≫ (λ_ QU).hom := by
  rw [TauCeti.ChainComplex.cupCochain_apply, HomologicalComplex.id_f, Category.id_comp,
    TauCeti.ChainComplex.ιTensorObj_tensorCochain]

/-- The cup product along the identity of a tensor product of complexes, evaluated on the
homology cross product, is the product of the evaluations. -/
lemma homologyCross_kronecker_cup_id (p q n : ℕ) (h : p + q = n)
    (α : (A.linearYonedaObj ℚ QU).homology p) (β : (B.linearYonedaObj ℚ QU).homology q) :
    homologyCross A B p q n h ≫
        TauCeti.ChainComplex.kronecker ℚ (HomologicalComplex.tensorObj A B) QU n
          (TauCeti.ChainComplex.cup ℚ (𝟙 (HomologicalComplex.tensorObj A B)) (λ_ QU).hom
            p q n h α β) =
      (TauCeti.ChainComplex.kronecker ℚ A QU p α ⊗ₘ
        TauCeti.ChainComplex.kronecker ℚ B QU q β) ≫ (λ_ QU).hom := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
  have := epi_tensorHom_moduleCat (A.homologyπ p) (B.homologyπ q)
  rw [← cancel_epi (A.homologyπ p ⊗ₘ B.homologyπ q), homologyπ_tensorHom_homologyCross_assoc,
    TauCeti.ChainComplex.cup_homologyπ, TauCeti.ChainComplex.kronecker_homologyπ]
  erw [cyclesCross_iCycles_assoc]
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  refine (congrArg ((A.iCycles p ⊗ₘ B.iCycles q) ≫ ·)
    (ιTensorObj_cupCochain_id A B p q n h ((A.linearYonedaObj ℚ QU).iCycles p a)
      ((B.linearYonedaObj ℚ QU).iCycles q b))).trans ?_
  rw [tensorHom_comp_tensorHom_assoc, TauCeti.ChainComplex.kronecker_homologyπ,
    TauCeti.ChainComplex.kronecker_homologyπ]
  exact tensorHom_comp_tensorHom_assoc _ _ _ _ _

/-- Mismatched bidegrees pair to zero. -/
lemma homologyCross_kronecker_cup_id_of_ne (p q p' q' n : ℕ) (h : p + q = n) (h' : p' + q' = n)
    (hp : p' ≠ p) (α : (A.linearYonedaObj ℚ QU).homology p)
    (β : (B.linearYonedaObj ℚ QU).homology q) :
    homologyCross A B p' q' n h' ≫
        TauCeti.ChainComplex.kronecker ℚ (HomologicalComplex.tensorObj A B) QU n
          (TauCeti.ChainComplex.cup ℚ (𝟙 (HomologicalComplex.tensorObj A B)) (λ_ QU).hom
            p q n h α β) = 0 := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p α
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q β
  have := epi_tensorHom_moduleCat (A.homologyπ p') (B.homologyπ q')
  rw [← cancel_epi (A.homologyπ p' ⊗ₘ B.homologyπ q'), homologyπ_tensorHom_homologyCross_assoc,
    TauCeti.ChainComplex.cup_homologyπ, TauCeti.ChainComplex.kronecker_homologyπ,
    comp_zero]
  erw [cyclesCross_iCycles_assoc]
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  have hz : ∀ (φ : A.X p ⟶ QU) (ψ : B.X q ⟶ QU), ιTensorObj A B p' q' n h' ≫
      TauCeti.ChainComplex.cupCochain ℚ (𝟙 (HomologicalComplex.tensorObj A B)) (λ_ QU).hom
        p q n h φ ψ = 0 := fun φ ψ => by
    rw [TauCeti.ChainComplex.cupCochain_apply, HomologicalComplex.id_f, Category.id_comp,
      TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left _ _ _ h' hp]
  refine (congrArg ((A.iCycles p' ⊗ₘ B.iCycles q') ≫ ·)
    (hz ((A.linearYonedaObj ℚ QU).iCycles p a) ((B.linearYonedaObj ℚ QU).iCycles q b))).trans ?_
  exact comp_zero

end Tensor

/-! ### Cross products of simplicial sets -/

/-- Change of coefficients `ℚ ⊗ ℚ ⟶ ℚ` on chains. -/
abbrev unitorChain (X : SSet.{0}) : X.chainComplex (QU ⊗ QU) ⟶ X.chainComplex QU :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ QU).hom).app X

/-- Change of coefficients `ℚ ⟶ ℚ ⊗ ℚ` on chains. -/
abbrev unitorInvChain (X : SSet.{0}) : X.chainComplex QU ⟶ X.chainComplex (QU ⊗ QU) :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ QU).inv).app X

lemma unitorChain_unitorInvChain (X : SSet.{0}) :
    unitorChain X ≫ unitorInvChain X = 𝟙 _ := by
  rw [← NatTrans.comp_app, ← Functor.map_comp, Iso.hom_inv_id, CategoryTheory.Functor.map_id,
    NatTrans.id_app]

/-- **The homology cross product** `H_p(K) ⊗ H_q(L) ⟶ H_n(K × L)` (shuffle map). -/
abbrev homCrossQ (K L : SSet.{0}) (p q n : ℕ) (h : p + q = n) :
    HoQ K p ⊗ HoQ L q ⟶ HoQ (K ⊗ L) n :=
  homologyCross (K.chainComplex QU) (L.chainComplex QU) p q n h ≫
    homologyMap (SSet.shuffle K L QU QU) n ≫ homologyMap (unitorChain (K ⊗ L)) n

lemma awDiagQ_prod (K L : SSet.{0}) :
    awDiagQ (K ⊗ L) ≫ HomologicalComplex.tensorHom (SSet.chainComplexMap (fst K L) QU)
        (SSet.chainComplexMap (snd K L) QU) =
      unitorInvChain (K ⊗ L) ≫ SSet.alexanderWhitney K L QU QU := by
  have hdiag : lift (𝟙 (K ⊗ L)) (𝟙 (K ⊗ L)) ≫ (fst K L ⊗ₘ snd K L) = 𝟙 (K ⊗ L) := by
    ext <;> simp
  have hAW := SSet.alexanderWhitney_naturality (K := K ⊗ L) (L := K ⊗ L) (R := QU) (S := QU)
    (fst K L) (snd K L)
  rw [awDiagQ, Category.assoc, Category.assoc]
  erw [← hAW]
  rw [← Category.assoc (SSet.chainComplexMap (lift (𝟙 (K ⊗ L)) (𝟙 (K ⊗ L))) (QU ⊗ QU))]
  erw [← CategoryTheory.Functor.map_comp, hdiag, CategoryTheory.Functor.map_id, Category.id_comp]

lemma homCrossQ_kronQ_cup_eq (K L : SSet.{0}) (p q p' q' n : ℕ) (h : p + q = n)
    (h' : p' + q' = n) (α : HQ K p) (β : HQ L q) :
    homCrossQ K L p' q' n h' ≫
        kronQ (K ⊗ L) n (cupQ (K ⊗ L) p q n h (HQmap (fst K L) p α) (HQmap (snd K L) q β)) =
      homologyCross (K.chainComplex QU) (L.chainComplex QU) p' q' n h' ≫
        TauCeti.ChainComplex.kronecker ℚ
          (HomologicalComplex.tensorObj (K.chainComplex QU) (L.chainComplex QU)) QU n
          (TauCeti.ChainComplex.cup ℚ
            (𝟙 (HomologicalComplex.tensorObj (K.chainComplex QU) (L.chainComplex QU))) (λ_ QU).hom
            p q n h α β) := by
  have h1 : cupQ (K ⊗ L) p q n h (HQmap (fst K L) p α) (HQmap (snd K L) q β) =
      TauCeti.ChainComplex.cup ℚ (unitorInvChain (K ⊗ L) ≫ SSet.alexanderWhitney K L QU QU)
        (λ_ QU).hom p q n h α β := by
    rw [← awDiagQ_prod]
    have := TauCeti.ChainComplex.cup_naturality
      (awDiagQ (K ⊗ L) ≫ HomologicalComplex.tensorHom (SSet.chainComplexMap (fst K L) QU)
        (SSet.chainComplexMap (snd K L) QU)) (λ_ QU).hom (awDiagQ (K ⊗ L)) (𝟙 _)
      (SSet.chainComplexMap (fst K L) QU) (SSet.chainComplexMap (snd K L) QU)
      (by rw [Category.id_comp]) p q n h α β
    rw [cupQ, this]
    simp
  rw [h1]
  simp only [homCrossQ, kronQ, TauCeti.ChainComplex.kroneckerEquiv_apply, Category.assoc]
  rw [← TauCeti.ChainComplex.kronecker_naturality,
    ← TauCeti.ChainComplex.kronecker_naturality,
    ← TauCeti.ChainComplex.cup_precomp, ← TauCeti.ChainComplex.cup_precomp]
  have h2 : SSet.shuffle K L QU QU ≫ unitorChain (K ⊗ L) ≫ unitorInvChain (K ⊗ L) ≫
      SSet.alexanderWhitney K L QU QU = SSet.shuffle K L QU QU ≫ SSet.alexanderWhitney K L QU QU := by
    rw [reassoc_of% unitorChain_unitorInvChain]
  rw [h2, TauCeti.ChainComplex.cup_eq_of_homotopy _ _
    (SSet.shuffleAlexanderWhitneyHomotopy K L QU QU)]
  rfl

/-- Mismatched bidegrees: the pairing vanishes. -/
lemma homCrossQ_kronQ_cup_of_ne (K L : SSet.{0}) (p q p' q' n : ℕ) (h : p + q = n)
    (h' : p' + q' = n) (hp : p' ≠ p) (α : HQ K p) (β : HQ L q) :
    homCrossQ K L p' q' n h' ≫
        kronQ (K ⊗ L) n (cupQ (K ⊗ L) p q n h (HQmap (fst K L) p α) (HQmap (snd K L) q β)) = 0 := by
  rw [homCrossQ_kronQ_cup_eq K L p q p' q' n h h']
  exact homologyCross_kronecker_cup_id_of_ne _ _ p q p' q' n h h' hp α β

/-- **The Kronecker pairing of a cross product of pull-backs with a homology cross product.** -/
lemma homCrossQ_kronQ_cup (K L : SSet.{0}) (p q n : ℕ) (h : p + q = n) (α : HQ K p)
    (β : HQ L q) :
    homCrossQ K L p q n h ≫
        kronQ (K ⊗ L) n (cupQ (K ⊗ L) p q n h (HQmap (fst K L) p α) (HQmap (snd K L) q β)) =
      (kronQ K p α ⊗ₘ kronQ L q β) ≫ (λ_ QU).hom := by
  rw [homCrossQ_kronQ_cup_eq K L p q p q n h h]
  exact homologyCross_kronecker_cup_id _ _ p q n h α β

end StableAdams.ConnectiveComplexKTheory
