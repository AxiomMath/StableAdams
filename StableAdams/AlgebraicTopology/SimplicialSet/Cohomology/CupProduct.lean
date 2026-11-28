module

public import Mathlib.CategoryTheory.Monoidal.Limits.Preserves
public import TauCeti.Algebra.Homology.Monoidal.Cup
public import TauCeti.AlgebraicTopology.Cohomology.Basic
public import TauCeti.AlgebraicTopology.SimplicialSet.KoszulBraiding
import Mathlib.Algebra.Order.Algebra
import Mathlib.Data.Nat.Totient
import Mathlib.Data.Sym.Sym2.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.NormNum.GCD
import Mathlib.Tactic.Positivity.Finset
import TauCeti.Algebra.Homology.Monoidal.KoszulBraiding

@[expose] public section

/-!
# Rational cohomology and cup products of simplicial sets

For a simplicial set `K`, `H^n(K; ℚ)` is the cohomology of `Hom(C(K; ℚ), ℚ)`, and the cup product is
the Tau Ceti cup product of cochains along the Alexander–Whitney diagonal
`C(K) ⟶ C(K × K) ⟶ C(K) ⊗ C(K)` (adapted here from Tau Ceti's singular-space versions to arbitrary
simplicial sets, such as the selected singular bars). It is natural, associative, unital and
graded commutative.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex Opposite
open scoped Simplicial

namespace StableAdams.ConnectiveComplexKTheory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The coefficient object `ℚ`, as the monoidal unit. -/
abbrev QU : ModuleCat.{0} ℚ := 𝟙_ (ModuleCat.{0} ℚ)

/-- Rational cochains `Hom(C(K; ℚ), ℚ)`. -/
abbrev cochQ (K : SSet.{0}) : CochainComplex (ModuleCat.{0} ℚ) ℕ :=
  (K.chainComplex QU).linearYonedaObj ℚ QU

/-- Rational cohomology `H^n(K; ℚ)`. -/
abbrev HQ (K : SSet.{0}) (n : ℕ) : ModuleCat.{0} ℚ := (cochQ K).homology n

/-- Pull-back on rational cohomology. -/
abbrev HQmap {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ) : HQ L n ⟶ HQ K n :=
  homologyMap (SSet.cochainComplexMap (R := QU) (k := ℚ) (M := QU) f) n

theorem HQmap_comp {K L M : SSet.{0}} (f : K ⟶ L) (g : L ⟶ M) (n : ℕ) :
    HQmap (f ≫ g) n = HQmap g n ≫ HQmap f n := by
  rw [HQmap, SSet.cochainComplexMap_comp, homologyMap_comp]

theorem HQmap_id (K : SSet.{0}) (n : ℕ) : HQmap (𝟙 K) n = 𝟙 _ := by
  rw [HQmap, SSet.cochainComplexMap_id, homologyMap_id]

/-- The Alexander–Whitney diagonal of a simplicial set, with coefficients `ℚ`. -/
def awDiagQ (K : SSet.{0}) :
    K.chainComplex QU ⟶ HomologicalComplex.tensorObj (K.chainComplex QU) (K.chainComplex QU) :=
  ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ QU).inv).app K ≫
    SSet.chainComplexMap (lift (𝟙 K) (𝟙 K)) (QU ⊗ QU) ≫ SSet.alexanderWhitney K K QU QU

/-- The Alexander–Whitney diagonal on a simplex. -/
@[reassoc]
lemma ιChainComplex_awDiagQ_f (K : SSet.{0}) {n : ℕ} (σ : K _⦋n⦌) :
    K.ιChainComplex σ ≫ (awDiagQ K).f n =
      (λ_ QU).inv ≫ ∑ p : Fin (n + 1),
        (K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ⊗ₘ
          K.ιChainComplex (K.map (SimplexCategory.subinterval p (n - p) (by omega)).op σ)) ≫
          ιTensorObj _ _ (p : ℕ) (n - p) n (by omega) := by
  simp only [awDiagQ, comp_f,
    SSet.ιChainComplex_chainComplexFunctor_map_app_f_assoc,
    SSet.ι_chainComplexMap_f_assoc]
  exact congrArg ((λ_ QU).inv ≫ ·) (SSet.ιChainComplex_alexanderWhitney_f K K QU QU (n := n) (σ, σ))

/-- The tensor cochain on the Alexander–Whitney diagonal evaluates front and back faces. -/
lemma ιChainComplex_awDiagQ_f_tensorCochain (K : SSet.{0}) (p q n : ℕ) (h : p + q = n)
    (φ : (K.chainComplex QU).X p ⟶ QU) (ψ : (K.chainComplex QU).X q ⟶ QU) (σ : K _⦋n⦌) :
    K.ιChainComplex σ ≫ (awDiagQ K).f n ≫ TauCeti.ChainComplex.tensorCochain (λ_ QU).hom φ ψ n =
      (λ_ QU).inv ≫ ((K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ) ⊗ₘ
          (K.ιChainComplex (K.map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ ψ)) ≫
        (λ_ QU).hom := by
  subst h
  have key : ∀ (j : ℕ) (hj : j = q) (hj' : p + j ≤ p + q) (hj'' : p + j = p + q),
      (K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ⊗ₘ
        K.ιChainComplex (R := QU) (K.map (SimplexCategory.subinterval p j hj').op σ)) ≫
        ιTensorObj _ _ p j (p + q) hj'' ≫
          TauCeti.ChainComplex.tensorCochain (λ_ QU).hom φ ψ (p + q) =
      ((K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ) ⊗ₘ
          (K.ιChainComplex (K.map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ ψ)) ≫
        (λ_ QU).hom := by
    rintro _ rfl _ _
    rw [TauCeti.ChainComplex.ιTensorObj_tensorCochain, tensorHom_comp_tensorHom_assoc]
  rw [ιChainComplex_awDiagQ_f_assoc, Preadditive.sum_comp, Finset.sum_eq_single ⟨p, by omega⟩]
  · simp only [Category.assoc]
    exact congrArg ((λ_ QU).inv ≫ ·) (key (p + q - p) (by omega) _ _)
  · rintro i - hi
    rw [Category.assoc, TauCeti.ChainComplex.ιTensorObj_tensorCochain_of_ne_left _ _ _ _
      (fun h ↦ hi (Fin.ext h)), comp_zero]
  · simp

/-- Naturality of the Alexander–Whitney diagonal. -/
@[reassoc]
lemma awDiagQ_naturality {K L : SSet.{0}} (f : K ⟶ L) :
    SSet.chainComplexMap f QU ≫ awDiagQ L =
      awDiagQ K ≫ (SSet.chainComplexMap f QU ⊗ₘ SSet.chainComplexMap f QU) := by
  have hdiag : f ≫ lift (𝟙 L) (𝟙 L) = lift (𝟙 K) (𝟙 K) ≫ (f ⊗ₘ f) := by
    ext <;> simp
  rw [awDiagQ, awDiagQ, Category.assoc, Category.assoc]
  erw [((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ QU).inv).naturality_assoc]
  erw [← CategoryTheory.Functor.map_comp_assoc, hdiag, CategoryTheory.Functor.map_comp_assoc]
  rw [SSet.alexanderWhitney_naturality]

/-- The cup product of cochains on a simplex: front face times back face. -/
lemma ιChainComplex_cupCochain_awDiagQ (K : SSet.{0}) (p q n : ℕ) (h : p + q = n)
    (φ : (K.chainComplex QU).X p ⟶ QU) (ψ : (K.chainComplex QU).X q ⟶ QU) (σ : K _⦋n⦌) :
    K.ιChainComplex σ ≫
        TauCeti.ChainComplex.cupCochain ℚ (awDiagQ K) (λ_ QU).hom p q n h φ ψ =
      (λ_ QU).inv ≫ ((K.ιChainComplex (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ) ⊗ₘ
          (K.ιChainComplex (K.map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ ψ)) ≫
        (λ_ QU).hom := by
  rw [TauCeti.ChainComplex.cupCochain_apply, ιChainComplex_awDiagQ_f_tensorCochain K p q n h φ ψ σ]

/-- **The cup product on rational cohomology.** -/
def cupQ (K : SSet.{0}) (p q n : ℕ) (h : p + q = n) : HQ K p →ₗ[ℚ] HQ K q →ₗ[ℚ] HQ K n :=
  TauCeti.ChainComplex.cup ℚ (awDiagQ K) (λ_ QU).hom p q n h

/-- Naturality of the cup product. -/
lemma cupQ_naturality {K L : SSet.{0}} (f : K ⟶ L) (p q n : ℕ) (h : p + q = n)
    (α : HQ L p) (β : HQ L q) :
    cupQ K p q n h (HQmap f p α) (HQmap f q β) = HQmap f n (cupQ L p q n h α β) :=
  TauCeti.ChainComplex.cup_naturality _ (λ_ QU).hom _ _ _ _ (awDiagQ_naturality f) p q n h α β

/-! ### Associativity -/

lemma cupCochain_awDiagQ_assoc (K : SSet.{0}) {p q r m m' n : ℕ} (h₁₂ : p + q = m)
    (h : m + r = n) (h₂₃ : q + r = m') (h' : p + m' = n)
    (φ₁ : (K.chainComplex QU).X p ⟶ QU) (φ₂ : (K.chainComplex QU).X q ⟶ QU)
    (φ₃ : (K.chainComplex QU).X r ⟶ QU) :
    TauCeti.ChainComplex.cupCochain ℚ (awDiagQ K) (λ_ QU).hom m r n h
        (TauCeti.ChainComplex.cupCochain ℚ (awDiagQ K) (λ_ QU).hom p q m h₁₂ φ₁ φ₂) φ₃ =
      TauCeti.ChainComplex.cupCochain ℚ (awDiagQ K) (λ_ QU).hom p m' n h' φ₁
        (TauCeti.ChainComplex.cupCochain ℚ (awDiagQ K) (λ_ QU).hom q r m' h₂₃ φ₂ φ₃) := by
  subst h₁₂ h h₂₃
  refine SSet.chainComplex_hom_ext fun σ => ?_
  simp only [ιChainComplex_cupCochain_awDiagQ, ← Functor.map_comp_apply,
    ← op_comp, TauCeti.SimplexCategory.subinterval_comp_subinterval _ _ _ _ _ _ rfl,
    Nat.zero_add, Nat.add_zero]
  set f₁ : QU ⟶ QU := K.ιChainComplex
    (K.map (SimplexCategory.subinterval 0 p (by omega)).op σ) ≫ φ₁
  set f₂ : QU ⟶ QU := K.ιChainComplex
    (K.map (SimplexCategory.subinterval p q (by omega)).op σ) ≫ φ₂
  set f₃ : QU ⟶ QU := K.ιChainComplex
    (K.map (SimplexCategory.subinterval (p + q) r (by omega)).op σ) ≫ φ₃
  change (λ_ QU).inv ≫ (((λ_ QU).inv ≫ (f₁ ⊗ₘ f₂) ≫ (λ_ QU).hom) ⊗ₘ f₃) ≫ (λ_ QU).hom =
    (λ_ QU).inv ≫ (f₁ ⊗ₘ ((λ_ QU).inv ≫ (f₂ ⊗ₘ f₃) ≫ (λ_ QU).hom)) ≫ (λ_ QU).hom
  have hu : (λ_ QU).inv ≫ (λ_ QU).inv ▷ QU ≫ (α_ QU QU QU).hom =
      (λ_ QU).inv ≫ QU ◁ (λ_ QU).inv := by monoidal
  have hμ : (λ_ QU).hom ▷ QU ≫ (λ_ QU).hom =
      (α_ QU QU QU).hom ≫ QU ◁ (λ_ QU).hom ≫ (λ_ QU).hom := by monoidal
  calc _ = (λ_ QU).inv ≫ (λ_ QU).inv ▷ QU ≫ ((f₁ ⊗ₘ f₂) ⊗ₘ f₃) ≫ (λ_ QU).hom ▷ QU ≫
        (λ_ QU).hom := by
        simp only [← tensorHom_id, tensorHom_comp_tensorHom_assoc, Category.comp_id,
          Category.id_comp]
    _ = (λ_ QU).inv ≫ QU ◁ (λ_ QU).inv ≫ (f₁ ⊗ₘ (f₂ ⊗ₘ f₃)) ≫ QU ◁ (λ_ QU).hom ≫
        (λ_ QU).hom := by
        rw [hμ, associator_naturality_assoc, reassoc_of% hu]
    _ = _ := by
        simp only [← id_tensorHom, tensorHom_comp_tensorHom_assoc, Category.comp_id,
          Category.id_comp]

/-- **Associativity of the cup product.** -/
lemma cupQ_assoc (K : SSet.{0}) {p q r m m' n : ℕ} (h₁₂ : p + q = m) (h : m + r = n)
    (h₂₃ : q + r = m') (h' : p + m' = n) (a : HQ K p) (b : HQ K q) (c : HQ K r) :
    cupQ K m r n h (cupQ K p q m h₁₂ a b) c = cupQ K p m' n h' a (cupQ K q r m' h₂₃ b c) := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  obtain ⟨c, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ r c
  simp only [cupQ, TauCeti.ChainComplex.cup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  simp only [TauCeti.ChainComplex.iCycles_cupCycles]
  exact cupCochain_awDiagQ_assoc K h₁₂ h h₂₃ h' _ _ _

/-! ### Unit -/

/-- The unit cocycle: the constant `0`-cochain with value `1`. -/
def oneCocycleQ (K : SSet.{0}) : (cochQ K).cycles 0 :=
  (cochQ K).moduleCatCyclesMk (K.constCochain (𝟙 QU)) 1 (by simp)
    ((TauCeti.ChainComplex.linearYonedaObj_d_apply 0 1 _).trans
      (K.d_comp_constCochain _))

/-- The unit class `1 ∈ H⁰(K; ℚ)`. -/
def oneQ (K : SSet.{0}) : HQ K 0 := (cochQ K).homologyπ 0 (oneCocycleQ K)

lemma cupCochain_constCochain_left_Q (K : SSet.{0}) {q : ℕ} (h : 0 + q = q)
    (ψ : (K.chainComplex QU).X q ⟶ QU) :
    TauCeti.ChainComplex.cupCochain ℚ (awDiagQ K) (λ_ QU).hom 0 q q h
      (K.constCochain (𝟙 QU)) ψ = ψ := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [ιChainComplex_cupCochain_awDiagQ]
  simp only [SSet.ιChainComplex_constCochain, TauCeti.SimplexCategory.subinterval_zero_eq_id,
    op_id, Functor.map_id_apply]
  rw [id_tensorHom, leftUnitor_naturality, Iso.inv_hom_id_assoc]

lemma cupCochain_constCochain_right_Q (K : SSet.{0}) {p : ℕ} (h : p + 0 = p)
    (φ : (K.chainComplex QU).X p ⟶ QU) :
    TauCeti.ChainComplex.cupCochain ℚ (awDiagQ K) (λ_ QU).hom p 0 p h
      φ (K.constCochain (𝟙 QU)) = φ := by
  refine SSet.chainComplex_hom_ext fun σ => ?_
  rw [ιChainComplex_cupCochain_awDiagQ]
  simp only [SSet.ιChainComplex_constCochain, TauCeti.SimplexCategory.subinterval_zero_eq_id,
    op_id, Functor.map_id_apply]
  rw [tensorHom_id, unitors_equal, rightUnitor_naturality, unitors_inv_equal,
    Iso.inv_hom_id_assoc]

lemma cupQ_one_left (K : SSet.{0}) {q : ℕ} (b : HQ K q) :
    cupQ K 0 q q (zero_add q) (oneQ K) b = b := by
  obtain ⟨b, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ q b
  rw [oneQ, cupQ, TauCeti.ChainComplex.cup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact cupCochain_constCochain_left_Q K _ _

lemma cupQ_one_right (K : SSet.{0}) {p : ℕ} (a : HQ K p) :
    cupQ K p 0 p (add_zero p) a (oneQ K) = a := by
  obtain ⟨a, rfl⟩ := HomologicalComplex.moduleCat_homologyπ_surjective _ p a
  rw [oneQ, cupQ, TauCeti.ChainComplex.cup_homologyπ]
  congr 1
  apply HomologicalComplex.moduleCat_iCycles_injective
  rw [TauCeti.ChainComplex.iCycles_cupCycles]
  erw [HomologicalComplex.iCycles_moduleCatCyclesMk]
  exact cupCochain_constCochain_right_Q K _ _

/-! ### Graded commutativity -/

/-- The Alexander–Whitney diagonal commutes with the Koszul braiding up to homotopy. -/
def awDiagQKoszulHomotopy (K : SSet.{0}) :
    Homotopy (awDiagQ K ≫ (HomologicalComplex.tensorBraiding
        (K.chainComplex QU) (K.chainComplex QU)).hom) (awDiagQ K) :=
  (Homotopy.ofEq (by simp only [awDiagQ, Category.assoc])).trans <|
    ((SSet.alexanderWhitneyKoszulBraidingHomotopy K K QU QU).compLeft
      (((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ QU).inv).app _ ≫
        SSet.chainComplexMap (lift (𝟙 K) (𝟙 K)) (QU ⊗ QU))).trans <|
      Homotopy.ofEq <| by
        have hb : (λ_ QU).inv ≫ (β_ QU QU).hom = (λ_ QU).inv := by
          rw [braiding_tensorUnit_left, Iso.inv_hom_id_assoc, unitors_inv_equal]
        have hc : ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ QU).inv).app K ≫
            ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (β_ QU QU).hom).app K =
            ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map (λ_ QU).inv).app K := by
          have := congrArg (fun φ => NatTrans.app φ K)
            ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).map_comp (λ_ QU).inv (β_ QU QU).hom)
          simp only [NatTrans.comp_app] at this
          rw [← this, hb]
        rw [awDiagQ, Category.assoc]
        erw [NatTrans.naturality_assoc]
        erw [← Functor.map_comp_assoc]
        rw [lift_braiding_hom, reassoc_of% hc]

/-- **Graded commutativity of the cup product.** -/
lemma cupQ_comm (K : SSet.{0}) {p q n : ℕ} (h : p + q = n) (a : HQ K p) (b : HQ K q) :
    cupQ K q p n (by omega) b a = ((-1 : ℤ) ^ (p * q)) • cupQ K p q n h a b := by
  have h1 := _root_.ChainComplex.cup_tensorBraiding_hom (A := K.chainComplex QU)
    (B := K.chainComplex QU) ℚ (awDiagQ K) (λ_ QU).hom h a b
  rw [TauCeti.ChainComplex.cup_eq_of_homotopy _ _ (awDiagQKoszulHomotopy K)] at h1
  have hμ : (β_ QU QU).hom ≫ (λ_ QU).hom = (λ_ QU).hom := by
    rw [braiding_tensorUnit_left, Category.assoc, ← unitors_inv_equal, Iso.inv_hom_id,
      Category.comp_id]
  rw [hμ] at h1
  exact h1

end StableAdams.ConnectiveComplexKTheory
