module

public import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.CupPower
public import StableAdams.AlgebraicTopology.ClassifyingSpace.Torus.RationalHomology
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.AlgebraicTopology.ClassifyingSpace.Circle.RationalHomology
import StableAdams.AlgebraicTopology.SimplicialSet.Cohomology.Kunneth
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The rational cohomology ring of the selected circle bar

`H^*(B_sing S¹; ℚ) = ℚ[x]` with `x ∈ H²`: every cup power `xᵏ` is nonzero, so it spans the
one-dimensional `H^{2k}`, and odd cohomology vanishes.

The multiplication `S¹ × S¹ → S¹` induces `m : B S¹ × B S¹ → B S¹` (through the product isomorphism
of selected bars), and `m^* x = pr₁^* x + pr₂^* x`, tested on the homology classes `ι₁_* c`, `ι₂_* c`
of the two coordinate inclusions (which span `H₂(B S¹ × B S¹; ℚ)` by the Künneth rank count).
By the binomial formula, `⟨xᵏ⁺¹, m_*(c × d)⟩ = (k + 1) ⟨x, c⟩ ⟨xᵏ, d⟩`, which gives `xᵏ ≠ 0` by
induction.
-/

noncomputable section

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory HomologicalComplex Opposite
  Finset
open scoped Simplicial TensorProduct

namespace StableAdams.ConnectiveComplexKTheory

attribute [local instance] hasFiniteCoproducts_of_hasCoproducts
attribute [local instance] HasFiniteBiproducts.of_hasFiniteCoproducts

/-- The selected circle bar. -/
abbrev SB : SSet.{0} := singBar Circle

instance finite_HoQ_SB (n : ℕ) : Module.Finite ℚ (HoQ SB n) := finite_ratH_circleBar n

theorem finrank_HoQ_SB (n : ℕ) : Module.finrank ℚ (HoQ SB n) = if Even n then 1 else 0 :=
  finrank_ratH_circleBar n

/-- Cohomology classes are determined by their Kronecker pairings. -/
lemma cohomology_ext_of_pairQ {K : SSet.{0}} {n : ℕ} {α β : HQ K n}
    (h : ∀ a, pairQ α a = pairQ β a) : α = β :=
  (kronQ K n).injective (ModuleCat.hom_ext (LinearMap.ext h))

/-- The selected bar of the trivial torus (a point). -/
abbrev PT : SSet.{0} := singBar (TorusN 0)

lemma HQ_PT_eq_zero {n : ℕ} (hn : n ≠ 0) (α : HQ PT n) : α = 0 := by
  have h0 : Module.finrank ℚ (HoQ PT n) = 0 := by
    have := finrank_ratH_torusBar_zero n
    rw [ite_eq_right hn] at this
    exact this
  have : Subsingleton (HoQ PT n) := by
    have : Module.Finite ℚ (HoQ PT n) := finite_ratH_torusBar 0 n
    exact (Module.finrank_eq_zero_iff_of_free ℚ _).1 h0
  refine cohomology_ext_of_pairQ fun a => ?_
  rw [Subsingleton.elim a 0, pairQ, pairQ, map_zero, map_zero]

theorem continuous_one_hom {A B : Type} [Monoid A] [Monoid B] [TopologicalSpace A]
    [TopologicalSpace B] : Continuous (⇑(1 : A →* B)) :=
  continuous_const.congr fun x => (MonoidHom.one_apply x).symm

/-- The constant self-map of the circle bar, induced by the trivial homomorphism. -/
abbrev cstSB : SB ⟶ SB := singBarMap (1 : Circle →* Circle) continuous_one_hom

lemma cstSB_eq : cstSB = singBarMap (1 : Circle →* TorusN 0) continuous_one_hom ≫
    singBarMap (1 : TorusN 0 →* Circle) continuous_one_hom :=
  (singBarMap_congr (by ext; rfl) _ _).trans (singBarMap_comp _ _ _ _)

lemma HQmap_cstSB {n : ℕ} (hn : n ≠ 0) (α : HQ SB n) : HQmap cstSB n α = 0 := by
  rw [cstSB_eq, HQmap_comp, ConcreteCategory.comp_apply, HQ_PT_eq_zero hn (HQmap _ n α), map_zero]

/-! ### Multiplication and coordinate inclusions -/

/-- The multiplication homomorphism of the circle. -/
def mulCirc : Circle × Circle →* Circle := (MonoidHom.fst Circle Circle) * (MonoidHom.snd Circle Circle)

theorem continuous_mulCirc : Continuous mulCirc := continuous_fst.mul continuous_snd

/-- The multiplication of the circle bar, through the product isomorphism. -/
def multSB : SB ⊗ SB ⟶ SB := inv prodBarMap ≫ singBarMap mulCirc continuous_mulCirc

/-- The first coordinate inclusion `s ↦ (s, *)`. -/
def incl1 : SB ⟶ SB ⊗ SB := lift (𝟙 SB) cstSB

/-- The second coordinate inclusion `s ↦ (*, s)`. -/
def incl2 : SB ⟶ SB ⊗ SB := lift cstSB (𝟙 SB)

lemma lift_singBarMap_eq {f g : Circle →* Circle} (hf : Continuous f) (hg : Continuous g) :
    lift (singBarMap f hf) (singBarMap g hg) =
      singBarMap (f.prod g) (by exact hf.prodMk hg) ≫ prodBarMap := by
  apply CartesianMonoidalCategory.hom_ext
  · rw [lift_fst, Category.assoc, prodBarMap, lift_fst]
    exact (singBarMap_congr (MonoidHom.fst_comp_prod f g).symm hf _).trans
      (singBarMap_comp _ _ _ _)
  · rw [lift_snd, Category.assoc, prodBarMap, lift_snd]
    exact (singBarMap_congr (MonoidHom.snd_comp_prod f g).symm hg _).trans
      (singBarMap_comp _ _ _ _)

lemma incl1_eq : incl1 = singBarMap ((MonoidHom.id Circle).prod 1)
    (by exact continuous_id.prodMk continuous_one_hom) ≫ prodBarMap := by
  have := lift_singBarMap_eq (f := MonoidHom.id Circle) (g := 1) continuous_id continuous_one_hom
  rw [singBarMap_id] at this
  exact this

lemma incl2_eq : incl2 = singBarMap ((1 : Circle →* Circle).prod (MonoidHom.id Circle))
    (by exact continuous_one_hom.prodMk continuous_id) ≫ prodBarMap := by
  have := lift_singBarMap_eq (f := 1) (g := MonoidHom.id Circle) continuous_one_hom continuous_id
  rw [singBarMap_id] at this
  exact this

lemma incl1_multSB : incl1 ≫ multSB = 𝟙 SB := by
  rw [incl1_eq, multSB, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (singBarMap_comp _ _ _ _).symm.trans
    ((singBarMap_congr (by ext; simp [mulCirc]) _ continuous_id).trans singBarMap_id)

lemma incl2_multSB : incl2 ≫ multSB = 𝟙 SB := by
  rw [incl2_eq, multSB, Category.assoc, IsIso.hom_inv_id_assoc]
  exact (singBarMap_comp _ _ _ _).symm.trans
    ((singBarMap_congr (by ext; simp [mulCirc]) _ continuous_id).trans singBarMap_id)

/-! ### Generators -/

/-- Push-forward on rational homology. -/
abbrev HoMap {K L : SSet.{0}} (f : K ⟶ L) (n : ℕ) : HoQ K n ⟶ HoQ L n :=
  homologyMap (SSet.chainComplexMap f QU) n

lemma HoMap_comp {K L M : SSet.{0}} (f : K ⟶ L) (g : L ⟶ M) (n : ℕ) :
    HoMap (f ≫ g) n = HoMap f n ≫ HoMap g n := by
  rw [HoMap, HoMap, HoMap, ← homologyMap_comp]
  congr 1
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj QU).map_comp f g

lemma HoMap_id (K : SSet.{0}) (n : ℕ) : HoMap (𝟙 K) n = 𝟙 _ := by
  rw [HoMap, ← homologyMap_id]
  congr 1
  exact ((SSet.chainComplexFunctor (ModuleCat.{0} ℚ)).obj QU).map_id K

lemma exists_ne_zero_HoQ_SB (k : ℕ) : ∃ c : HoQ SB (2 * k), c ≠ 0 := by
  rw [← Module.finrank_pos_iff_exists_ne_zero (R := ℚ), finrank_HoQ_SB, ite_eq_left (even_two_mul k)]
  exact one_pos

/-- A nonzero class `c_k ∈ H_{2k}(B S¹; ℚ)`. -/
def cSB (k : ℕ) : HoQ SB (2 * k) := (exists_ne_zero_HoQ_SB k).choose

lemma cSB_ne_zero (k : ℕ) : cSB k ≠ 0 := (exists_ne_zero_HoQ_SB k).choose_spec

lemma exists_pairQ_eq_one {K : SSet.{0}} {n : ℕ} {c : HoQ K n} (hc : c ≠ 0) :
    ∃ α : HQ K n, pairQ α c = 1 := by
  obtain ⟨f, hf⟩ := Module.Projective.exists_dual_ne_zero ℚ hc
  let g : Module.Dual ℚ (HoQ K n) := (f c)⁻¹ • f
  let φ : HoQ K n ⟶ QU := ModuleCat.ofHom (X := HoQ K n) (Y := QU) g
  refine ⟨(kronQ K n).symm φ, ?_⟩
  rw [pairQ, LinearEquiv.apply_symm_apply]
  change (f c)⁻¹ * f c = 1
  exact inv_mul_cancel₀ hf

/-- **The generator `x ∈ H²(B S¹; ℚ)`**, normalized by `⟨x, c₁⟩ = 1`. -/
def xSB : HQ SB 2 := (exists_pairQ_eq_one (cSB_ne_zero 1)).choose

lemma pairQ_xSB : pairQ xSB (cSB 1) = 1 := (exists_pairQ_eq_one (cSB_ne_zero 1)).choose_spec

/-- A vertex class `c₀ ∈ H₀`, with `⟨1, c₀⟩ = 1`. -/
lemma exists_pairQ_oneQ (K : SSet.{0}) (v : K _⦋0⦌) : ∃ c : HoQ K 0, pairQ (oneQ K) c = 1 := by
  let z : (K.chainComplex QU).cycles 0 :=
    (K.chainComplex QU).moduleCatCyclesMk ((K.ιChainComplex (R := QU) v).hom (1 : ℚ)) 0 (by simp)
      (by rw [HomologicalComplex.shape _ 0 0 (by simp)]; rfl)
  refine ⟨(K.chainComplex QU).homologyπ 0 z, ?_⟩
  rw [pairQ, kronQ, TauCeti.ChainComplex.kroneckerEquiv_apply, oneQ]
  have := ConcreteCategory.congr_hom
    (TauCeti.ChainComplex.kronecker_homologyπ (X := K.chainComplex QU) (k := ℚ) (Y := QU) 0
      (oneCocycleQ K)) z
  simp only [ConcreteCategory.comp_apply] at this
  rw [this]
  have hz : (K.chainComplex QU).iCycles 0 z = (K.ιChainComplex (R := QU) v).hom 1 :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  have hc : ((cochQ K).iCycles 0 (oneCocycleQ K) : (K.chainComplex QU).X 0 ⟶ QU) =
      K.constCochain (𝟙 QU) :=
    HomologicalComplex.iCycles_moduleCatCyclesMk _ _ _ _ _ _
  change ((cochQ K).iCycles 0 (oneCocycleQ K) : (K.chainComplex QU).X 0 ⟶ QU).hom
    ((K.chainComplex QU).iCycles 0 z) = 1
  rw [hz, hc]
  change (K.ιChainComplex (R := QU) v ≫ K.constCochain (𝟙 QU)).hom (1 : ℚ) = 1
  rw [SSet.ιChainComplex_constCochain]
  rfl

/-! ### Linearity of the pairing in the homology variable -/

lemma pairQ_add_right {K : SSet.{0}} {n : ℕ} (α : HQ K n) (a b : HoQ K n) :
    pairQ α (a + b) = pairQ α a + pairQ α b := by
  rw [pairQ, pairQ, pairQ, map_add]

lemma pairQ_smul_right {K : SSet.{0}} {n : ℕ} (α : HQ K n) (r : ℚ) (a : HoQ K n) :
    pairQ α (r • a) = r * pairQ α a := by
  rw [pairQ, pairQ, map_smul]
  rfl

lemma pairQ_zero_right {K : SSet.{0}} {n : ℕ} (α : HQ K n) : pairQ α (0 : HoQ K n) = 0 := by
  rw [pairQ, map_zero]

lemma pairQ_HQmap_comp {K L M : SSet.{0}} (f : K ⟶ L) (g : L ⟶ M) {n : ℕ} (α : HQ M n)
    (a : HoQ K n) : pairQ (HQmap f n (HQmap g n α)) a = pairQ (HQmap (f ≫ g) n α) a := by
  rw [HQmap_comp, ConcreteCategory.comp_apply]

/-! ### Additivity: `m^* x = pr₁^* x + pr₂^* x` -/

/-- `pr₁^* x`. -/
abbrev ASB : HQ (SB ⊗ SB) 2 := HQmap (fst SB SB) 2 xSB
/-- `pr₂^* x`. -/
abbrev BSB : HQ (SB ⊗ SB) 2 := HQmap (snd SB SB) 2 xSB

/-- `ι₁_* c₁`. -/
abbrev e1SB : HoQ (SB ⊗ SB) 2 := HoMap incl1 2 (cSB 1)
/-- `ι₂_* c₁`. -/
abbrev e2SB : HoQ (SB ⊗ SB) 2 := HoMap incl2 2 (cSB 1)

lemma pairQ_push {K L : SSet.{0}} (f : K ⟶ L) {n : ℕ} (α : HQ L n) (a : HoQ K n) :
    pairQ α (HoMap f n a) = pairQ (HQmap f n α) a := (pairQ_naturality f α a).symm

lemma pairQ_ASB_e1 : pairQ ASB e1SB = 1 := by
  rw [pairQ_push, pairQ_HQmap_comp, incl1, lift_fst, HQmap_id]; exact pairQ_xSB

lemma pairQ_BSB_e1 : pairQ BSB e1SB = 0 := by
  rw [pairQ_push, pairQ_HQmap_comp, incl1, lift_snd, HQmap_cstSB (by norm_num), pairQ_zero_left]

lemma pairQ_ASB_e2 : pairQ ASB e2SB = 0 := by
  rw [pairQ_push, pairQ_HQmap_comp, incl2, lift_fst, HQmap_cstSB (by norm_num), pairQ_zero_left]

lemma pairQ_BSB_e2 : pairQ BSB e2SB = 1 := by
  rw [pairQ_push, pairQ_HQmap_comp, incl2, lift_snd, HQmap_id]; exact pairQ_xSB

lemma pairQ_mult_e1 : pairQ (HQmap multSB 2 xSB) e1SB = 1 := by
  rw [pairQ_push, pairQ_HQmap_comp, incl1_multSB, HQmap_id]; exact pairQ_xSB

lemma pairQ_mult_e2 : pairQ (HQmap multSB 2 xSB) e2SB = 1 := by
  rw [pairQ_push, pairQ_HQmap_comp, incl2_multSB, HQmap_id]; exact pairQ_xSB

instance : Module.Finite ℚ (HoQ (SB ⊗ SB) 2) := finite_ratH_tensor SB SB 2

lemma finrank_HoQ_SBSB_two : Module.finrank ℚ (HoQ (SB ⊗ SB) 2) = 2 := by
  have := finrank_ratH_tensor SB SB 2
  change Module.finrank ℚ (HoQ (SB ⊗ SB) 2) = _ at this
  rw [this]
  simp only [finrank_ratH_circleBar]
  decide

lemma linearIndependent_e : LinearIndependent ℚ ![e1SB, e2SB] := by
  rw [LinearIndependent.pair_iff]
  intro s t hst
  have h1 := congrArg (pairQ ASB) hst
  have h2 := congrArg (pairQ BSB) hst
  rw [pairQ_add_right, pairQ_smul_right, pairQ_smul_right, pairQ_ASB_e1, pairQ_ASB_e2,
    pairQ_zero_right] at h1
  rw [pairQ_add_right, pairQ_smul_right, pairQ_smul_right, pairQ_BSB_e1, pairQ_BSB_e2,
    pairQ_zero_right] at h2
  constructor <;> linarith

lemma span_e : Submodule.span ℚ (Set.range ![e1SB, e2SB]) = ⊤ :=
  linearIndependent_e.span_eq_top_of_card_eq_finrank (by rw [Fintype.card_fin, finrank_HoQ_SBSB_two])

/-- **Additivity of the generator**: `m^* x = pr₁^* x + pr₂^* x`. -/
theorem HQmap_multSB_xSB : HQmap multSB 2 xSB = ASB + BSB := by
  refine cohomology_ext_of_pairQ fun a => ?_
  have ha : a ∈ Submodule.span ℚ (Set.range ![e1SB, e2SB]) := by rw [span_e]; trivial
  induction ha using Submodule.span_induction with
  | mem y hy =>
    obtain ⟨i, rfl⟩ := hy
    fin_cases i
    · simp only [Fin.zero_eta, Fin.isValue, Matrix.cons_val_zero]
      rw [pairQ_add_left, pairQ_mult_e1, pairQ_ASB_e1, pairQ_BSB_e1, add_zero]
    · simp only [Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_fin_one]
      rw [pairQ_add_left, pairQ_mult_e2, pairQ_ASB_e2, pairQ_BSB_e2, zero_add]
  | zero => rw [pairQ_zero_right, pairQ_zero_right]
  | add x y _ _ hx hy => rw [pairQ_add_right, pairQ_add_right, hx, hy]
  | smul r x _ hx => rw [pairQ_smul_right, pairQ_smul_right, hx]

/-! ### The cup powers of `x` are nonzero -/

lemma cupPow_one_eq (K : SSet.{0}) (A : HQ K 2) : cupPow K A 1 = A := by
  rw [cupPow_succ, cupPow_zero]
  exact cupQ_one_right K A

/-- **The crux**: `⟨xᵏ, d_k⟩ ≠ 0` for suitable homology classes `d_k`. -/
theorem exists_pairQ_cupPow_xSB_ne_zero (k : ℕ) :
    ∃ d : HoQ SB (2 * k), pairQ (cupPow SB xSB k) d ≠ 0 := by
  induction k with
  | zero =>
    obtain ⟨c, hc⟩ := exists_pairQ_oneQ SB ((barCat Circle).singBase PUnit.unit (op ⦋0⦌))
    exact ⟨c, by rw [cupPow_zero, hc]; norm_num⟩
  | succ k ih =>
    obtain ⟨d, hd⟩ := ih
    let z : HoQ (SB ⊗ SB) (2 * (k + 1)) := crossHo (by ring : 2 * 1 + 2 * k = 2 * (k + 1)) (cSB 1) d
    refine ⟨HoMap multSB (2 * (k + 1)) z, ?_⟩
    rw [pairQ_push, HQmap_cupPow, HQmap_multSB_xSB, cupPow_add, pairQ_sum_left,
      Finset.sum_eq_single (1, k)]
    · rw [pairQ_smul_left, mixTerm_of_eq _ _ _ (by omega : 1 + k = k + 1)]
      rw [← HQmap_cupPow, ← HQmap_cupPow]
      have hz := pairQ_cross (K := SB) (L := SB) (by ring : 2 * 1 + 2 * k = 2 * (k + 1))
        (cupPow SB xSB 1) (cupPow SB xSB k) (cSB 1) d
      erw [hz]
      rw [cupPow_one_eq, pairQ_xSB, one_mul, Nat.choose_one_right]
      have : ((k + 1 : ℕ) : ℚ) ≠ 0 := by positivity
      exact mul_ne_zero this hd
    · intro x hx hne
      have hx' := Finset.mem_antidiagonal.1 hx
      have h1 : x.1 ≠ 1 := by
        intro h; apply hne; ext <;> simp [h] <;> omega
      rw [pairQ_smul_left, mixTerm_of_eq _ _ _ hx', ← HQmap_cupPow, ← HQmap_cupPow]
      have hz := pairQ_cross_of_ne (K := SB) (L := SB) (p := 2 * x.1) (q := 2 * x.2)
        (p' := 2 * 1) (q' := 2 * k) (n := 2 * (k + 1)) (by omega) (by ring) (by omega)
        (cupPow SB xSB x.1) (cupPow SB xSB x.2) (cSB 1) d
      erw [hz]
      rw [mul_zero]
    · intro h
      exact absurd (Finset.mem_antidiagonal.2 (by simp; omega)) h

/-! ### The cohomology ring -/

end StableAdams.ConnectiveComplexKTheory
