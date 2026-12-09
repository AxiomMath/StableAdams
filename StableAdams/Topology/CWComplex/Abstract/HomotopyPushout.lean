module

public import StableAdams.Topology.CWComplex.Abstract.DeformationRetractCollapse

@[expose] public section

/-!
# The attachment square is a homotopy pushout

For categorical relative CW pairs `j_i : A_i → B_i` and maps `a_i : A_i → X`, put `A = Σ i, A_i`,
`B = Σ i, B_i`. The ordinary double mapping cylinder is built in two quotient steps:
`N = X ∪_{A × {0}} (A × I)` (`Cyl`), then `M = N ∪_{A × {1}} B` (`DoubleCyl`, the attachment of the
pairs along the top of the cylinder). The actual collapse `q : M → Y = X ∪_A B` is a homotopy
equivalence relative to `X`, and `N` deformation retracts onto `X` rel `X` by
`[p, s] ↦ [p, (1 - t) s]`. The inclusion `N → M` is a closed embedding with the HEP
(`dcInN_isClosedHEP`).
-/

open CategoryTheory Topology Set unitInterval
open StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.Telescope StableAdams.ArithmeticFractureSquare.WeakHausdorffCompactImage StableAdams.ArithmeticFractureSquare.PathModels

noncomputable section

universe u

namespace StableAdams.ArithmeticFractureSquare.CWCat

/-! ### The cylinder `N = X ∪_{A × {0}} (A × I)` -/

section Cyl

variable {ι : Type u} {A : ι → TopCat.{u}} {X : Type u} [TopologicalSpace X]
  (a : ∀ i, C(A i, X))

/-- The bottom `A × {0}` of the cylinder `A × I`, `A = Σ i, A_i`. -/
abbrev cylBot (A : ι → TopCat.{u}) : Set ((Σ i, A i) × I) := {p | p.2 = 0}

/-- The attaching map `A × {0} → X`, `(p, 0) ↦ a p`. -/
def cylBotMap (a : ∀ i, C(A i, X)) : C(cylBot A, X) :=
  ⟨fun p => a p.1.1.1 p.1.1.2,
    (continuous_sigma (fun i => (a i).continuous) :
      Continuous fun q : Σ i, A i => a q.1 q.2).comp (continuous_fst.comp continuous_subtype_val)⟩

/-- **The cylinder** `N = X ∪_{A × {0}} (A × I)`. -/
abbrev Cyl : Type u := NDR.Pushout (cylBotMap a)

/-- The point `[p, s]` of the cylinder. -/
def cylPt (p : Σ i, A i) (s : I) : Cyl a := Pushout.inB (cylBotMap a) (p, s)

theorem cylPt_zero (p : Σ i, A i) : cylPt a p 0 = Pushout.inX (cylBotMap a) (a p.1 p.2) :=
  Pushout.inB_eq_inX (f := cylBotMap a) ⟨(p, 0), rfl⟩

/-- The retraction `N → X`, `[p, s] ↦ a p`. -/
def cylRetr : C(Cyl a, X) :=
  ⟨Pushout.desc (fun q => a q.1.1 q.1.2) id fun _ => rfl,
    Pushout.continuous_of ((continuous_sigma (fun i => (a i).continuous) :
      Continuous fun q : Σ i, A i => a q.1 q.2).comp continuous_fst) continuous_id⟩

theorem continuous_cylMul : Continuous fun q : I × I => σ q.1 * q.2 :=
  continuous_induced_rng.2 (by
    change Continuous fun q : I × I => ((σ q.1 : I) : ℝ) * (q.2 : ℝ)
    fun_prop)

theorem cylDefo_compat (t : I) (s : cylBot A) :
    Pushout.inB (cylBotMap a) (s.1.1, σ t * s.1.2) = Pushout.inX (cylBotMap a) (cylBotMap a s) := by
  obtain ⟨⟨p, s⟩, hs⟩ := s
  change s = 0 at hs
  subst hs
  rw [mul_zero]
  exact cylPt_zero a p

/-- The deformation `N × I → N`: `[p, s] ↦ [p, (1 - t) s]`, fixed on `X`. -/
def cylDefoMap : C(Cyl a × I, Cyl a) :=
  ⟨fun q => Pushout.desc (fun p => Pushout.inB (cylBotMap a) (p.1, σ q.2 * p.2))
      (Pushout.inX (cylBotMap a)) (cylDefo_compat a q.2) q.1,
    Pushout.continuous_prod_of
      ((Pushout.inB (cylBotMap a)).continuous.comp (continuous_fst.fst.prodMk
        (continuous_cylMul.comp (continuous_snd.prodMk continuous_fst.snd))))
      ((Pushout.inX (cylBotMap a)).continuous.comp continuous_fst)⟩

theorem cylDefoMap_pt (p : Σ i, A i) (s t : I) :
    cylDefoMap a (cylPt a p s, t) = cylPt a p (σ t * s) := rfl

theorem cylDefoMap_base (x : X) (t : I) :
    cylDefoMap a (Pushout.inX (cylBotMap a) x, t) = Pushout.inX (cylBotMap a) x := rfl

/-- **`N` deformation retracts onto `X`, fixed on `X`.** -/
def cylDR : DefRetract X (Cyl a) where
  incl := Pushout.inX (cylBotMap a)
  retr := cylRetr a
  defo :=
    { toFun := fun q => cylDefoMap a (q.2, q.1)
      continuous_toFun := (cylDefoMap a).continuous.comp continuous_swap
      map_zero_left := fun n => by
        induction n using Pushout.ind with
        | hB p =>
          change cylPt a p.1 (σ 0 * p.2) = cylPt a p.1 p.2
          rw [symm_zero, one_mul]
        | hX x => rfl
      map_one_left := fun n => by
        induction n using Pushout.ind with
        | hB p =>
          change cylPt a p.1 (σ 1 * p.2) = Pushout.inX (cylBotMap a) (a p.1.1 p.1.2)
          rw [symm_one, zero_mul, cylPt_zero]
        | hX x => rfl
      prop' := fun t => by
        rintro _ ⟨x, rfl⟩
        rfl }
  retr_incl _ := rfl
  retr_defo t n := by
    induction n using Pushout.ind with
    | hB p => rfl
    | hX x => rfl

theorem cylDR_defo_pt (t : I) (p : Σ i, A i) (s : I) :
    (cylDR a).defo (t, cylPt a p s) = cylPt a p (σ t * s) := rfl

/-- The top `A_i → N`, `z ↦ [z, 1]`. -/
def cylTop (i : ι) : C(A i, Cyl a) :=
  (Pushout.inB (cylBotMap a)).comp
    ((ContinuousMap.mk (fun z : A i => (⟨i, z⟩ : Σ k, A k))
      (@continuous_sigmaMk ι (fun k => A k) _ i)).prodMk (ContinuousMap.const _ 1))

theorem cylTop_apply (i : ι) (z : A i) : cylTop a i z = cylPt a ⟨i, z⟩ 1 := rfl

theorem cylRetr_cylTop (i : ι) (z : A i) : (cylDR a).retr (cylTop a i z) = a i z := rfl

end Cyl

/-! ### The double mapping cylinder and the collapse -/

section DoubleCyl

variable {ι : Type u} {A B : ι → TopCat.{u}} {j : ∀ i, A i ⟶ B i}
  (c : ∀ i, TopCat.RelativeCWComplex (j i))
  {X : Type u} [TopologicalSpace X] (a : ∀ i, C(A i, X))

local notation "hj" => isEmbedding_of_relCW c

/-- **The double mapping cylinder** `M = X ∪_{A × {0}} (A × I) ∪_{A × {1}} B`. -/
abbrev DoubleCyl : Type u := CatAttach hj (cylTop a)

/-- `N → M`. -/
abbrev dcInN : C(Cyl a, DoubleCyl c a) := catInBase hj (cylTop a)

/-- `X → M`. -/
def dcInX : C(X, DoubleCyl c a) := genInX c (cylDR a) (cylTop a)

/-- **The collapse** `q : M → Y`. -/
def dcCollapse : C(DoubleCyl c a, CatAttach hj a) :=
  genCollapse c a (cylDR a) (cylTop a) (cylRetr_cylTop a)

/-- **The HEP extension** `h_i : B_i × I → M`. -/
def dcExt (i : ι) : C(B i × I, DoubleCyl c a) := genExt c (cylDR a) (cylTop a) i

/-- **The inverse** `r : Y → M`. -/
def dcInv : C(CatAttach hj a, DoubleCyl c a) :=
  genInv c a (cylDR a) (cylTop a) (cylRetr_cylTop a)

/-- **The homotopy** `1_Y ≃ q r` rel `X`. -/
def dcRightHomotopy : ContinuousMap.HomotopyRel (ContinuousMap.id (CatAttach hj a))
    ((dcCollapse c a).comp (dcInv c a)) (range (catInBase hj a)) :=
  genRightHomotopy c a (cylDR a) (cylTop a) (cylRetr_cylTop a)

/-- **The homotopy** `1_M ≃ r q` rel `X`. -/
def dcLeftHomotopy : ContinuousMap.HomotopyRel (ContinuousMap.id (DoubleCyl c a))
    ((dcInv c a).comp (dcCollapse c a)) (range (dcInX c a)) :=
  genLeftHomotopy c a (cylDR a) (cylTop a) (cylRetr_cylTop a)

/-- **The collapse is a homotopy equivalence** `M ≃ Y`. -/
def dcHomotopyEquiv : ContinuousMap.HomotopyEquiv (DoubleCyl c a) (CatAttach hj a) :=
  genHomotopyEquiv c a (cylDR a) (cylTop a) (cylRetr_cylTop a)

/-- The formulas of the construction. -/
theorem dc_formulas :
    (dcCollapse c a).comp (dcInX c a) = catInBase hj a ∧
    (dcInv c a).comp (catInBase hj a) = dcInX c a ∧
    (∀ n, dcCollapse c a (dcInN c a n) = catInBase hj a (cylRetr a n)) ∧
    (∀ i b, dcCollapse c a (catInCell hj (cylTop a) i b) = catInCell hj a i b) ∧
    (∀ i b, dcExt c a i (b, 0) = catInCell hj (cylTop a) i b) ∧
    (∀ i z t, dcExt c a i (j i z, t) = dcInN c a (cylPt a ⟨i, z⟩ (σ t))) ∧
    (∀ i b, dcInv c a (catInCell hj a i b) = dcExt c a i (b, 1)) ∧
    (∀ t x, dcRightHomotopy c a (t, catInBase hj a x) = catInBase hj a x) ∧
    (∀ t i b, dcRightHomotopy c a (t, catInCell hj a i b) = dcCollapse c a (dcExt c a i (b, t))) ∧
    (∀ t x, dcLeftHomotopy c a (t, dcInX c a x) = dcInX c a x) ∧
    (∀ t i b, dcLeftHomotopy c a (t, catInCell hj (cylTop a) i b) = dcExt c a i (b, t)) ∧
    (∀ t p s, dcLeftHomotopy c a (t, dcInN c a (cylPt a p s)) = dcInN c a (cylPt a p (σ t * s))) ∧
    (dcHomotopyEquiv c a).toFun = dcCollapse c a ∧ (dcHomotopyEquiv c a).invFun = dcInv c a :=
  ⟨genCollapse_comp_inX c a _ _ _, rfl, fun _ => rfl, fun _ _ => rfl,
    fun i b => genExt_zero c _ _ i b,
    fun i z t => by
      rw [dcExt, genExt_j, cylTop_apply, cylDR_defo_pt, mul_one],
    fun _ _ => rfl, fun _ _ => rfl, fun _ _ _ => rfl,
    fun t x => (dcLeftHomotopy c a).eq_fst t ⟨x, rfl⟩, fun _ _ _ => rfl, fun _ _ _ => rfl,
    rfl, rfl⟩

/-- `N → M` is a closed embedding with the HEP, and `N` is a closed HEP subspace of `M`. -/
theorem dcInN_isClosedHEP.{w} :
    IsClosedEmbedding (dcInN c a) ∧ HasHEP.{w} (dcInN c a) ∧ IsClosedHEP.{w} (range (dcInN c a)) :=
  catInBase_isClosedHEP.{u, w} c (cylTop a)

end DoubleCyl

end StableAdams.ArithmeticFractureSquare.CWCat
