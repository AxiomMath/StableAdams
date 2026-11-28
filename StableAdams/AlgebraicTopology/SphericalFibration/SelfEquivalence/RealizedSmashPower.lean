module

public import StableAdams.AlgebraicTopology.SphericalFibration.SelfEquivalence.SmashPowerLaws
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Smash.Homeomorph
public import StableAdams.Topology.Homotopy.Cofibration.CompactlyGenerated
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized smash powers `Vᵢ = |F_X(i)|` and their realized tensor

For a pointed simplicial set `X`, `Vᵢ = |F_X(i)|` based at the realized basepoint. The realized
tensor `tV : Vᵢ × Vⱼ → V_{i+j}` is the realization of the original structure map
`F_X(i) × F_X(j) → F_X(i + j)` composed with the inverse of the CGWH product comparison
`|K × M| ≃ₜ k(|K| × |M|)`; it is continuous out of the k-product.

* `tV_simplex`: on characteristic representatives `tV [a, t] [b, t] = [a ⊗ b, t]`;
* the graded associativity, unit and collapse laws and the block exchange `rswap`, all from the
  simplicial identities through common characteristic representatives;
* `e0 j : |F_X(0 + j)| ≃ₜ |F_X(j)|` with `e0 (tV x y) = y` (zero rank: the cartesian unit, not `S⁰`);
* **the positive-power realization–smash binding** `eP i j : |F_X(i+1+(j+1))| ≃ₜ |F_X(i+1)| ∧ |F_X(j+1)|`:
  the realized block-concatenation isomorphism followed by
  `StableAdams.GammaSpaceHomotopyTheory.PtSSet.realizationSmashHomeo`, with `eP (tV x y) = [x, y]` (the actual quotient map).
-/

open CategoryTheory Simplicial Opposite Topology MonoidalCategory

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.ContData

universe u

open StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.SmashPow StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
  StableAdams.GammaSpaceHomotopyTheory.ProdSimplex

variable (X : SmashPow.PtSSet.{u})

/-- `Vᵢ = |F_X(i)|`. -/
abbrev RV (i : ℕ) : Type u := SSet.toTop.obj (toSSet.obj (FX X i))

/-- The basepoint of `Vᵢ`. -/
abbrev rpt (i : ℕ) : RV X i := realBase (FX X i)

/-- The structure maps as maps of underlying simplicial sets out of the product. -/
def mulSS (i j : ℕ) : toSSet.obj (FX X i) ⊗ toSSet.obj (FX X j) ⟶ toSSet.obj (FX X (i + j)) where
  app U := TypeCat.ofHom fun p => mul (X := X) p.1 p.2
  naturality U V θ := by
    ext p
    exact mul_natural θ p.1 p.2

/-- A pair as a point of the k-product. -/
def kpair {A B : Type u} [TopologicalSpace A] [TopologicalSpace B] (x : A) (y : B) : StableAdams.GammaSpaceHomotopyTheory.KSpace (A × B) :=
  (x, y)

/-- **The realized tensor** `Vᵢ × Vⱼ → V_{i+j}`. -/
def tV {i j : ℕ} (x : RV X i) (y : RV X j) : RV X (i + j) :=
  SSet.toTop.map (mulSS X i j) ((cgwhProductHomeo _ _).symm (kpair x y))

/-- **The realized tensor is continuous out of the k-product.** -/
theorem continuous_tV (i j : ℕ) :
    Continuous fun p : StableAdams.SectionedFibrationClassification.KSpace (RV X i × RV X j) =>
      tV X (show RV X i × RV X j from p).1 (show RV X i × RV X j from p).2 :=
  (SSet.toTop.map (mulSS X i j)).hom.continuous.comp (cgwhProductHomeo _ _).symm.continuous

variable {X}

/-! ### Characteristic representatives -/

lemma symm_simplex_pair {K M : SSet.{u}} {n : ℕ} (a : K _⦋n⦌) (b : M _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    (cgwhProductHomeo K M).symm (kpair (simplex a t) (simplex b t)) =
      simplex (show (K ⊗ M) _⦋n⦌ from (a, b)) t := by
  apply (cgwhProductHomeo K M).symm_apply_eq.2
  change _ = (cgwhProductHomeo K M (simplex (show (K ⊗ M) _⦋n⦌ from (a, b)) t) : SSet.toTop.obj K × SSet.toTop.obj M)
  rw [cgwhProductHomeo_apply, coord_simplex]
  rfl

/-- **Common representatives of pairs.** -/
lemma pair_rep {K M : SSet.{u}} (x : SSet.toTop.obj K) (y : SSet.toTop.obj M) :
    ∃ (n : ℕ) (a : K _⦋n⦌) (b : M _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))),
      x = simplex a t ∧ y = simplex b t := by
  obtain ⟨n, s, t, hs⟩ := exists_simplex ((cgwhProductHomeo K M).symm (kpair x y))
  have h : (cgwhProductHomeo K M (simplex s t) : SSet.toTop.obj K × SSet.toTop.obj M) = (x, y) := by
    rw [hs, Homeomorph.apply_symm_apply]; rfl
  rw [cgwhProductHomeo_apply, coord_simplex] at h
  exact ⟨n, s.1, s.2, t, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm⟩

/-- **Common representatives of triples.** -/
lemma triple_rep {K L M : SSet.{u}} (x : SSet.toTop.obj K) (y : SSet.toTop.obj L) (z : SSet.toTop.obj M) :
    ∃ (n : ℕ) (a : K _⦋n⦌) (b : L _⦋n⦌) (c : M _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))),
      x = simplex a t ∧ y = simplex b t ∧ z = simplex c t := by
  obtain ⟨n, p, c, t, hp, hc⟩ :=
    pair_rep (K := K ⊗ L) (M := M) ((cgwhProductHomeo K L).symm (kpair x y)) z
  have h : (cgwhProductHomeo K L (simplex p t) : SSet.toTop.obj K × SSet.toTop.obj L) = (x, y) := by
    rw [← hp, Homeomorph.apply_symm_apply]; rfl
  rw [cgwhProductHomeo_apply, coord_simplex] at h
  exact ⟨n, p.1, p.2, c, t, (congrArg Prod.fst h).symm, (congrArg Prod.snd h).symm, hc⟩

/-- The structure map on simplices of the underlying simplicial sets. -/
abbrev mulS {i j n : ℕ} (a : (toSSet.obj (FX X i)) _⦋n⦌) (b : (toSSet.obj (FX X j)) _⦋n⦌) :
    (toSSet.obj (FX X (i + j))) _⦋n⦌ :=
  mul (X := X) (U := op ⦋n⦌) a b

lemma mulS_pt_left {i j n : ℕ} (hi : 0 < i) (hj : 0 < j) (b : (toSSet.obj (FX X j)) _⦋n⦌) :
    mulS (ptSimplex (FX X i) n) b = ptSimplex (FX X (i + j)) n := mul_pt_left hi hj b

lemma mulS_pt_right {i j n : ℕ} (hi : 0 < i) (hj : 0 < j) (a : (toSSet.obj (FX X i)) _⦋n⦌) :
    mulS a (ptSimplex (FX X j) n) = ptSimplex (FX X (i + j)) n := mul_pt_right hi hj a

/-- **The realized tensor on characteristic representatives.** -/
lemma tV_simplex {i j n : ℕ} (a : (toSSet.obj (FX X i)) _⦋n⦌) (b : (toSSet.obj (FX X j)) _⦋n⦌)
    (t : stdSimplex ℝ (Fin (n + 1))) :
    tV X (simplex a t) (simplex b t) =
      simplex (mulS a b) t := by
  unfold tV
  rw [symm_simplex_pair, simplex_naturality]
  rfl

/-- Graded realized points. -/
abbrev GV (X : SmashPow.PtSSet.{u}) : Type u := Σ n, RV X n

lemma sig_simplex {m n n' : ℕ} {a : (toSSet.obj (FX X n)) _⦋m⦌} {a' : (toSSet.obj (FX X n')) _⦋m⦌}
    (h : (⟨n, a⟩ : GS X (op ⦋m⦌)) = ⟨n', a'⟩) (t : stdSimplex ℝ (Fin (m + 1))) :
    (⟨n, simplex a t⟩ : GV X) = ⟨n', simplex a' t⟩ := by
  obtain ⟨rfl, h'⟩ := Sigma.mk.inj_iff.1 h
  rw [eq_of_heq h']

lemma rpt_eq_simplex (i n : ℕ) (t : stdSimplex ℝ (Fin (n + 1))) :
    rpt X i = simplex (K := toSSet.obj (FX X i)) (ptSimplex (FX X i) n) t :=
  (simplex_point (FX X i) n t).symm

/-! ### The realized graded laws -/

/-- **Associativity of the realized tensor.** -/
theorem tV_assoc (i j k : ℕ) (x : RV X i) (y : RV X j) (z : RV X k) :
    (⟨i + j + k, tV X (tV X x y) z⟩ : GV X) = ⟨i + (j + k), tV X x (tV X y z)⟩ := by
  obtain ⟨n, a, b, c, t, rfl, rfl, rfl⟩ := triple_rep x y z
  rw [tV_simplex, tV_simplex, tV_simplex, tV_simplex]
  exact sig_simplex (mul_assoc_sig i j k a b c) t

/-- **Zero rank on the left is the cartesian unit.** -/
theorem tV_unit_left (j : ℕ) (x : RV X 0) (y : RV X j) : (⟨0 + j, tV X x y⟩ : GV X) = ⟨j, y⟩ := by
  obtain ⟨n, a, b, t, rfl, rfl⟩ := pair_rep x y
  rw [tV_simplex]
  exact sig_simplex (mul_zero_left j a b) t

/-- **Zero rank on the right is the cartesian unit.** -/
theorem tV_unit_right (i : ℕ) (x : RV X i) (y : RV X 0) : (⟨i + 0, tV X x y⟩ : GV X) = ⟨i, x⟩ := by
  obtain ⟨n, a, b, t, rfl, rfl⟩ := pair_rep x y
  rw [tV_simplex]
  exact sig_simplex (mul_zero_right i a b) t

/-- **Positive ranks collapse the wedge** (left). -/
theorem tV_pt_left {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (y : RV X j) : tV X (rpt X i) y = rpt X (i + j) := by
  obtain ⟨n, b, t, rfl⟩ := exists_simplex y
  rw [rpt_eq_simplex i n t, tV_simplex, mulS_pt_left hi hj, ← rpt_eq_simplex]

/-- **Positive ranks collapse the wedge** (right). -/
theorem tV_pt_right {i j : ℕ} (hi : 0 < i) (hj : 0 < j) (x : RV X i) : tV X x (rpt X j) = rpt X (i + j) := by
  obtain ⟨n, a, t, rfl⟩ := exists_simplex x
  rw [rpt_eq_simplex j n t, tV_simplex, mulS_pt_right hi hj, ← rpt_eq_simplex]

/-- **The realized tensor is surjective.** -/
theorem tV_surjective (i j : ℕ) (z : RV X (i + j)) : ∃ (x : RV X i) (y : RV X j), tV X x y = z := by
  obtain ⟨n, c, t, rfl⟩ := exists_simplex z
  obtain ⟨a, b, rfl⟩ := mul_surjective (X := X) i j c
  exact ⟨_, _, tV_simplex a b t⟩

/-- The realized tensor of basepoints is the basepoint. -/
theorem tV_pt_pt (i j : ℕ) : tV X (rpt X i) (rpt X j) = rpt X (i + j) := by
  rw [rpt_eq_simplex i 0 default, rpt_eq_simplex j 0 default, tV_simplex, rpt_eq_simplex (i + j) 0 default,
    show mulS (ptSimplex (FX X i) 0) (ptSimplex (FX X j) 0) = ptSimplex (FX X (i + j)) 0 from
      ((mulMap X i j).app _).map_point]

/-! ### The zero-rank identification -/

variable (X) in
/-- `|F_X(0 + j)| ≃ₜ |F_X(j)|`. -/
def e0 (j : ℕ) : RV X (0 + j) ≃ₜ RV X j :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (toSSet.mapIso (eqToIso (congrArg (FX X) (Nat.zero_add j)))))

lemma e0_simplex (j n : ℕ) (c : (toSSet.obj (FX X (0 + j))) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    e0 X j (simplex c t) =
      simplex (K := toSSet.obj (FX X j)) (((eqToHom (congrArg (FX X) (Nat.zero_add j))).app _).toFun c) t :=
  simplex_naturality _ _ _

/-- **`e0 (x ⊗ y) = y`.** -/
theorem e0_tV (j : ℕ) (x : RV X 0) (y : RV X j) : e0 X j (tV X x y) = y := by
  obtain ⟨n, a, b, t, rfl, rfl⟩ := pair_rep x y
  rw [tV_simplex, e0_simplex]
  have h := (sig_eqToHom (X := X) (U := op ⦋n⦌) (Nat.zero_add j) (mul a b)).trans (mul_zero_left j a b)
  rw [eq_of_heq (Sigma.mk.inj_iff.1 h).2]

theorem e0_rpt (j : ℕ) : e0 X j (rpt X (0 + j)) = rpt X j := by
  have := e0_tV j (rpt X 0) (rpt X j)
  rwa [tV_pt_pt] at this

/-- Pointed simplicial maps preserve the realized basepoint. -/
theorem realBase_map' {Y Z : SmashPow.PtSSet.{u}} (f : Y ⟶ Z) :
    SSet.toTop.map (toSSet.map f) (realBase Y) = realBase Z := by
  have h : basepoint Y ≫ toSSet.map f = basepoint Z := by
    ext K x
    exact (f.app K).map_point
  change SSet.toTop.map (toSSet.map f) (SSet.toTop.map (basepoint Y) _) = SSet.toTop.map (basepoint Z) _
  rw [← h, SSet.toTop.map_comp]
  rfl

/-! ### The realized block exchange -/

variable (X) in
/-- **The realized fixed block exchange** of `|F_X(i + j)|`. -/
def rswap (i j : ℕ) : RV X (i + j) ≃ₜ RV X (i + j) :=
  TopCat.homeoOfIso (SSet.toTop.mapIso (toSSet.mapIso (swapIso X i j)))

/-- **`τ(x ⊗ y) = y ⊗ x`** as graded points. -/
theorem rswap_tV (i j : ℕ) (x : RV X i) (y : RV X j) :
    (⟨i + j, rswap X i j (tV X x y)⟩ : GV X) = ⟨j + i, tV X y x⟩ := by
  obtain ⟨n, a, b, t, rfl, rfl⟩ := pair_rep x y
  rw [tV_simplex, tV_simplex]
  change (⟨i + j, SSet.toTop.map (toSSet.map (swapIso X i j).hom) (simplex _ t)⟩ : GV X) = _
  rw [simplex_naturality]
  exact sig_simplex (swap_mul_sig i j a b) t

theorem rswap_rpt (i j : ℕ) : rswap X i j (rpt X (i + j)) = rpt X (i + j) := by
  change SSet.toTop.map (toSSet.map (swapIso X i j).hom) _ = _
  exact realBase_map' (swapIso X i j).hom

/-! ### The positive-power realization–smash binding -/

/-- Smash models: the degreewise `StableAdams.GammaSpaceHomotopyTheory` smash of two positive powers maps to the concatenated
power by the original structure map. -/
def cHom (i j : ℕ) : PtSSet.smash (FX X (i + 1)) (FX X (j + 1)) ⟶ FX X (i + 1 + (j + 1)) where
  app U := PointedSmash.lift (fun a b => mul (X := X) (U := U) a b)
    (fun b => mul_pt_left (Nat.succ_pos _) (Nat.succ_pos _) b)
    (fun a => mul_pt_right (Nat.succ_pos _) (Nat.succ_pos _) a)
  naturality U V θ := PointedSmash.hom_ext fun a b => (mul_natural θ a b)

lemma cHom_mk (i j : ℕ) {U : SimplexCategoryᵒᵖ} (a : ((FX X (i + 1)).obj U).X) (b : ((FX X (j + 1)).obj U).X) :
    ((cHom i j).app U).toFun (PointedSmash.mk a b) = mul a b := rfl

lemma mul_eq_pt_iff {U : SimplexCategoryᵒᵖ} {i j : ℕ} (a : ((FX X (i + 1)).obj U).X) (b : ((FX X (j + 1)).obj U).X) :
    mul a b = ((FX X (i + 1 + (j + 1))).obj U).point ↔
      a = ((FX X (i + 1)).obj U).point ∨ b = ((FX X (j + 1)).obj U).point := by
  constructor
  · intro h
    rcases opt_cases a with ha | ⟨x, ha⟩
    · exact Or.inl ha
    rcases opt_cases b with hb | ⟨y, hb⟩
    · exact Or.inr hb
    rw [mul_some_of ha hb] at h
    exact absurd h (Option.some_ne_none _)
  · rintro (h | h)
    · rw [h]; exact mul_pt_left (Nat.succ_pos _) (Nat.succ_pos _) b
    · rw [h]; exact mul_pt_right (Nat.succ_pos _) (Nat.succ_pos _) a

lemma cHom_bijective (i j : ℕ) (U : SimplexCategoryᵒᵖ) : Function.Bijective ((cHom (X := X) i j).app U).toFun := by
  constructor
  · intro w w' h
    obtain ⟨a, b, rfl⟩ := PointedSmash.mk_surjective w
    obtain ⟨a', b', rfl⟩ := PointedSmash.mk_surjective w'
    change mul a b = mul a' b' at h
    by_cases hw : a = ((FX X (i + 1)).obj U).point ∨ b = ((FX X (j + 1)).obj U).point
    · have h1 := (mul_eq_pt_iff a b).2 hw
      have h2 := (mul_eq_pt_iff a' b').1 (h ▸ h1)
      exact Quot.sound ⟨hw, h2⟩
    · rcases opt_cases a with ha | ⟨x, ha⟩
      · exact absurd (Or.inl ha) hw
      rcases opt_cases b with hb | ⟨y, hb⟩
      · exact absurd (Or.inr hb) hw
      have hw' : ¬ (a' = ((FX X (i + 1)).obj U).point ∨ b' = ((FX X (j + 1)).obj U).point) := fun h' =>
        hw ((mul_eq_pt_iff a b).1 (h.trans ((mul_eq_pt_iff a' b').2 h')))
      rcases opt_cases a' with ha' | ⟨x', ha'⟩
      · exact absurd (Or.inl ha') hw'
      rcases opt_cases b' with hb' | ⟨y', hb'⟩
      · exact absurd (Or.inr hb') hw'
      rw [mul_some_of ha hb, mul_some_of ha' hb'] at h
      have h1 := Option.some_injective _ h
      have e1 : sumTup x y = sumTup x' y' := by
        refine Subtype.ext (funext fun c => ?_)
        have := congrArg (fun T => T.1 (blockEquiv.{u} (i + 1) (j + 1) c)) h1
        simpa [reTup] using this
      have ex : x = x' := Subtype.ext (funext fun c => congrArg (fun T => T.1 (Sum.inl c)) e1)
      have ey : y = y' := Subtype.ext (funext fun c => congrArg (fun T => T.1 (Sum.inr c)) e1)
      rw [ha, hb, ha', hb', ex, ey]
  · intro c
    obtain ⟨a, b, rfl⟩ := mul_surjective (X := X) (U := U) (i + 1) (j + 1) c
    exact ⟨PointedSmash.mk a b, rfl⟩

/-- A natural transformation of pointed simplicial sets that is bijective in each degree is an
isomorphism. -/
def isoOfBijective {P Q : SmashPow.PtSSet.{u}} (f : P ⟶ Q) (hf : ∀ U, Function.Bijective (f.app U).toFun) :
    P ≅ Q where
  hom := f
  inv :=
    { app U := ⟨(Equiv.ofBijective _ (hf U)).symm, by
        apply (hf U).1
        exact ((Equiv.ofBijective _ (hf U)).apply_symm_apply _).trans (f.app U).map_point.symm⟩
      naturality U V θ := by
        apply Pointed.Hom.ext
        funext q
        apply (hf V).1
        have hnat := congrFun (congrArg Pointed.Hom.toFun (f.naturality θ))
          ((Equiv.ofBijective _ (hf U)).symm q)
        exact ((Equiv.ofBijective _ (hf V)).apply_symm_apply _).trans
          ((congrArg (Q.map θ).toFun ((Equiv.ofBijective _ (hf U)).apply_symm_apply q)).symm.trans hnat.symm) }
  hom_inv_id := by
    apply NatTrans.ext; funext U; apply Pointed.Hom.ext; funext p
    exact (Equiv.ofBijective _ (hf U)).symm_apply_apply p
  inv_hom_id := by
    apply NatTrans.ext; funext U; apply Pointed.Hom.ext; funext q
    exact (Equiv.ofBijective _ (hf U)).apply_symm_apply q

variable (X) in
/-- **`X^{∧(i+1)} ∧ X^{∧(j+1)} ≅ F_X(i + 1 + (j + 1))`**, the block concatenation (degreewise smash
model of `StableAdams.GammaSpaceHomotopyTheory`). -/
def cIso (i j : ℕ) : PtSSet.smash (FX X (i + 1)) (FX X (j + 1)) ≅ FX X (i + 1 + (j + 1)) :=
  isoOfBijective (cHom i j) (cHom_bijective i j)

lemma smashQuot_cIso (i j : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashQuot (FX X (i + 1)) (FX X (j + 1)) ≫ toSSet.map (cIso X i j).hom = mulSS X (i + 1) (j + 1) := rfl

variable (X) in
/-- **The positive-power realization–smash binding**
`|F_X(i+1+(j+1))| ≃ₜ |F_X(i+1)| ∧ |F_X(j+1)|`, through `realizationSmashHomeo`. -/
def eP (i j : ℕ) : RV X (i + 1 + (j + 1)) ≃ₜ TopSmash (rpt X (i + 1)) (rpt X (j + 1)) :=
  (TopCat.homeoOfIso (SSet.toTop.mapIso (toSSet.mapIso (cIso X i j)))).symm.trans
    (realizationSmashHomeo (FX X (i + 1)) (FX X (j + 1)))

/-- **The binding sends the realized tensor to the actual smash quotient**: `eP (x ⊗ y) = [x, y]`. -/
theorem eP_tV (i j : ℕ) (x : RV X (i + 1)) (y : RV X (j + 1)) :
    eP X i j (tV X x y) = TopSmash.mk (kpair x y) := by
  set w := (cgwhProductHomeo _ _).symm (kpair x y)
  have h1 : tV X x y = SSet.toTop.map (toSSet.map (cIso X i j).hom)
      (SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashQuot (FX X (i + 1)) (FX X (j + 1))) w) := by
    change SSet.toTop.map (mulSS X (i + 1) (j + 1)) w = _
    rw [← smashQuot_cIso, CategoryTheory.Functor.map_comp]
    rfl
  rw [h1]
  change realizationSmashHomeo _ _ (SSet.toTop.map (toSSet.map (cIso X i j).inv)
    (SSet.toTop.map (toSSet.map (cIso X i j).hom) _)) = _
  rw [← ConcreteCategory.comp_apply, ← CategoryTheory.Functor.map_comp, ← CategoryTheory.Functor.map_comp,
    Iso.hom_inv_id, CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
  change realizationSmashHomeo _ _ (SSet.toTop.map (StableAdams.GammaSpaceHomotopyTheory.PtSSet.smashQuot _ _) w) = _
  rw [realizationSmashHomeo_smashQuot]
  congr 1
  exact (cgwhProductHomeo _ _).apply_symm_apply _

theorem eP_rpt (i j : ℕ) : eP X i j (rpt X (i + 1 + (j + 1))) = TopSmash.mk (kpair (rpt X (i + 1)) (rpt X (j + 1))) := by
  have := eP_tV i j (rpt X (i + 1)) (rpt X (j + 1))
  rwa [tV_pt_pt] at this

end StableAdams.ConnectiveComplexKTheory.ContData
