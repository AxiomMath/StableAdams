module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewisePower
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Sphere.CircleCGWH
public import StableAdams.Topology.Category.CGWH.Pointed.SmashPowerRecursion
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized smash powers: `|X^{∧n}| ≃ₜ Z^{∧n}`, and the realized sphere levels `|C^{∧n}| ≃ₜ C_t^{∧n}`

Let `X : StableAdams.GammaSpaceHomotopyTheory.PtSSet.{u}` and let `c : |X| ≃ₜ Z` be a homeomorphism onto a pointed CGWH space
sending the realized basepoint to the basepoint. By recursion on `n`,

* `|X^{∧0}| ≃ₜ S⁰ ≅ Z^{∧0}` (`spowZeroHomeo`, computed on simplices);
* `|X^{∧(n+1)}| ≅ |X^{∧n} ∧ X| ≃ₜ |X^{∧n}| ∧ |X|` (`StableAdams.GammaSpaceHomotopyTheory.PtSSet.realizationSmashHomeo`,
  the compactly generated smash) `≃ₜ Z^{∧n} ∧ Z` (`topSmashHomeo`) `≅ Z^{∧(n+1)}` (`powSnocIso`),

which gives `realizedPowHomeo X c hc n : |X^{∧n}| ≃ₜ TopSp.powObj Z (Fin n)`. It is computed on every
simplex by the generator formula

  `realizedPowHomeo (simplex [f] t) = powMk (fun i => c (simplex (f i) t))`.

For `X = ptCircle.{u}` and `c = circleRealHomeoU` this is `sphereLevelHomeo n :
|ptCircle.{u}^{∧n}| ≃ₜ TopSp.powObj PtCGWH.circle.{u} (Fin n) = TopSp.Sph.{u} n`, at every universe.
At universe `0` it is transported to the Tau
Ceti sphere `SymSp.Sph n = PointedSSet.circle.smashPow (Fin n)` along `SymSp.ptCircleIso`
(`portSphereLevelHomeo`), where on simplices it is `powMk (SimplicialCircleRealization.circleRealizationHomeo ∘ ...)`.
-/

open CategoryTheory MonoidalCategory Opposite Simplicial Topology

universe u

namespace StableAdams.SectionedFibrationClassification.RealizedSmashPower

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.SectionedFibrationClassification.PtCGWH StableAdams.SectionedFibrationClassification.TopSp
open Pointed.smashPow StableAdams.ArithmeticFractureSquare.CompactTest

/-! ### Realization generalities -/

lemma toTop_map_realBase {X Y : PtSSet.{u}} (f : X ⟶ Y) :
    SSet.toTop.map (toSSet.map f) (realBase X) = realBase Y := by
  have h : basepoint X ≫ toSSet.map f = basepoint Y := by
    ext K x
    exact (f.app K).map_point
  rw [realBase, ← ConcreteCategory.comp_apply, ← Functor.map_comp, h, realBase]

lemma realBase_eq_simplex (X : PtSSet.{u}) :
    realBase X = simplex (ptSimplex X 0) (default : stdSimplex ℝ (Fin 1)) :=
  (simplex_point X 0 default).symm

/-- A pointed `m`-simplex of `X`, viewed as a simplex of the underlying simplicial set. -/
def sx {X : PtSSet.{u}} {m : ℕ} (a : X.obj (op ⦋m⦌)) : (toSSet.obj X) _⦋m⦌ := a

/-- The class `[f]` in `X^{∧n}` in degree `m`. -/
noncomputable def pmk (X : PtSSet.{u}) {n m : ℕ} (f : Fin n → X.obj (op ⦋m⦌)) :
    (spow X n).obj (op ⦋m⦌) := mk f

/-- The generator `[f]` of `X^{∧n}` in degree `m`, as a simplex of the underlying simplicial set. -/
noncomputable def gen (X : PtSSet.{u}) {n m : ℕ} (f : Fin n → X.obj (op ⦋m⦌)) :
    (toSSet.obj (spow X n)) _⦋m⦌ := pmk X f

lemma sx_pmk {X : PtSSet.{u}} {n m : ℕ} (f : Fin n → X.obj (op ⦋m⦌)) :
    sx (pmk X f) = gen X f := rfl

/-- The realized smash comparison on the realization of a simplex `a ∧ b`. -/
lemma realizationSmashHomeo_simplex (X Y : PtSSet.{u}) {m : ℕ} (a : X.obj (op ⦋m⦌))
    (b : Y.obj (op ⦋m⦌)) (t : stdSimplex ℝ (Fin (m + 1))) :
    realizationSmashHomeo X Y (simplex (sx (X := smash X Y) (PointedSmash.mk a b)) t) =
      TopSmash.mk (kpair (simplex (sx a) t) (simplex (sx b) t)) := by
  have h : sx (X := smash X Y) (PointedSmash.mk a b) =
      (smashQuot X Y).app _ (show (toSSet.obj X ⊗ toSSet.obj Y) _⦋m⦌ from (a, b)) := rfl
  rw [h, ← simplex_naturality, realizationSmashHomeo_smashQuot]
  congr 1
  exact (ProdSimplex.cgwhProductHomeo_apply _ _ _).trans (ProdSimplex.coord_simplex _ _ _ _)

/-! ### Level zero: `|X^{∧0}| ≃ₜ S⁰` -/

section Zero

variable (X : PtSSet.{u})

/-- A simplex of `X^{∧n}` is the basepoint or a class `[f]`. -/
lemma spow_cases {n m : ℕ} (s : (spow X n).obj (op ⦋m⦌)) :
    s = ((spow X n).obj (op ⦋m⦌)).point ∨ ∃ f : Fin n → X.obj (op ⦋m⦌), s = pmk X f := by
  induction s using ind with
  | point => exact Or.inl rfl
  | mk f => exact Or.inr ⟨f, rfl⟩

open Classical in
/-- The value of a simplex of `X^{∧0}` in `S⁰`: basepoint or the non-basepoint. -/
noncomputable def zeroVal {K : SimplexCategoryᵒᵖ} (s : (spow X 0).obj K) : (sphereZero.{u} : PtCGWH) :=
  if s = ((spow X 0).obj K).point then sphereZero.pt else one

lemma mk_zero_ne_point {K : SimplexCategoryᵒᵖ} (f : Fin 0 → X.obj K) :
    (mk f : (spow X 0).obj K) ≠ ((spow X 0).obj K).point := by
  intro h
  obtain ⟨i, -⟩ := mk_eq_point_iff.1 h
  exact i.elim0

lemma zeroVal_point (K : SimplexCategoryᵒᵖ) : zeroVal X (((spow X 0).obj K).point) = sphereZero.pt :=
  ite_eq_left rfl

lemma zeroVal_mk {K : SimplexCategoryᵒᵖ} (f : Fin 0 → X.obj K) : zeroVal X (mk f) = one :=
  ite_eq_right (mk_zero_ne_point X f)

lemma zeroVal_pmk {m : ℕ} (f : Fin 0 → X.obj (op ⦋m⦌)) : zeroVal X (pmk X f) = one :=
  zeroVal_mk X f

lemma zeroVal_map {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (s : (spow X 0).obj K) :
    zeroVal X (((spow X 0).map θ).toFun s) = zeroVal X s := by
  induction s using ind with
  | point =>
    exact (congrArg (zeroVal X) ((spow X 0).map θ).map_point).trans
      ((zeroVal_point X L).trans (zeroVal_point X K).symm)
  | mk f =>
    exact (congrArg (zeroVal X) (spow_map_mk X 0 θ f)).trans
      ((zeroVal_mk X _).trans (zeroVal_mk X f).symm)

/-- The simplicial map `X^{∧0} ⟶ Sing S⁰`, constant on each simplex. -/
noncomputable def zeroSing : toSSet.obj (spow X 0) ⟶ TopCat.toSSet.obj (TopCat.of sphereZero.{u}) where
  app K := TypeCat.ofHom fun s =>
    ((TopCat.of sphereZero.{u}).toSSetObjEquiv K).symm (ContinuousMap.const _ (zeroVal X s))
  naturality K L θ := by
    induction K using Opposite.rec with | op K => ?_
    induction L using Opposite.rec with | op L => ?_
    ext s
    change ((TopCat.of sphereZero.{u}).toSSetObjEquiv _).symm
        (ContinuousMap.const _ (zeroVal X (((spow X 0).map θ).toFun s))) =
      (TopCat.toSSet.obj (TopCat.of sphereZero.{u})).map θ.unop.op
        (((TopCat.of sphereZero.{u}).toSSetObjEquiv _).symm (ContinuousMap.const _ (zeroVal X s)))
    rw [TopCat.toSSetObjEquiv_symm_naturality]
    exact congrArg _ (ContinuousMap.ext fun _ => zeroVal_map X θ s)

/-- `|X^{∧0}| → S⁰`. -/
noncomputable def zeroFwd : |toSSet.obj (spow X 0)| ⟶ TopCat.of sphereZero.{u} :=
  (sSetTopAdj.homEquiv _ _).symm (zeroSing X)

lemma zeroFwd_simplex {m : ℕ} (s : (toSSet.obj (spow X 0)) _⦋m⦌) (t : stdSimplex ℝ (Fin (m + 1))) :
    zeroFwd X (simplex s t) = zeroVal X (show (spow X 0).obj (op ⦋m⦌) from s) := by
  have h := adjunct_apply (zeroFwd X) s t
  rw [zeroFwd, Equiv.apply_symm_apply] at h
  exact h.symm

/-- The non-basepoint vertex `[()]` of `X^{∧0}`. -/
noncomputable def zeroVertex : (toSSet.obj (spow X 0)) _⦋0⦌ :=
  gen X (Fin.elim0 : Fin 0 → X.obj (op ⦋0⦌))

/-- `S⁰ → |X^{∧0}|`. -/
noncomputable def zeroInvFun : sphereZero.{u} → |toSSet.obj (spow X 0)| := fun s =>
  Sum.elim (fun _ => simplex (zeroVertex X) default) (fun _ => realBase (spow X 0))
    (show Plus PUnit.{u + 1} from s)

lemma simplex_mk_zero {m : ℕ} (f : Fin 0 → X.obj (op ⦋m⦌)) (t : stdSimplex ℝ (Fin (m + 1))) :
    simplex (gen X f) t = simplex (zeroVertex X) default := by
  have h : gen X f =
      (toSSet.obj (spow X 0)).map (SimplexCategory.const ⦋m⦌ ⦋0⦌ 0).op (zeroVertex X) := by
    change mk f = ((spow X 0).map _).toFun (mk _)
    rw [spow_map_mk]
    congr 1
    funext i
    exact i.elim0
  rw [h, simplex_map]
  congr 1
  exact Subsingleton.elim _ _

/-- **`|X^{∧0}| ≃ₜ S⁰`.** -/
noncomputable def spowZeroHomeo : |toSSet.obj (spow X 0)| ≃ₜ (sphereZero.{u} : PtCGWH) where
  toFun := zeroFwd X
  invFun := zeroInvFun X
  left_inv z := by
    obtain ⟨m, s, t, rfl⟩ := exists_simplex z
    rw [zeroFwd_simplex]
    obtain rfl | ⟨f, rfl⟩ := spow_cases X (show (spow X 0).obj (op ⦋m⦌) from s)
    · rw [zeroVal_point]
      exact (simplex_point (spow X 0) m t).symm
    · rw [zeroVal_pmk]
      exact (simplex_mk_zero X f t).symm
  right_inv s := by
    rcases sphereZero_cases s with rfl | rfl
    · change zeroFwd X (simplex (zeroVertex X) default) = one
      rw [zeroFwd_simplex]
      exact zeroVal_pmk X _
    · change zeroFwd X (realBase (spow X 0)) = sphereZero.pt
      rw [realBase_eq_simplex, zeroFwd_simplex]
      exact zeroVal_point X _
  continuous_toFun := (zeroFwd X).hom.continuous
  continuous_invFun := continuous_of_discreteTopology (α := Plus PUnit.{u + 1})

lemma spowZeroHomeo_realBase : spowZeroHomeo X (realBase (spow X 0)) = sphereZero.pt := by
  change zeroFwd X _ = _
  rw [realBase_eq_simplex, zeroFwd_simplex]
  exact zeroVal_point X _

lemma spowZeroHomeo_simplex_mk {m : ℕ} (f : Fin 0 → X.obj (op ⦋m⦌)) (t : stdSimplex ℝ (Fin (m + 1))) :
    spowZeroHomeo X (simplex (gen X f) t) = one := by
  change zeroFwd X _ = _
  rw [zeroFwd_simplex]
  exact zeroVal_pmk X f

end Zero

/-! ### The recursion -/

section Rec

variable (X : PtSSet.{u}) {Z : PtCGWH.{u}} (c : |toSSet.obj X| ≃ₜ Z) (hc : c (realBase X) = Z.pt)

/-- A pointed homeomorphism `|X^{∧n}| ≃ₜ Z^{∧n}`. -/
abbrev PtHomeo (Z : PtCGWH.{u}) (n : ℕ) : Type u :=
  {h : SSet.toTop.obj (toSSet.obj (spow X n)) ≃ₜ powObj Z (Fin n) //
    h (realBase (spow X n)) = (powObj Z (Fin n)).pt}

/-- Level zero: `|X^{∧0}| ≃ₜ S⁰ ≅ Z^{∧0}`. -/
noncomputable def realizedPowZero (Z : PtCGWH.{u}) : PtHomeo X Z 0 :=
  ⟨(spowZeroHomeo X).trans (homeoOfIso (powUnitIso Z (Fin 0))), by
    change (powUnitIso Z (Fin 0)).hom (spowZeroHomeo X (realBase (spow X 0))) = _
    rw [spowZeroHomeo_realBase]
    exact map_pt' _⟩

/-- The recursion step `|X^{∧(n+1)}| ≅ |X^{∧n} ∧ X| ≃ₜ |X^{∧n}| ∧ |X| ≃ₜ Z^{∧n} ∧ Z ≅ Z^{∧(n+1)}`. -/
noncomputable def realizedPowSucc (n : ℕ) (h : PtHomeo X Z n) : PtHomeo X Z (n + 1) :=
  ⟨(TopCat.homeoOfIso (SSet.toTop.mapIso (toSSet.mapIso (spowSnocIso X n).symm))).trans
    ((realizationSmashHomeo (spow X n) X).trans
      ((topSmashHomeo h.1 c h.2 hc).trans (homeoOfIso (powSnocIso Z n)))), by
    change (powSnocIso Z n).hom (topSmashHomeo h.1 c h.2 hc (realizationSmashHomeo (spow X n) X
      (SSet.toTop.map (toSSet.map (spowSnocIso X n).inv) (realBase (spow X (n + 1)))))) = _
    rw [toTop_map_realBase, realBase_eq_simplex (smash (spow X n) X), ptSimplex]
    erw [realizationSmashHomeo_simplex (spow X n) X (((spow X n).obj (op ⦋0⦌)).point)
      ((X.obj (op ⦋0⦌)).point) default]
    rw [topSmashHomeo_kpair]
    refine (congrArg (powSnocIso Z n).hom (mk_eq_pt_of (Or.inl ?_))).trans (map_pt' _)
    exact (congrArg h.1 (realBase_eq_simplex (spow X n))).symm.trans h.2⟩

/-- The realized smash power with its basepoint condition, by recursion on `n`. -/
noncomputable def realizedPowAux (n : ℕ) : PtHomeo X Z n :=
  Nat.rec (motive := fun n => PtHomeo X Z n) (realizedPowZero X Z)
    (fun n h => realizedPowSucc X c hc n h) n

/-- **The realized smash power** `|X^{∧n}| ≃ₜ Z^{∧n}`. -/
noncomputable def realizedPowHomeo (n : ℕ) : |toSSet.obj (spow X n)| ≃ₜ powObj Z (Fin n) :=
  (realizedPowAux X c hc n).1

lemma realizedPowHomeo_realBase (n : ℕ) :
    realizedPowHomeo X c hc n (realBase (spow X n)) = (powObj Z (Fin n)).pt :=
  (realizedPowAux X c hc n).2

lemma realizedPowHomeo_succ_apply (n : ℕ) (z : |toSSet.obj (spow X (n + 1))|) :
    realizedPowHomeo X c hc (n + 1) z = (powSnocIso Z n).hom
      (topSmashHomeo (realizedPowHomeo X c hc n) c (realizedPowHomeo_realBase X c hc n) hc
        (realizationSmashHomeo (spow X n) X
          (SSet.toTop.map (toSSet.map (spowSnocIso X n).inv) z))) := rfl

lemma spowSnocIso_inv_gen (n : ℕ) {m : ℕ} (f : Fin (n + 1) → X.obj (op ⦋m⦌)) :
    (toSSet.map (spowSnocIso X n).inv).app _ (gen X f) =
      sx (X := smash (spow X n) X) (PointedSmash.mk (pmk X (Fin.init f)) (f (Fin.last n))) :=
  spowSnocIso_inv_mk X n _ f

/-- **The generator formula**: on the realization of a simplex `[f]` of `X^{∧n}`,
`|[f]|(t) ↦ powMk (i ↦ c (|f i|(t)))`. -/
theorem realizedPowHomeo_simplex_mk (n : ℕ) {m : ℕ} (f : Fin n → X.obj (op ⦋m⦌))
    (t : stdSimplex ℝ (Fin (m + 1))) :
    realizedPowHomeo X c hc n (simplex (gen X f) t) = powMk (fun i => c (simplex (sx (f i)) t)) := by
  induction n with
  | zero =>
    change (powUnitIso Z (Fin 0)).hom (spowZeroHomeo X (simplex (gen X f) t)) = _
    rw [spowZeroHomeo_simplex_mk]
    change powUnit Z (Fin 0) one = _
    rw [powUnit_one]
    exact powMk_congr Z fun i => i.elim0
  | succ n ih =>
    rw [realizedPowHomeo_succ_apply, simplex_naturality, spowSnocIso_inv_gen,
      realizationSmashHomeo_simplex, topSmashHomeo_kpair, sx_pmk, ih, powSnocIso_hom_mk]
    congr 1
    funext i
    induction i using Fin.lastCases <;> simp [Fin.init]

lemma realizedPowHomeo_simplex_point (n m : ℕ) (t : stdSimplex ℝ (Fin (m + 1))) :
    realizedPowHomeo X c hc n (simplex (sx ((spow X n).obj (op ⦋m⦌)).point) t) =
      (powObj Z (Fin n)).pt := by
  rw [sx, simplex_point, realizedPowHomeo_realBase]

end Rec

/-! ### The realized sphere levels -/

/-- The simplicial sphere level `C^{∧n}` at universe `u` (`C = ptCircle = Δ[1]/∂Δ[1]`). -/
noncomputable abbrev circlePow (n : ℕ) : PtSSet.{u} := spow ptCircle.{u} n

/-- **The realized sphere levels**: `|ptCircle.{u}^{∧n}| ≃ₜ TopSp.powObj PtCGWH.circle.{u} (Fin n)`. -/
noncomputable def sphereLevelHomeo (n : ℕ) :
    |toSSet.obj (circlePow.{u} n)| ≃ₜ powObj PtCGWH.circle.{u} (Fin n) :=
  realizedPowHomeo ptCircle.{u} circleRealHomeoU.{u} circleRealHomeoU_realBase n

end StableAdams.SectionedFibrationClassification.RealizedSmashPower
