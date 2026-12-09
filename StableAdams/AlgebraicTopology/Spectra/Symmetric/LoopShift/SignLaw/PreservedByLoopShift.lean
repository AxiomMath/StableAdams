module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.SuspensionClass
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.IteratedLevelIso
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.SymmetricGroupAction
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.RealizedLoopShift
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.Transport
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sign law on `σ1`-suspension classes passes from `W` to `R W`

* `rEv1_curry`, `Sg_eq`: the loop shift along `σ1` is the loop shift `rEv1` of the curried structure map,
  which is the tower transition in `cotLevelIso 1` coordinates (`rMap_cot1`);
* `cls_zpow_transport`: class equations `[a] = [b]^ε`, `ε = ±1`, descend along an injective class map
  commuting with the reversal of the first coordinate;
* `sign_whiskerLeft`, `sign_s4`: `id_1 ⊕ s` and its conjugate `s4 m s` by `tau2 m` have the
  sign of `s`;
* `J_act`, `J_Sg`: through `c1 (1+m) W` and the loop shift, the action of `s` on `(R W)_{1+m}` is the
  action of `id_1 ⊕ s` (`cot_act`), and the `σ1`-suspension of `R W` is the swapped
  `τ`-twisted `σ1`-suspension of `W` (`cot_bridge`, `rMap_R_eq`, `cube2L_twist`,
  `cube_trans`, `cube2L_phi`);
* **`signP_R`**: `SignP W (1+m) (s4 m s) → SignP (R W) m s`, with `sign (s4 m s) = sign s`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SignR

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ConnectiveComplexKTheory.SymStab.SuspCube StableAdams.ConnectiveComplexKTheory.SymStab.TwistCube StableAdams.ConnectiveComplexKTheory.SymStab.TwistSign
open StableAdams.ConnectiveComplexKTheory.SymStab.RealizedLoopShiftTwist StableAdams.ConnectiveComplexKTheory.SymStab.TwistIter StableAdams.ConnectiveComplexKTheory.SymStab.TowerTwist
open StableAdams.ConnectiveComplexKTheory.SymStab.SignSusp StableAdams.ConnectiveComplexKTheory.SymStab.IteratedCotensorLevelIso
open StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero
open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle
local notation "𝔪" => FiniteBijection.mk

/-! ### The loop shift along `σ1` -/

lemma ev1_curry {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) :
    ((curry s).right ▷ (Δ[1] : SSet.{0})) ≫ ev1 X = psiS s := by
  ext d ⟨y, a⟩
  change ((ihom.ev C).app X).right.app d (PointedSSet.smashMk (SSet.S1.quotient.app d a) ((curry s).right.app d y)) =
    s.right.app d (PointedSSet.smashMk (SSet.S1.quotient.app d a) y)
  have h : (C ◁ curry s) ≫ (ihom.ev C).app X = s := by rw [← uncurry_eq, uncurry_curry]
  exact congrArg (fun φ => φ.right.app d (PointedSSet.smashMk (SSet.S1.quotient.app d a) y)) h

lemma rEv1_curry {Y X : PointedSSet.{0}} (s : C ⊗ Y ⟶ X) (y : |Y.right|) (t : I) :
    rEv1 X (SSet.toTop.map (curry s).right y, t) = rPsi s (y, t) := by
  rw [rEv1_apply, rPsi_apply]
  have e1 : ((SSet.toTop.map (curry s).right y, ι t) : _ × _) =
      Prod.map (SSet.toTop.map (curry s).right) (SSet.toTop.map (𝟙 _)) (y, ι t) := by simp
  rw [e1, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp, tensorHom_id,
    ev1_curry]

lemma Sg_eq (X : SymmetricSpectrum) (m : ℕ) {r : ℕ} (y : Ω^ (Fin r) (|((evSpectrum m).obj X).right|) (rbase _)) :
    Sg X m y = sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht)
      (basedLoopMap (SSet.toTop.map (curry (σ1 X m)).right).hom (rbase_map _) y) := by
  apply Subtype.ext
  ext z
  exact (rEv1_curry _ _ _).symm

/-! ### Transport of class equations -/

lemma blm_symmAt {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B} {N : Type}
    [DecidableEq N] (g : C(A, B)) (hg : g a₀ = b₀) (x : Ω^ N A a₀) (i : N) :
    basedLoopMap g hg (GenLoop.symmAt i x) = GenLoop.symmAt i (basedLoopMap g hg x) := by
  apply Subtype.ext
  ext t
  rfl

lemma cls_zpow_transport {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {a₀ : A} {b₀ : B} {r : ℕ}
    (J : Ω^ (Fin (r + 1)) A a₀ → Ω^ (Fin (r + 2)) B b₀)
    (hJ : ∀ p q, CubeSwap.cls (J p) = CubeSwap.cls (J q) → CubeSwap.cls p = CubeSwap.cls q)
    (hs : ∀ p, J (GenLoop.symmAt 0 p) = GenLoop.symmAt 0 (J p)) (p q : Ω^ (Fin (r + 1)) A a₀) (ε : ℤˣ)
    (h : CubeSwap.cls (J p) = CubeSwap.cls (J q) ^ (ε : ℤ)) : CubeSwap.cls p = CubeSwap.cls q ^ (ε : ℤ) := by
  rcases Int.units_eq_one_or ε with rfl | rfl
  · simp only [Units.val_one, zpow_one] at h ⊢
    exact hJ p q h
  · simp only [Units.val_neg, Units.val_one, zpow_neg_one] at h ⊢
    have e1 : (CubeSwap.cls q)⁻¹ = CubeSwap.cls (GenLoop.symmAt 0 q) := HomotopyGroup.inv_spec
    have e2 : (CubeSwap.cls (J q))⁻¹ = CubeSwap.cls (GenLoop.symmAt 0 (J q)) := HomotopyGroup.inv_spec
    rw [e1]
    refine hJ p _ ?_
    rw [h, e2, hs]

/-! ### Signs -/

lemma sign_whiskerLeft {m : ℕ} (s : 𝔪 m ⟶ 𝔪 m) :
    Equiv.Perm.sign ((𝔪 1 ◁ s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m))).toEquiv = Equiv.Perm.sign s.toEquiv := by
  rw [FiniteBijection.toEquiv_whiskerLeft]
  change Equiv.Perm.sign ((finSumFinEquiv.symm.trans
    (((Equiv.refl _).sumCongr s.toEquiv))).trans finSumFinEquiv) = _
  rw [Equiv.Perm.sign_symm_trans_trans, Equiv.Perm.sign_sumCongr, Equiv.Perm.sign_refl, one_mul]

/-- The conjugated permutation. -/
def s4 (m : ℕ) (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) : 𝔪 (1 + (1 + m)) ⟶ 𝔪 (1 + (1 + m)) :=
  tau2 m ≫ (𝔪 1 ◁ s : 𝔪 (1 + (1 + m)) ⟶ 𝔪 (1 + (1 + m))) ≫ Groupoid.inv (tau2 m)

lemma sign_s4 (m : ℕ) (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) :
    Equiv.Perm.sign (s4 m s).toEquiv = Equiv.Perm.sign s.toEquiv := by
  have e : (s4 m s).toEquiv = ((tau2 m).toEquiv.symm.symm.trans (𝔪 1 ◁ s : 𝔪 (1 + (1 + m)) ⟶ 𝔪 (1 + (1 + m))).toEquiv).trans
      (tau2 m).toEquiv.symm := rfl
  rw [e, Equiv.Perm.sign_symm_trans_trans, sign_whiskerLeft]

lemma s4_tau2 (m : ℕ) (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) :
    s4 m s ≫ tau2 m = tau2 m ≫ (𝔪 1 ◁ s : 𝔪 (1 + (1 + m)) ⟶ 𝔪 (1 + (1 + m))) := by
  simp only [s4, Category.assoc, Groupoid.inv_comp, Category.comp_id]

lemma act_s4 (W : SymmetricSpectrum) (m : ℕ) (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) :
    actX W (tau2 m) ≫ actX (k := 1 + (1 + m)) W (𝔪 1 ◁ s) = actX W (s4 m s) ≫ actX W (tau2 m) :=
  ((W.X.functor.map_comp _ _).symm.trans (congrArg W.X.functor.map (s4_tau2 m s).symm)).trans
    (W.X.functor.map_comp _ _)

/-! ### Through `c1 (1+m) W` and the loop shift -/

instance (m : ℕ) (X : SymmetricSpectrum) : IsIso (c1 m X) :=
  inferInstanceAs (IsIso ((cotLevelIso 1 C m).hom.app X))

/-- The class-injective comparison `|(R W)_{1+m}| ⟶ Ω|W_{1+(1+m)}|` on based loops. -/
def J (W : SymmetricSpectrum) (m : ℕ) {r : ℕ}
    (x : Ω^ (Fin r) (|((evSpectrum (1 + m)).obj ((ihom F1C).obj W)).right|) (rbase _)) :
    Ω^ (Fin (r + 1)) (|((evSpectrum (1 + (1 + m))).obj W).right|) (rbase _) :=
  sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht)
    (basedLoopMap (SSet.toTop.map (c1 (1 + m) W).right).hom (rbase_map _) x)

/-- `id_1 ⊕ s` on `𝔪 (1 + (1 + m))`. -/
abbrev ws {m : ℕ} (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) : 𝔪 (1 + (1 + m)) ⟶ 𝔪 (1 + (1 + m)) := 𝔪 1 ◁ s

lemma J_act (W : SymmetricSpectrum) (m : ℕ) (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) {r : ℕ}
    (x : Ω^ (Fin r) (|((evSpectrum (1 + m)).obj ((ihom F1C).obj W)).right|) (rbase _)) :
    J W m (basedLoopMap (SSet.toTop.map (actX ((ihom F1C).obj W) s).right).hom (rbase_map _) x) =
      basedLoopMap (SSet.toTop.map (actX (k := 1 + (1 + m)) W (ws s)).right).hom
        (rbase_map _) (J W m x) := by
  have h : actX ((ihom F1C).obj W) s ≫ c1 (1 + m) W =
      c1 (1 + m) W ≫ (ihom C).map (actX (k := 1 + (1 + m)) W (ws s)) :=
    CotAct.cot_act 1 C (1 + m) W s
  unfold J
  rw [blm_comp, blm_congr h, ← blm_comp, sLoop_post]

lemma J_inj (W : SymmetricSpectrum) (m : ℕ) [SSet.KanComplex ((evSpectrum (1 + (1 + m))).obj W).right] {r : ℕ}
    (p q : Ω^ (Fin (r + 1)) (|((evSpectrum (1 + m)).obj ((ihom F1C).obj W)).right|) (rbase _))
    (h : CubeSwap.cls (J W m p) = CubeSwap.cls (J W m q)) : CubeSwap.cls p = CubeSwap.cls q :=
  cls_blm_iso_inj (c1 (1 + m) W) p q (cls_sLoop_rEv1_inj _ _ _ h)

lemma J_symm (W : SymmetricSpectrum) (m : ℕ) {r : ℕ}
    (p : Ω^ (Fin (r + 1)) (|((evSpectrum (1 + m)).obj ((ihom F1C).obj W)).right|) (rbase _)) :
    J W m (GenLoop.symmAt 0 p) = GenLoop.symmAt 0 (J W m p) := by
  unfold J
  rw [blm_symmAt]
  have h0 : (Fin.castSucc (0 : Fin (r + 1)) : Fin (r + 1 + 1)) = 0 := Fin.castSucc_zero
  rw [← h0]
  exact (sLoop_symmAt _ _ _ _ 0).symm

lemma blm_iso_injective {L L' : PointedSSet.{0}} (g : L ⟶ L') [IsIso g] {N : Type}
    (a b : Ω^ N (|L.right|) (rbase L))
    (h : basedLoopMap (SSet.toTop.map g.right).hom (rbase_map g) a =
      basedLoopMap (SSet.toTop.map g.right).hom (rbase_map g) b) : a = b := by
  have k : ∀ x : Ω^ N (|L.right|) (rbase L),
      basedLoopMap (SSet.toTop.map (inv g).right).hom (rbase_map (inv g))
        (basedLoopMap (SSet.toTop.map g.right).hom (rbase_map g) x) = x := fun x => by
    rw [blm_comp, blm_congr (IsIso.hom_inv_id g)]
    apply Subtype.ext
    ext y
    change SSet.toTop.map (Under.Hom.right (𝟙 L)) (x y) = x y
    rw [Under.id_right, CategoryTheory.Functor.map_id]
    rfl
  rw [← k a, ← k b, h]

lemma congr_invol {A : Type} [TopologicalSpace A] {a : A} {r : ℕ} (p : Ω^ (Fin (r + 2)) A a) :
    GenLoop.congr _ (swL r) (GenLoop.congr _ (swL r) p) = p := by
  rw [← CubeSwap.congr_mul, Equiv.swap_mul_self, CubeSwap.congr_one]

lemma rMap_c1 (n : ℕ) (Z : SymmetricSpectrum) :
    (evSpectrum n).map (rMap Z) ≫ c1 n Z = curry (σ1 Z n) := by
  rw [rMap_eq']
  exact rMap_cot1 n Z

/-- `cotLevelIso (1+1) (C ∧ C) k` at `W`, typed at level objects. -/
def c2 (k : ℕ) (W : SymmetricSpectrum) :
    (evSpectrum k).obj ((ihom ((freeSpectrum (1 + 1)).obj (C ⊗ C))).obj W) ⟶
      (ihom (C ⊗ C)).obj ((evSpectrum (1 + 1 + k)).obj W) :=
  (cotLevelIso (1 + 1) (C ⊗ C) k).hom.app W

theorem cot_bridge' (k : ℕ) (W : SymmetricSpectrum) :
    (evSpectrum k).map (TwistBlock.Ψ W) ≫ c2 k W = theta2 k W :=
  cot_bridge k W

/-- The bridged second-level composite. -/
lemma bridge_comp (m : ℕ) (W : SymmetricSpectrum) :
    (evSpectrum m).map (rMap ((ihom F1C).obj W)) ≫ theta2 m W =
      (evSpectrum m).map ((ihom F1C).map (rMap W)) ≫
        ((evSpectrum m).map (RTwist.twist W).hom ≫ ((evSpectrum m).map (TwistBlock.Ψ W) ≫ c2 m W)) := by
  have h : (evSpectrum m).map (rMap ((ihom F1C).obj W)) =
      (evSpectrum m).map ((ihom F1C).map (rMap W)) ≫ (evSpectrum m).map (RTwist.twist W).hom :=
    (congrArg (evSpectrum m).map (RTwist.rMap_R_eq W)).trans ((evSpectrum m).map_comp _ _)
  rw [← cot_bridge', ← Category.assoc ((evSpectrum m).map ((ihom F1C).map (rMap W))), ← h]

instance (m : ℕ) (W : SymmetricSpectrum) : IsIso (zrelG 1 1 m W) :=
  inferInstanceAs (IsIso (W.X.functor.map (α_ (𝔪 1) (𝔪 1) (𝔪 m)).inv))

lemma sLoop_post' {Y Y' : PointedSSet.{0}} (g : Y ⟶ Y') {r : ℕ}
    (w : Ω^ (Fin r) (|((ihom C).obj Y).right|) (rbase _)) :
    basedLoopMap (SSet.toTop.map g.right).hom (rbase_map _)
        (sLoop (rEv1 Y) (rEv1_base Y) (fun w _ ht => rEv1_end Y w ht) w) =
      sLoop (rEv1 Y') (rEv1_base Y') (fun w _ ht => rEv1_end Y' w ht)
        (basedLoopMap (SSet.toTop.map ((ihom C).map g).right).hom (rbase_map _) w) :=
  (sLoop_post g w).symm

lemma e_c2 (m : ℕ) (W : SymmetricSpectrum) :
    (evSpectrum m).map (RTwist.twist W).hom ≫ ((evSpectrum m).map (TwistBlock.Ψ W) ≫ c2 m W) =
      (evSpectrum m).map ((RTwist.twist W).hom ≫ TwistBlock.Ψ W) ≫ c2 m W :=
  ((congrArg (· ≫ c2 m W) ((evSpectrum m).map_comp _ _)).trans (Category.assoc _ _ _)).symm

theorem cube2L_twist' (n : ℕ) (Z : SymmetricSpectrum) {r : ℕ}
    (p : Ω^ (Fin r) (|((evSpectrum n).obj ((ihom F1C).obj ((ihom F1C).obj Z))).right|) (rbase _)) :
    cube2L _ (basedLoopMap (SSet.toTop.map ((evSpectrum n).map
      ((RTwist.twist Z).hom ≫ TwistBlock.Ψ Z) ≫ c2 n Z).right).hom (rbase_map _) p) =
      basedLoopMap (SSet.toTop.map (actτ n Z).right).hom (rbase_map _)
        (GenLoop.congr _ (swL r) (cube2L ((evSpectrum (1 + 1 + n)).obj Z)
          (basedLoopMap (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ Z) ≫ c2 n Z).right).hom (rbase_map _) p))) :=
  cube2L_twist n Z p

lemma cube_trans' (W : SymmetricSpectrum) (n : ℕ) {r : ℕ}
    (p : Ω^ (Fin r) (|((evSpectrum n).obj ((ihom F1C).obj W)).right|) (rbase _)) :
    cube2L ((evSpectrum (1 + 1 + n)).obj W)
      (basedLoopMap (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ W) ≫ c2 n W).right).hom (rbase_map _)
        (basedLoopMap (SSet.toTop.map ((evSpectrum n).map ((ihom F1C).map (rMap W))).right).hom
          (rbase_map _) p)) =
      GenLoop.congr _ (swL r) (basedLoopMap (SSet.toTop.map (zrelG 1 1 n W).right).hom (rbase_map _)
        (Sg W (1 + n) (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht)
          (basedLoopMap (SSet.toTop.map ((cotLevelIso 1 C n).hom.app W).right).hom (rbase_map _) p)))) :=
  cube_trans W n p

/-- The twisted cube in `c2` coordinates. -/
lemma cube_tw (m : ℕ) (W : SymmetricSpectrum) {r : ℕ}
    (y : Ω^ (Fin r) (|((evSpectrum m).obj ((ihom F1C).obj W)).right|) (rbase _)) :
    cube2L ((evSpectrum (1 + 1 + m)).obj W) (basedLoopMap (SSet.toTop.map
        ((evSpectrum m).map ((ihom F1C).map (rMap W)) ≫ ((evSpectrum m).map (RTwist.twist W).hom ≫
          ((evSpectrum m).map (TwistBlock.Ψ W) ≫ c2 m W))).right).hom (rbase_map _) y) =
      basedLoopMap (SSet.toTop.map (actX W (tau2 m) ≫ zrelG 1 1 m W).right).hom (rbase_map _)
        (Sg W (1 + m) (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht)
          (basedLoopMap (SSet.toTop.map ((cotLevelIso 1 C m).hom.app W).right).hom (rbase_map _) y))) := by
  rw [e_c2, ← blm_comp, cube2L_twist', cube_trans', congr_invol, blm_comp, blm_congr (zrel_tau m W)]

/-- **The `σ1`-suspension of `R W` through `J`.** -/
lemma J_Sg (W : SymmetricSpectrum) (m : ℕ) {r : ℕ}
    (y : Ω^ (Fin r) (|((evSpectrum m).obj ((ihom F1C).obj W)).right|) (rbase _)) :
    J W m (Sg ((ihom F1C).obj W) m y) =
      GenLoop.congr _ (swL r) (basedLoopMap (SSet.toTop.map (actX W (tau2 m)).right).hom (rbase_map _)
        (Sg W (1 + m) (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht)
          (basedLoopMap (SSet.toTop.map ((cotLevelIso 1 C m).hom.app W).right).hom (rbase_map _) y)))) := by
  set P := basedLoopMap (SSet.toTop.map (ihom C |>.map (c1 (1 + m) W)).right).hom (rbase_map _)
    (basedLoopMap (SSet.toTop.map (c1 m ((ihom F1C).obj W)).right).hom (rbase_map _)
      (basedLoopMap (SSet.toTop.map ((evSpectrum m).map (rMap ((ihom F1C).obj W))).right).hom (rbase_map _) y))
    with hP
  have h1 : J W m (Sg ((ihom F1C).obj W) m y) =
      sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht)
        (sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht) P) := by
    unfold J
    rw [Sg_eq, blm_congr (rMap_c1 m ((ihom F1C).obj W)).symm, ← blm_comp, sLoop_post']
  have h2 : cube2L ((evSpectrum (1 + 1 + m)).obj W) (basedLoopMap (SSet.toTop.map
        ((evSpectrum m).map ((ihom F1C).map (rMap W)) ≫ ((evSpectrum m).map (RTwist.twist W).hom ≫
          ((evSpectrum m).map (TwistBlock.Ψ W) ≫ c2 m W))).right).hom (rbase_map _) y) =
      basedLoopMap (SSet.toTop.map (zrelG 1 1 m W).right).hom (rbase_map _)
        (cube2L ((evSpectrum (1 + (1 + m))).obj W)
          (basedLoopMap (SSet.toTop.map (RealizedLoopShiftTwist.phiC ((evSpectrum (1 + (1 + m))).obj W)).right).hom
            (rbase_map _) P)) := by
    rw [← cube2L_post, hP, blm_comp, blm_comp, blm_comp, blm_comp, ← blm_congr (bridge_comp m W)]
    rfl
  have h3 := (h2.symm.trans (cube_tw m W y)).trans (blm_comp _ _ _).symm
  have h4 := blm_iso_injective (zrelG 1 1 m W) _ _ h3
  rw [h1, ← congr_invol (sLoop _ _ _ (sLoop _ _ _ P)), ← cube2L_phi, h4]

/-- **The sign law passes from `W` to `R W`.** -/
theorem signP_R (W : SymmetricSpectrum) (m : ℕ) [SSet.KanComplex ((evSpectrum (1 + (1 + m))).obj W).right]
    (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) (hW : SignP W (1 + m) (s4 m s)) : SignP ((ihom F1C).obj W) m s := by
  intro r y
  refine cls_zpow_transport (J W m) (J_inj W m) (J_symm W m) _ _ _ ?_
  set u := sLoop (rEv1 _) (rEv1_base _) (fun w _ ht => rEv1_end _ w ht)
    (basedLoopMap (SSet.toTop.map ((cotLevelIso 1 C m).hom.app W).right).hom (rbase_map _) y)
  have hs := hW (r + 1) u
  rw [sign_s4] at hs
  rw [J_act, J_Sg, ← congr_basedLoopMap (SSet.toTop.map (actX W (ws s)).right).hom, CubeSwap.congr_swap_eq_inv _ _ (swL_ne (r + 1)),
    CubeSwap.congr_swap_eq_inv _ _ (swL_ne (r + 1))]
  rw [blm_comp, blm_congr (act_s4 W m s), ← blm_comp,
    SignTransport.cls_basedLoopMap, SignTransport.cls_basedLoopMap]
  rw [← SignTransport.cls_basedLoopMap (SSet.toTop.map (actX W (s4 m s)).right).hom, hs, map_zpow, inv_zpow,
    SignTransport.cls_basedLoopMap]

end StableAdams.ConnectiveComplexKTheory.SymStab.SignR
