module

public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.SuspensionClass
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.LevelKan
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.PreservedByLoopShift
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.SignLaw.Transport
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The sign law on all iterates `R^j E`, and the iterated twist

* `sign_base_gen`: `suspLoop_sign_of_surjective` transported to the `rbase` loop shift along
  `rPsi (circStruct E k)` (`rPsi_circ`, `rb_eq`);
* **`signP_of_levelW`**: for `f : F₀K ⟶ E` level weak, `SignP E m s` for every level `m` and every
  `s ∈ Σ_{1+m}` (`sigma1_circ` via `sigma1_inv`, conjugation by the ordered identification);
* **`signP_Rpow`**: `SignP (R^j E) m s` for all `j, m, s` (`signP_R`, by induction on `j`);
* **`twQ_Rpow`**: `TwQ (R^j E)` for all `j`, and **`twistPow_agree_E`**: for every `i`,
  `R^{i+1}(r_E) ≫ twistPow (i+1) E` and `R^{i+1}(r_E)` agree on all positive homotopy groups of all
  levels (`twistPow_agree`), for the level-Kan `E` with a level weak `F₀K ⟶ E`.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.SignAll

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.ConnectiveComplexKTheory.SymStab.TowerLevel StableAdams.GammaSpaceHomotopyTheory
open StableAdams.ConnectiveComplexKTheory.SymStab.SuspCube StableAdams.ConnectiveComplexKTheory.SymStab.TwistCube StableAdams.ConnectiveComplexKTheory.SymStab.TwistSign
open StableAdams.ConnectiveComplexKTheory.SymStab.TwistIter StableAdams.ConnectiveComplexKTheory.SymStab.TowerTwist
open StableAdams.ConnectiveComplexKTheory.SymStab.SignSusp StableAdams.ConnectiveComplexKTheory.SymStab.SignR StableAdams.ConnectiveComplexKTheory.SymStab.RTwistIter
open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle
local notation "𝔪" => FiniteBijection.mk

variable (K : PointedSSet.{0})

/-- The sign law on the `rbase` loop shift along `rPsi (circStruct E k)`. -/
theorem sign_base_gen {E : SymmetricSpectrum} (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E) (k r : ℕ)
    (hs : Function.Surjective (basedHomotopyGroupMap (N := Fin (r + 1))
      (Spectrum.realMap (forgetSeq.map f) k).f (Spectrum.realMap (forgetSeq.map f) k).map_pt))
    (t : 𝔪 (k + 1) ⟶ 𝔪 (k + 1)) (y : Ω^ (Fin (r + 1)) (|((evSpectrum k).obj E).right|) (rbase _)) :
    CubeSwap.cls (basedLoopMap (SSet.toTop.map (actX E t).right).hom (rbase_map _)
        (sLoop (rPsi (circStruct E k)) (rPsi_base _) (fun y _ ht => rPsi_end _ y ht) y)) =
      CubeSwap.cls (sLoop (rPsi (circStruct E k)) (rPsi_base _) (fun y _ ht => rPsi_end _ y ht) y) ^
        ((Equiv.Perm.sign t.toEquiv : ℤˣ) : ℤ) := by
  have key : ∀ (a₀ : |((evSpectrum k).obj E).right|) (_ : (forgetSeq.obj E).rb k = a₀)
      (b₀ : |((evSpectrum (k + 1)).obj E).right|) (_ : (forgetSeq.obj E).rb (k + 1) = b₀)
      (hb : ∀ t, rPsi (circStruct E k) (a₀, t) = b₀)
      (he : ∀ y t, (t = 0 ∨ t = 1) → rPsi (circStruct E k) (y, t) = b₀)
      (hg : SignTransport.actZ E (k + 1) t b₀ = b₀) (q : Ω^ (Fin (r + 1)) _ a₀),
      CubeSwap.cls (basedLoopMap (SignTransport.actZ E (k + 1) t) hg (sLoop (rPsi (circStruct E k)) hb he q)) =
        CubeSwap.cls (sLoop (rPsi (circStruct E k)) hb he q) ^ ((Equiv.Perm.sign t.toEquiv : ℤˣ) : ℤ) := by
    intro a₀ ha b₀ hb₀ hb he hg q
    subst ha
    subst hb₀
    have e : sLoop (rPsi (circStruct E k)) hb he q = (forgetSeq.obj E).suspLoop k (r + 1) q := by
      apply Subtype.ext
      ext z
      exact rPsi_circ E k _
    rw [e]
    exact SignTransport.suspLoop_sign_of_surjective K f k (r + 1) hs t q
  exact key _ (TwistSign.rb_eq E k) _ (TwistSign.rb_eq E (k + 1)) _ _ _ y

/-- The ordered identification `𝔪 (k+1) ⟶ 𝔪 (1+k)`. -/
abbrev oc (k : ℕ) : 𝔪 (k + 1) ⟶ 𝔪 (1 + k) := (FiniteBijection.isoMk (finCongr (Nat.add_comm 1 k))).inv

lemma sign_conj_oc (k : ℕ) (s : 𝔪 (1 + k) ⟶ 𝔪 (1 + k)) :
    Equiv.Perm.sign (oc k ≫ s ≫ Groupoid.inv (oc k)).toEquiv = Equiv.Perm.sign s.toEquiv := by
  have e : (oc k ≫ s ≫ Groupoid.inv (oc k)).toEquiv =
      ((oc k).toEquiv.symm.symm.trans s.toEquiv).trans (oc k).toEquiv.symm := rfl
  rw [e, Equiv.Perm.sign_symm_trans_trans]

/-- **The sign law on the base spectrum.** -/
theorem signP_of_levelW {E : SymmetricSpectrum} (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E)
    (hf : levelW f) (m : ℕ) (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)) : SignP E m s := by
  intro r y
  have hS : Sg E m y = basedLoopMap (SSet.toTop.map (evMap E (oc m)).right).hom (rbase_map _)
      (sLoop (rPsi (circStruct E m)) (rPsi_base _) (fun y _ ht => rPsi_end _ y ht) y) := by
    unfold Sg
    exact sLoop_comp _ _ _ _ _ _ _ _ (fun v => by rw [sigma1_inv]; exact rPsi_comp _ _ v) y
  have h0 : oc m ≫ s = (oc m ≫ s ≫ Groupoid.inv (oc m)) ≫ oc m := by
    simp only [Category.assoc, Groupoid.inv_comp, Category.comp_id]
  have hc : evMap E (oc m) ≫ actX E s = actX E (oc m ≫ s ≫ Groupoid.inv (oc m)) ≫ evMap E (oc m) :=
    ((E.X.functor.map_comp _ _).symm.trans (congrArg E.X.functor.map h0)).trans (E.X.functor.map_comp _ _)
  rw [hS, blm_comp, blm_congr hc, ← blm_comp, SignTransport.cls_basedLoopMap,
    SignTransport.cls_basedLoopMap]
  rw [← SignTransport.cls_basedLoopMap (SSet.toTop.map (actX E (oc m ≫ s ≫ Groupoid.inv (oc m))).right).hom]
  rw [sign_base_gen K f m r (surj_of_levelW hf m r) _ y, map_zpow, sign_conj_oc]
  rfl

/-- The sign law at all levels and permutations. -/
def AllSign (X : SymmetricSpectrum) : Prop := ∀ (m : ℕ) (s : 𝔪 (1 + m) ⟶ 𝔪 (1 + m)), SignP X m s

lemma allSign_R {X : SymmetricSpectrum} (hX : IsLevelKan X) (h : AllSign X) : AllSign ((ihom F1C).obj X) :=
  fun m s => by
    have := kan_lev hX (1 + (1 + m))
    exact signP_R X m s (h (1 + m) (s4 m s))

lemma allSign_Rpow (j : ℕ) : ∀ {X : SymmetricSpectrum}, IsLevelKan X → AllSign X → AllSign ((Rpow j).obj X) := by
  induction j with
  | zero => intro X _ h; exact h
  | succ j ih => intro X hX h; exact ih (R_isLevelKan hX) (allSign_R hX h)

/-- **The sign law on every iterate.** -/
theorem signP_Rpow {E : SymmetricSpectrum} (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E)
    (hf : levelW f) (hE : IsLevelKan E) (j : ℕ) : AllSign ((Rpow j).obj E) :=
  allSign_Rpow j hE (signP_of_levelW K f hf)

/-- **`TwQ` on every iterate.** -/
theorem twQ_Rpow {E : SymmetricSpectrum} (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E)
    (hf : levelW f) (hE : IsLevelKan E) (j : ℕ) : TwQ ((Rpow j).obj E) :=
  twQ_of_signP _ (Rpow_isLevelKan j hE) (fun n => signP_Rpow K f hf hE j (1 + n) (tau2 n))

/-- **The iterated twist fixes the transition images of the `R^∞` tower of `E`.** -/
theorem twistPow_agree_E {E : SymmetricSpectrum} (f : (StableAdams.SectionedFibrationClassification.SymSp.freeSpectrum 0).obj K ⟶ E)
    (hf : levelW f) (hE : IsLevelKan E) (i : ℕ) :
    PiAgree ((Rpow (i + 1)).map (rMap E) ≫ (twistPow (i + 1) E).hom) ((Rpow (i + 1)).map (rMap E)) :=
  twistPow_agree i E hE (twQ_Rpow K f hf hE)

end StableAdams.ConnectiveComplexKTheory.SymStab.SignAll
