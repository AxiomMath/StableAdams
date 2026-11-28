module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.CommaPush
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.Localization.Torsor
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.IndexFiltration
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.InitialObjectAcyclic
public import StableAdams.AlgebraicTopology.KTheory.GroupCompletion.TelescopeCategory.StabilizationToLevel
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Compactness.CompactlyGenerated.QuotientPresentation
import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.QuasiIso
import StableAdams.AlgebraicTopology.GammaSpace.May.Category.SingularNerveProductEquiv
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The comma categories of `𝒯 ⊂ S⁻¹𝒰` are acyclic, and `H_*(B_sing 𝒯) ≅ H_*(B_sing S⁻¹𝒰)`

For an object `b = (b₁, b₂)` of `S⁻¹𝒰`, **`tComma b = b ↓ (𝒯 ⊂ S⁻¹𝒰)`** has objects `(a, u : b → a)` and arrows of `𝒯`.

* Generic: **`fullLift`**, **`fullIncl`**, the compactly generated product `I × X` (`cg_I_prod`);
* **`cLow b k`**: the part with `a₂ ≤ k` (the index filtration `cIdx`). **`cPush b k`** pushes along the
  stabilization to level `K = k + b₂` (`stabToLevel`), with the same homology map as the inclusion
  (`cPush_homologyMap`), and lands in **`sD b k`**: level `K`, with `β` supported on the first `k` rows;
* **`rotPath b k`**: the path of functors `θ ↦ ((a, u) ↦ (a, u ≫ (1, W_θ, 0)))` on `sD b k`. Here
  `W_θ = rotW β e (cos πθ/2) (sin πθ/2)` rotates `β` onto the embedding `e = eV k b₂` of the last `b₂`
  coordinates. It commutes with the level arrows of `𝒯` (`rotU_tgt`), is the inclusion at `θ = 0`
  (`rotF_zero`), and lands in the fixed-`β` fibre **`sE b k`** at `θ = 1` (`rotF_one_mem`);
* **`acyclic_cE`**: the fixed-`β` fibre has a continuous initial contraction by the torsor arrows `torArr`
  (`ιE`, `cE_unique`), so it is integrally acyclic;
* **`acyclic_tComma`**: every class of `H_q(tComma b)` comes from some `cLow b k` and factors through the acyclic
  fibre, so `tComma b` is integrally acyclic;
* **`tValH_bijective`**: by the homological Theorem A (`isIso_homologyMap_of_acyclic`,
  discrete object space of `S⁻¹𝒰`), the actual map `tValH q : H_q(B_sing 𝒯; ℤ) → H_q(B_sing S⁻¹𝒰; ℤ)` is bijective
  in every degree.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification Topology unitInterval StableAdams.ConnectiveComplexKTheory.Graded
open StableAdams.ConnectiveComplexKTheory.HomologicalFibre

namespace StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv

open StableAdams.ConnectiveComplexKTheory.KGeom

/-! ### Generic helpers -/

section Generic

variable {C A : ContArrowCat.{0}} {s : Set A.Ob}

/-- **A functor whose objects lie in `s`, as a functor into the full subcategory.** -/
def fullLift (F : ContArrowFunctor C A) (hF : ∀ c, F.obMap c ∈ s) : ContArrowFunctor C (fullSub A s) where
  obMap c := (⟨F.obMap c, hF c⟩ : s)
  morMap f := (⟨F.morMap f, by rw [F.src_morMap]; exact hF _, by rw [F.tgt_morMap]; exact hF _⟩ : subMor A s)
  continuous_obMap := by
    have := C.cgOb
    exact continuous_toKSpace_of (F.continuous_obMap.subtype_mk _)
  continuous_morMap := by
    have := C.cgMor
    exact continuous_toKSpace_of (F.continuous_morMap.subtype_mk _)
  src_morMap f := Subtype.ext (F.src_morMap f)
  tgt_morMap f := Subtype.ext (F.tgt_morMap f)
  morMap_ident a := Subtype.ext (F.morMap_ident a)
  morMap_comp f g h := Subtype.ext (F.morMap_comp f g h)

theorem fullLift_comp (F : ContArrowFunctor C A) (hF : ∀ c, F.obMap c ∈ s) :
    (fullLift F hF).comp (subValF A s) = F := ContArrowFunctor.ext' rfl rfl

/-- The inclusion of full subcategories `s ⊆ s'`. -/
def fullIncl {s' : Set A.Ob} (h : s ⊆ s') : ContArrowFunctor (fullSub A s) (fullSub A s') :=
  fullLift (subValF A s) fun c => h (show s from c).2

theorem fullIncl_comp {s' : Set A.Ob} (h : s ⊆ s') : (fullIncl h).comp (subValF A s') = subValF A s :=
  fullLift_comp _ _

instance cg_I_prod (X : Type) [TopologicalSpace X] [UCompactlyGeneratedSpace.{0} X] :
    UCompactlyGeneratedSpace.{0} (I × X) :=
  have : UCompactlyGeneratedSpace.{0} (X × I) := StableAdams.AlgebraicPermutativeCategories.compactlyGenerated_prod
  uCompactlyGeneratedSpace_of_coinduced (Homeomorph.prodComm X I).continuous
    (Homeomorph.prodComm X I).coinduced_eq.symm

end Generic

/-! ### The comma category and its filtration -/

variable (b : sContPermCat.toContArrowCat.Ob)

/-- **The comma category `b ↓ (𝒯 ⊂ S⁻¹𝒰)`.** -/
abbrev tComma : ContArrowCat.{0} := commaCat telValF b

variable {b}

/-- The connecting arrow of a comma object, as an arrow of `S⁻¹𝒰`. -/
abbrev cS (p : (tComma b).Ob) : SMor := cU p

/-- The object of `𝒯` of a comma object. -/
abbrev cA (p : (tComma b).Ob) : ℕ × ℕ := (commaForget telValF b).obMap p

theorem cS_src (p : (tComma b).Ob) : ((cS p).m, (cS p).n) = (show ℕ × ℕ from b) := cU_src p

theorem cS_tgt (p : (tComma b).Ob) : ((cS p).M, (cS p).N) = cA p := cU_tgt p

theorem continuous_cS : Continuous fun p : (tComma b).Ob => cS p := continuous_cU

theorem continuous_cA : Continuous fun p : (tComma b).Ob => cA p := (commaForget telValF b).continuous_obMap

variable (b)

/-- **The second index of a comma object.** -/
def cIdx (p : (tComma b).Ob) : ℕ := (cA p).2

theorem continuous_cIdx : Continuous (cIdx b) :=
  (continuous_of_discreteTopology (f := fun d : ℕ × ℕ => d.2)).comp continuous_cA

/-- **The part of the comma category with `a₂ ≤ k`.** -/
abbrev cLow (k : ℕ) : ContArrowCat.{0} := gLowCat (tComma b) (cIdx b) k

/-- Its inclusion. -/
abbrev cLowI (k : ℕ) : ContArrowFunctor (cLow b k) (tComma b) := subValF (tComma b) (gLowSet _ (cIdx b) k)

variable {b}

theorem cLow_le {k : ℕ} (c : (cLow b k).Ob) : (cA ((cLowI b k).obMap c)).2 ≤ k := (show gLowSet _ (cIdx b) k from c).2

variable (b)

/-- The forgetful functor `cLow b k → 𝒯_{≤K}`, for `k ≤ K`. -/
def cLowL {k K : ℕ} (hk : k ≤ K) : ContArrowFunctor (cLow b k) (lowCat K) :=
  fullLift ((cLowI b k).comp (commaForget telValF b)) fun c => le_trans (cLow_le c) hk

/-! ### Pushing to the level `K = k + b₂` -/

/-- The level. -/
abbrev lvK (k : ℕ) : ℕ := k + (show ℕ × ℕ from b).2

/-- The transported object functor `cLow b k → 𝒯`. -/
abbrev cPushK (k : ℕ) : ContArrowFunctor (cLow b k) telCat :=
  (cLowL b (Nat.le_add_right k _)).comp ((transportF (lvK b k)).comp (stageT (lvK b k)))

/-- The stabilization transformation, restricted to the comma category. -/
def cPushT (k : ℕ) : ContArrowFunctor.ContNatTrans ((cLowI b k).comp (commaForget telValF b)) (cPushK b k) :=
  whiskerNat (cLowL b (Nat.le_add_right k _)) (stabToLevel (lvK b k))

/-- **The pushed functor**: `(a, u) ↦ (stage_K(transport a), u ≫ stab_a)`. -/
abbrev cPush (k : ℕ) : ContArrowFunctor (cLow b k) (tComma b) := commaPush (cLowI b k) (cPushK b k) (cPushT b k)

/-- **The inclusion of `cLow b k` and the pushed functor agree on integral homology.** -/
theorem cPush_homologyMap (k q : ℕ) :
    SSet.homologyMap (cLowI b k).singNerveMap Zc q = SSet.homologyMap (cPush b k).singNerveMap Zc q :=
  commaPush_homologyMap _ _ _ q

/-! ### The level sub-comma -/

/-- **Objects at level `K` whose `β` is supported on the first `k` rows.** -/
def sD (k : ℕ) : Set (tComma b).Ob := {p | (cA p).2 = lvK b k ∧ RS k (show ℕ × ℕ from b).2 (cS p).β}

theorem sComp_stab_beta (f : SMor) (g : telCat.Mor) (h) :
    (sComp f (show telMor from g).1 h).β = f.β := sComp_beta_tel f _ h (show telMor from g).2

theorem cPush_mem (k : ℕ) (c : (cLow b k).Ob) : (cPush b k).obMap c ∈ sD b k := by
  refine ⟨?_, ?_⟩
  · change (0 + lvK b k) = lvK b k
    exact Nat.zero_add _
  · have e : (show SMor from pushU (cLowI b k) (cPushK b k) (cPushT b k) c).β = (cS ((cLowI b k).obMap c)).β :=
      sComp_stab_beta _ _ (push_ok (cLowI b k) (cPushK b k) (cPushT b k) c)
    change RS k _ (show SMor from pushU (cLowI b k) (cPushK b k) (cPushT b k) c).β
    rw [e]
    have h1 := cS_src ((cLowI b k).obMap c)
    have h2 := cS_tgt ((cLowI b k).obMap c)
    have hle := cLow_le c
    have hn : (cS ((cLowI b k).obMap c)).n = (show ℕ × ℕ from b).2 := congrArg Prod.snd h1
    have hN : (cS ((cLowI b k).obMap c)).N = (cA ((cLowI b k).obMap c)).2 := congrArg Prod.snd h2
    exact RS_mono (cS ((cLowI b k).obMap c)).sβ (by omega) (by omega)

/-! ### The rotation of `β` into the last coordinates -/

/-- The level sub-comma. -/
abbrev cD (k : ℕ) : ContArrowCat.{0} := fullSub (tComma b) (sD b k)

/-- The embedding `ℂ^r → ℂ^{k + r}` onto the last `r` coordinates. -/
def eV (k r : ℕ) : ℕ → ℕ → ℂ := blk2 k 0 0 (idV r)

theorem RS_eV (k r : ℕ) : RS (k + r) r (eV k r) := by
  have := RS_blk2 (RS_zero k 0) (RS_idV r); rwa [Nat.zero_add] at this

theorem eV_ct_eV (k r : ℕ) : mmV (k + r) (ctV (eV k r)) (eV k r) = idV r := by
  rw [eV, ctV_blk2, ctV_zero, ctV_idV, mmV_blk2, blk2_zero_left, mmV_idV_idV]

theorem eV_ct_beta {k r : ℕ} {β : ℕ → ℕ → ℂ} (hβ : RS k r β) : mmV (k + r) (ctV (eV k r)) β = 0 := by
  have hb : β = blk2 k r β 0 := (blk2_zero_right hβ _ (fun _ _ => rfl)).symm
  rw [hb, eV, ctV_blk2, ctV_zero, ctV_idV, mmV_blk2, mmV_zero_left, mmV_zero_right, blk2_zero]

variable {b}

/-- The connecting arrow of an object of the level sub-comma. -/
abbrev dS {k : ℕ} (p : (cD b k).Ob) : SMor := cS (show sD b k from p).1

theorem dS_N {k : ℕ} (p : (cD b k).Ob) : (dS p).N = lvK b k :=
  (congrArg Prod.snd (cS_tgt _)).trans (show sD b k from p).2.1

theorem dS_n {k : ℕ} (p : (cD b k).Ob) : (dS p).n = (show ℕ × ℕ from b).2 := congrArg Prod.snd (cS_src _)

theorem dS_m {k : ℕ} (p : (cD b k).Ob) : (dS p).m = (show ℕ × ℕ from b).1 := congrArg Prod.fst (cS_src _)

theorem dS_beta {k : ℕ} (p : (cD b k).Ob) : RS k (show ℕ × ℕ from b).2 (dS p).β := (show sD b k from p).2.2

theorem continuous_dS {k : ℕ} : Continuous fun p : (cD b k).Ob => dS p :=
  continuous_cS.comp (subValF (tComma b) (sD b k)).continuous_obMap

/-- **The rotation relations** for `β` and the last-coordinate embedding. -/
theorem rotRel {k : ℕ} (p : (cD b k).Ob) :
    RotRel (toM (lvK b k) (dS p).β) (toM (lvK b k) (eV k (show ℕ × ℕ from b).2)) (dP (lvK b k) (show ℕ × ℕ from b).2) where
  bb := by
    rw [← toM_ctV, ← toM_mmV]
    have e := (dS p).e2
    rw [dS_N, dS_n] at e
    rw [e]
  ee := by rw [← toM_ctV, ← toM_mmV, eV_ct_eV]
  eb := by rw [← toM_ctV, ← toM_mmV, eV_ct_beta (dS_beta p), toM_zero]
  bd := by rw [← toM_mmV, mmV_idV_right (colS (dS_beta p)) (Nat.le_add_left _ _)]
  ed := by rw [← toM_mmV, mmV_idV_right (colS (RS_eV k _)) (Nat.le_add_left _ _)]

/-- The cosine of the rotation angle `πθ/2`. -/
def rc (θ : I) : ℝ := Real.cos (Real.pi * θ / 2)

/-- The sine of the rotation angle `πθ/2`. -/
def rs (θ : I) : ℝ := Real.sin (Real.pi * θ / 2)

theorem rc_sq (θ : I) : rc θ ^ 2 + rs θ ^ 2 = 1 := Real.cos_sq_add_sin_sq _

theorem continuous_rc : Continuous rc :=
  Real.continuous_cos.comp ((continuous_const.mul continuous_subtype_val).div_const 2)

theorem continuous_rs : Continuous rs :=
  Real.continuous_sin.comp ((continuous_const.mul continuous_subtype_val).div_const 2)

theorem rc_zero : rc 0 = 1 := by simp [rc]
theorem rs_zero : rs 0 = 0 := by simp [rs]
theorem rc_one : rc 1 = 0 := by simp [rc]
theorem rs_one : rs 1 = 1 := by simp [rs]

/-- **The rotation unitary** of an object, at time `θ`. -/
def rotMat {k : ℕ} (θ : I) (p : (cD b k).Ob) : Matrix (Fin (lvK b k)) (Fin (lvK b k)) ℂ :=
  rotW (toM (lvK b k) (dS p).β) (toM (lvK b k) (eV k (show ℕ × ℕ from b).2)) (rc θ) (rs θ)

/-- The β-side rotation arrow of an object. -/
def rotArr {k : ℕ} (θ : I) (p : (cD b k).Ob) : SMor :=
  betaArr (dS p).M (lvK b k) (rotMat θ p) (rotW_unitary (rotRel p) (rc_sq θ)) (rotW_unitary' (rotRel p) (rc_sq θ))

/-- **The rotated connecting arrow** `u ≫ (1, W_θ, 0)`. -/
def rotU {k : ℕ} (θ : I) (p : (cD b k).Ob) : SMor := sComp (dS p) (rotArr θ p) (Prod.ext rfl (dS_N p))

theorem rotU_congr {k : ℕ} (θ : I) {p p' : (cD b k).Ob} (e : p = p') : rotU θ p = rotU θ p' := by subst e; rfl

theorem rotOb_mem {k : ℕ} (θ : I) (p : (cD b k).Ob) :
    (cA (show sD b k from p).1, rotU θ p) ∈ CObj telValF b := by
  refine ⟨cS_src _, ?_⟩
  change ((rotU θ p).M, (rotU θ p).N) = cA (show sD b k from p).1
  exact ((Prod.ext rfl (dS_N p).symm : ((rotU θ p).M, (rotU θ p).N) = ((dS p).M, (dS p).N))).trans (cS_tgt _)

/-- The rotated object. -/
def rotOb {k : ℕ} (θ : I) (p : (cD b k).Ob) : (tComma b).Ob :=
  (⟨(cA (show sD b k from p).1, rotU θ p), rotOb_mem θ p⟩ : CObj telValF b)

/-- The rotated arrow. -/
def rotMor {k : ℕ} (θ : I) (q : (cD b k).Mor) : (tComma b).Mor :=
  (⟨((show CMor telValF b from (show subMor (tComma b) (sD b k) from q).1).1.1, rotU θ ((cD b k).src q)),
    rotOb_mem θ ((cD b k).src q)⟩ : CMor telValF b)

theorem sComp_congr {f f' g g' : SMor} (ef : f = f') (eg : g = g') (h h') : sComp f g h = sComp f' g' h' := by
  subst ef; subst eg; rfl

theorem rotU_ok {k : ℕ} (θ : I) (q : (cD b k).Mor) :
    sContPermCat.toContArrowCat.tgt (rotU θ ((cD b k).src q)) = sContPermCat.toContArrowCat.src
      (telValF.morMap (show CMor telValF b from (show subMor (tComma b) (sD b k) from q).1).1.1) :=
  (rotOb_mem θ _).2.trans (telValF.src_morMap _).symm

/-- **The rotated target equals the rotation of the target.** -/
theorem rotU_tgt {k : ℕ} (θ : I) (q : (cD b k).Mor) (hp) :
    sContPermCat.toContArrowCat.comp (rotU θ ((cD b k).src q))
      (telValF.morMap (show CMor telValF b from (show subMor (tComma b) (sD b k) from q).1).1.1) hp =
      rotU θ ((cD b k).tgt q) := by
  let Q := (show subMor (tComma b) (sD b k) from q)
  let h := (show CMor telValF b from Q.1).1.1
  let g : SMor := telValF.morMap h
  let v : SMor := dS ((cD b k).src q)
  have hsrc : (g.m, g.n) = cA (show sD b k from (cD b k).src q).1 := rfl
  have htgt : (g.M, g.N) = cA (show sD b k from (cD b k).tgt q).1 := rfl
  have hgn : g.n = lvK b k := (congrArg Prod.snd hsrc).trans (show sD b k from (cD b k).src q).2.1
  have hgN : g.N = lvK b k := (congrArg Prod.snd htgt).trans (show sD b k from (cD b k).tgt q).2.1
  have hgβ : g.β = idV g.n := (show telMor from h).2
  have hgφ : g.φ = 0 := telArr_phi_zero g hgβ (hgN.trans hgn.symm)
  have e3 : (v.M, v.N) = (g.m, g.n) := (cS_tgt _).trans hsrc.symm
  have hvβ : (dS ((cD b k).tgt q)).β = v.β := sComp_stab_beta v h e3
  have eW : rotMat θ ((cD b k).tgt q) = rotMat θ ((cD b k).src q) := by
    unfold rotMat; rw [hvβ]
  have h1 := rotW_unitary (rotRel ((cD b k).src q)) (rc_sq θ)
  have h2 := rotW_unitary' (rotRel ((cD b k).src q)) (rc_sq θ)
  have e1 := sComp_betaArr_comm v g (lvK b k) (rotMat θ ((cD b k).src q)) h1 h2 (dS_N _) hgn hgN hgβ hgφ
    (Prod.ext rfl (dS_N _)) hp e3 (Prod.ext rfl hgN)
  have eR : rotArr θ ((cD b k).tgt q) = betaArr g.M (lvK b k) (rotMat θ ((cD b k).src q)) h1 h2 := by
    unfold rotArr; exact betaArr_congr rfl eW _ _ _ _
  refine e1.trans ?_
  unfold rotU
  exact sComp_congr rfl eR.symm _ _

/-! ### Joint continuity of the rotation -/

theorem continuous_rotArr {k : ℕ} : Continuous fun x : I × (cD b k).Ob => rotArr x.1 x.2 := by
  refine continuous_smor_fam ?_
  have hd : Continuous fun x : I × (cD b k).Ob => dS x.2 := continuous_dS.comp continuous_snd
  have hM : Continuous fun x : I × (cD b k).Ob => (dS x.2).M := cont_M.comp hd
  change Continuous fun x : I × (cD b k).Ob => ((((dS x.2).M, lvK b k, (dS x.2).M, lvK b k) : ℕ × ℕ × ℕ × ℕ),
    (idV (dS x.2).M, mext (rotMat x.1 x.2), (0 : ℕ → ℕ → ℂ)))
  refine (hM.prodMk (continuous_const.prodMk (hM.prodMk continuous_const))).prodMk
    (((continuous_of_discreteTopology (f := idV)).comp hM).prodMk (((continuous_mext _).comp ?_).prodMk
      continuous_const))
  exact continuous_rotW ((continuous_toM _).comp (cont_β.comp hd)) continuous_const
    (continuous_rc.comp continuous_fst) (continuous_rs.comp continuous_fst)

theorem continuous_rotU {k : ℕ} : Continuous fun x : I × (cD b k).Ob => rotU x.1 x.2 := by
  have hd : Continuous fun x : I × (cD b k).Ob => dS x.2 := continuous_dS.comp continuous_snd
  have hp : Continuous fun x : I × (cD b k).Ob => (⟨(dS x.2, rotArr x.1 x.2), Prod.ext rfl (dS_N x.2)⟩ :
      {p : SMor × SMor // (p.1.M, p.1.N) = (p.2.m, p.2.n)}) := (hd.prodMk continuous_rotArr).subtype_mk _
  exact continuous_sComp.comp hp

theorem continuous_rotOb {k : ℕ} : Continuous fun x : I × (cD b k).Ob => rotOb x.1 x.2 := by
  have := (cD b k).cgOb
  exact toK (Y := CObj telValF b) (((continuous_cA.comp ((subValF (tComma b) (sD b k)).continuous_obMap.comp
    continuous_snd)).prodMk continuous_rotU).subtype_mk _)

theorem continuous_rotMor {k : ℕ} : Continuous fun x : I × (cD b k).Mor => rotMor x.1 x.2 := by
  have := (cD b k).cgMor
  have hh : Continuous fun x : I × (cD b k).Mor =>
      (show CMor telValF b from (show subMor (tComma b) (sD b k) from x.2).1).1.1 :=
    continuous_fst.comp (continuous_subtype_val.comp ((continuous_kspace_val (Y := CMor telValF b)).comp
      ((subValF (tComma b) (sD b k)).continuous_morMap.comp continuous_snd)))
  exact toK (Y := CMor telValF b) ((hh.prodMk (continuous_rotU.comp (continuous_fst.prodMk
    ((cD b k).continuous_src.comp continuous_snd)))).subtype_mk _)

variable (b)

/-- **The rotation functor at time `θ`.** -/
def rotF (k : ℕ) (θ : I) : ContArrowFunctor (cD b k) (tComma b) where
  obMap := rotOb θ
  morMap := rotMor θ
  continuous_obMap := continuous_rotOb.comp (continuous_const.prodMk continuous_id)
  continuous_morMap := continuous_rotMor.comp (continuous_const.prodMk continuous_id)
  src_morMap _ := rfl
  tgt_morMap q := Subtype.ext (Prod.ext rfl (rotU_tgt θ q (rotU_ok θ q)))
  morMap_ident p := Subtype.ext (Prod.ext rfl (rotU_congr θ ((cD b k).src_ident p)))
  morMap_comp f g h := Subtype.ext (Prod.ext rfl (rotU_congr θ ((cD b k).src_comp f g h)))

/-- **The rotation path** of functors `cD b k → tComma b`. -/
def rotPath (k : ℕ) : FunctorPath (cD b k) (tComma b) where
  F := rotF b k
  cont_ob := continuous_rotOb
  cont_mor := continuous_rotMor

variable {b}

theorem rotU_zero {k : ℕ} (p : (cD b k).Ob) : rotU 0 p = dS p := by
  have hW : rotMat 0 p = 1 := by unfold rotMat; rw [rc_zero, rs_zero]; exact rotW_one_zero _ _
  refine SMor.ext rfl rfl rfl (dS_N p).symm ?_ ?_ ?_
  · exact sComp_betaArr_alpha _ _ _ _ _ _
  · change mmV (lvK b k) (mext (rotMat 0 p)) (dS p).β = (dS p).β
    rw [hW, mext_one]
    exact mmV_idV_left (fun i j hi => rowS (dS p).sβ i j (by rw [dS_N]; exact hi)) le_rfl
  · have e := sComp_betaArr_phi (dS p) (lvK b k) (rotMat 0 p) (rotW_unitary (rotRel p) (rc_sq 0))
      (rotW_unitary' (rotRel p) (rc_sq 0)) (Prod.ext rfl (dS_N p))
    refine e.trans ?_
    rw [hW, mext_one, ctV_idV]
    exact mmV_idV_right (fun i j hj => colS (dS p).sφ i j (by rw [dS_N]; exact hj)) le_rfl

variable (b)

/-- **At time `0` the rotation is the inclusion.** -/
theorem rotF_zero (k : ℕ) : rotF b k 0 = subValF (tComma b) (sD b k) :=
  ContArrowFunctor.ext' (funext fun p => Subtype.ext (Prod.ext rfl (rotU_zero p)))
    (funext fun q => Subtype.ext (Prod.ext rfl (rotU_zero _)))

/-! ### The fixed-`β` fibre -/

/-- **Objects `(a⁰, u)` with `β = e`**, `a⁰ = (b₁ + k, k + b₂)`. -/
def sE (k : ℕ) : Set (tComma b).Ob :=
  {p | cA p = ((show ℕ × ℕ from b).1 + k, lvK b k) ∧ (cS p).β = eV k (show ℕ × ℕ from b).2}

variable {b}

theorem rotF_one_mem {k : ℕ} (p : (cD b k).Ob) : (rotF b k 1).obMap p ∈ sE b k := by
  refine ⟨?_, ?_⟩
  · change cA (show sD b k from p).1 = _
    refine (cS_tgt _).symm.trans (Prod.ext ?_ (dS_N p))
    have h := (dS p).hrank
    rw [dS_m, dS_N, dS_n] at h
    change (dS p).M = _
    unfold lvK at h
    omega
  · change (rotU 1 p).β = _
    change mmV (lvK b k) (mext (rotMat 1 p)) (dS p).β = _
    refine eq_of_toM (S := lvK b k) (RS_mmV (rowS (RS_mext _ _))
      (fun i j hj => colS (dS p).sβ i j (by rw [dS_n]; unfold lvK at hj; omega)))
      (RS_mono (RS_eV k _) le_rfl (Nat.le_add_left _ _)) ?_
    rw [toM_mmV, toM_mext]
    unfold rotMat
    rw [rotW_mul_B (rotRel p), rc_one, rs_one]
    simp

variable (b)

/-- The fixed-`β` fibre. -/
abbrev cE (k : ℕ) : ContArrowCat.{0} := fullSub (tComma b) (sE b k)

/-- **The rotation at time `1` lands in the fixed-`β` fibre.** -/
def rotOneF (k : ℕ) : ContArrowFunctor (cD b k) (cE b k) := fullLift (rotF b k 1) rotF_one_mem

variable {b}

/-- The connecting arrow of an object of the fibre. -/
abbrev fS {k : ℕ} (x : (cE b k).Ob) : SMor := cS (show sE b k from x).1

theorem fS_mn {k : ℕ} (x : (cE b k).Ob) : ((fS x).m, (fS x).n) = (show ℕ × ℕ from b) := cS_src _

theorem fS_MN {k : ℕ} (x : (cE b k).Ob) :
    ((fS x).M, (fS x).N) = ((show ℕ × ℕ from b).1 + k, lvK b k) := (cS_tgt _).trans (show sE b k from x).2.1

theorem fS_β {k : ℕ} (x : (cE b k).Ob) : (fS x).β = eV k (show ℕ × ℕ from b).2 := (show sE b k from x).2.2

section Fibre

variable {k : ℕ} (e₀ : (cE b k).Ob)

theorem fS_hm (x : (cE b k).Ob) : (fS x).m = (fS e₀).m :=
  (congrArg Prod.fst (fS_mn x)).trans (congrArg Prod.fst (fS_mn e₀)).symm
theorem fS_hn (x : (cE b k).Ob) : (fS x).n = (fS e₀).n :=
  (congrArg Prod.snd (fS_mn x)).trans (congrArg Prod.snd (fS_mn e₀)).symm
theorem fS_hM (x : (cE b k).Ob) : (fS x).M = (fS e₀).M :=
  (congrArg Prod.fst (fS_MN x)).trans (congrArg Prod.fst (fS_MN e₀)).symm
theorem fS_hN (x : (cE b k).Ob) : (fS x).N = (fS e₀).N :=
  (congrArg Prod.snd (fS_MN x)).trans (congrArg Prod.snd (fS_MN e₀)).symm
theorem fS_hβ (x : (cE b k).Ob) : (fS x).β = (fS e₀).β := (fS_β x).trans (fS_β e₀).symm

/-- The torsor arrow from the base object, as an arrow of `𝒯`. -/
def torE (x : (cE b k).Ob) : telCat.Mor :=
  (⟨torArr (fS_hm e₀ x) (fS_hn e₀ x) (fS_hM e₀ x) (fS_hN e₀ x) (fS_hβ e₀ x), rfl⟩ : telMor)

/-- The torsor arrow from the base object, as an arrow of the comma category. -/
def ιc (x : (cE b k).Ob) : (tComma b).Mor :=
  (⟨(torE e₀ x, cS (show sE b k from e₀).1), ⟨cU_src _, rfl⟩⟩ : CMor telValF b)

theorem ιc_tgt_cS (x : (cE b k).Ob) : cS ((tComma b).tgt (ιc e₀ x)) = fS x :=
  sComp_torArr (fS_hm e₀ x) (fS_hn e₀ x) (fS_hM e₀ x) (fS_hN e₀ x) (fS_hβ e₀ x)

/-- **The initial contraction** of the fibre at `e₀`. -/
def ιE (x : (cE b k).Ob) : (cE b k).Mor :=
  (⟨ιc e₀ x, ⟨fS_MN e₀, fS_β e₀⟩, ⟨fS_MN e₀, (congrArg SMor.β (ιc_tgt_cS e₀ x)).trans (fS_β x)⟩⟩ :
    subMor (tComma b) (sE b k))

theorem ιE_src (x : (cE b k).Ob) : (cE b k).src (ιE e₀ x) = e₀ :=
  Subtype.ext (Subtype.ext (Prod.ext (cS_tgt _) rfl))

theorem ιE_tgt (x : (cE b k).Ob) : (cE b k).tgt (ιE e₀ x) = x :=
  Subtype.ext (Subtype.ext (Prod.ext ((fS_MN e₀).trans (show sE b k from x).2.1.symm) (ιc_tgt_cS e₀ x)))

/-- **Arrows out of the base object are determined by their target.** -/
theorem cE_unique (q q' : (cE b k).Mor) (hq : (cE b k).src q = e₀) (hq' : (cE b k).src q' = e₀)
    (ht : (cE b k).tgt q = (cE b k).tgt q') : q = q' := by
  let CQ := (show CMor telValF b from (show subMor (tComma b) (sE b k) from q).1)
  let CQ' := (show CMor telValF b from (show subMor (tComma b) (sE b k) from q').1)
  let g : SMor := telValF.morMap CQ.1.1
  let g' : SMor := telValF.morMap CQ'.1.1
  have hv : CQ.1.2 = fS e₀ := congrArg (fun z => fS z) hq
  have hv' : CQ'.1.2 = fS e₀ := congrArg (fun z => fS z) hq'
  have hsrc : (g.m, g.n) = ((fS e₀).M, (fS e₀).N) :=
    (congrArg (fun z => cA (show sE b k from z).1) hq).trans ((show sE b k from e₀).2.1.trans (fS_MN e₀).symm)
  have hsrc' : (g'.m, g'.n) = ((fS e₀).M, (fS e₀).N) :=
    (congrArg (fun z => cA (show sE b k from z).1) hq').trans ((show sE b k from e₀).2.1.trans (fS_MN e₀).symm)
  have htgt : (g.M, g.N) = ((fS e₀).M, (fS e₀).N) :=
    (show sE b k from (cE b k).tgt q).2.1.trans (fS_MN e₀).symm
  have htgt' : (g'.M, g'.N) = ((fS e₀).M, (fS e₀).N) :=
    (show sE b k from (cE b k).tgt q').2.1.trans (fS_MN e₀).symm
  have hgβ : g.β = idV g.n := (show telMor from CQ.1.1).2
  have hgβ' : g'.β = idV g'.n := (show telMor from CQ'.1.1).2
  have hgφ : g.φ = 0 := telArr_phi_zero g hgβ
    ((congrArg Prod.snd htgt).trans (congrArg Prod.snd hsrc).symm)
  have hgφ' : g'.φ = 0 := telArr_phi_zero g' hgβ'
    ((congrArg Prod.snd htgt').trans (congrArg Prod.snd hsrc').symm)
  have eT : sComp CQ.1.2 g (cmor_tgt_ok CQ) = sComp CQ'.1.2 g' (cmor_tgt_ok CQ') :=
    congrArg (fun z => fS z) ht
  have p1 : ((fS e₀).M, (fS e₀).N) = (g.m, g.n) := hsrc.symm
  have p1' : ((fS e₀).M, (fS e₀).N) = (g'.m, g'.n) := hsrc'.symm
  have e : sComp (fS e₀) g p1 = sComp (fS e₀) g' p1' :=
    (sComp_congr hv.symm rfl p1 (cmor_tgt_ok CQ)).trans (eT.trans (sComp_congr hv' rfl (cmor_tgt_ok CQ') p1'))
  have hg : g = g' := levelCancel (fS e₀) g g' (congrArg Prod.fst hsrc) (congrArg Prod.snd hsrc)
    (congrArg Prod.fst htgt) (congrArg Prod.snd htgt) hgβ hgφ (congrArg Prod.fst hsrc') (congrArg Prod.snd hsrc')
    (congrArg Prod.fst htgt') (congrArg Prod.snd htgt') hgβ' hgφ' p1 p1' e
  have hh : CQ.1.1 = CQ'.1.1 := Subtype.ext hg
  exact Subtype.ext (Subtype.ext (Prod.ext hh (hv.trans hv'.symm)))

theorem ιE_nat (f : (cE b k).Mor) (hf) : (cE b k).comp (ιE e₀ ((cE b k).src f)) f hf = ιE e₀ ((cE b k).tgt f) :=
  cE_unique e₀ _ _ (((cE b k).src_comp _ _ _).trans (ιE_src e₀ _)) (ιE_src e₀ _)
    (((cE b k).tgt_comp _ _ _).trans (ιE_tgt e₀ _).symm)

theorem continuous_ιE : Continuous (ιE e₀) := by
  have := (cE b k).cgOb
  have hx : Continuous fun x : (cE b k).Ob => fS x :=
    continuous_cS.comp (subValF (tComma b) (sE b k)).continuous_obMap
  have hα : Continuous fun x : (cE b k).Ob => torV (fS e₀) (fS x) :=
    (continuous_mmV_fam (cont_m.comp hx) (cont_α.comp hx) continuous_const).add
      (continuous_mmV_fam (cont_N.comp hx) (cont_φ.comp hx) continuous_const)
  have hT : Continuous fun x : (cE b k).Ob =>
      torArr (fS_hm e₀ x) (fS_hn e₀ x) (fS_hM e₀ x) (fS_hN e₀ x) (fS_hβ e₀ x) := by
    refine continuous_smor_fam ?_
    change Continuous fun x : (cE b k).Ob => ((((fS e₀).M, (fS e₀).N, (fS e₀).M, (fS e₀).N) : ℕ × ℕ × ℕ × ℕ),
      (torV (fS e₀) (fS x), idV (fS e₀).N, (0 : ℕ → ℕ → ℂ)))
    exact continuous_const.prodMk (hα.prodMk continuous_const)
  have h1 : Continuous (torE e₀) := toK (Y := telMor) (hT.subtype_mk _)
  have h2 : Continuous (ιc e₀) := toK (Y := CMor telValF b) ((h1.prodMk continuous_const).subtype_mk _)
  exact toK (Y := subMor (tComma b) (sE b k)) (h2.subtype_mk _)

end Fibre

/-- **The fixed-`β` fibre is integrally acyclic**: it has a continuous initial contraction. -/
theorem acyclic_cE {k : ℕ} (e₀ : (cE b k).Ob) : Acyclic (cE b k).singNerve :=
  acyclic_singNerve_of_initial e₀ (ιE e₀) (continuous_ιE e₀) (ιE_src e₀) (ιE_tgt e₀) (ιE_nat e₀)

/-! ### Assembly -/

variable (b)

/-- The base object `(b, id_b)`. -/
def baseOb : (tComma b).Ob := (⟨(b, sId b), rfl, rfl⟩ : CObj telValF b)

/-- The base object in `cLow b k`, for `b₂ ≤ k`. -/
def baseLow {k : ℕ} (hk : (show ℕ × ℕ from b).2 ≤ k) : (cLow b k).Ob := (⟨baseOb b, hk⟩ : gLowSet _ (cIdx b) k)

/-- **Every comma category `b ↓ (𝒯 ⊂ S⁻¹𝒰)` is integrally acyclic.** -/
theorem acyclic_tComma : Acyclic (tComma b).singNerve := by
  refine acyclic_of_factor _ (constPt (baseOb b)) fun q z => ?_
  obtain ⟨k₁, y, hy⟩ := exists_gLowIncH (continuous_cIdx b) q z
  have hk : gLowSet (tComma b) (cIdx b) k₁ ⊆ gLowSet (tComma b) (cIdx b) (k₁ + (show ℕ × ℕ from b).2) :=
    gLowSet_mono _ _ (Nat.le_add_right _ _)
  let k := k₁ + (show ℕ × ℕ from b).2
  let y' := (SSet.homologyMap (fullIncl hk).singNerveMap Zc q).hom y
  let G' := fullLift (cPush b k) (cPush_mem b k)
  let R' := rotOneF b k
  let e₀ := R'.obMap (G'.obMap (baseLow b (Nat.le_add_left _ _)))
  refine ⟨(cE b k).singNerve, acyclic_cE e₀, (subValF (tComma b) (sE b k)).singNerveMap,
    (SSet.homologyMap R'.singNerveMap Zc q).hom ((SSet.homologyMap G'.singNerveMap Zc q).hom y'), ?_⟩
  have e1 : SSet.homologyMap (cLowI b k).singNerveMap Zc q = SSet.homologyMap G'.singNerveMap Zc q ≫
      SSet.homologyMap R'.singNerveMap Zc q ≫ SSet.homologyMap (subValF (tComma b) (sE b k)).singNerveMap Zc q := by
    rw [cPush_homologyMap, ← fullLift_comp (cPush b k) (cPush_mem b k), ContArrowFunctor.singNerveMap_comp,
      SSet.homologyMap_comp]
    congr 1
    have r : SSet.homologyMap (rotF b k 0).singNerveMap Zc q = SSet.homologyMap (rotF b k 1).singNerveMap Zc q :=
      (rotPath b k).homologyMap_eq q
    rw [← rotF_zero b k, r, ← fullLift_comp (rotF b k 1) rotF_one_mem, ContArrowFunctor.singNerveMap_comp, SSet.homologyMap_comp]
    rfl
  have e2 : (SSet.homologyMap (cLowI b k).singNerveMap Zc q).hom y' = z := by
    rw [← hy]
    change ((SSet.homologyMap (fullIncl hk).singNerveMap Zc q ≫ SSet.homologyMap (cLowI b k).singNerveMap Zc q).hom
      y) = _
    rw [← SSet.homologyMap_comp, ← ContArrowFunctor.singNerveMap_comp, fullIncl_comp]
  rw [← e2, e1]
  rfl

/-- **The inclusion `𝒯 ⊂ S⁻¹𝒰` is an integral homology isomorphism in every degree.** -/
theorem tValH_bijective (q : ℕ) : Function.Bijective (tValH q) := by
  haveI : DiscreteTopology sContPermCat.toContArrowCat.Ob := inferInstanceAs (DiscreteTopology (ℕ × ℕ))
  have h := isIso_homologyMap_of_acyclic telValF (fun b => acyclic_comCol_of_commaCat (acyclic_tComma b)) q
  exact (ConcreteCategory.isIso_iff_bijective _).1 h

end StableAdams.ConnectiveComplexKTheory.KGeom.Virtual.SInv
