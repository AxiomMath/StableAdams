module

public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.FiniteCovering
public import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.Transfer
import Mathlib.AlgebraicTopology.SimplicialSet.Homology.HomotopyInvariance
import Mathlib.Analysis.Normed.Algebra.GelfandRadius
import Mathlib.Tactic.Measurability.Init
import Mathlib.Tactic.Polynomial.Basic
import Mathlib.Tactic.ReduceModChar
import StableAdams.Topology.Compactness.CompactlyGenerated.Kification
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Shapiro's lemma for the two-sided bar and the transfer for `singBar`

With `K = ker π` and a homomorphic section `s : W →* H` of `π`, the inclusion of the one-object
category of `K` into the action category `W ⋊ H` (at the object `1`) has the retraction
`(w, h) ↦ s(w) h s(w π h)⁻¹`; the composite the other way is joined to the identity by the
continuous natural transformation `w ↦ (w, s(w)⁻¹)`. Hence the singular bar of `K` and the
two-sided bar `B(W, H, *)` have isomorphic homology, the translation action of `W` corresponding
to conjugation by `s`. Combined with the transfer of the finite covering
`B(W, H, *) → singBar H`, this gives `H_n(singBar H; ℚ) ≅ H_n(singBar K; ℚ)^W`.
-/

noncomputable section

open CategoryTheory StableAdams.SectionedFibrationClassification TopologicalSpace Opposite

namespace StableAdams.ConnectiveComplexKTheory

variable {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  [FirstCountableTopology H] [T2Space H]
variable {W : Type} [Group W] [TopologicalSpace W] [DiscreteTopology W]
variable (π : H →* W) (hπ : Continuous π) (s : W →* H)

omit [TopologicalSpace H] [IsTopologicalGroup H] [FirstCountableTopology H] [T2Space H]
  [TopologicalSpace W] [DiscreteTopology W] in
theorem ker_mem_of_section (hs : ∀ w, π (s w) = w) (w : W) (h : H) : s w * h * (s (w * π h))⁻¹ ∈ π.ker := by
  rw [MonoidHom.mem_ker, map_mul, map_mul, map_inv, hs, hs]
  group

/-- The inclusion of `K = ker π` at the object `1`. -/
def shapiroIncl : ContArrowFunctor (barCat π.ker) (quotCat π hπ) where
  obMap _ := show W from 1
  morMap p := show W × H from ((1 : W), ((show PUnit × π.ker from p).2 : H))
  continuous_obMap := continuous_const
  continuous_morMap :=
    (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (PUnit.{1} × π.ker)) (W × H) _).1
      (continuous_const.prodMk
        (continuous_subtype_val.comp (continuous_snd.comp continuous_kspace_val)))
  src_morMap _ := rfl
  tgt_morMap p := by
    change (1 : W) * π ((show PUnit × π.ker from p).2 : H) = 1
    rw [(show PUnit × π.ker from p).2.2, mul_one]
  morMap_ident _ := rfl
  morMap_comp _ _ _ := rfl

/-- The retraction `(w, h) ↦ s(w) h s(w π h)⁻¹`. -/
def shapiroRetr (hs : ∀ w, π (s w) = w) : ContArrowFunctor (quotCat π hπ) (barCat π.ker) where
  obMap _ := PUnit.unit
  morMap p := show PUnit × π.ker from (PUnit.unit,
    ⟨s (show W × H from p).1 * (show W × H from p).2 *
      (s ((show W × H from p).1 * π (show W × H from p).2))⁻¹,
      ker_mem_of_section π s hs _ _⟩)
  continuous_obMap := continuous_const
  continuous_morMap := by
    refine (StableAdams.MatrixPolarDecomposition.TopologyFrontier.kification_mapping_iff (KSpace (W × H)) (PUnit.{1} × π.ker) _).1
      (continuous_const.prodMk (Continuous.subtype_mk ?_ _))
    have hfst : Continuous fun p : KSpace (W × H) => (show W × H from p).1 :=
      continuous_fst.comp continuous_kspace_val
    have hsnd : Continuous fun p : KSpace (W × H) => (show W × H from p).2 :=
      continuous_snd.comp continuous_kspace_val
    have hsW : Continuous (s : W → H) := continuous_of_discreteTopology
    exact ((hsW.comp hfst).mul hsnd).mul
      ((hsW.comp (hfst.mul (hπ.comp hsnd))).inv)
  src_morMap _ := rfl
  tgt_morMap _ := rfl
  morMap_ident w := by
    change (show PUnit × π.ker from (PUnit.unit, ⟨s (show W from w) * 1 *
      (s ((show W from w) * π 1))⁻¹, _⟩)) = (PUnit.unit, 1)
    refine Prod.ext rfl (Subtype.ext ?_)
    change s (show W from w) * 1 * (s ((show W from w) * π 1))⁻¹ = 1
    rw [map_one, mul_one, mul_one, mul_inv_cancel]
  morMap_comp p q hpq := by
    change (show PUnit × π.ker from (PUnit.unit, ⟨_, _⟩)) =
      (show PUnit × π.ker from (PUnit.unit, ⟨_, _⟩) * ⟨_, _⟩)
    refine Prod.ext rfl (Subtype.ext ?_)
    change s (show W × H from p).1 * ((show W × H from p).2 * (show W × H from q).2) *
        (s ((show W × H from p).1 * π ((show W × H from p).2 * (show W × H from q).2)))⁻¹ =
      s (show W × H from p).1 * (show W × H from p).2 *
          (s ((show W × H from p).1 * π (show W × H from p).2))⁻¹ *
        (s (show W × H from q).1 * (show W × H from q).2 *
          (s ((show W × H from q).1 * π (show W × H from q).2))⁻¹)
    have hq : (show W × H from q).1 = (show W × H from p).1 * π (show W × H from p).2 := hpq.symm
    rw [hq, map_mul π, ← mul_assoc ((show W × H from p).1)]
    group

theorem shapiro_incl_retr (hs : ∀ w, π (s w) = w) :
    (shapiroIncl π hπ).comp (shapiroRetr π hπ s hs) = ContArrowFunctor.id _ := by
  refine contArrowFunctor_ext rfl (funext fun p => ?_)
  change (show PUnit × π.ker from (PUnit.unit, ⟨s 1 * ((show PUnit × π.ker from p).2 : H) *
    (s (1 * π ((show PUnit × π.ker from p).2 : H)))⁻¹, _⟩)) = p
  have hk := (show PUnit × π.ker from p).2.2
  rw [MonoidHom.mem_ker] at hk
  refine Prod.ext rfl (Subtype.ext ?_)
  change s 1 * ((show PUnit × π.ker from p).2 : H) *
    (s (1 * π ((show PUnit × π.ker from p).2 : H)))⁻¹ = ((show PUnit × π.ker from p).2 : H)
  rw [hk, mul_one, map_one]
  group

/-- The continuous natural transformation `id ⇒ incl ∘ retr`, `w ↦ (w, s(w)⁻¹)`. -/
def shapiroTrans (hs : ∀ w, π (s w) = w) :
    ContArrowFunctor.ContNatTrans (ContArrowFunctor.id (quotCat π hπ))
      ((shapiroRetr π hπ s hs).comp (shapiroIncl π hπ)) where
  app w := show W × H from (show W from w, (s (show W from w))⁻¹)
  continuous_app := by
    have : Continuous fun w : W => (show KSpace (W × H) from (w, (s w)⁻¹)) :=
      continuous_of_discreteTopology
    exact this
  src_app _ := rfl
  tgt_app w := by
    change (show W from w) * π (s (show W from w))⁻¹ = 1
    rw [map_inv, hs, mul_inv_cancel]
  naturality p := by
    change (show W × H from ((show W × H from p).1,
        (show W × H from p).2 * (s ((show W × H from p).1 * π (show W × H from p).2))⁻¹)) =
      (show W × H from ((show W × H from p).1, (s (show W × H from p).1)⁻¹ *
        (s (show W × H from p).1 * (show W × H from p).2 *
          (s ((show W × H from p).1 * π (show W × H from p).2))⁻¹)))
    group

/-! ### Homology -/

/-- Conjugation by `s σ`, restricted to `K = ker π`. -/
def kerConj (σ : W) : π.ker →* π.ker :=
  ((MulAut.conj (s σ)).toMonoidHom.comp π.ker.subtype).codRestrict _ fun k =>
    (π.normal_ker).conj_mem _ k.2 _

omit [FirstCountableTopology H] [T2Space H] [TopologicalSpace W] [DiscreteTopology W] in
theorem continuous_kerConj (σ : W) : Continuous (kerConj π s σ) :=
  (((continuous_const.mul continuous_subtype_val).mul continuous_const)).subtype_mk _

omit [TopologicalSpace H] [IsTopologicalGroup H] [FirstCountableTopology H] [T2Space H]
  [TopologicalSpace W] [DiscreteTopology W] in
theorem kerConj_mul (σ τ : W) : kerConj π s (σ * τ) = (kerConj π s σ).comp (kerConj π s τ) := by
  ext k
  simp [kerConj, mul_assoc]

omit [TopologicalSpace H] [IsTopologicalGroup H] [FirstCountableTopology H] [T2Space H]
  [TopologicalSpace W] [DiscreteTopology W] in
theorem kerConj_one : kerConj π s 1 = MonoidHom.id _ := by
  ext k; simp [kerConj]

theorem shapiro_conj (hs : ∀ w, π (s w) = w) (σ : W) :
    ((shapiroIncl π hπ).comp (quotTrans π hπ σ)).comp (shapiroRetr π hπ s hs) =
      barFunctor (kerConj π s σ) (continuous_kerConj π s σ) := by
  refine contArrowFunctor_ext rfl (funext fun p => ?_)
  refine Prod.ext rfl (Subtype.ext ?_)
  have hk := (show PUnit × π.ker from p).2.2
  rw [MonoidHom.mem_ker] at hk
  change s (σ * 1) * ((show PUnit × π.ker from p).2 : H) *
      (s (σ * 1 * π ((show PUnit × π.ker from p).2 : H)))⁻¹ =
    s σ * ((show PUnit × π.ker from p).2 : H) * (s σ)⁻¹
  rw [hk, mul_one, mul_one]

variable (hs : ∀ w, π (s w) = w)

/-- `H_*` of the inclusion `singBar K → B(W, H, *)`. -/
abbrev shapiroI (n : ℕ) : ratH (singBar π.ker) n ⟶ ratH (quotCat π hπ).singNerve n :=
  SSet.homologyMap (shapiroIncl π hπ).singNerveMap ratCoeff n

/-- `H_*` of the retraction `B(W, H, *) → singBar K`. -/
abbrev shapiroR (n : ℕ) : ratH (quotCat π hπ).singNerve n ⟶ ratH (singBar π.ker) n :=
  SSet.homologyMap (shapiroRetr π hπ s hs).singNerveMap ratCoeff n

theorem shapiro_IR (n : ℕ) : shapiroI π hπ n ≫ shapiroR π hπ s hs n = 𝟙 _ := by
  unfold shapiroI shapiroR
  erw [← SSet.homologyMap_comp]
  rw [← ContArrowFunctor.singNerveMap_comp, shapiro_incl_retr,
    ContArrowFunctor.singNerveMap_id, SSet.homologyMap_id]
  rfl

theorem shapiro_RI (n : ℕ) : shapiroR π hπ s hs n ≫ shapiroI π hπ n = 𝟙 _ := by
  unfold shapiroI shapiroR
  erw [← SSet.homologyMap_comp]
  rw [← ContArrowFunctor.singNerveMap_comp,
    ← SSet.Homotopy.congr_homologyMap
      (ContArrowFunctor.ContNatTrans.singHomotopy (shapiroTrans π hπ s hs)) ratCoeff n,
    ContArrowFunctor.singNerveMap_id, SSet.homologyMap_id]

omit hs in
/-- `W` acting on `H_n(singBar K; ℚ)` by conjugation through the section. -/
def kerRep (n : ℕ) : Representation ℚ W (ratH (singBar π.ker) n) where
  toFun σ := (SSet.homologyMap (singBarMap (kerConj π s σ) (continuous_kerConj π s σ)) ratCoeff n).hom
  map_one' := by
    rw [singBarMap_congr (kerConj_one π s) _ continuous_id, singBarMap_id, SSet.homologyMap_id]; rfl
  map_mul' σ τ := by
    rw [singBarMap_congr (kerConj_mul π s σ τ) _
        ((continuous_kerConj π s σ).comp (continuous_kerConj π s τ)),
      singBarMap_comp, SSet.homologyMap_comp]
    rfl

/-- The translation action on the two-sided bar is conjugation on `K`. -/
theorem shapiro_equivariant (σ : W) (n : ℕ) :
    shapiroI π hπ n ≫ SSet.homologyMap (quotTrans π hπ σ).singNerveMap ratCoeff n ≫
        shapiroR π hπ s hs n =
      SSet.homologyMap (singBarMap (kerConj π s σ) (continuous_kerConj π s σ)) ratCoeff n := by
  unfold shapiroI shapiroR
  erw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp]
  rw [← ContArrowFunctor.singNerveMap_comp, ← ContArrowFunctor.singNerveMap_comp,
    show (shapiroIncl π hπ).comp ((quotTrans π hπ σ).comp (shapiroRetr π hπ s hs)) = _ from
      shapiro_conj π hπ s hs σ]
  rfl

theorem shapiro_I_R_apply (n : ℕ) (z : ratH (quotCat π hπ).singNerve n) :
    (shapiroI π hπ n).hom ((shapiroR π hπ s hs n).hom z) = z := by
  rw [← ModuleCat.comp_apply, shapiro_RI]; rfl

theorem shapiro_R_I_apply (n : ℕ) (x : ratH (singBar π.ker) n) :
    (shapiroR π hπ s hs n).hom ((shapiroI π hπ n).hom x) = x := by
  rw [← ModuleCat.comp_apply, shapiro_IR]; rfl

theorem kerRep_apply_eq (σ : W) (n : ℕ) (x : ratH (singBar π.ker) n) :
    kerRep π s n σ x = (shapiroR π hπ s hs n).hom
      ((SSet.homologyMap (quotTrans π hπ σ).singNerveMap ratCoeff n).hom
        ((shapiroI π hπ n).hom x)) := by
  change (SSet.homologyMap _ ratCoeff n).hom x = _
  rw [← shapiro_equivariant π hπ s hs σ n]
  rfl

variable [Fintype W]

theorem cov_act_quotCovering (σ : W) :
    cov_act (quotCovering π hπ) σ = (quotTrans π hπ σ).singNerveMap := rfl

/-- The covering's simplicial set is the singular nerve of the action category. -/
def quotSsetIso : (quotCovering π hπ).Sset ≅ (quotCat π hπ).singNerve :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => rfl)

/-- Its effect on rational homology. -/
def quotHomologyIso (n : ℕ) : ratH (quotCovering π hπ).Sset n ≅ ratH (quotCat π hπ).singNerve n :=
  (SSet.homologyFunctor ratCoeff n).mapIso (quotSsetIso π hπ)

theorem quotSsetIso_act (σ : W) :
    cov_act (quotCovering π hπ) σ ≫ (quotSsetIso π hπ).hom =
      (quotSsetIso π hπ).hom ≫ (quotTrans π hπ σ).singNerveMap := rfl

theorem quotHomologyIso_act (σ : W) (n : ℕ) (y : ratH (quotCovering π hπ).Sset n) :
    (quotHomologyIso π hπ n).hom.hom (cov_homologyRep (quotCovering π hπ) n σ y) =
      (SSet.homologyMap (quotTrans π hπ σ).singNerveMap ratCoeff n).hom
        ((quotHomologyIso π hπ n).hom.hom y) := by
  have h : SSet.homologyMap (cov_act (quotCovering π hπ) σ) ratCoeff n ≫
      (quotHomologyIso π hπ n).hom =
      (quotHomologyIso π hπ n).hom ≫ SSet.homologyMap (quotTrans π hπ σ).singNerveMap ratCoeff n := by
    change SSet.homologyMap _ ratCoeff n ≫ SSet.homologyMap (quotSsetIso π hπ).hom ratCoeff n =
      SSet.homologyMap (quotSsetIso π hπ).hom ratCoeff n ≫ SSet.homologyMap _ ratCoeff n
    rw [← SSet.homologyMap_comp, ← SSet.homologyMap_comp, quotSsetIso_act]
  rw [cov_homologyRep_apply, ← ModuleCat.comp_apply, h, ModuleCat.comp_apply]

/-- The composite `H_n(B(W,H,*)) → H_n(singBar K)` used by the transfer. -/
def shapiroOut (n : ℕ) : ratH (quotCovering π hπ).Sset n ⟶ ratH (singBar π.ker) n :=
  (quotHomologyIso π hπ n).hom ≫ shapiroR π hπ s hs n

/-- Its inverse. -/
def shapiroIn (n : ℕ) : ratH (singBar π.ker) n ⟶ ratH (quotCovering π hπ).Sset n :=
  shapiroI π hπ n ≫ (quotHomologyIso π hπ n).inv

theorem shapiroIn_out (n : ℕ) (y : ratH (quotCovering π hπ).Sset n) :
    (shapiroIn π hπ n).hom ((shapiroOut π hπ s hs n).hom y) = y := by
  simp only [shapiroIn, shapiroOut, ModuleCat.comp_apply]
  erw [shapiro_I_R_apply π hπ s hs n]
  exact (quotHomologyIso π hπ n).hom_inv_id_apply y

theorem shapiroOut_in (n : ℕ) (x : ratH (singBar π.ker) n) :
    (shapiroOut π hπ s hs n).hom ((shapiroIn π hπ n).hom x) = x := by
  simp only [shapiroIn, shapiroOut, ModuleCat.comp_apply]
  erw [(quotHomologyIso π hπ n).inv_hom_id_apply]
  exact shapiro_R_I_apply π hπ s hs n x

theorem shapiroOut_equivariant (σ : W) (n : ℕ) (y : ratH (quotCovering π hπ).Sset n) :
    (shapiroOut π hπ s hs n).hom (cov_homologyRep (quotCovering π hπ) n σ y) =
      kerRep π s n σ ((shapiroOut π hπ s hs n).hom y) := by
  simp only [shapiroOut, ModuleCat.comp_apply]
  rw [quotHomologyIso_act, kerRep_apply_eq π hπ s hs]
  erw [shapiro_I_R_apply π hπ s hs n]

end StableAdams.ConnectiveComplexKTheory
