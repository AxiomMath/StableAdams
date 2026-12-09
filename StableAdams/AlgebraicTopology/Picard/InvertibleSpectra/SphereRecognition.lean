module

public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.Basic
public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.UnitCofiberConnectivity
public import StableAdams.AlgebraicTopology.Spectra.Hurewicz.PLocalVanishing
public import StableAdams.AlgebraicTopology.Localization.SymmetricSpectra.Smashing
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.HomologyDetection
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.BottomDegree
import StableAdams.AlgebraicTopology.Spectra.Hurewicz.SphereRepresentative
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Recognition of `p`-local spheres by their `ℤ_(p)`-homology line

`R = ℤ_(p)`. For a spectrum `X` that is `p`-locally bounded below, whose homology `H_*(X; R)` vanishes outside one
degree `d` and is a free rank-one `R`-module in degree `d` (the homology-line output):

* `lpi_vanish_below`: `π_q^{(p)} X = 0` for `q < d` (bottom-degree Hurewicz, inductively from the lower bound);
* `hurMap_eq`: the integral Hurewicz map along `η : 𝕊 ⟶ HR` is `unitX` followed by the actual `p`-local unit
  `u ▷ QE` (`localizedCoefficientUnit_fac`); **`hur_bijective_loc`**: for a `p`-local
  `(d-1)`-connected `P` the integral Hurewicz map `π_d P ⟶ H_d(P; R)` is bijective;
* **`sphere_recognition`**: with `P = Q_{J_p}(QX)` and a class `x ∈ π_d P` whose Hurewicz image generates
  `H_d(P; R)`, the actual sphere map `g : sph d ⟶ P` with `g_*(ι_d) = x` (`exists_sph_rep`) is a `p`-local
  equivalence (`homology_iso_WJp`): `H_d(g)` is a surjective `R`-linear map between free rank-one modules, hence
  bijective (Orzech property);
* **`sphere_recognition_HP`**: `[X] ≅ [Σ^d S] = [sph d]` in the `p`-local homotopy category `HP p`;
* **`sphere_degree_unique_HP`**: the degree is unique: an isomorphism `[sph d] ≅ [sph d']` in `HP p`
  forces `d = d'` (through the homology functor on the `p`-local localization).
-/

open CategoryTheory Limits MonoidalCategory MorphismProperty HomotopicalAlgebra MonObj
open scoped ZeroObject

set_option backward.isDefEq.respectTransparency false

set_option linter.style.haveILetI false

attribute [-instance] CategoryTheory.catToReflQuiver

noncomputable section

namespace StableAdams.PLocalPicardGroup.InvertibleSpectra

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymStab StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.SectionedFibrationClassification.SymSp
open StableAdams.AlgebraicPermutativeCategories.CoefProduct StableAdams.AlgebraicPermutativeCategories.CoefProduct.Ho StableAdams.AlgebraicPermutativeCategories.CoefProduct.CofBdry StableAdams.MonoidalStableHomotopyCategory
open StableAdams.IntervalObjectMappingCone StableAdams.SymmetricMonoidalLocalization.CentralMonoidal StableAdams.SymmetricMonoidalLocalization.DerivedSymmetric
open StableAdams.SmashingLocalization StableAdams.SectionedFibrationClassification.CWedge StableAdams.ConnectiveComplexKTheory.ModStab StableAdams.PLocalPicardGroup.FilteredStable
open StableAdams.ConnectiveComplexKTheory.RatHur StableAdams.EilenbergMacLaneRingSpectrum

variable (p : ℕ) [Fact p.Prime]

/-- `ℤ_(p)`. -/
abbrev Rl : Type := StableAdams.ArithmeticFractureSquare.PLocal.R p

/-! ### Connectivity from homology -/

/-- **A `p`-locally bounded below spectrum with `H_q(X; R) = 0` for `q < d` has `π_q^{(p)} X = 0` for `q < d`.** -/
theorem lpi_vanish_below (E : SymmetricSpectrum) (a : ℤ) (ha : ∀ q < a, Subsingleton (lpi p q E)) (d : ℤ)
    (hH : ∀ q < d, Subsingleton (Spec.H (Rl p) q E)) : ∀ q < d, Subsingleton (lpi p q E) := by
  have key : ∀ k : ℕ, ∀ q < min d (a + k), Subsingleton (lpi p q E) := by
    intro k
    induction k with
    | zero => intro q hq; exact ha q (by omega)
    | succ k ih =>
      intro q hq
      by_cases h : q < min d (a + k)
      · exact ih q h
      · have hq' : q = a + k := by push_cast at hq; omega
        have hb := hurewicz_bottom p E q (fun q' hq' => ih q' (by omega))
        exact subsingleton_of_bijective_inv _ hb (hH q (by omega))
  intro q hq
  exact key (q - a + 1).toNat q (by omega)

/-! ### The integral Hurewicz map of a `p`-local spectrum -/

theorem hurMap_eq (E : SymmetricSpectrum) :
    hurMap (Spec.HA (Rl p)) E = unitX p (cofRep.obj E) ≫ unitP p ▷ cofRep.obj E := by
  unfold hurMap unitX
  rw [Category.assoc, ← comp_whiskerRight]
  congr 2
  exact (localizedCoefficientUnit_fac p).symm

/-- **The integral Hurewicz map of a `p`-local `(d-1)`-connected spectrum is bijective in degree `d`.** -/
theorem hur_bijective_loc {P : SymmetricSpectrum} (hloc : IsPLoc p P) (d : ℤ)
    (hc : ∀ q < d, Subsingleton (lpi p q P)) : Function.Bijective (hur (Spec.HA (Rl p)) d P) := by
  have hQ : WOmega (unitX p (cofRep.obj P)) :=
    unitX_WOmega_of_loc p (cofRep_cofibrant P) (IsPLoc.of_WOmega p (cofRepπ.app P) (q_WOmega P) hloc)
  have h1 := Hom.trueGroups_bij _ hQ d
  have h2 := hurewicz_bottom p P d hc
  have e : ⇑(hur (Spec.HA (Rl p)) d P) =
      ⇑((trueGroups d).map (unitP p ▷ cofRep.obj P)) ∘ ⇑((trueGroups d).map (unitX p (cofRep.obj P))) ∘
        ⇑(qTrueE d P).symm := by
    funext x
    rw [hur_apply, hurMap_eq, Functor.map_comp]
    rfl
  rw [e]
  exact h2.comp (h1.comp (qTrueE d P).symm.bijective)

/-! ### Sphere recognition -/

omit [Fact p.Prime] in
theorem sph_lpi_lower (d : ℤ) : ∀ q < d, Subsingleton (lpi p q (sph d)) := fun _ hq =>
  lpi_sphere_zero p (qsphIso d) hq

/-- **Sphere recognition**: a `p`-locally bounded below spectrum whose `ℤ_(p)`-homology is a free line in degree
`d` is `p`-locally equivalent to `Σ^d S = sph d`, through the actual sphere map `g : sph d ⟶ Q_{J_p}(QX)` and the
actual `p`-local equivalence `QX ⟶ Q_{J_p}(QX)`. -/
theorem sphere_recognition (X : SymmetricSpectrum) (d : ℤ) (hX : ∃ a : ℤ, ∀ q < a, Subsingleton (lpi p q X))
    (h0 : ∀ i ≠ d, Subsingleton (Spec.H (Rl p) i X)) (hline : Nonempty (Spec.H (Rl p) d X ≃ₗ[Rl p] Rl p)) :
    ∃ (P : SymmetricSpectrum) (w : cofRep.obj X ⟶ P) (g : sph d ⟶ P), WJp p w ∧ WJp p g := by
  obtain ⟨a, ha⟩ := hX
  obtain ⟨eX⟩ := hline
  have hQX := cofRep_cofibrant X
  let P := (Q (arrJpAll p)).obj (cofRep.obj X)
  let w : cofRep.obj X ⟶ P := (u (arrJpAll p)).app _
  have hw : WJp p w := uJp_WJp p _
  have hπ : WJp p (cofRepπ.app X) := WOmega_le_WJp p _ (q_WOmega X)
  have hPcof : IsCof P := by
    change genI.rlp.llp (initial.to _)
    rw [show initial.to P = initial.to (cofRep.obj X) ≫ w from initial.hom_ext _ _]
    exact genI.rlp.llp.comp_mem _ _ hQX (uJp_cof p _)
  have hPf : (Jp p).rlp (terminal.from P) := QJp_rlp p _
  -- homology of `P` is that of `X`
  let ePX : ∀ i, Spec.H (Rl p) i P ≃ₗ[Rl p] Spec.H (Rl p) i X := fun i =>
    (LinearEquiv.ofBijective (Spec.hmapA (Rl p) i w) (hmapA_bijective_of_WJp_R i w hw)).symm.trans
      (LinearEquiv.ofBijective (Spec.hmapA (Rl p) i (cofRepπ.app X)) (hmapA_bijective_of_WJp_R i _ hπ))
  -- `p`-local homotopy of `P` is that of `X`
  have hlpi : ∀ q, Subsingleton (lpi p q X) → Subsingleton (lpi p q P) := fun q h =>
    subsingleton_of_bijective _ (lpiMap_bijective_of_WJp p q w hw)
      (subsingleton_of_bijective_inv _ (lpiMap_bijective_of_WJp p q _ hπ) h)
  have hXc := lpi_vanish_below p X a ha d (fun q hq => h0 q (ne_of_lt hq))
  have hPc : ∀ q < d, Subsingleton (lpi p q P) := fun q hq => hlpi q (hXc q hq)
  have hPa : ∀ q < a, Subsingleton (lpi p q P) := fun q hq => hlpi q (ha q hq)
  -- the Hurewicz generator and the actual sphere map
  have hb := hur_bijective_loc p (omegaRep_local_of_rlp_Jp p hPf) d hPc
  let y : Spec.H (Rl p) d P := (ePX d).symm (eX.symm 1)
  obtain ⟨x, hx⟩ := hb.2 y
  obtain ⟨g, hg⟩ := exists_sph_rep ⟨P, hPcof⟩ (MorphismProperty.antitone_rlp (J_le_Jp' p) _ hPf) d x
  refine ⟨P, w, g, hw, homology_iso_WJp p g ⟨d, sph_lpi_lower p d⟩ ⟨a, hPa⟩ fun i => ?_⟩
  by_cases hi : i = d
  · subst hi
    let L := Spec.hmapA (Rl p) i g
    -- `L` hits the generator
    have hy : L (hur (Spec.HA (Rl p)) i (sph i) (fundT i)) = y := by
      change Hom.hmapAdd (Spec.HA (Rl p)) i g (hur (Spec.HA (Rl p)) i (sph i) (fundT i)) = y
      rw [hur_natural, hg, hx]
    have hsurj : Function.Surjective L := by
      intro z
      let c : Rl p := eX (ePX i z)
      refine ⟨c • hur (Spec.HA (Rl p)) i (sph i) (fundT i), ?_⟩
      rw [map_smul, hy]
      apply (ePX i).injective
      apply eX.injective
      rw [map_smul, map_smul]
      simp only [y, LinearEquiv.apply_symm_apply, smul_eq_mul, c]
      exact mul_one _
    obtain ⟨eS⟩ := sph_linEquiv (Rl p) i
    let φ : Rl p →ₗ[Rl p] Rl p :=
      (eX.toLinearMap.comp (ePX i).toLinearMap).comp (L.comp eS.symm.toLinearMap)
    have hφ : Function.Surjective φ := by
      intro r
      obtain ⟨z, hz⟩ := hsurj ((ePX i).symm (eX.symm r))
      refine ⟨eS z, ?_⟩
      simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply, hz,
        LinearEquiv.apply_symm_apply]
    have hφi := OrzechProperty.injective_of_surjective_endomorphism φ hφ
    refine ⟨fun s t hst => ?_, hsurj⟩
    have := @hφi (eS s) (eS t) (by
      simp only [φ, LinearMap.coe_comp, Function.comp_apply, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
      change eX (ePX i (L s)) = eX (ePX i (L t))
      rw [hst])
    exact eS.injective this
  · have h1 : Subsingleton (Spec.H (Rl p) i (sph d)) := sph_homology_subsingleton (Rl p) d i hi
    have h2 : Subsingleton (Spec.H (Rl p) i P) := (ePX i).toEquiv.subsingleton_congr.2 (h0 i hi)
    exact ⟨fun s t _ => Subsingleton.elim s t, fun z => ⟨0, Subsingleton.elim _ _⟩⟩

/-- **Sphere recognition in the `p`-local homotopy category**: `[X] ≅ [sph d]` in `HP p`. -/
theorem sphere_recognition_HP (X : SymmetricSpectrum) (d : ℤ) (hX : ∃ a : ℤ, ∀ q < a, Subsingleton (lpi p q X))
    (h0 : ∀ i ≠ d, Subsingleton (Spec.H (Rl p) i X)) (hline : Nonempty (Spec.H (Rl p) d X ≃ₗ[Rl p] Rl p)) :
    Nonempty ((cofReplP p).obj X ≅ (cofReplP p).obj (sph d)) := by
  obtain ⟨P, w, g, hw, hg⟩ := sphere_recognition p X d hX h0 hline
  haveI : IsIso ((cofReplP p).map (cofRepπ.app X)) := cofReplP_inverts p _ (WOmega_le_WJp p _ (q_WOmega X))
  haveI : IsIso ((cofReplP p).map w) := cofReplP_inverts p _ hw
  haveI : IsIso ((cofReplP p).map g) := cofReplP_inverts p _ hg
  exact ⟨(asIso ((cofReplP p).map (cofRepπ.app X))).symm ≪≫ asIso ((cofReplP p).map w) ≪≫
    (asIso ((cofReplP p).map g)).symm⟩

/-! ### Uniqueness of the degree -/

theorem sph_homology_nontrivial (d : ℤ) : Nontrivial (Spec.H (Rl p) d (sph d)) := by
  obtain ⟨e⟩ := sph_linEquiv (Rl p) d
  exact e.toEquiv.nontrivial

/-- The coefficient homology functor `E ↦ H_i(E; ℤ_(p))`. -/
def hFun (i : ℤ) : SymmetricSpectrum ⥤ AddCommGrpCat := cofRep ⋙ tensorLeft (Spec.HA (Rl p)) ⋙ trueGroups i

theorem hFun_inverts (i : ℤ) : (WJp p).IsInvertedBy (hFun p i) := fun _ _ f hf =>
  (ConcreteCategory.isIso_iff_bijective _).2 (hmapA_bijective_of_WJp_R i f hf)

/-- The homology functor on the `p`-local localization. -/
abbrev hFunL (i : ℤ) : (WJp p).Localization ⥤ AddCommGrpCat :=
  Localization.lift (hFun p i) (hFun_inverts p i) (Lp p)

/-- **The degree is unique in `HP p`**: `[sph d] ≅ [sph d']` in `HP p` forces `d = d'`. -/
theorem sphere_degree_unique_HP {d d' : ℤ} (e : (cofReplP p).obj (sph d) ≅ (cofReplP p).obj (sph d')) : d = d' := by
  by_contra hne
  let e1 : (Lp p).obj (cofRep.obj (sph d)) ≅ (Lp p).obj (cofRep.obj (sph d')) :=
    (facIsoP p (QcF.obj (sph d))).symm ≪≫ (GP p).mapIso e ≪≫ facIsoP p (QcF.obj (sph d'))
  let fac := Localization.fac (hFun p d) (hFun_inverts p d) (Lp p)
  let e2 : (hFun p d).obj (cofRep.obj (sph d)) ≅ (hFun p d).obj (cofRep.obj (sph d')) :=
    (fac.app _).symm ≪≫ (hFunL p d).mapIso e1 ≪≫ fac.app _
  have hs : Subsingleton (Spec.H (Rl p) d (sph d')) := sph_homology_subsingleton (Rl p) d' d hne
  have hq : ∀ q : ℤ, Spec.H (Rl p) d (cofRep.obj (sph q)) ≃ₗ[Rl p] Spec.H (Rl p) d (sph q) := fun q =>
    qHLin (Rl p) d (sph q)
  have hs1 : Subsingleton ((hFun p d).obj (cofRep.obj (sph d'))) := (hq d').toEquiv.subsingleton_congr.2 hs
  have hs2 : Subsingleton ((hFun p d).obj (cofRep.obj (sph d))) :=
    e2.addCommGroupIsoToAddEquiv.toEquiv.subsingleton_congr.2 hs1
  haveI := sph_homology_nontrivial p d
  exact not_subsingleton _ ((hq d).toEquiv.subsingleton_congr.1 hs2)

end StableAdams.PLocalPicardGroup.InvertibleSpectra
