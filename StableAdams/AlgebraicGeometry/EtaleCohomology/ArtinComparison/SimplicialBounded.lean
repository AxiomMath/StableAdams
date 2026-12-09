module

public import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.ColumnsBounded
public import StableAdams.AlgebraicGeometry.EtaleHomotopy.AnalyticComparison.Completed.ArtinComparisonHypercover
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.LocalAcyclicityOfCover
import StableAdams.AlgebraicGeometry.EtaleCohomology.ArtinComparison.LocalAcyclicity
import StableAdams.AlgebraicGeometry.EtaleHomotopy.Completion.CechLeg
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The simplicial Artin comparison in degrees `≤ N`

* `proCohSurj_ρh_of_terms_le`, `proCohInj_ρh_of_terms_le`: the term-wise reduction of the
  simplicial component map, with the degree bounds of the realization lemma (surjectivity in
  degree `N` from the terms in total degree `≤ N` and their injectivity in total degree `≤ N + 1`).
* **`artinComparisonHyp_le`**: for `X` with terms locally of finite type over `ℂ` and `ℂ`-valued
  residue fields, analytic local acyclicity of complex schemes locally of finite type in degrees
  `≤ N` and the `H⁰` component comparison give `ArtinComparisonHyp k X n` for every `n ≤ N`.
* `analyticLocalAcyclicLe_of_cover`, `analyticLocalAcyclicLe_of_affine`: local acyclicity in
  degrees `≤ N` is local for étale covers, hence follows from the affine case.
-/

noncomputable section

open CategoryTheory Limits Opposite AlgebraicGeometry Simplicial StableAdams.AlgebraicPermutativeCategories TopCat Topology

namespace StableAdams.EtaleHomotopyType

namespace Diag

namespace Assembly

open AnalyticMiddle LiftOver ConstCoh

section general

variable {B : Scheme.{0}} {An : Over B ⥤ TopCat.{0}} (κ : An ⟶ Over.forget B ⋙ Scheme.forgetToTop)
  {k : Type} [Field k]

lemma proCohSurj_compNT_of_iso {J : Type*} [Category J] {E E' : J ⥤ (SimplexCategoryᵒᵖ ⥤ Over B)}
    (e : E ≅ E') {n : ℕ} (h : ProCohSurj k (Functor.whiskerLeft E (compNT κ)) n) :
    ProCohSurj k (Functor.whiskerLeft E' (compNT κ)) n :=
  proCohSurj_of_iso _ _ (Functor.isoWhiskerRight e _) (Functor.isoWhiskerRight e _) (by
    ext j : 2
    exact ((compNT κ).naturality (e.hom.app j)).symm) h

lemma proCohInj_compNT_of_iso {J : Type*} [Category J] {E E' : J ⥤ (SimplexCategoryᵒᵖ ⥤ Over B)}
    (e : E ≅ E') {n : ℕ} (h : ProCohInj k (Functor.whiskerLeft E (compNT κ)) n) :
    ProCohInj k (Functor.whiskerLeft E' (compNT κ)) n :=
  proCohInj_of_iso _ _ (Functor.isoWhiskerRight e _) (Functor.isoWhiskerRight e _) (by
    ext j : 2
    exact ((compNT κ).naturality (e.hom.app j)).symm) h

variable {Ω : Type} [Field Ω] {X : SimplicialObject (Over B)}
  [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

lemma colSurj_of_term (m n : ℕ) (h : ProCohSurj k (ρh Ω (cO (X.obj (op ⦋m⦌))) κ) n) :
    ProCohSurj k (Functor.whiskerRight (ρBis κ Ω X) (Diag.colF m)) n := by
  have h' : ProCohSurj k (Functor.whiskerLeft (Φ Ω X m ⋙ hypOverF ⋙ bisimplicialDiag) (compNT κ)) n :=
    proCohSurj_whiskerLeft (Φ Ω X m) (Φ_cofinal m) (ρh Ω (cO (X.obj (op ⦋m⦌))) κ) h
  have h'' : ProCohSurj k (Functor.whiskerLeft (hypOverF (Ω := Ω) (X := X) ⋙
      (evaluation SimplexCategoryᵒᵖ (SimplexCategoryᵒᵖ ⥤ Over B)).obj (op ⦋m⦌)) (compNT κ)) n :=
    proCohSurj_compNT_of_iso κ (colIso Ω X m).symm h'
  exact h''

lemma colInj_of_term (m n : ℕ) (h : ProCohInj k (ρh Ω (cO (X.obj (op ⦋m⦌))) κ) n) :
    ProCohInj k (Functor.whiskerRight (ρBis κ Ω X) (Diag.colF m)) n := by
  have h' : ProCohInj k (Functor.whiskerLeft (Φ Ω X m ⋙ hypOverF ⋙ bisimplicialDiag) (compNT κ)) n :=
    proCohInj_whiskerLeft (Φ Ω X m) (Φ_cofinal m) (ρh Ω (cO (X.obj (op ⦋m⦌))) κ) h
  have h'' : ProCohInj k (Functor.whiskerLeft (hypOverF (Ω := Ω) (X := X) ⋙
      (evaluation SimplexCategoryᵒᵖ (SimplexCategoryᵒᵖ ⥤ Over B)).obj (op ⦋m⦌)) (compNT κ)) n :=
    proCohInj_compNT_of_iso κ (colIso Ω X m).symm h'
  exact h''

/-- **Bounded term-wise reduction, surjectivity half.** -/
theorem proCohSurj_ρh_of_terms_le (N : ℕ)
    (hS : ∀ m n, m + n ≤ N → ProCohSurj k (ρh Ω (cO (X.obj (op ⦋m⦌))) κ) n)
    (hI : ∀ m n, m + n ≤ N + 1 → ProCohInj k (ρh Ω (cO (X.obj (op ⦋m⦌))) κ) n) :
    ProCohSurj k (ρh Ω X κ) N :=
  proCohSurj_of_iso _ _ (diagShIso An Ω X) (diagPiIso Ω X) (ρBis_diag κ)
    (proCohSurj_diag_of_columns (ρBis κ Ω X) N (fun m n h => colSurj_of_term κ m n (hS m n h))
      (fun m n h => colInj_of_term κ m n (hI m n h)))

/-- **Bounded term-wise reduction, injectivity half.** -/
theorem proCohInj_ρh_of_terms_le (N : ℕ)
    (hS : ∀ m n, m + n < N → ProCohSurj k (ρh Ω (cO (X.obj (op ⦋m⦌))) κ) n)
    (hI : ∀ m n, m + n ≤ N → ProCohInj k (ρh Ω (cO (X.obj (op ⦋m⦌))) κ) n) :
    ProCohInj k (ρh Ω X κ) N :=
  proCohInj_of_iso _ _ (diagShIso An Ω X) (diagPiIso Ω X) (ρBis_diag κ)
    (proCohInj_diag_of_columns (ρBis κ Ω X) N (fun m n h => colSurj_of_term κ m n (hS m n h))
      (fun m n h => colInj_of_term κ m n (hI m n h)))

end general

end Assembly

end Diag

namespace Artin

open AnalyticMiddle LiftOver SheafCech ConstCoh Diag.Assembly

variable (k : Type) [Field k]

section simplicial

variable (X : SimplicialObject (Over SpecC)) [∀ n, IsLocallyNoetherian ((Xs X).obj n)]

attribute [local instance] term_isLocallyNoetherian

/-- **The simplicial Artin comparison in degrees `≤ N`.** -/
theorem artinComparisonHyp_le (hL : ∀ m : ℕ, LocallyOfFiniteType (X.obj (op ⦋m⦌)).hom)
    (hres : ∀ (m : ℕ) (z : (X.obj (op ⦋m⦌)).left),
      Nonempty ((X.obj (op ⦋m⦌)).left.residueField z ⟶ CommRingCat.of ℂ)) (N : ℕ)
    (hLA : ∀ Z : Over SpecC, LocallyOfFiniteType Z.hom → AnalyticLocalAcyclicLe k N Z)
    (h0 : ∀ Z : Over SpecC, LocallyOfFiniteType Z.hom → AnalyticPi0Coh k Z) (n : ℕ)
    (hn : n ≤ N) : ArtinComparisonHyp k X n := by
  have hS : ∀ m n', n' ≤ N → ProCohSurj k (analyticρh ℂ (cY (X.obj (op ⦋m⦌)))) n' :=
    fun m n' h => by
      have := hL m
      exact proCohSurj_const_le k (X.obj (op ⦋m⦌)) (hres m)
        (fun R p => hLA _ (FY_lft _ R p)) (fun R p => h0 _ (FY_lft _ R p)) n' h
  have hI : ∀ m n', n' ≤ N + 1 → ProCohInj k (analyticρh ℂ (cY (X.obj (op ⦋m⦌)))) n' :=
    fun m n' h => by
      have := hL m
      exact proCohInj_const_le k (X.obj (op ⦋m⦌)) (hres m)
        (fun R p => hLA _ (FY_lft _ R p)) (fun R p => h0 _ (FY_lft _ R p)) n' h
  refine (proCohIso_analyticρh_iff k X n).1 ((proCohIso_iff_surj_inj _ n).2 ⟨?_, ?_⟩)
  · exact proCohSurj_ρh_of_terms_le ptκ n (fun m n' h => hS m n' (by omega))
      (fun m n' h => hI m n' (by omega))
  · exact proCohInj_ρh_of_terms_le ptκ n (fun m n' h => hS m n' (by omega))
      (fun m n' h => hI m n' (by omega))

end simplicial

/-! ### Locality of local acyclicity in degrees `≤ N` -/

theorem analyticLocalAcyclicLe_of_cover {N : ℕ} (Z : Over SpecC) {ι : Type} (U : ι → Over SpecC)
    (u : ∀ i, U i ⟶ Z) (he : ∀ i, Etale (u i).left)
    (hs : ⋃ i, Set.range (u i).left = Set.univ) (hLA : ∀ i, AnalyticLocalAcyclicLe k N (U i)) :
    AnalyticLocalAcyclicLe k N Z := by
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  intro q hq c
  have hW : ∀ i, ∃ (W : Over SpecC) (g : W ⟶ U i), Etale g.left ∧ Surjective g.left ∧
      Hmap k (toSSet.map (ptFunctor.map g)) (q + 1)
        (Hmap k (toSSet.map (ptFunctor.map (u i))) (q + 1) c) = 0 := fun i => hLA i q hq _
  choose W g hge hgs hc using hW
  let Wl : ι → Scheme.{0} := fun i => (W i).left
  let s : ∀ i, Wl i ⟶ SpecC := fun i => (W i).hom
  let WW : Over SpecC := Over.mk (Sigma.desc s)
  let G : WW ⟶ Z := Over.homMk (Sigma.desc fun i => (g i ≫ u i).left) (by
    change Sigma.desc (fun i => (g i ≫ u i).left) ≫ Z.hom = Sigma.desc s
    apply Sigma.hom_ext
    intro i
    rw [Sigma.ι_desc_assoc, Sigma.ι_desc]
    exact Over.w (g i ≫ u i))
  refine ⟨WW, G, ?_, ?_, ?_⟩
  · change Etale (Sigma.desc fun i => (g i ≫ u i).left)
    have : IsZariskiLocalAtSource @Etale :=
      HasRingHomProperty.instIsZariskiLocalAtSource (Q := RingHom.Etale)
    refine IsZariskiLocalAtSource.sigmaDesc fun i => ?_
    have := hge i
    have := he i
    change Etale ((g i).left ≫ (u i).left)
    infer_instance
  · change Surjective (Sigma.desc fun i => (g i ≫ u i).left)
    refine Surjective.sigmaDesc_of_union_range_eq_univ ?_
    refine Set.eq_univ_of_forall fun z => ?_
    have hz : z ∈ ⋃ i, Set.range (u i).left := hs ▸ Set.mem_univ z
    obtain ⟨i, ⟨y, rfl⟩⟩ := Set.mem_iUnion.1 hz
    obtain ⟨w, rfl⟩ := (hgs i).surj y
    refine Set.mem_iUnion.2 ⟨i, w, ?_⟩
    rw [Over.comp_left, Scheme.Hom.comp_apply]
  · let κ : C(ptFunctor.obj WW, ι) := sigmaIdx Wl s
    refine eq_zero_of_fibres k κ _ fun i => ?_
    let hi : fibre κ i ⟶ ptFunctor.obj (W i) := TopCat.ofHom
      ⟨(fibreHomeo Wl s i).symm, (fibreHomeo Wl s i).symm.continuous⟩
    have hfac : fibreIncl κ i ≫ ptFunctor.map G = hi ≫ ptFunctor.map (g i) ≫ ptFunctor.map (u i) := by
      ext x
      obtain ⟨y, rfl⟩ := (fibreHomeo Wl s i).surjective x
      apply Subtype.ext
      change (y.1 ≫ Sigma.ι Wl i) ≫ Sigma.desc (fun i => (g i ≫ u i).left) =
        (((fibreHomeo Wl s i).symm (fibreHomeo Wl s i y)).1 ≫ (g i).left) ≫ (u i).left
      rw [Homeomorph.symm_apply_apply, Category.assoc, Sigma.ι_desc, Over.comp_left, Category.assoc]
    rw [← Hmap_comp_apply, ← Functor.map_comp, hfac, Functor.map_comp, Functor.map_comp,
      Hmap_comp_apply, Hmap_comp_apply, hc i, map_zero]

/-- **Local acyclicity in degrees `≤ N` of all complex schemes locally of finite type from the
affine case.** -/
theorem analyticLocalAcyclicLe_of_affine {N : ℕ}
    (hAff : ∀ Z : Over SpecC, IsAffine Z.left → LocallyOfFiniteType Z.hom →
      AnalyticLocalAcyclicLe k N Z)
    (Z : Over SpecC) [LocallyOfFiniteType Z.hom] : AnalyticLocalAcyclicLe k N Z :=
  analyticLocalAcyclicLe_of_cover k Z (ι := Z.left.affineCover.I₀)
    (U := fun i => Over.mk (Z.left.affineCover.f i ≫ Z.hom))
    (u := fun i => Over.homMk (Z.left.affineCover.f i) rfl)
    (fun i => (inferInstance : Etale (Z.left.affineCover.f i)))
    Z.left.affineCover.iUnion_range fun i =>
      hAff _ (inferInstanceAs (IsAffine (Z.left.affineCover.X i)))
        (inferInstanceAs (LocallyOfFiniteType (Z.left.affineCover.f i ≫ Z.hom)))

end Artin

end StableAdams.EtaleHomotopyType
