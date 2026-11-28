module

public import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.CellPullback
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.NormalizedChains.RelativePair
public import StableAdams.Algebra.Homology.ModuleCat.DirectSum
public import StableAdams.Algebra.Homology.SpectralSequence.FilteredComplexConnectingMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.NormalizedChains.HornAttachment
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SerreSpectralSequence.FirstPage.RelativeSimplexProduct.Homology
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The graded pieces of the base filtration as a direct sum of cell pairs

For `p : X ⟶ Y`, a commutative ring `R` and `a : ℕ`, let `G_a = F_a N(X) / F_{a-1} N(X)`
(`relComplex (baseFiltration p R) a (a - 1)`). For each `a`-simplex `σ` of `Y`, the map
`P_σ ⟶ X` induces a chain map `cellToGr : N(P_σ) ⟶ G_a` killing `N(P_{∂σ})`, hence
`cellQToGr : N(P_σ)/N(P_{∂σ}) ⟶ G_a`.

`sumX_cellQToGr_bijective`: in every degree `n`, the induced map
`⨁_{σ ∈ Y_a^nd} N_n(P_σ)/N_n(P_{∂σ}) ⟶ G_{a,n}` is bijective. This is the isomorphism
`F_a/F_{a-1} ≅ ⊕_σ N_*(P_σ, P_{∂σ}; R)` (degreewise, compatible with the differentials since every
`cellQToGr σ` is a chain map). The proof is the basis partition: the nondegenerate interior
simplices `(x, t)` of the cells correspond bijectively, by `(x, t) ↦ x`, to the nondegenerate
simplices `x` of `X` whose base simplex has ancestor dimension exactly `a`.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

namespace StableAdams.ArithmeticFractureSquare

namespace SimplicialModel

open SSet StableAdams.ArithmeticFractureSquare.SimplicialFiltration StableAdams.ArithmeticFractureSquare.FilteredSpectral

variable {X Y : SSet.{u}} (p : X ⟶ Y) (R : Type u) [CommRing R]

/-! ### Chains landing in a filtration stage -/

lemma mem_filtration_of_hasAncestorLE {Z : SSet.{u}} (g : Z ⟶ X) (b : ℤ)
    (hg : ∀ (m : ℕ) (z : Z _⦋m⦌), HasAncestorLE p b (g.app _ z)) (n : ℕ)
    (c : (Z.normalizedChainComplex (ModuleCat.of R R)).X n) :
    ((normalizedChainComplexMap g (ModuleCat.of R R)).f n).hom c ∈ filtration p R b n := by
  let g' : Z ⟶ (baseSkeleton p b : SSet.{u}) := Subcomplex.lift g (by
    rintro m _ ⟨z, rfl⟩
    exact (mem_baseSkeleton_iff p b (n := m.unop.len) _).2 (hg m.unop.len z))
  have hfac : g = g' ≫ (baseSkeleton p b).ι := rfl
  refine ⟨((normalizedChainComplexMap g' (ModuleCat.of R R)).f n).hom c, ?_⟩
  rw [hfac, normalizedChainComplexMap_comp', HomologicalComplex.comp_f, ModuleCat.comp_apply]

variable {a : ℕ}

/-- The graded piece `G_a = F_a N(X) / F_{a-1} N(X)`. -/
noncomputable abbrev grComplex (a : ℕ) : ChainComplex (ModuleCat.{u} R) ℕ :=
  relComplex (baseFiltration p R) (a : ℤ) ((a : ℤ) - 1)

/-- The chain map `N(P_σ) ⟶ F_a/F_{a-1}` induced by `P_σ ⟶ X`. -/
noncomputable def cellToGr (σ : Y _⦋a⦌) :
    (Cell p σ).normalizedChainComplex (ModuleCat.of R R) ⟶ grComplex p R a where
  f n := ModuleCat.ofHom ((((baseFiltration p R).F ((a : ℤ) - 1) n).comap
      ((baseFiltration p R).F a n).subtype).mkQ ∘ₗ
    LinearMap.codRestrict ((baseFiltration p R).F a n)
      ((normalizedChainComplexMap (cellX p σ) (ModuleCat.of R R)).f n).hom
      (mem_filtration_of_hasAncestorLE p R (cellX p σ) a (fun _ z => hasAncestorLE_cell p σ z) n))
  comm' i j _ := by
    ext c
    change relD (baseFiltration p R) _ _ i j (Submodule.Quotient.mk _) = Submodule.Quotient.mk _
    rw [relD_mk]
    exact congrArg Submodule.Quotient.mk (Subtype.ext (hom_comm_apply _ i j c).symm)

lemma cellToGr_apply (σ : Y _⦋a⦌) (n : ℕ) (c : ((Cell p σ).normalizedChainComplex
    (ModuleCat.of R R)).X n) :
    ((cellToGr p R σ).f n).hom c = Submodule.Quotient.mk
      ⟨((normalizedChainComplexMap (cellX p σ) (ModuleCat.of R R)).f n).hom c,
        mem_filtration_of_hasAncestorLE p R (cellX p σ) a
          (fun _ z => hasAncestorLE_cell p σ z) n c⟩ := rfl

lemma cellToGr_bd (σ : Y _⦋a⦌) :
    normalizedChainComplexMap (cellBd p σ).ι (ModuleCat.of R R) ≫ cellToGr p R σ = 0 := by
  ext n c
  rw [HomologicalComplex.comp_f, ModuleCat.comp_apply, cellToGr_apply]
  change _ = (0 : RelQ (baseFiltration p R) _ _ n)
  rw [Submodule.Quotient.mk_eq_zero]
  change ((normalizedChainComplexMap (cellX p σ) (ModuleCat.of R R)).f n).hom
    (((normalizedChainComplexMap (cellBd p σ).ι (ModuleCat.of R R)).f n).hom c) ∈
      filtration p R ((a : ℤ) - 1) n
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, ← normalizedChainComplexMap_comp']
  exact mem_filtration_of_hasAncestorLE p R (Z := (cellBd p σ : SSet.{u})) _ _
    (fun _ (z : (cellBd p σ : SSet.{u}) _⦋_⦌) => hasAncestorLE_of_mem_cellBd p σ z.1 z.2) n c

/-- The normalized relative chains `N(P_σ)/N(P_{∂σ})`. -/
noncomputable abbrev cellQ (σ : Y _⦋a⦌) : ChainComplex (ModuleCat.{u} R) ℕ :=
  nRel R (cellBd p σ).ι

/-- `N(P_σ)/N(P_{∂σ}) ⟶ F_a/F_{a-1}`. -/
noncomputable def cellQToGr (σ : Y _⦋a⦌) : cellQ p R σ ⟶ grComplex p R a :=
  cokernel.desc _ (cellToGr p R σ) (cellToGr_bd p R σ)

@[reassoc (attr := simp)]
lemma nPairSC_g_cellQToGr (σ : Y _⦋a⦌) :
    (nPairSC R (cellBd p σ).ι).g ≫ cellQToGr p R σ = cellToGr p R σ :=
  cokernel.π_desc _ _ _

lemma π_cellQToGr_f_apply (σ : Y _⦋a⦌) (n : ℕ)
    (c : ((Cell p σ).normalizedChainComplex (ModuleCat.of R R)).X n) :
    ((cellQToGr p R σ).f n).hom (((cokernel.π (normalizedChainComplexMap (cellBd p σ).ι
      (ModuleCat.of R R))).f n).hom c) = ((cellToGr p R σ).f n).hom c := by
  rw [← ModuleCat.comp_apply, ← HomologicalComplex.comp_f, cellQToGr, cokernel.π_desc]

/-! ### Coordinates -/

open Classical in
lemma chainCoord_chain' {Z : SSet.{u}} {n : ℕ} (x : Z.nonDegenerate n) (w : Z _⦋n⦌) :
    (chainCoord R Z n x).hom (chain R w) = if w = x.1 then 1 else 0 := by
  by_cases hw : w ∈ Z.nonDegenerate n
  · have := chainCoord_chain R Z n x ⟨w, hw⟩
    rw [this]
    simp only [Subtype.ext_iff]
  · rw [← mem_degenerate_iff_notMem_nonDegenerate] at hw
    have hne : w ≠ x.1 := by
      rintro rfl
      exact (mem_degenerate_iff_notMem_nonDegenerate _ _).1 hw x.2
    rw [chain_eq_zero_of_degenerate R w hw, map_zero]
    simp only [hne, ↓reduceIte]

lemma chainBasis_repr_eq_chainCoord {Z : SSet.{u}} {n : ℕ} (x : Z.nonDegenerate n)
    (c : (Z.normalizedChainComplex (ModuleCat.of R R)).X n) :
    (chainBasis R Z n).repr c x = (chainCoord R Z n x).hom c := by
  have : (Finsupp.lapply x ∘ₗ (chainBasis R Z n).repr.toLinearMap) = (chainCoord R Z n x).hom := by
    refine (chainBasis R Z n).ext fun y => ?_
    classical
    simp only [LinearMap.coe_comp, LinearEquiv.coe_coe, Function.comp_apply, Finsupp.lapply_apply]
    rw [Module.Basis.repr_self, chainBasis_apply, chainCoord_chain, Finsupp.single_apply]
  exact LinearMap.congr_fun this c

/-- A chain of `P_σ` with vanishing interior coordinates comes from `P_{∂σ}`. -/
lemma mem_range_of_interior_coord (σ : Y _⦋a⦌) {n : ℕ}
    (c : ((Cell p σ).normalizedChainComplex (ModuleCat.of R R)).X n)
    (h : ∀ z : (Cell p σ).nonDegenerate n, z.1 ∉ (cellBd p σ).obj (op ⦋n⦌) →
      (chainCoord R (Cell p σ) n z).hom c = 0) :
    c ∈ LinearMap.range ((normalizedChainComplexMap (cellBd p σ).ι (ModuleCat.of R R)).f n).hom := by
  rw [← (chainBasis R (Cell p σ) n).linearCombination_repr c, Finsupp.linearCombination_apply]
  refine Submodule.sum_mem _ fun y _ => ?_
  beta_reduce
  by_cases hy : y.1 ∈ (cellBd p σ).obj (op ⦋n⦌)
  · refine Submodule.smul_mem _ _ ?_
    rw [chainBasis_apply]
    exact ⟨_, chain_map R (cellBd p σ).ι (⟨y.1, hy⟩ : (cellBd p σ : SSet.{u}) _⦋n⦌)⟩
  · rw [chainBasis_repr_eq_chainCoord, h y hy, zero_smul]
    exact zero_mem _

/-- The coordinate at `x` vanishes on `F_{a-1}` when `x` lies over a simplex of ancestor
dimension `a`. -/
lemma chainCoord_eq_zero_of_mem_filtration {n : ℕ} (x : X.nonDegenerate n)
    (hx : ¬ HasAncestorLE p ((a : ℤ) - 1) x.1) (v : (X.normalizedChainComplex (ModuleCat.of R R)).X n)
    (hv : v ∈ filtration p R ((a : ℤ) - 1) n) : (chainCoord R X n x).hom v = 0 := by
  rw [filtration_eq_span] at hv
  refine Submodule.span_induction ?_ ?_ ?_ ?_ hv
  · rintro _ ⟨x', hx', hanc, rfl⟩
    have hne : x' ≠ x.1 := by
      rintro rfl
      exact hx hanc
    rw [chainCoord_chain']
    simp only [hne, ↓reduceIte]
  · exact map_zero _
  · intro _ _ _ _ h1 h2; rw [map_add, h1, h2, add_zero]
  · intro r _ _ h; rw [map_smul, h, smul_zero]

/-- The coordinate at `x` as a functional on `F_a/F_{a-1}`. -/
noncomputable def grCoord {n : ℕ} (x : X.nonDegenerate n) (hx : ¬ HasAncestorLE p ((a : ℤ) - 1) x.1) :
    (grComplex p R a).X n →ₗ[R] R :=
  Submodule.liftQ _ ((chainCoord R X n x).hom ∘ₗ ((baseFiltration p R).F a n).subtype) (by
    intro v hv
    exact chainCoord_eq_zero_of_mem_filtration p R x hx v.1 hv)

lemma grCoord_mk {n : ℕ} (x : X.nonDegenerate n) (hx : ¬ HasAncestorLE p ((a : ℤ) - 1) x.1)
    (v : (X.normalizedChainComplex (ModuleCat.of R R)).X n) (hv : v ∈ filtration p R a n) :
    grCoord p R x hx (Submodule.Quotient.mk ⟨v, hv⟩) = (chainCoord R X n x).hom v := rfl

/-! ### The basis partition -/

variable {p}

/-- The coordinate at the image `x` of an interior nondegenerate simplex `z` of `P_{σ₀}`, as a
nondegenerate simplex of `X`. -/
abbrev imgND {σ₀ : Y _⦋a⦌} (hσ₀ : σ₀ ∈ Y.nonDegenerate a) {n : ℕ} (z : (Cell p σ₀).nonDegenerate n)
    (hz : z.1 ∉ (cellBd p σ₀).obj (op ⦋n⦌)) : X.nonDegenerate n :=
  ⟨z.1.1.1, nonDegenerate_of_interior p hσ₀ z.1 hz z.2⟩

lemma interior_of_cellX_eq {σ₀ σ : Y _⦋a⦌} (hσ₀ : σ₀ ∈ Y.nonDegenerate a) {n : ℕ}
    (z : (Cell p σ₀) _⦋n⦌) (hz : z ∉ (cellBd p σ₀).obj (op ⦋n⦌)) (y : (Cell p σ) _⦋n⦌)
    (hyx : y.1.1 = z.1.1) : y ∉ (cellBd p σ).obj (op ⦋n⦌) := fun hy =>
  not_hasAncestorLE_of_interior p hσ₀ z hz (hyx ▸ hasAncestorLE_of_mem_cellBd p σ y hy)

open Classical in
lemma chainCoord_cellX_self {σ₀ : Y _⦋a⦌} (hσ₀ : σ₀ ∈ Y.nonDegenerate a) {n : ℕ}
    (z : (Cell p σ₀).nonDegenerate n) (hz : z.1 ∉ (cellBd p σ₀).obj (op ⦋n⦌))
    (y : (Cell p σ₀) _⦋n⦌) :
    (chainCoord R X n (imgND hσ₀ z hz)).hom (chain R ((cellX p σ₀).app _ y)) =
      if y = z.1 then 1 else 0 := by
  rw [chainCoord_chain', cellX_app]
  by_cases hyx : y.1.1 = z.1.1.1
  · have hyz := (interior_unique p hσ₀ hσ₀ y z.1
      (interior_of_cellX_eq hσ₀ z.1 hz y hyx) hz hyx).2
    have hyz' : y = z.1 := Subtype.ext hyz
    simp only [hyz', ↓reduceIte]
  · have hyz : y ≠ z.1 := fun h => hyx (by rw [h])
    simp only [hyx, hyz, ↓reduceIte]

open Classical in
lemma chainCoord_cellX_ne {σ₀ σ : Y _⦋a⦌} (hσ₀ : σ₀ ∈ Y.nonDegenerate a)
    (hσ : σ ∈ Y.nonDegenerate a) (hne : σ ≠ σ₀) {n : ℕ} (z : (Cell p σ₀).nonDegenerate n)
    (hz : z.1 ∉ (cellBd p σ₀).obj (op ⦋n⦌)) (y : (Cell p σ) _⦋n⦌) :
    (chainCoord R X n (imgND hσ₀ z hz)).hom (chain R ((cellX p σ).app _ y)) = 0 := by
  rw [chainCoord_chain', cellX_app]
  by_cases hyx : y.1.1 = z.1.1.1
  · exact absurd (interior_unique p hσ hσ₀ y z.1 (interior_of_cellX_eq hσ₀ z.1 hz y hyx) hz
      hyx).1 hne
  · simp only [hyx, ↓reduceIte]

lemma chainCoord_comp_cellX_self {σ₀ : Y _⦋a⦌} (hσ₀ : σ₀ ∈ Y.nonDegenerate a) {n : ℕ}
    (z : (Cell p σ₀).nonDegenerate n) (hz : z.1 ∉ (cellBd p σ₀).obj (op ⦋n⦌)) :
    (chainCoord R X n (imgND hσ₀ z hz)).hom ∘ₗ
      ((normalizedChainComplexMap (cellX p σ₀) (ModuleCat.of R R)).f n).hom =
      (chainCoord R (Cell p σ₀) n z).hom := by
  classical
  refine (chainBasis R (Cell p σ₀) n).ext fun y => ?_
  rw [LinearMap.comp_apply, chainBasis_apply, chain_map, chainCoord_cellX_self, chainCoord_chain]
  simp only [Subtype.ext_iff]

lemma chainCoord_comp_cellX_ne {σ₀ σ : Y _⦋a⦌} (hσ₀ : σ₀ ∈ Y.nonDegenerate a)
    (hσ : σ ∈ Y.nonDegenerate a) (hne : σ ≠ σ₀) {n : ℕ} (z : (Cell p σ₀).nonDegenerate n)
    (hz : z.1 ∉ (cellBd p σ₀).obj (op ⦋n⦌)) :
    (chainCoord R X n (imgND hσ₀ z hz)).hom ∘ₗ
      ((normalizedChainComplexMap (cellX p σ) (ModuleCat.of R R)).f n).hom = 0 := by
  refine (chainBasis R (Cell p σ) n).ext fun y => ?_
  rw [LinearMap.comp_apply, chainBasis_apply, chain_map, chainCoord_cellX_ne R hσ₀ hσ hne,
    LinearMap.zero_apply]

variable (p)

lemma grCoord_cellQToGr_π {σ₀ σ : Y _⦋a⦌} (hσ₀ : σ₀ ∈ Y.nonDegenerate a) {n : ℕ}
    (z : (Cell p σ₀).nonDegenerate n) (hz : z.1 ∉ (cellBd p σ₀).obj (op ⦋n⦌))
    (c : ((Cell p σ).normalizedChainComplex (ModuleCat.of R R)).X n) :
    grCoord p R (imgND hσ₀ z hz) (not_hasAncestorLE_of_interior p hσ₀ z.1 hz)
      (((cellQToGr p R σ).f n).hom (((cokernel.π (normalizedChainComplexMap (cellBd p σ).ι
        (ModuleCat.of R R))).f n).hom c)) =
      (chainCoord R X n (imgND hσ₀ z hz)).hom
        (((normalizedChainComplexMap (cellX p σ) (ModuleCat.of R R)).f n).hom c) := by
  rw [π_cellQToGr_f_apply, cellToGr_apply, grCoord_mk]

open Classical in
/-- **The graded piece is the direct sum of the cell pairs**, degreewise: the map
`⨁_{σ ∈ Y_a^nd} N_n(P_σ)/N_n(P_{∂σ}) ⟶ (F_a/F_{a-1})_n` is bijective. -/
theorem sumX_cellQToGr_bijective (n : ℕ) :
    Function.Bijective (sumX (fun σ : Y.nonDegenerate a => cellQ p R σ.1) (grComplex p R a)
      (fun σ => cellQToGr p R σ.1) n) := by
  constructor
  · rw [injective_iff_map_eq_zero]
    intro w hw
    refine DFinsupp.ext fun σ₀ => ?_
    obtain ⟨c, hc⟩ := nRel_π_surjective R (cellBd p σ₀.1).ι n (w σ₀)
    change w σ₀ = 0
    rw [← hc, nRel_π_eq_zero_iff]
    refine mem_range_of_interior_coord p R σ₀.1 c fun z hz => ?_
    set κ := grCoord p R (imgND σ₀.2 z hz) (not_hasAncestorLE_of_interior p σ₀.2 z.1 hz)
    have hvan : ∀ σ : Y.nonDegenerate a, σ ≠ σ₀ → ∀ q, κ (((cellQToGr p R σ.1).f n).hom q) = 0 := by
      intro σ hne q
      obtain ⟨d, rfl⟩ := nRel_π_surjective R (cellBd p σ.1).ι n q
      rw [grCoord_cellQToGr_π]
      exact LinearMap.congr_fun (chainCoord_comp_cellX_ne R σ₀.2 σ.2
        (fun h => hne (Subtype.ext h)) z hz) d
    have h1 : κ (sumX (fun σ : Y.nonDegenerate a => cellQ p R σ.1) (grComplex p R a)
        (fun σ => cellQToGr p R σ.1) n w) = κ (((cellQToGr p R σ₀.1).f n).hom (w σ₀)) := by
      conv_lhs => rw [← DirectSum.sum_support_of w]
      rw [map_sum, map_sum]
      rw [Finset.sum_eq_single σ₀]
      · rw [← DirectSum.lof_eq_of R, sumX_lof]
      · intro σ _ hne
        rw [← DirectSum.lof_eq_of R, sumX_lof, hvan σ hne]
      · intro hσ₀
        rw [DFinsupp.notMem_support_iff.1 hσ₀, map_zero, map_zero, map_zero]
    rw [hw, map_zero, ← hc, grCoord_cellQToGr_π] at h1
    rw [← chainCoord_comp_cellX_self R σ₀.2 z hz]
    exact h1.symm
  · intro g
    obtain ⟨⟨v, hv⟩, rfl⟩ := Submodule.Quotient.mk_surjective _ g
    set T := LinearMap.range (sumX (fun σ : Y.nonDegenerate a => cellQ p R σ.1) (grComplex p R a)
      (fun σ => cellQToGr p R σ.1) n)
    let S' : Submodule R ((X.normalizedChainComplex (ModuleCat.of R R)).X n) :=
      (T.comap ((((baseFiltration p R).F ((a : ℤ) - 1) n).comap
        ((baseFiltration p R).F a n).subtype).mkQ)).map ((baseFiltration p R).F a n).subtype
    have hle : filtration p R a n ≤ S' := by
      rw [filtration_eq_span, Submodule.span_le]
      rintro _ ⟨x, hx, hanc, rfl⟩
      have hmem : chain R x ∈ filtration p R a n := by
        rw [filtration_eq_span]
        exact Submodule.subset_span ⟨x, hx, hanc, rfl⟩
      refine ⟨⟨chain R x, hmem⟩, ?_, rfl⟩
      change Submodule.Quotient.mk _ ∈ T
      by_cases h2 : HasAncestorLE p ((a : ℤ) - 1) x
      · have : (Submodule.Quotient.mk ⟨chain R x, hmem⟩ : (grComplex p R a).X n) = 0 := by
          rw [Submodule.Quotient.mk_eq_zero]
          change chain R x ∈ filtration p R ((a : ℤ) - 1) n
          rw [filtration_eq_span]
          exact Submodule.subset_span ⟨x, hx, h2, rfl⟩
        rw [this]
        exact zero_mem _
      · obtain ⟨τ, z, _, rfl⟩ := exists_interior p x hanc h2
        refine ⟨DirectSum.lof R _ _ τ (((cokernel.π (normalizedChainComplexMap (cellBd p τ.1).ι
          (ModuleCat.of R R))).f n).hom (chain R z)), ?_⟩
        rw [sumX_lof, π_cellQToGr_f_apply, cellToGr_apply]
        exact congrArg Submodule.Quotient.mk (Subtype.ext (chain_map R _ _))
    obtain ⟨v', hv', hvv⟩ := hle hv
    have : v' = ⟨v, hv⟩ := Subtype.ext hvv
    rw [← this]
    exact hv'

end SimplicialModel

end StableAdams.ArithmeticFractureSquare
