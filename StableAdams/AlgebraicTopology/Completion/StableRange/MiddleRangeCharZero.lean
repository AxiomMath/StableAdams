module

public import StableAdams.AlgebraicTopology.Completion.WeightDecomposition.WeightOneBound
public import StableAdams.AlgebraicTopology.Completion.StableRange.Connectivity
import Mathlib.RingTheory.Henselian
import Mathlib.RingTheory.RegularLocalRing.Defs
import Mathlib.RingTheory.SimpleRing.Principal
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Completion.StableRange.ConnectivityNextDegree
import StableAdams.Algebra.Homology.BarComplex.Homogeneous
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The minimal middle range in characteristic zero

**`minimalMiddleRange_charZero`**: over a field `R` of characteristic zero with `R ≅ ℚ`,
`MinimalMiddleRange R c` holds for every `c`: if `G_j = 0` for `j ≤ c` then
`H_k(N (kerS G)) = 0` for `c + 2 ≤ k ≤ 2c + 1`. Consequently the full stable range
`StableRangeStatement R c` holds for every `c` (`stableRange_charZero`, with the instances for `ℚ`
and `Qu = ULift ℚ`).

* **Finite type** (`subsingleton_kerS_of_finHomology`): for `k < 2(c+1)` the Adams operation `ψ²`
  is `2` on `H_k(U G)` (`psiEnd_stable_eq_smul`), so `H_k(U G)` is all weight one and
  `rank H_k(U G) ≤ rank H_k(N G)` (`rank_eig2_le_moore`); `H_k(N V(U G))` is a retract of
  `H_k(U G)`, and `H_k(eps)` is surjective, hence bijective between finite-dimensional spaces.
* **Reduction** (`subsingleton_kerS_of_minimal_general`): a cycle of `kerS G` involves finitely
  many simplices; the simplicial submodule `genObj G T` they generate is degreewise
  finite-dimensional and still vanishes through degree `c`, and its boundary maps back.
-/

open CategoryTheory Limits Opposite Simplicial AlgebraicTopology Finsupp

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness.Base

open StableAdams.ArithmeticFractureSquare.SimplicialModel StableAdams.ArithmeticFractureSquare.SimplicialModel.ModuleHomology
  StableAdams.ArithmeticFractureSquare.SimplicialModel.AffineFree StableAdams.ArithmeticFractureSquare.Affine StableAdams.ArithmeticFractureSquare.HomogeneousBarChains
  StableAdams.ArithmeticFractureSquare.BKCompleteness.StableRange StableAdams.ArithmeticFractureSquare.BKCompleteness.Weights
  StableAdams.ArithmeticFractureSquare.BKCompleteness.WeightSS StableAdams.ArithmeticFractureSquare.BKRational

local notation "UM" => StableAdams.ArithmeticFractureSquare.SimplicialModel.U

/-! ### `H_k(N V X)` is a retract of `H_k(X)` -/

section Retract

variable {R : Type u} [Field R] (X : SSet.{u})

/-- `rank H_k(N V X) ≤ rank H_k(X; R)`. -/
theorem rank_moore_V_le (x₀ : X _⦋0⦌) (k : ℕ) :
    Module.rank R ((moore (V R X)).homology k) ≤
      Module.rank R ((X.chainComplex (ModuleCat.of R R)).homology k) := by
  have hI : IsIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R X)) k) :=
    (quasiIsoAt_iff_isIso_homologyMap _ k).1
      ((DoldKan.homotopyEquivNormalizedMooreComplexAlternatingFaceMapComplex
        (Y := V R X)).quasiIso_hom.quasiIsoAt k)
  let e2 := (asIso (HomologicalComplex.homologyMap
      ((inclusionOfMooreComplex (ModuleCat.{u} R)).app (V R X)) k)).toLinearEquiv
  let e1 := (HomologicalComplex.homologyMapIso (freeChainIso R X) k).toLinearEquiv
  have hc : HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (imap R X)) k ≫
      HomologicalComplex.homologyMap
        ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (rmap R X x₀)) k = 𝟙 _ := by
    rw [← HomologicalComplex.homologyMap_comp, ← Functor.map_comp, imap_rmap,
      CategoryTheory.Functor.map_id, HomologicalComplex.homologyMap_id]
  have hinj : Function.Injective (HomologicalComplex.homologyMap
      ((alternatingFaceMapComplex (ModuleCat.{u} R)).map (imap R X)) k).hom := by
    intro a b hab
    have ha := congrArg (fun φ => φ.hom a) hc
    have hb := congrArg (fun φ => φ.hom b) hc
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply, ModuleCat.hom_id, LinearMap.id_coe,
      id_eq] at ha hb
    rw [← ha, ← hb, hab]
  calc Module.rank R ((moore (V R X)).homology k)
      = Module.rank R (((alternatingFaceMapComplex (ModuleCat.{u} R)).obj (V R X)).homology k) :=
        e2.rank_eq
    _ ≤ Module.rank R ((freeChains R X).homology k) := LinearMap.rank_le_of_injective _ hinj
    _ = _ := e1.rank_eq

end Retract

/-! ### Linear algebra -/

lemma injective_of_surjective_rank_le {R : Type u} [Field R] {M N : Type u} [AddCommGroup M]
    [Module R M] [AddCommGroup N] [Module R N] [FiniteDimensional R N] (g : M →ₗ[R] N)
    (hg : Function.Surjective g) (hr : Module.rank R M ≤ Module.rank R N) :
    Function.Injective g := by
  have hM : FiniteDimensional R M := Module.rank_lt_aleph0_iff.1
    (hr.trans_lt (Module.rank_lt_aleph0 R N))
  have h1 := LinearMap.finrank_range_add_finrank_ker g
  rw [LinearMap.range_eq_top.2 hg, finrank_top] at h1
  have h2 : Module.finrank R M ≤ Module.finrank R N :=
    Module.finrank_le_finrank_of_rank_le_rank (Cardinal.lift_le.2 hr) (Module.rank_lt_aleph0 R N)
  have h3 : Module.finrank R (LinearMap.ker g) = 0 := by omega
  rw [← LinearMap.ker_eq_bot]
  exact Submodule.finrank_eq_zero.1 h3

/-! ### The finite-type case -/

section Finite

variable {R : Type u} [Field R] [CharZero R] (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
include hR

/-- **The finite-type middle range.** If `H_j(N G) = 0` for `j ≤ c` and `G` has
finite-dimensional Moore homology, then `H_k(N (kerS G)) = 0` for `1 ≤ k ≤ 2c + 1`. -/
theorem subsingleton_kerS_of_finHomology {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ}
    (hG : ∀ k ≤ c, Subsingleton ((moore G).homology k)) (hF : FinHomology G) (k : ℕ)
    (hk1 : 1 ≤ k) (hk : k ≤ 2 * c + 1) : Subsingleton ((moore (kerS G)).homology k) := by
  refine (eps_injective_iff G k).1 ?_
  have := hF k
  refine injective_of_surjective_rank_le _ (eps_surjective G k) ?_
  have hpsi := psiEnd_stable_eq_smul G hG (m := k) (by omega) (by omega) 2
  have htop : eig2 (psiEnd G k 2) = ⊤ := by
    refine eq_top_iff.2 fun x _ => mem_eig2.2 ?_
    rw [hpsi, LinearMap.smul_apply, Module.End.one_apply, Nat.cast_ofNat]
  calc Module.rank R ((moore (V R (UM G))).homology k)
      ≤ Module.rank R (((UM G).chainComplex (ModuleCat.of R R)).homology k) :=
        rank_moore_V_le (UM G) (zeroV G) k
    _ = Module.rank R (eig2 (psiEnd G k 2)) := by rw [htop, rank_top]
    _ ≤ Module.rank R ((moore G).homology k) :=
        rank_eig2_le_moore hR k hk1 G (hG 0 (Nat.zero_le _)) hF

end Finite

/-! ### Finitely generated simplicial submodules -/

section Gen

variable {R : Type u} [CommRing R] (G : SimplicialObject (ModuleCat.{u} R)) {k : ℕ}
  (T : Finset (G _⦋k⦌))

/-- The generators in degree `n`: all simplicial operators applied to `T`. -/
def genSet (n : SimplexCategoryᵒᵖ) : Set (G.obj n) :=
  {y | ∃ x ∈ T, ∃ θ : op ⦋k⦌ ⟶ n, y = (G.map θ).hom x}

/-- The simplicial submodule generated by `T`, degreewise. -/
def genS (n : SimplexCategoryᵒᵖ) : Submodule R (G.obj n) := Submodule.span R (genSet G T n)

lemma genS_stable {m n : SimplexCategoryᵒᵖ} (θ : m ⟶ n) (x : G.obj m) (hx : x ∈ genS G T m) :
    (G.map θ).hom x ∈ genS G T n := by
  have h : genS G T m ≤ (genS G T n).comap (G.map θ).hom := by
    refine Submodule.span_le.2 fun y hy => ?_
    obtain ⟨z, hz, θ', rfl⟩ := hy
    refine Submodule.subset_span ⟨z, hz, θ' ≫ θ, ?_⟩
    rw [G.map_comp]
    rfl
  exact h hx

/-- **The simplicial submodule generated by finitely many `k`-simplices.** -/
abbrev genObj : SimplicialObject (ModuleCat.{u} R) := subObj G (genS G T) (genS_stable G T)

lemma mem_genS (x : G _⦋k⦌) (hx : x ∈ T) : x ∈ genS G T (op ⦋k⦌) :=
  Submodule.subset_span ⟨x, hx, 𝟙 _, by rw [G.map_id]; rfl⟩

instance finite_hom_op (n : SimplexCategoryᵒᵖ) : Finite (op ⦋k⦌ ⟶ n) := by
  refine Finite.of_injective (fun θ : op ⦋k⦌ ⟶ n =>
    (θ.unop.toOrderHom : Fin (n.unop.len + 1) → Fin (k + 1))) fun a b h => ?_
  apply Quiver.Hom.unop_inj
  ext1
  exact OrderHom.ext _ _ h

lemma genSet_finite (n : SimplexCategoryᵒᵖ) : (genSet G T n).Finite := by
  have : genSet G T n ⊆ Set.range (fun p : T × (op ⦋k⦌ ⟶ n) => (G.map p.2).hom p.1.1) := by
    rintro y ⟨x, hx, θ, rfl⟩
    exact ⟨(⟨x, hx⟩, θ), rfl⟩
  exact (Set.finite_range _).subset this

end Gen

section GenField

variable {R : Type u} [Field R] (G : SimplicialObject (ModuleCat.{u} R)) {k : ℕ}
  (T : Finset (G _⦋k⦌))

instance finiteDimensional_genObj (n : SimplexCategoryᵒᵖ) :
    FiniteDimensional R ((genObj G T).obj n) :=
  FiniteDimensional.span_of_finite R (genSet_finite G T n)

/-- A degreewise finite-dimensional simplicial module has finite-dimensional Moore homology. -/
lemma finHomology_of_finite (H : SimplicialObject (ModuleCat.{u} R))
    (hH : ∀ n, FiniteDimensional R (H.obj n)) : FinHomology H := fun j => by
  have := hH (op ⦋j⦌)
  have hX : FiniteDimensional R ((moore H).X j) :=
    Module.Finite.of_injective (mooreIncl H j) (mooreIncl_injective H j)
  have hC : FiniteDimensional R ((moore H).cycles j) :=
    Module.Finite.of_injective ((moore H).iCycles j).hom
      ((ModuleCat.mono_iff_injective _).1 inferInstance)
  exact Module.Finite.of_surjective ((moore H).homologyπ j).hom
    ((ModuleCat.epi_iff_surjective _).1 inferInstance)

lemma finHomology_genObj : FinHomology (genObj G T) :=
  finHomology_of_finite _ fun n => finiteDimensional_genObj G T n

end GenField

/-! ### The reduction -/

section Reduction

variable {R : Type u} [Field R] [CharZero R] (hR : ∀ c : R, ∃ q : ℚ, (q : R) = c)
include hR

/-- **The minimal middle range, general case.** -/
theorem subsingleton_kerS_of_minimal_general {G : SimplicialObject (ModuleCat.{u} R)} {c : ℕ}
    (hmin : ∀ j ≤ c, ∀ x : G _⦋j⦌, x = 0) (n : ℕ) (hn : n + 1 ≤ 2 * c + 1) :
    Subsingleton ((moore (kerS G)).homology (n + 1)) := by
  classical
  refine (subsingleton_homology_succ_iff n).2 fun y hy => ?_
  -- the generated submodule
  let T : Finset (G _⦋n + 1⦌) := (y.1.1 : G _⦋n + 1⦌ →₀ R).support
  let G' := genObj G T
  let ι : G' ⟶ G := subι G (genS G T) (genS_stable G T)
  have hι : ∀ m (a : G'.obj m), (ι.app m).hom a = a.1 := fun _ _ => rfl
  -- the lift of `y`
  let y'' : G' _⦋n + 1⦌ →₀ R :=
    ∑ x ∈ T.attach, Finsupp.single (⟨x.1, mem_genS G T x.1 x.2⟩ : G' _⦋n + 1⦌)
      ((y.1.1 : G _⦋n + 1⦌ →₀ R) x.1)
  have hy'' : Finsupp.mapDomain (ι.app (op ⦋n + 1⦌)).hom y'' = y.1.1 := by
    calc Finsupp.mapDomain (ι.app (op ⦋n + 1⦌)).hom y''
        = ∑ x ∈ T.attach, Finsupp.single x.1 ((y.1.1 : G _⦋n + 1⦌ →₀ R) x.1) := by
          rw [Finsupp.mapDomain_finsetSum]
          refine Finset.sum_congr rfl fun x _ => ?_
          exact Finsupp.mapDomain_single
      _ = ∑ x ∈ T, Finsupp.single x ((y.1.1 : G _⦋n + 1⦌ →₀ R) x) :=
          Finset.sum_attach T (fun x => Finsupp.single x ((y.1.1 : G _⦋n + 1⦌ →₀ R) x))
      _ = y.1.1 := Finsupp.sum_single _
  have hVinj : ∀ m, Function.Injective ((Vmap R (Umap ι)).app m).hom := fun m a b hab => by
    apply Subtype.ext
    have := congrArg Subtype.val hab
    exact Finsupp.mapDomain_injective (fun p q h => Subtype.ext h) this
  have haug : Affine.aug R y'' = 0 := by
    have h1 := (mem_Vsub R _).1 y.1.2
    rw [← hy'', Affine.aug_mapDomain] at h1
    exact h1
  let yV : (V R (UM G')) _⦋n + 1⦌ := ⟨y'', (mem_Vsub R _).2 haug⟩
  have hyV : ((Vmap R (Umap ι)).app _).hom yV = y.1 := Subtype.ext hy''
  have hepsV : ((eps G').app _).hom yV = 0 := by
    apply (fun a b h => Subtype.ext h : Function.Injective ((ι.app (op ⦋n + 1⦌)).hom))
    have := congrArg (fun φ => (φ.app (op ⦋n + 1⦌)).hom yV) (eps_naturality G' ι)
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at this
    rw [← this, hyV, map_zero]
    exact y.2
  let yK : (kerS G') _⦋n + 1⦌ := ⟨yV, hepsV⟩
  -- the faces of the lift vanish
  have hfaces : ∀ i : Fin (n + 2), ((kerS G').δ i).hom yK = 0 := fun i => by
    apply Subtype.ext
    apply hVinj
    change ((Vmap R (Umap ι)).app _).hom (((V R (UM G')).δ i).hom yV) = _
    have hnat := congrArg (fun φ => φ.hom yV) ((Vmap R (Umap ι)).naturality (SimplexCategory.δ i).op)
    simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
    change ((Vmap R (Umap ι)).app _).hom (((V R (UM G')).map (SimplexCategory.δ i).op).hom yV) = _
    rw [hnat, hyV]
    change _ = ((Vmap R (Umap ι)).app _).hom 0
    rw [map_zero]
    exact congrArg Subtype.val (hy i)
  -- `G'` is minimal and of finite type
  have hmin' : ∀ j ≤ c, Subsingleton ((moore G').homology j) := fun j hj =>
    homology_subsingleton_of_X j (moore_X_subsingleton j
      ⟨fun a b => Subtype.ext ((hmin j hj a.1).trans (hmin j hj b.1).symm)⟩)
  have hK := subsingleton_kerS_of_finHomology hR hmin' (finHomology_genObj G T) (n + 1)
    (by omega) hn
  obtain ⟨v, hv, hv0⟩ := (subsingleton_homology_succ_iff n).1 hK yK hfaces
  -- push the bounding simplex back
  let vV := ((Vmap R (Umap ι)).app _).hom v.1
  have hepsv : ((eps G).app _).hom vV = 0 := by
    have := congrArg (fun φ => (φ.app (op ⦋n + 2⦌)).hom v.1) (eps_naturality G' ι)
    simp only [NatTrans.comp_app, ModuleCat.hom_comp, LinearMap.comp_apply] at this
    change ((eps G).app _).hom (((Vmap R (Umap ι)).app _).hom v.1) = 0
    rw [this, LinearMap.mem_ker.1 v.2, map_zero]
  have hface : ∀ (i : Fin (n + 3)),
      ((V R (UM G)).δ i).hom vV = ((Vmap R (Umap ι)).app _).hom (((kerS G').δ i).hom v).1 :=
    fun i => by
      have hnat := congrArg (fun φ => φ.hom v.1)
        ((Vmap R (Umap ι)).naturality (SimplexCategory.δ i).op)
      simp only [ModuleCat.hom_comp, LinearMap.comp_apply] at hnat
      exact hnat.symm
  refine ⟨⟨vV, hepsv⟩, fun i => Subtype.ext ?_, Subtype.ext ?_⟩
  · change ((V R (UM G)).δ i.succ).hom vV = 0
    rw [hface, hv i]
    exact map_zero _
  · change ((V R (UM G)).δ 0).hom vV = y.1
    rw [hface, hv0, ← hyV]

/-- **`MinimalMiddleRange R c` for every `c`** (characteristic zero, `R ≅ ℚ`). -/
theorem minimalMiddleRange_charZero (c : ℕ) : MinimalMiddleRange R c := by
  intro G hmin k hk1 hk2
  obtain ⟨n, rfl⟩ : ∃ n, k = n + 1 := ⟨k - 1, by omega⟩
  exact subsingleton_kerS_of_minimal_general hR hmin n hk2

/-- **The stable range for every `c`** (characteristic zero): for a simplicial module `G` over
`R ≅ ℚ` with `H_k(N G) = 0` for `k ≤ c`, the algebra map `a : A_R (U G) ⟶ U G` is
`(2c+2)`-connected and `H_k(N (kerS G)) = 0` for `k ≤ 2c + 1`. -/
theorem stableRange_charZero (c : ℕ) : StableRangeStatement R c :=
  stableRange_of_minimal hR (minimalMiddleRange_charZero hR c)

end Reduction

/-! ### The rational instances -/

/-- `StableRangeStatement Qu c`. -/
theorem stableRange_Qu (c : ℕ) : StableRangeStatement Qu.{u} c := stableRange_charZero Qu_surj c

end StableAdams.ArithmeticFractureSquare.BKCompleteness.Base
