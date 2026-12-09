module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.BisimplicialDiagonal
public import Mathlib.Algebra.Homology.HomologicalComplexAbelian
import Mathlib.Algebra.Homology.HomologySequenceLemmas
import Mathlib.Algebra.Homology.ShortComplex.ModuleCat
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Homology of `(Δ[a], ∂Δ[a]) × F`

For a simplicial set `F`, a commutative ring `R` and `a : ℕ`, let
`Q_a(F) = relNormChains R a F`, the cokernel in `ChainComplex (ModuleCat R) ℕ` of the normalized
chain map `N_*(∂Δ[a] ⊗ F; R) ⟶ N_*(Δ[a] ⊗ F; R)`. Homology is `HomologicalComplex.homology`, and
`H_k(F; R)` means the homology of `F.normalizedChainComplex (ModuleCat.of R R)`.

Main results:

* `relSimplexProdHomology R a F k : H_{a+k}(Q_a(F)) ≅ H_k(F)`;
* `relSimplexProdHomology_naturality`: naturality in `F` (for `relNormChainsMap`);
* `relSimplexProdShuffleHomology`: the same isomorphism normalized by `(-1)^(a k)` (the
  `Δ`-first orientation), with naturality (`relSimplexProdShuffleHomology_naturality`).

Route: the bisimplicial set `F ⊠ Δ[a]` (outer index on `F`), whose diagonal is `Δ[a] × F`;
the Eilenberg–Zilber equivalence `eilenbergZilber` for it and for `F ⊠ ∂Δ[a]`; the five lemma
(`quasiIso_τ₃`) on the short exact sequences of the pair; and the column lemma `quasiIso_totMap`
for the quotient bicomplex, whose columns are computed with normalized chains to be `R[F_v]`
placed in degree `a` (`colShortComplex`, an explicit degreewise split sequence). The comparison
is constructed from the acyclic-models Eilenberg–Zilber map.
-/

open CategoryTheory Limits Opposite MonoidalCategory

open scoped Simplicial

universe u

namespace StableAdams.ArithmeticFractureSquare.SimplicialFiltration

open SSet

section Injective

variable (R : Type u) [CommRing R]

theorem coe_chainBasis (Z : SSet.{u}) (k : ℕ) :
    ⇑(chainBasis R Z k) = fun x : Z.nonDegenerate k => chain R x.1 :=
  funext (chainBasis_apply R Z k)

/-- A monomorphism of simplicial sets induces injective maps on normalized chains. -/
theorem normalizedChainComplexMap_f_injective_of_mono {Z W : SSet.{u}} (g : Z ⟶ W) [Mono g]
    (k : ℕ) :
    Function.Injective ((normalizedChainComplexMap g (ModuleCat.of R R)).f k).hom := by
  refine LinearMap.injective_of_linearIndependent (v := fun x : Z.nonDegenerate k => chain R x.1)
    ?_ ?_
  · rw [← coe_chainBasis]; exact (chainBasis R Z k).span_eq
  · have : (((normalizedChainComplexMap g (ModuleCat.of R R)).f k).hom ∘
        fun x : Z.nonDegenerate k => chain R x.1) =
        (fun y : W.nonDegenerate k => chain R y.1) ∘
          fun x : Z.nonDegenerate k => ⟨g.app _ x.1, (nonDegenerate_iff_of_mono g x.1).2 x.2⟩ :=
      funext fun x => chain_map R g x.1
    rw [this]
    have hg : Function.Injective (g.app (op ⦋k⦌)) :=
      (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app g).1 inferInstance _)
    have hW := (chainBasis R W k).linearIndependent
    rw [coe_chainBasis] at hW
    exact hW.comp _ (fun x y h => Subtype.ext (hg (congrArg Subtype.val h)))

end Injective

section ExternalProduct

/-- The simplicial set `k ↦ S × H_k` for a type `S` (the column of an external product). -/
abbrev colSSet (S : Type u) (H : SSet.{u}) : SSet.{u} where
  obj k := S × H.obj k
  map θ := ↾fun p => (p.1, H.map θ p.2)
  map_id k := by
    ext p : 3
    exact Prod.ext rfl (H.map_id_apply _ p.2)
  map_comp θ θ' := by
    ext p : 3
    exact Prod.ext rfl (H.map_comp_apply θ θ' p.2)

/-- `S × H ⟶ S' × H'` induced by `φ : S → S'` and `h : H ⟶ H'`. -/
def colMap {S S' : Type u} (φ : S → S') {H H' : SSet.{u}} (h : H ⟶ H') :
    colSSet S H ⟶ colSSet S' H' where
  app k := ↾fun p => (φ p.1, h.app k p.2)
  naturality k k' θ := by
    ext p : 3
    refine Prod.ext ?_ ?_
    · rfl
    · exact NatTrans.naturality_apply h θ p.2

theorem colMap_app_apply {S S' : Type u} (φ : S → S') {H H' : SSet.{u}} (h : H ⟶ H')
    (k : SimplexCategoryᵒᵖ) (p : (colSSet S H).obj k) :
    (colMap φ h).app k p = (φ p.1, h.app k p.2) := rfl

instance {S : Type u} {H H' : SSet.{u}} (h : H ⟶ H') [Mono h] : Mono (colMap (id : S → S) h) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  have hh : Function.Injective (h.app k) :=
    (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app h).1 inferInstance _)
  intro p q hpq
  have h1 := congrArg Prod.fst hpq
  have h2 := congrArg Prod.snd hpq
  exact Prod.ext h1 (hh h2)

/-- The external product `G ⊠ H`: the bisimplicial set with `(m, k)`-simplices `G_m × H_k`
(outer index on `G`). Its column in outer degree `m` is `colSSet G_m H`. -/
abbrev extProd (G H : SSet.{u}) : SimplicialObject SSet.{u} where
  obj m := colSSet (G.obj m) H
  map θ := colMap (G.map θ) (𝟙 H)
  map_id m := by
    ext k p : 4
    refine Prod.ext ?_ ?_
    · exact G.map_id_apply _ p.1
    · rfl
  map_comp θ θ' := by
    ext k p : 4
    refine Prod.ext ?_ ?_
    · exact G.map_comp_apply θ θ' p.1
    · rfl

/-- The map of external products induced by `g : G ⟶ G'` and `h : H ⟶ H'`. -/
def extProdMap {G G' H H' : SSet.{u}} (g : G ⟶ G') (h : H ⟶ H') :
    extProd G H ⟶ extProd G' H' where
  app m := colMap (g.app m) h
  naturality m m' θ := by
    ext k p : 4
    refine Prod.ext ?_ ?_
    · exact NatTrans.naturality_apply g θ p.1
    · rfl

theorem extProdMap_app {G G' H H' : SSet.{u}} (g : G ⟶ G') (h : H ⟶ H')
    (m : SimplexCategoryᵒᵖ) : (extProdMap g h).app m = colMap (g.app m) h := rfl

theorem extProdMap_comp {G G' G'' H H' H'' : SSet.{u}} (g : G ⟶ G') (g' : G' ⟶ G'')
    (h : H ⟶ H') (h' : H' ⟶ H'') :
    extProdMap g h ≫ extProdMap g' h' = extProdMap (g ≫ g') (h ≫ h') := rfl

/-- The diagonal of `G ⊠ H` is `H ⊗ G`. -/
def diagExtProdIso (G H : SSet.{u}) : diagFunctor.obj (extProd G H) ≅ H ⊗ G where
  hom := { app n := ↾fun p => (p.2, p.1) }
  inv := { app n := ↾fun p => (p.2, p.1) }

theorem diagExtProdIso_hom_naturality {G G' H H' : SSet.{u}} (g : G ⟶ G') (h : H ⟶ H') :
    diagFunctor.map (extProdMap g h) ≫ (diagExtProdIso G' H').hom =
      (diagExtProdIso G H).hom ≫ (h ⊗ₘ g) := rfl

end ExternalProduct

section Concentrated

variable {R : Type u} [CommRing R]

/-- The module `M` placed in degree `a`: in degree `b` it is `{_ : Unit // b = a} → M`
(so `M` for `b = a` and `0` otherwise), with zero differential. -/
def concCol (a : ℕ) (M : ModuleCat.{u} R) : ChainComplex (ModuleCat.{u} R) ℕ where
  X b := ModuleCat.of R ({_x : Unit // b = a} → M)
  d _ _ := 0

/-- The map of concentrated complexes induced by a linear map. -/
def concColMap (a : ℕ) {M N : ModuleCat.{u} R} (φ : M ⟶ N) : concCol a M ⟶ concCol a N where
  f b := ModuleCat.ofHom (LinearMap.compLeft φ.hom _)
  comm' _ _ _ := by simp [concCol]

theorem concColMap_f_apply (a : ℕ) {M N : ModuleCat.{u} R} (φ : M ⟶ N) (b : ℕ)
    (x : (concCol a M).X b) (y : {_x : Unit // b = a}) :
    ((concColMap a φ).f b).hom x y = φ.hom (x y) := rfl

theorem concColMap_comp (a : ℕ) {M N P : ModuleCat.{u} R} (φ : M ⟶ N) (ψ : N ⟶ P) :
    concColMap a φ ≫ concColMap a ψ = concColMap a (φ ≫ ψ) := rfl

theorem concColMap_zero (a : ℕ) {M N : ModuleCat.{u} R} :
    concColMap a (0 : M ⟶ N) = 0 := by
  ext b x : 3
  rfl

theorem concColMap_id (a : ℕ) {M : ModuleCat.{u} R} :
    concColMap a (𝟙 M) = 𝟙 _ := rfl

/-- The bicomplex with columns `L_v` placed in row `a`: `B_{v,b} = L_v` for `b = a`,
`0` otherwise; horizontal differential that of `L`, vertical differential zero. -/
def concBi (a : ℕ) (L : ChainComplex (ModuleCat.{u} R) ℕ) :
    HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ) where
  X v := concCol a (L.X v)
  d v w := concColMap a (L.d v w)
  shape v w h := by rw [L.shape v w h, concColMap_zero]
  d_comp_d' u v w _ _ := by rw [concColMap_comp, L.d_comp_d, concColMap_zero]

/-- The map of concentrated bicomplexes induced by a chain map. -/
def concBiMap (a : ℕ) {L L' : ChainComplex (ModuleCat.{u} R) ℕ} (φ : L ⟶ L') :
    concBi a L ⟶ concBi a L' where
  f v := concColMap a (φ.f v)
  comm' v w _ := by
    change concColMap a (φ.f v) ≫ concColMap a (L'.d v w) =
      concColMap a (L.d v w) ≫ concColMap a (φ.f w)
    rw [concColMap_comp, concColMap_comp, φ.comm]

theorem concBiMap_comp (a : ℕ) {L L' L'' : ChainComplex (ModuleCat.{u} R) ℕ} (φ : L ⟶ L')
    (ψ : L' ⟶ L'') : concBiMap a φ ≫ concBiMap a ψ = concBiMap a (φ ≫ ψ) := rfl

theorem concBiMap_id (a : ℕ) (L : ChainComplex (ModuleCat.{u} R) ℕ) :
    concBiMap a (𝟙 L) = 𝟙 _ := rfl

variable (a : ℕ) (L : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The projection `Tot_n(concBi a L) → L_m` onto the component `(m, a)` (zero unless
`m + a = n`). -/
noncomputable def concProj (m n : ℕ) : TotX (concBi a L) n →ₗ[R] L.X m where
  toFun x := if h : m + a = n then x ⟨(m, a), h⟩ ⟨(), rfl⟩ else 0
  map_add' x y := by split_ifs <;> first | rfl | simp
  map_smul' r x := by split_ifs <;> first | rfl | simp

theorem concProj_apply_of_eq (m n : ℕ) (h : m + a = n) (x : TotX (concBi a L) n) :
    concProj a L m n x = x ⟨(m, a), h⟩ ⟨(), rfl⟩ := by
  simp [concProj, h]

theorem concProj_apply_of_ne (m n : ℕ) (h : m + a ≠ n) (x : TotX (concBi a L) n) :
    concProj a L m n x = 0 := by
  simp [concProj, h]

theorem concProj_eq_zero (m n : ℕ) (h : m + a ≠ n) : concProj a L m n = 0 :=
  LinearMap.ext (concProj_apply_of_ne a L m n h)

/-- `concProj` as a morphism `Tot_n(concBi a L) ⟶ L_m`. -/
noncomputable abbrev concProjHom (m n : ℕ) : (tot (concBi a L)).X n ⟶ L.X m :=
  ModuleCat.ofHom (concProj a L m n)

theorem concProj_zero_d :
    concProj a L 0 (a - 1) ∘ₗ ((tot (concBi a L)).d a (a - 1)).hom = 0 := by
  cases a with
  | zero =>
    rw [(tot (concBi 0 L)).shape 0 0 (by simp)]
    exact LinearMap.comp_zero _
  | succ c =>
    rw [concProj_eq_zero _ L 0 _ (by omega)]
    exact LinearMap.zero_comp _

theorem concProj_d (m n : ℕ) (x : TotX (concBi a L) (n + 1)) :
    concProj a L m n (((tot (concBi a L)).d (n + 1) n).hom x) =
      (L.d (m + 1) m).hom (concProj a L (m + 1) (n + 1) x) := by
  rw [tot_d_apply _ _ _ rfl]
  by_cases h : m + a = n
  · rw [concProj_apply_of_eq a L m n h, concProj_apply_of_eq a L (m + 1) (n + 1) (by omega),
      totD_apply]
    change (L.d (m + 1) m).hom _ + ((-1 : R) ^ m) • (0 : L.X m) = _
    rw [smul_zero, add_zero]
  · rw [concProj_apply_of_ne a L m n h, concProj_apply_of_ne a L (m + 1) (n + 1) (by omega),
      map_zero]

theorem concProj_injective (m n : ℕ) (h : m + a = n ∨ n < a) :
    Function.Injective (concProj a L m n) := by
  rw [← LinearMap.ker_eq_bot, Submodule.eq_bot_iff]
  intro x hx
  funext ⟨⟨v, b⟩, hp⟩ ⟨⟨⟩, hb⟩
  simp only at hb hp
  subst b
  rcases h with h | h
  · obtain rfl : v = m := by omega
    rw [LinearMap.mem_ker, concProj_apply_of_eq a L v n h] at hx
    exact hx
  · omega

theorem concProj_surjective (m n : ℕ) (h : m + a = n) :
    Function.Surjective (concProj a L m n) := by
  intro y
  refine ⟨(fun p _ => (L.XIsoOfEq (show m = p.1.1 by have := p.2; omega)).hom.hom y :
    TotX (concBi a L) n), ?_⟩
  refine (concProj_apply_of_eq a L m n h _).trans ?_
  simp

end Concentrated

section Shift

@[reassoc]
theorem homologyIsoSc'_hom_naturality' {C : Type*} [Category* C] [HasZeroMorphisms C]
    [CategoryWithHomology C] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (i j k : ι) (hi : c.prev j = i)
    (hk : c.next j = k) :
    HomologicalComplex.homologyMap φ j ≫ (L.homologyIsoSc' i j k hi hk).hom =
      (K.homologyIsoSc' i j k hi hk).hom ≫
        ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' C c i j k).map φ) := by
  dsimp only [HomologicalComplex.homologyIsoSc', HomologicalComplex.homologyMap,
    ShortComplex.homologyMapIso_hom]
  have := congrArg (ShortComplex.homologyFunctor C).map
    ((HomologicalComplex.natIsoSc' C c i j k hi hk).hom.naturality φ)
  simp only [Functor.map_comp] at this
  exact this

@[reassoc]
theorem homologyIsoSc'_inv_naturality' {C : Type*} [Category* C] [HasZeroMorphisms C]
    [CategoryWithHomology C] {ι : Type*} {c : ComplexShape ι}
    {K L : HomologicalComplex C c} (φ : K ⟶ L) (i j k : ι) (hi : c.prev j = i)
    (hk : c.next j = k) :
    ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' C c i j k).map φ) ≫
        (L.homologyIsoSc' i j k hi hk).inv =
      (K.homologyIsoSc' i j k hi hk).inv ≫ HomologicalComplex.homologyMap φ j := by
  rw [Iso.comp_inv_eq, Category.assoc, homologyIsoSc'_hom_naturality', Iso.inv_hom_id_assoc]

variable {R : Type u} [CommRing R] (a : ℕ) (L : ChainComplex (ModuleCat.{u} R) ℕ)

/-- The morphism of short complexes computing the homology of `tot (concBi a L)` in degree
`n = a + k` by that of `L` in degree `k`. -/
noncomputable def concShiftSc (k n : ℕ) (h : a + k = n) :
    (tot (concBi a L)).sc' (n + 1) n (n - 1) ⟶ L.sc' (k + 1) k (k - 1) where
  τ₁ := ModuleCat.ofHom (concProj a L (k + 1) (n + 1))
  τ₂ := ModuleCat.ofHom (concProj a L k n)
  τ₃ := ModuleCat.ofHom (concProj a L (k - 1) (n - 1))
  comm₁₂ := by
    ext x : 2
    exact (concProj_d a L k n x).symm
  comm₂₃ := by
    subst h
    cases k with
    | zero =>
      apply ModuleCat.hom_ext
      change (L.d 0 0).hom ∘ₗ concProj a L 0 (a + 0) = _
      rw [L.shape 0 0 (by simp)]
      exact (LinearMap.zero_comp _).trans (concProj_zero_d a L).symm
    | succ j =>
      ext x : 2
      exact (concProj_d a L j (a + j) x).symm

instance (k n : ℕ) (h : a + k = n) : Epi (concShiftSc a L k n h).τ₁ :=
  (ModuleCat.epi_iff_surjective _).2 (concProj_surjective a L _ _ (by omega))

instance (k n : ℕ) (h : a + k = n) : IsIso (concShiftSc a L k n h).τ₂ :=
  (ConcreteCategory.isIso_iff_bijective _).2
    ⟨concProj_injective a L _ _ (Or.inl (by omega)), concProj_surjective a L _ _ (by omega)⟩

instance (k n : ℕ) (h : a + k = n) : Mono (concShiftSc a L k n h).τ₃ :=
  (ModuleCat.mono_iff_injective _).2 (concProj_injective a L _ _ (by omega))

/-- `H_n(Tot(concBi a L)) ≅ H_k(L)` for `a + k = n`. -/
noncomputable def concShiftHomologyIso' (k n : ℕ) (h : a + k = n) :
    (tot (concBi a L)).homology n ≅ L.homology k :=
  (tot (concBi a L)).homologyIsoSc' (n + 1) n (n - 1) (ChainComplex.prev ℕ _)
      (down_nat_next _) ≪≫
    asIso (ShortComplex.homologyMap (concShiftSc a L k n h)) ≪≫
    (L.homologyIsoSc' (k + 1) k (k - 1) (ChainComplex.prev ℕ k) (down_nat_next k)).symm

/-- `H_{a+k}(Tot(concBi a L)) ≅ H_k(L)`. -/
noncomputable def concShiftHomologyIso (k : ℕ) :
    (tot (concBi a L)).homology (a + k) ≅ L.homology k :=
  concShiftHomologyIso' a L k (a + k) rfl

theorem concProj_totMapX {L L' : ChainComplex (ModuleCat.{u} R) ℕ} (φ : L ⟶ L') (m n : ℕ)
    (x : TotX (concBi a L) n) :
    concProj a L' m n (totMapX (concBiMap a φ) n x) = (φ.f m).hom (concProj a L m n x) := by
  by_cases h : m + a = n
  · rw [concProj_apply_of_eq _ _ _ _ h, concProj_apply_of_eq _ _ _ _ h]
    rfl
  · rw [concProj_apply_of_ne _ _ _ _ h, concProj_apply_of_ne _ _ _ _ h, map_zero]

theorem concShiftSc_naturality {L L' : ChainComplex (ModuleCat.{u} R) ℕ} (φ : L ⟶ L')
    (k n : ℕ) (h : a + k = n) :
    (HomologicalComplex.shortComplexFunctor' _ _ (n + 1) n (n - 1)).map
        (totMap (concBiMap a φ)) ≫ concShiftSc a L' k n h =
      concShiftSc a L k n h ≫
        (HomologicalComplex.shortComplexFunctor' _ _ (k + 1) k (k - 1)).map φ := by
  ext x : 3
  · exact concProj_totMapX a φ _ _ x
  · exact concProj_totMapX a φ _ _ x
  · exact concProj_totMapX a φ _ _ x

theorem concShiftHomologyIso'_naturality {L L' : ChainComplex (ModuleCat.{u} R) ℕ} (φ : L ⟶ L')
    (k n : ℕ) (h : a + k = n) :
    HomologicalComplex.homologyMap (totMap (concBiMap a φ)) n ≫
        (concShiftHomologyIso' a L' k n h).hom =
      (concShiftHomologyIso' a L k n h).hom ≫ HomologicalComplex.homologyMap φ k := by
  simp only [concShiftHomologyIso', Iso.trans_hom, Iso.symm_hom, asIso_hom, Category.assoc]
  have e2 : ShortComplex.homologyMap ((HomologicalComplex.shortComplexFunctor' _ _
      (n + 1) n (n - 1)).map (totMap (concBiMap a φ))) ≫
        ShortComplex.homologyMap (concShiftSc a L' k n h) =
      ShortComplex.homologyMap (concShiftSc a L k n h) ≫ ShortComplex.homologyMap
        ((HomologicalComplex.shortComplexFunctor' _ _ (k + 1) k (k - 1)).map φ) := by
    rw [← ShortComplex.homologyMap_comp, concShiftSc_naturality, ShortComplex.homologyMap_comp]
  rw [homologyIsoSc'_hom_naturality'_assoc, reassoc_of% e2, homologyIsoSc'_inv_naturality']

theorem concShiftHomologyIso_naturality {L L' : ChainComplex (ModuleCat.{u} R) ℕ} (φ : L ⟶ L')
    (k : ℕ) :
    HomologicalComplex.homologyMap (totMap (concBiMap a φ)) (a + k) ≫
        (concShiftHomologyIso a L' k).hom =
      (concShiftHomologyIso a L k).hom ≫ HomologicalComplex.homologyMap φ k :=
  concShiftHomologyIso'_naturality a φ k (a + k) rfl

end Shift

section Column

theorem colSSet_mem_degenerate_iff {S : Type u} {H : SSet.{u}} {n : ℕ} (p : (colSSet S H) _⦋n⦌) :
    p ∈ (colSSet S H).degenerate n ↔ p.2 ∈ H.degenerate n := by
  cases n with
  | zero => simp [degenerate_zero]
  | succ n =>
    rw [degenerate_eq_iUnion_range_σ, degenerate_eq_iUnion_range_σ]
    simp only [Set.mem_iUnion, Set.mem_range]
    constructor
    · rintro ⟨i, y, rfl⟩
      exact ⟨i, y.2, rfl⟩
    · rintro ⟨i, y, hy⟩
      refine ⟨i, (p.1, y), ?_⟩
      change (p.1, H.σ i y) = p
      rw [hy]

theorem colSSet_mem_nonDegenerate_iff {S : Type u} {H : SSet.{u}} {n : ℕ}
    (p : (colSSet S H) _⦋n⦌) :
    p ∈ (colSSet S H).nonDegenerate n ↔ p.2 ∈ H.nonDegenerate n := by
  rw [mem_nonDegenerate_iff_notMem_degenerate, mem_nonDegenerate_iff_notMem_degenerate,
    colSSet_mem_degenerate_iff]

theorem le_of_mem_nonDegenerate_stdSimplex {a b : ℕ} (t : (Δ[a] : SSet.{u}) _⦋b⦌)
    (ht : t ∈ (Δ[a] : SSet.{u}).nonDegenerate b) : b ≤ a := by
  obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
  rw [stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono] at ht
  exact SimplexCategory.len_le_of_mono f

/-- The nondegenerate simplices of `Δ[a]` outside `∂Δ[a]`: only the top simplex. -/
theorem eq_topSimplex_of_notMem_boundary {a b : ℕ} (t : (Δ[a] : SSet.{u}) _⦋b⦌)
    (ht : t ∈ (Δ[a] : SSet.{u}).nonDegenerate b)
    (hb : t ∉ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋b⦌)) :
    ∃ h : a = b, t = topSimplex h := by
  have hle := le_of_mem_nonDegenerate_stdSimplex t ht
  rcases (show b < a ∨ b = a by omega) with h | rfl
  · exact absurd (by rw [boundary_obj_eq_univ b a h]; trivial) hb
  · obtain ⟨f, rfl⟩ := stdSimplex.objEquiv.symm.surjective t
    rw [stdSimplex.objEquiv_symm_mem_nonDegenerate_iff_mono] at ht
    exact ⟨rfl, by rw [SimplexCategory.eq_id_of_mono f]; rfl⟩

theorem topSimplex_notMem_boundary {a b : ℕ} (h : a = b) :
    topSimplex.{u} h ∉ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋b⦌) := by
  subst h
  exact stdSimplex.notMem_boundary a

variable (R : Type u) [CommRing R] (S : Type u) {M : ModuleCat.{u} R} (β : Module.Basis S R M)
  (a : ℕ)

open Classical in
/-- The projection of `N_b(S × Δ[a])` onto the coefficients of the simplices `(s, ι_a)`. -/
noncomputable def colPr (b : ℕ) :
    ((colSSet S Δ[a]).normalizedChainComplex (ModuleCat.of R R)).X b →ₗ[R]
      ({_x : Unit // b = a} → M) :=
  (chainBasis R (colSSet S Δ[a]) b).constr R fun y w =>
    if y.1.2 = topSimplex w.2.symm then β y.1.1 else 0

open Classical in
theorem colPr_chain {b : ℕ} (p : (colSSet S Δ[a]) _⦋b⦌) :
    colPr R S β a b (chain R p) = fun w => if p.2 = topSimplex w.2.symm then β p.1 else 0 := by
  by_cases hp : p ∈ (colSSet S Δ[a]).nonDegenerate b
  · rw [← chainBasis_apply R _ b ⟨p, hp⟩, colPr, Module.Basis.constr_basis]
  · rw [chain_eq_zero_of_degenerate R p (by rwa [mem_degenerate_iff_notMem_nonDegenerate]),
      map_zero]
    funext w
    rw [ite_eq_right_iff.2]
    · rfl
    · intro h
      exfalso
      rw [colSSet_mem_nonDegenerate_iff, h] at hp
      exact hp (topSimplex_mem_nonDegenerate _)

theorem colPr_d (b : ℕ) :
    colPr R S β a b ∘ₗ
      (((colSSet S Δ[a]).normalizedChainComplex (ModuleCat.of R R)).d (b + 1) b).hom = 0 := by
  by_cases hb : b = a
  · subst hb
    refine (chainBasis R _ (b + 1)).ext fun y => ?_
    exfalso
    have := le_of_mem_nonDegenerate_stdSimplex _ ((colSSet_mem_nonDegenerate_iff y.1).1 y.2)
    omega
  · ext x w
    exact absurd w.2 hb

/-- The chain map `N_*(S × Δ[a]) ⟶ R[S][a]`. -/
noncomputable def colPrHom :
    (colSSet S Δ[a]).normalizedChainComplex (ModuleCat.of R R) ⟶ concCol a M where
  f b := ModuleCat.ofHom (colPr R S β a b)
  comm' i j hij := by
    obtain rfl : i = j + 1 := hij.symm
    apply ModuleCat.hom_ext
    exact (LinearMap.zero_comp (colPr R S β a (j + 1))).trans (colPr_d R S β a j).symm

end Column

section ColumnSplitting

variable (R : Type u) [CommRing R] (S : Type u) {M : ModuleCat.{u} R} (β : Module.Basis S R M)
  (a : ℕ)

/-- The inclusion `S × ∂Δ[a] ⟶ S × Δ[a]`. -/
abbrev colBdι : colSSet S (∂Δ[a] : SSet.{u}) ⟶ colSSet S Δ[a] := colMap id ∂Δ[a].ι

/-- `N_b` of `S × ∂Δ[a] ⟶ S × Δ[a]` as a linear map. -/
noncomputable abbrev colIncl (b : ℕ) :
    ((colSSet S (∂Δ[a] : SSet.{u})).normalizedChainComplex (ModuleCat.of R R)).X b →ₗ[R]
      ((colSSet S Δ[a]).normalizedChainComplex (ModuleCat.of R R)).X b :=
  ((normalizedChainComplexMap (colBdι S a) (ModuleCat.of R R)).f b).hom

open Classical in
/-- A retraction of `colIncl`: simplices in `S × ∂Δ[a]` to themselves, the others to zero. -/
noncomputable def colRetr (b : ℕ) :
    ((colSSet S Δ[a]).normalizedChainComplex (ModuleCat.of R R)).X b →ₗ[R]
      ((colSSet S (∂Δ[a] : SSet.{u})).normalizedChainComplex (ModuleCat.of R R)).X b :=
  (chainBasis R (colSSet S Δ[a]) b).constr R fun y =>
    if h : y.1.2 ∈ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋b⦌) then
      chain R (Z := colSSet S (∂Δ[a] : SSet.{u})) (y.1.1, ⟨y.1.2, h⟩)
    else 0

/-- A section of `colPr`: `s ↦ (s, ι_a)`. -/
noncomputable def colSect (b : ℕ) :
    ({_x : Unit // b = a} → M) →ₗ[R]
      ((colSSet S Δ[a]).normalizedChainComplex (ModuleCat.of R R)).X b :=
  if h : b = a then
    (β.constr R fun s => chain R (Z := colSSet S Δ[a]) (s, topSimplex h.symm)) ∘ₗ
      LinearMap.proj (R := R) (φ := fun _ : {_x : Unit // b = a} => (M : Type u)) ⟨(), h⟩
  else 0

theorem colIncl_chain {b : ℕ} (p : (colSSet S (∂Δ[a] : SSet.{u})) _⦋b⦌) :
    colIncl R S a b (chain R p) = chain R (Z := colSSet S Δ[a]) (p.1, p.2.1) :=
  chain_map R _ p

theorem colRetr_basis {b : ℕ} (y : (colSSet S Δ[a]).nonDegenerate b)
    (h : y.1.2 ∈ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋b⦌)) :
    colRetr R S a b (chain R y.1) =
      chain R (Z := colSSet S (∂Δ[a] : SSet.{u})) (y.1.1, ⟨y.1.2, h⟩) := by
  rw [← chainBasis_apply R _ b y, colRetr, Module.Basis.constr_basis,
    dite_eq_left_of_eq_true (eq_true h)]

theorem colRetr_basis_of_notMem {b : ℕ} (y : (colSSet S Δ[a]).nonDegenerate b)
    (h : y.1.2 ∉ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋b⦌)) :
    colRetr R S a b (chain R y.1) = 0 := by
  rw [← chainBasis_apply R _ b y, colRetr, Module.Basis.constr_basis,
    dite_eq_right_of_eq_false (eq_false h)]

theorem colPr_constr {b : ℕ} (h : b = a) (m : M) :
    colPr R S β a b ((β.constr R fun s => chain R (Z := colSSet S Δ[a]) (s, topSimplex h.symm)) m) =
      fun _ => m := by
  have : colPr R S β a b ∘ₗ
      (β.constr R fun s => chain R (Z := colSSet S Δ[a]) (s, topSimplex h.symm)) =
      LinearMap.pi (fun _ => LinearMap.id) := by
    refine β.ext fun s => ?_
    rw [LinearMap.comp_apply, Module.Basis.constr_basis, colPr_chain]
    funext w
    exact ite_eq_left_of_eq_true _ _ (eq_true rfl)
  exact LinearMap.congr_fun this m

theorem colRetr_comp_colIncl (b : ℕ) :
    colRetr R S a b ∘ₗ colIncl R S a b = LinearMap.id := by
  refine (chainBasis R _ b).ext fun y => ?_
  rw [LinearMap.comp_apply, chainBasis_apply, colIncl_chain, LinearMap.id_apply]
  have hy : ((y.1.1, y.1.2.1) : (colSSet S Δ[a]) _⦋b⦌) ∈ (colSSet S Δ[a]).nonDegenerate b :=
    (nonDegenerate_iff_of_mono (colBdι S a) y.1).2 y.2
  exact colRetr_basis R S a ⟨_, hy⟩ y.1.2.2

theorem colPr_comp_colSect (b : ℕ) :
    colPr R S β a b ∘ₗ colSect R S β a b = LinearMap.id := by
  by_cases h : b = a
  · refine LinearMap.ext fun x => funext fun w => ?_
    rw [LinearMap.comp_apply, colSect, dite_eq_left_of_eq_true (eq_true h), LinearMap.comp_apply,
      colPr_constr R S β a h]
    rfl
  · refine LinearMap.ext fun x => funext fun w => ?_
    exact absurd w.2 h

theorem colPr_comp_colIncl (b : ℕ) :
    colPr R S β a b ∘ₗ colIncl R S a b = 0 := by
  refine (chainBasis R _ b).ext fun y => ?_
  rw [LinearMap.comp_apply, chainBasis_apply, colIncl_chain, colPr_chain, LinearMap.zero_apply]
  funext w
  exact ite_eq_right_iff.2 fun he =>
    (topSimplex_notMem_boundary w.2.symm (he ▸ y.1.2.2)).elim

theorem colIncl_colRetr_add (b : ℕ) :
    colIncl R S a b ∘ₗ colRetr R S a b + colSect R S β a b ∘ₗ colPr R S β a b =
      LinearMap.id := by
  refine (chainBasis R _ b).ext fun y => ?_
  rw [LinearMap.add_apply, LinearMap.comp_apply, LinearMap.comp_apply, LinearMap.id_apply,
    chainBasis_apply]
  by_cases hy : y.1.2 ∈ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋b⦌)
  · rw [colRetr_basis R S a y hy, colIncl_chain, colPr_chain]
    have : (fun w : {_x : Unit // b = a} =>
        if y.1.2 = topSimplex w.2.symm then β y.1.1 else 0) = 0 := by
      funext w
      exact ite_eq_right_iff.2 fun he => (topSimplex_notMem_boundary w.2.symm (he ▸ hy)).elim
    rw [this, map_zero, add_zero]
  · obtain ⟨h, ht⟩ := eq_topSimplex_of_notMem_boundary y.1.2
      ((colSSet_mem_nonDegenerate_iff y.1).1 y.2) hy
    rw [colRetr_basis_of_notMem R S a y hy, map_zero, zero_add, colPr_chain]
    have : (fun w : {_x : Unit // b = a} =>
        if y.1.2 = topSimplex w.2.symm then β y.1.1 else 0) = fun _ => β y.1.1 := by
      funext w
      exact ite_eq_left_of_eq_true _ _ (eq_true ht)
    rw [this, colSect, dite_eq_left_of_eq_true (eq_true h.symm), LinearMap.comp_apply,
      LinearMap.proj_apply,
      Module.Basis.constr_basis, ← ht]

/-- The short complex `N_*(S × ∂Δ[a]) ⟶ N_*(S × Δ[a]) ⟶ R[S][a]`. -/
noncomputable abbrev colShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (normalizedChainComplexMap (colBdι S a) (ModuleCat.of R R)) (colPrHom R S β a)
    (by
      refine HomologicalComplex.hom_ext _ _ fun b => ?_
      apply ModuleCat.hom_ext
      exact colPr_comp_colIncl R S β a b)

/-- Its degreewise splitting. -/
noncomputable def colSplitting (b : ℕ) :
    ((colShortComplex R S β a).map (HomologicalComplex.eval _ _ b)).Splitting where
  r := ModuleCat.ofHom (colRetr R S a b)
  s := ModuleCat.ofHom (colSect R S β a b)
  f_r := by ext1; exact colRetr_comp_colIncl R S a b
  s_g := by ext1; exact colPr_comp_colSect R S β a b
  id := by ext1; exact colIncl_colRetr_add R S β a b

theorem colShortComplex_shortExact : (colShortComplex R S β a).ShortExact :=
  HomologicalComplex.shortExact_of_degreewise_shortExact _ fun b =>
    (colSplitting R S β a b).shortExact

end ColumnSplitting

section Bicomplex

variable (R : Type u) [CommRing R]

theorem toNormalized_uchain {Z : SSet.{u}} {n : ℕ} (x : Z _⦋n⦌) :
    ((Z.toNormalizedChainComplex (ModuleCat.of R R)).f n).hom (uchain R x) = chain R x := by
  rw [uchain, ← ModuleCat.comp_apply, ιChainComplex_toNormalizedChainComplex_f]

variable (a : ℕ)

/-- The inclusion of bisimplicial sets `F ⊠ ∂Δ[a] ⟶ F ⊠ Δ[a]`. -/
def extProdBd (F : SSet.{u}) : extProd F (∂Δ[a] : SSet.{u}) ⟶ extProd F Δ[a] where
  app m := colBdι (F.obj m) a
  naturality _ _ _ := rfl

theorem extProdBd_naturality {F F' : SSet.{u}} (g : F ⟶ F') :
    extProdMap g (𝟙 _) ≫ extProdBd a F' = extProdBd a F ≫ extProdMap g (𝟙 _) := rfl

/-- The bicomplex map `R[F ⊠ ∂Δ[a]] ⟶ R[F ⊠ Δ[a]]`. -/
noncomputable abbrev biBd (F : SSet.{u}) :=
  (bicomplexFunctor R).map (extProdBd a F)

instance (F : SSet.{u}) : Mono (biBd R a F) := by
  refine HomologicalComplex.mono_of_mono_f _ fun v => ?_
  refine HomologicalComplex.mono_of_mono_f _ fun b => ?_
  exact (ModuleCat.mono_iff_injective _).2
    (chainComplexMap_f_injective R (colBdι (F.obj (op ⦋v⦌)) a) b)

/-- The bicomplex short exact sequence `R[F ⊠ ∂Δ[a]] ⟶ R[F ⊠ Δ[a]] ⟶ coker`. -/
noncomputable abbrev biShortComplex (F : SSet.{u}) :
    ShortComplex (HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ)
      (ComplexShape.down ℕ)) :=
  ShortComplex.mk (biBd R a F) (cokernel.π (biBd R a F)) (cokernel.condition _)

/-- The bicomplex map `R[F ⊠ Δ[a]] ⟶ concBi a C_*(F)`: in column `v`, normalization followed by
the projection onto the coefficients of the simplices `(x, ι_a)`. -/
noncomputable def biPr (F : SSet.{u}) :
    (bicomplexFunctor R).obj (extProd F Δ[a]) ⟶ concBi a (F.chainComplex (ModuleCat.of R R)) where
  f v := (colSSet (F.obj (op ⦋v⦌)) Δ[a]).toNormalizedChainComplex (ModuleCat.of R R) ≫
    colPrHom R (F.obj (op ⦋v⦌)) (uchainBasis R F v) a
  comm' v w hvw := by
    obtain rfl : v = w + 1 := hvw.symm
    refine HomologicalComplex.hom_ext _ _ fun b => ?_
    apply ModuleCat.hom_ext
    refine (uchainBasis R _ b).ext fun p => ?_
    rw [uchainBasis_apply]
    change (fun u => ((F.chainComplex (ModuleCat.of R R)).d (w + 1) w).hom
        (colPr R _ (uchainBasis R F (w + 1)) a b (((colSSet _ Δ[a]).toNormalizedChainComplex
          (ModuleCat.of R R)).f b |>.hom (uchain R p)) u)) =
      colPr R _ (uchainBasis R F w) a b (((colSSet _ Δ[a]).toNormalizedChainComplex
        (ModuleCat.of R R)).f b |>.hom ((((bicomplexFunctor R).obj (extProd F Δ[a])).d (w + 1)
          w).f b |>.hom (uchain R p)))
    symm
    rw [bicomplex_dh_uchain, map_sum, map_sum, toNormalized_uchain, colPr_chain]
    funext u
    have e : ∀ i, ((extProd F Δ[a]).δ i).app (op ⦋b⦌) p = (F.δ i p.1, p.2) := fun i => rfl
    simp only [map_smul, toNormalized_uchain, colPr_chain, Finset.sum_apply, Pi.smul_apply, e]
    split_ifs with ht
    · rw [uchainBasis_apply, uchain_d]
      refine Finset.sum_congr rfl fun i _ => ?_
      rw [uchainBasis_apply]
    · rw [map_zero]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [smul_zero]

end Bicomplex

section TotShortExact

variable {R : Type u} [CommRing R]
  {B₁ B₂ B₃ : HomologicalComplex₂ (ModuleCat.{u} R) (ComplexShape.down ℕ) (ComplexShape.down ℕ)}

theorem totMap_zero :
    totMap (0 : B₁ ⟶ B₂) = 0 := by
  ext n x : 3
  rfl

/-- `tot` sends a bidegreewise short exact sequence of bicomplexes to a short exact sequence. -/
theorem tot_shortExact (φ : B₁ ⟶ B₂) (ψ : B₂ ⟶ B₃) (w : φ ≫ ψ = 0)
    (h : ∀ v b, ((ShortComplex.mk φ ψ w).map (HomologicalComplex.eval _ _ v) |>.map
      (HomologicalComplex.eval _ _ b)).ShortExact) :
    (ShortComplex.mk (totMap φ) (totMap ψ)
      (by rw [← totMap_comp, w, totMap_zero])).ShortExact := by
  refine HomologicalComplex.shortExact_of_degreewise_shortExact _ fun n => ?_
  have hinj : ∀ v b, Function.Injective ((φ.f v).f b).hom := fun v b =>
    (h v b).moduleCat_injective_f
  have hsurj : ∀ v b, Function.Surjective ((ψ.f v).f b).hom := fun v b =>
    (h v b).moduleCat_surjective_g
  have hex : ∀ v b (x : (B₂.X v).X b), ((ψ.f v).f b).hom x = 0 →
      ∃ y, ((φ.f v).f b).hom y = x := fun v b x hx =>
    (ShortComplex.moduleCat_exact_iff _).1 (h v b).exact x hx
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · rw [ShortComplex.moduleCat_exact_iff]
    intro x hx
    have hx' : ∀ p : Anti n, ((ψ.f p.1.1).f p.1.2).hom (x p) = 0 := fun p => congrFun hx p
    exact ⟨fun p => (hex _ _ (x p) (hx' p)).choose,
      funext fun p => (hex _ _ (x p) (hx' p)).choose_spec⟩
  · rw [ModuleCat.mono_iff_injective]
    intro x y hxy
    funext p
    exact hinj _ _ (congrFun hxy p)
  · rw [ModuleCat.epi_iff_surjective]
    intro x
    exact ⟨fun p => (hsurj _ _ (x p)).choose, funext fun p => (hsurj _ _ (x p)).choose_spec⟩

end TotShortExact

section Columns

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

theorem biColumn_shortExact (v : ℕ) :
    ((biShortComplex R a F).map (HomologicalComplex.eval _ _ v)).ShortExact := by
  have hcol := isColimitOfHasCokernelOfPreservesColimit (HomologicalComplex.eval _ _ v)
    (biBd R a F)
  refine ShortComplex.ShortExact.mk' ?_ ?_ ?_
  · exact ShortComplex.exact_of_g_is_cokernel _ hcol
  · change Mono ((biBd R a F).f v)
    refine HomologicalComplex.mono_of_mono_f _ fun b => ?_
    exact (ModuleCat.mono_iff_injective _).2
      (chainComplexMap_f_injective R (colBdι (F.obj (op ⦋v⦌)) a) b)
  · change Epi ((HomologicalComplex.eval _ _ v).map (cokernel.π (biBd R a F)))
    infer_instance

end Columns

section QuotientBicomplex

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

theorem biBd_biPr : biBd R a F ≫ biPr R a F = 0 := by
  refine HomologicalComplex.hom_ext _ _ fun v => ?_
  have hz : normalizedChainComplexMap (colBdι (F.obj (op ⦋v⦌)) a) (ModuleCat.of R R) ≫
      colPrHom R _ (uchainBasis R F v) a = 0 := (colShortComplex R _ (uchainBasis R F v) a).zero
  change chainComplexMap (colBdι (F.obj (op ⦋v⦌)) a) (ModuleCat.of R R) ≫
      ((colSSet (F.obj (op ⦋v⦌)) Δ[a]).toNormalizedChainComplex (ModuleCat.of R R) ≫
        colPrHom R _ (uchainBasis R F v) a) = 0
  rw [← Category.assoc, ← toNormalizedChainComplex_normalizedChainComplexMap, Category.assoc, hz,
    comp_zero]

/-- The induced bicomplex map `coker(R[F ⊠ ∂Δ[a]] ⟶ R[F ⊠ Δ[a]]) ⟶ concBi a C_*(F)`. -/
noncomputable def biPhi : cokernel (biBd R a F) ⟶ concBi a (F.chainComplex (ModuleCat.of R R)) :=
  cokernel.desc _ (biPr R a F) (biBd_biPr R a F)

theorem π_biPhi_f (v : ℕ) :
    (cokernel.π (biBd R a F)).f v ≫ (biPhi R a F).f v = (biPr R a F).f v := by
  rw [← HomologicalComplex.comp_f, biPhi, cokernel.π_desc]

/-- The comparison of the column `v` short exact sequences. -/
noncomputable def biColHom (v : ℕ) :
    (biShortComplex R a F).map (HomologicalComplex.eval _ _ v) ⟶
      colShortComplex R (F.obj (op ⦋v⦌)) (uchainBasis R F v) a where
  τ₁ := (colSSet (F.obj (op ⦋v⦌)) (∂Δ[a] : SSet.{u})).toNormalizedChainComplex (ModuleCat.of R R)
  τ₂ := (colSSet (F.obj (op ⦋v⦌)) Δ[a]).toNormalizedChainComplex (ModuleCat.of R R)
  τ₃ := (biPhi R a F).f v
  comm₁₂ := toNormalizedChainComplex_normalizedChainComplexMap _ _
  comm₂₃ := (π_biPhi_f R a F v).symm

theorem quasiIso_biPhi_f (v : ℕ) : QuasiIso ((biPhi R a F).f v) :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (biColHom R a F v)
    (biColumn_shortExact R a F v) (colShortComplex_shortExact R _ (uchainBasis R F v) a)
    ((colSSet (F.obj (op ⦋v⦌)) (∂Δ[a] : SSet.{u})).homotopyEquivNormalizedChainComplex
      (ModuleCat.of R R)).quasiIso_hom
    ((colSSet (F.obj (op ⦋v⦌)) Δ[a]).homotopyEquivNormalizedChainComplex
      (ModuleCat.of R R)).quasiIso_hom

theorem quasiIso_totMap_biPhi : QuasiIso (totMap (biPhi R a F)) :=
  quasiIso_totMap _ (quasiIso_biPhi_f R a F)

/-- The short exact sequence of total complexes `Tot R[F ⊠ ∂Δ[a]] ⟶ Tot R[F ⊠ Δ[a]] ⟶ Tot coker`. -/
noncomputable abbrev totShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (totMap (biBd R a F)) (totMap (cokernel.π (biBd R a F)))
    (by rw [← totMap_comp, cokernel.condition, totMap_zero])

theorem totShortComplex_shortExact : (totShortComplex R a F).ShortExact :=
  tot_shortExact _ _ (cokernel.condition _) fun v b =>
    (biColumn_shortExact R a F v).map_of_exact (HomologicalComplex.eval _ _ b)

end QuotientBicomplex

section Pair

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

/-- The inclusion `∂Δ[a] × F ⟶ Δ[a] × F`. -/
abbrev prodBd : (∂Δ[a] : SSet.{u}) ⊗ F ⟶ Δ[a] ⊗ F := (∂Δ[a]).ι ▷ F

instance : Mono (prodBd a F) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [mono_iff_injective]
  intro p q hpq
  have h1 := congrArg Prod.fst hpq
  have h2 := congrArg Prod.snd hpq
  exact Prod.ext (Subtype.ext h1) h2

/-- The relative normalized chains `N_*(Δ[a] × F; R) / N_*(∂Δ[a] × F; R)`, as the cokernel of the
induced chain map. -/
noncomputable abbrev relNormChains : ChainComplex (ModuleCat.{u} R) ℕ :=
  cokernel (normalizedChainComplexMap (prodBd a F) (ModuleCat.of R R))

/-- The relative unnormalized chains `C_*(Δ[a] × F; R) / C_*(∂Δ[a] × F; R)`. -/
noncomputable abbrev relChains : ChainComplex (ModuleCat.{u} R) ℕ :=
  cokernel (chainComplexMap (prodBd a F) (ModuleCat.of R R))

/-- The short exact sequence of normalized chains of the pair. -/
noncomputable abbrev normPairShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (normalizedChainComplexMap (prodBd a F) (ModuleCat.of R R)) (cokernel.π _)
    (cokernel.condition _)

/-- The short exact sequence of unnormalized chains of the pair. -/
noncomputable abbrev pairShortComplex : ShortComplex (ChainComplex (ModuleCat.{u} R) ℕ) :=
  ShortComplex.mk (chainComplexMap (prodBd a F) (ModuleCat.of R R)) (cokernel.π _)
    (cokernel.condition _)

theorem normPairShortComplex_shortExact : (normPairShortComplex R a F).ShortExact :=
  ShortComplex.ShortExact.mk' ((normPairShortComplex R a F).exact_of_g_is_cokernel
    (cokernelIsCokernel _))
    (HomologicalComplex.mono_of_mono_f _ fun b => (ModuleCat.mono_iff_injective _).2
      (normalizedChainComplexMap_f_injective_of_mono R (prodBd a F) b))
    (by dsimp [normPairShortComplex]; infer_instance)

theorem pairShortComplex_shortExact : (pairShortComplex R a F).ShortExact :=
  ShortComplex.ShortExact.mk' ((pairShortComplex R a F).exact_of_g_is_cokernel
    (cokernelIsCokernel _))
    (HomologicalComplex.mono_of_mono_f _ fun b => (ModuleCat.mono_iff_injective _).2
      (chainComplexMap_f_injective R (prodBd a F) b))
    (by dsimp [pairShortComplex]; infer_instance)

/-- Normalization of the pair: `C_*(pair) ⟶ N_*(pair)`. -/
noncomputable def pairNormalize : pairShortComplex R a F ⟶ normPairShortComplex R a F where
  τ₁ := ((∂Δ[a] : SSet.{u}) ⊗ F).toNormalizedChainComplex (ModuleCat.of R R)
  τ₂ := ((Δ[a] : SSet.{u}) ⊗ F).toNormalizedChainComplex (ModuleCat.of R R)
  τ₃ := cokernel.map _ _ _ _ (toNormalizedChainComplex_normalizedChainComplexMap _ _)
  comm₁₂ := toNormalizedChainComplex_normalizedChainComplexMap _ _
  comm₂₃ := (cokernel.π_desc _ _ _).symm

theorem quasiIso_pairNormalize_τ₃ : QuasiIso (pairNormalize R a F).τ₃ :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (pairNormalize R a F)
    (pairShortComplex_shortExact R a F) (normPairShortComplex_shortExact R a F)
    (((∂Δ[a] : SSet.{u}) ⊗ F).homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).quasiIso_hom
    (((Δ[a] : SSet.{u}) ⊗ F).homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).quasiIso_hom

/-- The Eilenberg–Zilber map for `F ⊠ H`, landing in the chains of `H ⊗ F`. -/
noncomputable def ezProd (H : SSet.{u}) :
    tot ((bicomplexFunctor R).obj (extProd F H)) ⟶ (H ⊗ F).chainComplex (ModuleCat.of R R) :=
  (ezHom R).app (extProd F H) ≫ chainComplexMap (diagExtProdIso F H).hom (ModuleCat.of R R)

theorem quasiIso_ezProd (H : SSet.{u}) : QuasiIso (ezProd R F H) := by
  have h1 : QuasiIso ((ezHom R).app (extProd F H)) := (eilenbergZilber R _).quasiIso_hom
  have h2 : QuasiIso (chainComplexMap (diagExtProdIso F H).hom (ModuleCat.of R R)) :=
    (HomotopyEquiv.ofIso (((chainComplexFunctor (ModuleCat.{u} R)).obj
      (ModuleCat.of R R)).mapIso (diagExtProdIso F H))).quasiIso_hom
  exact quasiIso_comp _ _ (hφ := h1) (hφ' := h2)

theorem ezProd_naturality {F' : SSet.{u}} {H H' : SSet.{u}} (g : F ⟶ F') (h : H ⟶ H') :
    totMap ((bicomplexFunctor R).map (extProdMap g h)) ≫ ezProd R F' H' =
      ezProd R F H ≫ chainComplexMap (h ⊗ₘ g) (ModuleCat.of R R) := by
  have e2 : (diagChains R).map (extProdMap g h) ≫
      chainComplexMap (diagExtProdIso F' H').hom (ModuleCat.of R R) =
      chainComplexMap (diagExtProdIso F H).hom (ModuleCat.of R R) ≫
        chainComplexMap (h ⊗ₘ g) (ModuleCat.of R R) := by
    change chainComplexMap (diagFunctor.map (extProdMap g h)) (ModuleCat.of R R) ≫ _ = _
    rw [← chainComplexMap_comp', ← chainComplexMap_comp', diagExtProdIso_hom_naturality]
  have : (totChains R).map (extProdMap g h) ≫ ((ezHom R).app (extProd F' H') ≫
      chainComplexMap (diagExtProdIso F' H').hom (ModuleCat.of R R)) =
      ((ezHom R).app (extProd F H) ≫ chainComplexMap (diagExtProdIso F H).hom
        (ModuleCat.of R R)) ≫ chainComplexMap (h ⊗ₘ g) (ModuleCat.of R R) := by
    have h1 := (ezHom R).naturality (extProdMap g h)
    exact (Category.assoc _ _ _).symm.trans <|
      (congrArg (fun φ => φ ≫ chainComplexMap (diagExtProdIso F' H').hom (ModuleCat.of R R))
        h1).trans <| (Category.assoc _ _ _).trans <|
      (congrArg (fun φ => (ezHom R).app (extProd F H) ≫ φ) e2).trans (Category.assoc _ _ _).symm
  exact this

theorem ezProd_bd :
    totMap (biBd R a F) ≫ ezProd R F Δ[a] =
      ezProd R F (∂Δ[a] : SSet.{u}) ≫ chainComplexMap (prodBd a F) (ModuleCat.of R R) :=
  ezProd_naturality R F (𝟙 F) (∂Δ[a]).ι

/-- The comparison of the total short exact sequence with the pair sequence. -/
noncomputable def totToPair : totShortComplex R a F ⟶ pairShortComplex R a F where
  τ₁ := ezProd R F (∂Δ[a] : SSet.{u})
  τ₂ := ezProd R F Δ[a]
  τ₃ := by
    have := (totShortComplex_shortExact R a F).epi_g
    exact (totShortComplex_shortExact R a F).exact.desc (ezProd R F Δ[a] ≫ cokernel.π _) (by
      rw [reassoc_of% ezProd_bd R a F, cokernel.condition, comp_zero])
  comm₁₂ := (ezProd_bd R a F).symm
  comm₂₃ := by
    have := (totShortComplex_shortExact R a F).epi_g
    exact ((totShortComplex_shortExact R a F).exact.g_desc _ _).symm

theorem quasiIso_totToPair_τ₃ : QuasiIso (totToPair R a F).τ₃ :=
  HomologicalComplex.HomologySequence.quasiIso_τ₃ (totToPair R a F)
    (totShortComplex_shortExact R a F) (pairShortComplex_shortExact R a F)
    (quasiIso_ezProd R F _) (quasiIso_ezProd R F _)

end Pair

section Main

variable {R : Type u} [CommRing R]

/-- The homology isomorphism induced by a quasi-isomorphism. -/
noncomputable def qisoHomologyIso {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    (hf : QuasiIso f) (n : ℕ) : K.homology n ≅ L.homology n :=
  @asIso _ _ _ _ (HomologicalComplex.homologyMap f n)
    ((quasiIsoAt_iff_isIso_homologyMap f n).1 (hf.quasiIsoAt n))

@[simp]
theorem qisoHomologyIso_hom {K L : ChainComplex (ModuleCat.{u} R) ℕ} (f : K ⟶ L)
    (hf : QuasiIso f) (n : ℕ) :
    (qisoHomologyIso f hf n).hom = HomologicalComplex.homologyMap f n := rfl

variable (R) (a : ℕ) (F : SSet.{u})

/-- `H_n(N_*(Δ[a] × F)/N_*(∂Δ[a] × F)) ≅ H_n(Tot(concBi a C_*(F)))`, for every `n`. -/
noncomputable def relNormChainsHomologyIsoTot (n : ℕ) :
    (relNormChains R a F).homology n ≅
      (tot (concBi a (F.chainComplex (ModuleCat.of R R)))).homology n :=
  (qisoHomologyIso _ (quasiIso_pairNormalize_τ₃ R a F) n).symm ≪≫
    (qisoHomologyIso _ (quasiIso_totToPair_τ₃ R a F) n).symm ≪≫
    qisoHomologyIso _ (quasiIso_totMap_biPhi R a F) n

/-- **Homology of `(Δ[a], ∂Δ[a]) × F`.** For a simplicial set `F`, a commutative ring `R` and
`a k : ℕ`, `H_{a+k}(N_*(Δ[a] × F; R) / N_*(∂Δ[a] × F; R)) ≅ H_k(N_*(F; R))`. -/
noncomputable def relSimplexProdHomology (k : ℕ) :
    (relNormChains R a F).homology (a + k) ≅
      (F.normalizedChainComplex (ModuleCat.of R R)).homology k :=
  relNormChainsHomologyIsoTot R a F (a + k) ≪≫
    concShiftHomologyIso a (F.chainComplex (ModuleCat.of R R)) k ≪≫
    qisoHomologyIso _ (F.homotopyEquivNormalizedChainComplex (ModuleCat.of R R)).quasiIso_hom k

end Main

section Naturality

theorem normalizedChainComplexMap_comp' {R : Type u} [CommRing R] {Z₁ Z₂ Z₃ : SSet.{u}}
    (g₁ : Z₁ ⟶ Z₂) (g₂ : Z₂ ⟶ Z₃) :
    normalizedChainComplexMap (g₁ ≫ g₂) (ModuleCat.of R R) =
      normalizedChainComplexMap g₁ (ModuleCat.of R R) ≫
        normalizedChainComplexMap g₂ (ModuleCat.of R R) :=
  (normalizedChainComplexFunctorObj (ModuleCat.of R R)).map_comp g₁ g₂

theorem iso_inv_square {C : Type*} [Category* C] {X₁ X₂ Y₁ Y₂ : C} (e₁ : X₁ ≅ Y₁) (e₂ : X₂ ≅ Y₂)
    (p : X₁ ⟶ X₂) (q : Y₁ ⟶ Y₂) (h : p ≫ e₂.hom = e₁.hom ≫ q) :
    q ≫ e₂.inv = e₁.inv ≫ p := by
  rw [Iso.comp_inv_eq, Category.assoc, h, Iso.inv_hom_id_assoc]

variable (R : Type u) [CommRing R] (a : ℕ) {F F' : SSet.{u}} (g : F ⟶ F')

theorem prodBd_naturality :
    prodBd a F ≫ ((Δ[a] : SSet.{u}) ◁ g) = ((∂Δ[a] : SSet.{u}) ◁ g) ≫ prodBd a F' :=
  (whisker_exchange _ _).symm

/-- The map `N_*(Δ[a] × F)/N_*(∂Δ[a] × F) ⟶ N_*(Δ[a] × F')/N_*(∂Δ[a] × F')` induced by
`g : F ⟶ F'`. -/
noncomputable def relNormChainsMap : relNormChains R a F ⟶ relNormChains R a F' :=
  cokernel.map _ _ (normalizedChainComplexMap ((∂Δ[a] : SSet.{u}) ◁ g) (ModuleCat.of R R))
    (normalizedChainComplexMap ((Δ[a] : SSet.{u}) ◁ g) (ModuleCat.of R R)) (by
      rw [← normalizedChainComplexMap_comp', ← normalizedChainComplexMap_comp',
        prodBd_naturality])

/-- The map of relative unnormalized chains induced by `g : F ⟶ F'`. -/
noncomputable def relChainsMap : relChains R a F ⟶ relChains R a F' :=
  cokernel.map _ _ (chainComplexMap ((∂Δ[a] : SSet.{u}) ◁ g) (ModuleCat.of R R))
    (chainComplexMap ((Δ[a] : SSet.{u}) ◁ g) (ModuleCat.of R R)) (by
      rw [← chainComplexMap_comp', ← chainComplexMap_comp', prodBd_naturality])

theorem pairNormalize_naturality :
    relChainsMap R a g ≫ (pairNormalize R a F').τ₃ =
      (pairNormalize R a F).τ₃ ≫ relNormChainsMap R a g := by
  rw [← cancel_epi (cokernel.π _)]
  simp only [relChainsMap, relNormChainsMap, pairNormalize, cokernel.π_desc_assoc,
    Category.assoc, cokernel.π_desc]
  rw [← toNormalizedChainComplex_normalizedChainComplexMap_assoc]

theorem biBd_naturality :
    biBd R a F ≫ (bicomplexFunctor R).map (extProdMap g (𝟙 Δ[a])) =
      (bicomplexFunctor R).map (extProdMap g (𝟙 (∂Δ[a] : SSet.{u}))) ≫ biBd R a F' := by
  rw [← Functor.map_comp, ← Functor.map_comp]
  rfl

/-- The map of quotient bicomplexes induced by `g : F ⟶ F'`. -/
noncomputable def biQMap : cokernel (biBd R a F) ⟶ cokernel (biBd R a F') :=
  cokernel.map _ _ ((bicomplexFunctor R).map (extProdMap g (𝟙 (∂Δ[a] : SSet.{u}))))
    ((bicomplexFunctor R).map (extProdMap g (𝟙 Δ[a]))) (biBd_naturality R a g).symm

theorem totToPair_τ₃_fac (F : SSet.{u}) :
    totMap (cokernel.π (biBd R a F)) ≫ (totToPair R a F).τ₃ =
      ezProd R F Δ[a] ≫ cokernel.π (chainComplexMap (prodBd a F) (ModuleCat.of R R)) :=
  (totToPair R a F).comm₂₃.symm

theorem totToPair_naturality :
    totMap (biQMap R a g) ≫ (totToPair R a F').τ₃ =
      (totToPair R a F).τ₃ ≫ relChainsMap R a g := by
  have := (totShortComplex_shortExact R a F).epi_g
  rw [← cancel_epi (totMap (cokernel.π (biBd R a F)))]
  have e1 : cokernel.π (biBd R a F) ≫ biQMap R a g =
      (bicomplexFunctor R).map (extProdMap g (𝟙 Δ[a])) ≫ cokernel.π (biBd R a F') :=
    cokernel.π_desc _ _ _
  have e2 : cokernel.π (chainComplexMap (prodBd a F) (ModuleCat.of R R)) ≫ relChainsMap R a g =
      chainComplexMap ((Δ[a] : SSet.{u}) ◁ g) (ModuleCat.of R R) ≫
        cokernel.π (chainComplexMap (prodBd a F') (ModuleCat.of R R)) :=
    cokernel.π_desc _ _ _
  have e3 := ezProd_naturality R F g (𝟙 Δ[a])
  rw [id_tensorHom] at e3
  rw [← Category.assoc, ← totMap_comp, e1, totMap_comp, Category.assoc, totToPair_τ₃_fac,
    reassoc_of% totToPair_τ₃_fac, e2, reassoc_of% e3]

theorem biPr_naturality :
    (bicomplexFunctor R).map (extProdMap g (𝟙 Δ[a])) ≫ biPr R a F' =
      biPr R a F ≫ concBiMap a (chainComplexMap g (ModuleCat.of R R)) := by
  refine HomologicalComplex.hom_ext _ _ fun v => ?_
  refine HomologicalComplex.hom_ext _ _ fun b => ?_
  apply ModuleCat.hom_ext
  refine (uchainBasis R _ b).ext fun p => ?_
  rw [uchainBasis_apply]
  change colPr R _ (uchainBasis R F' v) a b (((colSSet _ Δ[a]).toNormalizedChainComplex
      (ModuleCat.of R R)).f b |>.hom (((chainComplexMap (colMap (g.app (op ⦋v⦌)) (𝟙 Δ[a]))
        (ModuleCat.of R R)).f b).hom (uchain R p))) =
    fun w => ((chainComplexMap g (ModuleCat.of R R)).f v).hom
      (colPr R _ (uchainBasis R F v) a b (((colSSet _ Δ[a]).toNormalizedChainComplex
        (ModuleCat.of R R)).f b |>.hom (uchain R p)) w)
  rw [uchain_map, toNormalized_uchain, toNormalized_uchain, colPr_chain, colPr_chain]
  funext w
  change (if p.2 = topSimplex w.2.symm then uchainBasis R F' v (g.app _ p.1) else 0) =
    ((chainComplexMap g (ModuleCat.of R R)).f v).hom
      (if p.2 = topSimplex w.2.symm then uchainBasis R F v p.1 else 0)
  split_ifs
  · rw [uchainBasis_apply, uchainBasis_apply, uchain_map]
  · rw [map_zero]

theorem biPhi_naturality :
    biQMap R a g ≫ biPhi R a F' =
      biPhi R a F ≫ concBiMap a (chainComplexMap g (ModuleCat.of R R)) := by
  rw [← cancel_epi (cokernel.π _)]
  simp only [biQMap, biPhi, cokernel.π_desc_assoc, Category.assoc, cokernel.π_desc]
  exact biPr_naturality R a g

theorem relNormChainsHomologyIsoTot_naturality (n : ℕ) :
    HomologicalComplex.homologyMap (relNormChainsMap R a g) n ≫
        (relNormChainsHomologyIsoTot R a F' n).hom =
      (relNormChainsHomologyIsoTot R a F n).hom ≫
        HomologicalComplex.homologyMap
          (totMap (concBiMap a (chainComplexMap g (ModuleCat.of R R)))) n := by
  have sA := iso_inv_square (qisoHomologyIso _ (quasiIso_pairNormalize_τ₃ R a F) n)
    (qisoHomologyIso _ (quasiIso_pairNormalize_τ₃ R a F') n)
    (HomologicalComplex.homologyMap (relChainsMap R a g) n)
    (HomologicalComplex.homologyMap (relNormChainsMap R a g) n) (by
      simp only [qisoHomologyIso_hom, ← HomologicalComplex.homologyMap_comp,
        pairNormalize_naturality])
  have sB := iso_inv_square (qisoHomologyIso _ (quasiIso_totToPair_τ₃ R a F) n)
    (qisoHomologyIso _ (quasiIso_totToPair_τ₃ R a F') n)
    (HomologicalComplex.homologyMap (totMap (biQMap R a g)) n)
    (HomologicalComplex.homologyMap (relChainsMap R a g) n) (by
      simp only [qisoHomologyIso_hom, ← HomologicalComplex.homologyMap_comp,
        totToPair_naturality])
  have sΦ : HomologicalComplex.homologyMap (totMap (biQMap R a g)) n ≫
      HomologicalComplex.homologyMap (totMap (biPhi R a F')) n =
      HomologicalComplex.homologyMap (totMap (biPhi R a F)) n ≫
        HomologicalComplex.homologyMap
          (totMap (concBiMap a (chainComplexMap g (ModuleCat.of R R)))) n := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      ← totMap_comp, ← totMap_comp, biPhi_naturality]
  simp only [relNormChainsHomologyIsoTot, Iso.trans_hom, Iso.symm_hom, Category.assoc]
  rw [reassoc_of% sA, reassoc_of% sB]
  exact congrArg _ (congrArg _ sΦ)

/-- **Naturality in `F`** of `relSimplexProdHomology`. -/
theorem relSimplexProdHomology_naturality (k : ℕ) :
    HomologicalComplex.homologyMap (relNormChainsMap R a g) (a + k) ≫
        (relSimplexProdHomology R a F' k).hom =
      (relSimplexProdHomology R a F k).hom ≫
        HomologicalComplex.homologyMap (normalizedChainComplexMap g (ModuleCat.of R R)) k := by
  have sN : HomologicalComplex.homologyMap (chainComplexMap g (ModuleCat.of R R)) k ≫
      HomologicalComplex.homologyMap (F'.toNormalizedChainComplex (ModuleCat.of R R)) k =
      HomologicalComplex.homologyMap (F.toNormalizedChainComplex (ModuleCat.of R R)) k ≫
        HomologicalComplex.homologyMap (normalizedChainComplexMap g (ModuleCat.of R R)) k := by
    rw [← HomologicalComplex.homologyMap_comp, ← HomologicalComplex.homologyMap_comp,
      toNormalizedChainComplex_normalizedChainComplexMap]
  simp only [relSimplexProdHomology, Iso.trans_hom, qisoHomologyIso_hom, Category.assoc,
    homotopyEquivNormalizedChainComplex_hom]
  rw [reassoc_of% relNormChainsHomologyIsoTot_naturality R a g (a + k),
    reassoc_of% concShiftHomologyIso_naturality a (chainComplexMap g (ModuleCat.of R R)) k, sN]

end Naturality

section DegreeZeroComparison

variable (R : Type u) [CommRing R]

instance uniqueStdSimplexZero (b : ℕ) : Unique ((Δ[0] : SSet.{u}) _⦋b⦌) where
  default := stdSimplex.objEquiv.symm (SimplexCategory.const ⦋b⦌ ⦋0⦌ 0)
  uniq _ := (Δ0_subsingleton.{u} b).elim _ _

end DegreeZeroComparison

section DegreeZeroTheorem

variable (R : Type u) [CommRing R] (F : SSet.{u})

instance isIso_snd_stdSimplexZero : IsIso (CartesianMonoidalCategory.snd (Δ[0] : SSet.{u}) F) := by
  rw [NatTrans.isIso_iff_isIso_app]
  intro n
  induction n using Opposite.rec with
  | op n =>
    obtain ⟨b, rfl⟩ : ∃ b, n = ⦋b⦌ := ⟨n.len, rfl⟩
    rw [isIso_iff_bijective]
    refine ⟨fun p q hpq => Prod.ext (Subsingleton.elim (h := Δ0_subsingleton.{u} b) _ _) hpq,
      fun x => ⟨((default : (Δ[0] : SSet.{u}) _⦋b⦌), x), rfl⟩⟩

end DegreeZeroTheorem

section HomologyClasses

/-! ### Homology classes of generalized cycles -/

variable {R : Type u} [CommRing R]

/-- The class `A ⟶ H_i(K)` of a generalized cycle `x : A ⟶ K_i`. -/
noncomputable def homClass {A : ModuleCat.{u} R} (K : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ)
    (x : A ⟶ K.X i) (hx : x ≫ K.d i (i - 1) = 0) : A ⟶ K.homology i :=
  K.liftCycles x (i - 1) (down_nat_next i) hx ≫ K.homologyπ i

theorem homClass_congr {A : ModuleCat.{u} R} (K : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ)
    {x y : A ⟶ K.X i} (h : x = y) (hx : x ≫ K.d i (i - 1) = 0) :
    homClass K i x hx = homClass K i y (h ▸ hx) := by
  subst h
  rfl

@[reassoc]
theorem homClass_homologyMap {A : ModuleCat.{u} R} {K L : ChainComplex (ModuleCat.{u} R) ℕ}
    (f : K ⟶ L) (i : ℕ) (x : A ⟶ K.X i) (hx : x ≫ K.d i (i - 1) = 0) :
    homClass K i x hx ≫ HomologicalComplex.homologyMap f i =
      homClass L i (x ≫ f.f i) (by rw [Category.assoc, f.comm, reassoc_of% hx, zero_comp]) := by
  simp only [homClass, Category.assoc, HomologicalComplex.homologyπ_naturality,
    HomologicalComplex.liftCycles_comp_cyclesMap_assoc]

theorem homClass_smul {A : ModuleCat.{u} R} (K : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ) (n : ℤ)
    (x : A ⟶ K.X i) (hx : x ≫ K.d i (i - 1) = 0) :
    homClass K i (n • x) (by rw [Preadditive.zsmul_comp, hx, smul_zero]) =
      n • homClass K i x hx := by
  have e : K.liftCycles (n • x) (i - 1) (down_nat_next i)
      (by rw [Preadditive.zsmul_comp, hx, smul_zero]) =
      n • K.liftCycles x (i - 1) (down_nat_next i) hx := by
    rw [← cancel_mono (K.iCycles i), HomologicalComplex.liftCycles_i, Preadditive.zsmul_comp,
      HomologicalComplex.liftCycles_i]
  simp only [homClass]
  rw [e, Preadditive.zsmul_comp]

theorem homClass_sub {A : ModuleCat.{u} R} (K : ChainComplex (ModuleCat.{u} R) ℕ) (i : ℕ)
    (x y : A ⟶ K.X i) (hx : x ≫ K.d i (i - 1) = 0) (hy : y ≫ K.d i (i - 1) = 0) :
    homClass K i (x - y) (by rw [Preadditive.sub_comp, hx, hy, sub_zero]) =
      homClass K i x hx - homClass K i y hy := by
  have e : K.liftCycles (x - y) (i - 1) (down_nat_next i)
      (by rw [Preadditive.sub_comp, hx, hy, sub_zero]) =
      K.liftCycles x (i - 1) (down_nat_next i) hx -
        K.liftCycles y (i - 1) (down_nat_next i) hy := by
    rw [← cancel_mono (K.iCycles i), HomologicalComplex.liftCycles_i, Preadditive.sub_comp,
      HomologicalComplex.liftCycles_i, HomologicalComplex.liftCycles_i]
  simp only [homClass]
  rw [e, Preadditive.sub_comp]

end HomologyClasses

section ClassComputations

variable {R : Type u} [CommRing R]

theorem homClass_homologyIsoSc'_hom {A : ModuleCat.{u} R} (K : ChainComplex (ModuleCat.{u} R) ℕ)
    (j : ℕ) (x : A ⟶ K.X j) (hx : x ≫ K.d j (j - 1) = 0) :
    homClass K j x hx ≫ (K.homologyIsoSc' (j + 1) j (j - 1) (ChainComplex.prev ℕ j)
      (down_nat_next j)).hom =
      (K.sc' (j + 1) j (j - 1)).liftCycles x hx ≫ (K.sc' (j + 1) j (j - 1)).homologyπ := by
  rw [homClass, Category.assoc, HomologicalComplex.π_homologyIsoSc'_hom, ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.sc' (j + 1) j (j - 1)).iCycles, Category.assoc,
    HomologicalComplex.cyclesIsoSc'_hom_iCycles]
  exact (HomologicalComplex.liftCycles_i _ _ _ _ _).trans
    (ShortComplex.liftCycles_i (K.sc' (j + 1) j (j - 1)) x hx).symm

theorem sc'_liftCycles_homologyIsoSc'_inv {A : ModuleCat.{u} R}
    (K : ChainComplex (ModuleCat.{u} R) ℕ) (j : ℕ) (x : A ⟶ K.X j) (hx : x ≫ K.d j (j - 1) = 0) :
    (K.sc' (j + 1) j (j - 1)).liftCycles x hx ≫ (K.sc' (j + 1) j (j - 1)).homologyπ ≫
      (K.homologyIsoSc' (j + 1) j (j - 1) (ChainComplex.prev ℕ j) (down_nat_next j)).inv =
      homClass K j x hx := by
  rw [HomologicalComplex.π_homologyIsoSc'_inv, homClass, ← Category.assoc]
  congr 1
  rw [← cancel_mono (K.iCycles j), Category.assoc,
    HomologicalComplex.cyclesIsoSc'_inv_iCycles, HomologicalComplex.liftCycles_i]
  exact ShortComplex.liftCycles_i _ _ _

/-- The shift isomorphism on classes: the class of a cycle `Z` of `Tot(concBi a L)` goes to the
class of its component `(k, a)`. -/
@[reassoc]
theorem homClass_concShift {A : ModuleCat.{u} R} (a : ℕ) (L : ChainComplex (ModuleCat.{u} R) ℕ)
    (k : ℕ) (Z : A ⟶ (tot (concBi a L)).X (a + k))
    (hZ : Z ≫ (tot (concBi a L)).d (a + k) (a + k - 1) = 0)
    (hz : (Z ≫ concProjHom a L k (a + k)) ≫ L.d k (k - 1) = 0) :
    homClass _ (a + k) Z hZ ≫ (concShiftHomologyIso a L k).hom =
      homClass L k (Z ≫ concProjHom a L k (a + k)) hz := by
  simp only [concShiftHomologyIso, concShiftHomologyIso', Iso.trans_hom, Iso.symm_hom,
    asIso_hom]
  rw [reassoc_of% homClass_homologyIsoSc'_hom, ShortComplex.homologyπ_naturality_assoc]
  have e : ((tot (concBi a L)).sc' (a + k + 1) (a + k) (a + k - 1)).liftCycles Z hZ ≫
      ShortComplex.cyclesMap (concShiftSc a L k (a + k) rfl) =
      (L.sc' (k + 1) k (k - 1)).liftCycles (Z ≫ concProjHom a L k (a + k)) hz :=
    ShortComplex.liftCycles_comp_cyclesMap _ _ _ _
  rw [reassoc_of% e]
  exact sc'_liftCycles_homologyIsoSc'_inv L k _ hz

end ClassComputations

section Boxes

/-! ### External products of chains with a fixed simplex -/

variable (R : Type u) [CommRing R] (F : SSet.{u})

/-- `z ↦ z ⊠ t`: the linear map `C_k(F) ⟶ C_b(F_k × H)`, `s ↦ (s, t)`. -/
noncomputable def chainBox {H : SSet.{u}} (k : ℕ) {b : ℕ} (t : H _⦋b⦌) :
    (F.chainComplex (ModuleCat.of R R)).X k →ₗ[R]
      ((colSSet (F.obj (op ⦋k⦌)) H).chainComplex (ModuleCat.of R R)).X b :=
  (uchainBasis R F k).constr R fun s => uchain R (Z := colSSet (F.obj (op ⦋k⦌)) H) (s, t)

theorem chainBox_uchain {H : SSet.{u}} (k : ℕ) {b : ℕ} (t : H _⦋b⦌) (s : F _⦋k⦌) :
    chainBox R F k t (uchain R s) = uchain R (Z := colSSet (F.obj (op ⦋k⦌)) H) (s, t) := by
  rw [← uchainBasis_apply, chainBox, Module.Basis.constr_basis]

theorem chainBox_bdι (a k : ℕ) {b : ℕ} (t : (∂Δ[a] : SSet.{u}) _⦋b⦌)
    (z : (F.chainComplex (ModuleCat.of R R)).X k) :
    ((chainComplexMap (colBdι (F.obj (op ⦋k⦌)) a) (ModuleCat.of R R)).f b).hom
      (chainBox R F k t z) = chainBox R F k t.1 z := by
  have e : ((chainComplexMap (colBdι (F.obj (op ⦋k⦌)) a) (ModuleCat.of R R)).f b).hom ∘ₗ
      chainBox R F k t = chainBox R F k t.1 := by
    refine (uchainBasis R F k).ext fun s => ?_
    rw [LinearMap.comp_apply, uchainBasis_apply, chainBox_uchain, chainBox_uchain, uchain_map]
    rfl
  exact LinearMap.congr_fun e z

theorem chainBox_dh {H : SSet.{u}} (k : ℕ) {b : ℕ} (t : H _⦋b⦌)
    (z : (F.chainComplex (ModuleCat.of R R)).X (k + 1)) :
    ((((bicomplexFunctor R).obj (extProd F H)).d (k + 1) k).f b).hom (chainBox R F (k + 1) t z) =
      chainBox R F k t (((F.chainComplex (ModuleCat.of R R)).d (k + 1) k).hom z) := by
  let B := (bicomplexFunctor R).obj (extProd F H)
  let f₁ : (F.chainComplex (ModuleCat.of R R)).X (k + 1) →ₗ[R] ((B.X k).X b) :=
    ((B.d (k + 1) k).f b).hom ∘ₗ (chainBox R F (k + 1) t :
      (F.chainComplex (ModuleCat.of R R)).X (k + 1) →ₗ[R] ((B.X (k + 1)).X b))
  let f₂ : (F.chainComplex (ModuleCat.of R R)).X (k + 1) →ₗ[R] ((B.X k).X b) :=
    (chainBox R F k t : (F.chainComplex (ModuleCat.of R R)).X k →ₗ[R] ((B.X k).X b)) ∘ₗ
      ((F.chainComplex (ModuleCat.of R R)).d (k + 1) k).hom
  have e : f₁ = f₂ := by
    refine (uchainBasis R F (k + 1)).ext fun s => ?_
    change ((B.d (k + 1) k).f b).hom (chainBox R F (k + 1) t (uchainBasis R F (k + 1) s)) =
      chainBox R F k t (((F.chainComplex (ModuleCat.of R R)).d (k + 1) k).hom
        (uchainBasis R F (k + 1) s))
    rw [uchainBasis_apply, chainBox_uchain, uchain_d, map_sum]
    refine (bicomplex_dh_uchain (extProd F H) k b (s, t)).trans ?_
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, chainBox_uchain]
    rfl
  exact LinearMap.congr_fun e z

theorem chainBox_dv {H : SSet.{u}} (k : ℕ) {b : ℕ} (t : H _⦋b + 1⦌)
    (z : (F.chainComplex (ModuleCat.of R R)).X k) :
    (((colSSet (F.obj (op ⦋k⦌)) H).chainComplex (ModuleCat.of R R)).d (b + 1) b).hom
      (chainBox R F k t z) =
        ∑ i : Fin (b + 2), ((-1 : R) ^ (i : ℕ)) • chainBox R F k (H.δ i t) z := by
  have e : (((colSSet (F.obj (op ⦋k⦌)) H).chainComplex (ModuleCat.of R R)).d (b + 1) b).hom ∘ₗ
      chainBox R F k t = ∑ i : Fin (b + 2), ((-1 : R) ^ (i : ℕ)) • chainBox R F k (H.δ i t) := by
    refine (uchainBasis R F k).ext fun s => ?_
    rw [LinearMap.comp_apply, uchainBasis_apply, chainBox_uchain, uchain_d, LinearMap.sum_apply]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [LinearMap.smul_apply, chainBox_uchain]
    rfl
  rw [← LinearMap.comp_apply, e, LinearMap.sum_apply]
  rfl

theorem colPr_toNormalized_box (a k : ℕ) (z : (F.chainComplex (ModuleCat.of R R)).X k) :
    colPr R (F.obj (op ⦋k⦌)) (uchainBasis R F k) a a
      ((((colSSet (F.obj (op ⦋k⦌)) Δ[a]).toNormalizedChainComplex (ModuleCat.of R R)).f a).hom
        (chainBox R F k (topSimplex rfl) z)) = fun _ => z := by
  have e : colPr R (F.obj (op ⦋k⦌)) (uchainBasis R F k) a a ∘ₗ
      (((colSSet (F.obj (op ⦋k⦌)) Δ[a]).toNormalizedChainComplex (ModuleCat.of R R)).f a).hom ∘ₗ
        chainBox R F k (topSimplex rfl) = LinearMap.pi fun _ => LinearMap.id := by
    refine (uchainBasis R F k).ext fun s => ?_
    rw [LinearMap.comp_apply, LinearMap.comp_apply, uchainBasis_apply, chainBox_uchain,
      toNormalized_uchain, colPr_chain]
    funext w
    rw [ite_eq_left_of_eq_true _ _ (eq_true rfl), uchainBasis_apply]
    rfl
  exact LinearMap.congr_fun e z

end Boxes

section TotCycles

variable (R : Type u) [CommRing R] (F : SSet.{u})

/-- `z ↦ z ⊠ ι_a`, placed in the component `(k, a)` of `Tot_{a+k} R[F ⊠ Δ[a]]`. -/
noncomputable def upsilon (a k : ℕ) :
    (F.chainComplex (ModuleCat.of R R)).X k →ₗ[R]
      TotX ((bicomplexFunctor R).obj (extProd F Δ[a])) (a + k) :=
  LinearMap.single R (fun p : Anti (a + k) =>
      ((((bicomplexFunctor R).obj (extProd F Δ[a])).X p.1.1).X p.1.2 : Type u))
      ⟨(k, a), add_comm k a⟩ ∘ₗ
    (chainBox R F k (topSimplex rfl) : (F.chainComplex (ModuleCat.of R R)).X k →ₗ[R]
      ((((bicomplexFunctor R).obj (extProd F Δ[a])).X k).X a))

/-- `upsilon` as a morphism into `Tot_{a+k}`. -/
noncomputable abbrev upsilonHom (a k : ℕ) :
    (F.chainComplex (ModuleCat.of R R)).X k ⟶
      (tot ((bicomplexFunctor R).obj (extProd F Δ[a]))).X (a + k) :=
  ModuleCat.ofHom (upsilon R F a k)

theorem upsilon_apply_self (a k : ℕ) (z : (F.chainComplex (ModuleCat.of R R)).X k)
    (h : k + a = a + k) :
    upsilon R F a k z ⟨(k, a), h⟩ = chainBox R F k (topSimplex rfl) z :=
  Pi.single_eq_same (M := fun p : Anti (a + k) =>
    ((((bicomplexFunctor R).obj (extProd F Δ[a])).X p.1.1).X p.1.2 : Type u)) _ _

theorem upsilon_apply_ne (a k : ℕ) (z : (F.chainComplex (ModuleCat.of R R)).X k)
    (p : Anti (a + k)) (hp : ¬ (p.1.1 = k ∧ p.1.2 = a)) :
    upsilon R F a k z p = 0 :=
  Pi.single_eq_of_ne (M := fun p : Anti (a + k) =>
    ((((bicomplexFunctor R).obj (extProd F Δ[a])).X p.1.1).X p.1.2 : Type u))
    (fun e => hp ⟨congrArg (·.1.1) e, congrArg (·.1.2) e⟩) _

theorem concProj_biPr_upsilon (a k : ℕ) (z : (F.chainComplex (ModuleCat.of R R)).X k) :
    concProj a _ k (a + k) (totMapX (biPr R a F) (a + k) (upsilon R F a k z)) = z := by
  rw [concProj_apply_of_eq _ _ _ _ (add_comm k a), totMapX_apply]
  change colPr R _ (uchainBasis R F k) a a
    ((((colSSet (F.obj (op ⦋k⦌)) Δ[a]).toNormalizedChainComplex (ModuleCat.of R R)).f a).hom
      (upsilon R F a k z ⟨(k, a), add_comm k a⟩)) ⟨(), rfl⟩ = z
  rw [upsilon_apply_self, colPr_toNormalized_box]

end TotCycles

section TotCycles2

variable (R : Type u) [CommRing R] (F : SSet.{u})

theorem biBd_π_apply (a v b : ℕ)
    (x : (((bicomplexFunctor R).obj (extProd F (∂Δ[a] : SSet.{u}))).X v).X b) :
    (((cokernel.π (biBd R a F)).f v).f b).hom ((((biBd R a F).f v).f b).hom x) = 0 := by
  have := congrArg (fun φ => ((φ.f v).f b).hom x) (cokernel.condition (biBd R a F))
  simp only [HomologicalComplex.comp_f, ModuleCat.hom_comp, LinearMap.comp_apply,
    HomologicalComplex.zero_f, ModuleCat.hom_zero, LinearMap.zero_apply] at this
  exact this

theorem π_box_boundary (a v b : ℕ) (t : (Δ[a] : SSet.{u}) _⦋b⦌)
    (ht : t ∈ (∂Δ[a] : (Δ[a] : SSet.{u}).Subcomplex).obj (op ⦋b⦌))
    (z : (F.chainComplex (ModuleCat.of R R)).X v) :
    (((cokernel.π (biBd R a F)).f v).f b).hom (chainBox R F v t z) = 0 := by
  rw [← chainBox_bdι R F a v (⟨t, ht⟩ : (∂Δ[a] : SSet.{u}) _⦋b⦌) z]
  exact biBd_π_apply R F a v b _

/-- `π(d(z ⊠ ι_a)) = 0` in `Tot(coker)` for a cycle `z`. -/
theorem π_totD_upsilon (a k j : ℕ) (hj : a + k = j + 1)
    (z : (F.chainComplex (ModuleCat.of R R)).X k)
    (hz : ((F.chainComplex (ModuleCat.of R R)).d k (k - 1)).hom z = 0) :
    totMapX (cokernel.π (biBd R a F)) j
      (totD _ (a + k) j hj (upsilon R F a k z)) = 0 := by
  funext ⟨⟨v, b⟩, hp⟩
  rw [totMapX_apply, totD_apply, map_add, map_smul]
  have t1 : ((((bicomplexFunctor R).obj (extProd F Δ[a])).d (v + 1) v).f b).hom
      (upsilon R F a k z ⟨(v + 1, b), by simp only at hp ⊢; omega⟩) = 0 := by
    by_cases h : v + 1 = k ∧ b = a
    · obtain ⟨rfl, rfl⟩ := h
      rw [upsilon_apply_self, chainBox_dh]
      rw [show ((F.chainComplex (ModuleCat.of R R)).d (v + 1) v).hom z = 0 from hz, map_zero]
      rfl
    · rw [upsilon_apply_ne R F a k z _ h, map_zero]
  have t2 : (((cokernel.π (biBd R a F)).f v).f b).hom
      (((((bicomplexFunctor R).obj (extProd F Δ[a])).X v).d (b + 1) b).hom
        (upsilon R F a k z ⟨(v, b + 1), by simp only at hp ⊢; omega⟩)) = 0 := by
    by_cases h : v = k ∧ b + 1 = a
    · obtain ⟨rfl, rfl⟩ := h
      rw [upsilon_apply_self]
      change (((cokernel.π (biBd R (b + 1) F)).f v).f b).hom
        ((((colSSet (F.obj (op ⦋v⦌)) Δ[b + 1]).chainComplex (ModuleCat.of R R)).d (b + 1) b).hom
          (chainBox R F v (topSimplex rfl) z)) = 0
      rw [chainBox_dv]
      refine (map_sum (((cokernel.π (biBd R (b + 1) F)).f v).f b).hom _ _).trans
        (Finset.sum_eq_zero fun i _ => ?_)
      refine (map_smul _ _ _).trans ?_
      rw [π_box_boundary R F (b + 1) v b _ (by rw [boundary_obj_eq_univ b (b + 1)]; trivial),
        smul_zero]
    · rw [upsilon_apply_ne R F a k z _ h, map_zero, map_zero]
  rw [t1, map_zero, t2, smul_zero, add_zero]
  rfl

end TotCycles2

section ClassOfShuffle

variable (R : Type u) [CommRing R] (F : SSet.{u})

theorem upsilon_π_cycle (a k : ℕ) (x : ModuleCat.of R R ⟶ (F.chainComplex (ModuleCat.of R R)).X k)
    (hx : x ≫ (F.chainComplex (ModuleCat.of R R)).d k (k - 1) = 0) :
    (x ≫ upsilonHom R F a k ≫ (totMap (cokernel.π (biBd R a F))).f (a + k)) ≫
      (tot (cokernel (biBd R a F))).d (a + k) (a + k - 1) = 0 := by
  obtain h | ⟨j, hj⟩ : a + k = 0 ∨ ∃ j, a + k = j + 1 := by
    rcases Nat.eq_zero_or_pos (a + k) with h | h
    · exact Or.inl h
    · exact Or.inr ⟨a + k - 1, by omega⟩
  · rw [(tot (cokernel (biBd R a F))).shape (a + k) (a + k - 1) (by simp; omega), comp_zero]
  · have e : a + k - 1 = j := by omega
    rw [e]
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    change ((tot (cokernel (biBd R a F))).d (a + k) j).hom (totMapX (cokernel.π (biBd R a F))
      (a + k) (upsilon R F a k (x.hom 1))) = 0
    have hz : ((F.chainComplex (ModuleCat.of R R)).d k (k - 1)).hom (x.hom 1) = 0 := by
      have := congrArg (fun φ => φ.hom (1 : R)) hx
      exact this
    rw [tot_d_apply _ _ _ hj, ← totMapX_totD, π_totD_upsilon R F a k j hj _ hz]
    rfl

@[reassoc]
theorem homClass_relSimplexProdHomology_inv (a k : ℕ)
    (x : ModuleCat.of R R ⟶ (F.chainComplex (ModuleCat.of R R)).X k)
    (hx : x ≫ (F.chainComplex (ModuleCat.of R R)).d k (k - 1) = 0) :
    homClass _ k x hx ≫ (qisoHomologyIso _ (F.homotopyEquivNormalizedChainComplex
      (ModuleCat.of R R)).quasiIso_hom k).hom ≫ (relSimplexProdHomology R a F k).inv =
    homClass _ (a + k) _ (upsilon_π_cycle R F a k x hx) ≫
      (qisoHomologyIso _ (quasiIso_totToPair_τ₃ R a F) (a + k)).hom ≫
        (qisoHomologyIso _ (quasiIso_pairNormalize_τ₃ R a F) (a + k)).hom := by
  rw [← Category.assoc, Iso.comp_inv_eq]
  simp only [relSimplexProdHomology, relNormChainsHomologyIsoTot, Iso.trans_hom, Iso.symm_hom,
    Category.assoc, Iso.hom_inv_id_assoc]
  rw [qisoHomologyIso_hom _ (quasiIso_totMap_biPhi R a F), homClass_homologyMap_assoc]
  have e1 : (x ≫ upsilonHom R F a k ≫ (totMap (cokernel.π (biBd R a F))).f (a + k)) ≫
      (totMap (biPhi R a F)).f (a + k) =
      x ≫ upsilonHom R F a k ≫ (totMap (biPr R a F)).f (a + k) := by
    rw [Category.assoc, Category.assoc, ← HomologicalComplex.comp_f, ← totMap_comp, biPhi,
      cokernel.π_desc]
  have hZ : (x ≫ upsilonHom R F a k ≫ (totMap (biPr R a F)).f (a + k)) ≫
      (tot (concBi a (F.chainComplex (ModuleCat.of R R)))).d (a + k) (a + k - 1) = 0 :=
    e1 ▸ (by rw [Category.assoc, (totMap (biPhi R a F)).comm, ← Category.assoc,
      upsilon_π_cycle R F a k x hx, zero_comp])
  rw [homClass_congr _ _ e1 _]
  have e2 : (x ≫ upsilonHom R F a k ≫ (totMap (biPr R a F)).f (a + k)) ≫
      concProjHom a _ k (a + k) = x := by
    apply ModuleCat.hom_ext
    refine LinearMap.ext_ring ?_
    exact concProj_biPr_upsilon R F a k (x.hom 1)
  rw [homClass_concShift_assoc a _ k _ hZ (by rw [e2]; exact hx), homClass_congr _ _ e2]

end ClassOfShuffle

section ShuffleNormalization

/-! ### The `Δ`-first (shuffle) sign normalization

`relSimplexProdHomology` is built from the bisimplicial set `F ⊠ Δ[a]` with the outer index on
`F`, i.e. it identifies classes `[z ⊠ ι_a]`. The identification of the graded pieces of the base filtration uses the opposite
order `ι_a × z` (shuffle of the oriented top simplex with the fiber cycle). We normalize by the
sign `(-1)^(a k)`.
-/

variable (R : Type u) [CommRing R] (a : ℕ) (F : SSet.{u})

theorem neg_one_pow_mul_self' (n : ℕ) : ((-1 : ℤ) ^ n) * ((-1 : ℤ) ^ n) = 1 := by
  rw [← mul_pow, neg_one_mul, neg_neg, one_pow]

/-- `H_{a+k}(N_*(Δ[a] × F)/N_*(∂Δ[a] × F)) ≅ H_k(N_*(F))`, normalized by the sign `(-1)^(a k)`
(the `Δ`-first orientation convention). -/
noncomputable def relSimplexProdShuffleHomology (k : ℕ) :
    (relNormChains R a F).homology (a + k) ≅
      (F.normalizedChainComplex (ModuleCat.of R R)).homology k where
  hom := ((-1 : ℤ) ^ (a * k)) • (relSimplexProdHomology R a F k).hom
  inv := ((-1 : ℤ) ^ (a * k)) • (relSimplexProdHomology R a F k).inv
  hom_inv_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, neg_one_pow_mul_self',
      one_smul, Iso.hom_inv_id]
  inv_hom_id := by
    rw [Preadditive.zsmul_comp, Preadditive.comp_zsmul, smul_smul, neg_one_pow_mul_self',
      one_smul, Iso.inv_hom_id]

theorem relSimplexProdShuffleHomology_naturality {F F' : SSet.{u}} (g : F ⟶ F') (k : ℕ) :
    HomologicalComplex.homologyMap (relNormChainsMap R a g) (a + k) ≫
        (relSimplexProdShuffleHomology R a F' k).hom =
      (relSimplexProdShuffleHomology R a F k).hom ≫
        HomologicalComplex.homologyMap (normalizedChainComplexMap g (ModuleCat.of R R)) k := by
  simp only [relSimplexProdShuffleHomology]
  rw [Preadditive.comp_zsmul, Preadditive.zsmul_comp, relSimplexProdHomology_naturality]

end ShuffleNormalization

end StableAdams.ArithmeticFractureSquare.SimplicialFiltration
