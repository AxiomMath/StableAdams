module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Desc
public import StableAdams.AlgebraicTopology.SimplicialObject.Bisimplicial.Diagonal
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.SimplexProductHomeomorph
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The diagonal identifies the double realization (`bisimplicial-double-realization-homeomorphism`)

For a bisimplicial set `K : Δᵒᵖ ⥤ sSet` (`StableAdams.GammaSpaceHomotopyTheory.Bisimplicial.BisSet`) in universe `u`:

* **`dK K : L_b(diag K) → T K`**, `[σ, t] ↦ [σ, t, t]` (`dK_simplex`), the map into the kified
  bisimplicial coend `T K` of `proper-simplicial-space-coend-model`;
* **`dHomeo K : L_b(diag K) ≃ₜ T K`**: it is a homeomorphism. The inverse sends
  `[k, s, t]` (`k ∈ K_{p,q}`) to the realization of the box map `k̃ : Δ[p] × Δ[q] → diag K` at
  the point of `|Δ[p] × Δ[q]|` corresponding to `(s, t)` under the finite ordinal product
  homeomorphism `ordProdHomeo`;
* **`dHomeo_natural`**: naturality in maps of bisimplicial sets, `T` acting on maps by `Tmap`.
-/

noncomputable section

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite Simplicial Topology
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

universe u

namespace StableAdams.SimplicialSpaceRealization

instance isGeneratedBy_Δ (n : SimplexCategory) : IsGeneratedBy tests.{u} (Δ.{u} n) :=
  inferInstanceAs (IsGeneratedBy tests.{u} (tests (CompHaus.of (Δ.{u} n))))

instance isGeneratedBy_ΔΔ (p q : SimplexCategory) : IsGeneratedBy tests.{u} (Δ.{u} p × Δ.{u} q) :=
  inferInstanceAs (IsGeneratedBy tests.{u} (tests (CompHaus.of (Δ.{u} p × Δ.{u} q))))

variable (K : BisSet.{u})

/-- The class `[k, s, t] ∈ T K`. -/
def tmk (p q : SimplexCategory) (k : (K.obj (op p)).obj (op q)) (s : Δ.{u} p) (t : Δ.{u} q) : T K :=
  WithGeneratedByTopology.equiv.symm (Quot.mk _ ⟨(p, q), k, s, t⟩)

variable {K}

theorem continuous_quotMk_bi (p q : SimplexCategory) (k : (K.obj (op p)).obj (op q)) :
    Continuous fun st : Δ.{u} p × Δ.{u} q => (Quot.mk (BiRel K) ⟨(p, q), k, st.1, st.2⟩) :=
  continuous_quot_mk.comp ((continuous_sigmaMk (σ := fun pq : SimplexCategory × SimplexCategory =>
    Σ _k : (K.obj (op pq.1)).obj (op pq.2), Δ.{u} pq.1 × Δ.{u} pq.2) (i := (p, q))).comp
    ((continuous_sigmaMk (σ := fun _ : (K.obj (op p)).obj (op q) => Δ.{u} p × Δ.{u} q)
      (i := k)).comp (continuous_fst.prodMk continuous_snd)))

theorem continuous_tmk (p q : SimplexCategory) (k : (K.obj (op p)).obj (op q)) :
    Continuous fun st : Δ.{u} p × Δ.{u} q => tmk K p q k st.1 st.2 :=
  (IsGeneratedBy.equiv_symm_comp_continuous_iff (X := tests.{u}) _).2 (continuous_quotMk_bi p q k)

theorem tmk_left {p p' q : SimplexCategory} (α : p ⟶ p') (k : (K.obj (op p')).obj (op q))
    (s : Δ.{u} p) (t : Δ.{u} q) :
    tmk K p q ((K.map α.op).app (op q) k) s t = tmk K p' q k (simplexMap α s) t :=
  congrArg _ (Quot.sound (BiRel.left α k s t))

theorem tmk_right {p q q' : SimplexCategory} (β : q ⟶ q') (k : (K.obj (op p)).obj (op q'))
    (s : Δ.{u} p) (t : Δ.{u} q) :
    tmk K p q ((K.obj (op p)).map β.op k) s t = tmk K p q' k s (simplexMap β t) :=
  congrArg _ (Quot.sound (BiRel.right β k s t))

theorem tmk_surjective (y : T K) : ∃ p q k s t, tmk K p q k s t = y := by
  obtain ⟨⟨⟨p, q⟩, k, s, t⟩, h⟩ := Quot.exists_rep (WithGeneratedByTopology.equiv y)
  exact ⟨p, q, k, s, t, by rw [tmk, h]; rfl⟩

/-! ### The diagonal map -/

/-- The diagonal simplex family `σ ↦ (t ↦ [σ, t, t])`. -/
def diagFamily (K : BisSet.{u}) : SimpFamily (diag.obj K) (TopCat.of (T K)) where
  F n σ := ⟨fun t => tmk K n n σ ((SimplexCategory.toTopSet n).symm t)
      ((SimplexCategory.toTopSet n).symm t),
    (continuous_tmk n n σ).comp ((SimplexCategory.toTopSet n).symm.continuous.prodMk
      (SimplexCategory.toTopSet n).symm.continuous)⟩
  nat {m n} θ σ := by
    ext t
    change tmk K m m ((K.obj (op m)).map θ.op ((K.map θ.op).app (op n) σ))
        ((SimplexCategory.toTopSet m).symm t) ((SimplexCategory.toTopSet m).symm t) =
      tmk K n n σ ((SimplexCategory.toTopSet n).symm (stdSimplex.map θ t))
        ((SimplexCategory.toTopSet n).symm (stdSimplex.map θ t))
    have h1 := tmk_right (K := K) θ ((K.map θ.op).app (op n) σ)
      ((SimplexCategory.toTopSet m).symm t : Δ.{u} m) ((SimplexCategory.toTopSet m).symm t)
    have h2 := tmk_left (K := K) θ σ ((SimplexCategory.toTopSet m).symm t : Δ.{u} m)
      (simplexMap θ ((SimplexCategory.toTopSet m).symm t))
    exact (h1.trans h2).trans (congrArg₂ (tmk K n n σ)
      (SimplexCategory.toTop_map_toTopSet_symm θ t) (SimplexCategory.toTop_map_toTopSet_symm θ t))

/-- **The diagonal map `d_K : L_b(diag K) → T K`.** -/
def dK (K : BisSet.{u}) : C(|diag.obj K|, T K) := (realDesc (diagFamily K)).hom

theorem dK_simplex {n : ℕ} (σ : (diag.obj K) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    dK K (simplex σ t) = tmk K ⦋n⦌ ⦋n⦌ σ ((SimplexCategory.toTopSet ⦋n⦌).symm t)
      ((SimplexCategory.toTopSet ⦋n⦌).symm t) :=
  realDesc_simplex (diagFamily K) σ t

/-! ### The inverse -/

/-- The box map `k̃ : Δ[p] × Δ[q] → diag K` of `k ∈ K_{p,q}`. -/
abbrev boxOf {p q : SimplexCategory} (k : (K.obj (op p)).obj (op q)) :
    box p q ⟶ diag.obj K :=
  boxMap (𝟙 (StableAdams.GammaSpaceHomotopyTheory.diagonal K)) (op p) (op q) k

theorem boxOf_app {p q : SimplexCategory} (k : (K.obj (op p)).obj (op q)) {n : SimplexCategory}
    (x : (box p q).obj (op n)) :
    (boxOf k).app (op n) x = (K.map (SSet.stdSimplex.objEquiv x.1).op).app (op n)
      ((K.obj (op p)).map (SSet.stdSimplex.objEquiv x.2).op k) := rfl

/-- The inverse on a generator: `(s, t) ↦ |k̃|(ordProd⁻¹ (s, t))`. -/
def invGen {p q : SimplexCategory} (k : (K.obj (op p)).obj (op q)) : C(Δ.{u} p × Δ.{u} q, |diag.obj K|) :=
  ⟨fun st => SSet.toTop.map (boxOf k) ((ordProdHomeo p.len q.len).symm st),
    (SSet.toTop.map (boxOf k)).hom.continuous.comp (ordProdHomeo p.len q.len).symm.continuous⟩

theorem ordProdHomeo_simplex_pair {p q n : ℕ} (x : (Δ[p] ⊗ Δ[q] : SSet.{u}) _⦋n⦌)
    (w : stdSimplex ℝ (Fin (n + 1))) :
    ordProdHomeo p q (simplex x w) =
      ((SimplexCategory.toTopSet ⦋p⦌).symm
          (stdSimplex.map (SSet.stdSimplex.objEquiv x.1).toOrderHom w),
        (SimplexCategory.toTopSet ⦋q⦌).symm
          (stdSimplex.map (SSet.stdSimplex.objEquiv x.2).toOrderHom w)) := by
  rw [ordProdHomeo_apply, simplex_naturality, simplex_naturality]
  change ((deltaHomeo p).symm (simplex x.1 w), (deltaHomeo q).symm (simplex x.2 w)) = _
  rw [simplex_stdSimplex, simplex_stdSimplex, deltaHomeo_symm_stdSimplexHomeo,
    deltaHomeo_symm_stdSimplexHomeo]

theorem ordProdHomeo_symm_natural {p p' q q' : ℕ} (α : SimplexCategory.mk p ⟶ SimplexCategory.mk p')
    (β : SimplexCategory.mk q ⟶ SimplexCategory.mk q') (s : Δ.{u} (SimplexCategory.mk p))
    (t : Δ.{u} (SimplexCategory.mk q)) :
    (ordProdHomeo p' q').symm (simplexMap α s, simplexMap β t) =
      SSet.toTop.map (SSet.stdSimplex.map α ⊗ₘ SSet.stdSimplex.map β) ((ordProdHomeo p q).symm (s, t)) := by
  apply (ordProdHomeo p' q').injective
  rw [Homeomorph.apply_symm_apply, ordProdHomeo_natural, Homeomorph.apply_symm_apply]

theorem restrict_left {p p' q : SimplexCategory} {n : SimplexCategoryᵒᵖ} (α : p ⟶ p')
    (a : n.unop ⟶ p) (b : n.unop ⟶ q) (k : (K.obj (op p')).obj (op q)) :
    (K.map a.op).app n ((K.obj (op p)).map b.op ((K.map α.op).app (op q) k)) =
      (K.map (a ≫ α).op).app n ((K.obj (op p')).map (b ≫ 𝟙 q).op k) := by
  rw [Category.comp_id]
  erw [← NatTrans.naturality_apply (K.map α.op) b.op k]
  rw [op_comp, K.map_comp]
  rfl

theorem boxOf_left {p p' q : SimplexCategory} (α : p ⟶ p') (k : (K.obj (op p')).obj (op q)) :
    boxOf ((K.map α.op).app (op q) k) =
      (SSet.stdSimplex.map α ⊗ₘ SSet.stdSimplex.map (𝟙 q)) ≫ boxOf k := by
  ext n x
  exact restrict_left α (SSet.stdSimplex.objEquiv x.1) (SSet.stdSimplex.objEquiv x.2) k

theorem boxOf_right {p q q' : SimplexCategory} (β : q ⟶ q') (k : (K.obj (op p)).obj (op q')) :
    boxOf ((K.obj (op p)).map β.op k) =
      (SSet.stdSimplex.map (𝟙 p) ⊗ₘ SSet.stdSimplex.map β) ≫ boxOf k := by
  ext n x
  change (K.map (SSet.stdSimplex.objEquiv x.1).op).app n
      ((K.obj (op p)).map (SSet.stdSimplex.objEquiv x.2).op ((K.obj (op p)).map β.op k)) =
    (K.map (SSet.stdSimplex.objEquiv x.1 ≫ 𝟙 p).op).app n
      ((K.obj (op p)).map (SSet.stdSimplex.objEquiv x.2 ≫ β).op k)
  rw [Category.comp_id, op_comp, Functor.map_comp]
  rfl

theorem invGen_left {p p' q : SimplexCategory} (α : p ⟶ p') (k : (K.obj (op p')).obj (op q))
    (s : Δ.{u} p) (t : Δ.{u} q) :
    invGen ((K.map α.op).app (op q) k) (s, t) = invGen k (simplexMap α s, t) := by
  change SSet.toTop.map _ _ = SSet.toTop.map (boxOf k) ((ordProdHomeo p'.len q.len).symm _)
  have ht : simplexMap (𝟙 q) t = t := by
    change SimplexCategory.toTop.map (𝟙 q) t = t
    rw [CategoryTheory.Functor.map_id]; rfl
  conv_rhs => rw [← ht]
  rw [ordProdHomeo_symm_natural (p := p.len) (p' := p'.len) (q := q.len) (q' := q.len) α (𝟙 q),
    boxOf_left, Functor.map_comp]
  rfl

theorem invGen_right {p q q' : SimplexCategory} (β : q ⟶ q') (k : (K.obj (op p)).obj (op q'))
    (s : Δ.{u} p) (t : Δ.{u} q) :
    invGen ((K.obj (op p)).map β.op k) (s, t) = invGen k (s, simplexMap β t) := by
  change SSet.toTop.map _ _ = SSet.toTop.map (boxOf k) ((ordProdHomeo p.len q'.len).symm _)
  have hs : simplexMap (𝟙 p) s = s := by
    change SimplexCategory.toTop.map (𝟙 p) s = s
    rw [CategoryTheory.Functor.map_id]; rfl
  conv_rhs => rw [← hs]
  rw [ordProdHomeo_symm_natural (p := p.len) (p' := p.len) (q := q.len) (q' := q'.len) (𝟙 p) β,
    boxOf_right, Functor.map_comp]
  rfl

variable (K) in
/-- The inverse out of the ordinary coend. -/
def invQ : C(Quot (BiRel K), |diag.obj K|) where
  toFun := Quot.lift (fun g : BiGen K => invGen g.2.1 g.2.2) fun _ _ h => by
    cases h with
    | left α k s t => exact invGen_left α k s t
    | right β k s t => exact invGen_right β k s t
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact continuous_sigma fun pq => continuous_sigma fun k => (invGen k).continuous

variable (K) in
/-- **The inverse `T K → L_b(diag K)`.** -/
def invT : C(T K, |diag.obj K|) :=
  (invQ K).comp ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩

theorem invT_tmk {p q : SimplexCategory} (k : (K.obj (op p)).obj (op q)) (s : Δ.{u} p) (t : Δ.{u} q) :
    invT K (tmk K p q k s t) = SSet.toTop.map (boxOf k) ((ordProdHomeo p.len q.len).symm (s, t)) :=
  rfl

theorem invT_dK (x : |diag.obj K|) : invT K (dK K x) = x := by
  obtain ⟨n, σ, t, rfl⟩ := exists_simplex x
  rw [dK_simplex]
  have h : (ordProdHomeo n n).symm ((SimplexCategory.toTopSet ⦋n⦌).symm t,
      (SimplexCategory.toTopSet ⦋n⦌).symm t) = simplex (idSimplex (op ⦋n⦌)) t := by
    rw [Homeomorph.symm_apply_eq, ordProdHomeo_simplex_pair]
    simp [idSimplex]
  change SSet.toTop.map (boxOf σ) ((ordProdHomeo n n).symm
    ((SimplexCategory.toTopSet ⦋n⦌).symm t, (SimplexCategory.toTopSet ⦋n⦌).symm t)) = _
  have e : (boxOf σ).app (op ⦋n⦌) (idSimplex (op ⦋n⦌)) = σ := by
    change (K.map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌))).op).app _
      ((K.obj (op ⦋n⦌)).map (SSet.stdSimplex.objEquiv.{u} (SSet.stdSimplex.objEquiv.{u}.symm (𝟙 ⦋n⦌))).op σ) = σ
    simp
    rfl
  rw [h, simplex_naturality, e]

theorem dK_invT (y : T K) : dK K (invT K y) = y := by
  obtain ⟨p, q, k, s, t, rfl⟩ := tmk_surjective y
  rw [invT_tmk]
  obtain ⟨n, x, w, hz⟩ := exists_simplex ((ordProdHomeo p.len q.len).symm (s, t))
  have hst := congrArg (ordProdHomeo p.len q.len) hz
  rw [Homeomorph.apply_symm_apply, ordProdHomeo_simplex_pair] at hst
  rw [← hz, simplex_naturality, dK_simplex]
  obtain ⟨rfl, rfl⟩ := Prod.ext_iff.1 hst.symm
  change tmk K ⦋n⦌ ⦋n⦌ ((K.map (SSet.stdSimplex.objEquiv x.1).op).app (op ⦋n⦌)
    ((K.obj (op p)).map (SSet.stdSimplex.objEquiv x.2).op k))
    ((SimplexCategory.toTopSet ⦋n⦌).symm w) ((SimplexCategory.toTopSet ⦋n⦌).symm w) = _
  have h1 := tmk_left (K := K) (p := ⦋n⦌) (p' := p) (q := ⦋n⦌) (SSet.stdSimplex.objEquiv x.1)
    ((K.obj (op p)).map (SSet.stdSimplex.objEquiv x.2).op k)
    ((SimplexCategory.toTopSet ⦋n⦌).symm w) ((SimplexCategory.toTopSet ⦋n⦌).symm w)
  have h2 := tmk_right (K := K) (p := p) (q := ⦋n⦌) (q' := q) (SSet.stdSimplex.objEquiv x.2) k
    (simplexMap (SSet.stdSimplex.objEquiv x.1) ((SimplexCategory.toTopSet ⦋n⦌).symm w))
    ((SimplexCategory.toTopSet ⦋n⦌).symm w)
  exact (h1.trans h2).trans (congrArg₂ (tmk K p q k)
    (SimplexCategory.toTop_map_toTopSet_symm _ w) (SimplexCategory.toTop_map_toTopSet_symm _ w))

variable (K) in
/-- **`d_K : L_b(diag K) ≃ₜ T K`**, `[σ, t] ↦ [σ, t, t]`. -/
def dHomeo : |diag.obj K| ≃ₜ T K where
  toFun := dK K
  invFun := invT K
  left_inv := invT_dK
  right_inv := dK_invT
  continuous_toFun := (dK K).continuous
  continuous_invFun := (invT K).continuous

theorem dHomeo_simplex {n : ℕ} (σ : (diag.obj K) _⦋n⦌) (t : stdSimplex ℝ (Fin (n + 1))) :
    dHomeo K (simplex σ t) = tmk K ⦋n⦌ ⦋n⦌ σ ((SimplexCategory.toTopSet ⦋n⦌).symm t)
      ((SimplexCategory.toTopSet ⦋n⦌).symm t) := dK_simplex σ t

/-! ### Naturality -/

variable {K' : BisSet.{u}}

/-- `φ` on the ordinary bisimplicial coend. -/
def quotBiMap (φ : K ⟶ K') : C(Quot (BiRel K), Quot (BiRel K')) where
  toFun := Quot.lift (fun g : BiGen K => Quot.mk (BiRel K')
      ⟨g.1, (φ.app (op g.1.1)).app (op g.1.2) g.2.1, g.2.2⟩) fun _ _ h => by
    cases h with
    | left α k s t =>
      refine Eq.trans ?_ (Quot.sound (BiRel.left α ((φ.app _).app _ k) s t))
      congr 3
      exact bis_naturality_apply φ α.op _ k
    | right β k s t =>
      refine Eq.trans ?_ (Quot.sound (BiRel.right β ((φ.app _).app _ k) s t))
      congr 3
      exact NatTrans.naturality_apply (φ.app _) β.op k
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact continuous_sigma fun pq => continuous_sigma fun k =>
      (continuous_quotMk_bi (K := K') pq.1 pq.2 ((φ.app (op pq.1)).app (op pq.2) k) : _)

/-- **Functoriality of `T`.** -/
def Tmap (φ : K ⟶ K') : C(T K, T K') := kifyMap.{u} (quotBiMap φ)

theorem Tmap_tmk (φ : K ⟶ K') {p q : SimplexCategory} (k : (K.obj (op p)).obj (op q))
    (s : Δ.{u} p) (t : Δ.{u} q) :
    Tmap φ (tmk K p q k s t) = tmk K' p q ((φ.app (op p)).app (op q) k) s t := rfl

/-- **Naturality of `d`.** -/
theorem dHomeo_natural (φ : K ⟶ K') (x : |diag.obj K|) :
    dHomeo K' (SSet.toTop.map (diag.map φ) x) = Tmap φ (dHomeo K x) := by
  obtain ⟨n, σ, t, rfl⟩ := exists_simplex x
  rw [simplex_naturality, dHomeo_simplex, dHomeo_simplex]
  rfl

end StableAdams.SimplicialSpaceRealization
