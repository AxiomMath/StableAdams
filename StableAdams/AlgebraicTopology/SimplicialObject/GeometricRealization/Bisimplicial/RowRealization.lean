module

public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Bisimplicial.DoubleRealization
public import Mathlib.Order.CompletePartialOrder
public import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Latching.Basic
import StableAdams.Topology.CWComplex.Attachment.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.HomotopyExtensionProperty
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
import StableAdams.AlgebraicTopology.SimplicialObject.GeometricRealization.Skeleton.Stages
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Row realization of a bisimplicial set

For a bisimplicial set `K` and `W_p = L_b(K_{p,•})` (`rowSpace K = K ⋙ SSet.toTop`):

* `isCGWHSimplicial_row`: `W` is a simplicial CGWH space;
* `range_degenSub`: the latching subspace `L_n W ⊂ W_n` is the realization of the degenerate
  subcomplex `⋃_α im K(α) ⊂ K_n` (an actual simplicial monomorphism);
* **`isProper_row`**: `W` is proper (closed embedding from the latching identification, HEP from
  the realized-monomorphism HEP `StableAdams.GammaSpaceHomotopyTheory.HEP.hep`);
* **`qwHomeo K : Q W ≃ₜ T K`**: the ordinary realization of `W` is `T K` by the iterated coend,
  `[[σ, v], u] ↦ [σ, u, v]` (`qwHomeo_mk_simplex`), natural in `K` (`qwHomeo_natural`).
-/

noncomputable section

open CategoryTheory MonoidalCategory Opposite Simplicial Topology
open StableAdams.ArithmeticFractureSquare.CompactTest StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.Bisimplicial

universe u

namespace StableAdams.SimplicialSpaceRealization

variable (K : BisSet.{u})

/-- `W_p = L_b(K_{p,•})`. -/
abbrev rowSpace : SimplexCategoryᵒᵖ ⥤ TopCat.{u} := K ⋙ SSet.toTop

theorem isCGWHSimplicial_row : IsCGWHSimplicial (rowSpace K) where
  cg n := inferInstanceAs (UCompactlyGeneratedSpace.{u} |K.obj n|)
  wh n := by
    have : T2Space ((rowSpace K).obj n) := inferInstanceAs (T2Space |K.obj n|)
    exact StableAdams.ArithmeticFractureSquare.CWHEP.isWeakHausdorff_of_t2

/-- The degenerate subcomplex `⋃_α im K(α) ⊂ K_n`. -/
def degenSub (n : ℕ) : (K.obj (op (SimplexCategory.mk n))).Subcomplex :=
  ⨆ α : LatchIdx n, SSet.Subcomplex.range (K.map α.hom.op)

variable {K}

theorem mem_degenSub {n m : ℕ} (x : (K.obj (op ⦋n⦌)) _⦋m⦌) :
    x ∈ (degenSub K n).obj (op ⦋m⦌) ↔ ∃ α : LatchIdx n, ∃ y, (K.map α.hom.op).app _ y = x := by
  simp [degenSub]

variable (K)

theorem range_degenSub (n : ℕ) :
    Set.range (SSet.toTop.map (degenSub K n).ι) = degenUnion (rowSpace K) n := by
  ext z
  constructor
  · rintro ⟨w, rfl⟩
    obtain ⟨m, a, t, rfl⟩ := exists_simplex w
    rw [simplex_naturality]
    obtain ⟨α, y, hy⟩ := (mem_degenSub a.1).1 a.2
    refine Set.mem_iUnion.2 ⟨α, simplex y t, ?_⟩
    change SSet.toTop.map (K.map α.hom.op) (simplex y t) = _
    rw [simplex_naturality, hy]
    rfl
  · intro hz
    obtain ⟨α, w, rfl⟩ := Set.mem_iUnion.1 hz
    obtain ⟨m, y, t, rfl⟩ := exists_simplex w
    refine ⟨simplex (⟨(K.map α.hom.op).app _ y, (mem_degenSub _).2 ⟨α, y, rfl⟩⟩ :
      (degenSub K n).toSSet.obj (op ⦋m⦌)) t, ?_⟩
    refine (simplex_naturality _ _ _).trans ?_
    exact (simplex_naturality (K.map α.hom.op) y t).symm

theorem hasHEP_comp_homeo {A B X : Type u} [TopologicalSpace A] [TopologicalSpace B]
    [TopologicalSpace X] (e : A ≃ₜ B) (j : C(B, X)) (hj : StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} j) :
    StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} (j.comp ⟨e, e.continuous⟩) := by
  intro Z _ g H hH
  obtain ⟨G, hG0, hGj⟩ := hj Z g (H.comp ((⟨e.symm, e.symm.continuous⟩ : C(B, A)).prodMap
    (ContinuousMap.id unitInterval)))
    fun b => by
      have := hH (e.symm b)
      simpa using this
  exact ⟨G, hG0, fun a t => by simpa using hGj (e a) t⟩

theorem hasHEP_incl_congr {X : Type u} [TopologicalSpace X] {S T : Set X} (h : S = T)
    (hS : StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} (StableAdams.ArithmeticFractureSquare.NDR.incl S)) :
    StableAdams.ArithmeticFractureSquare.Telescope.HasHEP.{u} (StableAdams.ArithmeticFractureSquare.NDR.incl T) := by
  subst h; exact hS

/-- **`W = L_b(K_{•,•})` is a proper simplicial space.** -/
theorem isProper_row : IsProperSimplicialSpace (rowSpace K) := by
  intro n
  refine ⟨isClosedEmbedding_latchMap n (isCGWHSimplicial_row K), ?_⟩
  have h1 := hasHEP_range (SSet.toTop.map (degenSub K n).ι).hom
    (fun Z _ g H hH => StableAdams.GammaSpaceHomotopyTheory.HEP.hep (degenSub K n).ι g H hH)
  have h2 := hasHEP_incl_congr (range_degenSub K n) h1
  have h3 := hasHEP_comp_homeo (latchHomeo n (isCGWHSimplicial_row K)) _ h2
  have e : (latchMap (rowSpace K) n).hom = (StableAdams.ArithmeticFractureSquare.NDR.incl (degenUnion (rowSpace K) n)).comp
      ⟨latchHomeo n (isCGWHSimplicial_row K), (latchHomeo n (isCGWHSimplicial_row K)).continuous⟩ := by
    ext x; rfl
  rw [e]
  exact h3

/-! ### `Q W ≃ₜ T K` -/

/-- For fixed outer degree `n`: `σ ↦ (v ↦ (u ↦ [σ, u, v]))`. -/
def rowFamily (n : SimplexCategory) : SimpFamily (K.obj (op n)) (TopCat.of C(Δ.{u} n, T K)) where
  F m σ := ContinuousMap.curry
    ⟨fun vu : stdSimplex ℝ (Fin (m.len + 1)) × Δ.{u} n =>
        tmk K n m σ vu.2 ((SimplexCategory.toTopSet m).symm vu.1),
      (continuous_tmk n m σ).comp (continuous_snd.prodMk
        ((SimplexCategory.toTopSet m).symm.continuous.comp continuous_fst))⟩
  nat {m m'} θ σ := by
    ext v u
    exact (tmk_right θ σ u ((SimplexCategory.toTopSet m).symm v)).trans
      (congrArg (tmk K n m' σ u) (SimplexCategory.toTop_map_toTopSet_symm θ v))

/-- `(x, u) ↦ [x, u]` on `W_n × Δⁿ`. -/
def rowMap (n : SimplexCategory) : C((rowSpace K).obj (op n) × Δ.{u} n, T K) :=
  ContinuousMap.uncurry (realDesc (rowFamily K n)).hom

variable {K}

theorem rowMap_simplex {n : SimplexCategory} {m : ℕ} (σ : (K.obj (op n)) _⦋m⦌)
    (v : stdSimplex ℝ (Fin (m + 1))) (u : Δ.{u} n) :
    rowMap K n (simplex σ v, u) =
      tmk K n ⦋m⦌ σ u ((SimplexCategory.toTopSet ⦋m⦌).symm v) := by
  change (realDesc (rowFamily K n) (simplex σ v)) u = _
  rw [realDesc_simplex]
  rfl

variable (K)

/-- The forward map `Q W → T K`. -/
def qwFwd : C(Q (rowSpace K), T K) :=
  lift (rowMap K) fun {m n} α z t => by
    obtain ⟨k, σ, v, rfl⟩ := exists_simplex z
    change rowMap K m (SSet.toTop.map (K.map α.op) (simplex σ v), t) = _
    rw [simplex_naturality, rowMap_simplex, rowMap_simplex]
    exact tmk_left α σ t _

variable {K}

/-- The inverse on a generator: `(s, t) ↦ [[k, t], s]`. -/
def qwGen {p q : SimplexCategory} (k : (K.obj (op p)).obj (op q)) :
    C(Δ.{u} p × Δ.{u} q, Q (rowSpace K)) :=
  ⟨fun st => mk (Z := rowSpace K) p
      (simplex (n := q.len) k (SimplexCategory.toTopSet q st.2)) st.1,
    (continuous_mk (Z := rowSpace K) p).comp (((simplex (n := q.len) k).continuous.comp
      ((SimplexCategory.toTopSet q).continuous.comp continuous_snd)).prodMk continuous_fst)⟩

theorem qwGen_left {p p' q : SimplexCategory} (α : p ⟶ p') (k : (K.obj (op p')).obj (op q))
    (s : Δ.{u} p) (t : Δ.{u} q) :
    qwGen ((K.map α.op).app (op q) k) (s, t) = qwGen k (simplexMap α s, t) := by
  change mk (Z := rowSpace K) p (simplex (n := q.len) ((K.map α.op).app (op q) k)
      (SimplexCategory.toTopSet q t)) s =
    mk (Z := rowSpace K) p' (simplex (n := q.len) k (SimplexCategory.toTopSet q t)) (simplexMap α s)
  refine Eq.trans (congrArg (fun z => mk (Z := rowSpace K) p z s)
    (simplex_naturality (K.map α.op) (n := q.len) k (SimplexCategory.toTopSet q t)).symm) ?_
  exact mk_rel (Z := rowSpace K) α _ s

theorem qwGen_right {p q q' : SimplexCategory} (β : q ⟶ q') (k : (K.obj (op p)).obj (op q'))
    (s : Δ.{u} p) (t : Δ.{u} q) :
    qwGen ((K.obj (op p)).map β.op k) (s, t) = qwGen k (s, simplexMap β t) := by
  change mk (Z := rowSpace K) p (simplex (n := q.len) ((K.obj (op p)).map β.op k)
      (SimplexCategory.toTopSet q t)) s =
    mk (Z := rowSpace K) p (simplex (n := q'.len) k
      (SimplexCategory.toTopSet q' (simplexMap β t))) s
  exact (congrArg (fun z => mk (Z := rowSpace K) p z s)
    (simplex_map (K := K.obj (op p)) (m := q.len) (n := q'.len) β k
      (SimplexCategory.toTopSet q t))).trans
    (congrArg (fun w => mk (Z := rowSpace K) p (simplex (n := q'.len) k w) s)
      (SimplexCategory.toTopSet_map β t).symm)

variable (K)

/-- The inverse out of the ordinary bisimplicial coend. -/
def qwInvQ : C(Quot (BiRel K), Q (rowSpace K)) where
  toFun := Quot.lift (fun g : BiGen K => qwGen g.2.1 g.2.2) fun _ _ h => by
    cases h with
    | left α k s t => exact qwGen_left α k s t
    | right β k s t => exact qwGen_right β k s t
  continuous_toFun := by
    refine continuous_quot_lift _ ?_
    exact continuous_sigma fun pq => continuous_sigma fun k => (qwGen k).continuous

/-- The inverse `T K → Q W`. -/
def qwInv : C(T K, Q (rowSpace K)) :=
  (qwInvQ K).comp ⟨WithGeneratedByTopology.equiv, WithGeneratedByTopology.continuous_equiv⟩

/-- **The ordinary realization of `W = L_b(K_{•,•})` is `T K`.** -/
def qwHomeo : Q (rowSpace K) ≃ₜ T K where
  toFun := qwFwd K
  invFun := qwInv K
  left_inv y := by
    obtain ⟨n, z, u, rfl⟩ := mk_surjective y
    obtain ⟨m, σ, v, rfl⟩ := exists_simplex z
    change qwInv K (rowMap K n (simplex σ v, u)) = _
    rw [rowMap_simplex]
    exact congrArg (fun w => mk (Z := rowSpace K) n (simplex σ w) u)
      (Homeomorph.apply_symm_apply _ v)
  right_inv y := by
    obtain ⟨p, q, k, s, t, rfl⟩ := tmk_surjective y
    exact (rowMap_simplex (n := p) (m := q.len) k (SimplexCategory.toTopSet q t) s).trans
      (congrArg (tmk K p q k s) (Homeomorph.symm_apply_apply _ t))
  continuous_toFun := (qwFwd K).continuous
  continuous_invFun := (qwInv K).continuous

variable {K}

/-- **The formula `[[σ, v], u] ↦ [σ, u, v]`.** -/
theorem qwHomeo_mk_simplex {n : SimplexCategory} {m : ℕ} (σ : (K.obj (op n)) _⦋m⦌)
    (v : stdSimplex ℝ (Fin (m + 1))) (u : Δ.{u} n) :
    qwHomeo K (mk n (simplex σ v) u) =
      tmk K n ⦋m⦌ σ u ((SimplexCategory.toTopSet ⦋m⦌).symm v) :=
  rowMap_simplex σ v u

theorem qwHomeo_symm_tmk {p q : SimplexCategory} (k : (K.obj (op p)).obj (op q)) (s : Δ.{u} p)
    (t : Δ.{u} q) :
    (qwHomeo K).symm (tmk K p q k s t) =
      mk (Z := rowSpace K) p (simplex (n := q.len) k (SimplexCategory.toTopSet q t)) s := rfl

/-- **Naturality of `Q W ≃ₜ T K`** in maps of bisimplicial sets. -/
theorem qwHomeo_natural {K' : BisSet.{u}} (φ : K ⟶ K') (y : Q (rowSpace K)) :
    qwHomeo K' (map (Functor.whiskerRight φ SSet.toTop) y) = Tmap φ (qwHomeo K y) := by
  obtain ⟨n, z, u, rfl⟩ := mk_surjective y
  obtain ⟨m, σ, v, rfl⟩ := exists_simplex z
  change qwHomeo K' (mk (Z := rowSpace K') n (SSet.toTop.map (φ.app (op n)) (simplex σ v)) u) = _
  rw [simplex_naturality, qwHomeo_mk_simplex, qwHomeo_mk_simplex]
  rfl

variable (K)

end StableAdams.SimplicialSpaceRealization
