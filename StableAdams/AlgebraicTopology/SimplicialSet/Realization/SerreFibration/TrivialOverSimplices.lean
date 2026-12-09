module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
public import StableAdams.Topology.Homotopy.SerreFibration.Basic
import Mathlib.CategoryTheory.Monoidal.Mon
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CellNormalForm
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.TrivializedCell
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Pullback
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realizations of maps trivial over simplices are Serre fibrations

Let `p : E ⟶ B` be a map of simplicial sets whose pullback along every simplex `τ : Δ[n] ⟶ B` is
isomorphic over `Δ[n]` to a product `F ⊗ Δ[n]` (`TrivialOverSimplices p`; e.g. a minimal
fibration). Then `|p|` is a Serre fibration (`isSerre_of_trivialOverSimplices`).

* `serreOver_cell`: if `A' ⊆ A` are subcomplexes of `B` and `A` is obtained from `A'` by adding a
  single nondegenerate simplex `τ` (with all its other nondegenerate simplices in `A'`), then
  `|p|` is Serre over `|A|` as soon as it is Serre over `|A'|` (the topological gluing step
  `QuillenCell.CellHyp.isSerre`, with the trivialization transported through the realized
  pullback `QuillenPullback`).
* `serreOver_of_finite`: induction on the number of nondegenerate simplices of a finite
  subcomplex, removing a maximal one.
* compact lifting problems factor through finite subcomplexes (`compact_factor`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Topology
  Opposite
open scoped unitInterval

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

namespace QuillenFinite

open StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.CompactFactor StableAdams.GammaSpaceHomotopyTheory.CellForm StableAdams.GammaSpaceHomotopyTheory.ClosedMono
  StableAdams.GammaSpaceHomotopyTheory.ChainCoupling StableAdams.GammaSpaceHomotopyTheory.ProdSimplex QuillenCell QuillenPullback SSet

/-- The pullback along every simplex is a product over the simplex. -/
def TrivialOverSimplices {E B : SSet.{u}} (p : E ⟶ B) : Prop :=
  ∀ (n : ℕ) (τ : Δ[n] ⟶ B), ∃ (F : SSet.{u}) (e : pullback p τ ≅ F ⊗ Δ[n]),
    e.hom ≫ CartesianMonoidalCategory.snd _ _ = pullback.snd p τ

variable {K : SSet.{u}}

/-! ### Combinatorial lemmas -/

/-- Every point of a characteristic map lies on the face spanned by its support. -/
lemma simplex_eq_face {n : ℕ} (s : K _⦋n⦌) (z : stdSimplex ℝ (Fin (n + 1))) :
    simplex s z =
      simplex (K.map (SimplexCategory.mkHom (gEnum z).toOrderHom).op s) (gWeights z) := by
  rw [simplex_map]
  congr 1
  exact (map_gEnum_gWeights z).symm

lemma gDim_lt {n : ℕ} (z : stdSimplex ℝ (Fin (n + 1))) (hz : ∃ i, z i = 0) : gDim z < n := by
  obtain ⟨i, hi⟩ := hz
  have h1 := card_gSupp z
  have h2 : (gSupp z).card < (Finset.univ : Finset (Fin (n + 1))).card :=
    Finset.card_lt_card (Finset.filter_ssubset.2 ⟨i, Finset.mem_univ _, by simp [hi]⟩)
  simp only [Finset.card_univ, Fintype.card_fin] at h2
  omega

lemma eq_of_N_mk_eq {k n : ℕ} {x : K _⦋k⦌} {y : K _⦋n⦌} (hx : x ∈ K.nonDegenerate k)
    (hy : y ∈ K.nonDegenerate n) (h : N.mk x hx = N.mk y hy) : k = n ∧ HEq x y := by
  have h' : S.mk x = S.mk y := congrArg N.toS h
  have hk := S.dim_eq_of_mk_eq h'
  subst hk
  exact ⟨rfl, heq_of_eq ((S.ext_iff x y).1 h')⟩

/-- Simplices of `A` of dimension below that of `τ` lie in `A'`, if every other nondegenerate
simplex of `A` does. -/
lemma mem_of_dim_lt {A A' : K.Subcomplex} (τN : K.N)
    (hcells : ∀ c : K.N, c.simplex ∈ A.obj _ → c ≠ τN → c.simplex ∈ A'.obj _) {k : ℕ}
    (x : K _⦋k⦌) (hx : x ∈ A.obj _) (hk : k < τN.dim) : x ∈ A'.obj _ := by
  let c := (S.mk x).toN
  have hsub : c.subcomplex = Subcomplex.ofSimplex x := S.subcomplex_toN (S.mk x)
  have hcA : c.simplex ∈ A.obj _ := by
    have : c.subcomplex ≤ A := by rw [hsub]; exact (Subcomplex.ofSimplex_le_iff _ _).2 hx
    exact (Subcomplex.ofSimplex_le_iff _ _).1 this
  have hne : c ≠ τN := by
    intro h
    have := S.dim_toN_le (S.mk x)
    rw [show (S.mk x).toN = τN from h] at this
    change τN.dim ≤ k at this
    omega
  have h3 : c.subcomplex ≤ A' := (Subcomplex.ofSimplex_le_iff _ _).2 (hcells c hcA hne)
  rw [hsub] at h3
  exact (Subcomplex.ofSimplex_le_iff _ _).1 h3

lemma mem_range_of_mem {A' : K.Subcomplex} {k : ℕ} (x : K _⦋k⦌) (hx : x ∈ A'.obj _)
    (w : stdSimplex ℝ (Fin (k + 1))) : simplex x w ∈ Set.range (SSet.toTop.map A'.ι) :=
  ⟨_, (simplex_eq_ι (A := A') (Subtype.mk x hx) w).symm⟩

/-! ### The product comparison for `F ⊗ Δ[n]` -/

/-- The identity into the kification. -/
def toK {Y : Type u} [TopologicalSpace Y] (v : Y) : KSpace Y := v

lemma coord_symm {F M : SSet.{u}} (v : |F| × |M|) :
    coord F M ((cgwhProductHomeo F M).symm (toK v)) = v := by
  have := cgwhProductHomeo_apply F M ((cgwhProductHomeo F M).symm (toK v))
  rw [Homeomorph.apply_symm_apply] at this
  exact this.symm

lemma symm_coord {F M : SSet.{u}} (w : |F ⊗ M|) :
    (cgwhProductHomeo F M).symm (toK (coord F M w)) = w := by
  rw [Homeomorph.symm_apply_eq]
  exact (cgwhProductHomeo_apply F M w).symm

/-! ### The gluing step -/

/-- **Adding one nondegenerate simplex.** -/
theorem serreOver_cell {E B : SSet.{u}} (p : E ⟶ B) (htriv : TrivialOverSimplices p)
    {A A' : B.Subcomplex} {n : ℕ} (τ : B _⦋n⦌) (hτ : τ ∈ B.nonDegenerate n)
    (hτA : τ ∈ A.obj _) (hτA' : τ ∉ A'.obj _)
    (hcells : ∀ c : B.N, c.simplex ∈ A.obj _ → c ≠ N.mk τ hτ → c.simplex ∈ A'.obj _)
    (hA' : SerreOver (SSet.toTop.map p).hom (Set.range (SSet.toTop.map A'.ι))) :
    SerreOver (SSet.toTop.map p).hom (Set.range (SSet.toTop.map A.ι)) := by
  set q := (SSet.toTop.map p).hom with hq
  set Y := Set.range (SSet.toTop.map A.ι) with hY
  obtain ⟨F, e, he⟩ := htriv n (yonedaEquiv.symm τ)
  let fstP : F ⊗ Δ[n] ⟶ E := e.inv ≫ pullback.fst p _
  have w₂ : e.inv ≫ pullback.snd p (yonedaEquiv.symm τ) = CartesianMonoidalCategory.snd F Δ[n] := by
    rw [← he, Iso.inv_hom_id_assoc]
  have sq : IsPullback fstP (CartesianMonoidalCategory.snd F Δ[n]) p (yonedaEquiv.symm τ) :=
    IsPullback.of_iso_pullback ⟨by
      simp only [fstP, Category.assoc, pullback.condition]
      rw [← Category.assoc, w₂]⟩ e.symm rfl w₂
  let sh := stdSimplexHomeo.{u} n
  let cg := cgwhProductHomeo F Δ[n]
  have hτsh : ∀ z, SSet.toTop.map (yonedaEquiv.symm τ) (sh z) = simplex τ z := fun z =>
    (simplex_eq_map τ z).symm
  have hsnd : ∀ v : |F| × |(Δ[n] : SSet.{u})|,
      SSet.toTop.map (CartesianMonoidalCategory.snd F Δ[n]) (cg.symm (toK v)) = v.2 := fun v =>
    congrArg Prod.snd (coord_symm v)
  let Ψ₀ : |F| × Δs n → |E| := fun fz => SSet.toTop.map fstP (cg.symm (toK (fz.1, sh fz.2)))
  have hΨ₀ : ∀ fz : |F| × Δs n, q (Ψ₀ fz) = simplex τ fz.2 := by
    intro fz
    change (SSet.toTop.map fstP ≫ SSet.toTop.map p) _ = _
    rw [← Functor.map_comp, sq.w, Functor.map_comp, ConcreteCategory.comp_apply, hsnd]
    exact hτsh _
  have hχY : ∀ z, simplex τ z ∈ Y := fun z =>
    ⟨_, (simplex_eq_ι (A := A) (Subtype.mk τ hτA) z).symm⟩
  let χ : C(Δs n, Y) := ⟨fun z => ⟨simplex τ z, hχY z⟩, (simplex τ).continuous.subtype_mk _⟩
  let AY : Set Y := Subtype.val ⁻¹' Set.range (SSet.toTop.map A'.ι)
  have hbd : ∀ z : Δs n, IsBd z → χ z ∈ AY := by
    intro z hz
    change simplex τ z ∈ Set.range (SSet.toTop.map A'.ι)
    rw [simplex_eq_face]
    exact mem_range_of_mem _ (mem_of_dim_lt (N.mk τ hτ) hcells _
      (A.map (SimplexCategory.mkHom (gEnum z).toOrderHom).op hτA) (gDim_lt z hz)) _
  have hint : ∀ z : Δs n, (∀ i, 0 < (z : Fin (n + 1) → ℝ) i) → χ z ∉ AY := by
    rintro z hz ⟨a', ha'⟩
    obtain ⟨k, y, w, hw, rfl⟩ := exists_canon_point a'
    rw [← simplex_eq_ι] at ha'
    have hy : y.1.1 ∈ B.nonDegenerate k := (Subcomplex.mem_nonDegenerate_iff A' y.1).1 y.2
    obtain ⟨rfl, hyτ, -⟩ := canon_unique ⟨y.1.1, hy⟩ ⟨τ, hτ⟩ w z hw hz ha'
    have : y.1.1 = τ := congrArg Subtype.val (eq_of_heq hyτ)
    exact hτA' (this ▸ y.1.2)
  have hcont : ∀ (T : Type) [TopologicalSpace T] [CompactSpace T] [T2Space T] (c : C(T, |F|))
      (b : C(T, Δs n)), Continuous fun t => Ψ₀ (c t, b t) := by
    intro T _ _ _ c b
    have hk := continuous_toKSpace_of_compact (T := ULift.{u} T)
      ⟨fun t => (c t.down, sh (b t.down)), by fun_prop⟩
    exact (SSet.toTop.map fstP).hom.continuous.comp
      (cg.symm.continuous.comp (hk.comp continuous_uliftUp))
  have hcov : ∀ b, b ∈ AY ∨ b ∈ Set.range χ := by
      rintro ⟨y, a, rfl⟩
      obtain ⟨k, s, t, rfl⟩ := exists_simplex a
      obtain ⟨k', c, w, hw, hcw⟩ := exists_canon_point (SSet.toTop.map A.ι (simplex s t))
      have hcA : c.1 ∈ A.obj _ := by
        have h1 := cellN_mem_ofSimplex s.1 t
        rw [simplex_eq_ι, ← hcw, cellN_eq c w hw] at h1
        exact (Subcomplex.ofSimplex_le_iff _ _).2 s.2 _ h1
      by_cases hc : N.mk c.1 c.2 = N.mk τ hτ
      · obtain ⟨rfl, hcτ⟩ := eq_of_N_mk_eq _ _ hc
        cases eq_of_heq hcτ
        exact Or.inr ⟨w, Subtype.ext hcw⟩
      · have hcA' : c.1 ∈ A'.obj (op ⦋k'⦌) := hcells (N.mk c.1 c.2) hcA hc
        left
        change SSet.toTop.map A.ι (simplex s t) ∈ Set.range (SSet.toTop.map A'.ι)
        rw [← hcw]
        exact mem_range_of_mem _ hcA' w
  let H : CellHyp (restrictBase q Y) AY n |F| :=
    { χ := χ
      Ψ := fun fz => ⟨Ψ₀ fz, by rw [Set.mem_preimage, hΨ₀]; exact hχY _⟩
      cont := fun T _ _ _ c b => (hcont T c b).subtype_mk _
      isClosed := (isClosedEmbedding_toTop_map A'.ι).isClosed_range.preimage
        continuous_subtype_val
      cov := hcov
      bd := hbd
      int := hint
      inj := by
        intro z z' hz h
        rcases isBd_or_pos z' with hb | hz'
        · exact absurd (h ▸ hbd z' hb) (hint z hz)
        · obtain ⟨-, -, hw⟩ := canon_unique ⟨τ, hτ⟩ ⟨τ, hτ⟩ z z' hz hz'
            (congrArg Subtype.val h)
          exact eq_of_heq hw
      hover := fun fz z => Subtype.ext (hΨ₀ (fz, z))
      Ψinj := by
        intro f f' z h
        have h1 : SSet.toTop.map fstP (cg.symm (toK (f, sh z))) =
            SSet.toTop.map fstP (cg.symm (toK (f', sh z))) := congrArg Subtype.val h
        have h2 := eq_of_isPullback sq h1 (by rw [hsnd, hsnd])
        have := cg.symm.injective h2
        exact congrArg (fun v : |F| × |(Δ[n] : SSet.{u})| => v.1) this
      lift := by
        intro T _ _ _ a b hab
        obtain ⟨c', hc'1, hc'2⟩ := exists_lift_of_isPullback sq
          ⟨fun t => (a t).1, by fun_prop⟩ ⟨fun t => sh (b t), by fun_prop⟩ fun t => by
            have := congrArg Subtype.val (hab t)
            change q (a t).1 = simplex τ (b t) at this
            change q (a t).1 = SSet.toTop.map (yonedaEquiv.symm τ) (sh (b t))
            rw [this, hτsh]
        refine ⟨⟨fun t => SSet.toTop.map (CartesianMonoidalCategory.fst F Δ[n]) (c' t),
          by fun_prop⟩, fun t => Subtype.ext ?_⟩
        change SSet.toTop.map fstP (cg.symm (toK (_, sh (b t)))) = (a t).1
        have e2 : sh (b t) = SSet.toTop.map (CartesianMonoidalCategory.snd F Δ[n]) (c' t) :=
          (hc'2 t).symm
        rw [e2]
        change SSet.toTop.map fstP (cg.symm (toK (coord F Δ[n] (c' t)))) = _
        rw [symm_coord]
        exact hc'1 t }
  exact IsSerre.serreOver_of_restrictBase (H.isSerre (hA'.restrictBase Y))

/-! ### Induction on finite subcomplexes -/

/-- The nondegenerate simplices of `K` lying in a subcomplex `A`. -/
def cellsIn (A : K.Subcomplex) : Set K.N := {c | c.simplex ∈ A.obj _}

lemma range_eq_empty_of_cellsIn {A : K.Subcomplex} (h : cellsIn A = ∅) :
    Set.range (SSet.toTop.map A.ι) = ∅ := by
  rw [Set.range_eq_empty_iff]
  refine ⟨fun a => ?_⟩
  obtain ⟨k, y, w, -, -⟩ := exists_canon_point a
  have hy : y.1.1 ∈ K.nonDegenerate k := (Subcomplex.mem_nonDegenerate_iff A y.1).1 y.2
  have : N.mk y.1.1 hy ∈ cellsIn A := y.1.2
  rw [h] at this
  exact this

/-- **Finite induction**: `|p|` is Serre over the realization of every finite subcomplex. -/
theorem serreOver_of_finite {E B : SSet.{u}} (p : E ⟶ B) (htriv : TrivialOverSimplices p) :
    ∀ (M : ℕ) (A : B.Subcomplex), (cellsIn A).Finite → (cellsIn A).ncard = M →
      SerreOver (SSet.toTop.map p).hom (Set.range (SSet.toTop.map A.ι)) := by
  intro M
  induction M using Nat.strong_induction_on with
  | _ M ih =>
  intro A hfin hM
  rcases (cellsIn A).eq_empty_or_nonempty with he | hne
  · intro m g H hH _
    have := hH ⟨(fun _ => 0, 0), rfl⟩
    rw [range_eq_empty_of_cellsIn he] at this
    exact absurd this (Set.notMem_empty _)
  · obtain ⟨τN, hmax⟩ := hfin.exists_maximal hne
    obtain ⟨n, ⟨τ, hτ⟩, rfl⟩ := SSet.N.mk_surjective τN
    let A' : B.Subcomplex := ⨆ c : {c : B.N // c ∈ cellsIn A ∧ c ≠ N.mk τ hτ},
      Subcomplex.ofSimplex c.1.simplex
    have hmemA' : ∀ {k : ℕ} (x : B _⦋k⦌), x ∈ A'.obj _ ↔
        ∃ c : {c : B.N // c ∈ cellsIn A ∧ c ≠ N.mk τ hτ},
          x ∈ (Subcomplex.ofSimplex c.1.simplex).obj _ := by
      intro k x
      simp only [A', Subfunctor.iSup_obj, Set.mem_iUnion]
    have hτA : τ ∈ A.obj _ := hmax.1
    have hτA' : τ ∉ A'.obj _ := by
      intro h
      obtain ⟨⟨c, hcA, hcne⟩, hc⟩ := (hmemA' τ).1 h
      have hle : N.mk τ hτ ≤ c := by
        rw [N.le_iff]
        exact (Subcomplex.ofSimplex_le_iff _ _).2 hc
      exact hcne (le_antisymm (hmax.2 hcA hle) hle)
    have hcells : ∀ c : B.N, c.simplex ∈ A.obj _ → c ≠ N.mk τ hτ → c.simplex ∈ A'.obj _ :=
      fun c hcA hne => (hmemA' _).2 ⟨⟨c, hcA, hne⟩, Subcomplex.mem_ofSimplex_obj _⟩
    have hle : A' ≤ A := iSup_le fun c => (Subcomplex.ofSimplex_le_iff _ _).2 c.2.1
    have hsub : cellsIn A' ⊆ cellsIn A := fun c hc => hle _ hc
    have hss : cellsIn A' ⊂ cellsIn A :=
      (Set.ssubset_iff_of_subset hsub).2 ⟨N.mk τ hτ, hτA, hτA'⟩
    have hA' := ih _ (hM ▸ Set.ncard_lt_ncard hss hfin) A' (hfin.subset hsub) rfl
    exact serreOver_cell p htriv τ hτ hτA hτA' hcells hA'

/-- **Maps trivial over simplices realize to Serre fibrations.** -/
theorem isSerre_of_trivialOverSimplices {E B : SSet.{u}} (p : E ⟶ B)
    (htriv : TrivialOverSimplices p) : IsSerre (SSet.toTop.map p).hom := by
  intro m g H _ h0
  obtain ⟨A, hA, H', hH'⟩ := compact_factor H
  have hfin : (cellsIn A).Finite := finite_cells_in A
  exact serreOver_of_finite p htriv _ A hfin rfl m g H
    (by rintro _ ⟨y, rfl⟩; exact ⟨H' y, hH' y⟩) h0

end QuillenFinite

end StableAdams.GammaSpaceHomotopyTheory.Serre
