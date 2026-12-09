module

public import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.SingularClassifyingMap
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorFiber
public import StableAdams.Topology.Homotopy.HomotopyGroup.LoopSpace
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularSet.MilnorUnit
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.ModelStructure
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.Topology.Homotopy.HomotopyGroup.LoopMapWeakEquivalence
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.LoopSpace.KanHomotopyGroup
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FilteredColimit
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Edge loops generate `π₁` of the realization of a reduced simplicial set

Uniqueness half of the edge-path presentation: for a simplicial set
`X` with a single vertex `x` (`hX : ∀ v, v = x`), two group homomorphisms
`ψ₁ ψ₂ : π₁(|X|, x) →* G` (`G : Type u`, any group) that agree on the edge loops
`edgeLoop hX e` of all `1`-simplices `e` are equal (`pi1_hom_ext_of_edgeLoops`).

Route (no Kan hypothesis on `X`, no cellular approximation).

* `ψᵢ` gives the classifying map `Fᵢ = singNerve Γ ψᵢ : Sing |X| ⟶ N(B G)`, with
  `Γ` paths from the base vertex (`|X|` is path connected since `X` is reduced).
* `η ≫ F₁ = η ≫ F₂` for the unit `η : X ⟶ Sing |X|`: simplices of the nerve are determined by
  their edge labels, and the edge labels of `η s` are the values `ψᵢ (edgeLoop _)` on edges of `X`.
* `η` is a weak equivalence (`KanQuillen.isWeakEquivalence_unit`), so `|F₁|`, `|F₂|` agree on
  `π₁`; through the natural bijection `psiK : π₁^{simp}(K) ≃ π₁|K|` of Kan complexes (Milnor's
  theorem and the singular-cubical comparison), `F₁`, `F₂` agree on simplicial `π₁ (Sing |X|)`.
* On simplicial `π₁ N(B G)` the edge label is well defined (`identπ`), and the label of
  `Fᵢ ∘ p` is `ψᵢ [ℓ]` when `p` is the singular `1`-simplex of a loop `ℓ` (`loopSimplex`).
-/

open CategoryTheory Simplicial Opposite
open scoped unitInterval Topology.Homotopy

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath

open SSet RealizationPiZero StableAdams.GammaSpaceHomotopyTheory.KanCx StableAdams.GammaSpaceHomotopyTheory.SingularCube StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.LoopSpaceHomotopyGroupShift
  GroupNerveKanComplex.GroupNerve

/-! ### Simplicial `π₁` of Kan complexes versus `π₁` of the realization -/

lemma unit_vertex (K : SSet.{u}) (k : K _⦋0⦌) :
    (sSetTopAdj.unit.app K).app _ k = y0 (vertex k) :=
  (Equiv.symm_apply_apply _ _).symm

/-- **`π₁^{simp}(K, k) → π₁(|K|, k)`** for a Kan complex (Milnor unit, then singular–cubical). -/
def psiK (K : SSet.{u}) [KanComplex K] (k : K _⦋0⦌) :
    π K 1 k → HomotopyGroup (Fin 1) |K| (vertex k) := fun a =>
  singularCubicalEquiv (T := SSet.toTop.obj K) (t := vertex k)
    (mapπ (sSetTopAdj.unit.app K) (unit_vertex K k) a)

theorem psiK_bijective (K : SSet.{u}) [KanComplex K] (k : K _⦋0⦌) :
    Function.Bijective (psiK K k) := by
  have h := KanQuillen.Milnor.bijective_mapπ_unit 1 K k
  have h' := (PuncturedCellRetraction.bijective_mapπ_iff_of_eq' (sSetTopAdj.unit.app K) rfl (unit_vertex K k)).1 h
  exact singularCubicalEquiv.bijective.comp h'

lemma vertex_map_eq {K L : SSet.{u}} (f : K ⟶ L) {k : K _⦋0⦌} {l : L _⦋0⦌}
    (hf : f.app _ k = l) : (SSet.toTop.map f).hom (vertex k) = vertex l := by
  rw [← hf, vertex_naturality]

/-- **Naturality of `psiK`.** -/
theorem psiK_natural {K L : SSet.{u}} [KanComplex K] [KanComplex L] (f : K ⟶ L)
    {k : K _⦋0⦌} {l : L _⦋0⦌} (hf : f.app _ k = l) (a : π K 1 k) :
    psiK L l (mapπ f hf a) = hgMap (SSet.toTop.map f).hom (vertex_map_eq f hf) (psiK K k a) := by
  have hn : f ≫ sSetTopAdj.unit.app L =
      sSetTopAdj.unit.app K ≫ TopCat.toSSet.map (SSet.toTop.map f) := sSetTopAdj.unit.naturality f
  unfold psiK
  rw [mapπ_comp]
  rw [OmegaSpectrumReplacement.mapπ_congr 1 hn _ (by
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply, unit_vertex]
    exact congrArg y0 (vertex_map_eq f hf)), ← mapπ_comp (sSetTopAdj.unit.app K)
    (TopCat.toSSet.map (SSet.toTop.map f)) (unit_vertex K k)
    (congrArg y0 (vertex_map_eq f hf))]
  exact OmegaSpectrumReplacement.singularCubicalEquiv_natural' 1 _ (vertex_map_eq f hf) _ _

/-! ### `π₁` of the nerve of a group: the edge label -/

section Nerve

variable {G : Type u} [Group G]

/-- The vertex of `N(B G)`. -/
def star0 : (nerve (SingleObj G)) _⦋0⦌ := ComposableArrows.mk₀ (SingleObj.star G)

lemma eq_star0 (v : (nerve (SingleObj G)) _⦋0⦌) : v = star0 :=
  ca_ext fun a c h => by
    obtain rfl : c = a := Subsingleton.elim _ _
    exact (lab_self v c).trans (lab_self star0 c).symm

/-- The edge label of a pointed `1`-simplex of `N(B G)`. -/
def ident (p : (nerve (SingleObj G)).PtSimplex 1 star0) : G :=
  lab (yonedaEquiv p.map) 0 1 (Fin.zero_le _)

lemma lab_const {m : ℕ} (a c : Fin (m + 1)) (h : a ≤ c) :
    lab (yonedaEquiv (SSet.const star0 : (Δ[m] : SSet.{u}) ⟶ nerve (SingleObj G))) a c h = 1 := by
  exact lab_self (G := G) star0 0

lemma ident_eq_of_rel {p q : (nerve (SingleObj G)).PtSimplex 1 star0} (r : RelStruct₀ p q) :
    ident q = ident p := by
  have h0 := congrArg yonedaEquiv r.δ_castSucc_map
  have h1 := congrArg yonedaEquiv r.δ_succ_map
  have h2 := congrArg yonedaEquiv (r.δ_map_of_gt 2 (by decide))
  rw [stdSimplex.yonedaEquiv_δ_comp] at h0 h1 h2
  have e0 : ident p = lab (yonedaEquiv r.map) 1 2 (by decide) := by
    unfold ident; rw [← h0]; rfl
  have e1 : ident q = lab (yonedaEquiv r.map) 0 2 (by decide) := by
    unfold ident; rw [← h1]; rfl
  have e2 : lab (yonedaEquiv r.map) 0 1 (by decide) = 1 := by
    have := congrArg (fun F => lab F 0 1 (Fin.zero_le _)) h2
    exact this.trans (lab_const _ _ _)
  have hc := lab_comp (yonedaEquiv r.map) (show (0 : Fin 3) ≤ 1 by decide)
    (show (1 : Fin 3) ≤ 2 by decide)
  rw [e2, mul_one] at hc
  rw [e1, e0]
  exact hc

/-- The edge label on simplicial `π₁ N(B G)`. -/
def identπ : π (nerve (SingleObj G)) 1 star0 → G :=
  Quotient.lift ident fun _ _ ⟨r⟩ => (ident_eq_of_rel r).symm

lemma identπ_mk (p : (nerve (SingleObj G)).PtSimplex 1 star0) : identπ (π.mk p) = ident p := rfl

end Nerve

/-! ### Reduced simplicial sets -/

section Reduced

variable {X : SSet.{u}} {x : X _⦋0⦌} (hX : ∀ v : X _⦋0⦌, v = x)

include hX in
lemma joined_base (y : |X|) : Joined (vertex x) y := by
  obtain ⟨v, hv⟩ := exists_joined_vertex y
  rw [hX v] at hv
  exact hv.symm

/-- Chosen paths from the base vertex, `Γ (vertex x) = refl`. -/
def gam (y : |X|) : Path (vertex x) y := by
  classical
  exact if h : vertex x = y then (Path.refl _).cast rfl h.symm else (joined_base hX y).somePath

lemma gam_base : gam hX (vertex x) = Path.refl _ := by
  unfold gam
  rw [dite_eq_left rfl]
  rfl

lemma simplex_map {n m : ℕ} (s : X _⦋m⦌) (f : ⦋n⦌ ⟶ ⦋m⦌) :
    simplex (X.map f.op s) =
      (simplex s).comp ⟨stdSimplex.map f, stdSimplex.continuous_map _⟩ := by
  have h := ConcreteCategory.congr_hom ((sSetTopAdj.unit.app X).naturality f.op) s
  simp only [ConcreteCategory.comp_apply] at h
  unfold simplex
  erw [h]
  ext z
  exact TopCat.toSSetObjEquivSet_naturality_apply f _ z

include hX in
lemma simplex_vtx (e : X _⦋1⦌) (i : Fin 2) : simplex e (vtx i) = vertex x := by
  have h := vertex_map e (SimplexCategory.const ⦋0⦌ ⦋1⦌ i)
  rw [hX (X.map _ e)] at h
  rw [h, show (default : stdSimplex ℝ (Fin 1)) = vtx 0 from Subsingleton.elim _ _,
    stdSimplex.map_vertex]
  rfl

/-- **The edge loop** of a `1`-simplex of a reduced simplicial set, in `π₁(|X|, x)`. -/
def edgeLoop (e : X _⦋1⦌) : FundamentalGroup |X| (vertex x) :=
  .of (pc ((ePath (simplex e) 0 1).cast (simplex_vtx hX e 0).symm (simplex_vtx hX e 1).symm))

lemma conj_edge (e : X _⦋1⦌) : conj (gam hX) (ePath (simplex e) 0 1) = edgeLoop hX e := by
  rw [conj_congr (gam hX) (ePath (simplex e) 0 1)
    ((ePath (simplex e) 0 1).cast (simplex_vtx hX e 0).symm (simplex_vtx hX e 1).symm) rfl,
    conj_loop _ (gam_base hX)]
  rfl

variable {G : Type u} [Group G]

/-- The edge labels of `η s` are the values on edge loops. -/
lemma label_simplex (ψ : FundamentalGroup |X| (vertex x) →* G) {n : ℕ} (s : X _⦋n⦌)
    (a c : Fin (n + 1)) (h : a ≤ c) :
    label (gam hX) ψ (simplex s) a c =
      ψ (edgeLoop hX (X.map (SimplexCategory.mkOfLe a c h).op s)) := by
  rw [← conj_edge, simplex_map]
  exact (label_comp_map (gam hX) ψ (simplex s) (SimplexCategory.mkOfLe a c h).toOrderHom 0 1).symm

/-- **`η ≫ F₁ = η ≫ F₂`** when `ψ₁`, `ψ₂` agree on edge loops. -/
lemma unit_comp_singNerve_eq (ψ₁ ψ₂ : FundamentalGroup |X| (vertex x) →* G)
    (h : ∀ e : X _⦋1⦌, ψ₁ (edgeLoop hX e) = ψ₂ (edgeLoop hX e)) :
    sSetTopAdj.unit.app X ≫ singNerve (gam hX) ψ₁ =
      sSetTopAdj.unit.app X ≫ singNerve (gam hX) ψ₂ := by
  ext K s
  induction K using Opposite.rec with
  | op K =>
    induction K using SimplexCategory.rec with
    | _ n =>
      refine ca_ext fun a c hac => ?_
      change label (gam hX) ψ₁ (simplex s) a c = label (gam hX) ψ₂ (simplex s) a c
      rw [label_simplex hX ψ₁ s a c hac, label_simplex hX ψ₂ s a c hac, h]

end Reduced

/-! ### The singular simplex of a loop -/

section Loop

variable {T : TopCat.{u}} {b : T}

/-- The second barycentric coordinate `Δ¹ → I`. -/
def coord1 : C(stdSimplex ℝ (Fin 2), I) :=
  ⟨fun z => ⟨z.1 1, z.2.1 1, stdSimplex.le_one z 1⟩,
    Continuous.subtype_mk ((continuous_apply 1).comp continuous_subtype_val) _⟩

lemma coord1_vtx (i : Fin 2) : coord1 (vtx i) = if i = 1 then 1 else 0 := by
  fin_cases i <;> rfl

lemma coord1_segP (t : I) : coord1 (segP (0 : Fin 2) 1 t) = t := by
  have : (![0, 1] : Fin 2 → Fin 2) = id := by
    funext k; fin_cases k <;> rfl
  rw [segP_apply, this, stdSimplex.map_id_apply]
  rfl

/-- **The pointed singular `1`-simplex of a loop** `ℓ`, `z ↦ ℓ(z₁)`. -/
def loopSimplex (ℓ : Path b b) : (TopCat.toSSet.obj T).PtSimplex 1 (y0 b) where
  map := yonedaEquiv.symm ((T.toSSetObjEquivSet _).symm ((ℓ : C(I, T)).comp coord1))
  comm := by
    refine boundary.hom_ext fun j => ?_
    rw [← Category.assoc, boundary.ι_ι, Subcomplex.ofSimplex_ι, comp_const, comp_const]
    apply sim_injective
    ext v
    rw [sim_δ, sim_symm, sim_const]
    rw [show v = vtx 0 from Subsingleton.elim _ _, stdSimplex.map_vertex]
    change ℓ (coord1 (vtx _)) = b
    rw [coord1_vtx]
    fin_cases j
    · simp
    · simp

lemma sim_loopSimplex (ℓ : Path b b) : sim (loopSimplex ℓ).map = (ℓ : C(I, T)).comp coord1 :=
  sim_symm _

lemma ePath_loopSimplex (ℓ : Path b b) : ⇑(ePath (sim (loopSimplex ℓ).map) 0 1) = ⇑ℓ := by
  funext t
  rw [ePath_apply, sim_loopSimplex]
  change ℓ (coord1 (segP 0 1 t)) = ℓ t
  rw [coord1_segP]

end Loop

/-! ### The theorem -/

/-- **Edge loops generate `π₁` of the realization of a reduced simplicial set**: two group
homomorphisms out of `π₁(|X|, x)` agreeing on all edge loops are equal. -/
theorem pi1_hom_ext_of_edgeLoops {X : SSet.{u}} {x : X _⦋0⦌} (hX : ∀ v : X _⦋0⦌, v = x)
    {G : Type u} [Group G] (ψ₁ ψ₂ : FundamentalGroup |X| (vertex x) →* G)
    (h : ∀ e : X _⦋1⦌, ψ₁ (edgeLoop hX e) = ψ₂ (edgeLoop hX e)) : ψ₁ = ψ₂ := by
  let T : TopCat.{u} := SSet.toTop.obj X
  let b : T := vertex x
  let F₁ := singNerve (gam hX) ψ₁
  let F₂ := singNerve (gam hX) ψ₂
  have hη := unit_comp_singNerve_eq hX ψ₁ ψ₂ h
  have hb : (sSetTopAdj.unit.app X).app _ x = y0 b := unit_vertex X x
  have hF₁ : F₁.app _ (y0 b) = star0 := eq_star0 _
  have hF₂ : F₂.app _ (y0 b) = star0 := eq_star0 _
  -- the realized maps agree on `π₁`
  have hreal : ∀ c : HomotopyGroup (Fin 1) |TopCat.toSSet.obj T| (vertex (y0 b)),
      hgMap (SSet.toTop.map F₁).hom (vertex_map_eq F₁ hF₁) c =
        hgMap (SSet.toTop.map F₂).hom (vertex_map_eq F₂ hF₂) c := by
    have hsurj := ((RelativeCategoryHammocks.LoopWeak.bijective_hgMap_iff _ (vertex_map_eq _ hb)).2
      ((KanQuillen.isWeakEquivalence_unit X).2 0 (vertex x))).2
    intro c
    obtain ⟨d, rfl⟩ := hsurj c
    rw [OmegaSpectrumReplacement.hgMap_comp', OmegaSpectrumReplacement.hgMap_comp']
    refine OmegaSpectrumReplacement.hgMap_congr_fun ?_ _ _ d
    have h3 := congrArg (fun m => (SSet.toTop.map m).hom) hη
    simp only [Functor.map_comp, TopCat.hom_comp] at h3
    exact h3
  -- hence the simplicial maps agree on `π₁`
  have hsimp : ∀ a : π (TopCat.toSSet.obj T) 1 (y0 b), mapπ F₁ hF₁ a = mapπ F₂ hF₂ a := by
    intro a
    apply (psiK_bijective (nerve (SingleObj G)) star0).injective
    rw [psiK_natural, psiK_natural]
    exact hreal _
  refine MonoidHom.ext fun g => ?_
  obtain ⟨ℓ, hℓ⟩ := Quotient.exists_rep g.toPath
  obtain rfl : g = .of (pc ℓ) := End.ext hℓ.symm
  have key : ∀ ψ : FundamentalGroup T b →* G,
      identπ (mapπ (singNerve (gam hX) ψ) (eq_star0 _) (π.mk (loopSimplex ℓ))) =
        ψ (.of (pc ℓ)) := by
    intro ψ
    rw [mapπ_mk, identπ_mk]
    change label (gam hX) ψ (sim (loopSimplex ℓ).map) 0 1 = _
    unfold label
    rw [conj_congr (gam hX) _ ℓ (ePath_loopSimplex ℓ), conj_loop _ (gam_base hX)]
  have e₁ := key ψ₁
  have e₂ := key ψ₂
  rw [hsimp] at e₁
  exact e₁.symm.trans e₂

end StableAdams.GammaSpaceHomotopyTheory.ComponentMonoidGroupCompletion.EdgePath
