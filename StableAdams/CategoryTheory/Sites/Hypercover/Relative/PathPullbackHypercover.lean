module

public import StableAdams.CategoryTheory.Sites.Hypercover.Relative.PathPullback
public import StableAdams.AlgebraicTopology.SimplicialObject.Coskeletal.Existence
import Mathlib.CategoryTheory.Sites.LocalSite
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.CategoryTheory.Sites.Hypercover.Relative.MatchingObjectNaturality

@[expose] public section

/-!
# The path pullback is a relative `P`-hypercovering

Let `D` have finite limits, `P` a class of morphisms stable under base change and composition and
containing the isomorphisms. For `w : W ⟶ B` the *relative matching map* in degree `k + 1` is
`W_{k+1} ⟶ B_{k+1} ×_{M_{k+1} B} M_{k+1} W` (`relMatch`), and `w` is a *relative
`P`-hypercovering* if `w₀` and every relative matching map lie in `P` (`IsRelPHyper`).

* `isPHyper_of_isRelPHyper`: a relative `P`-hypercovering of a `P`-hypercovering is a
  `P`-hypercovering.
* `isRelPHyper_pathπ`: for `f g : B ⟶ L` with `L` a `P`-hypercovering, the projection of the path
  pullback `B ×_{L^{∂Δ[1]}} L^{Δ[1]}` to `B` is a relative `P`-hypercovering. The relative matching
  map in degree `n` is a base change of restriction
  `Hom(Δ[n] ⊗ Δ[1], L)₀ ⟶ Hom(Δ[n] ⊗ ∂Δ[1] ∪ ∂Δ[n] ⊗ Δ[1], L)₀`, which lies in `P` by the
  generalized Tag 01GN (`HomRestriction.homRestr_mem`).
-/

noncomputable section

universe v u

open CategoryTheory CategoryTheory.Limits Opposite Simplicial MonoidalCategory
open Stacks.CategoryTheory.Hypercovering StableAdams.EtaleHomotopyType.HomRestriction StableAdams.EtaleHomotopyType.SSetBd

namespace StableAdams.EtaleHomotopyType

namespace PathPullback

variable {D : Type u} [Category.{v} D] [HasFiniteLimits D]

attribute [local instance] SimplicialObject.Truncated.hasPointwiseRightKanExtension_of_hasFiniteLimits

section relative

variable {W B : SimplicialObject D} (w : W ⟶ B) (k : ℕ)

/-- The matching map `T_{k+1} ⟶ M_{k+1} T`. -/
abbrev unitAt (T : SimplicialObject D) (k : ℕ) :
    T.obj (op ⦋k + 1⦌) ⟶ ((SimplicialObject.cosk k).obj T).obj (op ⦋k + 1⦌) :=
  ((SimplicialObject.coskAdj k).unit.app T).app (op ⦋k + 1⦌)

/-- The induced map of matching objects. -/
abbrev Mmap : ((SimplicialObject.cosk k).obj W).obj (op ⦋k + 1⦌) ⟶
    ((SimplicialObject.cosk k).obj B).obj (op ⦋k + 1⦌) :=
  ((SimplicialObject.cosk k).map w).app (op ⦋k + 1⦌)

/-- The relative matching object `B_{k+1} ×_{M_{k+1} B} M_{k+1} W`. -/
abbrev relObj : D := pullback (unitAt B k) (Mmap w k)

lemma unit_naturality : w.app (op ⦋k + 1⦌) ≫ unitAt B k = unitAt W k ≫ Mmap w k :=
  NatTrans.congr_app ((SimplicialObject.coskAdj k).unit.naturality w) (op ⦋k + 1⦌)

/-- **The relative matching map.** -/
def relMatch : W.obj (op ⦋k + 1⦌) ⟶ relObj w k :=
  pullback.lift (w.app _) (unitAt W k) (unit_naturality w k)

@[reassoc (attr := simp)]
lemma relMatch_fst : relMatch w k ≫ pullback.fst _ _ = w.app _ := pullback.lift_fst _ _ _

@[reassoc (attr := simp)]
lemma relMatch_snd : relMatch w k ≫ pullback.snd _ _ = unitAt W k := pullback.lift_snd _ _ _

variable (P : MorphismProperty D)

/-- A *relative `P`-hypercovering*. -/
def IsRelPHyper : Prop := P (w.app (op ⦋0⦌)) ∧ ∀ k, P (relMatch w k)

variable [P.IsStableUnderBaseChange] [P.IsStableUnderComposition] [P.RespectsIso]
  [P.ContainsIdentities]

omit [P.RespectsIso] [P.ContainsIdentities] in
/-- **A relative `P`-hypercovering of a `P`-hypercovering is a `P`-hypercovering.** -/
theorem isPHyper_of_isRelPHyper (hw : IsRelPHyper w P) (hB : IsPHyper P B) : IsPHyper P W := by
  refine ⟨?_, fun k => ?_⟩
  · have h : terminal.from (W.obj (op ⦋0⦌)) = w.app _ ≫ terminal.from (B.obj (op ⦋0⦌)) :=
      terminal.hom_ext _ _
    rw [h]
    exact P.comp_mem _ _ hw.1 hB.1
  · have h : unitAt W k = relMatch w k ≫ pullback.snd _ _ := (relMatch_snd w k).symm
    change P (unitAt W k)
    rw [h]
    exact P.comp_mem _ _ (hw.2 k) (P.of_isPullback (IsPullback.of_hasPullback _ _) (hB.2 k))

end relative

/-! ### The matching map as restriction along `∂Δ[k+1] ⊆ Δ[k+1]` -/

lemma boundarySucc_unit (K : SimplicialObject D) (k : ℕ) {X : D} (v : X ⟶ K.obj (op ⦋k + 1⦌)) :
    (representableByBoundarySucc K k).homEquiv (v ≫ unitAt K k) =
      (SSet.boundary (k + 1)).ι ≫ (representableByStdSimplex K (k + 1)).homEquiv v := by
  rw [show unitAt K k = _ from (boundarySucc_induced_eq_coskAdj_unit K k).symm,
    (representableByBoundarySucc K k).homEquiv_comp, Equiv.apply_symm_apply]
  conv_rhs => rw [← Category.comp_id v, (representableByStdSimplex K (k + 1)).homEquiv_comp]
  rfl
/-! ### Restriction along monomorphisms -/

/-- Restriction `X ↦ (A ⟶ T(X)) ⟶ (A' ⟶ T(X))` along `i : A' ⟶ A`. -/
def restrP (T : SimplicialObject D) {A' A : SSet.{v}} (i : A' ⟶ A) : ptsP T A ⟶ ptsP T A' where
  app X := TypeCat.ofHom fun h => i ≫ h
  naturality X Y u := by
    ext h
    exact (Category.assoc _ _ _).symm

lemma repMap_restrP (T : SimplicialObject D) {A' A : SSet.{v}} [A'.Finite] [A.Finite]
    (i : A' ⟶ A) :
    repMap (restrP T i) (representableByAppZero A T _ (homObjIsHom A T))
      (representableByAppZero A' T _ (homObjIsHom A' T)) = (homRestr i T).app (op ⦋0⦌) := by
  rw [homRestr, homFromSSetMap_app_zero]
  rfl

variable (P : MorphismProperty D) [P.IsStableUnderBaseChange] [P.IsStableUnderComposition]
  [P.RespectsIso] [P.ContainsIdentities]

/-- **Restriction along a monomorphism of finite simplicial sets lies in `P`.** -/
theorem homRestr_mem_of_mono {L : SimplicialObject D} (hL : IsPHyper P L) {A' A : SSet.{v}}
    [A'.Finite] [A.Finite] (i : A' ⟶ A) [Mono i] : P ((homRestr i L).app (op ⦋0⦌)) := by
  have e : i = SSet.Subcomplex.toRange i ≫ (SSet.Subcomplex.range i).ι :=
    (SSet.Subcomplex.toRange_ι i).symm
  have : IsIso (SSet.Subcomplex.toRange i) := inferInstance
  have hiso : IsIso (homRestr (SSet.Subcomplex.toRange i) L) :=
    homRestr_isIso (asIso (SSet.Subcomplex.toRange i)) L
  have : IsIso ((homRestr (SSet.Subcomplex.toRange i) L).app (op ⦋0⦌)) := inferInstance
  rw [e, ← homRestr_comp, NatTrans.comp_app]
  exact P.comp_mem _ _ (homRestr_mem P L hL A _) (P.of_isIso _)

/-! ### The path pullback in degree `0` -/

variable {B L : SimplicialObject D} (f g : B ⟶ L)

lemma βP_eq_restrP (A : SSet.{v}) : βP (L := L) A = restrP L (A ◁ (SSet.boundary.{v} 1).ι) := rfl

theorem pathπ_zero_mem (hL : IsPHyper P L) : P ((pathπ f g).app (op ⦋0⦌)) := by
  have hb : P (repMap (βP (L := L) (SSet.stdSimplex.obj ⦋0⦌)) (r₂ (op ⦋0⦌)) (r₃ (op ⦋0⦌))) := by
    rw [βP_eq_restrP]
    change P (repMap (restrP L _) (representableByAppZero _ L _ (homObjIsHom _ L))
      (representableByAppZero _ L _ (homObjIsHom _ L)))
    rw [repMap_restrP]
    exact homRestr_mem_of_mono P hL _
  exact P.of_isPullback (IsPullback.of_hasPullback _ _).flip hb

/-! ### The path pullback in degree `k + 1` -/

section succ

variable (k : ℕ)

/-- `Δ[k+1] ⊗ Δ[1]`. -/
abbrev Vk : SSet.{v} := SSet.stdSimplex.obj ⦋k + 1⦌ ⊗ Δ[1]

/-- `Δ[k+1] ⊗ ∂Δ[1] ∪ ∂Δ[k+1] ⊗ Δ[1]`. -/
abbrev Uk : (Vk k).Subcomplex :=
  SSet.Subcomplex.unionProd (SSet.boundary.{v} (k + 1)) (SSet.boundary.{v} 1)

/-- The representing datum of `Hom(Uk, L)₀`. -/
def repU : (ptsP L (Uk k : SSet.{v})).RepresentableBy ((homObj (Uk k : SSet.{v}) L).obj (op ⦋0⦌)) :=
  representableByAppZero _ L _ (homObjIsHom _ L)

/-- Restriction `Hom(Vk, L)₀ ⟶ Hom(Uk, L)₀`. -/
abbrev rr : (homObj (Vk k) L).obj (op ⦋0⦌) ⟶ (homObj (Uk k : SSet.{v}) L).obj (op ⦋0⦌) :=
  (homRestr (Uk k).ι L).app (op ⦋0⦌)

lemma rr_spec {X : D} (u : X ⟶ (homObj (Vk k) L).obj (op ⦋0⦌)) :
    (repU (L := L) k).homEquiv (u ≫ rr (L := L) k) = (Uk k).ι ≫ (r₂ (op ⦋k + 1⦌)).homEquiv u := by
  show (repU (L := L) k).homEquiv (u ≫ (homRestr (Uk k).ι L).app (op ⦋0⦌)) = _
  rw [← repMap_restrP]
  exact repMap_homEquiv _ _ _ u

/-- The relative matching object of the path projection. -/
abbrev Rel : D := relObj (pathπ f g) k

/-- The `B`-part of the universal point of `Rel`. -/
abbrev βR : SSet.stdSimplex.obj ⦋k + 1⦌ ⟶ pt B (Rel f g k) :=
  (r₁ (B := B) (op ⦋k + 1⦌)).homEquiv (pullback.fst _ _)

/-- The `M W`-part of the universal point of `Rel`. -/
abbrev μR : (SSet.boundary.{v} (k + 1) : SSet.{v}) ⟶ pt (pathPullback f g) (Rel f g k) :=
  (representableByBoundarySucc (pathPullback f g) k).homEquiv (pullback.snd _ _)

lemma boundary_ι_comp_r₁ {T : D} (v : T ⟶ B.obj (op ⦋k + 1⦌)) :
    (SSet.boundary (k + 1)).ι ≫ (r₁ (B := B) (op ⦋k + 1⦌)).homEquiv v =
      (representableByBoundarySucc B k).homEquiv (v ≫ unitAt B k) :=
  (boundarySucc_unit B k v).symm

lemma rel_condition {T : D} (v : T ⟶ Rel f g k) :
    (SSet.boundary (k + 1)).ι ≫ (r₁ (B := B) (op ⦋k + 1⦌)).homEquiv (v ≫ pullback.fst _ _) =
      (representableByBoundarySucc (pathPullback f g) k).homEquiv (v ≫ pullback.snd _ _) ≫
        ptMap (pathπ f g) T := by
  rw [boundary_ι_comp_r₁, ← representableByBoundarySucc_naturality, Category.assoc,
    Category.assoc, pullback.condition]

/-- The `Δ[k+1] ⊗ ∂Δ[1]` part of the glued map. -/
abbrev part₁ {T : D} (v : T ⟶ Rel f g k) : SSet.stdSimplex.obj ⦋k + 1⦌ ⊗ (∂Δ[1] : SSet.{v}) ⟶ pt L T :=
  ((r₁ (B := B) (op ⦋k + 1⦌)).homEquiv (v ≫ pullback.fst _ _) ▷ _) ≫ bdPair (ptMap f T) (ptMap g T)

/-- The `∂Δ[k+1] ⊗ Δ[1]` part of the glued map. -/
abbrev part₂ {T : D} (v : T ⟶ Rel f g k) : (SSet.boundary.{v} (k + 1) : SSet.{v}) ⊗ Δ[1] ⟶ pt L T :=
  ((representableByBoundarySucc (pathPullback f g) k).homEquiv (v ≫ pullback.snd _ _) ▷ Δ[1]) ≫
    Θ f g T

lemma part_compat {T : D} (v : T ⟶ Rel f g k) :
    ((SSet.boundary (k + 1)).ι ▷ (∂Δ[1] : SSet.{v})) ≫ part₁ f g k v =
      ((SSet.boundary (k + 1) : SSet.{v}) ◁ (SSet.boundary.{v} 1).ι) ≫ part₂ f g k v := by
  rw [part₁, part₂, ← Category.assoc, ← comp_whiskerRight, rel_condition, comp_whiskerRight,
    Category.assoc, whiskerRight_bdPair, whisker_exchange_assoc, whisker_bd,
    whiskerRight_bdPair, whiskerRight_bdPair, ι₀_Θ, ι₁_Θ,
    show ptMap (pathπ f g ≫ f) T = ptMap (pathπ f g) T ≫ ptMap f T from
      Functor.whiskerRight_comp _ _ _,
    show ptMap (pathπ f g ≫ g) T = ptMap (pathπ f g) T ≫ ptMap g T from
      Functor.whiskerRight_comp _ _ _]

/-- The glued map `Uk ⟶ L(T)`. -/
def glue {T : D} (v : T ⟶ Rel f g k) : (Uk k : SSet.{v}) ⟶ pt L T :=
  (SSet.Subcomplex.unionProd.isPushout _ _).desc (part₁ f g k v) (part₂ f g k v)
    (part_compat f g k v)

/-- The bottom map of the square. -/
def cR : Rel f g k ⟶ (homObj (Uk k : SSet.{v}) L).obj (op ⦋0⦌) :=
  (repU (L := L) k).homEquiv.symm (glue f g k (𝟙 _))

/-- Precomposition on `X`-points. -/
abbrev pre (T : SimplicialObject D) {T₁ T₂ : D} (u : T₁ ⟶ T₂) : pt T T₂ ⟶ pt T T₁ :=
  Functor.whiskerLeft T (coyoneda.map u.op)

lemma r₁_comp {T₁ T₂ : D} (u : T₁ ⟶ T₂) (z : T₂ ⟶ B.obj (op ⦋k + 1⦌)) :
    (r₁ (B := B) (op ⦋k + 1⦌)).homEquiv (u ≫ z) = (r₁ (B := B) (op ⦋k + 1⦌)).homEquiv z ≫ pre B u :=
  (r₁ (B := B) (op ⦋k + 1⦌)).homEquiv_comp u z

lemma rbs_comp (T : SimplicialObject D) {T₁ T₂ : D} (u : T₁ ⟶ T₂)
    (z : T₂ ⟶ ((SimplicialObject.cosk k).obj T).obj (op ⦋k + 1⦌)) :
    (representableByBoundarySucc T k).homEquiv (u ≫ z) =
      (representableByBoundarySucc T k).homEquiv z ≫ pre T u :=
  (representableByBoundarySucc T k).homEquiv_comp u z

lemma part₁_comp {T₁ T₂ : D} (u : T₁ ⟶ T₂) (v : T₂ ⟶ Rel f g k) :
    part₁ f g k (u ≫ v) = part₁ f g k v ≫ pre L u := by
  rw [part₁, part₁, Category.assoc, r₁_comp, comp_whiskerRight, Category.assoc,
    whiskerRight_bdPair, pre_ptMap, pre_ptMap, Category.assoc, bdPair_comp]

lemma part₂_comp {T₁ T₂ : D} (u : T₁ ⟶ T₂) (v : T₂ ⟶ Rel f g k) :
    part₂ f g k (u ≫ v) = part₂ f g k v ≫ pre L u := by
  rw [part₂, part₂, Category.assoc, rbs_comp, comp_whiskerRight, Category.assoc, Θ_nat,
    Category.assoc]

lemma glue_comp {T₁ T₂ : D} (u : T₁ ⟶ T₂) (v : T₂ ⟶ Rel f g k) :
    glue f g k (u ≫ v) = glue f g k v ≫ pre L u := by
  apply (SSet.Subcomplex.unionProd.isPushout _ _).hom_ext
  · rw [glue, IsPushout.inl_desc, glue, IsPushout.inl_desc_assoc, part₁_comp]
  · rw [glue, IsPushout.inr_desc, glue, IsPushout.inr_desc_assoc, part₂_comp]

lemma cR_spec {T : D} (v : T ⟶ Rel f g k) :
    (repU (L := L) k).homEquiv (v ≫ cR f g k) = glue f g k v := by
  rw [cR, (repU (L := L) k).homEquiv_comp, Equiv.apply_symm_apply]
  change glue f g k (𝟙 _) ≫ pre L v = _
  rw [← glue_comp, Category.comp_id]

/-- Maps into the points of the path pullback are determined by their `B`-part and their prism. -/
lemma pt_ext {A : SSet.{v}} {T : D} (φ ψ : A ⟶ pt (pathPullback f g) T)
    (h₁ : φ ≫ ptMap (pathπ f g) T = ψ ≫ ptMap (pathπ f g) T)
    (h₂ : (φ ▷ Δ[1]) ≫ Θ f g T = (ψ ▷ Δ[1]) ≫ Θ f g T) : φ = ψ := by
  ext m a
  apply (rW f g m).homEquiv.injective
  apply Subtype.ext
  apply Prod.ext
  · rw [rW_fst, rW_fst]
    exact congrArg _ (congrArg (fun z => z.app m a) h₁)
  · rw [rW_snd, rW_snd]
    change ((SSet.yonedaEquiv (X := pt (pathPullback f g) T) (n := m.unop)).symm (φ.app m a) ▷
        Δ[1]) ≫ Θ f g T =
      ((SSet.yonedaEquiv (X := pt (pathPullback f g) T) (n := m.unop)).symm (ψ.app m a) ▷
        Δ[1]) ≫ Θ f g T
    rw [← SSet.yonedaEquiv_symm_comp, ← SSet.yonedaEquiv_symm_comp,
      comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, h₂]

lemma comm_sq : (pullback.snd _ _ : Wobj f g (op ⦋k + 1⦌) ⟶ _) ≫ rr (L := L) k =
    relMatch (pathπ f g) k ≫ cR f g k := by
  apply (repU (L := L) k).homEquiv.injective
  rw [rr_spec, cR_spec]
  apply (SSet.Subcomplex.unionProd.isPushout _ _).hom_ext
  · rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι, glue, IsPushout.inl_desc, part₁,
      relMatch_fst]
    have hp := ((rW f g (op ⦋k + 1⦌)).homEquiv (𝟙 _)).2
    change ((r₁ (B := B) (op ⦋k + 1⦌)).homEquiv (𝟙 _ ≫ pullback.fst _ _) ▷ _) ≫
        bdPair (ptMap f _) (ptMap g _) =
      (_ ◁ (SSet.boundary.{v} 1).ι) ≫ (r₂ (op ⦋k + 1⦌)).homEquiv (𝟙 _ ≫ pullback.snd _ _) at hp
    rw [Category.id_comp, Category.id_comp] at hp
    exact hp.symm
  · rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι, glue, IsPushout.inr_desc, part₂,
      relMatch_snd]
    have hu : (representableByBoundarySucc (pathPullback f g) k).homEquiv
        (unitAt (pathPullback f g) k) =
        (SSet.boundary (k + 1)).ι ≫
          (representableByStdSimplex (pathPullback f g) (k + 1)).homEquiv (𝟙 _) := by
      simpa using boundarySucc_unit (pathPullback f g) k (𝟙 _)
    rw [hu, comp_whiskerRight, Category.assoc]
    congr 1
    have := prism_eq f g (op ⦋k + 1⦌)
    change (r₂ (op ⦋k + 1⦌)).homEquiv (𝟙 _ ≫ pullback.snd _ _) = _ at this
    rw [Category.id_comp] at this
    exact this

lemma cond_lift (s : PullbackCone (rr (L := L) k) (cR f g k)) :
    (s.snd ≫ pullback.fst _ _) ≫ repMap (αP f g (SSet.stdSimplex.obj ⦋k + 1⦌)) (r₁ (op ⦋k + 1⦌))
      (r₃ (op ⦋k + 1⦌)) =
    s.fst ≫ repMap (βP (L := L) (SSet.stdSimplex.obj ⦋k + 1⦌)) (r₂ (op ⦋k + 1⦌)) (r₃ (op ⦋k + 1⦌)) := by
  apply (r₃ (L := L) (op ⦋k + 1⦌)).homEquiv.injective
  rw [repMap_homEquiv, repMap_homEquiv]
  change ((r₁ (B := B) (op ⦋k + 1⦌)).homEquiv (s.snd ≫ pullback.fst _ _) ▷ _) ≫
      bdPair (ptMap f _) (ptMap g _) =
    (_ ◁ (SSet.boundary.{v} 1).ι) ≫ (r₂ (op ⦋k + 1⦌)).homEquiv s.fst
  have h := congrArg (repU (L := L) k).homEquiv s.condition
  rw [rr_spec, cR_spec] at h
  have h' := congrArg (SSet.Subcomplex.unionProd.ι₁ _ _ ≫ ·) h
  simp only at h'
  rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₁_ι, glue, IsPushout.inl_desc] at h'
  exact h'.symm

/-- **The relative matching square of the path projection is a pullback.** -/
theorem isPullback_rel : IsPullback (pullback.snd _ _ : Wobj f g (op ⦋k + 1⦌) ⟶ _)
    (relMatch (pathπ f g) k) (rr (L := L) k) (cR f g k) := by
  refine IsPullback.of_isLimit (PullbackCone.IsLimit.mk (comm_sq f g k)
    (fun s => pullback.lift (s.snd ≫ pullback.fst _ _) s.fst (cond_lift f g k s))
    (fun s => pullback.lift_snd _ _ _) (fun s => ?_) (fun s m hm₁ hm₂ => ?_))
  · apply pullback.hom_ext
    · rw [Category.assoc, relMatch_fst]
      exact pullback.lift_fst _ _ _
    · rw [Category.assoc, relMatch_snd]
      apply (representableByBoundarySucc (pathPullback f g) k).homEquiv.injective
      rw [boundarySucc_unit]
      apply pt_ext f g
      · rw [← rel_condition, Category.assoc]
        congr 1
        change (SSet.yonedaEquiv (X := pt (pathPullback f g) s.pt) (n := ⦋k + 1⦌)).symm _ ≫ _ =
          (SSet.yonedaEquiv (X := pt B s.pt) (n := ⦋k + 1⦌)).symm _
        rw [SSet.yonedaEquiv_symm_comp]
        congr 1
        exact pullback.lift_fst _ _ _
      · rw [comp_whiskerRight, Category.assoc]
        change ((SSet.boundary (k + 1)).ι ▷ Δ[1]) ≫
            (((SSet.yonedaEquiv (X := pt (pathPullback f g) s.pt) (n := ⦋k + 1⦌)).symm _ ▷ Δ[1]) ≫
              Θ f g s.pt) = _
        rw [← rW_snd]
        change ((SSet.boundary (k + 1)).ι ▷ Δ[1]) ≫
            (r₂ (op ⦋k + 1⦌)).homEquiv (pullback.lift _ _ _ ≫ pullback.snd _ _) = _
        rw [pullback.lift_snd]
        have h := congrArg (repU (L := L) k).homEquiv s.condition
        rw [rr_spec, cR_spec] at h
        have h' := congrArg (SSet.Subcomplex.unionProd.ι₂ _ _ ≫ ·) h
        simp only at h'
        rw [← Category.assoc, SSet.Subcomplex.unionProd.ι₂_ι, glue, IsPushout.inr_desc] at h'
        exact h'
  · apply pullback.hom_ext
    · rw [pullback.lift_fst, ← hm₂, Category.assoc, relMatch_fst]
      rfl
    · rw [pullback.lift_snd]
      exact hm₁

/-- **The relative matching maps of the path projection lie in `P`.** -/
theorem relMatch_pathπ_mem (hL : IsPHyper P L) : P (relMatch (pathπ f g) k) :=
  P.of_isPullback (isPullback_rel f g k) (homRestr_mem P L hL _ (Uk k))

end succ

/-- **The path projection is a relative `P`-hypercovering.** -/
theorem isRelPHyper_pathπ (hL : IsPHyper P L) : IsRelPHyper (pathπ f g) P :=
  ⟨pathπ_zero_mem P f g hL, fun k => relMatch_pathπ_mem P f g k hL⟩

/-- **The path pullback of two maps into a `P`-hypercovering, over a `P`-hypercovering, is a
`P`-hypercovering.** -/
theorem isPHyper_pathPullback (hB : IsPHyper P B) (hL : IsPHyper P L) :
    IsPHyper P (pathPullback f g) :=
  isPHyper_of_isRelPHyper (pathπ f g) P (isRelPHyper_pathπ P f g hL) hB

end PathPullback

end StableAdams.EtaleHomotopyType
