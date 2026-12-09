module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.ModelCategory
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.AdjointStructureSquare
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Defs
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.HaveILetI
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.RightProper
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Properness
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.Smash.DegreewisePushoutProduct
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.ArbitraryTarget
import StableAdams.AlgebraicTopology.Quasicategory.RightFibration.ContractibleFiber
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibrationLifting
import StableAdams.AlgebraicTopology.Spectra.Symmetric.StableModelStructure.Fibration.DetectionFibrantTarget
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The all-component step of `J`-fiber detection

For a `J`-injective map `q : E ⟶ B` of symmetric spectra with ARBITRARY target, if every basepoint
fiber `B_n`-pullback of `q_n` is weakly contractible, then `q` is a level trivial fibration
(`levelT_of_rlp_genJ_of_fiber`). This is the last step of the fiber-detection argument;
no fibrancy of `B` is assumed.

* `pRes_rlp_I`: over the subcomplex `vComp y` of simplices all of whose vertices are `y`, a Kan
  fibration with weakly contractible fiber over `y` is a trivial fibration (via the fibre
  criterion `rlp_I_of_fibres`, which needs no fibrant base).
* `mapObjMap_rlp_I`: since the circle has a single vertex, every loop family lands in that vertex
  component (`mapFam_vertex`, `isIso_mapObjMap_jS`), so `M(C, P)` is a trivial fibration; this uses
  the pointed pullback-power theorem `ppow_rlp` against the basepoint `iC : * ⟶ C`.
* `Ωs_map_rlp_I`: the same for `Ωs = Map_*(C, -)` on `PointedSSet`, through `theta`.
* `weak_of_hc_of_weak_left`: right properness for homotopy cartesian squares.
* `levelT_of_rlp_genJ_of_fiber`: with the general-target `rlp_genJ_iff_hc`.
-/

open CategoryTheory Limits Opposite Simplicial SSet MorphismProperty

set_option linter.style.haveILetI false

namespace StableAdams.ConnectiveComplexKTheory.SymStab

open StableAdams.SectionedFibrationClassification

universe u

/-- The simplices all of whose vertices are `y`. -/
def vComp {Y : SSet.{u}} (y : Y _⦋0⦌) : Y.Subcomplex where
  obj n := {σ | ∀ f : ⦋0⦌ ⟶ n.unop, Y.map f.op σ = y}
  map {n m} θ σ hσ f := by
    rw [← Functor.map_comp_apply]
    exact hσ (f ≫ θ.unop)

lemma vComp_vertex {Y : SSet.{u}} (y : Y _⦋0⦌) (z : (vComp y : SSet.{u}) _⦋0⦌) : z.1 = y := by
  have h := z.2 (𝟙 _)
  simpa using h

section Restrict

open ContrFiber KQ

variable {X Y : SSet.{u}} (p : X ⟶ Y) (y : Y _⦋0⦌)

/-- The restriction of `p` over the vertex component of `y`. -/
abbrev pRes : ((vComp y).preimage p : SSet.{u}) ⟶ (vComp y : SSet.{u}) := (vComp y).fromPreimage p

lemma const_mem_vComp {A : SSet.{u}} {m : SimplexCategoryᵒᵖ} (a : A.obj m) :
    (SSet.const y : A ⟶ Y).app m a ∈ (vComp y).obj m := by
  intro f
  change Y.map f.op (Y.map (m.unop.const _ 0).op y) = y
  rw [← Functor.map_comp_apply, ← op_comp, Subsingleton.elim (f ≫ m.unop.const ⦋0⦌ 0) (𝟙 _),
    op_id, Functor.map_id_apply]

open StableAdams.GammaSpaceHomotopyTheory.KanQuillen SSet.modelCategoryQuillen in
/-- **Over the vertex component of `y`, a Kan fibration with weakly contractible fiber over `y`
is a trivial fibration** (arbitrary, non-fibrant base). -/
theorem pRes_rlp_I (hp : SSet.modelCategoryQuillen.J.rlp p)
    (hF : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (terminal.from (pullback (SSet.yonedaEquiv.symm y) p))) :
    SSet.modelCategoryQuillen.I.rlp (pRes p y) := by
  have hpb := StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.isPullback_preimage p (vComp y)
  have hJ : SSet.modelCategoryQuillen.J.rlp (pRes p y) :=
    SSet.modelCategoryQuillen.J.rlp.of_isPullback hpb hp
  haveI : HomotopicalAlgebra.Fibration (pRes p y) :=
    (SSet.modelCategoryQuillen.fibration_iff _).2 hJ
  have hfst : SSet.modelCategoryQuillen.J.rlp (pullback.fst (SSet.yonedaEquiv.symm y) p) :=
    SSet.modelCategoryQuillen.J.rlp.of_isPullback (IsPullback.of_hasPullback _ _).flip hp
  haveI : KanComplex (pullback (SSet.yonedaEquiv.symm y) p) :=
    (HomotopicalAlgebra.isFibrant_iff_of_isTerminal (pullback.fst (SSet.yonedaEquiv.symm y) p)
      stdSimplex.isTerminalObj₀).2 ((SSet.modelCategoryQuillen.fibration_iff _).2 hfst)
  refine rlp_I_of_fibres (pRes p y) fun n t y' ht => ?_
  have hy' : y'.1 = y := vComp_vertex y y'
  have ht' : (t ≫ ((vComp y).preimage p).ι) ≫ p = SSet.const y := by
    rw [Category.assoc, ← (vComp y).fromPreimage_ι p, ← Category.assoc, ht, const_comp]
    exact congrArg SSet.const hy'
  have hL := (kan_terminal_weak_iff (pullback (SSet.yonedaEquiv.symm y) p)).1 hF n
  have sq : CommSq (pullback.lift (stdSimplex.isTerminalObj₀.from _) _
      (by rw [comp_yonedaEquiv_symm, ht'])) (∂Δ[n]).ι
      (terminal.from (pullback (SSet.yonedaEquiv.symm y) p)) (terminal.from _) :=
    ⟨terminal.hom_ext _ _⟩
  let l' : (Δ[n] : SSet.{u}) ⟶ X := sq.lift ≫ pullback.snd _ _
  have hl'p : l' ≫ p = SSet.const y := by
    change sq.lift ≫ pullback.snd _ _ ≫ p = _
    rw [← pullback.condition, ← Category.assoc, comp_yonedaEquiv_symm]
  have hr : Subcomplex.range l' ≤ (vComp y).preimage p := by
    rintro m _ ⟨a, rfl⟩
    change p.app m (l'.app m a) ∈ (vComp y).obj m
    have h := congrArg (fun φ => φ.app m a) hl'p
    simp only at h
    rw [← NatTrans.comp_app_apply, h]
    exact const_mem_vComp y a
  refine ⟨Subcomplex.lift l' hr, ?_, ?_⟩
  · apply (cancel_mono ((vComp y).preimage p).ι).1
    rw [Category.assoc, Subcomplex.lift_ι]
    change (∂Δ[n]).ι ≫ sq.lift ≫ pullback.snd _ _ = _
    rw [sq.fac_left_assoc, pullback.lift_snd]
  · apply (cancel_mono (vComp y).ι).1
    rw [Category.assoc, (vComp y).fromPreimage_ι, ← Category.assoc, Subcomplex.lift_ι, hl'p,
      const_comp]
    exact congrArg SSet.const hy'.symm

end Restrict

section PtLoop

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel

lemma ptCircle_zero (c : (ptCircle.{u}.obj (op ⦋0⦌)).X) :
    c = (ptCircle.{u}.obj (op ⦋0⦌)).point := by
  rcases c with ⟨c⟩
  exact congrArg ULift.up (Subsingleton.elim (α := Fin 1) c _)

/-- **A family `C → K` sends every vertex of every simplex to the basepoint** (the circle has a
single vertex). -/
lemma mapFam_vertex {K : PtSSet.{u}} {m : SimplexCategory} (φ : MapFam ptCircle K m)
    (k : SimplexCategoryᵒᵖ) (α : k.unop ⟶ m) (c : (ptCircle.obj k).X) (f : ⦋0⦌ ⟶ k.unop) :
    (K.map f.op).toFun ((φ.app k α).toFun c) = (K.obj (op ⦋0⦌)).point := by
  rw [← φ.nat f.op α c, ptCircle_zero ((ptCircle.map f.op).toFun c)]
  exact (φ.app _ _).map_point

variable {X Y : PtSSet.{u}} (P : X ⟶ Y)

/-- The basepoint of `Y` as a vertex of the underlying simplicial set. -/
abbrev bpt (Y : PtSSet.{u}) : (toSSet.obj Y) _⦋0⦌ := (Y.obj (op ⦋0⦌)).point

lemma bpt_mem_vComp : bpt Y ∈ (vComp (bpt Y)).obj (op ⦋0⦌) := fun f =>
  (Y.map f.op).map_point

lemma bpt_mem_preimage :
    bpt X ∈ ((vComp (bpt Y)).preimage (toSSet.map P)).obj (op ⦋0⦌) := fun f => by
  change (Y.map f.op).toFun ((P.app _).toFun (X.obj _).point) = _
  rw [(P.app _).map_point, (Y.map f.op).map_point]

/-- The vertex component of the base, pointed. -/
noncomputable abbrev Y₀ (Y : PtSSet.{u}) : PtSSet.{u} :=
  ofSSet (vComp (bpt Y) : SSet.{u}) ⟨bpt Y, bpt_mem_vComp⟩

/-- Its preimage in the source, pointed. -/
noncomputable abbrev X₀ : PtSSet.{u} :=
  ofSSet ((vComp (bpt Y)).preimage (toSSet.map P) : SSet.{u}) ⟨bpt X, bpt_mem_preimage P⟩

section Incl

variable {K : PtSSet.{u}} (S : (toSSet.obj K).Subcomplex) (hz : bpt K ∈ S.obj (op ⦋0⦌))

/-- The inclusion of a pointed subcomplex. -/
noncomputable def jS : ofSSet (S : SSet.{u}) ⟨bpt K, hz⟩ ⟶ K :=
  liftHom ((ofSSetIso _ _).hom ≫ S.ι) (fun n => (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.point_eq K n).symm)

/-- The inverse on loop families, for a subcomplex containing every simplex with all vertices at
the basepoint. -/
noncomputable def jSInv
    (hS : ∀ (k : SimplexCategoryᵒᵖ) (σ : (toSSet.obj K).obj k),
      (∀ f : ⦋0⦌ ⟶ k.unop, (K.map f.op).toFun σ = bpt K) → σ ∈ S.obj k) :
    mapObj ptCircle K ⟶ mapObj ptCircle (ofSSet (S : SSet.{u}) ⟨bpt K, hz⟩) where
  app m := ⟨fun φ =>
    { app := fun k α => ⟨fun c => ⟨(φ.app k α).toFun c, hS k _ (mapFam_vertex φ k α c)⟩,
        Subtype.ext ((φ.app k α).map_point.trans (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.point_eq K k))⟩
      nat := fun θ α a => Subtype.ext (φ.nat θ α a) }, by
    apply MapFam.ext; funext k α
    apply Pointed.Hom.ext; funext c
    exact Subtype.ext (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.point_eq K k)⟩
  naturality m m' ρ := rfl

theorem isIso_mapObjMap_jS
    (hS : ∀ (k : SimplexCategoryᵒᵖ) (σ : (toSSet.obj K).obj k),
      (∀ f : ⦋0⦌ ⟶ k.unop, (K.map f.op).toFun σ = bpt K) → σ ∈ S.obj k) :
    IsIso (mapObjMap (A := ptCircle) (jS S hz)) :=
  ⟨⟨jSInv S hz hS, by
    ext m φ
    rfl, by
    ext m φ
    rfl⟩⟩

end Incl

/-- The inclusion of the preimage. -/
noncomputable def jX : X₀ P ⟶ X := jS _ (bpt_mem_preimage P)

/-- The inclusion of the vertex component. -/
noncomputable def jY (Y : PtSSet.{u}) : Y₀ Y ⟶ Y := jS _ bpt_mem_vComp

/-- The restriction of `P`. -/
noncomputable def p₀ : X₀ P ⟶ Y₀ Y :=
  liftHom ((ofSSetIso _ _).hom ≫ pRes (toSSet.map P) (bpt Y) ≫ (ofSSetIso _ _).inv)
    (fun n => Subtype.ext (by
      change (P.app n).toFun ((X.map (toZero n)).toFun (X.obj _).point) =
        (Y.map (toZero n)).toFun (Y.obj _).point
      have h := congrFun (congrArg Pointed.Hom.toFun (P.naturality (toZero n)))
        (X.obj (op ⦋0⦌)).point
      exact h.trans (congrArg (Y.map (toZero n)).toFun (P.app _).map_point)))

lemma jX_comp : jX P ≫ P = p₀ P ≫ jY Y := by
  apply ext_of_toSSet
  rw [Functor.map_comp, Functor.map_comp, jX, jY, p₀, jS, jS]
  erw [toSSet_map_liftHom, toSSet_map_liftHom, toSSet_map_liftHom]
  simp only [Category.assoc, Iso.inv_hom_id_assoc]
  rw [(vComp (bpt Y)).fromPreimage_ι]

open SSet.modelCategoryQuillen in
lemma p₀_rlp_I (hP : SSet.modelCategoryQuillen.J.rlp (toSSet.map P))
    (hF : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (terminal.from (pullback (SSet.yonedaEquiv.symm (bpt Y)) (toSSet.map P)))) :
    SSet.modelCategoryQuillen.I.rlp (toSSet.map (p₀ P)) := by
  rw [p₀]
  erw [toSSet_map_liftHom]
  exact I.rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso I _)
    (I.rlp.comp_mem _ _ (pRes_rlp_I _ _ hP hF) (MorphismProperty.rlp_of_isIso I _))


instance isIso_mapObjMap_jY : IsIso (mapObjMap (A := ptCircle) (jY Y)) :=
  isIso_mapObjMap_jS _ _ fun _ _ h => h

instance isIso_mapObjMap_jX : IsIso (mapObjMap (A := ptCircle) (jX P)) :=
  isIso_mapObjMap_jS _ _ fun k σ h f => by
    change (Y.map f.op).toFun ((P.app k).toFun σ) = _
    have hn := congrFun (congrArg Pointed.Hom.toFun (P.naturality f.op)) σ
    exact hn.symm.trans ((congrArg (P.app _).toFun (h f)).trans (P.app _).map_point)

lemma stdSimplex_zero_subsingleton (k : SimplexCategoryᵒᵖ) (a b : (Δ[0] : SSet.{u}).obj k) :
    a = b := by
  induction k using Opposite.rec with | op k =>
  exact SSet.yonedaEquiv.symm.injective (stdSimplex.isTerminalObj₀.hom_ext _ _)

/-- The point, as a pointed simplicial set. -/
noncomputable abbrev ptA : PtSSet.{u} := ofSSet (Δ[0] : SSet.{u}) (SSet.yonedaEquiv (𝟙 _))

/-- The basepoint of the circle. -/
noncomputable def iC : ptA.{u} ⟶ ptCircle.{u} :=
  liftHom ((ofSSetIso _ _).hom ≫ SSet.const (bpt ptCircle)) (fun n => (StableAdams.GammaSpaceHomotopyTheory.PointedSimplicialSetModel.PointedModel.point_eq ptCircle.{u} n).symm)

lemma mono_iC : Mono (toSSet.map iC.{u}) := by
  rw [iC]
  erw [toSSet_map_liftHom]
  rw [NatTrans.mono_iff_mono_app]
  intro n
  rw [CategoryTheory.mono_iff_injective]
  intro a b _
  exact stdSimplex_zero_subsingleton n a b

/-- `M(*, K)` is a point: every map out of the point is an isomorphism on mapping objects. -/
noncomputable def ptInv {K L : PtSSet.{u}} : mapObj ptA.{u} L ⟶ mapObj ptA.{u} K where
  app m := ⟨fun _ => MapFam.const _, rfl⟩
  naturality m m' ρ := rfl

lemma mapFam_ptA_eq_const {K : PtSSet.{u}} {m : SimplexCategory} (φ : MapFam ptA.{u} K m) :
    φ = MapFam.const m := by
  ext k α c
  obtain rfl : c = (ptA.{u}.obj k).point := stdSimplex_zero_subsingleton k _ _
  exact (φ.app k α).map_point

instance isIso_mapObjMap_ptA {K L : PtSSet.{u}} (g : K ⟶ L) : IsIso (mapObjMap (A := ptA.{u}) g) :=
  ⟨⟨ptInv, NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun φ =>
      (mapFam_ptA_eq_const _).trans (mapFam_ptA_eq_const φ).symm)),
    NatTrans.ext (funext fun _ => Pointed.Hom.ext (funext fun φ =>
      (mapFam_ptA_eq_const _).trans (mapFam_ptA_eq_const φ).symm))⟩⟩

open SSet.modelCategoryQuillen in
/-- **`M(C, P)` is a trivial fibration** when `P` is a Kan fibration whose fiber over the
basepoint is weakly contractible: the circle has one vertex, so loop families only see the
vertex component, over which `P` is trivial. -/
theorem mapObjMap_rlp_I (hP : SSet.modelCategoryQuillen.J.rlp (toSSet.map P))
    (hF : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (terminal.from (pullback (SSet.yonedaEquiv.symm (bpt Y)) (toSSet.map P)))) :
    SSet.modelCategoryQuillen.I.rlp (toSSet.map (mapObjMap (A := ptCircle) P)) := by
  have h0 := p₀_rlp_I P hP hF
  have hpp := (ppow_rlp iC (p₀ P) mono_iC (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_rlp_J _ h0)).2
    (Or.inr (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ h0))
  have hM : SSet.modelCategoryQuillen.I.rlp (toSSet.map (mapObjMap (A := ptCircle) (p₀ P))) := by
    rw [← ppow_snd iC (p₀ P), Functor.map_comp]
    exact I.rlp.comp_mem _ _ hpp (MorphismProperty.rlp_of_isIso I _)
  have e : mapObjMap (A := ptCircle) P = inv (mapObjMap (A := ptCircle) (jX P)) ≫
      mapObjMap (A := ptCircle) (p₀ P) ≫ mapObjMap (A := ptCircle) (jY Y) := by
    rw [IsIso.eq_inv_comp]
    change mapObjMap (A := ptCircle) (jX P ≫ P) = mapObjMap (A := ptCircle) (p₀ P ≫ jY Y)
    rw [jX_comp]
  rw [e, Functor.map_comp, Functor.map_comp]
  exact I.rlp.comp_mem _ _ (MorphismProperty.rlp_of_isIso I _)
    (I.rlp.comp_mem _ _ hM (MorphismProperty.rlp_of_isIso I _))

end PtLoop

section Spectrum

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback

lemma bpt_toSimplicialPointed (Y : PointedSSet.{0}) :
    SSet.yonedaEquiv.symm (bpt (PointedSSet.toSimplicialPointed.obj Y)) = Y.hom := by
  apply SSet.yonedaEquiv.injective
  rw [Equiv.apply_symm_apply]
  have h := SSet.yonedaEquiv_comp (𝟙 (Δ[0] : SSet.{0})) Y.hom
  rw [Category.id_comp] at h
  exact (congrArg (Y.hom.app _) (stdSimplex_zero_subsingleton _ _ _)).trans h.symm

section

attribute [local instance high] CategoryTheory.CategoryStruct.toQuiver

open SSet.modelCategoryQuillen in
/-- **`Ωs` of a Kan fibration with weakly contractible basepoint fiber is a trivial
fibration**, over an arbitrary (not necessarily Kan) base. -/
theorem Ωs_map_rlp_I {X Y : PointedSSet.{0}} (p : X ⟶ Y)
    (hp : SSet.modelCategoryQuillen.J.rlp p.right)
    (hF : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (terminal.from (pullback Y.hom p.right))) :
    SSet.modelCategoryQuillen.I.rlp (Ωs.map p).right := by
  have hM := mapObjMap_rlp_I (PointedSSet.toSimplicialPointed.map p) hp
    (by rw [show SSet.yonedaEquiv.symm (bpt (PointedSSet.toSimplicialPointed.obj Y)) = Y.hom from
      bpt_toSimplicialPointed Y]; exact hF)
  haveI : IsIso (theta X) := ⟨⟨thetaInv X, theta_thetaInv X, thetaInv_theta X⟩⟩
  haveI : IsIso (theta Y) := ⟨⟨thetaInv Y, theta_thetaInv Y, thetaInv_theta Y⟩⟩
  have e : (Ωs.map p).right = theta X ≫ StableAdams.GammaSpaceHomotopyTheory.PtSSet.toSSet.map
      (StableAdams.GammaSpaceHomotopyTheory.PtSSet.mapObjMap (A := StableAdams.GammaSpaceHomotopyTheory.ptCircle)
        (PointedSSet.toSimplicialPointed.map p)) ≫ inv (theta Y) := by
    rw [← Category.assoc, ← theta_natural, Category.assoc, IsIso.hom_inv_id, Category.comp_id]
  rw [e]
  exact SSet.modelCategoryQuillen.I.rlp.comp_mem _ _
    (MorphismProperty.rlp_of_isIso SSet.modelCategoryQuillen.I _)
    (SSet.modelCategoryQuillen.I.rlp.comp_mem _ _ hM
      (MorphismProperty.rlp_of_isIso SSet.modelCategoryQuillen.I _))

end

section

attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.KanQuillen.modelCategory

/-- **A homotopy cartesian square with weak right leg has weak left leg** (right properness). -/
theorem weak_of_hc_of_weak_left {A B D P : SSet.{0}} (a : A ⟶ D) (b : B ⟶ D) (pa : P ⟶ A)
    (pb : P ⟶ B) (w : pa ≫ a = pb ≫ b) (ha : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence a)
    (h : IsHomotopyCartesian sSetFact a b pa pb w) : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence pb := by
  have hj : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (fibRepI sSetFact b) :=
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.weakEquivalence_iff _).1 inferInstance
  have hsnd : StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (pullback.snd a (fibRepP sSetFact b)) :=
    StableAdams.GammaSpaceHomotopyTheory.PuncturedCellRetraction.isWeakEquivalence_of_isPullback_fibration (IsPullback.of_hasPullback _ _) ha
  rw [sSetIsHomotopyCartesian_iff] at h
  change StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (comparison sSetFact a b pa pb w) at h
  have e : comparison sSetFact a b pa pb w ≫ pullback.snd a (fibRepP sSetFact b) =
      pb ≫ fibRepI sSetFact b := comparison_snd sSetFact a b pa pb w
  have h2 := h.comp hsnd
  rw [e] at h2
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence.of_comp_left hj h2

end

/-- **`J`-injective maps with weakly contractible basepoint fibers are level trivial
fibrations** (arbitrary target; the final all-component step of the fiber detection). -/
theorem levelT_of_rlp_genJ_of_fiber {E B : SymmetricSpectrum} (q : E ⟶ B) (hq : J.rlp q)
    (hF : ∀ n, StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence
      (terminal.from (pullback ((evSpectrum n).obj B).hom ((evSpectrum n).map q).right))) :
    levelT q := by
  obtain ⟨hl, hc⟩ := (rlp_genJ_iff_hc q).1 hq
  intro n
  have hΩ := Ωs_map_rlp_I ((evSpectrum (n + 1)).map q) (hl (n + 1)) (hF (n + 1))
  have hw := weak_of_hc_of_weak_left _ _ _ _ _
    (StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences _ hΩ) (hc n)
  exact StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts.trivialFibration_of_fibration _ (hl n) hw

end Spectrum

end StableAdams.ConnectiveComplexKTheory.SymStab
