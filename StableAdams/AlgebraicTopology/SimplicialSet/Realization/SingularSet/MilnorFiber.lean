module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.HomotopySequence
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.PiZero
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.Contractible
import StableAdams.AlgebraicTopology.SimplicialSet.KanFibration.PathFibration
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.TrivialFibration
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.GammaSpace.Special.Realization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.KanFibration
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Singular complexes of realizations: fibres and contractibility

* `fibreIso p b y hy : Sing |fibre p b| ≅ fibre (Sing |p|) y` for a singular vertex `y` at the
  point `vertex b`: a singular simplex of `|E|` lying over the constant simplex is a singular
  simplex of the topological fibre `|fibre p b|` (`Serre.QuillenFibre.fibreHomeo`).
* `fibreMap_unit_eq`: the map of fibres induced by the unit square of `p` is the unit of the
  fibre followed by `fibreIso`.
* `subsingleton_π_sing_of_rlp_I`: the singular complex of the realization of a contractible Kan
  complex has trivial homotopy sets.
-/

open CategoryTheory Limits MonoidalCategory Simplicial HomotopicalAlgebra Opposite

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

namespace KanQuillen

open SSet SSet.modelCategoryQuillen RealizationPiZero

namespace Milnor

instance kanComplex_toTop_toSSet (X : SSet.{u}) :
    KanComplex ((SSet.toTop ⋙ TopCat.toSSet).obj X) :=
  inferInstanceAs (KanComplex (TopCat.toSSet.obj (SSet.toTop.obj X)))

instance kanComplex_id_obj (X : SSet.{u}) [KanComplex X] : KanComplex ((𝟭 SSet.{u}).obj X) :=
  inferInstanceAs (KanComplex X)

/-! ### Constant maps -/

lemma toTop_const_eq {X Y : SSet.{u}} (y : Y _⦋0⦌) (a : |X|) :
    SSet.toTop.map (SSet.const y : X ⟶ Y) a = vertex y := by
  rw [const_eq_comp, Functor.map_comp, ConcreteCategory.comp_apply]
  have hv : SSet.toTop.map (PtSSet.toStdZero X) a =
      vertex (stdSimplex.obj₀Equiv.{u}.symm 0) := Subsingleton.elim _ _
  rw [hv, ← vertex_naturality]
  congr 1
  exact const_app_zero y _

/-! ### The singular complex of a point -/

lemma rlp_I_toSSet_of_unique (Y : TopCat.{u}) [Unique Y] (q : TopCat.toSSet.obj Y ⟶ Δ[0]) :
    I.rlp q := by
  have hs : ∀ n, Subsingleton ((TopCat.toSSet.obj Y).obj n) := fun n =>
    (TopCat.toSSetObjEquiv Y n).subsingleton
  refine rlp_I_of_boundary fun n => ⟨fun {t b} sq => ?_⟩
  let l : Δ[n] ⟶ TopCat.toSSet.obj Y :=
    yonedaEquiv.symm ((TopCat.toSSetObjEquiv Y _).symm (ContinuousMap.const _ default))
  refine ⟨⟨{ l := l
             fac_left := ?_
             fac_right := stdSimplex.isTerminalObj₀.hom_ext _ _ }⟩⟩
  ext m a
  exact (hs m).elim _ _

lemma subsingleton_π_toSSet_of_unique (Y : TopCat.{u}) [Unique Y] (n : ℕ)
    (y : (TopCat.toSSet.obj Y) _⦋0⦌) : Subsingleton (KanCx.π (TopCat.toSSet.obj Y) n y) :=
  subsingleton_π_of_rlp_I (rlp_I_toSSet_of_unique Y (stdSimplex.isTerminalObj₀.from _)) n y

/-- A `KanW` map into a Kan complex with trivial homotopy sets has a source with trivial homotopy
sets. -/
lemma subsingleton_π_of_kanW {A B : SSet.{u}} [KanComplex A] [KanComplex B] {f : A ⟶ B}
    (hf : KanW f) (hB : ∀ (n : ℕ) (b : B _⦋0⦌), Subsingleton (KanCx.π B n b)) (n : ℕ)
    (a : A _⦋0⦌) : Subsingleton (KanCx.π A n a) := by
  obtain _ | n := n
  · have : Subsingleton B.π₀ := (π0Equiv (f.app _ a)).symm.subsingleton
    have : Subsingleton A.π₀ := hf.1.1.subsingleton
    exact (π0Equiv a).subsingleton
  · exact (hf.2 n a).1.subsingleton

/-- **Contractible Kan complexes have contractible singular realizations.** -/
lemma subsingleton_π_sing_of_rlp_I {G : SSet.{u}} (hp : I.rlp (stdSimplex.isTerminalObj₀.from G))
    (n : ℕ) (z : (TopCat.toSSet.obj |G|) _⦋0⦌) :
    Subsingleton (KanCx.π (TopCat.toSSet.obj |G|) n z) := by
  have hW := isWeakEquivalence_of_rlp_I _ hp
  have hK := (kanW_sing_iff (SSet.toTop.map (stdSimplex.isTerminalObj₀.from G))).2 hW
  exact subsingleton_π_of_kanW hK (subsingleton_π_toSSet_of_unique _) n z

/-! ### The singular fibre comparison -/

section FibreIso

variable {E B : SSet.{u}} (p : E ⟶ B) (b : B _⦋0⦌)
  (y : (TopCat.toSSet.obj |B|) _⦋0⦌) (hy : TopCat.toSSetObj₀Equiv y = vertex b)

/-- `Sing |fibre p b| ⟶ Sing |E|`. -/
noncomputable abbrev singFibreι : TopCat.toSSet.obj |(fibre p b : SSet.{u})| ⟶ TopCat.toSSet.obj |E| :=
  TopCat.toSSet.map (SSet.toTop.map (fibre p b).ι)

instance mono_singFibreι : Mono (singFibreι p b) := by
  have hinj : Function.Injective (SSet.toTop.map (fibre p b).ι) :=
    (StableAdams.GammaSpaceHomotopyTheory.ClosedMono.isClosedEmbedding_toTop_map (fibre p b).ι).injective
  refine (NatTrans.mono_iff_mono_app _).2 fun n => ?_
  rw [mono_iff_injective]
  intro a a' haa
  apply (TopCat.toSSetObjEquiv _ n).injective
  ext t
  have := congrArg (fun z => TopCat.toSSetObjEquiv _ n z t) haa
  exact hinj this

lemma toSSetObjEquiv_const_app {Y : TopCat.{u}} (y : (TopCat.toSSet.obj Y) _⦋0⦌) {K : SSet.{u}}
    (k : SimplexCategory) (z : K.obj (op k)) (t : Convexity.StdSimplex ℝ (Fin (k.len + 1))) :
    TopCat.toSSetObjEquiv _ (op k) ((SSet.const y : K ⟶ TopCat.toSSet.obj Y).app (op k) z) t =
      TopCat.toSSetObj₀Equiv y := by
  change TopCat.toSSetObjEquiv _ (op k) ((TopCat.toSSet.obj Y).map (k.const ⦋0⦌ 0).op y) t = _
  rw [TopCat.toSSetObjEquiv_naturality_apply, TopCat.toSSetObj₀Equiv_apply]
  congr 1
  exact Subsingleton.elim _ _

include hy in
lemma range_singFibreι :
    Subcomplex.range (singFibreι p b) = fibre (TopCat.toSSet.map (SSet.toTop.map p)) y := by
  ext n σ
  induction n using Opposite.rec with | op k => ?_
  constructor
  · rintro ⟨τ, rfl⟩
    rw [mem_fibre_iff]
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext t
    refine (Serre.QuillenFibre.toTop_map_comp_apply' (fibre p b).ι p
      (TopCat.toSSetObjEquiv _ _ τ t)).trans ?_
    rw [fibre_ι_comp, toTop_const_eq, toSSetObjEquiv_const_app, hy]
  · intro hσ
    have hs : ∀ t, SSet.toTop.map p (TopCat.toSSetObjEquiv _ _ σ t) = vertex b := fun t => by
      have := congrArg (fun z => TopCat.toSSetObjEquiv _ _ z t) ((mem_fibre_iff y σ).1 hσ)
      exact this.trans (by rw [toSSetObjEquiv_const_app, hy])
    refine ⟨(TopCat.toSSetObjEquiv _ _).symm
      ⟨fun t => (Serre.QuillenFibre.fibreHomeo p b).symm ⟨_, hs t⟩,
        (Serre.QuillenFibre.fibreHomeo p b).symm.continuous.comp
          ((TopCat.toSSetObjEquiv _ _ σ).continuous.subtype_mk hs)⟩, ?_⟩
    apply (TopCat.toSSetObjEquiv _ _).injective
    ext t
    change SSet.toTop.map (fibre p b).ι ((Serre.QuillenFibre.fibreHomeo p b).symm ⟨_, hs t⟩) = _
    rw [← Serre.QuillenFibre.fibreHomeo_apply, Homeomorph.apply_symm_apply]

/-- **The singular fibre comparison** `Sing |fibre p b| ≅ fibre (Sing |p|) y`. -/
noncomputable def fibreIso :
    TopCat.toSSet.obj |(fibre p b : SSet.{u})| ≅
      (fibre (TopCat.toSSet.map (SSet.toTop.map p)) y : SSet.{u}) :=
  asIso (Subcomplex.toRange (singFibreι p b)) ≪≫ Subcomplex.eqToIso (range_singFibreι p b y hy)

@[reassoc (attr := simp)]
lemma fibreIso_hom_ι :
    (fibreIso p b y hy).hom ≫ (fibre (TopCat.toSSet.map (SSet.toTop.map p)) y).ι =
      singFibreι p b := rfl

end FibreIso

/-! ### The unit on fibres -/

section UnitFibre

variable {E B : SSet.{u}} (p : E ⟶ B)

instance fibration_sing [Fibration p] : Fibration (TopCat.toSSet.map (SSet.toTop.map p)) :=
  Serre.fibration_toSSet_toTop p

instance fibration_sing' [Fibration p] : Fibration ((SSet.toTop ⋙ TopCat.toSSet).map p) :=
  Serre.fibration_toSSet_toTop p

/-- The unit square of `p`. -/
lemma unit_square : sSetTopAdj.unit.app E ≫ TopCat.toSSet.map (SSet.toTop.map p) =
    p ≫ sSetTopAdj.unit.app B :=
  (sSetTopAdj.unit.naturality p).symm

lemma vertex_unit_base (e : E _⦋0⦌) :
    TopCat.toSSetObj₀Equiv ((TopCat.toSSet.map (SSet.toTop.map p)).app _
      ((sSetTopAdj.unit.app E).app _ e)) = vertex (p.app _ e) :=
  (vertex_naturality p e).symm

lemma fibreMap_unit_eq (e : E _⦋0⦌) :
    fibreMap p e (TopCat.toSSet.map (SSet.toTop.map p)) (unit_square p) =
      sSetTopAdj.unit.app (fibre p (p.app _ e) : SSet.{u}) ≫
        (fibreIso p (p.app _ e) _ (vertex_unit_base p e)).hom := by
  rw [← cancel_mono (fibre _ _).ι, fibreMap_ι, Category.assoc, fibreIso_hom_ι]
  exact sSetTopAdj.unit.naturality (fibre p (p.app _ e)).ι

lemma bijective_mapπ_congr {X Y : SSet.{u}} [KanComplex X] [KanComplex Y] {n : ℕ} {f g : X ⟶ Y}
    (hfg : f = g) {x : X _⦋0⦌} {y : Y _⦋0⦌} (h : f.app _ x = y) :
    Function.Bijective (KanCx.mapπ (n := n) f h) ↔
      Function.Bijective (KanCx.mapπ (n := n) g (hfg ▸ h)) := by
  subst hfg; rfl

variable [Fibration p]

/-- **The unit on fibres**: the fibre map of the unit square is bijective on `π n` as soon as the
unit of the fibre is. -/
theorem bijective_mapπ_fibreMap_unit (e : E _⦋0⦌) (n : ℕ)
    (h : Function.Bijective (KanCx.mapπ (n := n) (sSetTopAdj.unit.app (fibre p (p.app _ e) : SSet.{u}))
      (rfl : _ = (sSetTopAdj.unit.app _).app _ (fibreBase p e)))) :
    Function.Bijective (KanCx.mapπ (n := n)
      (fibreMap p e (TopCat.toSSet.map (SSet.toTop.map p)) (unit_square p))
      (fibreMap_app_fibreBase (unit_square p))) := by
  rw [bijective_mapπ_congr (fibreMap_unit_eq p e)]
  have h2 : (fibreIso p (p.app _ e) _ (vertex_unit_base p e)).hom.app _
      ((sSetTopAdj.unit.app (fibre p (p.app _ e) : SSet.{u})).app _ (fibreBase p e)) =
        fibreBase (TopCat.toSSet.map (SSet.toTop.map p)) ((sSetTopAdj.unit.app E).app _ e) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app (fibreMap_unit_eq p e) _) _).symm.trans
      (fibreMap_app_fibreBase (unit_square p))
  have hc : KanCx.mapπ (n := n) (sSetTopAdj.unit.app (fibre p (p.app _ e) : SSet.{u}) ≫
      (fibreIso p (p.app _ e) _ (vertex_unit_base p e)).hom)
      ((fibreMap_unit_eq p e) ▸ (fibreMap_app_fibreBase (unit_square p))) =
      KanCx.mapπ (fibreIso p (p.app _ e) _ (vertex_unit_base p e)).hom h2 ∘
        KanCx.mapπ (sSetTopAdj.unit.app (fibre p (p.app _ e) : SSet.{u})) rfl := by
    funext a
    exact (mapπ_comp_apply _ _ rfl h2 _ a).symm
  rw [hc]
  exact (bijective_mapπ_of_iso _ h2).comp h

end UnitFibre

end Milnor

end KanQuillen

end StableAdams.GammaSpaceHomotopyTheory
