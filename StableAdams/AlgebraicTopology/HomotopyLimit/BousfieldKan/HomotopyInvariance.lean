module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.PathObject
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Measurability.Init
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Fibrant
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree

@[expose] public section

/-!
# Homotopy invariance of the Bousfield–Kan homotopy limit

**Theorem** (`holim_isWeakEquivalence`, BK XI.5.6). Let `J : Type u₁` with `Category.{v₁} J` and
let `f : F ⟶ G` be a map of diagrams `J ⥤ SSet.{w}` of Kan complexes which is objectwise a weak
equivalence (`StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence`: geometric realization is a weak homotopy
equivalence). Then `holim f : holim F ⟶ holim G` is a weak equivalence in `SSet.{max u₁ v₁ w}`.

The proof is K. S. Brown's factorization through the mapping path space, natural in the diagram:
`f = s ≫ r` with `E = F ×_G G^{Δ[1]}`, `q : E ⟶ F` an objectwise trivial fibration with section
`s`, and `r : E ⟶ G` an objectwise Kan fibration (`PathObj.mapPath`). Then `holim q` and
`holim r` are trivial fibrations (`holim_rlp_I`).

## Inputs

Two classical facts of the Kan–Quillen model structure are taken as explicit hypotheses
(`KQInputs`). They are proved, with exactly these statements, as the field
`trivialFibration_of_fibration` of `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts` and
as `StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences`.
Nothing about `holim` is assumed.
-/

noncomputable section

universe w v₁ u₁ t

open CategoryTheory Limits MonoidalCategory MonoidalClosed Opposite Simplicial SSet
  HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory

open SSet.modelCategoryQuillen (I)

namespace StableAdams.EtaleHomotopyType

namespace HoLim

/-- The two classical Kan–Quillen inputs in universe `t`, stated exactly as in
`StableAdams.GammaSpaceHomotopyTheory.KanQuillen`. -/
structure KQInputs : Prop where
  /-- A Kan fibration which is a weak equivalence is a trivial fibration
  (`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.keyFacts`). -/
  trivialFibration_of_fibration : ∀ {X Y : SSet.{t}} (p : X ⟶ Y),
    SSet.modelCategoryQuillen.J.rlp p → SSetW.IsWeakEquivalence p → I.rlp p
  /-- A trivial fibration is a weak equivalence (`StableAdams.GammaSpaceHomotopyTheory.KanQuillen.rlp_I_le_weakEquivalences`). -/
  rlp_I_le_weakEquivalences : I.{t}.rlp ≤ SSetW.weakEquivalences

namespace PathObj

/-- The vertex `V 0` is the monoidal unit. -/
def e₀ : ((V.{t} 0 : Subcomplex _) : SSet.{t}) ≅ 𝟙_ SSet.{t} :=
  (isTerminalV 0).uniqueUpToIso CartesianMonoidalCategory.isTerminalTensorUnit

/-- Evaluation at the vertex `V 0` identifies `ihom (V 0)` with the identity. -/
def u₀ : ihom ((V.{t} 0 : Subcomplex _) : SSet.{t}) ≅ 𝟭 SSet.{t} :=
  (MonoidalClosed.internalHom.mapIso e₀.op).symm ≪≫ (MonoidalClosed.unitNatIso (C := SSet.{t})).symm

/-- The constant path. -/
def cst : 𝟭 SSet.{t} ⟶ ihom (Δ[1] : SSet.{t}) :=
  u₀.inv ≫ res ((isTerminalV 0).from (Δ[1] : SSet.{t}))

/-- Evaluation at the vertex `1`. -/
def ev₁ : ihom (Δ[1] : SSet.{t}) ⟶ 𝟭 SSet.{t} :=
  res (V.{t} 1).ι ≫ res ((isTerminalV 1).from ((V.{t} 0 : Subcomplex _) : SSet.{t})) ≫ u₀.hom

lemma cst_res : cst.{t} ≫ res (V.{t} 0).ι = u₀.inv := by
  rw [cst, Category.assoc, ← res_comp,
    show (V.{t} 0).ι ≫ (isTerminalV 0).from (Δ[1] : SSet.{t}) = 𝟙 _ from
      (isTerminalV 0).hom_ext _ _, res_id, Category.comp_id]

lemma cst_ev₁ : cst.{t} ≫ ev₁ = 𝟙 _ := by
  rw [cst, ev₁, Category.assoc, ← Category.assoc (res _) (res _), ← res_comp,
    ← Category.assoc (res _) (res _), ← res_comp,
    show (isTerminalV 1).from ((V.{t} 0 : Subcomplex _) : SSet.{t}) ≫ (V.{t} 1).ι ≫
      (isTerminalV 0).from (Δ[1] : SSet.{t}) = 𝟙 _ from (isTerminalV 0).hom_ext _ _,
    res_id, Category.id_comp, Iso.inv_hom_id]

end PathObj

open PathObj

section MapPath

variable {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{w}} (f : F ⟶ G)

/-- Restriction of paths in `G` to the vertex `0`. -/
abbrev r₀ : G ⋙ ihom (Δ[1] : SSet.{w}) ⟶ G ⋙ ihom ((V.{w} 0 : Subcomplex _) : SSet.{w}) :=
  Functor.whiskerLeft G (res (V.{w} 0).ι)

/-- `f` followed by the identification of `G` with `G ⋙ ihom (V 0)`. -/
abbrev f₀ : F ⟶ G ⋙ ihom ((V.{w} 0 : Subcomplex _) : SSet.{w}) :=
  f ≫ G.rightUnitor.inv ≫ Functor.whiskerLeft G u₀.inv

/-- **The mapping path space** `E = F ×_G G^{Δ[1]}`. -/
abbrev mapPathSpace : J ⥤ SSet.{w} := pullback (r₀ (G := G)) (f₀ f)

/-- The projection `E ⟶ F`. -/
abbrev mpq : mapPathSpace f ⟶ F := pullback.snd _ _

/-- The section `F ⟶ E`, `x ↦ (x, constant path at f x)`. -/
def mps : F ⟶ mapPathSpace f :=
  pullback.lift (f ≫ G.rightUnitor.inv ≫ Functor.whiskerLeft G cst) (𝟙 F) (by
    refine NatTrans.ext (funext fun a => ?_)
    have h := NatTrans.congr_app cst_res (G.obj a)
    simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc, Category.id_comp] at h ⊢
    rw [h])

/-- The endpoint map `E ⟶ G`. -/
def mpr : mapPathSpace f ⟶ G :=
  pullback.fst _ _ ≫ Functor.whiskerLeft G ev₁ ≫ G.rightUnitor.hom

lemma mps_mpq : mps f ≫ mpq f = 𝟙 F := pullback.lift_snd _ _ _

lemma mps_mpr : mps f ≫ mpr f = f := by
  rw [mpr, mps, ← Category.assoc, pullback.lift_fst]
  refine NatTrans.ext (funext fun a => ?_)
  have h := NatTrans.congr_app cst_ev₁ (G.obj a)
  simp only [NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc, NatTrans.id_app,
    Functor.rightUnitor_inv_app, Functor.rightUnitor_hom_app, Category.id_comp] at h ⊢
  rw [reassoc_of% h, Category.comp_id]

variable [hF : ∀ a, KanComplex (F.obj a)] [hG : ∀ a, KanComplex (G.obj a)]
include hF hG

omit hF hG in
lemma isPullback_app (a : J) :
    IsPullback ((pullback.fst (r₀ (G := G)) (f₀ f)).app a) ((mpq f).app a)
      ((res (V.{w} 0).ι).app (G.obj a)) ((f₀ f).app a) :=
  (IsPullback.of_hasPullback (r₀ (G := G)) (f₀ f)).map ((evaluation J SSet.{w}).obj a)

/-- The projection `E ⟶ F` is objectwise a trivial fibration. -/
lemma rlp_I_mpq (a : J) : I.rlp ((mpq f).app a) :=
  (mapPath (G.obj a) ((f₀ f).app a) _ _ (isPullback_app f a)).1

/-- The endpoint map `E ⟶ G` is objectwise a Kan fibration. -/
lemma rlp_J_mpr (a : J) : SSet.modelCategoryQuillen.J.rlp ((mpr f).app a) := by
  have h := (mapPath (G.obj a) ((f₀ f).app a) _ _ (isPullback_app f a)).2
  have e : (mpr f).app a = ((pullback.fst (r₀ (G := G)) (f₀ f)).app a ≫
      (res (V.{w} 1).ι).app (G.obj a)) ≫
      ((res ((isTerminalV 1).from ((V.{w} 0 : Subcomplex _) : SSet.{w})) ≫ u₀.hom).app
        (G.obj a)) := by
    simp only [mpr, ev₁, NatTrans.comp_app, Functor.whiskerLeft_app, Category.assoc,
      Functor.rightUnitor_hom_app]
    erw [Category.comp_id]
  rw [e]
  have : IsIso ((isTerminalV 1).from ((V.{w} 0 : Subcomplex _) : SSet.{w})) :=
    isIso_of_isTerminal (isTerminalV 0) (isTerminalV 1) _
  have : IsIso ((res ((isTerminalV 1).from ((V.{w} 0 : Subcomplex _) : SSet.{w})) ≫
      u₀.hom).app (G.obj a)) := by
    have e' : (res ((isTerminalV 1).from ((V.{w} 0 : Subcomplex _) : SSet.{w})) ≫ u₀.hom).app
        (G.obj a) = ((MonoidalClosed.internalHom.mapIso
          (asIso ((isTerminalV 1).from ((V.{w} 0 : Subcomplex _) : SSet.{w}))).op ≪≫ u₀).app
            (G.obj a)).hom := rfl
    rw [e']
    exact Iso.isIso_hom _
  exact MorphismProperty.comp_mem _ _ _ h (MorphismProperty.rlp_of_isIso _ _)

end MapPath

/-! ### The invariance theorem -/

variable {J : Type u₁} [Category.{v₁} J] {F G : J ⥤ SSet.{w}}

/-- **Homotopy invariance of `holim`** (BK XI.5.6). A map of diagrams of Kan complexes which is
objectwise a weak equivalence induces a weak equivalence of homotopy limits. -/
theorem holim_isWeakEquivalence (hw : KQInputs.{w})
    (hbig : I.{max u₁ v₁ w}.rlp ≤ SSetW.weakEquivalences)
    (f : F ⟶ G) [∀ a, KanComplex (F.obj a)] [∀ a, KanComplex (G.obj a)]
    (hf : ∀ a, SSetW.IsWeakEquivalence (f.app a)) :
    SSetW.IsWeakEquivalence ((holim J).map f) := by
  have hqw : ∀ a, SSetW.IsWeakEquivalence ((mpq f).app a) := fun a =>
    hw.rlp_I_le_weakEquivalences _ (rlp_I_mpq f a)
  have hsw : ∀ a, SSetW.IsWeakEquivalence ((mps f).app a) := fun a => by
    refine SSetW.IsWeakEquivalence.of_comp_left (hqw a) ?_
    rw [← NatTrans.comp_app, mps_mpq]
    exact SSetW.isWeakEquivalence_id _
  have hrw : ∀ a, SSetW.IsWeakEquivalence ((mpr f).app a) := fun a => by
    refine SSetW.IsWeakEquivalence.of_comp_right (hsw a) ?_
    rw [← NatTrans.comp_app, mps_mpr]
    exact hf a
  have hrI : ∀ a, I.rlp ((mpr f).app a) := fun a =>
    hw.trivialFibration_of_fibration _ (rlp_J_mpr f a) (hrw a)
  have hQ : SSetW.IsWeakEquivalence ((holim J).map (mpq f)) :=
    hbig _ (holim_rlp_I _ (rlp_I_mpq f))
  have hR : SSetW.IsWeakEquivalence ((holim J).map (mpr f)) :=
    hbig _ (holim_rlp_I _ hrI)
  have hS : SSetW.IsWeakEquivalence ((holim J).map (mps f)) := by
    refine SSetW.IsWeakEquivalence.of_comp_left hQ ?_
    rw [← CategoryTheory.Functor.map_comp, mps_mpq, CategoryTheory.Functor.map_id]
    exact SSetW.isWeakEquivalence_id _
  rw [← mps_mpr f, CategoryTheory.Functor.map_comp]
  exact hS.comp hR

end HoLim

end StableAdams.EtaleHomotopyType
