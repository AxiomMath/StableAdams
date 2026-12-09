module

public import StableAdams.AlgebraicTopology.SimplicialSet.Retractive.Cofiber
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CollapsedFiniteUnion
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SerreFibration.Preimage
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite Topology Set
open StableAdams.SimplicialSpaceRealization StableAdams.ArithmeticFractureSquare.RetBar StableAdams.ArithmeticFractureSquare.NDR StableAdams.ArithmeticFractureSquare.StrictFibreGluing
open StableAdams.RetractiveCofiber.RetractiveSpanBar
noncomputable section
set_option maxHeartbeats 1200000
namespace StableAdams.RetractiveCofiber.OrdinarySpanFibre

variable {L E : Ret (Δ[0] : SSet.{0})} (i : L ⟶ E)

def pushoutRealizedDesc {Y : TopCat.{0}}
    (a : SSet.toTop.obj E.E ⟶ Y) (b : SSet.toTop.obj (Δ[0] : SSet.{0}) ⟶ Y)
    (h : SSet.toTop.map i.f ≫ a = SSet.toTop.map L.p ≫ b) :
    SSet.toTop.obj (strictPushout i).E ⟶ Y :=
  (sSetTopAdj.homEquiv _ _).symm
    (pushout.desc (sSetTopAdj.homEquiv _ _ a) (sSetTopAdj.homEquiv _ _ b) (by
      rw [← sSetTopAdj.homEquiv_naturality_left,
        ← sSetTopAdj.homEquiv_naturality_left, h]))

theorem pushoutRealizedDesc_left {Y : TopCat.{0}}
    (a : SSet.toTop.obj E.E ⟶ Y) (b : SSet.toTop.obj (Δ[0] : SSet.{0}) ⟶ Y)
    (h : SSet.toTop.map i.f ≫ a = SSet.toTop.map L.p ≫ b) :
    SSet.toTop.map (strictLeft i).f ≫ pushoutRealizedDesc i a b h = a := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [sSetTopAdj.homEquiv_naturality_left]
  unfold pushoutRealizedDesc
  erw [Equiv.apply_symm_apply, pushout.inl_desc]

theorem pushoutRealizedDesc_base {Y : TopCat.{0}}
    (a : SSet.toTop.obj E.E ⟶ Y) (b : SSet.toTop.obj (Δ[0] : SSet.{0}) ⟶ Y)
    (h : SSet.toTop.map i.f ≫ a = SSet.toTop.map L.p ≫ b) :
    SSet.toTop.map (strictBase i).f ≫ pushoutRealizedDesc i a b h = b := by
  apply (sSetTopAdj.homEquiv _ _).injective
  rw [sSetTopAdj.homEquiv_naturality_left]
  unfold pushoutRealizedDesc
  erw [Equiv.apply_symm_apply, pushout.inr_desc]
  rfl

theorem pushoutRealized_hom_ext {Y : TopCat.{0}}
    {a b : SSet.toTop.obj (strictPushout i).E ⟶ Y}
    (hl : SSet.toTop.map (strictLeft i).f ≫ a = SSet.toTop.map (strictLeft i).f ≫ b)
    (hr : SSet.toTop.map (strictBase i).f ≫ a = SSet.toTop.map (strictBase i).f ≫ b) : a = b := by
  apply (sSetTopAdj.homEquiv _ _).injective
  apply pushout.hom_ext
  · erw [← sSetTopAdj.homEquiv_naturality_left,
      ← sSetTopAdj.homEquiv_naturality_left]
    exact congrArg (sSetTopAdj.homEquiv _ _) hl
  · erw [← sSetTopAdj.homEquiv_naturality_left,
      ← sSetTopAdj.homEquiv_naturality_left]
    exact congrArg (sSetTopAdj.homEquiv _ _) hr

def nativeCollapseCarrier : Set (SSet.toTop.obj E.E) := Set.range (SSet.toTop.map i.f)

abbrev nativeCollapse := pushP (collapseAttach (SSet.toTop.obj E.E) (nativeCollapseCarrier i))

def pushoutToCollapse : SSet.toTop.obj (strictPushout i).E ⟶ TopCat.of (nativeCollapse i) :=
  pushoutRealizedDesc i (TopCat.ofHom (Pushout.inB _))
    (TopCat.ofHom (ContinuousMap.const _ (Pushout.inX _ PUnit.unit))) (by
      apply TopCat.hom_ext
      apply ContinuousMap.ext
      intro x
      exact Pushout.inB_eq_inX (f := collapseAttach _ (nativeCollapseCarrier i))
        ⟨SSet.toTop.map i.f x, ⟨x, rfl⟩⟩)

theorem pushoutToCollapse_left :
    SSet.toTop.map (strictLeft i).f ≫ pushoutToCollapse i = TopCat.ofHom (Pushout.inB _) :=
  pushoutRealizedDesc_left _ _ _ _

theorem pushoutToCollapse_base :
    SSet.toTop.map (strictBase i).f ≫ pushoutToCollapse i =
      TopCat.ofHom (ContinuousMap.const _ (Pushout.inX _ PUnit.unit)) :=
  pushoutRealizedDesc_base _ _ _ _

def collapseToPushout : C(nativeCollapse i, SSet.toTop.obj (strictPushout i).E) where
  toFun := Pushout.desc (SSet.toTop.map (strictLeft i).f)
    (fun _ => SSet.toTop.map (strictBase i).f (default : SSet.toTop.obj (Δ[0] : SSet.{0}))) (by
      rintro ⟨x, a, rfl⟩
      change SSet.toTop.map (strictLeft i).f (SSet.toTop.map i.f a) = _
      rw [StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply']
      change SSet.toTop.map (i.f ≫ pushout.inl i.f L.p) a = _
      rw [pushout.condition]
      rw [← StableAdams.GammaSpaceHomotopyTheory.Serre.QuillenFibre.toTop_map_comp_apply']
      congr 1
      exact Subsingleton.elim _ _)
  continuous_toFun := Pushout.continuous_of
    (SSet.toTop.map (strictLeft i).f).hom.continuous continuous_const

def nativeCollapseHomeo : SSet.toTop.obj (strictPushout i).E ≃ₜ nativeCollapse i where
  toFun := pushoutToCollapse i
  invFun := collapseToPushout i
  left_inv x := by
    have h : pushoutToCollapse i ≫ TopCat.ofHom (collapseToPushout i) = 𝟙 _ := by
      apply pushoutRealized_hom_ext i
      · rw [← Category.assoc, pushoutToCollapse_left, Category.comp_id]
        rfl
      · rw [← Category.assoc, pushoutToCollapse_base, Category.comp_id]
        apply TopCat.hom_ext
        apply ContinuousMap.ext
        intro t
        change SSet.toTop.map (strictBase i).f (default : SSet.toTop.obj (Δ[0] : SSet.{0})) = SSet.toTop.map (strictBase i).f t
        rw [Subsingleton.elim (α := SSet.toTop.obj (Δ[0] : SSet.{0})) t default]
    exact ConcreteCategory.congr_hom h x
  right_inv x := by
    induction x using Pushout.ind with
    | hB b => exact ConcreteCategory.congr_hom (pushoutToCollapse_left i) b
    | hX x =>
      cases x
      exact ConcreteCategory.congr_hom (pushoutToCollapse_base i) (default : SSet.toTop.obj (Δ[0] : SSet.{0}))
  continuous_toFun := (pushoutToCollapse i).hom.continuous
  continuous_invFun := (collapseToPushout i).continuous

theorem nativeCollapseHomeo_left (x : SSet.toTop.obj E.E) :
    nativeCollapseHomeo i (SSet.toTop.map (strictLeft i).f x) = Pushout.inB _ x :=
  ConcreteCategory.congr_hom (pushoutToCollapse_left i) x

theorem nativeCollapseHomeo_base (t : SSet.toTop.obj (Δ[0] : SSet.{0})) :
    nativeCollapseHomeo i (SSet.toTop.map (strictBase i).f t) = Pushout.inX _ PUnit.unit :=
  ConcreteCategory.congr_hom (pushoutToCollapse_base i) t

end StableAdams.RetractiveCofiber.OrdinarySpanFibre
