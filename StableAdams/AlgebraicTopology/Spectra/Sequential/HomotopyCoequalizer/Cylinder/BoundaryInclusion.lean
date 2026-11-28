module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.HomotopyCoequalizer.Cylinder.Basic
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.Strict.ModelStructure
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Opposite Simplicial HomotopicalAlgebra StableAdams.GammaSpaceHomotopyTheory
open StableAdams.SequentialMappingCone.SequentialCone StableAdams.FreeSequentialSpectra
open PtSSet PointedSmash

set_option backward.isDefEq.respectTransparency false

universe u
noncomputable section
namespace StableAdams.SequentialDerivedCoequalizer

def endpointIn (E : Spectrum.{u}) (i : Fin 2) : E ⟶ Spectrum.tensor E endpointPair :=
  ⟨fun _ ↦ {
    app _ := ⟨fun x ↦ mk x (some ⟨i⟩), mk_point_left _⟩
    naturality _ _ _ := Pointed.Hom.ext (funext fun _ ↦ rfl) },
    fun _ ↦ NatTrans.ext (funext fun _ ↦ PointedSmash.hom_ext fun _ _ ↦ rfl)⟩

def endpointDesc {E F : Spectrum.{u}} (f g : E ⟶ F) :
    Spectrum.tensor E endpointPair ⟶ F :=
  ⟨fun n ↦ {
    app k := PointedSmash.lift (fun x t ↦ Option.elim t ((F.E n).obj k).point
      (fun t ↦ if t.down = 0 then ((f.f n).app k).toFun x else ((g.f n).app k).toFun x))
      (fun t ↦ by cases t <;> simp [Pointed.Hom.map_point]) (fun _ ↦ rfl)
    naturality k l θ := by
      apply PointedSmash.hom_ext
      intro x t
      cases t with
      | none => exact ((F.E n).map θ).map_point.symm
      | some t =>
        change (if t.down = 0 then ((f.f n).app l).toFun (((E.E n).map θ).toFun x)
          else ((g.f n).app l).toFun (((E.E n).map θ).toFun x)) =
          ((F.E n).map θ).toFun
            (if t.down = 0 then ((f.f n).app k).toFun x else ((g.f n).app k).toFun x)
        split_ifs
        · exact congrArg (fun h : (E.E n).obj k ⟶ (F.E n).obj l ↦ h.toFun x) ((f.f n).naturality θ)
        · exact congrArg (fun h : (E.E n).obj k ⟶ (F.E n).obj l ↦ h.toFun x) ((g.f n).naturality θ) },
    fun n ↦ NatTrans.ext (funext fun k ↦ PointedSmash.hom_ext_right fun z x t ↦ by
      cases t with
      | none =>
        exact ((F.σ n).app k).map_point.symm.trans
          (congrArg ((F.σ n).app k).toFun (mk_point_right z).symm)
      | some t =>
        change (if t.down = 0 then ((f.f (n+1)).app k).toFun (((E.σ n).app k).toFun (mk z x))
          else ((g.f (n+1)).app k).toFun (((E.σ n).app k).toFun (mk z x))) =
          ((F.σ n).app k).toFun (mk z
            (if t.down = 0 then ((f.f n).app k).toFun x else ((g.f n).app k).toFun x))
        split_ifs
        · exact Spectrum.Hom.comm_apply f n k z x
        · exact Spectrum.Hom.comm_apply g n k z x)⟩

theorem endpointIn_desc {E F : Spectrum.{u}} (f g : E ⟶ F) (i : Fin 2) :
    endpointIn E i ≫ endpointDesc f g = if i = 0 then f else g := by
  fin_cases i <;> simp only [show (1 : Fin 2) ≠ 0 by decide, ↓reduceIte]
  all_goals
    apply Spectrum.hom_ext
    intro n
    apply NatTrans.ext
    funext k
    apply Pointed.Hom.ext
    funext x
    rfl

theorem endpointDesc_unique {E F : Spectrum.{u}}
    (f g : Spectrum.tensor E endpointPair ⟶ F)
    (h0 : endpointIn E 0 ≫ f = endpointIn E 0 ≫ g)
    (h1 : endpointIn E 1 ≫ f = endpointIn E 1 ≫ g) : f = g := by
  apply Spectrum.hom_ext
  intro n
  apply NatTrans.ext
  funext k
  apply PointedSmash.hom_ext
  intro x t
  cases t with
  | none =>
    have hz : (mk x none : ((Spectrum.tensor E endpointPair).E n).obj k) =
        (((Spectrum.tensor E endpointPair).E n).obj k).point := mk_point_right x
    rw [hz]
    exact ((f.f n).app k).map_point.trans ((g.f n).app k).map_point.symm
  | some t =>
    rcases t with ⟨i⟩
    fin_cases i
    · exact congrArg (fun z : E ⟶ F ↦ ((z.f n).app k).toFun x) h0
    · exact congrArg (fun z : E ⟶ F ↦ ((z.f n).app k).toFun x) h1

def endpointIso (E : Spectrum.{u}) : E ⨿ E ≅ Spectrum.tensor E endpointPair where
  hom := coprod.desc (endpointIn E 0) (endpointIn E 1)
  inv := endpointDesc coprod.inl coprod.inr
  hom_inv_id := by
    apply coprod.hom_ext <;> simp [endpointIn_desc]
  inv_hom_id := by
    apply endpointDesc_unique
    · simp [← Category.assoc, endpointIn_desc]
    · simp [← Category.assoc, endpointIn_desc]

theorem endpoints_factor (E : Spectrum.{u}) :
    endpoints E = (endpointIso E).hom ≫ Spectrum.tensorMapRight E endpointPairIncl := by
  apply coprod.hom_ext
  all_goals
    simp only [endpoints, coprod.inl_desc, coprod.inr_desc, endpointIso, coprod.inl_desc_assoc,
      coprod.inr_desc_assoc]
    apply Spectrum.hom_ext
    intro n
    apply NatTrans.ext
    funext k
    apply Pointed.Hom.ext
    funext x
    rfl

instance endpoints_mono (E : Spectrum.{u}) (n : ℕ) :
    Mono (PtSSet.toSSet.map ((endpoints E).f n)) := by
  rw [endpoints_factor]
  change Mono (toSSet.map (((endpointIso E).hom.f n) ≫
    (Spectrum.tensorMapRight E endpointPairIncl).f n))
  rw [Functor.map_comp]
  have : IsIso ((endpointIso E).hom.f n) :=
    (Spectrum.level n).map_isIso (endpointIso E).hom
  have : Mono (plus.map endpointPairIncl.{u}) :=
    (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).1 (PointedSimplicialSetModel.PointedModel.mono_plus_map _)
  have : Mono (toSSet.map ((Spectrum.tensorMapRight E endpointPairIncl).f n)) :=
    (DegreewiseHammockComparison.StrictDet.mono_toSSet_iff _).2 (PtSSet.mono_smashMap_id _ _)
  infer_instance

theorem endpoints_strict (E : Spectrum.{u})
    (hE : Spectrum.IsStrictCofibration (Spectrum.fromZero E)) :
    Spectrum.IsStrictCofibration (endpoints E) := by
  let := StrictSequentialSpectrumModel.StrictModel.strictModel.{u}
  have : Cofibration (Spectrum.tensorMapRight E endpointPairIncl) :=
    (cofibration_iff _).2 (tensorBoundary_strict_cofibration E hE)
  rw [endpoints_factor]
  have hc : Cofibration ((endpointIso E).hom ≫ Spectrum.tensorMapRight E endpointPairIncl) := inferInstance
  exact (cofibration_iff _).1 hc

end StableAdams.SequentialDerivedCoequalizer
