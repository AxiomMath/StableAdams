module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.ContractibleCategory
public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.TransportAlongIso
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ReductionToTop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Single cells for total localizations: `T(Δ[1])`, `T(J)`, `T(Δ[1]) ⟶ T(J)`

* `tot_nerve_wcontr`: for `Y : Cat.{u, u}` with a natural cone `const c ⟶ 𝟭`, the total
  localization `T(N Y) = S(𝔖 N Y, all)` has weakly contractible homs (`totN_wcontr`
  through the total marking `tot`);
* `tot_wcontr_of_iso`: the same for any `K ≅ N Y`;
* `delta1Cat`, `jIso : J ≅ N JU`;
* **`totDelta_wcontr`**, **`totJ_tot_wcontr`**: `T(Δ[1])` and `T(J)` have weakly contractible homs;
* **`tDeltaJ_weak`**: the single-cell instance of (2a): `T(ΔJ) : T(Δ[1]) ⥤ T(J)` is homwise weak.
-/

open CategoryTheory Limits Simplicial Opposite SimplicialCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TotalMarkingReduction

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core

/-- **`T(N Y)` has weakly contractible homs** for `Y` with a natural cone from one object. -/
theorem tot_nerve_wcontr (Y : Cat.{u, u}) (c : Y) (α : (Functor.const (Y : Type u)).obj c ⟶ 𝟭 (Y : Type u))
    (a b : SCatM (tot (nerve Y))) : WContr (sHom a b) :=
  wcontr_of_weak _ (SMap_id_weak (markL_id_all _) (markN_top_all Y) a b) (totN_wcontr Y c α _ _)

/-- **`T(K)` has weakly contractible homs** for `K ≅ N Y`, `Y` with a natural cone. -/
theorem tot_wcontr_of_iso {K : SSet.{u}} (Y : Cat.{u, u}) (c : Y)
    (α : (Functor.const (Y : Type u)).obj c ⟶ 𝟭 (Y : Type u)) (e : K ≅ nerve Y)
    (a b : SCatM (tot K)) : WContr (sHom a b) :=
  wcontr_of_weak _ (SMap_weak_of_inv (rigS e.hom) (rigS e.inv) (markF_all _ (markL_id_all _) _)
    (markF_all _ (markL_id_all _) _) (rigS_inv e) (rigS_inv' e) a b) (tot_nerve_wcontr Y c α _ _)

/-! ### `Δ[1]` -/

/-- The poset `{0 < 1}` in `Cat.{u, u}`. -/
abbrev delta1Cat : Cat.{u, u} := Cat.of (ULift.{u} (Fin 2))

/-- The cone from `0`. -/
def delta1Cone : (Functor.const (delta1Cat.{u} : Type u)).obj (ULift.up 0) ⟶ 𝟭 (delta1Cat.{u} : Type u) where
  app x := homOfLE (show (ULift.up (0 : Fin 2) : ULift.{u} (Fin 2)) ≤ x from Fin.zero_le x.down)
  naturality _ _ _ := Subsingleton.elim _ _

/-- **`T(Δ[1])` has weakly contractible homs.** -/
theorem totDelta_wcontr (a b : SCatM (tot (Δ[1] : SSet.{u}))) : WContr (sHom a b) :=
  tot_wcontr_of_iso delta1Cat.{u} (ULift.up 0) delta1Cone (SSet.stdSimplex.isoNerve.{u} 1) a b

/-! ### `J` -/

/-- **`J ≅ N JU`** (lifting the homs of `𝒥` to universe `u`). -/
def jIso : J.{u} ≅ nerve JU.{u} :=
  NatIso.ofComponents (fun _ => Equiv.toIso
    { toFun := fun x => (x ⋙ (ULiftHom.up : 𝒥.{u} ⥤ ULiftHom.{u} 𝒥.{u}) : _ ⥤ (JU.{u} : Type u))
      invFun := fun x => ((x : _ ⥤ ULiftHom.{u} 𝒥.{u}) ⋙ (ULiftHom.down : ULiftHom.{u} 𝒥.{u} ⥤ 𝒥.{u}))
      left_inv := fun _ => CategoryTheory.Functor.ext (fun _ => rfl)
        fun _ _ _ => Subsingleton.elim _ _
      right_inv := fun _ => CategoryTheory.Functor.ext (fun _ => rfl)
        fun _ _ _ => ULift.ext (Subsingleton.elim _ _) }) (fun _ => rfl)

/-- **`T(J)` has weakly contractible homs.** -/
theorem totJ_tot_wcontr (a b : SCatM (tot J.{u})) : WContr (sHom a b) :=
  tot_wcontr_of_iso JU.{u} ju0 juCone jIso a b

/-- **(2a) for a single cell**: `T(ΔJ) : T(Δ[1]) ⥤ T(J)` is homwise weak. -/
theorem tDeltaJ_weak (a b : SCatM (tot (Δ[1] : SSet.{u}))) :
    SSetW.IsWeakEquivalence
      ((SMap (rigS ΔJ.{u}) (markF_all _ (markL_id_all J.{u}) (rigS ΔJ.{u}))).map a b) :=
  weak_of_wcontr _ (totDelta_wcontr a b) (totJ_tot_wcontr _ _)

end StableAdams.GammaSpaceHomotopyTheory.TotalMarkingReduction
