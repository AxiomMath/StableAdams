module

public import StableAdams.AlgebraicTopology.SphericalFibration.SectionedFibration.SingletonProduct.RelativeProduct
public import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.Basic
import Mathlib.Tactic.Basify
import StableAdams.AlgebraicTopology.SphericalFibration.Principalization.SingletonDiagram.CoordinateSubspace
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

open CategoryTheory Limits Simplicial Opposite StableAdams.SectionedFibrationClassification
open StableAdams.ConnectiveComplexKTheory.Principalization
set_option backward.isDefEq.respectTransparency false
noncomputable section
universe u

namespace StableAdams.SectionedSmashFibration.SingletonFamily

variable {n : ℕ} {B : SSet.{u}} {E C : Fin n → SSet.{u}}
  (p : ∀ i, E i ⟶ C i) (s : ∀ i, C i ⟶ E i) (hs : ∀ i, s i ≫ p i = 𝟙 _)
  (a : ∀ i, B ⟶ C i)

abbrev obj (S : Rig n) := RelativeProduct.obj (fun j : Crd S ↦ p j.val) (fun j ↦ a j.val)
abbrev base (S : Rig n) : obj p a S ⟶ B := RelativeProduct.base _ _
abbrev coord (S : Rig n) (j : Crd S) : obj p a S ⟶ E j.val := RelativeProduct.coord _ _ j

def map {S T : Rig n} (f : S ⟶ T) : obj p a S ⟶ obj p a T where
  app K := ↾fun z ↦ ⟨(z.val.1, fun j ↦ if h : j.val.succ ∈ f.supp
    then z.val.2 ⟨j.val, f.le_src h⟩
    else (s j.val).app K ((a j.val).app K z.val.1)), fun j ↦ by
      change (p j.val).app K (if h : j.val.succ ∈ f.supp then _ else _) = _
      split_ifs with h
      · exact z.property ⟨j.val, f.le_src h⟩
      · exact congrArg (fun h ↦ h.app K ((a j.val).app K z.val.1)) (hs j.val)⟩
  naturality K L θ := by
    ext z
    apply Subtype.ext
    refine Prod.ext rfl (funext fun j ↦ ?_)
    change (if h : j.val.succ ∈ f.supp then _ else _) =
      (E j.val).map θ (if h : j.val.succ ∈ f.supp then _ else _)
    split_ifs with h
    · rfl
    · exact ConcreteCategory.congr_hom (((a j.val) ≫ s j.val).naturality θ) z.val.1

theorem map_id (S : Rig n) : map p s hs a (𝟙 S) = 𝟙 (obj p a S) := by
  ext K z
  apply Subtype.ext
  exact Prod.ext rfl (funext fun j ↦ dite_eq_left j.property)

theorem map_comp {S T W : Rig n} (f : S ⟶ T) (g : T ⟶ W) :
    map p s hs a (f ≫ g) = map p s hs a f ≫ map p s hs a g := by
  ext K z
  apply Subtype.ext
  refine Prod.ext rfl (funext fun j ↦ ?_)
  change (if h : j.val.succ ∈ (f ≫ g).supp then _ else _) =
    (if h : j.val.succ ∈ g.supp then (if h' : j.val.succ ∈ f.supp then _ else _) else _)
  simp only [RigidSubset.comp_supp, Finset.mem_inter]
  by_cases hf : j.val.succ ∈ f.supp <;> by_cases hg : j.val.succ ∈ g.supp <;>
    simp [hf, hg, map] <;> rfl

def diagram : Rig n ⥤ SSet.{u} where
  obj := obj p a
  map := map p s hs a
  map_id := map_id p s hs a
  map_comp := map_comp p s hs a

@[reassoc (attr := simp)]
theorem map_base {S T : Rig n} (f : S ⟶ T) :
    (diagram p s hs a).map f ≫ base p a T = base p a S := rfl

theorem projection_kan (hp : ∀ i, SSet.modelCategoryQuillen.J.rlp (p i)) (S : Rig n) :
    SSet.modelCategoryQuillen.J.rlp (base p a S) :=
  RelativeProduct.base_kan _ _ fun i ↦ hp i.val

instance mono_incl {S T : Rig n} (h : S.carrier ⊆ T.carrier) :
    Mono ((diagram p s hs a).map (RigidSubset.incl h)) := by
  have he : (diagram p s hs a).map (RigidSubset.incl h) ≫
      (diagram p s hs a).map (RigidSubset.retr h) = 𝟙 _ := by
    rw [← (diagram p s hs a).map_comp, incl_comp_retr_self, (diagram p s hs a).map_id]
  exact mono_of_mono_fac he

variable (F : Rig n ⥤ SSet.{u}) (aF : ∀ i, F.obj (zero n) ⟶ C i)
  (e : ∀ i, F.obj (sing i) ⟶ E i)
  (he : ∀ i, e i ≫ p i = F.map (retr0 (sing i)) ≫ aF i)
  (hsec : ∀ i, F.map (incl0 (sing i)) ≫ e i = aF i ≫ s i)

def comparisonApp (S : Rig n) : F.obj S ⟶ obj p aF S :=
  RelativeProduct.lift _ _ (F.map (retr0 S))
    (fun j ↦ F.map (retrS S j) ≫ e j.val) (fun j ↦ by
      rw [Category.assoc, he, ← Category.assoc, ← F.map_comp, retr0_eq])

@[reassoc (attr := simp)]
theorem comparison_base (S : Rig n) :
    comparisonApp p F aF e he S ≫ base p aF S = F.map (retr0 S) := rfl

@[reassoc (attr := simp)]
theorem comparison_coord (S : Rig n) (j : Crd S) :
    comparisonApp p F aF e he S ≫ coord p aF S j = F.map (retrS S j) ≫ e j.val := rfl

def comparison : F ⟶ diagram p s hs aF where
  app := comparisonApp p F aF e he
  naturality {S T} f := by
    apply RelativeProduct.hom_ext
    · change F.map f ≫ comparisonApp p F aF e he T ≫ base p aF T =
        comparisonApp p F aF e he S ≫ (diagram p s hs aF).map f ≫ base p aF T
      rw [comparison_base, map_base, comparison_base, ← F.map_comp, retr0_eq]
    · intro j
      ext K x
      change (e j.val).app K ((F.map (retrS T j)).app K ((F.map f).app K x)) =
        (if h : j.val.succ ∈ f.supp then
          (e j.val).app K ((F.map (retrS S ⟨j.val, f.le_src h⟩)).app K x)
        else (s j.val).app K ((aF j.val).app K ((F.map (retr0 S)).app K x)))
      split_ifs with h
      · have q : F.map f ≫ F.map (retrS T j) ≫ e j.val =
            F.map (retrS S ⟨j.val, f.le_src h⟩) ≫ e j.val := by
          rw [← Category.assoc, ← F.map_comp, retrS_comp f j h]
        exact congrArg (fun k ↦ k.app K x) q
      · have q : F.map f ≫ F.map (retrS T j) ≫ e j.val =
            F.map (retr0 S) ≫ aF j.val ≫ s j.val := by
          rw [← Category.assoc, ← F.map_comp, retrS_comp_out f j h, F.map_comp,
            Category.assoc, hsec]
        exact congrArg (fun k ↦ k.app K x) q

end StableAdams.SectionedSmashFibration.SingletonFamily
