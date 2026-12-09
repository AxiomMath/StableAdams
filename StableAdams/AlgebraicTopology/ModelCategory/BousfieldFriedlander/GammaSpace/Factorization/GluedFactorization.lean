module

public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.Stage
public import StableAdams.AlgebraicTopology.ModelCategory.BousfieldFriedlander.GammaSpace.Factorization.GlueTruncations
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Assembling the rank-by-rank factorization

Iterating the stage construction (`stepIn`) from the trivial stage on ranks `≤ 0`
(`Z(0₊) = A(0₊)`, so rank zero stays the point for reduced diagrams) gives compatible truncated
factorizations; `Asm.assemble` glues them into a functorial factorization `A → Z → B` of
diagrams on `𝓕`, whose restriction to every `𝓕_{≤ k}` is the `k`-th stage.
-/

open CategoryTheory Limits StableAdams.GammaSpaceHomotopyTheory

universe u v w

namespace StableAdams.SectionedFibrationClassification.BFGamma

open OneDeg Asm

section Tower

variable {C : Type v} [Category.{w} C] (LA LB : C ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u})) (F : LA ⟶ LB)
  {P₁ P₂ : ∀ n : ℕ, MorphismProperty (Action PtSSet.{u} (Sym n))}
  (GF : ∀ n, MorphismProperty.FunctorialFactorizationData (P₁ n) (P₂ n))

/-- The stage on ranks `≤ 0`: `T = A|_{≤ 0}`. -/
def stage0 : StIn LA LB F 1 where
  T := LA ⋙ resLT 1
  α := 𝟙 _
  β := Functor.whiskerRight F (resLT 1)
  hfac _ := Category.id_comp _

/-- All stages. -/
noncomputable def stage (k : ℕ) : StIn LA LB F (k + 1) :=
  Nat.rec (motive := fun k => StIn LA LB F (k + 1)) (stage0 LA LB F)
    (fun k S => stepIn S (GF (k + 1))) k

lemma stage_succ (k : ℕ) : stage LA LB F GF (k + 1) = stepIn (stage LA LB F GF k) (GF (k + 1)) :=
  rfl

/-- The tower of truncated middle diagrams, valued in functors on `C`. -/
noncomputable def Sk (k : ℕ) : FinPtLT (k + 1) ⥤ (C ⥤ PtSSet.{u}) := (stage LA LB F GF k).T.flip

/-- The restriction isomorphisms of the tower. -/
noncomputable def θk (k : ℕ) : jj k ⋙ Sk LA LB F GF (k + 1) ≅ Sk LA LB F GF k :=
  NatIso.ofComponents
    (fun X => NatIso.ofComponents (fun c => (θc (stage LA LB F GF k) (GF (k + 1)) c).app X)
      (fun s => congrArg (fun φ => NatTrans.app φ X) (θc_nat (stage LA LB F GF k) (GF (k + 1)) s)))
    (fun g => NatTrans.ext (funext fun c =>
      (θc (stage LA LB F GF k) (GF (k + 1)) c).hom.naturality g))

/-- The constant tower of `A`. -/
def SA (k : ℕ) : FinPtLT (k + 1) ⥤ (C ⥤ PtSSet.{u}) := (LA ⋙ resLT (k + 1)).flip

/-- The constant tower of `B`. -/
def SB (k : ℕ) : FinPtLT (k + 1) ⥤ (C ⥤ PtSSet.{u}) := (LB ⋙ resLT (k + 1)).flip

/-- Its (identity) restriction isomorphisms. -/
def θA (k : ℕ) : jj k ⋙ SA LA (k + 1) ≅ SA LA k :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- Its (identity) restriction isomorphisms. -/
def θB (k : ℕ) : jj k ⋙ SB LB (k + 1) ≅ SB LB k :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => (Category.comp_id _).trans (Category.id_comp _).symm)

/-- The first maps, as a tower morphism. -/
noncomputable def φA (k : ℕ) : SA LA k ⟶ Sk LA LB F GF k where
  app X := { app := fun c => ((stage LA LB F GF k).α.app c).app X
             naturality := fun _ _ s =>
               congrArg (fun φ => NatTrans.app φ X) ((stage LA LB F GF k).α.naturality s) }
  naturality _ _ g := NatTrans.ext (funext fun c => ((stage LA LB F GF k).α.app c).naturality g)

/-- The second maps, as a tower morphism. -/
noncomputable def φB (k : ℕ) : Sk LA LB F GF k ⟶ SB LB k where
  app X := { app := fun c => ((stage LA LB F GF k).β.app c).app X
             naturality := fun _ _ s =>
               congrArg (fun φ => NatTrans.app φ X) ((stage LA LB F GF k).β.naturality s) }
  naturality _ _ g := NatTrans.ext (funext fun c => ((stage LA LB F GF k).β.app c).naturality g)

lemma hφA (k : ℕ) (X : FinPtLT (k + 1)) :
    (θA LA k).hom.app X ≫ (φA LA LB F GF k).app X =
      (φA LA LB F GF (k + 1)).app ((jj k).obj X) ≫ (θk LA LB F GF k).hom.app X :=
  NatTrans.ext (funext fun c => (Category.id_comp _).trans
    (congrArg (fun φ => NatTrans.app φ X) (θc_α (stage LA LB F GF k) (GF (k + 1)) c)).symm)

lemma hφB (k : ℕ) (X : FinPtLT (k + 1)) :
    (θk LA LB F GF k).hom.app X ≫ (φB LA LB F GF k).app X =
      (φB LA LB F GF (k + 1)).app ((jj k).obj X) ≫ (θB LB k).hom.app X :=
  NatTrans.ext (funext fun c =>
    (congrArg (fun φ => NatTrans.app φ X) (θc_β (stage LA LB F GF k) (GF (k + 1)) c)).trans
      (Category.comp_id _).symm)

lemma tcA (k : ℕ) (X : FinPtLT (k + 1)) {m : ℕ} (h : k ≤ m) :
    tc (SA LA) (θA LA) k X h = Iso.refl _ := by
  induction m, h using Nat.le_induction with
  | base => exact tc_self _ _ k X
  | succ m h ih =>
    rw [tc_succ _ _ k X h, ih]
    exact Iso.ext (Category.comp_id _)

lemma tcB (k : ℕ) (X : FinPtLT (k + 1)) {m : ℕ} (h : k ≤ m) :
    tc (SB LB) (θB LB) k X h = Iso.refl _ := by
  induction m, h using Nat.le_induction with
  | base => exact tc_self _ _ k X
  | succ m h ih =>
    rw [tc_succ _ _ k X h, ih]
    exact Iso.ext (Category.comp_id _)

lemma assembleA_map {X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : X ⟶ Y) :
    (assemble (SA LA) (θA LA)).map f = LA.flip.map f := by
  rw [assemble_map _ _ f (max X.n Y.n) (le_max_left _ _) (le_max_right _ _), mapAt, tcA, tcA]
  exact (Category.id_comp _).trans (Category.comp_id _)

lemma assembleB_map {X Y : StableAdams.GammaSpaceHomotopyTheory.FinPt} (f : X ⟶ Y) :
    (assemble (SB LB) (θB LB)).map f = LB.flip.map f := by
  rw [assemble_map _ _ f (max X.n Y.n) (le_max_left _ _) (le_max_right _ _), mapAt, tcB, tcB]
  exact (Category.id_comp _).trans (Category.comp_id _)

/-- The assembled middle diagram, as a functor `𝓕 ⥤ (C ⥤ PtSSet)`. -/
noncomputable def Zass : StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ (C ⥤ PtSSet.{u}) :=
  assemble (Sk LA LB F GF) (θk LA LB F GF)

/-- **The middle object of the factorization**, functorial in `c`. -/
noncomputable def Zfun : C ⥤ (StableAdams.GammaSpaceHomotopyTheory.FinPt ⥤ PtSSet.{u}) := (Zass LA LB F GF).flip

/-- The assembled first map. -/
noncomputable def αass : assemble (SA LA) (θA LA) ⟶ Zass LA LB F GF :=
  assembleMap (φA LA LB F GF) (hφA LA LB F GF)

/-- The assembled second map. -/
noncomputable def βass : Zass LA LB F GF ⟶ assemble (SB LB) (θB LB) :=
  assembleMap (φB LA LB F GF) (hφB LA LB F GF)

/-- **The first map** `A → Z`. -/
noncomputable def αfun : LA ⟶ Zfun LA LB F GF where
  app c := { app := fun X => ((αass LA LB F GF).app X).app c
             naturality := fun X Y f => by
               have h := congrArg (fun φ => NatTrans.app φ c) ((αass LA LB F GF).naturality f)
               simp only [NatTrans.comp_app, assembleA_map] at h
               exact h }
  naturality c c' s := NatTrans.ext (funext fun X => ((αass LA LB F GF).app X).naturality s)

/-- **The second map** `Z → B`. -/
noncomputable def βfun : Zfun LA LB F GF ⟶ LB where
  app c := { app := fun X => ((βass LA LB F GF).app X).app c
             naturality := fun X Y f => by
               have h := congrArg (fun φ => NatTrans.app φ c) ((βass LA LB F GF).naturality f)
               simp only [NatTrans.comp_app, assembleB_map] at h
               exact h }
  naturality c c' s := NatTrans.ext (funext fun X => ((βass LA LB F GF).app X).naturality s)

lemma αfun_app (c : C) (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    ((αfun LA LB F GF).app c).app X = ((stage LA LB F GF X.n).α.app c).app (top X) := rfl

lemma βfun_app (c : C) (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    ((βfun LA LB F GF).app c).app X = ((stage LA LB F GF X.n).β.app c).app (top X) := rfl

lemma αfun_βfun (c : C) : (αfun LA LB F GF).app c ≫ (βfun LA LB F GF).app c = F.app c :=
  NatTrans.ext (funext fun X =>
    congrArg (fun φ => NatTrans.app φ (top X)) ((stage LA LB F GF X.n).hfac c))

lemma Zfun_obj_obj (c : C) (X : StableAdams.GammaSpaceHomotopyTheory.FinPt) :
    ((Zfun LA LB F GF).obj c).obj X = ((stage LA LB F GF X.n).T.obj c).obj (top X) := rfl

/-- The restriction of `Z c` to `𝓕_{≤ k}` is the `k`-th stage. -/
noncomputable def ZresIso (k : ℕ) (c : C) :
    (resLT (k + 1)).obj ((Zfun LA LB F GF).obj c) ≅ (stage LA LB F GF k).T.obj c :=
  NatIso.ofComponents (fun X => ((assembleRes (Sk LA LB F GF) (θk LA LB F GF) k).app X).app c)
    (fun g => congrArg (fun φ => NatTrans.app φ c)
      ((assembleRes (Sk LA LB F GF) (θk LA LB F GF) k).hom.naturality g))

lemma ZresIso_α (k : ℕ) (c : C) :
    (resLT (k + 1)).map ((αfun LA LB F GF).app c) ≫ (ZresIso LA LB F GF k c).hom =
      (stage LA LB F GF k).α.app c := by
  refine NatTrans.ext (funext fun X => ?_)
  have h := congrArg (fun φ => NatTrans.app φ c)
    (assembleMap_res (φA LA LB F GF) (hφA LA LB F GF) k X)
  simp only [NatTrans.comp_app] at h
  change ((assembleRes (SA LA) (θA LA) k).hom.app X).app c ≫ _ = _ at h
  change (tc (SA LA) (θA LA) X.obj.n (top X.obj) _).inv.app c ≫ _ = _ at h
  rw [tcA] at h
  exact ((Category.id_comp _).symm.trans h).symm

lemma ZresIso_β (k : ℕ) (c : C) :
    (ZresIso LA LB F GF k c).hom ≫ (stage LA LB F GF k).β.app c =
      (resLT (k + 1)).map ((βfun LA LB F GF).app c) := by
  refine NatTrans.ext (funext fun X => ?_)
  have h := congrArg (fun φ => NatTrans.app φ c)
    (assembleMap_res (φB LA LB F GF) (hφB LA LB F GF) k X)
  simp only [NatTrans.comp_app] at h
  change _ = _ ≫ (tc (SB LB) (θB LB) X.obj.n (top X.obj) _).inv.app c at h
  rw [tcB] at h
  exact h.trans (Category.comp_id _)

end Tower

end StableAdams.SectionedFibrationClassification.BFGamma
