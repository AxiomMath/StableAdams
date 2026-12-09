module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.StableHomotopyGroup.Product.Finite
public import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.Suspension
import Mathlib.Tactic.Basify
import Mathlib.Tactic.ENatToNat
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.Spectra.Sequential.MayerVietoris.DirectedSystemTransitions
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.CofibrantOfFree
import StableAdams.AlgebraicTopology.Spectra.Symmetric.SequentialComparison.DerivedUnit.SuspensionStability
import StableAdams.AlgebraicTopology.Spectra.Sequential.CofiberSequence.SuspensionSmashCircle
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The base inclusion of the sequential cone is a strict cofibration

For a strictly cofibrant strict sequential spectrum `Y`:

* `tm_cof`: `Y ⊗ j` is a strict cofibration for every monomorphism `j` of simplicial sets
  (`pushoutProduct` of `0 ⟶ Y` with `j`);
* `u0`, `u1 : * ⟶ ∂Δ[1]` (the two vertices), `classify`: every simplex of `∂Δ[1]` is a degenerate vertex;
* `β : ∂Δ[1]₊ ⟶ *₊` (vertex `0` kept, vertex `1` to the base point) and `hB : Y ⊗ ∂Δ[1] ⟶ Y ⊗ *`;
* `ext2`: maps out of `Y ⊗ ∂Δ[1]` are determined on the two vertices;
* **`cone_isPushout_bd`**: `C Y = (Y ⊗ Δ[1]) ⊔_{Y ⊗ ∂Δ[1]} (Y ⊗ *)` along `hB`, with `coneIncl` the cobase
  change of `Y ⊗ (∂Δ[1] ⊂ Δ[1])`;
* **`coneIncl_cof`**: `coneIncl Y` is a strict cofibration.
-/

open CategoryTheory Limits MonoidalCategory HomotopicalAlgebra Simplicial Opposite

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.ConeCof

open StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.Spectrum StableAdams.GammaSpaceHomotopyTheory.PtSSet StableAdams.ConnectiveComplexKTheory.SymStab.SeqCone
open StableAdams.ConnectiveComplexKTheory.SymStab.SeqSusp StableAdams.ConnectiveComplexKTheory.SymStab.SuspSmash

attribute [-instance] CategoryTheory.catToReflQuiver
attribute [local instance] StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableModelCategory StableAdams.GammaSpaceHomotopyTheory.SequentialStableModelStructure.stableSimplicialCategory

/-- **`Y ⊗ j` is a strict cofibration** for a strictly cofibrant `Y` and a monomorphism `j`. -/
theorem tm_cof (Y : Spectrum.{0}) (hY : Spectrum.IsStrictCofibration (initial.to Y)) {K L : SSet.{0}}
    (j : K ⟶ L) [Mono j] : Spectrum.IsStrictCofibration (tensorMapRight Y j) := by
  have h0 := UnitAsm.isStrictCofibration_fromZero_of_initial Y hY
  let sq := Functor.PushoutObjObj.ofHasPushout StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial.tensorBif
    (Spectrum.fromZero Y) j
  have hι := (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial.pushoutProduct (Spectrum.fromZero Y) h0 j sq).1
  have hg : IsIso ((StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.StrictSimplicial.tensorBif.obj (Spectrum.zero : Spectrum.{0})).map j) :=
    StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.isIso_of_level _ fun n => StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.isIso_of_subsingleton _
      (fun k => StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.smash_pt_subsingleton _ k) (fun k => StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.smash_pt_subsingleton _ k)
  have hinl : IsIso sq.inl :=
    (MorphismProperty.isomorphisms _).of_isPushout sq.isPushout hg
  have e : tensorMapRight Y j = sq.inl ≫ sq.ι := sq.inl_ι.symm
  obtain ⟨inv, h1, h2⟩ := hinl.out
  have hiso : IsIso (C := StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (sq.inl : ((Y.tensor K : Spectrum.{0}) :
      StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (sq.pt : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := ⟨⟨inv, h1, h2⟩⟩
  have hc1 : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (sq.inl : ((Y.tensor K : Spectrum.{0}) :
      StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶ (sq.pt : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) :=
    (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}).of_isIso _
  have hc2 : (cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) (sq.ι : (sq.pt : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}) ⟶
      ((Y.tensor L : Spectrum.{0}) : StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0})) := (DesuspAssembly.cof_iff _).2 hι
  rw [e]
  exact (DesuspAssembly.cof_iff _).1 ((cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}).comp_mem _ _ hc1 hc2)

/-! ### The two vertices of `∂Δ[1]` -/

lemma const_notSurj {k : SimplexCategoryᵒᵖ} (i : Fin 2) :
    ¬ Function.Surjective (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.const 1 i k)) := by
  intro h
  obtain ⟨t, ht⟩ := h (1 - i)
  have : (SSet.stdSimplex.asOrderHom (SSet.stdSimplex.const 1 i k)) t = i := rfl
  rw [this] at ht
  have hne : (1 - i) ≠ i := by fin_cases i <;> decide
  exact hne ht.symm

/-- The vertex `i` of `∂Δ[1]`. -/
def uu (i : Fin 2) : 𝟙_ SSet.{0} ⟶ (∂Δ[1] : SSet.{0}) :=
  SSet.Subcomplex.lift (SSet.const (SSet.stdSimplex.const 1 i _)) (by
    rintro k _ ⟨y, rfl⟩
    exact const_notSurj i)

lemma uu_ι (i : Fin 2) : uu i ≫ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι =
    SSet.const (SSet.stdSimplex.const 1 i _) := rfl

lemma uu_app (i : Fin 2) (k : SimplexCategoryᵒᵖ) (u : (𝟙_ SSet.{0}).obj k) :
    ((uu i).app k u).1 = SSet.stdSimplex.const 1 i k := rfl

lemma u0_eq : uu 0 ≫ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι = v0 := rfl

lemma u1_eq : uu 1 ≫ (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι = StableAdams.GammaSpaceHomotopyTheory.StablePushoutMayerVietoris.vtx 1 := by
  rw [uu_ι]
  refine NatTrans.ext (funext fun k => ?_)
  ext u
  exact (vtx_app k u).trans (xOf_zero k) |>.symm

/-- **Every simplex of `∂Δ[1]` is a degenerate vertex.** -/
lemma classify {k : SimplexCategoryᵒᵖ} (x : (∂Δ[1] : SSet.{0}).obj k) (u : (𝟙_ SSet.{0}).obj k) :
    x = (uu 0).app k u ∨ x = (uu 1).app k u := by
  obtain ⟨y, hy⟩ := x
  have hns : ¬ Function.Surjective (SSet.stdSimplex.asOrderHom y) := hy
  have hmono := (SSet.stdSimplex.asOrderHom y).monotone
  by_cases h0 : (SSet.stdSimplex.objEquiv y).toOrderHom 0 = 0
  · left
    have key : y = SSet.stdSimplex.const 1 0 k := ext1 fun t => by
      rw [const_apply]
      by_contra hne
      have h1 : (SSet.stdSimplex.objEquiv y).toOrderHom t = 1 := by
        generalize (SSet.stdSimplex.objEquiv y).toOrderHom t = a at hne ⊢
        fin_cases a <;> simp_all
      refine hns fun b => ?_
      fin_cases b
      · exact ⟨0, h0⟩
      · exact ⟨t, h1⟩
    subst key
    rfl
  · right
    have h1 : (SSet.stdSimplex.objEquiv y).toOrderHom 0 = 1 := by
      generalize (SSet.stdSimplex.objEquiv y).toOrderHom 0 = a at h0 ⊢
      fin_cases a <;> simp_all
    have key : y = SSet.stdSimplex.const 1 1 k := ext1 fun t => by
      rw [const_apply]
      have := (SSet.stdSimplex.objEquiv y).toOrderHom.monotone (Fin.zero_le t)
      rw [h1] at this
      exact le_antisymm (Fin.le_last _) this
    subst key
    rfl

/-! ### The collapse `Y ⊗ ∂Δ[1] ⟶ Y ⊗ *` -/

/-- The pointed map `∂Δ[1]₊ ⟶ *₊`: vertex `0` kept, vertex `1` to the base point. -/
def β : plus.obj (∂Δ[1] : SSet.{0}) ⟶ plus.obj (𝟙_ SSet.{0}) where
  app k := ⟨fun x => Option.elim x none fun y =>
      if (SSet.stdSimplex.objEquiv y.1).toOrderHom 0 = 0 then some PUnit.unit else none, rfl⟩
  naturality k k' θ := Pointed.Hom.ext (funext fun x => by
    cases x with
    | none => rfl
    | some y =>
      rcases classify y PUnit.unit with rfl | rfl
      · rfl
      · rfl)

/-- `Y ⊗ ∂Δ[1] ⟶ Y ⊗ *`. -/
def hB (Y : Spectrum.{0}) : tensor Y (∂Δ[1] : SSet.{0}) ⟶ tensor Y (𝟙_ SSet.{0}) :=
  ⟨fun _ => smashMap (𝟙 _) β, fun _ =>
    NatTrans.ext <| funext fun _ => PointedSmash.hom_ext_right fun _ _ _ => rfl⟩

/-- Maps out of `Y ⊗ ∂Δ[1]` are determined on the two vertices. -/
lemma ext2 {Y X : Spectrum.{0}} {f g : tensor Y (∂Δ[1] : SSet.{0}) ⟶ X}
    (h0 : tensorMapRight Y (uu 0) ≫ f = tensorMapRight Y (uu 0) ≫ g)
    (h1 : tensorMapRight Y (uu 1) ≫ f = tensorMapRight Y (uu 1) ≫ g) : f = g :=
  hom_ext fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun e y => by
    cases y with
    | none =>
      have hp : tmk Y e (none : Option ((∂Δ[1] : SSet.{0}).obj k)) =
          (((tensor Y (∂Δ[1] : SSet.{0})).E n).obj k).point := PointedSmash.mk_point_right e
      change ev f n k (tmk Y e none) = ev g n k (tmk Y e none)
      rw [hp, ev_point, ev_point]
    | some x =>
      change ev f n k (tmk Y e (pl x)) = ev g n k (tmk Y e (pl x))
      rcases classify x PUnit.unit with rfl | rfl
      · exact ev_congr h0 n k (tmk Y e (pl PUnit.unit))
      · exact ev_congr h1 n k (tmk Y e (pl PUnit.unit))

lemma u0_hB (Y : Spectrum.{0}) : tensorMapRight Y (uu 0) ≫ hB Y = 𝟙 _ :=
  hom_ext fun _ => NatTrans.ext <| funext fun _ => PointedSmash.hom_ext fun _ y => by
    cases y <;> rfl

lemma u1_hB (Y : Spectrum.{0}) : tensorMapRight Y (uu 1) ≫ hB Y = toZ Y ≫ Spectrum.fromZero _ :=
  hom_ext fun n => NatTrans.ext <| funext fun k => PointedSmash.hom_ext fun e y => by
    change ev (tensorMapRight Y (uu 1) ≫ hB Y) n k (tmk Y e y) =
      ev (toZ Y ≫ Spectrum.fromZero _) n k (tmk Y e y)
    rw [ev_comp (toZ Y), ev_zero]
    cases y with
    | none => exact PointedSmash.mk_point_right e
    | some u =>
      exact PointedSmash.mk_point_right e

lemma tm_comp (Y : Spectrum.{0}) {K L M : SSet.{0}} (a : K ⟶ L) (b : L ⟶ M) :
    tensorMapRight Y a ≫ tensorMapRight Y b = tensorMapRight Y (a ≫ b) :=
  ((tensorRight Y).map_comp a b).symm

/-- **The cone as a pushout along `Y ⊗ (∂Δ[1] ⊂ Δ[1])`.** -/
theorem cone_isPushout_bd (Y : Spectrum.{0}) :
    IsPushout (hB Y) (tensorMapRight Y (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι) (coneIncl Y)
      (pushout.inr (toZ Y) (endIncl Y)) := by
  have hw : hB Y ≫ coneIncl Y = tensorMapRight Y (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ≫
      pushout.inr (toZ Y) (endIncl Y) := by
    refine ext2 ?_ ?_
    · rw [← Category.assoc, u0_hB, Category.id_comp, ← Category.assoc, tm_comp, u0_eq]
    · have eL : tensorMapRight Y (uu 1) ≫ hB Y ≫ coneIncl Y =
          toZ Y ≫ (Spectrum.fromZero _ ≫ coneIncl Y) := by
        rw [← Category.assoc, u1_hB, Category.assoc]
      have eR : tensorMapRight Y (uu 1) ≫ tensorMapRight Y (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι ≫
          pushout.inr (toZ Y) (endIncl Y) = toZ Y ≫ pushout.inl (toZ Y) (endIncl Y) := by
        rw [← Category.assoc, tm_comp, u1_eq, ← pushout.condition]
      rw [eL, eR]
      congr 1
      exact Spectrum.isInitialZero.hom_ext _ _
  refine IsPushout.of_isColimit (c := PushoutCocone.mk _ _ hw) (PushoutCocone.IsColimit.mk _
    (fun s => pushout.desc (Spectrum.fromZero _) s.inr ?_) ?_ ?_ ?_)
  · have hs := s.condition
    have e1 : endIncl Y ≫ s.inr = tensorMapRight Y (uu 1) ≫ hB Y ≫ s.inl := by
      rw [hs, ← Category.assoc, tm_comp, u1_eq]
    rw [e1, ← Category.assoc, u1_hB, Category.assoc]
    congr 1
    exact Spectrum.isInitialZero.hom_ext _ _
  · intro s
    change (startIncl Y ≫ pushout.inr (toZ Y) (endIncl Y)) ≫ pushout.desc _ s.inr _ = s.inl
    rw [Category.assoc, pushout.inr_desc]
    have hs := s.condition
    have e0 : startIncl Y = tensorMapRight Y (uu 0) ≫ tensorMapRight Y (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι := by
      rw [tm_comp, u0_eq]
    rw [e0, Category.assoc, ← hs, ← Category.assoc, u0_hB, Category.id_comp]
  · intro s
    exact pushout.inr_desc _ _ _
  · intro s m h1 h2
    refine pushout.hom_ext (Spectrum.isInitialZero.hom_ext _ _) ?_
    rw [pushout.inr_desc]
    exact h2

/-- **The base inclusion of the cone of a strictly cofibrant spectrum is a strict cofibration.** -/
theorem coneIncl_cof (Y : Spectrum.{0}) (hY : Spectrum.IsStrictCofibration (initial.to Y)) :
    Spectrum.IsStrictCofibration (coneIncl Y) := by
  have h := tm_cof Y hY (∂Δ[1] : (Δ[1] : SSet.{0}).Subcomplex).ι
  exact (DesuspAssembly.cof_iff _).1
    ((cofibrations StableAdams.GammaSpaceHomotopyTheory.StableDerivedMappingSpace.SpQ.{0}).of_isPushout (cone_isPushout_bd Y) ((DesuspAssembly.cof_iff _).2 h))

end StableAdams.ConnectiveComplexKTheory.SymStab.ConeCof
