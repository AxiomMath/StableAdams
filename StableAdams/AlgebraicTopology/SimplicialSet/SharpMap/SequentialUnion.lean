module

public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SaturatedClass
public import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Defs
public import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.Basic
import Mathlib.CategoryTheory.Limits.Preserves.Filtered
import Mathlib.CategoryTheory.Limits.Shapes.Countable
import Mathlib.RingTheory.WittVector.IsPoly
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.Detection
import StableAdams.AlgebraicTopology.SimplicialSet.SharpMap.SpanGluing
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.AlgebraicTopology.HomotopyLimit.HomotopyPullback.SimplicialSet
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Sharp homotopy-cartesian mono sequences

Let `p : X ⟶ Y` be a strict map of sequential
diagrams `ℕ ⥤ SSet` with mono transition maps on both sides. If each `pₙ` is sharp and each
transition square is homotopy cartesian, then the induced map `q : colim X ⟶ colim Y` (for
arbitrary colimit cocones) is sharp and every stage-to-colimit square is homotopy cartesian
(`simplicial_sharp_sequential_unions`). No cardinality bound is assumed.

Proof:
* `isSharp_of_seq_colim`: a sequential colimit, along monos, of sharp maps to a fixed base is
  sharp (pullback commutes with the colimit, then sequential weak gluing `SimplicialModelFunctionComplex`);
* for each `n`, `Zₙ = colim X ×_{colim Y} Yₙ` is the colimit of the stages
  `X_{n+m} ×_{colim Y} Yₙ ≅ X_{n+m} ×_{Y_{n+m}} Yₙ`, each sharp over `Yₙ`;
  so `Zₙ → Yₙ` is sharp; comparing with the constant sequence `Xₙ` (the composite transition
  squares are homotopy cartesian by pasting, `hc_tower`) gives a weak map `Xₙ → Zₙ`;
* every simplex of `colim Y` lies in some stage, so `q` is sharp (simplex criterion, as in
  surjective base detection); the stage squares follow.
-/

open CategoryTheory Limits MorphismProperty HomotopicalAlgebra Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.Seq

open StableAdams.GammaSpaceHomotopyTheory.ProperModelDerivedPullback StableAdams.GammaSpaceHomotopyTheory.StrictSequentialSpectrumModel StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.Sharp StableAdams.GammaSpaceHomotopyTheory.MappingComplexComponents
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.SharpCore

attribute [local instance] KanQuillen.modelCategory

/-! ### Generic sequential facts -/

/-- In a sequence with mono successor maps, every transition map is mono. -/
lemma mono_map_of_succ (F : ℕ ⥤ SSet.{u}) (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_succ n))))
    {i j : ℕ} (f : i ⟶ j) : Mono (F.map f) := by
  have h := leOfHom f
  induction j, h using Nat.le_induction with
  | base =>
    have : f = 𝟙 i := Subsingleton.elim _ _
    rw [this, F.map_id]; infer_instance
  | succ j hij ih =>
    have : f = homOfLE hij ≫ homOfLE (Nat.le_succ j) := Subsingleton.elim _ _
    rw [this, F.map_comp]
    have := ih (homOfLE hij)
    have := hF j
    exact mono_comp _ _

/-- The legs of a sequential colimit along monos are mono. -/
lemma mono_ι_of_isColimit (F : ℕ ⥤ SSet.{u}) (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_succ n))))
    {c : Cocone F} (hc : IsColimit c) (n : ℕ) : Mono (c.ι.app n) := by
  rw [NatTrans.mono_iff_mono_app]
  intro k
  rw [CategoryTheory.mono_iff_injective]
  intro a b h
  have hck := isColimitOfPreserves ((evaluation _ _).obj k) hc
  obtain ⟨j, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff' hck a b).1 h
  have := (NatTrans.mono_iff_mono_app _).1 (mono_map_of_succ F hF f) k
  exact (CategoryTheory.mono_iff_injective _).1 this hf

/-- **Sequential weak gluing for arbitrary colimit cocones.** -/
lemma weak_of_isColimit_nat {F G : ℕ ⥤ SSet.{u}}
    (hF : ∀ n, Mono (F.map (homOfLE (Nat.le_succ n))))
    (hG : ∀ n, Mono (G.map (homOfLE (Nat.le_succ n)))) (τ : F ⟶ G)
    (hτ : ∀ n, SSetW.IsWeakEquivalence (τ.app n)) {cF : Cocone F} {cG : Cocone G}
    (hcF : IsColimit cF) (hcG : IsColimit cG) (φ : cF.pt ⟶ cG.pt)
    (hφ : ∀ n, cF.ι.app n ≫ φ = τ.app n ≫ cG.ι.app n) : SSetW.IsWeakEquivalence φ := by
  have hα := SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_nat hF hG τ hτ
  let eF : colimit F ≅ cF.pt := colimit.isoColimitCocone ⟨cF, hcF⟩
  let eG : colimit G ≅ cG.pt := colimit.isoColimitCocone ⟨cG, hcG⟩
  have hφ' : φ = eF.inv ≫ colimMap τ ≫ eG.hom := by
    refine hcF.hom_ext fun n => ?_
    rw [hφ]
    have h1 : cF.ι.app n ≫ eF.inv = colimit.ι F n :=
      colimit.isoColimitCocone_ι_inv ⟨cF, hcF⟩ n
    have h2 : colimit.ι G n ≫ eG.hom = cG.ι.app n :=
      colimit.isoColimitCocone_ι_hom ⟨cG, hcG⟩ n
    rw [reassoc_of% h1, ι_colimMap_assoc, h2]
  rw [hφ']
  exact (SSetW.isWeakEquivalence_of_isIso _).comp (hα.comp (SSetW.isWeakEquivalence_of_isIso _))

@[reassoc]
lemma PB_map_fst' {B A : SSet.{u}} (a : A ⟶ B) {V W : Over B} (φ : V ⟶ W) :
    (PB a).map φ ≫ pullback.fst W.hom a = pullback.fst V.hom a ≫ φ.left :=
  pullback.lift_fst _ _ _

@[reassoc]
lemma PB_map_snd' {B A : SSet.{u}} (a : A ⟶ B) {V W : Over B} (φ : V ⟶ W) :
    (PB a).map φ ≫ pullback.snd W.hom a = pullback.snd V.hom a :=
  pullback.lift_snd _ _ _

/-- Base change along `a` and along `a'` commute with the comparison over `u`. -/
lemma PB_sharpMap {B A A' : SSet.{u}} (a : A ⟶ B) (a' : A' ⟶ B) (u : A ⟶ A') (hu : u ≫ a' = a)
    {V W : Over B} (φ : V ⟶ W) :
    (PB a).map φ ≫ sharpMap W.hom a a' u hu = sharpMap V.hom a a' u hu ≫ (PB a').map φ := by
  apply pullback.hom_ext
  · rw [Category.assoc, sharpMap_fst, PB_map_fst', Category.assoc, PB_map_fst', sharpMap_fst_assoc]
  · rw [Category.assoc, sharpMap_snd, ← Category.assoc, PB_map_snd', Category.assoc,
      PB_map_snd', sharpMap_snd]

lemma lift_PB_map {B T A : SSet.{u}} (s : A ⟶ B) {V W : Over B} (φ : V ⟶ W) (x : T ⟶ V.left)
    (y : T ⟶ A) (h : x ≫ V.hom = y ≫ s) :
    pullback.lift x y h ≫ (PB s).map φ =
      pullback.lift (x ≫ φ.left) y (by rw [Category.assoc, CategoryTheory.Over.w, h]) := by
  apply pullback.hom_ext
  · rw [Category.assoc, PB_map_fst', pullback.lift_fst_assoc, pullback.lift_fst]
  · rw [Category.assoc, PB_map_snd', pullback.lift_snd, pullback.lift_snd]

/-! ### Step 1: sequential colimits of sharp maps to a fixed base -/

/-- **A sequential colimit, along monos, of sharp maps to a fixed base `B` is sharp.** -/
theorem isSharp_of_seq_colim {Z : ℕ ⥤ SSet.{u}}
    (hZ : ∀ n, Mono (Z.map (homOfLE (Nat.le_succ n)))) {cZ : Cocone Z} (hcZ : IsColimit cZ)
    {B : SSet.{u}} (z : cZ.pt ⟶ B) (hz : ∀ n, IsSharp (cZ.ι.app n ≫ z)) : IsSharp z := by
  intro A A' a a' u hu hw
  have hL := Over.isColimitLiftCocone cZ z hcZ
  have hdA := isColimitOfPreserves (PB a) hL
  have hdA' := isColimitOfPreserves (PB a') hL
  let L := Over.lift Z (cZ.ι ≫ (Functor.const ℕ).map z)
  let τ : L ⋙ PB a ⟶ L ⋙ PB a' :=
    { app := fun n => sharpMap (cZ.ι.app n ≫ z) a a' u hu
      naturality := fun m n f => PB_sharpMap a a' u hu (L.map f) }
  refine weak_of_isColimit_nat (fun n => PB_map_mono' a _ (hZ n))
    (fun n => PB_map_mono' a' _ (hZ n)) τ (fun n => hz n a a' u hu hw) hdA hdA'
    (sharpMap z a a' u hu) fun n => PB_sharpMap a a' u hu _

/-! ### Homotopy-cartesian composite transition squares -/

lemma hc_congr {A B D P : SSet.{u}} {a a' : A ⟶ D} {b : B ⟶ D} {pa : P ⟶ A} {pb pb' : P ⟶ B}
    {w : pa ≫ a = pb ≫ b} (ha : a = a') (hb : pb = pb')
    (h : IsHomotopyCartesian sSetFact a b pa pb w) :
    IsHomotopyCartesian sSetFact a' b pa pb' (by rw [← ha, ← hb]; exact w) := by
  subst ha hb; exact h

lemma isPullback_congr_right {P X Y Z : SSet.{u}} {t : P ⟶ X} {l : P ⟶ Y} {r r' : X ⟶ Z}
    {b : Y ⟶ Z} (h : IsPullback t l r b) (e : r = r') : IsPullback t l r' b := by
  subst e; exact h

section Tower

variable {X Y : ℕ ⥤ SSet.{u}} (p : X ⟶ Y) (hp : ∀ n, IsSharp (p.app n))
  (htr : ∀ n, IsHomotopyCartesian sSetFact (Y.map (homOfLE (Nat.le_succ n))) (p.app (n + 1))
    (p.app n) (X.map (homOfLE (Nat.le_succ n))) (p.naturality _).symm)

include hp htr in
/-- **Composite transition squares are homotopy cartesian** (pasting). -/
theorem hc_tower (i : ℕ) : ∀ (j : ℕ) (h : i ≤ j),
    IsHomotopyCartesian sSetFact (Y.map (homOfLE h)) (p.app j) (p.app i) (X.map (homOfLE h))
      (p.naturality _).symm := by
  intro j h
  induction j, h using Nat.le_induction with
  | base =>
    have e : (homOfLE (le_refl i) : i ⟶ i) = 𝟙 i := Subsingleton.elim _ _
    have h0 : IsHomotopyCartesian sSetFact (𝟙 (Y.obj i)) (p.app i) (p.app i) (𝟙 (X.obj i))
        (by simp) :=
      hc_of_isPullback (IsPullback.of_horiz_isIso ⟨by simp⟩) (hp i) _
    exact hc_congr (by rw [e, Y.map_id]) (by rw [e, X.map_id]) h0
  | succ j hij ih =>
    have hpaste := PointedSimplicialSetModel.sSet_isHomotopyCartesian_paste _ _ _ _ _ _ _ _ _ ih (htr j)
    have e : (homOfLE (Nat.le_succ_of_le hij) : i ⟶ j + 1) =
        homOfLE hij ≫ homOfLE (Nat.le_succ j) := Subsingleton.elim _ _
    exact hc_congr (by rw [e, Y.map_comp]) (by rw [e, X.map_comp]) hpaste

end Tower

/-! ### The main theorem -/

/-- The shift `m ↦ n + m` of `ℕ`. -/
abbrev shift (n : ℕ) : ℕ ⥤ ℕ :=
  (show Monotone (fun m : ℕ => n + m) from fun _ _ h => Nat.add_le_add_left h n).functor

instance (n : ℕ) : (shift n).Final :=
  (Monotone.final_functor_iff _).2 fun j => ⟨j, Nat.le_add_left j n⟩

/-- The square `Y_n → Y_k`, `id`, `Y_k → colim Y` (mono), `Y_n → colim Y` is a pullback. -/
lemma isPullback_id_of_mono {A B C : SSet.{u}} (f : A ⟶ B) (m : B ⟶ C) [Mono m] :
    IsPullback f (𝟙 A) m (f ≫ m) := by
  have := IsPullback.paste_horiz (IsPullback.of_vert_isIso (fst := f) (snd := 𝟙 A) (f := 𝟙 B)
    (g := f) ⟨by simp⟩) (IsKernelPair.id_of_mono m)
  simpa using this

/-- **Sharp sequential unions.** For a strict map `p : X ⟶ Y` of sequential
diagrams with mono transitions on both sides, each `pₙ` sharp and each transition square
homotopy cartesian, the induced map `q` of (arbitrary) colimits is sharp and every
stage-to-colimit square is homotopy cartesian. -/
theorem simplicial_sharp_sequential_unions {X Y : ℕ ⥤ SSet.{u}} (p : X ⟶ Y)
    (hX : ∀ n, Mono (X.map (homOfLE (Nat.le_succ n))))
    (hY : ∀ n, Mono (Y.map (homOfLE (Nat.le_succ n))))
    (hp : ∀ n, IsSharp (p.app n))
    (htr : ∀ n, IsHomotopyCartesian sSetFact (Y.map (homOfLE (Nat.le_succ n))) (p.app (n + 1))
      (p.app n) (X.map (homOfLE (Nat.le_succ n))) (p.naturality _).symm)
    {cX : Cocone X} {cY : Cocone Y} (hcX : IsColimit cX) (hcY : IsColimit cY)
    (q : cX.pt ⟶ cY.pt) (hq : ∀ n, cX.ι.app n ≫ q = p.app n ≫ cY.ι.app n) :
    IsSharp q ∧ ∀ n, IsHomotopyCartesian sSetFact (cY.ι.app n) q (p.app n) (cX.ι.app n)
      (hq n).symm := by
  have hmY := mono_ι_of_isColimit Y hY hcY
  -- for each `n`: `Zₙ → Yₙ` sharp and `Xₙ → Zₙ` weak
  have key : ∀ n, IsSharp (pullback.snd q (cY.ι.app n)) ∧
      weakEquivalences SSet.{u} (pullback.lift (cX.ι.app n) (p.app n) (hq n)) := by
    intro n
    set s := cY.ι.app n
    have hW : IsColimit (cX.whisker (shift n)) :=
      (Functor.Final.isColimitWhiskerEquiv (shift n) cX).symm hcX
    have hd := isColimitOfPreserves (PB s) (Over.isColimitLiftCocone (cX.whisker (shift n)) q hW)
    -- the stages
    have hstage : ∀ m : ℕ, IsPullback (pullback.fst (cX.ι.app (n + m) ≫ q) s)
        (pullback.snd (cX.ι.app (n + m) ≫ q) s) (p.app (n + m))
        (Y.map (homOfLE (Nat.le_add_right n m))) := by
      intro m
      have := hmY (n + m)
      have hs : s = Y.map (homOfLE (Nat.le_add_right n m)) ≫ cY.ι.app (n + m) :=
        (cY.w _).symm
      have outer : IsPullback (pullback.fst (cX.ι.app (n + m) ≫ q) s)
          (pullback.snd (cX.ι.app (n + m) ≫ q) s ≫ 𝟙 _) (p.app (n + m) ≫ cY.ι.app (n + m))
          s := by
        rw [Category.comp_id]
        exact isPullback_congr_right (IsPullback.of_hasPullback _ _) (hq _)
      refine IsPullback.of_bot outer ?_ (hs ▸ isPullback_id_of_mono _ _)
      rw [← cancel_mono (cY.ι.app (n + m)), Category.assoc, ← hq, Category.assoc, ← hs]
      exact pullback.condition
    -- mono transitions of the stage diagram
    have hDmono : ∀ m : ℕ, Mono ((Over.lift (shift n ⋙ X)
        ((cX.whisker (shift n)).ι ≫ (Functor.const ℕ).map q) ⋙ PB s).map
          (homOfLE (Nat.le_succ m))) :=
      fun m => PB_map_mono' s _ (mono_map_of_succ X hX _)
    -- (i) sharpness of `Zₙ → Yₙ`
    have hZ : IsSharp (pullback.snd q s) := by
      refine isSharp_of_seq_colim hDmono hd (pullback.snd q s) fun m => ?_
      erw [Functor.mapCocone_ι_app, PB_map_snd']
      exact IsSharp.of_isPullback (hstage m) (hp (n + m))
    refine ⟨hZ, ?_⟩
    -- (ii) the comparison with the constant sequence
    let κ : (Functor.const ℕ).obj (X.obj n) ⟶ Over.lift (shift n ⋙ X)
        ((cX.whisker (shift n)).ι ≫ (Functor.const ℕ).map q) ⋙ PB s :=
      { app := fun m => pullback.lift (X.map (homOfLE (Nat.le_add_right n m))) (p.app n)
          (by change X.map _ ≫ (cX.ι.app (n + m) ≫ q) = _; rw [cX.w_assoc, hq])
        naturality := fun m m' f => by
          erw [Functor.const_obj_map, Category.id_comp, Functor.comp_map, lift_PB_map]
          congr 1
          change _ = _ ≫ X.map _
          rw [← X.map_comp]
          exact congrArg X.map (Subsingleton.elim _ _) }
    have hκ : ∀ m, SSetW.IsWeakEquivalence (κ.app m) := by
      intro m
      have h1 := (isHomotopyCartesian_iff_of_isSharp _ _ _ _ _ (hp (n + m))).1
        (hc_tower p hp htr n (n + m) (Nat.le_add_right n m))
      have e : κ.app m ≫ (hstage m).isoPullback.hom =
          pullback.lift (X.map (homOfLE (Nat.le_add_right n m))) (p.app n)
            (p.naturality _).symm.symm := by
        apply pullback.hom_ext
        · erw [Category.assoc, IsPullback.isoPullback_hom_fst]
          exact (pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm
        · erw [Category.assoc, IsPullback.isoPullback_hom_snd]
          exact (pullback.lift_snd _ _ _).trans (pullback.lift_snd _ _ _).symm
      exact (W_of_iso_arrow (Iso.refl _) (hstage m).isoPullback
        (by erw [Iso.refl_hom, Category.id_comp]; exact e)).2 h1
    refine weak_of_isColimit_nat (fun _ => by simp; infer_instance) hDmono κ hκ
      (isColimitConstCocone ℕ (X.obj n)) hd _ fun m => ?_
    erw [Functor.mapCocone_ι_app, lift_PB_map]
    change 𝟙 _ ≫ _ = _
    erw [Category.id_comp]
    congr 1
    exact (cX.w _).symm
  -- `q` is sharp
  have hqs : IsSharp q := by
    refine isSharp_of_simplex_lifts q fun k b => ?_
    obtain ⟨n, y, hy⟩ := Types.jointly_surjective_of_isColimit
      (isColimitOfPreserves ((evaluation _ _).obj (Opposite.op k)) hcY) (SSet.yonedaEquiv b)
    refine ⟨_, _, _, _, cY.ι.app n, SSet.yonedaEquiv.symm y, IsPullback.of_hasPullback q _,
      (key n).1, ?_⟩
    apply SSet.yonedaEquiv.injective
    rw [SSet.yonedaEquiv_comp, Equiv.apply_symm_apply]
    exact hy
  refine ⟨hqs, fun n => ?_⟩
  exact (isHomotopyCartesian_iff_of_isSharp _ _ _ _ _ hqs).2 (key n).2

end StableAdams.GammaSpaceHomotopyTheory.HammockTwoSidedGrothendieck.Seq
