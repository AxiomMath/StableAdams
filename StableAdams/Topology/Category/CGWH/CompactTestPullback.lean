module

public import StableAdams.AlgebraicTopology.Spectra.Sequential.OmegaSpectrum.Replacement.Diagram
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Connected.Separation
import Mathlib.Topology.UniformSpace.Uniformizable
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Compact-test pullbacks of based spaces

A commutative square of based spaces is a *compact-test pullback* when, for every compact
Hausdorff test space `T`, continuous maps `T → P` correspond bijectively (by the two projections)
to compatible pairs of maps `T → A`, `T → B`. Such squares are preserved by the loop functor
(`IsCTPullback.loop`, by uncurrying), hence by its iterates, and the singular functor sends them
to pullback squares of pointed simplicial sets (`IsCTPullback.isPullback_sing`).
-/

open CategoryTheory Limits Opposite Simplicial Topology unitInterval

universe u

namespace StableAdams.GammaSpaceHomotopyTheory

/-- A pointwise criterion for pullback squares of pointed simplicial sets. -/
theorem PtSSet.isPullback_of_pointwise {P A B C : PtSSet.{u}} {pa : P ⟶ A} {pb : P ⟶ B}
    {f : A ⟶ C} {g : B ⟶ C} (w : pa ≫ f = pb ≫ g)
    (hinj : ∀ K (x y : P.obj K), (pa.app K).toFun x = (pa.app K).toFun y →
      (pb.app K).toFun x = (pb.app K).toFun y → x = y)
    (hsurj : ∀ K (a : A.obj K) (b : B.obj K), (f.app K).toFun a = (g.app K).toFun b →
      ∃ x : P.obj K, (pa.app K).toFun x = a ∧ (pb.app K).toFun x = b) :
    IsPullback pa pb f g := by
  classical
  have hw : ∀ (s : PullbackCone f g) K z,
      (f.app K).toFun ((s.fst.app K).toFun z) = (g.app K).toFun ((s.snd.app K).toFun z) :=
    fun s K z => congrArg (fun φ : s.pt ⟶ C => (φ.app K).toFun z) s.condition
  let lf : ∀ (s : PullbackCone f g) K, s.pt.obj K → P.obj K :=
    fun s K z => Classical.choose (hsurj K _ _ (hw s K z))
  have lf₁ : ∀ s K z, (pa.app K).toFun (lf s K z) = (s.fst.app K).toFun z :=
    fun s K z => (Classical.choose_spec (hsurj K _ _ (hw s K z))).1
  have lf₂ : ∀ s K z, (pb.app K).toFun (lf s K z) = (s.snd.app K).toFun z :=
    fun s K z => (Classical.choose_spec (hsurj K _ _ (hw s K z))).2
  let lift : ∀ s : PullbackCone f g, s.pt ⟶ P := fun s =>
    { app := fun K => ⟨lf s K, hinj K _ _ (by rw [lf₁, (s.fst.app K).map_point, (pa.app K).map_point])
          (by rw [lf₂, (s.snd.app K).map_point, (pb.app K).map_point])⟩
      naturality := fun K L θ => by
        apply Pointed.Hom.ext
        funext z
        apply hinj L
        · change (pa.app L).toFun (lf s L ((s.pt.map θ).toFun z)) =
            (pa.app L).toFun ((P.map θ).toFun (lf s K z))
          rw [lf₁]
          have h1 := congrArg (fun φ => φ.toFun z) (s.fst.naturality θ)
          have h2 := congrArg (fun φ => φ.toFun (lf s K z)) (pa.naturality θ)
          simp only [Pointed.Hom.comp_toFun', Function.comp_apply] at h1 h2
          rw [h1, h2, lf₁]
        · change (pb.app L).toFun (lf s L ((s.pt.map θ).toFun z)) =
            (pb.app L).toFun ((P.map θ).toFun (lf s K z))
          rw [lf₂]
          have h1 := congrArg (fun φ => φ.toFun z) (s.snd.naturality θ)
          have h2 := congrArg (fun φ => φ.toFun (lf s K z)) (pb.naturality θ)
          simp only [Pointed.Hom.comp_toFun', Function.comp_apply] at h1 h2
          rw [h1, h2, lf₂] }
  refine IsPullback.of_isLimit (c := PullbackCone.mk pa pb w)
    (PullbackCone.IsLimit.mk w lift (fun s => ?_) (fun s => ?_) (fun s m h₁ h₂ => ?_))
  · apply NatTrans.ext
    funext K
    apply Pointed.Hom.ext
    funext z
    exact lf₁ s K z
  · apply NatTrans.ext
    funext K
    apply Pointed.Hom.ext
    funext z
    exact lf₂ s K z
  · apply NatTrans.ext
    funext K
    apply Pointed.Hom.ext
    funext z
    apply hinj K
    · change (pa.app K).toFun ((m.app K).toFun z) = (pa.app K).toFun (lf s K z)
      rw [lf₁]
      exact congrArg (fun φ : s.pt ⟶ A => (φ.app K).toFun z) h₁
    · change (pb.app K).toFun ((m.app K).toFun z) = (pb.app K).toFun (lf s K z)
      rw [lf₂]
      exact congrArg (fun φ : s.pt ⟶ B => (φ.app K).toFun z) h₂

namespace PtTop

/-- A commutative square of based spaces that is a pullback for compact Hausdorff tests. -/
structure IsCTPullback {P A B C : PtTop.{u}} (pa : P ⟶ A) (pb : P ⟶ B) (f : A ⟶ C) (g : B ⟶ C) :
    Prop where
  w : pa ≫ f = pb ≫ g
  inj : ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T] (h h' : C(T, P.X)),
    pa.f.comp h = pa.f.comp h' → pb.f.comp h = pb.f.comp h' → h = h'
  surj : ∀ (T : Type u) [TopologicalSpace T] [CompactSpace T] [T2Space T] (a : C(T, A.X))
    (b : C(T, B.X)), f.f.comp a = g.f.comp b → ∃ h : C(T, P.X), pa.f.comp h = a ∧ pb.f.comp h = b

variable {P A B C : PtTop.{u}} {pa : P ⟶ A} {pb : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}

lemma IsCTPullback.inj_point (hP : IsCTPullback pa pb f g) (x y : P.X) (h1 : pa.f x = pa.f y)
    (h2 : pb.f x = pb.f y) : x = y := by
  have := hP.inj PUnit (ContinuousMap.const _ x) (ContinuousMap.const _ y)
    (ContinuousMap.ext fun _ => h1) (ContinuousMap.ext fun _ => h2)
  exact congrArg (fun φ : C(PUnit, P.X) => φ PUnit.unit) this

/-- An element of `Ω X` as a path. -/
abbrev toPath {X : PtTop.{u}} (γ : (loop X).X) : Path X.pt X.pt := γ

lemma loopMap_apply {X Y : PtTop.{u}} (φ : X ⟶ Y) (γ : (loop X).X) (t : I) :
    toPath ((loopMap φ).f γ) t = φ.f (toPath γ t) := rfl

/-- **Loops preserve compact-test pullbacks.** -/
theorem IsCTPullback.loop (hP : IsCTPullback pa pb f g) :
    IsCTPullback (loopMap pa) (loopMap pb) (loopMap f) (loopMap g) := by
  refine ⟨?_, fun T _ _ _ h h' e₁ e₂ => ?_, fun T _ _ _ a b e => ?_⟩
  · change loopFunctor.map pa ≫ loopFunctor.map f = loopFunctor.map pb ≫ loopFunctor.map g
    rw [← Functor.map_comp, ← Functor.map_comp, hP.w]
  · let H : C(T × I, P.X) := ⟨fun p => toPath (h p.1) p.2, Path.continuous_uncurry_iff.2 h.continuous⟩
    let H' : C(T × I, P.X) := ⟨fun p => toPath (h' p.1) p.2, Path.continuous_uncurry_iff.2 h'.continuous⟩
    have := hP.inj (T × I) H H'
      (ContinuousMap.ext fun p => congrArg (fun φ : C(T, (PtTop.loop A).X) => toPath (φ p.1) p.2) e₁)
      (ContinuousMap.ext fun p => congrArg (fun φ : C(T, (PtTop.loop B).X) => toPath (φ p.1) p.2) e₂)
    ext s
    apply Path.ext
    funext t
    exact congrArg (fun φ : C(T × I, P.X) => φ (s, t)) this
  · let a' : C(T × I, A.X) := ⟨fun p => toPath (a p.1) p.2, Path.continuous_uncurry_iff.2 a.continuous⟩
    let b' : C(T × I, B.X) := ⟨fun p => toPath (b p.1) p.2, Path.continuous_uncurry_iff.2 b.continuous⟩
    obtain ⟨H, hH₁, hH₂⟩ := hP.surj (T × I) a' b'
      (ContinuousMap.ext fun p => congrArg (fun φ : C(T, (PtTop.loop C).X) => toPath (φ p.1) p.2) e)
    have hH : ∀ p, pa.f (H p) = toPath (a p.1) p.2 ∧ pb.f (H p) = toPath (b p.1) p.2 := fun p =>
      ⟨congrArg (fun φ : C(T × I, A.X) => φ p) hH₁, congrArg (fun φ : C(T × I, B.X) => φ p) hH₂⟩
    have hend : ∀ (s : T) (t : I), (t = 0 ∨ t = 1) → H (s, t) = P.pt := by
      intro s t ht
      apply hP.inj_point
      · rw [(hH (s, t)).1, pa.map_pt]
        rcases ht with rfl | rfl
        · exact (toPath (a s)).source
        · exact (toPath (a s)).target
      · rw [(hH (s, t)).2, pb.map_pt]
        rcases ht with rfl | rfl
        · exact (toPath (b s)).source
        · exact (toPath (b s)).target
    let h : C(T, (PtTop.loop P).X) :=
      ⟨fun s => (⟨⟨fun t => H (s, t), H.continuous.comp (continuous_const.prodMk continuous_id)⟩,
        hend s 0 (Or.inl rfl), hend s 1 (Or.inr rfl)⟩ : Path P.pt P.pt),
        Path.continuous_uncurry_iff.1 H.continuous⟩
    refine ⟨h, ?_, ?_⟩
    · ext s
      apply Path.ext
      funext t
      exact (hH (s, t)).1
    · ext s
      apply Path.ext
      funext t
      exact (hH (s, t)).2

/-- Iterated loops preserve compact-test pullbacks. -/
theorem IsCTPullback.iterLoop (i : ℕ) :
    ∀ {P A B C : PtTop.{u}} {pa : P ⟶ A} {pb : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C},
      IsCTPullback pa pb f g →
        IsCTPullback ((iterLoopFunctor i).map pa) ((iterLoopFunctor i).map pb)
          ((iterLoopFunctor i).map f) ((iterLoopFunctor i).map g) := by
  induction i with
  | zero => exact fun h => h
  | succ i ih => exact fun h => ih h.loop

end PtTop

end StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.GammaSpaceHomotopyTheory

namespace PtTop

variable {P A B C : PtTop.{u}} {pa : P ⟶ A} {pb : P ⟶ B} {f : A ⟶ C} {g : B ⟶ C}

lemma singMap_equiv {X Y : PtTop.{u}} (φ : X ⟶ Y) (K : SimplexCategoryᵒᵖ) (x : (sing X).obj K) :
    Y.X.toSSetObjEquiv K (((singMap φ).app K).toFun x) = φ.f.comp (X.X.toSSetObjEquiv K x) := rfl

/-- **The singular functor sends compact-test pullbacks to pullbacks.** -/
theorem IsCTPullback.isPullback_sing (hP : IsCTPullback pa pb f g) :
    IsPullback (singMap pa) (singMap pb) (singMap f) (singMap g) := by
  refine PtSSet.isPullback_of_pointwise ?_ (fun K x y h₁ h₂ => ?_) (fun K a b hab => ?_)
  · change singFunctor.map pa ≫ singFunctor.map f = singFunctor.map pb ≫ singFunctor.map g
    rw [← Functor.map_comp, ← Functor.map_comp, hP.w]
  · let T := ULift.{u} (Convexity.StdSimplex ℝ (Fin (K.unop.len + 1)))
    have : T2Space T := (SimplexCategory.toTopSet K.unop).symm.t2Space
    let dn : C(T, Convexity.StdSimplex ℝ (Fin (K.unop.len + 1))) :=
      ⟨ULift.down, continuous_uliftDown⟩
    have e₁ := congrArg (A.X.toSSetObjEquiv K) h₁
    have e₂ := congrArg (B.X.toSSetObjEquiv K) h₂
    rw [singMap_equiv, singMap_equiv] at e₁ e₂
    have := hP.inj T ((P.X.toSSetObjEquiv K x).comp dn) ((P.X.toSSetObjEquiv K y).comp dn)
      (by rw [← ContinuousMap.comp_assoc, e₁]; rfl) (by rw [← ContinuousMap.comp_assoc, e₂]; rfl)
    apply (P.X.toSSetObjEquiv K).injective
    ext z
    exact congrArg (fun φ : C(T, P.X) => φ ⟨z⟩) this
  · let T := ULift.{u} (Convexity.StdSimplex ℝ (Fin (K.unop.len + 1)))
    have : T2Space T := (SimplexCategory.toTopSet K.unop).symm.t2Space
    let dn : C(T, Convexity.StdSimplex ℝ (Fin (K.unop.len + 1))) :=
      ⟨ULift.down, continuous_uliftDown⟩
    let up : C(Convexity.StdSimplex ℝ (Fin (K.unop.len + 1)), T) := ⟨ULift.up, continuous_uliftUp⟩
    have e := congrArg (C.X.toSSetObjEquiv K) hab
    rw [singMap_equiv, singMap_equiv] at e
    obtain ⟨h, h₁, h₂⟩ := hP.surj T ((A.X.toSSetObjEquiv K a).comp dn)
      ((B.X.toSSetObjEquiv K b).comp dn) (by rw [← ContinuousMap.comp_assoc, e]; rfl)
    refine ⟨(P.X.toSSetObjEquiv K).symm (h.comp up), ?_, ?_⟩
    · apply (A.X.toSSetObjEquiv K).injective
      refine (singMap_equiv pa K ((P.X.toSSetObjEquiv K).symm (h.comp up))).trans ?_
      rw [Equiv.apply_symm_apply, ← ContinuousMap.comp_assoc, h₁]
      rfl
    · apply (B.X.toSSetObjEquiv K).injective
      refine (singMap_equiv pb K ((P.X.toSSetObjEquiv K).symm (h.comp up))).trans ?_
      rw [Equiv.apply_symm_apply, ← ContinuousMap.comp_assoc, h₂]
      rfl

end PtTop

end StableAdams.GammaSpaceHomotopyTheory
