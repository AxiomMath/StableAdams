module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Equalizers
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.CompactTestHomeomorph
import Mathlib.CategoryTheory.Limits.Types.Pullbacks
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Realized pullbacks are compact-test pullbacks

For a pullback square `P → X, P → Y` over `f : X ⟶ Z`, `g : Y ⟶ Z` of simplicial sets, the
comparison `|P| → {(x, y) ∈ |X| × |Y| | |f| x = |g| y}` is a compact-test homeomorphism
(`isCTHomeo_pbMap`): a continuous bijection whose inverse is continuous along compact Hausdorff
test maps. Consequently compatible pairs of maps from compact Hausdorff spaces lift uniquely
and continuously to `|P|` (`exists_lift_of_isPullback`, `eq_of_isPullback`).
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Topology

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.Serre

namespace QuillenPullback

open StableAdams.GammaSpaceHomotopyTheory.Equalizers StableAdams.GammaSpaceHomotopyTheory.ProdSimplex

/-- A map from a compact Hausdorff space is continuous into the kification. -/
lemma continuous_toKSpace_of_compact {Y T : Type u} [TopologicalSpace Y] [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (f : C(T, Y)) : @Continuous T (KSpace Y) _ _ f := by
  let S : CompHaus.{u} := CompHaus.of T
  let F : (Σ (i : (T : CompHaus.{u}) × C(T, Y)), i.fst) → KSpace Y := fun ⟨⟨_, i⟩, s⟩ ↦ i s
  have h1 : Continuous F := continuous_coinduced_rng
  exact h1.comp (continuous_sigmaMk (σ := fun i : (T : CompHaus.{u}) × C(T, Y) => i.fst)
    (i := ⟨S, f⟩))

variable {P X Y Z : SSet.{u}}

/-- The subcomplex `pbSub p q` is a pullback of `p` and `q` (copy of `CGLimits.isPullback_pbSub`). -/
theorem isPullback_pbSub' (p : X ⟶ Z) (q : Y ⟶ Z) :
    IsPullback ((pbSub p q).ι ≫ fst X Y) ((pbSub p q).ι ≫ snd X Y) p q := by
  have w : ((pbSub p q).ι ≫ fst X Y) ≫ p = ((pbSub p q).ι ≫ snd X Y) ≫ q := by
    rw [Category.assoc, Category.assoc]
    exact eqSub_ι_comp _ _
  refine ⟨⟨w⟩, ⟨evaluationJointlyReflectsLimits _ fun n => ?_⟩⟩
  refine (isLimitMapConePullbackConeEquiv _ w).2 ?_
  refine (Types.isPullback_iff _ _ _ _).2 ⟨?_, ?_, ?_⟩ |>.isLimit
  · exact congrArg (fun φ => φ.app n) w
  · rintro ⟨⟨a, b⟩, h⟩ ⟨⟨a', b'⟩, h'⟩ ⟨h1, h2⟩
    exact Subtype.ext (Prod.ext h1 h2)
  · intro a b h
    exact ⟨⟨(a, b), h⟩, rfl, rfl⟩

/-- The topological fibre product `{(x, y) | |f| x = |g| y}` of the realizations. -/
def PbSet (f : X ⟶ Z) (g : Y ⟶ Z) : Set (|X| × |Y|) :=
  {p | SSet.toTop.map f p.1 = SSet.toTop.map g p.2}

/-- The comparison map from the realization of a commutative square. -/
def pbMap {f : X ⟶ Z} {g : Y ⟶ Z} (fst : P ⟶ X) (snd : P ⟶ Y) (w : fst ≫ f = snd ≫ g) :
    |P| → PbSet f g :=
  fun x => ⟨(SSet.toTop.map fst x, SSet.toTop.map snd x), by
    change (SSet.toTop.map fst ≫ SSet.toTop.map f) x = (SSet.toTop.map snd ≫ SSet.toTop.map g) x
    rw [← Functor.map_comp, ← Functor.map_comp, w]⟩

lemma pbMap_apply {f : X ⟶ Z} {g : Y ⟶ Z} (fst : P ⟶ X) (snd : P ⟶ Y) (w : fst ≫ f = snd ≫ g)
    (x : |P|) : (pbMap fst snd w x : |X| × |Y|) = (SSet.toTop.map fst x, SSet.toTop.map snd x) :=
  rfl

/-- The identity from the kified subspace to the topological fibre product. -/
def kToPb (f : X ⟶ Z) (g : Y ⟶ Z) :
    {x : KSpace (|X| × |Y|) //
      SSet.toTop.map f (x : |X| × |Y|).1 = SSet.toTop.map g (x : |X| × |Y|).2} → PbSet f g :=
  fun x => ⟨x.1, x.2⟩

lemma isCTHomeo_kToPb (f : X ⟶ Z) (g : Y ⟶ Z) : IsCTHomeo (kToPb f g) := by
  have hbij : Function.Bijective (kToPb f g) :=
    ⟨fun x y h => Subtype.ext (congrArg Subtype.val h), fun p => ⟨⟨p.1, p.2⟩, rfl⟩⟩
  refine ⟨?_, hbij, fun T _ _ _ h hh => ?_⟩
  · have : @Continuous {x : KSpace (|X| × |Y|) //
        SSet.toTop.map f (x : |X| × |Y|).1 = SSet.toTop.map g (x : |X| × |Y|).2} (|X| × |Y|) _ _
        fun x => (x.1 : |X| × |Y|) :=
      (continuous_ofKSpace (|X| × |Y|)).comp continuous_subtype_val
    exact this.subtype_mk _
  · have e : Function.surjInv hbij.2 ∘ h = fun t => ⟨(h t).1, (h t).2⟩ := by
      funext t
      apply hbij.1
      rw [Function.comp_apply, Function.surjInv_eq hbij.2]
      rfl
    rw [e]
    have hc : @Continuous T (KSpace (|X| × |Y|)) _ _ (fun t => ((h t : PbSet f g) : |X| × |Y|)) :=
      continuous_toKSpace_of_compact ⟨_, continuous_subtype_val.comp hh⟩
    exact hc.subtype_mk _

/-- **Realized pullbacks are compact-test pullbacks.** -/
theorem isCTHomeo_pbMap {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}
    (sq : IsPullback fst snd f g) : IsCTHomeo (pbMap fst snd sq.w) := by
  let e := sq.isoIsPullback _ _ (isPullback_pbSub' f g)
  let φ := TopCat.homeoOfIso (SSet.toTop.mapIso e)
  have h1 : IsCTHomeo (kToPb f g ∘ pullbackHomeo f g) :=
    (isCTHomeo_kToPb f g).comp (pullbackHomeo f g).isCTHomeo
  have h2 := h1.comp φ.isCTHomeo
  have key : pbMap fst snd sq.w = (kToPb f g ∘ pullbackHomeo f g) ∘ φ := by
    funext x
    apply Subtype.ext
    change _ = ((pullbackHomeo f g (φ x)).1 : |X| × |Y|)
    rw [pullbackHomeo_apply, pbMap_apply]
    change _ = (SSet.toTop.map ((pbSub f g).ι ≫ CartesianMonoidalCategory.fst X Y)
        (SSet.toTop.map e.hom x), SSet.toTop.map ((pbSub f g).ι ≫
          CartesianMonoidalCategory.snd X Y) (SSet.toTop.map e.hom x))
    rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
      ← Functor.map_comp, IsPullback.isoIsPullback_hom_fst, IsPullback.isoIsPullback_hom_snd]
  rw [key]
  exact h2

variable {fst : P ⟶ X} {snd : P ⟶ Y} {f : X ⟶ Z} {g : Y ⟶ Z}

/-- Points of a realized pullback are determined by their two projections. -/
theorem eq_of_isPullback (sq : IsPullback fst snd f g) {x y : |P|}
    (h1 : SSet.toTop.map fst x = SSet.toTop.map fst y)
    (h2 : SSet.toTop.map snd x = SSet.toTop.map snd y) : x = y :=
  (isCTHomeo_pbMap sq).bijective.1 (Subtype.ext (Prod.ext h1 h2))

/-- Every point of the topological fibre product comes from the realized pullback. -/
theorem exists_point_of_isPullback (sq : IsPullback fst snd f g) (a : |X|) (b : |Y|)
    (h : SSet.toTop.map f a = SSet.toTop.map g b) :
    ∃ x : |P|, SSet.toTop.map fst x = a ∧ SSet.toTop.map snd x = b := by
  obtain ⟨x, hx⟩ := (isCTHomeo_pbMap sq).bijective.2 ⟨(a, b), h⟩
  exact ⟨x, congrArg (fun p : PbSet f g => (p : |X| × |Y|).1) hx,
    congrArg (fun p : PbSet f g => (p : |X| × |Y|).2) hx⟩

/-- **Compact lifting through a realized pullback**: compatible maps from a compact Hausdorff
space lift continuously to the realization of the pullback. -/
theorem exists_lift_of_isPullback (sq : IsPullback fst snd f g) {T : Type} [TopologicalSpace T]
    [CompactSpace T] [T2Space T] (a : C(T, |X|)) (b : C(T, |Y|))
    (h : ∀ t, SSet.toTop.map f (a t) = SSet.toTop.map g (b t)) :
    ∃ c : C(T, |P|), (∀ t, SSet.toTop.map fst (c t) = a t) ∧
      ∀ t, SSet.toTop.map snd (c t) = b t := by
  have hP := isCTHomeo_pbMap sq
  let k : T → PbSet f g := fun t => ⟨(a t, b t), h t⟩
  have hk : Continuous k := (a.continuous.prodMk b.continuous).subtype_mk _
  refine ⟨⟨hP.inv ∘ k, hP.test₀ T k hk⟩, fun t => ?_, fun t => ?_⟩
  · exact congrArg (fun p : PbSet f g => (p : |X| × |Y|).1) (hP.apply_inv (k t))
  · exact congrArg (fun p : PbSet f g => (p : |X| × |Y|).2) (hP.apply_inv (k t))

end QuillenPullback

end StableAdams.GammaSpaceHomotopyTheory.Serre
