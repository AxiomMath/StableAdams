module

public import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.HomotopyPushout
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.FreeLength
public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.UniverseZero.LatchingUnion
import Mathlib.CategoryTheory.MorphismProperty.FunctorCategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.Linter.Style
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.InnerAnodyne.BeadCount
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.HomMapMono
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizationUnit
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ReductionToTotalLocalization
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.FreeCategory.GraphHomotopyPushout
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.LevelwiseHomotopyPushout
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Graphs of the degreewise rigidification categories, and the conditional endpoints

* `rigLen_eq`: the free length `rigLen K q` of an arrow of `(𝔖 K)_q` is the length of its normal
  word (`pl_psiF`);
* **`rigLen_map`**: for a monomorphism `g`, `𝔖 g` preserves lengths (normal forms of
  images: `nf_rigMap_mono`);
* `Fl_le_of_len`: a length-preserving functor maps `Fl _ m` into `Fl _ m`;
* `mono_nerveMap_of_inj`, **`mono_nerve_rigS`**: the nerve of `(𝔖 g)_q` is a monomorphism for
  `g` mono; **`mono_bS`**: so is `B 𝔖 g`;
* **`star_of_graph`**: (⋆) from (D1-graph) — for every `q` the square of graphs
  `Fl_1 (𝔖 ∐Δ[1])_q`, `Fl_1 (𝔖 N W)_q`, `Fl_1 (𝔖 ∐J)_q`, `Fl_1 (𝔖 L')_q` is a pushout — and
  (D3) — `B 𝔖 wJ` is weak (it is a monomorphism by `mono_bS`);
* **`stdLocUniversality_of_graph`**: `HammockUniversalProperty.StdLocUniversality X W` under the same inputs
  (through `stdLocUniversality_of_star`).
-/

open CategoryTheory Limits Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
  StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.GammaSpaceHomotopyTheory.FreeCategoryGroupoidCompletion StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.GammaSpaceHomotopyTheory.Bisimplicial StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction

/-! ### Lengths in `(𝔖 K)_q` -/

section Len

variable {K : SSet.{u}} {q : ℕ}

lemma length_pl {L : SSet.{u}} {i : L ⟶ K} {x y : MEQ (Mx i q) (Ex i q)} (p : Quiver.Path x y) :
    (pl p).length = p.length := by
  induction p with
  | nil => rfl
  | cons p e ih =>
    change (pl p ++ [lb e]).length = p.length + 1
    rw [List.length_append, ih]; rfl

/-- **`rigLen` is the normal-word length.** -/
lemma rigLen_eq {X Y : Deg (RigS K) q} (f : X ⟶ Y) :
    (rigLen K q).len f = (nfl (f : mkO K q (dv X) ⟶ mkO K q (dv Y))).length := by
  have h1 := length_pl (L := K) (i := 𝟙 K) (q := q) ((psiF (i := 𝟙 K) (q := q)).map f)
  have h2 := pl_psiF (i := 𝟙 K) (q := q) f
  rw [h2] at h1
  exact h1.symm

/-- **`𝔖 g` preserves lengths for `g` mono.** -/
lemma rigLen_map {K' : SSet.{u}} (g : K ⟶ K') [Mono g] {X Y : Deg (RigS K) q} (f : X ⟶ Y) :
    (rigLen K' q).len ((degFun (rigS g) q).map f) = (rigLen K q).len f := by
  rw [rigLen_eq, rigLen_eq]
  have h := HomwiseAnodyneRigidification.CellData.nf_rigMap_f (f := g) (q := q) (x := dv X) (y := dv Y) f
  exact (congrArg List.length h).trans (List.length_map _)

end Len

/-! ### Length-preserving functors on graphs; monomorphic nerves -/

section Functors

variable {C D : Type u} [Category.{u} C] [Category.{u} D] (LC : FreeLen C) (LD : FreeLen D)

lemma ar_nerveMap_functor (F : C ⥤ D) {n : ℕ} (σ : ComposableArrows C n) (i j : Fin (n + 1))
    (h : i ≤ j) : ar ((nerveMap F).app (op ⦋n⦌) σ) i j h = F.map (ar σ i j h) := rfl

/-- **A length-preserving functor maps `Fl _ m` into `Fl _ m`.** -/
lemma Fl_le_of_len (F : C ⥤ D) (hF : ∀ {x y : C} (f : x ⟶ y), LD.len (F.map f) = LC.len f)
    (m : ℕ) : Fl LC m ≤ (Fl LD m).preimage (nerveMap F) := by
  intro U σ hσ
  obtain ⟨d, rfl⟩ := RigidificationCubeFiltration.simplex_op U
  show LD.len (F.map (ar (n := d) σ 0 (Fin.last d) (Fin.zero_le _))) ≤ m
  exact (le_of_eq (hF _)).trans hσ

lemma heq_of_map_heq (F : C ⥤ D) [F.Faithful] {a a' b b' : C} (ha : a = a') (hb : b = b')
    (f : a ⟶ b) (f' : a' ⟶ b') (h : HEq (F.map f) (F.map f')) : HEq f f' := by
  subst ha hb
  exact heq_of_eq (F.map_injective (eq_of_heq h))

/-- **The nerve of a faithful functor injective on objects is a monomorphism.** -/
lemma mono_nerveMap_of_inj (F : C ⥤ D) [F.Faithful] (hF : Function.Injective F.obj) :
    Mono (nerveMap F) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun U => ?_
  rw [mono_iff_injective]
  intro σ σ' e
  change σ ⋙ F = σ' ⋙ F at e
  have ho : ∀ i, σ.obj i = σ'.obj i := fun i => hF (Functor.congr_obj e i)
  exact Functor.hext ho fun i j φ =>
    heq_of_map_heq F (ho i) (ho j) _ _ (Functor.hcongr_hom e φ)

end Functors

section RigMono

variable {K K' : SSet.{u}} (g : K ⟶ K') [Mono g] (q : ℕ)

instance faithful_degFun_rigS : (degFun (rigS g) q).Faithful where
  map_injective {X Y} f f' h := by
    have := HomwiseAnodyneRigidification.mono_app_aux g (dv X) (dv Y) q
    exact (mono_iff_injective _).1 this h

lemma degFun_rigS_obj_inj : Function.Injective (degFun (rigS g) q).obj := by
  intro X Y h
  have h1 : g.app _ (dv X) = g.app _ (dv Y) := congrArg (fun Z : Deg (RigS K') q => dv Z) h
  have h2 := (mono_iff_injective _).1 ((NatTrans.mono_iff_mono_app g).1 inferInstance _) h1
  exact congrArg (fun v => (ForgetEnrichment.of SSet.{u} (Rig.mk v) : RigS K)) h2

/-- **The nerve of `(𝔖 g)_q` is a monomorphism for `g` mono.** -/
instance mono_nerve_rigS : Mono (nerveMap (degFun (rigS g) q)) :=
  mono_nerveMap_of_inj _ (degFun_rigS_obj_inj g q)

/-- **`B 𝔖 g` is a monomorphism for `g` mono** (in diagonal degree `m` it is `N((𝔖 g)_m)` in
degree `m`). -/
instance mono_bS : Mono (bS g) := by
  refine (NatTrans.mono_iff_mono_app _).2 fun m => ?_
  have : Mono ((nerveMap (degFun (rigS g) m.unop.len)).app m) :=
    (NatTrans.mono_iff_mono_app _).1 (mono_nerve_rigS g m.unop.len) m
  exact this

lemma Fl_le_rigS (m : ℕ) :
    Fl (rigLen K q) m ≤ (Fl (rigLen K' q) m).preimage (nerveMap (degFun (rigS g) q)) :=
  Fl_le_of_len (rigLen K q) (rigLen K' q) _ (fun f => rigLen_map g f) m

end RigMono

/-! ### The conditional endpoints -/

variable (X : Cat.{u, u}) (W : MorphismProperty X) [W.IsMultiplicative]

instance wJ_mono : Mono (wJ X W) := by unfold wJ; infer_instance

/-- `∐_w Δ[1]`. -/
abbrev SA : SSet.{u} := ∐ fun _ : WIdx X W => (Δ[1] : SSet.{u})

/-- `∐_w J`. -/
abbrev SB : SSet.{u} := ∐ fun _ : WIdx X W => StableAdams.SectionedFibrationClassification.QCat.J.{u}

/-- `N W`. -/
abbrev SV : SSet.{u} := nerve (WC X W)

/-- `L'`. -/
abbrev SD : SSet.{u} := (LW X W : SSet.{u})

/-- **(⋆) from the square of graphs.** Inputs: in every degree `q`, `(𝔖 wAtt0)_q` and
`(𝔖 jL)_q` carry graphs to graphs (`hj`, `hs`; the other two legs are monomorphisms, for which
this is `Fl_le_rigS`), the square of graphs is a pushout (`hpo`), and `B 𝔖 wJ` is weak (`hJ`;
it is a monomorphism by `mono_bS`). -/
theorem star_of_graph (hJ : SSetW.IsWeakEquivalence (bS (wJ X W)))
    (hj : ∀ q : ℕ, Fl (rigLen (SA X W) q) 1 ≤
      (Fl (rigLen (SV X W) q) 1).preimage (nerveMap (degFun (rigS (TotalMarkingReduction.wAtt0 X W)) q)))
    (hs : ∀ q : ℕ, Fl (rigLen (SB X W) q) 1 ≤
      (Fl (rigLen (SD X W) q) 1).preimage (nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q)))
    (hpo : ∀ q : ℕ, IsPushout (res (nerveMap (degFun (rigS (TotalMarkingReduction.wAtt0 X W)) q)) _ _ (hj q))
      (res (nerveMap (degFun (rigS (wJ X W)) q)) _ _ (Fl_le_rigS (wJ X W) q 1))
      (res (nerveMap (degFun (rigS (liftW X W)) q)) _ _ (Fl_le_rigS (liftW X W) q 1))
      (res (nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q)) _ _ (hs q)))
    (a b : SCatM (TotalMarkingReduction.tot (nerve (WC X W)))) :
    SSetW.IsWeakEquivalence ((TotalMarkingReduction.tLiftW X W).map a b) :=
  star_of_levelwise X W hJ (fun q => nerve_hpo_of_graph (rigLen (SA X W) q) (rigLen (SB X W) q)
    (rigLen (SV X W) q) (rigLen (SD X W) q) _ _ _ _ (nsq_w X W q) (hj q) (Fl_le_rigS (wJ X W) q 1)
    (Fl_le_rigS (liftW X W) q 1) (hs q) (hpo q)) a b

/-- **`StdLocUniversality X W` from the square of graphs and the weak monomorphism `B 𝔖 wJ`.** -/
theorem stdLocUniversality_of_graph
    (hJ : SSetW.IsWeakEquivalence (bS (wJ X W)))
    (hj : ∀ q : ℕ, Fl (rigLen (SA X W) q) 1 ≤
      (Fl (rigLen (SV X W) q) 1).preimage (nerveMap (degFun (rigS (TotalMarkingReduction.wAtt0 X W)) q)))
    (hs : ∀ q : ℕ, Fl (rigLen (SB X W) q) 1 ≤
      (Fl (rigLen (SD X W) q) 1).preimage (nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q)))
    (hpo : ∀ q : ℕ, IsPushout (res (nerveMap (degFun (rigS (TotalMarkingReduction.wAtt0 X W)) q)) _ _ (hj q))
      (res (nerveMap (degFun (rigS (wJ X W)) q)) _ _ (Fl_le_rigS (wJ X W) q 1))
      (res (nerveMap (degFun (rigS (liftW X W)) q)) _ _ (Fl_le_rigS (liftW X W) q 1))
      (res (nerveMap (degFun (rigS (TotalMarkingReduction.jL X W)) q)) _ _ (hs q))) :
    HammockUniversalProperty.StdLocUniversality X W :=
  TwoPairCubeComparison.stdLocUniversality_of_star X W (star_of_graph X W hJ hj hs hpo)

end StableAdams.GammaSpaceHomotopyTheory.FreeLengthFiltration
