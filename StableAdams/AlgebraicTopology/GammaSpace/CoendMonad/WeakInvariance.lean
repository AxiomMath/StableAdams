module

public import StableAdams.AlgebraicTopology.GammaSpace.CoendMonad.Filtration
public import StableAdams.AlgebraicTopology.GammaSpace.FreeAlgebraMonad.PowerDiagram
public import Mathlib.CategoryTheory.Functor.OfSequence
public import Mathlib.CategoryTheory.Limits.Types.Filtered
import Mathlib.Tactic.Lemma
import Mathlib.Topology.Sheaves.Presheaf
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.PushoutGluing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Weak invariance of the operator monad `D`, specialness, and the free monad `T`

* `weak_of_union`: a map of simplicial sets restricting to weak maps on the stages of exhausting
  increasing sequences of subcomplexes is weak (sequential mono colimits, `SimplicialModelFunctionComplex`);
* `Filt_weak`: a levelwise weak map `f : X ⟶ Y` of `Π`-diagrams is weak on every filtration
  stage, by induction on `p` and pushout gluing along the latching pushouts (`Filt.isPushout`),
  using `EG ×_G (-)` invariance on the balanced products (`Orbit.bal_weak_of_iso`), weak
  invariance of latching objects (`UniverseGeneralGammaRectification.PiLatch.L_weak`) and of coproducts;
* **`D_weak`**: `D` preserves levelwise weak equivalences (`DiagWeak`) of reduced `Π`-diagrams;
* **`D_isSpecial`**: `D` preserves special diagrams (`UniverseGeneralGammaRectification.PowerDiag.IsSpecialPi`);
* **`T_weak`**: `T` preserves underlying weak equivalences of pointed simplicial sets.

Universe-general version: the label universe is `u`.
-/

open CategoryTheory Limits Opposite Simplicial

noncomputable section

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Filt

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Coend StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiLatch StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.EffNF StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Blocks StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj FinPt PtSSet
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-! ### Exhausting sequences of subcomplexes -/

section Union

variable {K K' : SSet.{u}} (g : K ⟶ K') (A : ℕ → K.Subcomplex) (A' : ℕ → K'.Subcomplex)
  (hA : Monotone A) (hA' : Monotone A')

/-- The sequence of subcomplexes. -/
def seqF : ℕ ⥤ SSet.{u} :=
  Functor.ofSequence fun p => SSet.Subcomplex.homOfLE (hA (Nat.le_succ p))

/-- The cocone of inclusions. -/
def seqCocone : Cocone (seqF A hA) where
  pt := K
  ι := NatTrans.ofSequence (fun p => (A p).ι) fun p => by
    simp only [seqF, Functor.ofSequence_map_homOfLE_succ, Functor.const_obj_obj,
      Functor.const_obj_map, Category.comp_id]
    rfl

lemma seqCocone_ι_injective (p : ℕ) (kk : SimplexCategoryᵒᵖ) :
    Function.Injective (((seqCocone A hA).ι.app p).app kk) := fun a b h => Subtype.ext h

/-- **An exhausting increasing union of subcomplexes is a colimit.** -/
def seqColimit (hcov : ∀ kk (y : K.obj kk), ∃ p, y ∈ (A p).obj kk) :
    IsColimit (seqCocone A hA) :=
  evaluationJointlyReflectsColimits _ fun kk => by
    refine Types.FilteredColimit.isColimitOf _ _ (fun x => ?_) (fun i k xi xk h => ?_)
    · obtain ⟨p, hp⟩ := hcov kk x
      exact ⟨p, ⟨x, hp⟩, rfl⟩
    · refine ⟨max i k, homOfLE (le_max_left _ _), homOfLE (le_max_right _ _), ?_⟩
      apply seqCocone_ι_injective A hA (max i k) kk
      have h1 := congrArg (fun f => f.app kk xi) ((seqCocone A hA).w (homOfLE (le_max_left i k)))
      have h2 := congrArg (fun f => f.app kk xk) ((seqCocone A hA).w (homOfLE (le_max_right i k)))
      simp only [NatTrans.comp_app] at h1 h2
      change ((seqCocone A hA).ι.app _).app kk ((((seqF A hA).map _).app kk) xi) =
        ((seqCocone A hA).ι.app _).app kk ((((seqF A hA).map _).app kk) xk)
      exact h1.trans (h.trans h2.symm)

variable (hmap : ∀ p, A p ≤ (A' p).preimage g)

/-- The induced map of sequences. -/
def seqMap : seqF A hA ⟶ seqF A' hA' :=
  NatTrans.ofSequence (fun p => res g (A p) (A' p) (hmap p)) fun p => by
    simp only [seqF, Functor.ofSequence_map_homOfLE_succ]
    exact (res_homOfLE g (hA (Nat.le_succ p)) (hA' (Nat.le_succ p)) (hmap p) (hmap (p + 1))).symm

include hA hA' hmap in
/-- **Weak invariance on exhausting unions.** -/
theorem weak_of_union (hcov : ∀ kk (y : K.obj kk), ∃ p, y ∈ (A p).obj kk)
    (hcov' : ∀ kk (y : K'.obj kk), ∃ p, y ∈ (A' p).obj kk)
    (hw : ∀ p, SSetW.IsWeakEquivalence (res g (A p) (A' p) (hmap p))) :
    SSetW.IsWeakEquivalence g := by
  have hc := SimplicialModelFunctionComplex.isWeakEquivalence_colimMap_nat (F := seqF A hA) (G := seqF A' hA')
    (fun p => by
      simp only [seqF, Functor.ofSequence_map_homOfLE_succ]
      exact SSet.Subcomplex.mono_homOfLE (hA (Nat.le_succ p)))
    (fun p => by
      simp only [seqF, Functor.ofSequence_map_homOfLE_succ]
      exact SSet.Subcomplex.mono_homOfLE (hA' (Nat.le_succ p)))
    (seqMap g A A' hA hA' hmap) (fun p => hw p)
  let eX := colimit.isoColimitCocone ⟨_, seqColimit A hA hcov⟩
  let eY := colimit.isoColimitCocone ⟨_, seqColimit A' hA' hcov'⟩
  refine weak_of_conj eX.symm eY.symm ?_ hc
  refine (seqColimit A hA hcov).hom_ext fun p => ?_
  have h1 : (seqCocone A hA).ι.app p ≫ eX.inv = colimit.ι (seqF A hA) p :=
    colimit.isoColimitCocone_ι_inv ⟨_, seqColimit A hA hcov⟩ p
  have h2 : (seqCocone A' hA').ι.app p ≫ eY.inv = colimit.ι (seqF A' hA') p :=
    colimit.isoColimitCocone_ι_inv ⟨_, seqColimit A' hA' hcov'⟩ p
  have key : (seqCocone A hA).ι.app p ≫ g =
      (seqMap g A A' hA hA' hmap).app p ≫ (seqCocone A' hA').ι.app p :=
    (res_ι g (A p) (A' p) (hmap p)).symm
  have lhs : (seqCocone A hA).ι.app p ≫ g ≫ eY.inv =
      (seqMap g A A' hA hA' hmap).app p ≫ colimit.ι (seqF A' hA') p :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ eY.inv) key).trans
      ((Category.assoc _ _ _).trans (congrArg _ h2)))
  have rhs : (seqCocone A hA).ι.app p ≫ eX.inv ≫ colimMap (seqMap g A A' hA hA' hmap) =
      (seqMap g A A' hA hA' hmap).app p ≫ colimit.ι (seqF A' hA') p :=
    (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ colimMap _) h1).trans (ι_colimMap _ _))
  simp only [Iso.symm_hom]
  exact lhs.trans rhs.symm

end Union

/-! ### Maps induced by a map of diagrams -/

variable {X Y : PiCat ⥤ PtSSet.{u}} (f : X ⟶ Y) {n : PiCat}

variable (n) in
/-- `D f` on `(D X)(𝐧)`. -/
abbrev Dm : DS X n ⟶ DS Y n := PtSSet.toSSet.map ((DmapNat f).app n)

lemma Dm_mk {kk : SimplexCategoryᵒᵖ} {m : PiCat} (d : DHom kk.unop.len m.obj n.obj)
    (x : (X.obj m).obj kk) :
    (Dm f n).app kk (DSet.mk d x) = DSet.mk d (((f.app m).app kk).toFun x) := rfl

lemma Filt_le_preimage (p : ℕ) : Filt X n p ≤ (Filt Y n p).preimage (Dm f n) := by
  rintro kk _ ⟨m, d, x, hm, rfl⟩
  exact ⟨m, d, _, hm, rfl⟩

lemma FiltLt_le_preimage (p : ℕ) : FiltLt X n p ≤ (FiltLt Y n p).preimage (Dm f n) := by
  rintro kk _ ⟨m, d, x, hm, rfl⟩
  exact ⟨m, d, _, hm, rfl⟩

lemma fp_equivariant {p : ℕ} (k : Lists n.obj.n p) :
    Orbit.LEquivariant (Xact X (n := n) k) (Xact Y (n := n) k) (fp f p) :=
  fun g z => app_naturality_toFun' f (permPi (blockPerm k g)) _ z
where
  app_naturality_toFun' {X Y : PiCat ⥤ PtSSet.{u}} (f : X ⟶ Y) {a b : PiCat} (u : a ⟶ b)
      (kk : SimplexCategoryᵒᵖ) (z : (X.obj a).obj kk) :
      ((f.app b).app kk).toFun (((X.map u).app kk).toFun z) =
        ((Y.map u).app kk).toFun (((f.app a).app kk).toFun z) := by
    have := congrArg (fun φ => (φ.app kk).toFun z) (f.naturality u)
    exact this

lemma Lmap_equivariant {p : ℕ} (k : Lists n.obj.n p) :
    Orbit.LEquivariant (Lact X (n := n) k) (Lact Y (n := n) k) (Lmap f p) :=
  fun g z => Subtype.ext (fp_equivariant f k g z.1)

/-- The map of balanced products `C_𝐤 ×_{H_𝐤} X(𝐩) ⟶ C_𝐤 ×_{H_𝐤} Y(𝐩)`. -/
def BalXmap {p : ℕ} (k : Lists n.obj.n p) : BalX X n k ⟶ BalX Y n k :=
  Orbit.Bal.map (𝟙 _) (fp f p) (Orbit.rEquivariant_id _) (fp_equivariant f k)

/-- The map of balanced products `C_𝐤 ×_{H_𝐤} L_p X ⟶ C_𝐤 ×_{H_𝐤} L_p Y`. -/
def BalLmap {p : ℕ} (k : Lists n.obj.n p) : BalL X n k ⟶ BalL Y n k :=
  Orbit.Bal.map (𝟙 _) (Lmap f p) (Orbit.rEquivariant_id _) (Lmap_equivariant f k)

variable (n) in
/-- The map of coproducts over the lists. -/
def SigXmap (p : ℕ) : SigX X n p ⟶ SigX Y n p := sigmaMapSS fun k => BalXmap f k

variable (n) in
/-- The map of latching coproducts. -/
def SigLmap (p : ℕ) : SigL X n p ⟶ SigL Y n p := sigmaMapSS fun k => BalLmap f k

lemma hac (p : ℕ) : sigIncl X n p ≫ SigXmap f n p = SigLmap f n p ≫ sigIncl Y n p := by
  ext kk ⟨k, y⟩
  induction y using Orbit.BalSet.ind with
  | h c x => rfl

lemma hab (p : ℕ) : attach X n p ≫ res (Dm f n) _ _ (FiltLt_le_preimage f p) =
    SigLmap f n p ≫ attach Y n p := by
  ext kk ⟨k, y⟩
  induction y using Orbit.BalSet.ind with
  | h c x => rfl

lemma hu (p : ℕ) : SSet.Subcomplex.homOfLE (FiltLt_le (X := X) (n := n) p) ≫
    res (Dm f n) _ _ (Filt_le_preimage f p) =
    res (Dm f n) _ _ (FiltLt_le_preimage f p) ≫ SSet.Subcomplex.homOfLE (FiltLt_le p) := rfl

lemma hv (p : ℕ) : PhiF X n p ≫ res (Dm f n) _ _ (Filt_le_preimage f p) =
    SigXmap f n p ≫ PhiF Y n p := by
  ext kk ⟨k, y⟩
  induction y using Orbit.BalSet.ind with
  | h c x => rfl

/-! ### Weak invariance -/

section Weak

variable (hf : ∀ p, SSetW.IsWeakEquivalence (fp f p))
include hf

lemma BalX_weak {p : ℕ} (k : Lists n.obj.n p) : SSetW.IsWeakEquivalence (BalXmap f k) :=
  Orbit.bal_weak_of_iso (CkAct k) (Ck_iso_tup k) (Ck_iso_tup_equivariant k) (fp f p)
    (fp_equivariant f k) (hf p)

lemma BalL_weak {p : ℕ} (k : Lists n.obj.n p) : SSetW.IsWeakEquivalence (BalLmap f k) :=
  Orbit.bal_weak_of_iso (CkAct k) (Ck_iso_tup k) (Ck_iso_tup_equivariant k) (Lmap f p)
    (Lmap_equivariant f k) (L_weak f hf p)

/-- **The restriction of `D f` to every filtration stage is a weak equivalence.** -/
theorem Filt_weak (p : ℕ) :
    SSetW.IsWeakEquivalence (res (Dm f n) _ _ (Filt_le_preimage f p)) ∧
      SSetW.IsWeakEquivalence (res (Dm f n) _ _ (FiltLt_le_preimage f p)) := by
  induction p with
  | zero =>
    have hlt : SSetW.IsWeakEquivalence (res (Dm f n) _ _ (FiltLt_le_preimage (n := n) f 0)) :=
      res_congr _ FiltLt_zero.symm FiltLt_zero.symm (by simp) _ (res_bot _ _)
    exact ⟨SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout' (isPushout 0) (isPushout 0) _ _ _ _
      (hab f 0) (hac f 0) (hu f 0) (hv f 0) (weak_sigmaMapSS _ fun k => BalL_weak f hf k) hlt
      (weak_sigmaMapSS _ fun k => BalX_weak f hf k), hlt⟩
  | succ p ih =>
    have hlt : SSetW.IsWeakEquivalence (res (Dm f n) _ _ (FiltLt_le_preimage (n := n) f (p + 1))) :=
      res_congr _ (FiltLt_succ p).symm (FiltLt_succ p).symm _ _ ih.1
    exact ⟨SimplicialModelFunctionComplex.isWeakEquivalence_of_isPushout' (isPushout _) (isPushout _) _ _ _ _
      (hab f _) (hac f _) (hu f _) (hv f _) (weak_sigmaMapSS _ fun k => BalL_weak f hf k) hlt
      (weak_sigmaMapSS _ fun k => BalX_weak f hf k), hlt⟩

/-- **`D f` is a weak equivalence at every level**, for any levelwise weak map of `Π`-diagrams. -/
theorem Dm_weak : SSetW.IsWeakEquivalence (Dm f n) :=
  weak_of_union (Dm f n) (Filt X n) (Filt Y n) (fun _ _ h => Filt_mono h)
    (fun _ _ h => Filt_mono h) (Filt_le_preimage f) (fun _ y => Filt_union y)
    (fun _ y => Filt_union y) (fun p => (Filt_weak f hf p).1)

end Weak

open StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PowerDiag StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralFreeAlgebraMonad.FreeEU StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.FreeE

/-- **`D` preserves levelwise weak equivalences of reduced `Π`-diagrams.** -/
theorem D_weak {X Y : RedPi} (f : X ⟶ Y) (hf : DiagWeak f) : DiagWeak (Dfun.map f) :=
  fun n => Dm_weak f.hom (fun p => hf (P p)) (n := n)

lemma DiagWeak_comp {X Y Z : RedPi} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : DiagWeak f) (hg : DiagWeak g) :
    DiagWeak (f ≫ g) := fun n => by
  have : toSSet.map ((f ≫ g).hom.app n) = toSSet.map (f.hom.app n) ≫ toSSet.map (g.hom.app n) := by
    rw [← Functor.map_comp]; rfl
  rw [this]; exact (hf n).comp (hg n)

lemma DiagWeak_of_comp_left {X Y Z : RedPi} {f : X ⟶ Y} {g : Y ⟶ Z} (hg : DiagWeak g)
    (hfg : DiagWeak (f ≫ g)) : DiagWeak f := fun n => by
  have : toSSet.map ((f ≫ g).hom.app n) = toSSet.map (f.hom.app n) ≫ toSSet.map (g.hom.app n) := by
    rw [← Functor.map_comp]; rfl
  have h := hfg n
  rw [this] at h
  exact SSetW.IsWeakEquivalence.of_comp_left (hg n) h

lemma DiagWeak_of_isIso {X Y : RedPi} (f : X ⟶ Y) [IsIso f] : DiagWeak f := fun n => by
  have : IsIso f.hom := inferInstanceAs (IsIso ((ObjectProperty.ι _).map f))
  exact SSetW.isWeakEquivalence_of_isIso _

/-- **`D` preserves special diagrams.** -/
theorem D_isSpecial (X : RedPi) (hX : IsSpecialPi X) : IsSpecialPi (Dfun.obj X) := by
  -- naturality of the Segal map along `D δ_X`
  have hnat : Dfun.map (segalδ X) ≫ segalδ (Dfun.obj (R.obj (L.obj X))) =
      segalδ (Dfun.obj X) ≫ R.map (L.map (Dfun.map (segalδ X))) :=
    segalAdj.unit.naturality (Dfun.map (segalδ X))
  have h1 : DiagWeak (Dfun.map (segalδ X)) := D_weak _ hX
  -- `D R L X ≅ R T L X` is a power diagram
  have h2 : DiagWeak (segalδ (Dfun.obj (R.obj (L.obj X)))) := by
    let e := DRiso.app (L.obj X)
    have hn : e.hom ≫ segalδ (R.obj (Tfun.obj (L.obj X))) =
        segalδ (Dfun.obj (R.obj (L.obj X))) ≫ R.map (L.map e.hom) :=
      segalAdj.unit.naturality e.hom
    have hδ : DiagWeak (segalδ (R.obj (Tfun.obj (L.obj X)))) := R_isSpecial _
    have hc : DiagWeak (segalδ (Dfun.obj (R.obj (L.obj X))) ≫ R.map (L.map e.hom)) := by
      rw [← hn]; exact DiagWeak_comp (DiagWeak_of_isIso _) hδ
    exact DiagWeak_of_comp_left (DiagWeak_of_isIso _) hc
  have h3 : DiagWeak (R.map (L.map (Dfun.map (segalδ X)))) :=
    (R_weak_iff _).2 (h1 (P 1))
  have h4 : DiagWeak (segalδ (Dfun.obj X) ≫ R.map (L.map (Dfun.map (segalδ X)))) := by
    rw [← hnat]; exact DiagWeak_comp h1 h2
  exact DiagWeak_of_comp_left h3 h4

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.Filt
