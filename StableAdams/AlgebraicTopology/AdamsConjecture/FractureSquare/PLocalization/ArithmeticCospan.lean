module

public import StableAdams.Topology.Homotopy.HomotopyPullback.KanReplacement
public import StableAdams.AlgebraicTopology.SerreSpectralSequence.Basic
public import Mathlib.Tactic.Lemma
public import StableAdams.Topology.Homotopy.HomotopyPullback.DerivedInvariance
public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.SingularCounit.CWTriad
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The arithmetic cospan of an actual arrow, and the normalizer-to-GL comparison

* **C1** `ratArrowCospan κ`: for `κ : N ⟶ E` the cospan `|ℚ_∞ N| → |ℚ_∞ E| ← |E|`; a commuting square
  `a ≫ κ' = κ ≫ b` gives the cospan map `(ℚ_∞ a, ℚ_∞ b, b)` (`ratArrowCospanHom`), functorially
  (`ratArrowCospanHom_id`, `ratArrowCospanHom_comp`, with the induced homotopy-pullback laws).
* **C2** for `f : N ⟶ G`, `completionArrow p f = f ≫ η^p_G : N ⟶ C_p G`, and the map to the canonical
  arithmetic cospan **of `G`** with components `(ℚ_∞ f, 𝟙, 𝟙)` (`nglToCanon`).
* **C3** at an object with an actual vertex and a rational homology equivalence `f.app j`, all three legs
  are weak homotopy equivalences (`nglToCanon_weq`); composed with the canonical Kan replacement of `G`
  the induced map of homotopy pullbacks is a weak equivalence once `G j` has simply connected realization
  of finite integral homology (`nglToCanon_kan_hoPb_weq`). No weak-equivalence hypothesis on `f` or on
  `C_p f`.
* **C4** `qCoeffFunctor`: the coefficient change `ℚ → ULift ℚ` on module categories, an equivalence.
-/

open CategoryTheory Limits Simplicial
open StableAdams.ArithmeticFractureSquare.ArithmeticFracture StableAdams.ArithmeticFractureSquare.Totalization StableAdams.ArithmeticFractureSquare.BKRational
  StableAdams.ArithmeticFractureSquare.BKCompleteness StableAdams.GammaSpaceHomotopyTheory SSet StableAdams.ArithmeticFractureSquare.Serre

noncomputable section

universe w v u

namespace StableAdams.ArithmeticFractureSquare.ModP

variable {J : Type w} [Category.{v} J]

/-- Equality of cospan maps from their components. -/
lemma cospanDiagHom_ext {D D' : CospanDiag.{w, v, u} J} {F G : CospanDiagHom D D'} (ha : F.a = G.a)
    (hb : F.b = G.b) (hc : F.c = G.c) : F = G := by
  obtain ⟨a, b, c, _, _⟩ := F
  obtain ⟨a', b', c', _, _⟩ := G
  cases ha; cases hb; cases hc; rfl

/-! ### C1 -/

/-- **The arithmetic cospan of an actual arrow** `κ : N ⟶ E`: `|ℚ_∞ N| → |ℚ_∞ E| ← |E|`. -/
def ratArrowCospan {N E : J ⥤ SSet.{u}} (κ : N ⟶ E) : CospanDiag.{w, v, u} J where
  Y := N ⋙ ratCompletionFunctor ⋙ SSet.toTop
  B := E ⋙ ratCompletionFunctor ⋙ SSet.toTop
  C := E ⋙ SSet.toTop
  r := Functor.whiskerRight (Functor.whiskerRight κ ratCompletionFunctor) SSet.toTop
  l := Functor.whiskerRight (Functor.whiskerLeft E ratCompletionUnitNatTrans) SSet.toTop

/-- **The cospan map of a commuting square of arrows**, with components `(ℚ_∞ a, ℚ_∞ b, b)`. -/
def ratArrowCospanHom {N E N' E' : J ⥤ SSet.{u}} {κ : N ⟶ E} {κ' : N' ⟶ E'} (a : N ⟶ N') (b : E ⟶ E')
    (sq : a ≫ κ' = κ ≫ b) : CospanDiagHom (ratArrowCospan κ) (ratArrowCospan κ') where
  a := Functor.whiskerRight (Functor.whiskerRight a ratCompletionFunctor) SSet.toTop
  b := Functor.whiskerRight (Functor.whiskerRight b ratCompletionFunctor) SSet.toTop
  c := Functor.whiskerRight b SSet.toTop
  h1 := by
    ext j : 2
    change SSet.toTop.map (ratCompletionFunctor.map (a.app j)) ≫
        SSet.toTop.map (ratCompletionFunctor.map (κ'.app j)) =
      SSet.toTop.map (ratCompletionFunctor.map (κ.app j)) ≫
        SSet.toTop.map (ratCompletionFunctor.map (b.app j))
    rw [← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp, ← Functor.map_comp,
      ← NatTrans.comp_app, sq, NatTrans.comp_app]
  h2 := by
    ext j : 2
    change SSet.toTop.map (b.app j) ≫ SSet.toTop.map (ratCompletionUnit (E'.obj j)) =
      SSet.toTop.map (ratCompletionUnit (E.obj j)) ≫ SSet.toTop.map (ratCompletionFunctor.map (b.app j))
    erw [← Functor.map_comp, ← Functor.map_comp]
    exact congrArg SSet.toTop.map (ratCompletionUnitNatTrans.naturality (b.app j))

lemma ratArrowCospanHom_a {N E N' E' : J ⥤ SSet.{u}} {κ : N ⟶ E} {κ' : N' ⟶ E'} (a : N ⟶ N')
    (b : E ⟶ E') (sq : a ≫ κ' = κ ≫ b) (j : J) :
    (ratArrowCospanHom a b sq).a.app j = SSet.toTop.map (ratCompletionFunctor.map (a.app j)) := rfl

lemma ratArrowCospanHom_b {N E N' E' : J ⥤ SSet.{u}} {κ : N ⟶ E} {κ' : N' ⟶ E'} (a : N ⟶ N')
    (b : E ⟶ E') (sq : a ≫ κ' = κ ≫ b) (j : J) :
    (ratArrowCospanHom a b sq).b.app j = SSet.toTop.map (ratCompletionFunctor.map (b.app j)) := rfl

lemma ratArrowCospanHom_c {N E N' E' : J ⥤ SSet.{u}} {κ : N ⟶ E} {κ' : N' ⟶ E'} (a : N ⟶ N')
    (b : E ⟶ E') (sq : a ≫ κ' = κ ≫ b) (j : J) :
    (ratArrowCospanHom a b sq).c.app j = SSet.toTop.map (b.app j) := rfl

/-- **Identity law.** -/
theorem ratArrowCospanHom_id {N E : J ⥤ SSet.{u}} (κ : N ⟶ E) :
    ratArrowCospanHom (κ := κ) (κ' := κ) (𝟙 N) (𝟙 E) (by simp) = CospanDiagHom.id (ratArrowCospan κ) :=
  cospanDiagHom_ext (by ext j : 2; simp [ratArrowCospanHom]; rfl) (by ext j : 2; simp [ratArrowCospanHom]; rfl)
    (by ext j : 2; simp [ratArrowCospanHom]; rfl)

/-- **Composition law.** -/
theorem ratArrowCospanHom_comp {N E N' E' N'' E'' : J ⥤ SSet.{u}} {κ : N ⟶ E} {κ' : N' ⟶ E'}
    {κ'' : N'' ⟶ E''} (a : N ⟶ N') (b : E ⟶ E') (sq : a ≫ κ' = κ ≫ b) (a' : N' ⟶ N'') (b' : E' ⟶ E'')
    (sq' : a' ≫ κ'' = κ' ≫ b') :
    ratArrowCospanHom (a ≫ a') (b ≫ b')
        (by rw [Category.assoc, sq', ← Category.assoc, sq, Category.assoc]) =
      (ratArrowCospanHom a b sq).comp (ratArrowCospanHom a' b' sq') := by
  refine cospanDiagHom_ext ?_ ?_ ?_ <;> ext j : 2
  · change SSet.toTop.map (ratCompletionFunctor.map ((a ≫ a').app j)) =
      SSet.toTop.map (ratCompletionFunctor.map (a.app j)) ≫ SSet.toTop.map (ratCompletionFunctor.map (a'.app j))
    rw [NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
  · change SSet.toTop.map (ratCompletionFunctor.map ((b ≫ b').app j)) =
      SSet.toTop.map (ratCompletionFunctor.map (b.app j)) ≫ SSet.toTop.map (ratCompletionFunctor.map (b'.app j))
    rw [NatTrans.comp_app, Functor.map_comp, Functor.map_comp]
  · change SSet.toTop.map ((b ≫ b').app j) = SSet.toTop.map (b.app j) ≫ SSet.toTop.map (b'.app j)
    rw [NatTrans.comp_app, Functor.map_comp]

/-- The induced homotopy-pullback maps compose. -/
theorem ratArrowCospanHom_hoPbNat_comp {N E N' E' N'' E'' : J ⥤ SSet.{u}} {κ : N ⟶ E} {κ' : N' ⟶ E'}
    {κ'' : N'' ⟶ E''} (a : N ⟶ N') (b : E ⟶ E') (sq : a ≫ κ' = κ ≫ b) (a' : N' ⟶ N'') (b' : E' ⟶ E'')
    (sq' : a' ≫ κ'' = κ' ≫ b') :
    (ratArrowCospanHom (a ≫ a') (b ≫ b')
        (by rw [Category.assoc, sq', ← Category.assoc, sq, Category.assoc])).hoPbNat =
      (ratArrowCospanHom a b sq).hoPbNat ≫ (ratArrowCospanHom a' b' sq').hoPbNat := by
  rw [ratArrowCospanHom_comp, CospanDiagHom.hoPbNat_comp]

/-! ### C2 -/

variable (p : ℕ) [Fact p.Prime]

/-- **The completed arrow** `f ≫ η^p_G : N ⟶ C_p G`. -/
def completionArrow {N G : J ⥤ SSet.{u}} (f : N ⟶ G) : N ⟶ G ⋙ completionFunctor p :=
  f ≫ Functor.whiskerLeft G (completionUnitNatTrans p)

/-- **The comparison with the canonical arithmetic cospan of `G`**, components `(ℚ_∞ f, 𝟙, 𝟙)`. -/
def nglToCanon {N G : J ⥤ SSet.{u}} (f : N ⟶ G) :
    CospanDiagHom (ratArrowCospan (completionArrow p f)) ((canonCospan p).whisker G) where
  a := Functor.whiskerRight (Functor.whiskerRight f ratCompletionFunctor) SSet.toTop
  b := 𝟙 _
  c := 𝟙 _
  h1 := by
    ext j : 2
    change SSet.toTop.map (ratCompletionFunctor.map (f.app j)) ≫
        SSet.toTop.map (ratCompletionFunctor.map ((completionUnitNatTrans p).app (G.obj j))) =
      SSet.toTop.map (ratCompletionFunctor.map ((completionArrow p f).app j)) ≫ 𝟙 _
    rw [Category.comp_id, ← Functor.map_comp, ← Functor.map_comp]
    rfl
  h2 := by
    ext j : 2
    exact (Category.id_comp _).trans (Category.comp_id _).symm

lemma nglToCanon_a {N G : J ⥤ SSet.{u}} (f : N ⟶ G) (j : J) :
    (nglToCanon p f).a.app j = SSet.toTop.map (ratCompletionFunctor.map (f.app j)) := rfl

lemma nglToCanon_b {N G : J ⥤ SSet.{u}} (f : N ⟶ G) : (nglToCanon p f).b = 𝟙 _ := rfl

lemma nglToCanon_c {N G : J ⥤ SSet.{u}} (f : N ⟶ G) : (nglToCanon p f).c = 𝟙 _ := rfl

/-! ### C3 -/

/-- **The three legs are weak homotopy equivalences** at an object with an actual vertex and a rational
homology equivalence. -/
theorem nglToCanon_weq {N G : J ⥤ SSet.{u}} (f : N ⟶ G) (j : J) (x : (N.obj j) _⦋0⦌)
    (hRat : IsRatHomologyEquiv (f.app j)) :
    IsWeakHomotopyEquivalence ((nglToCanon p f).a.app j).hom ∧
      IsWeakHomotopyEquivalence ((nglToCanon p f).b.app j).hom ∧
      IsWeakHomotopyEquivalence ((nglToCanon p f).c.app j).hom :=
  ⟨(rat_completion_map_isWeakEquivalence (f.app j) x hRat).2, IsWeakHomotopyEquivalence.id,
    IsWeakHomotopyEquivalence.id⟩

/-- **The comparison composed with the canonical Kan replacement of `G` gives a weak equivalence of
homotopy pullbacks**, given the genuine geometric inputs on `G j`. -/
theorem nglToCanon_kan_hoPb_weq {N G : J ⥤ SSet.{u}} (f : N ⟶ G) (j : J) (x : (N.obj j) _⦋0⦌)
    (hRat : IsRatHomologyEquiv (f.app j)) [SimplyConnectedSpace (SSet.toTop.obj (G.obj j))]
    (hH : ∀ n : ℕ, Module.Finite ℤ
      (StableAdams.ArithmeticFractureSquare.SerreSS.singH (ULift.{u} ℤ) (TopCat.of (SSet.toTop.obj (G.obj j))) n)) :
    IsCubicalWeakEquivalence (((nglToCanon p f).comp (kanReplCospan p G)).hoPbNat.app j).hom := by
  obtain ⟨ha, hb, hc⟩ := nglToCanon_weq p f j x hRat
  obtain ⟨ka, kb, kc⟩ := kanReplCospan_weq_legs p G j ((f.app j).app _ x)
  have cvt := @StableAdams.ArithmeticFractureSquare.SingularCounitTriad.isWeakHomotopyEquivalence_of_isCubicalWeakEquivalence
  refine hoPbNat_app_weq_canon_kan_derived p _ j ((f.app j).app _ x) hH ?_ ?_ ?_
  · exact (cvt ka).comp ha
  · exact (cvt kb).comp hb
  · exact (cvt kc).comp hc

/-! ### C4 -/

/-- The coefficient change `ℚ → ULift ℚ`. -/
abbrev qCoeffFunctor : ModuleCat.{0} ℚ ⥤ ModuleCat.{0} Qu.{0} :=
  ModuleCat.restrictScalars (ULift.ringEquiv : Qu.{0} ≃+* ℚ).toRingHom

instance (T : Type) : PreservesColimitsOfShape (Discrete T) qCoeffFunctor := by
  have : qCoeffFunctor.IsEquivalence := inferInstance
  infer_instance

end StableAdams.ArithmeticFractureSquare.ModP
