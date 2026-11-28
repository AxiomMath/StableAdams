module

public import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.Homeomorph
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.TerminalWeaklyContractible
import Mathlib.Tactic.Basify
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.CofilteredNullHomotopy
import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Cofinality
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.ClosedEmbedding
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.CompactFactorization
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Finite
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import Std.Internal.Order.Automation
import Std.Tactic.BVDecide.Normalize.Prop
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Nerves of cofiltered categories are weakly contractible

**Theorem** (`isWeakEquivalence_toPt_of_isCofiltered`). For a cofiltered category `D`, the
(lifted) nerve `N(D)` is weakly contractible: `N(D) ⟶ Δ[0]` is a weak equivalence.

Proof: a compact map into `|N(D)|` factors through a finite subcomplex `A`
(`CompactFactor.compact_factor`). By `CofNerve.coneHomotopy`, the inclusion of `A` is simplicially
homotopic to a constant map, and the realized homotopy `|A| × I ⟶ |N(D)|` is built from the
coordinate bijection `|A ⊗ Δ[1]| ≃ |A| × |Δ[1]|` (`continuous_coordEquiv_symm_prodMap`). Hence
`|N(D)|` is path-connected and all its homotopy groups vanish.

**Corollary** (`holimRestrict_isWeakEquivalence_of_comma_cofiltered`): homotopy cofinality for
functors all of whose comma categories `G/j` are cofiltered. Initiality of `G` alone is not
assumed to suffice.
-/

noncomputable section

universe w v₁ u₁ t

open CategoryTheory Limits Opposite Simplicial MonoidalCategory SSet StableAdams.GammaSpaceHomotopyTheory Topology
open scoped Topology.Homotopy unitInterval

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace CofWeak

variable {D : Type u₁} [Category.{v₁} D]

lemma subsingleton_pt : Subsingleton |(Δ[0] : SSet.{t})| := by
  have : Subsingleton (stdSimplex ℝ (Fin 1)) := ⟨fun a b => by
    ext i
    fin_cases i
    have ha := a.2.2
    have hb := b.2.2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton] at ha hb
    simp [ha, hb]⟩
  exact (RealizationPiZero.stdSimplexHomeo.{t} 0).symm.injective.subsingleton

lemma const_eq {X Y : SSet.{t}} (y : Y _⦋0⦌) :
    (SSet.const y : X ⟶ Y) = stdSimplex.isTerminalObj₀.from X ≫ yonedaEquiv.symm y := by
  rw [stdSimplex.isTerminalObj₀.hom_ext (stdSimplex.isTerminalObj₀.from X)
    (SSet.const (yonedaEquiv (𝟙 (Δ[0] : SSet.{t})))), SSet.const_comp, yonedaEquiv_symm_app_id]

lemma toTop_toPt_comp_apply {X Y : SSet.{t}} (g : Δ[0] ⟶ Y) (a b : |X|) :
    SSet.toTop.map (stdSimplex.isTerminalObj₀.from X ≫ g) a =
      SSet.toTop.map (stdSimplex.isTerminalObj₀.from X ≫ g) b := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  congr 1
  exact (subsingleton_pt).elim _ _

/-- The two vertices of `|Δ[1]|`. -/
abbrev vtx (k : Fin 2) : |(Δ[1] : SSet.{t})| :=
  SSet.toTop.map (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm k) : Δ[0] ⟶ Δ[1])
    ((RealizationPiZero.stdSimplexHomeo.{t} 0) ⟨fun _ => 1, by simp, by simp⟩)

instance pathConnected_Δ₁ : PathConnectedSpace |(Δ[1] : SSet.{t})| := by
  have hc : IsPathConnected (stdSimplex ℝ (Fin 2)) :=
    (convex_stdSimplex ℝ (Fin 2)).isPathConnected ⟨fun _ => 1 / 2, by
      refine ⟨fun i => by norm_num, ?_⟩
      norm_num⟩
  have : PathConnectedSpace (stdSimplex ℝ (Fin 2)) := isPathConnected_iff_pathConnectedSpace.1 hc
  exact (RealizationPiZero.stdSimplexHomeo.{t} 1).surjective.pathConnectedSpace
    (RealizationPiZero.stdSimplexHomeo.{t} 1).continuous

/-- A path between the two vertices of `|Δ[1]|`. -/
def edgePath : Path (vtx 0) (vtx 1) := PathConnectedSpace.somePath _ _

variable {X Y : SSet.{t}} [hX : X.Finite]

/-- **The realization of a simplicial homotopy on a finite simplicial set.** -/
def realHomotopy {f g : X ⟶ Y} (H : SSet.Homotopy f g) :
    ContinuousMap.Homotopy (SSet.toTop.map f).hom (SSet.toTop.map g).hom where
  toFun p := SSet.toTop.map H.h ((ProdSimplex.coordEquiv X Δ[1]).symm (p.2, edgePath p.1))
  continuous_toFun := by
    have := FiniteRealization.compactSpace_of_finite X
    let T := ULift.{t} I × |X|
    have hc := ProdSimplex.continuous_coordEquiv_symm_prodMap X Δ[1] T
      ⟨Prod.snd, continuous_snd⟩
      ⟨fun t => edgePath t.1.down, (edgePath).continuous.comp
        (continuous_uliftDown.comp continuous_fst)⟩
    have hd : Continuous fun p : I × |X| => ((ULift.up p.1, p.2) : T) :=
      (continuous_uliftUp.comp continuous_fst).prodMk continuous_snd
    exact (SSet.toTop.map H.h).hom.continuous.comp
      (hc.comp ((hd.prodMk hd)))
  map_zero_left a := by
    change SSet.toTop.map H.h ((ProdSimplex.coordEquiv X Δ[1]).symm (a, edgePath 0)) =
      SSet.toTop.map f a
    have e : (ProdSimplex.coordEquiv X Δ[1]).symm (a, edgePath 0) =
        SSet.toTop.map ι₀ a := by
      rw [Equiv.symm_apply_eq, ProdSimplex.coordEquiv_apply]
      unfold ProdSimplex.coord
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, ι₀_fst, ι₀_snd, CategoryTheory.Functor.map_id, Path.source,
        const_eq, Functor.map_comp]
      refine Prod.ext rfl ?_
      exact congrArg (fun z => SSet.toTop.map
        (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 0) : Δ[0] ⟶ Δ[1]) z)
        ((subsingleton_pt).elim _ _)
    rw [e, ← ConcreteCategory.comp_apply, ← Functor.map_comp, H.h₀]
  map_one_left a := by
    change SSet.toTop.map H.h ((ProdSimplex.coordEquiv X Δ[1]).symm (a, edgePath 1)) =
      SSet.toTop.map g a
    have e : (ProdSimplex.coordEquiv X Δ[1]).symm (a, edgePath 1) =
        SSet.toTop.map ι₁ a := by
      rw [Equiv.symm_apply_eq, ProdSimplex.coordEquiv_apply]
      unfold ProdSimplex.coord
      rw [← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
        ← Functor.map_comp, ι₁_fst, ι₁_snd, CategoryTheory.Functor.map_id, Path.target,
        const_eq, Functor.map_comp]
      refine Prod.ext rfl ?_
      exact congrArg (fun z => SSet.toTop.map
        (yonedaEquiv.symm (stdSimplex.obj₀Equiv.symm 1) : Δ[0] ⟶ Δ[1]) z)
        ((subsingleton_pt).elim _ _)
    rw [e, ← ConcreteCategory.comp_apply, ← Functor.map_comp, H.h₁]

lemma subsingleton_homotopyGroup_pt (N : Type*) (y : |(Δ[0] : SSet.{t})|) :
    Subsingleton (HomotopyGroup N |(Δ[0] : SSet.{t})| y) := by
  have := subsingleton_pt.{t}
  refine ⟨fun a b => ?_⟩
  induction a using Quotient.inductionOn with
  | h α =>
    induction b using Quotient.inductionOn with
    | h β => exact congrArg _ (GenLoop.ext _ _ fun _ => Subsingleton.elim _ _)

end CofWeak

open CofWeak CofNerve

variable {D : Type u₁} [Category.{v₁} D] [IsCofiltered D]

/-- The realized inclusion of a subcomplex is homotopic to a constant map. -/
lemma exists_realHomotopy (A : (LN.{w} D).Subcomplex) [(A : SSet).Finite] :
    ∃ κ : C(|(A : SSet)|, |LN.{w} D|), (∀ a b, κ a = κ b) ∧
      Nonempty (ContinuousMap.Homotopy κ (SSet.toTop.map A.ι).hom) :=
  ⟨(SSet.toTop.map (stdSimplex.isTerminalObj₀.from _ ≫ ptAt.{w} (apex A))).hom,
    fun a b => toTop_toPt_comp_apply _ a b, ⟨realHomotopy (coneHomotopy.{w} A)⟩⟩

/-- **The nerve of a cofiltered category is weakly contractible.** -/
theorem isWeakEquivalence_toPt_of_isCofiltered :
    SSetW.IsWeakEquivalence (stdSimplex.isTerminalObj₀.from (LN.{w} D)) := by
  have hP := subsingleton_pt.{max u₁ v₁ w}
  refine ⟨⟨fun a b _ => ?_, fun b => ?_⟩, fun n x => ⟨fun a b _ => ?_, fun b => ?_⟩⟩
  · -- path-connectedness
    induction a using Quotient.inductionOn with
    | h x =>
    induction b using Quotient.inductionOn with
    | h y =>
    let f : C(Bool, |LN.{w} D|) := ⟨fun b => if b then x else y, continuous_of_discreteTopology⟩
    obtain ⟨A, hA, g, hg⟩ := CompactFactor.compact_factor f
    obtain ⟨κ, hκ, ⟨F⟩⟩ := exists_realHomotopy A
    have px := F.evalAt (g true)
    have py := F.evalAt (g false)
    have hx : (SSet.toTop.map A.ι) (g true) = x := hg true
    have hy : (SSet.toTop.map A.ι) (g false) = y := hg false
    rw [hκ (g true) (g false)] at px
    exact ZerothHomotopy.sound ((px.symm.trans py).cast hx.symm hy.symm)
  · -- nonemptiness
    induction b using Quotient.inductionOn with
    | h p =>
    refine ⟨ZerothHomotopy.mk (SSet.toTop.map (ptAt.{w} (IsCofiltered.nonempty.some : D)) p), ?_⟩
    exact congrArg _ (hP.elim _ _)
  · -- homotopy groups vanish
    have key : ∀ α : HomotopyGroup (Fin (n + 1)) |LN.{w} D| x,
        α = Quotient.mk _ GenLoop.const := by
      intro α
      induction α using Quotient.inductionOn with
      | h γ =>
      obtain ⟨A, hA, g, hg⟩ := CompactFactor.compact_factor (γ : C(I^(Fin (n + 1)), |LN.{w} D|))
      obtain ⟨κ, hκ, ⟨F⟩⟩ := exists_realHomotopy A
      have hinj := (ClosedMono.isClosedEmbedding_toTop_map A.ι).injective
      let a₀ := g (fun _ => 0)
      have h0 : (fun _ => 0 : I^(Fin (n + 1))) ∈ Cube.boundary (Fin (n + 1)) := ⟨0, Or.inl rfl⟩
      have hb : ∀ y ∈ Cube.boundary (Fin (n + 1)), g y = a₀ := fun y hy =>
        hinj ((hg y).trans ((GenLoop.boundary γ y hy).trans ((GenLoop.boundary γ _ h0).symm.trans (hg _).symm)))
      let γ' : Ω^ (Fin (n + 1)) |(A : SSet)| a₀ := ⟨g, hb⟩
      have hxa : (SSet.toTop.map A.ι) a₀ = x := (hg _).trans (GenLoop.boundary γ _ h0)
      subst hxa
      have e₁ : γ = genLoopMap (SSet.toTop.map A.ι).hom a₀ γ' := GenLoop.ext _ _ fun y => (hg y).symm
      have e₂ : (GenLoop.const : Ω^ (Fin (n + 1)) |LN.{w} D| _) =
          genLoopMap (SSet.toTop.map A.ι).hom a₀ GenLoop.const := GenLoop.ext _ _ fun _ => rfl
      have e₃ : genLoopMap κ a₀ γ' = genLoopMap κ a₀ GenLoop.const :=
        GenLoop.ext _ _ fun y => hκ _ _
      have k₁ := homotopyGroupMap_of_homotopy (n + 1) F a₀ (Quotient.mk _ γ')
      have k₂ := homotopyGroupMap_of_homotopy (n + 1) F a₀ (Quotient.mk _ GenLoop.const)
      rw [homotopyGroupMap_mk, homotopyGroupMap_mk] at k₁ k₂
      rw [e₁, e₂, k₁, k₂, e₃]
    exact (key a).trans (key b).symm
  · -- surjectivity onto the homotopy groups of a point
    have := subsingleton_homotopyGroup_pt.{max u₁ v₁ w} (Fin (n + 1))
      ((SSet.toTop.map (stdSimplex.isTerminalObj₀.from (LN.{w} D))).hom x)
    exact ⟨Quotient.mk _ GenLoop.const, Subsingleton.elim _ _⟩

/-- **Homotopy cofinality for cofiltered commas.** If every comma category `G/j` is cofiltered,
restriction along `G` is a weak equivalence on objectwise Kan diagrams. -/
theorem holimRestrict_isWeakEquivalence_of_comma_cofiltered {J J' : Type u₁} [Category.{v₁} J]
    [Category.{v₁} J'] (G : J' ⥤ J) [hG : ∀ j, IsCofiltered (CostructuredArrow G j)]
    (F : J ⥤ SSet.{w}) [∀ a, KanComplex (F.obj a)] :
    SSetW.IsWeakEquivalence (holimRestrict G F) :=
  holimRestrict_isWeakEquivalence_of_comma G (fun j =>
    isWeakEquivalence_toPt_of_isCofiltered.{w} (D := CostructuredArrow G j)) F

end HoLim

end StableAdams.EtaleHomotopyType
