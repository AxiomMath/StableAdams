module

public import StableAdams.AlgebraicTopology.SimplicialSet.KanComplex.FibrantReplacement.FillingFunctor
public import Mathlib.Combinatorics.Quiver.ReflQuiver
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.Basic
import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.Anodyne
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Export: the countable free Kan-filling functor
-/

open CategoryTheory Limits Simplicial Opposite MorphismProperty

namespace StableAdams.SectionedFibrationClassification

universe u

open KanFill SSet in
/-- **An explicit countable free Kan-filling functor.** `T : sSet → sSet` with natural `u_X : X → T X` that is a
monomorphism, an anodyne extension (hence a Kan–Quillen weak equivalence) and has Kan target. Construction:
`T = colim_{r<ω} T_r` (`tower`), `T_0 = 1`, `T_{r+1} = St ∘ T_r` with transition the stage inclusion; the stage `St Y`
attaches one simplex `fill l : Δ[n+1] → St Y` along every horn label `l : Λ[n+1, i] → Y` (all `n + 1 ≥ 1`, all `i`)
with the universal property of that multiple pushout; every label is a distinct cell (the top simplex of `fill l`
is the new simplex `(l, 1)`), and a map `f` acts on labels by `l ↦ f ∘ l` and on attached simplices by the
identity on their simplex coordinate. -/
theorem countable_free_kan_filling_functor :
    (∀ X : SSet.{u}, Mono (uT.app X) ∧ anodyneExtensions (uT.app X) ∧ KanComplex (T.obj X) ∧
      StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (uT.app X)) ∧
    T = colimit tower.{u} ∧ uT = colimit.ι tower.{u} 0 ∧ tower.{u}.obj 0 = 𝟭 _ ∧
    (∀ r, tower.{u}.obj (r + 1) = tower.{u}.obj r ⋙ stage) ∧
    (∀ r, tower.{u}.map (homOfLE (Nat.le_add_right r 1)) = Functor.whiskerLeft (tower.{u}.obj r) stageι) ∧
    (∀ (Y Z : SSet.{u}) (g : Y ⟶ Z) (h : ∀ l : Lab Y, (Δ[l.n + 1] : SSet.{u}) ⟶ Z),
      (∀ l, (horn.{u} (l.n + 1) l.i).ι ≫ h l = l.a ≫ g) →
      ∃! k : stage.obj Y ⟶ Z, stageι.app Y ≫ k = g ∧ ∀ l, fill l ≫ k = h l) ∧
    (∀ (Y : SSet.{u}) (l : Lab Y), (horn.{u} (l.n + 1) l.i).ι ≫ fill l = l.a ≫ stageι.app Y) ∧
    (∀ {Y Y' : SSet.{u}} (f : Y ⟶ Y') (l : Lab Y), fill l ≫ stage.map f = fill (l.map f)) ∧
    (∀ (Y : SSet.{u}) (l : Lab Y), ∃ h : stdSimplex.objEquiv.symm (𝟙 ⦋l.n + 1⦌) ∉ (horn.{u} (l.n + 1) l.i).obj (op ⦋l.n + 1⦌),
      (fill l).app _ (stdSimplex.objEquiv.symm (𝟙 ⦋l.n + 1⦌)) = Sum.inr ⟨l, _, h⟩) :=
  ⟨fun X => ⟨inferInstance, uT_anodyne X, inferInstance,
      StableAdams.GammaSpaceHomotopyTheory.KanQuillen.anodyneExtensions_le_weakEquivalences _ (uT_anodyne X)⟩,
    rfl, rfl, rfl, fun _ => rfl,
    fun r => Functor.ofSequence_map_homOfLE_succ (X := towerF.{u}) _ r,
    fun _ _ g h hw => stage_universal g h hw, fun _ l => ι_fill l, fun f l => fill_stF f l, fun _ l => fill_top l⟩

end StableAdams.SectionedFibrationClassification
