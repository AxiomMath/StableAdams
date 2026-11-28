module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.Flankification
public import StableAdams.AlgebraicTopology.SimplicialSet.Nerve.QuillenTheoremA.StructuredArrow
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Necklace.FlankificationCouniversal
public import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The nerve of `ℱ_q(K; x, y)` is weakly equivalent to `𝔖K(x, y)_q`

**`fnComp_weak`**: the component functor `fnComp : ℱ_q(K; x, y) ⥤ Discrete 𝔖K(x, y)_q` is a weak
equivalence on nerves. By Theorem A it suffices that each fibre `f ↓ fnComp` is weakly
contractible. On a fibre, flankification is an endofunctor `flankFib` (by `flank_couniv`) with
natural transformations `flankFib ⟶ 𝟭` (`flankι`) and `flankFib ⟶ const T_f` (by
`red_terminal`, `T_f = flank (fnOf w_f)` for the normal word `w_f` of `f`); so the identity of the
nerve of the fibre is homotopic, through `N flankFib`, to a constant map.
-/

open CategoryTheory Simplicial Opposite Limits

namespace StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction

universe u

open StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidifiedRightCone StableAdams.GammaSpaceHomotopyTheory.FlaggedNecklaceCategory
open StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

variable {K : SSet.{u}} {q : ℕ} {x y : K _⦋0⦌}

/-! ### Flankification is a functor -/

/-- The flankification of a morphism (the unique factorization through `flankι`). -/
noncomputable def flankMap {P P' : FN K q x y} (g : P ⟶ P') : flank P ⟶ flank P' :=
  (flank_couniv P.A (fnNF P).1 (fnNF P).2.1 (fnNF P).2.2 P' (flankι P ≫ g)).exists.choose

lemma flankMap_spec {P P' : FN K q x y} (g : P ⟶ P') : flankMap g ≫ flankι P' = flankι P ≫ g :=
  (flank_couniv P.A (fnNF P).1 (fnNF P).2.1 (fnNF P).2.2 P' (flankι P ≫ g)).exists.choose_spec

lemma flankMap_unique {P P' : FN K q x y} (g : P ⟶ P') (h : flank P ⟶ flank P')
    (hh : h ≫ flankι P' = flankι P ≫ g) : h = flankMap g :=
  (flank_couniv P.A (fnNF P).1 (fnNF P).2.1 (fnNF P).2.2 P' (flankι P ≫ g)).unique hh
    (flankMap_spec g)

lemma flankMap_id (P : FN K q x y) : flankMap (𝟙 P) = 𝟙 _ :=
  (flankMap_unique _ _ (by rw [Category.id_comp, Category.comp_id])).symm

lemma flankMap_comp {P P' P'' : FN K q x y} (g : P ⟶ P') (g' : P' ⟶ P'') :
    flankMap (g ≫ g') = flankMap g ≫ flankMap g' :=
  (flankMap_unique _ _ (by
    rw [Category.assoc, flankMap_spec, ← Category.assoc, flankMap_spec, Category.assoc])).symm

/-! ### The fibres -/

/-- The `q`-simplices of `𝔖K(x, y)`. -/
abbrev HS (K : SSet.{u}) (q : ℕ) (x y : K _⦋0⦌) : Type u :=
  (EnrichedCategory.Hom (V := SSet.{u}) (Rig.mk x : Rig K) (Rig.mk y)).obj (op ⦋q⦌)

variable (f : HS K q x y)

/-- The fibre of the component functor over `f`. -/
abbrev Fib := StructuredArrow (⟨f⟩ : Discrete (HS K q x y)) (fnComp (K := K) (q := q) (x := x) (y := y))

lemma fib_val (s : Fib f) : fnVal s.right = f := (Discrete.eq_of_hom s.hom).symm

/-- **Flankification on a fibre.** -/
noncomputable def flankFib : Fib f ⥤ Fib f where
  obj s := StructuredArrow.mk (Y := flank s.right)
    (eqToHom (congrArg Discrete.mk ((fnVal_flank s.right).trans (fib_val f s)).symm))
  map g := StructuredArrow.homMk (flankMap g.right) (Subsingleton.elim _ _)
  map_id s := StructuredArrow.hom_ext _ _ (flankMap_id s.right)
  map_comp g g' := StructuredArrow.hom_ext _ _ (flankMap_comp g.right g'.right)

/-- `flankι` on a fibre. -/
noncomputable def flankFibι : flankFib f ⟶ 𝟭 (Fib f) where
  app s := StructuredArrow.homMk (flankι s.right) (Subsingleton.elim _ _)
  naturality _ _ g := StructuredArrow.hom_ext _ _ (flankMap_spec g.right)

/-- The normal word of `f`. -/
noncomputable abbrev wf : NWord (K := K) q x y := (nfEquiv q x y).symm f

lemma rz_wf : rz (wf f).1 x y (wf f).2.2 = f := (nfEquiv q x y).apply_symm_apply f

/-- **The terminal object of the flanked part of the fibre.** -/
noncomputable def Tf : Fib f :=
  StructuredArrow.mk (Y := flank (fnOf (wf f).1 (wf f).2.2))
    (eqToHom (congrArg Discrete.mk (((fnVal_flank _).trans (fnVal_fnOf _ _)).trans (rz_wf f)).symm))

lemma flank_unique (s : Fib f) :
    Nonempty (Unique (flank s.right ⟶ flank (fnOf (wf f).1 (wf f).2.2))) :=
  red_terminal s.right.A (fnNF s.right).1 (fnNF s.right).2.1 (fnNF s.right).2.2 (wf f).1 (wf f).2.1
    (wf f).2.2 (((fnVal_flank s.right).trans (fib_val f s)).trans (rz_wf f).symm)

/-- The point. -/
noncomputable def ιf : Discrete PUnit.{u + 1} ⥤ Fib f := (Functor.const _).obj (Tf f)

/-- The map to the point. -/
noncomputable def πf : Fib f ⥤ Discrete PUnit.{u + 1} := (Functor.const _).obj ⟨PUnit.unit⟩

/-- The maps to the terminal object. -/
noncomputable def flankFibT : flankFib f ⟶ πf f ⋙ ιf f where
  app s := StructuredArrow.homMk (Classical.choice (flank_unique f s)).default (Subsingleton.elim _ _)
  naturality s _ _ := StructuredArrow.hom_ext _ _ (by
    have u := Classical.choice (flank_unique f s)
    exact (u.uniq _).trans (u.uniq _).symm)

lemma discrete_punit_eq (a : Discrete PUnit.{u + 1}) : a = ⟨PUnit.unit⟩ := rfl

/-- `ιf ⋙ πf` is the identity up to a natural transformation. -/
noncomputable def punitNat : 𝟭 (Discrete PUnit.{u + 1}) ⟶ ιf f ⋙ πf f where
  app a := eqToHom (discrete_punit_eq a)
  naturality _ _ _ := Subsingleton.elim _ _

/-- **Each fibre of the component functor is weakly contractible.** -/
theorem fib_wcontr : WContr (nerve (Fib f)) := by
  have h1 : SSetW.IsWeakEquivalence (nerveMap (flankFib f)) :=
    (nerveMap_weak_iff_of_natTrans (flankFibι f)).2 (SSetW.isWeakEquivalence_id _)
  have h2 : SSetW.IsWeakEquivalence (nerveMap (πf f ⋙ ιf f)) :=
    nerveMap_weak_of_natTrans (flankFibT f) h1
  have h3 : SSetW.IsWeakEquivalence (nerveMap (ιf f ⋙ πf f)) :=
    nerveMap_weak_of_natTrans (punitNat f) (SSetW.isWeakEquivalence_id _)
  have hπ : SSetW.IsWeakEquivalence (nerveMap (πf f)) := by
    unfold SSetW.IsWeakEquivalence at h2 h3 ⊢
    rw [nerveMap_comp, CategoryTheory.Functor.map_comp, TopCat.hom_comp] at h2 h3
    exact IsWeakHomotopyEquivalence.of_comp_of_comp h2 h3
  have hT : IsTerminal (⟨PUnit.unit⟩ : Discrete PUnit.{u + 1}) :=
    IsTerminal.ofUniqueHom (fun _ => eqToHom rfl) (fun _ _ => Subsingleton.elim _ _)
  exact wcontr_of_weak _ hπ (toPoint_weak_of_terminal hT)

/-- **The flagged-necklace nerve is weakly equivalent to the discrete set `𝔖K(x, y)_q`.** -/
theorem fnComp_weak (K : SSet.{u}) (q : ℕ) (x y : K _⦋0⦌) :
    SSetW.IsWeakEquivalence (nerveMap (fnComp : FN K q x y ⥤ Discrete _)) :=
  theoremA _ fun d => fib_wcontr d.as

end StableAdams.GammaSpaceHomotopyTheory.NecklaceBarConstruction
