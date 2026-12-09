module

public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Evaluation
import all Mathlib.AlgebraicTopology.SingularSet
import all Mathlib.CategoryTheory.Iso
import all TauCeti.CategoryTheory.Category.Pointed.Smash.Basic
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.Cotensor.Level
public import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.BlockSwap
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Product.FiniteLimits
import StableAdams.AlgebraicTopology.SimplicialSet.Realization.Hausdorff
import StableAdams.AlgebraicTopology.Spectra.Symmetric.LoopShift.Twist.Level
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized two-loop evaluation of `Map_*(C ∧ C, X)` and the twist

For a pointed simplicial set `X` and `M = Map_*(C ∧ C, X)`, with `q : Δ[1] ⟶ C` the circle quotient and
`ι : I ≃ₜ |Δ[1]|` the interval of the retained realized structure maps:

* `ev2 X : M × (Δ[1] × Δ[1]) ⟶ X`, `(φ, a, b) ↦ φ([a] ∧ [b])`;
* `rEv2 X : |M| × I × I → |X|`, its realization; **`rEv2_pre`**: restriction along the circle swap
  `β_{C,C}` swaps the two interval coordinates; **`rEv2_post`**: postcomposition with
  `g : X ⟶ X'` is `|g| ∘ -`;
* `twist_apply`, `twist_loop`: under the level identification `Ψ ≫ cotLevelIso`, the level-`n`
  twist of `R (R Z)` is `|Map_*(C ∧ C, Z(τ n))|` (`actτ n Z`) followed by restriction along
  `β_{C,C}`, pointwise and on generalized loops.
-/

open CategoryTheory MonoidalCategory MonoidalClosed Limits Simplicial Topology unitInterval

noncomputable section

namespace StableAdams.ConnectiveComplexKTheory.SymStab.TwistCube

open StableAdams.AlgebraicPermutativeCategories.SimplicialSymmetricSpectra StableAdams.SectionedFibrationClassification.SymSp StableAdams.SectionedFibrationClassification.SymSp.ProjLevel StableAdams.SectionedFibrationClassification.SymStab
open StableAdams.ConnectiveComplexKTheory.SymStab StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.ProdSimplex StableAdams.GammaSpaceHomotopyTheory.RealizationPiZero

open scoped Topology.Homotopy

attribute [-instance] CategoryTheory.catToReflQuiver

local notation "C" => PointedSSet.circle

/-- The realized basepoint of a pointed simplicial set. -/
abbrev rbase (L : PointedSSet.{0}) : |L.right| := SSet.toTop.map L.hom (stdSimplexHomeo 0 default)

lemma rbase_map {L L' : PointedSSet.{0}} (f : L ⟶ L') : SSet.toTop.map f.right (rbase L) = rbase L' := by
  rw [rbase, rbase, ← ConcreteCategory.comp_apply, ← Functor.map_comp, Under.w f]

/-- `Δ[1] × Δ[1]`. -/
abbrev D2 : SSet.{0} := (Δ[1] : SSet.{0}) ⊗ (Δ[1] : SSet.{0})

instance : CompactSpace |D2| := (productHomeoOfCompact (Δ[1] : SSet.{0}) Δ[1]).symm.compactSpace

instance : T2Space |D2| := StableAdams.GammaSpaceHomotopyTheory.Hausdorff.t2Space _

/-- `Δ[1] × Δ[1] ⟶ C ∧ C`. -/
def qq : D2 ⟶ (C ⊗ C).right :=
  (SSet.S1.quotient ⊗ₘ SSet.S1.quotient) ≫ PointedSSet.smashProj C C

/-- The simplicial evaluation `Map_*(C ∧ C, X) × (Δ[1] × Δ[1]) ⟶ X`. -/
def ev2 (X : PointedSSet.{0}) : ((ihom (C ⊗ C)).obj X).right ⊗ D2 ⟶ X.right :=
  (((ihom (C ⊗ C)).obj X).right ◁ qq) ≫ evS (C ⊗ C) X

lemma qq_braid : (β_ (Δ[1] : SSet.{0}) Δ[1]).hom ≫ qq = qq ≫ (β_ C C).hom.right := by
  ext n z; exact rfl

lemma ev2_pre (X : PointedSSet.{0}) :
    (((pre (β_ C C).hom).app X).right ▷ D2) ≫ ev2 X =
      (((ihom (C ⊗ C)).obj X).right ◁ (β_ (Δ[1] : SSet.{0}) Δ[1]).hom) ≫ ev2 X := by
  unfold ev2
  rw [← whisker_exchange_assoc, evS_pre, ← MonoidalCategory.whiskerLeft_comp_assoc, ← qq_braid,
    MonoidalCategory.whiskerLeft_comp_assoc]

lemma ev2_post {X X' : PointedSSet.{0}} (g : X ⟶ X') :
    (((ihom (C ⊗ C)).map g).right ▷ D2) ≫ ev2 X' = ev2 X ≫ g.right := by
  unfold ev2
  rw [← whisker_exchange_assoc, evS_post, Category.assoc]

/-- Evaluation of the base map is the base point. -/
lemma ev2_base_map (X : PointedSSet.{0}) :
    (((ihom (C ⊗ C)).obj X).hom ▷ D2) ≫ ev2 X = PtSSet.toStdZero _ ≫ X.hom := by
  ext n ⟨φ, a, b⟩
  change ((ihom.ev (C ⊗ C)).app X).right.app n (PointedSSet.smashMk
    (PointedSSet.smashMk (SSet.S1.quotient.app n a) (SSet.S1.quotient.app n b))
    (((ihom (C ⊗ C)).obj X).hom.app n φ)) = X.hom.app n _
  rw [PointedSSet.hom_app, PointedSSet.hom_app, PointedSSet.smashMk_point_right]
  exact PointedSSet.app_point ((ihom.ev (C ⊗ C)).app X) n

lemma quot_vertex (i : Fin 2) (n : SimplexCategoryᵒᵖ) (a : (Δ[0] : SSet.{0}).obj n) :
    SSet.S1.quotient.app n ((CircleQuotient.vertex i).app n a) = PointedSSet.circle.point n := by
  have h := congrArg (fun f => f.app n a) (SSet.S1.δ_quotient i)
  exact (h.trans (PointedSSet.hom_app C n a))

lemma ev2_base_left (X : PointedSSet.{0}) (i : Fin 2) :
    (((ihom (C ⊗ C)).obj X).right ◁ (CircleQuotient.vertex i ▷ (Δ[1] : SSet.{0}))) ≫ ev2 X =
      PtSSet.toStdZero _ ≫ X.hom := by
  ext n ⟨φ, a, b⟩
  change ((ihom.ev (C ⊗ C)).app X).right.app n (PointedSSet.smashMk
    (PointedSSet.smashMk (SSet.S1.quotient.app n ((CircleQuotient.vertex i).app n a))
      (SSet.S1.quotient.app n b)) φ) = X.hom.app n _
  rw [quot_vertex, PointedSSet.hom_app, PointedSSet.smashMk_point_left,
    PointedSSet.smashMk_point_left]
  exact PointedSSet.app_point ((ihom.ev (C ⊗ C)).app X) n

lemma ev2_base_right (X : PointedSSet.{0}) (i : Fin 2) :
    (((ihom (C ⊗ C)).obj X).right ◁ ((Δ[1] : SSet.{0}) ◁ CircleQuotient.vertex i)) ≫ ev2 X =
      PtSSet.toStdZero _ ≫ X.hom := by
  ext n ⟨φ, a, b⟩
  change ((ihom.ev (C ⊗ C)).app X).right.app n (PointedSSet.smashMk
    (PointedSSet.smashMk (SSet.S1.quotient.app n a)
      (SSet.S1.quotient.app n ((CircleQuotient.vertex i).app n b))) φ) = X.hom.app n _
  rw [quot_vertex, PointedSSet.hom_app, PointedSSet.smashMk_point_right,
    PointedSSet.smashMk_point_left]
  exact PointedSSet.app_point ((ihom.ev (C ⊗ C)).app X) n

/-! ### Realization -/

/-- The interval of the retained realized structure maps. -/
abbrev ι : I ≃ₜ |(Δ[1] : SSet.{0})| := Spectrum.intervalHomeo.{0}

lemma vertex_yoneda (i : Fin 2) :
    SSet.yonedaEquiv.symm ((CircleQuotient.vertex.{0} i).app _
      (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌))) = CircleQuotient.vertex i := by
  rw [← SSet.yonedaEquiv_symm_comp]
  have : SSet.yonedaEquiv.symm (SSet.stdSimplex.objEquiv.symm (𝟙 ⦋0⦌) :
      (Δ[0] : SSet.{0}) _⦋0⦌) = 𝟙 _ := by
    apply SSet.yonedaEquiv.injective
    rw [Equiv.apply_symm_apply]
    rfl
  rw [this, Category.id_comp]

/-- The point of `|Δ[0]|`. -/
abbrev w0 : |(Δ[0] : SSet.{0})| := stdSimplexHomeo 0 default

lemma ι_zero : ι 0 = SSet.toTop.map (CircleQuotient.vertex 1) w0 := by
  rw [ι, Spectrum.intervalHomeo_zero, simplex_eq_map, vertex_yoneda]

lemma ι_one : ι 1 = SSet.toTop.map (CircleQuotient.vertex 0) w0 := by
  rw [ι, Spectrum.intervalHomeo_one, simplex_eq_map, vertex_yoneda]

/-- The realized evaluation `|Map_*(C ∧ C, X)| × I × I → |X|`. -/
def rEv2 (X : PointedSSet.{0}) : C(|((ihom (C ⊗ C)).obj X).right| × (I × I), |X.right|) :=
  ⟨fun p => SSet.toTop.map (ev2 X) ((productHomeoOfCompact _ D2).symm
      (p.1, (productHomeoOfCompact (Δ[1] : SSet.{0}) Δ[1]).symm (ι p.2.1, ι p.2.2))),
    (SSet.toTop.map (ev2 X)).hom.continuous.comp ((productHomeoOfCompact _ D2).symm.continuous.comp
      (continuous_fst.prodMk ((productHomeoOfCompact (Δ[1] : SSet.{0}) Δ[1]).symm.continuous.comp
        ((ι.continuous.comp (continuous_fst.comp continuous_snd)).prodMk
          (ι.continuous.comp (continuous_snd.comp continuous_snd))))))⟩

lemma rEv2_apply (X : PointedSSet.{0}) (z : |((ihom (C ⊗ C)).obj X).right|) (a b : I) :
    rEv2 X (z, (a, b)) = SSet.toTop.map (ev2 X) ((coordEquiv _ D2).symm
      (z, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b))) := rfl

lemma toStdZero_rbase {A : SSet.{0}} (X : PointedSSet.{0}) (x : |A|) :
    SSet.toTop.map (PtSSet.toStdZero A ≫ X.hom) x = rbase X := by
  rw [Functor.map_comp, ConcreteCategory.comp_apply, rbase]
  congr 1
  exact Subsingleton.elim _ _

lemma rEv2_base_map (X : PointedSSet.{0}) (c : I × I) :
    rEv2 X (rbase ((ihom (C ⊗ C)).obj X), c) = rbase X := by
  obtain ⟨a, b⟩ := c
  rw [rEv2_apply]
  have e : ((rbase ((ihom (C ⊗ C)).obj X), (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b)) :
      _ × _) = Prod.map (SSet.toTop.map ((ihom (C ⊗ C)).obj X).hom) (SSet.toTop.map (𝟙 _))
        (w0, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b)) := by simp
  rw [e, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← Functor.map_comp,
    tensorHom_id, ev2_base_map, toStdZero_rbase]

lemma rEv2_left (X : PointedSSet.{0}) (z : |((ihom (C ⊗ C)).obj X).right|) (i : Fin 2) (b : I) :
    SSet.toTop.map (ev2 X) ((coordEquiv _ D2).symm
      (z, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (SSet.toTop.map (CircleQuotient.vertex i) w0, ι b))) =
      rbase X := by
  have e1 : ((SSet.toTop.map (CircleQuotient.vertex i) w0, ι b) : _ × _) =
      Prod.map (SSet.toTop.map (CircleQuotient.vertex i)) (SSet.toTop.map (𝟙 _)) (w0, ι b) := by simp
  have e2 : ((z, SSet.toTop.map (CircleQuotient.vertex i ⊗ₘ 𝟙 _)
      ((coordEquiv (Δ[0] : SSet.{0}) Δ[1]).symm (w0, ι b))) : _ × _) =
      Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map (CircleQuotient.vertex i ⊗ₘ 𝟙 _))
        (z, (coordEquiv (Δ[0] : SSet.{0}) Δ[1]).symm (w0, ι b)) := by simp
  rw [e1, coordEquiv_symm_naturality, e2, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, tensorHom_id, id_tensorHom, ev2_base_left, toStdZero_rbase]

lemma rEv2_right (X : PointedSSet.{0}) (z : |((ihom (C ⊗ C)).obj X).right|) (i : Fin 2) (a : I) :
    SSet.toTop.map (ev2 X) ((coordEquiv _ D2).symm
      (z, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, SSet.toTop.map (CircleQuotient.vertex i) w0))) =
      rbase X := by
  have e1 : ((ι a, SSet.toTop.map (CircleQuotient.vertex i) w0) : _ × _) =
      Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map (CircleQuotient.vertex i)) (ι a, w0) := by simp
  have e2 : ((z, SSet.toTop.map (𝟙 _ ⊗ₘ CircleQuotient.vertex i)
      ((coordEquiv (Δ[1] : SSet.{0}) Δ[0]).symm (ι a, w0))) : _ × _) =
      Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map (𝟙 _ ⊗ₘ CircleQuotient.vertex i))
        (z, (coordEquiv (Δ[1] : SSet.{0}) Δ[0]).symm (ι a, w0)) := by simp
  rw [e1, coordEquiv_symm_naturality, e2, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, id_tensorHom, id_tensorHom, ev2_base_right, toStdZero_rbase]

lemma rEv2_endpoint_left (X : PointedSSet.{0}) (z : |((ihom (C ⊗ C)).obj X).right|) {a : I}
    (ha : a = 0 ∨ a = 1) (b : I) : rEv2 X (z, (a, b)) = rbase X := by
  rw [rEv2_apply]
  rcases ha with rfl | rfl
  · rw [ι_zero]; exact rEv2_left X z 1 b
  · rw [ι_one]; exact rEv2_left X z 0 b

lemma rEv2_endpoint_right (X : PointedSSet.{0}) (z : |((ihom (C ⊗ C)).obj X).right|) (a : I) {b : I}
    (hb : b = 0 ∨ b = 1) : rEv2 X (z, (a, b)) = rbase X := by
  rw [rEv2_apply]
  rcases hb with rfl | rfl
  · rw [ι_zero]; exact rEv2_right X z 1 a
  · rw [ι_one]; exact rEv2_right X z 0 a

lemma braid_coord (a b : |(Δ[1] : SSet.{0})|) :
    SSet.toTop.map (β_ (Δ[1] : SSet.{0}) Δ[1]).hom ((coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (a, b)) =
      (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (b, a) := by
  rw [Equiv.eq_symm_apply, coordEquiv_apply]
  have h := (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).apply_symm_apply (a, b)
  rw [coordEquiv_apply] at h
  simp only [ProdSimplex.coord, Prod.mk.injEq] at h ⊢
  rw [← ConcreteCategory.comp_apply, ← Functor.map_comp, CartesianMonoidalCategory.braiding_hom_fst,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, CartesianMonoidalCategory.braiding_hom_snd]
  exact ⟨h.2, h.1⟩

/-- **Restriction along the circle swap swaps the two realized circle coordinates.** -/
theorem rEv2_pre (X : PointedSSet.{0}) (z : |((ihom (C ⊗ C)).obj X).right|) (a b : I) :
    rEv2 X (SSet.toTop.map ((pre (β_ C C).hom).app X).right z, (a, b)) = rEv2 X (z, (b, a)) := by
  rw [rEv2_apply, rEv2_apply, ← braid_coord (ι a) (ι b)]
  have e1 : ((SSet.toTop.map ((pre (β_ C C).hom).app X).right z,
      (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b)) : _ × _) =
      Prod.map (SSet.toTop.map ((pre (β_ C C).hom).app X).right) (SSet.toTop.map (𝟙 _))
        (z, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b)) := by simp
  have e2 : ((z, SSet.toTop.map (β_ (Δ[1] : SSet.{0}) Δ[1]).hom
      ((coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b))) : _ × _) =
      Prod.map (SSet.toTop.map (𝟙 _)) (SSet.toTop.map (β_ (Δ[1] : SSet.{0}) Δ[1]).hom)
        (z, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b)) := by simp
  rw [e1, e2, coordEquiv_symm_naturality, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply,
    ← ConcreteCategory.comp_apply, ← Functor.map_comp, ← Functor.map_comp, tensorHom_id, id_tensorHom,
    ev2_pre]

/-- **Postcomposition.** -/
theorem rEv2_post {X X' : PointedSSet.{0}} (g : X ⟶ X') (z : |((ihom (C ⊗ C)).obj X).right|) (c : I × I) :
    rEv2 X' (SSet.toTop.map ((ihom (C ⊗ C)).map g).right z, c) = SSet.toTop.map g.right (rEv2 X (z, c)) := by
  obtain ⟨a, b⟩ := c
  rw [rEv2_apply, rEv2_apply]
  have e1 : ((SSet.toTop.map ((ihom (C ⊗ C)).map g).right z,
      (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b)) : _ × _) =
      Prod.map (SSet.toTop.map ((ihom (C ⊗ C)).map g).right) (SSet.toTop.map (𝟙 _))
        (z, (coordEquiv (Δ[1] : SSet.{0}) Δ[1]).symm (ι a, ι b)) := by simp
  rw [e1, coordEquiv_symm_naturality, ← ConcreteCategory.comp_apply, ← ConcreteCategory.comp_apply,
    ← Functor.map_comp, ← Functor.map_comp, tensorHom_id, ev2_post]

/-! ### Generalized loops and the level twist -/

variable {N : Type} [DecidableEq N]

lemma congr_basedLoopMap {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {M : Type}
    (g : C(A, B)) {a : A} {b : B} (hg : g a = b) (e : M ≃ M) (p : Ω^ M A a) :
    GenLoop.congr _ e (basedLoopMap g hg p) = basedLoopMap g hg (GenLoop.congr _ e p) := by
  ext y; rfl

lemma basedLoopMap_apply' {A B : Type} [TopologicalSpace A] [TopologicalSpace B] {M : Type}
    (g : C(A, B)) {a : A} {b : B} (hg : g a = b) (p : Ω^ M A a) (y : M → I) :
    basedLoopMap g hg p y = g (p y) := rfl

lemma congr_apply' {A : Type} [TopologicalSpace A] {M : Type} {a : A} (e : M ≃ M) (p : Ω^ M A a)
    (y : M → I) : GenLoop.congr a e p y = p (fun m => y (e m)) := rfl

lemma toTop_comp_right {A B D : PointedSSet.{0}} (f : A ⟶ B) (g : B ⟶ D) (x : |A.right|) :
    SSet.toTop.map (f ≫ g).right x = SSet.toTop.map g.right (SSet.toTop.map f.right x) := by
  rw [Under.comp_right, Functor.map_comp, ConcreteCategory.comp_apply]

section twist

local notation "𝔪" => FiniteBijection.mk

variable (n : ℕ) (Z : SymmetricSpectrum)

/-- **The level twist, pointwise on realizations** (`twist_level`): for `x` in `|(R (R Z))_n|`,
`|ev_n(twist ≫ Ψ) ≫ cot| x = |pre β_{C,C}| (|Map_*(C ∧ C, Z(τ n))| (|cot| (|ev_n Ψ| x)))`. -/
lemma twist_apply (x : |((evSpectrum n).obj ((ihom F1C).obj ((ihom F1C).obj Z))).right|) :
    SSet.toTop.map ((evSpectrum n).map ((RTwist.twist Z).hom ≫ TwistBlock.Ψ Z) ≫
      (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z).right x =
    SSet.toTop.map ((pre (β_ C C).hom).app ((evSpectrum (1 + 1 + n)).obj Z)).right
      (SSet.toTop.map ((ihom (C ⊗ C)).map (Z.X.functor.map ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n))).right
        (SSet.toTop.map ((cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z).right
          (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ Z)).right x))) := by
  refine (congrArg (fun f => SSet.toTop.map f.right x) (TwistLevelCot.twist_level n Z)).trans ?_
  dsimp only
  rw [toTop_comp_right, toTop_comp_right]
  exact toTop_comp_right _ _ _

/-- The transposition `τ n ∈ Σ_{2+n}` acting on `Z_{2+n}`. -/
abbrev actτ : (evSpectrum (1 + 1 + n)).obj Z ⟶ (evSpectrum (1 + 1 + n)).obj Z :=
  Z.X.functor.map ((β_ (𝔪 1) (𝔪 1)).hom ▷ 𝔪 n)

/-- Step 1: the twisted loop is `pre β ∘ Map(τ) ∘ (Φ ∘ p)`. -/
lemma twist_loop (p : Ω^ N (|((evSpectrum n).obj ((ihom F1C).obj ((ihom F1C).obj Z))).right|) (rbase _)) :
    basedLoopMap (SSet.toTop.map ((evSpectrum n).map ((RTwist.twist Z).hom ≫ TwistBlock.Ψ Z) ≫
      (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z).right).hom (rbase_map _) p =
    basedLoopMap (SSet.toTop.map ((pre (β_ C C).hom).app ((evSpectrum (1 + 1 + n)).obj Z)).right).hom
      (rbase_map _) (basedLoopMap (SSet.toTop.map ((ihom (C ⊗ C)).map (actτ n Z)).right).hom (rbase_map _)
        (basedLoopMap (SSet.toTop.map ((evSpectrum n).map (TwistBlock.Ψ Z) ≫
          (cotLevelIso (1 + 1) (C ⊗ C) n).hom.app Z).right).hom (rbase_map _) p)) := by
  ext t
  exact (twist_apply n Z (p t)).trans (congrArg _ (congrArg _ (toTop_comp_right _ _ _).symm))

end twist

end StableAdams.ConnectiveComplexKTheory.SymStab.TwistCube
