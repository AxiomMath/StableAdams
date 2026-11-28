module

public import StableAdams.AlgebraicTopology.Completion.Rational.Whitehead
public import StableAdams.AlgebraicTopology.Completion.LinearCosimplicial.NormalizedPiece
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.WeakEquivalence
public import StableAdams.AlgebraicTopology.ModelCategory.KanQuillen.FiberCriterion
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.Completion.AffineResolution.Connectivity
public import StableAdams.AlgebraicTopology.SimplicialModule.HomotopyGroup.Additive
public import StableAdams.Tactic.Extensions
public import StableAdams.AlgebraicTopology.Completion.Rational.Convergence.TowerConnectivity

@[expose] public section

/-!
# Fibres of pullbacks and of linear maps

* `fibreIsoOfIsPullback`: in a pullback square `t, p, r, b`, the fibre of `p` over `p e` is the
  fibre of `r` over `r (t e)`;
* `fibreIsoOfConj`: fibres are invariant under conjugation by isomorphisms;
* `fibreLinIso`: for maps `f₁ : A ⟶ B₁`, `f₂ : A ⟶ B₂` of simplicial modules and a vertex `a`, the
  fibre of `(U f₁, U f₂) : SimplicialModel.U A ⟶ SimplicialModel.U B₁ ⊗ SimplicialModel.U B₂` over its value at `a` is (by translation by `a`) the
  underlying simplicial set of the simplicial module `ker₂ f₁ f₂ = ker f₁ ∩ ker f₂`;
* `uniquelyDivisible_π_U`, `mul_comm_π_U`: the positive homotopy groups of the underlying
  simplicial set of a simplicial `ULift ℚ`-module are uniquely divisible and commutative at every
  vertex (`vertexAddEquiv`), and so are those of anything isomorphic to one.
-/

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.BKCompleteness

open SSet StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.KanQuillen StableAdams.ArithmeticFractureSquare.SimplicialModel
  StableAdams.ArithmeticFractureSquare.BKCompleteness.Normalized StableAdams.ArithmeticFractureSquare.BKRational

/-! ### Fibres of pullbacks -/

section Pullback

variable {P E B C : SSet.{u}} {t : P ⟶ E} {p : P ⟶ B} {r : E ⟶ C} {b : B ⟶ C}

lemma vertex_eq_of_isPullback (h : IsPullback t p r b) (e : P _⦋0⦌) :
    r.app _ (t.app _ e) = b.app _ (p.app _ e) := by
  have := congrArg (fun φ => φ.app (op ⦋0⦌) e) h.w
  exact this

/-- **The fibre of a pullback.** -/
def fibreIsoOfIsPullback (h : IsPullback t p r b) (e : P _⦋0⦌) :
    (fibre p (p.app _ e) : SSet.{u}) ≅ (fibre r (r.app _ (t.app _ e)) : SSet.{u}) where
  hom := liftFibre _ ((fibre p (p.app _ e)).ι ≫ t) (by
    rw [Category.assoc, h.w, fibre_ι_comp_assoc, const_comp, vertex_eq_of_isPullback h e])
  inv := liftFibre _ (h.lift (fibre r (r.app _ (t.app _ e))).ι (SSet.const (p.app _ e)) (by
    rw [fibre_ι_comp, const_comp, vertex_eq_of_isPullback h e])) (h.lift_snd _ _ _)
  hom_inv_id := by
    rw [← cancel_mono (fibre p (p.app _ e)).ι, Category.assoc, liftFibre_ι, Category.id_comp]
    apply h.hom_ext
    · rw [Category.assoc, h.lift_fst, liftFibre_ι]
    · rw [Category.assoc, h.lift_snd, comp_const, fibre_ι_comp]
  inv_hom_id := by
    rw [← cancel_mono (fibre r (r.app _ (t.app _ e))).ι, Category.assoc, liftFibre_ι,
      liftFibre_ι_assoc, h.lift_fst, Category.id_comp]

end Pullback

/-! ### Fibres under conjugation -/

section Conj

variable {E E' C C' : SSet.{u}} (eE : E' ≅ E) (eC : C' ≅ C) (p : E ⟶ C) (p' : E' ⟶ C')
  (w : eE.hom ≫ p = p' ≫ eC.hom)

include w in
lemma vertex_eq_of_conj (e' : E' _⦋0⦌) :
    eC.hom.app _ (p'.app _ e') = p.app _ (eE.hom.app _ e') := by
  have := congrArg (fun φ => φ.app (op ⦋0⦌) e') w
  exact this.symm

include w in
lemma conj_inv : eE.inv ≫ p' = p ≫ eC.inv := by
  rw [Iso.eq_comp_inv, Category.assoc, ← w, Iso.inv_hom_id_assoc]

/-- **Fibres are invariant under conjugation by isomorphisms.** -/
def fibreIsoOfConj (e' : E' _⦋0⦌) :
    (fibre p' (p'.app _ e') : SSet.{u}) ≅ (fibre p (p.app _ (eE.hom.app _ e')) : SSet.{u}) where
  hom := liftFibre _ ((fibre p' (p'.app _ e')).ι ≫ eE.hom) (by
    rw [Category.assoc, w, fibre_ι_comp_assoc, const_comp, vertex_eq_of_conj eE eC p p' w])
  inv := liftFibre _ ((fibre p (p.app _ (eE.hom.app _ e'))).ι ≫ eE.inv) (by
    rw [Category.assoc, conj_inv eE eC p p' w, fibre_ι_comp_assoc, const_comp,
      ← vertex_eq_of_conj eE eC p p' w]
    congr 1
    rw [← ConcreteCategory.comp_apply, ← NatTrans.comp_app, eC.hom_inv_id, NatTrans.id_app,
      ConcreteCategory.id_apply])
  hom_inv_id := by
    rw [← cancel_mono (fibre p' (p'.app _ e')).ι, Category.assoc, liftFibre_ι, liftFibre_ι_assoc,
      Category.assoc, Iso.hom_inv_id, Category.comp_id, Category.id_comp]
  inv_hom_id := by
    rw [← cancel_mono (fibre p (p.app _ (eE.hom.app _ e'))).ι, Category.assoc, liftFibre_ι,
      liftFibre_ι_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.id_comp]

end Conj

/-! ### Fibres of linear maps -/

section Linear

variable {R : Type u} [Ring R] {A B₁ B₂ : SimplicialObject (ModuleCat.{u} R)} (f₁ : A ⟶ B₁)
  (f₂ : A ⟶ B₂)

/-- The joint kernel `ker f₁ ∩ ker f₂`, as a simplicial module. -/
abbrev ker₂ : SimplicialObject (ModuleCat.{u} R) := kerObj (kerι f₁ ≫ f₂)

/-- The pair `(U f₁, U f₂) : SimplicialModel.U A ⟶ SimplicialModel.U B₁ ⊗ SimplicialModel.U B₂`. -/
abbrev pairU : SimplicialModel.U A ⟶ SimplicialModel.U B₁ ⊗ SimplicialModel.U B₂ := CartesianMonoidalCategory.lift (Umap f₁) (Umap f₂)

/-- The degenerate `r`-simplex on a vertex. -/
abbrev degAt (M : SimplicialObject (ModuleCat.{u} R)) (r : SimplexCategoryᵒᵖ) (a : M _⦋0⦌) :
    M.obj r :=
  (M.map (r.unop.const _ 0).op).hom a

lemma app_degAt {M M' : SimplicialObject (ModuleCat.{u} R)} (g : M ⟶ M')
    (r : SimplexCategoryᵒᵖ) (a : M _⦋0⦌) :
    (g.app r).hom (degAt M r a) = degAt M' r ((g.app _).hom a) := by
  change ((M.map (r.unop.const _ 0).op ≫ g.app r).hom) a =
    ((g.app _ ≫ M'.map (r.unop.const _ 0).op).hom) a
  rw [g.naturality]

lemma degAt_map (M : SimplicialObject (ModuleCat.{u} R)) {r r' : SimplexCategoryᵒᵖ} (θ : r ⟶ r')
    (a : M _⦋0⦌) : (M.map θ).hom (degAt M r a) = degAt M r' a := by
  change ((M.map (r.unop.const _ 0).op ≫ M.map θ).hom) a = _
  rw [← M.map_comp]
  rfl

variable (a : A _⦋0⦌)

lemma mem_fibre_pairU_iff {r : SimplexCategoryᵒᵖ} (y : A.obj r) :
    y ∈ (fibre (pairU f₁ f₂) ((pairU f₁ f₂).app _ a)).obj r ↔
      (f₁.app r).hom y = (f₁.app r).hom (degAt A r a) ∧
        (f₂.app r).hom y = (f₂.app r).hom (degAt A r a) := by
  rw [mem_fibre_iff, app_degAt, app_degAt]
  exact Prod.ext_iff

/-- **Translation by `a`**: the fibre of `(U f₁, U f₂)` over its value at `a` is `SimplicialModel.U (ker₂ f₁ f₂)`. -/
def fibreLinIso :
    (fibre (pairU f₁ f₂) ((pairU f₁ f₂).app _ a) : SSet.{u}) ≅ SimplicialModel.U (ker₂ f₁ f₂) where
  hom :=
    { app r := TypeCat.ofHom fun y =>
        ⟨⟨(y.1 : A.obj r) - degAt A r a, by
          rw [LinearMap.mem_ker, map_sub, ((mem_fibre_pairU_iff f₁ f₂ a y.1).1 y.2).1,
            sub_self]⟩, by
          refine LinearMap.mem_ker.2 ?_
          change (f₂.app r).hom ((y.1 : A.obj r) - degAt A r a) = 0
          rw [map_sub, ((mem_fibre_pairU_iff f₁ f₂ a y.1).1 y.2).2, sub_self]⟩
      naturality r r' θ := by
        ext y
        apply Subtype.ext
        apply Subtype.ext
        change (A.map θ).hom (y.1 : A.obj r) - degAt A r' a =
          (A.map θ).hom ((y.1 : A.obj r) - degAt A r a)
        rw [map_sub, degAt_map] }
  inv :=
    { app r := TypeCat.ofHom fun z =>
        ⟨(z.1.1 : A.obj r) + degAt A r a, by
          rw [mem_fibre_pairU_iff, map_add, map_add]
          have h1 : (f₁.app r).hom z.1.1 = 0 := z.1.2
          have h2 : (f₂.app r).hom z.1.1 = 0 := z.2
          rw [h1, h2, zero_add, zero_add]
          exact ⟨rfl, rfl⟩⟩
      naturality r r' θ := by
        ext z
        apply Subtype.ext
        change (A.map θ).hom (z.1.1 : A.obj r) + degAt A r' a =
          (A.map θ).hom ((z.1.1 : A.obj r) + degAt A r a)
        rw [map_add, degAt_map] }
  hom_inv_id := by
    ext r y
    apply Subtype.ext
    change (y.1 : A.obj r) - degAt A r a + degAt A r a = y.1
    rw [sub_add_cancel]
  inv_hom_id := by
    ext r z
    apply Subtype.ext
    apply Subtype.ext
    change (z.1.1 : A.obj r) + degAt A r a - degAt A r a = z.1.1
    rw [add_sub_cancel_right]

end Linear

/-! ### Homotopy groups of simplicial `ℚ`-modules -/

section Rational

variable (G : SimplicialObject (ModuleCat.{u} Qu.{u}))

/-- **The positive homotopy groups of a simplicial `ℚ`-module are uniquely divisible.** -/
theorem uniquelyDivisible_π_U (n : ℕ) (a : (SimplicialModel.U G) _⦋0⦌) :
    UniquelyDivisible (KanCx.π (SimplicialModel.U G) (n + 1) a) :=
  uniquelyDivisible_of_addEquiv (vertexAddEquiv G n a) fun s hs =>
    zsmul_bijective_of_qu_module s hs

/-- **The positive homotopy groups of a simplicial module are commutative.** -/
theorem mul_comm_π_U {R : Type u} [Ring R] (G : SimplicialObject (ModuleCat.{u} R)) (n : ℕ)
    (a : (SimplicialModel.U G) _⦋0⦌) (s t : KanCx.π (SimplicialModel.U G) (n + 1) a) : s * t = t * s := by
  apply (vertexMulEquiv G n a).injective
  rw [map_mul, map_mul, mul_comm]

variable {F : SSet.{u}} [KanComplex F]

/-- `π_{n+1}(F, v) ≃* π_{n+1}(SimplicialModel.U G, e v)` for an isomorphism `e : F ≅ SimplicialModel.U G`. -/
def piMulEquivOfIso {R : Type u} [Ring R] {G : SimplicialObject (ModuleCat.{u} R)} (e : F ≅ SimplicialModel.U G)
    (n : ℕ) (v : F _⦋0⦌) :
    KanCx.π F (n + 1) v ≃* KanCx.π (SimplicialModel.U G) (n + 1) (e.hom.app _ v) :=
  MulEquiv.ofBijective (KanCx.mapπHom e.hom rfl) (mapπ_bijective_of_iso e (n + 1) v)

theorem uniquelyDivisible_of_iso (e : F ≅ SimplicialModel.U G) (n : ℕ) (v : F _⦋0⦌) :
    UniquelyDivisible (KanCx.π F (n + 1) v) :=
  (uniquelyDivisible_π_U G n _).of_mulEquiv (piMulEquivOfIso e n v)

theorem mul_comm_of_iso {R : Type u} [Ring R] {G : SimplicialObject (ModuleCat.{u} R)}
    (e : F ≅ SimplicialModel.U G) (n : ℕ) (v : F _⦋0⦌) (s t : KanCx.π F (n + 1) v) : s * t = t * s := by
  apply (piMulEquivOfIso e n v).injective
  rw [map_mul, map_mul, mul_comm_π_U]

end Rational

end StableAdams.ArithmeticFractureSquare.BKCompleteness
