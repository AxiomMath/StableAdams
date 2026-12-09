module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Columns
public import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveConeNerve
import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.WeakEquivalence
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The singular comma nerve as a diagonal, and the contractible identity case

* **`comBis Φ b`**: the bisimplicial set `(n, i) ↦ {f : Δ^i → WPt Φ 0 n | σ ≡ b}` (outer: string degree `n`,
  inner: singular degree `i`); **`diagComBisIso`**: its diagonal is the singular comma nerve `comCol Φ b`;
* for the identity of `B`, at a fixed singular degree `i`, the column `n ↦ comBis (𝟭 B) b` is the discrete bar
  `barD (coef 𝟭 (const b))` of the family category `Fam B [i]` (**`comRowIso`**), which is weakly contractible
  (initial object, `wcontr_barD_coef_id`);
* **`acyclic_comCol_id`**: the singular comma nerve of `b ↓ 𝟭_B` is integrally acyclic.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

variable {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)

/-- A column of `comBis`: fixed string degree `n`, singular simplices. -/
def comBisCol (b : B.Ob) (n : ℕ) : SSet.{0} where
  obj Δ := {f : C(Tk Δ, WPt Φ 0 n) // ∀ t, ((f t).σ.obj 0 : B.Ob) = b}
  map θ := TypeCat.ofHom fun f => ⟨f.1.comp (dlm θ), fun _ => f.2 _⟩
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (ContinuousMap.ext fun t => ?_)
    change f.1 (dlm (𝟙 Δ) t) = f.1 t
    rw [dlm_id]; rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (ContinuousMap.ext fun t => ?_)
    change f.1 (dlm (θ ≫ θ') t) = f.1 (dlm θ (dlm θ' t))
    rw [dlm_comp]; rfl

/-- The outer operators of `comBis`. -/
def comBisColMap (b : B.Ob) {n n' : ℕ} (θ : SimplexCategory.mk n' ⟶ SimplexCategory.mk n) :
    comBisCol Φ b n ⟶ comBisCol Φ b n' where
  app Δ := TypeCat.ofHom fun f => ⟨⟨fun t => wIn θ (f.1 t), continuous_wIn θ f.1.continuous⟩, fun _ => f.2 _⟩
  naturality _ _ _ := rfl

/-- **The bisimplicial singular comma nerve.** -/
def comBis (b : B.Ob) : BisimpSet where
  obj P := comBisCol Φ b P.unop.len
  map φ := comBisColMap Φ b φ.unop
  map_id P := NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun f =>
    Subtype.ext (ContinuousMap.ext fun t => wIn_id _))
  map_comp {P Q R} φ φ' := NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun f =>
    Subtype.ext (ContinuousMap.ext fun t => wIn_comp φ.unop φ'.unop _))

/-- **The diagonal of the bisimplicial comma nerve is the singular comma nerve.** -/
def diagComBisIso (b : B.Ob) : diagSSet (comBis Φ b) ≅ comCol Φ b :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun _ => rfl

/-! ### The identity case -/

/-- The constant family. -/
def cstFam (Δ : SimplexCategoryᵒᵖ) (b : B.Ob) : Fam B Δ := ⟨ContinuousMap.const _ b⟩

/-- The inverse: a point from a string of families under `b`. -/
def comPtOf {i n : ℕ} (b : B.Ob) (c : ComposableArrows (Fam B (op ⦋i⦌)) n) (v : cstFam (op ⦋i⦌) b ⟶ c.obj 0) :
    {f : C(Tk (op ⦋i⦌), WPt (ContArrowFunctor.id B) 0 n) // ∀ t, ((f t).σ.obj 0 : B.Ob) = b} :=
  ⟨⟨fun t => ⟨B.constString b 0, ofStrFun c t, v.1 t, (v.2 t).1, (v.2 t).2⟩,
    continuous_wpt continuous_const (continuous_ofStrFun c) v.1.continuous⟩, fun _ => rfl⟩

/-- The `A`-string part of a family of points. -/
def tauOf {Δ : SimplexCategoryᵒᵖ} {n : ℕ} (f : C(Tk Δ, WPt Φ 0 n)) : C(Tk Δ, A.Level n) :=
  ⟨fun t => (f t).τ, (continuous_wτ _ _).comp f.continuous⟩

/-- The `u`-family of a point under `b`. -/
def comU {i n : ℕ} (b : B.Ob)
    (f : {f : C(Tk (op ⦋i⦌), WPt (ContArrowFunctor.id B) 0 n) // ∀ t, ((f t).σ.obj 0 : B.Ob) = b}) :
    cstFam (op ⦋i⦌) b ⟶ (toStr (tauOf (ContArrowFunctor.id B) f.1)).obj 0 :=
  ⟨⟨fun t => (f.1 t).u, (continuous_wu _ _).comp f.1.continuous⟩, fun t => ⟨(f.1 t).hs.trans (f.2 t), (f.1 t).ht⟩⟩

theorem sigma0_eq {n : ℕ} {w : WPt (ContArrowFunctor.id B) 0 n} {b : B.Ob} (h : (w.σ.obj 0 : B.Ob) = b) :
    w.σ = B.constString b 0 := by
  rw [← h]; exact ComposableArrows.ext₀ rfl

theorem comPt_roundtrip {i n : ℕ} (b : B.Ob)
    (f : {f : C(Tk (op ⦋i⦌), WPt (ContArrowFunctor.id B) 0 n) // ∀ t, ((f t).σ.obj 0 : B.Ob) = b}) :
    comPtOf b (toStr (tauOf (ContArrowFunctor.id B) f.1)) (comU b f) = f :=
  Subtype.ext (ContinuousMap.ext fun t => WPt.ext (sigma0_eq (f.2 t)).symm rfl rfl)

/-- **At a fixed singular degree, the comma nerve of the identity is a discrete bar with an initial object.** -/
def comRowIso (b : B.Ob) (i : ℕ) :
    HZ.ConeBar.rowSSet (comBis (ContArrowFunctor.id B) b) i ≅
      barD (coef (𝟭 (Fam B (op ⦋i⦌))) (cstFam (op ⦋i⦌) b)) where
  hom :=
    { app P := TypeCat.ofHom fun f =>
        (⟨toStr (tauOf (ContArrowFunctor.id B) f.1), comU b f⟩ :
          Σ τ : ComposableArrows (Fam B (op ⦋i⦌)) P.unop.len, (cstFam (op ⦋i⦌) b ⟶ τ.obj 0))
      naturality _ _ _ := rfl }
  inv :=
    { app P := TypeCat.ofHom fun (x : Σ τ : ComposableArrows (Fam B (op ⦋i⦌)) P.unop.len,
          (cstFam (op ⦋i⦌) b ⟶ τ.obj 0)) => comPtOf b x.1 x.2
      naturality _ _ _ := rfl }
  hom_inv_id := NatTrans.ext (funext fun _ => ConcreteCategory.hom_ext _ _ fun f => comPt_roundtrip b f)
  inv_hom_id := rfl

/-- The map to the point. -/
def comBisToPt (b : B.Ob) : comBis Φ b ⟶ (Functor.const SimplexCategoryᵒᵖ).obj Δ[0] where
  app P := toPt _
  naturality _ _ _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _

theorem isIso_toPt_of_subsingleton (X : SSet.{0}) (h : ∀ m, Subsingleton (X.obj m)) (h' : ∀ m, Nonempty (X.obj m)) :
    IsIso (toPt X) := by
  refine @NatIso.isIso_of_isIso_app _ _ _ _ _ _ _ fun m => ?_
  rw [isIso_iff_bijective]
  refine ⟨fun x y _ => (h m).elim _ _, fun y => ⟨(h' m).some, ?_⟩⟩
  exact (stdSimplex_zero_subsingleton m).elim _ _

instance (i : ℕ) : IsIso (toPt (HZ.ConeBar.rowSSet ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})) i)) :=
  isIso_toPt_of_subsingleton _ (fun _ => stdSimplex_zero_subsingleton _)
    (fun _ => ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.const _ 0))⟩)

theorem weak_rowMap_comBisToPt (b : B.Ob) (i : ℕ) :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (HZ.ConeBar.rowMap (comBisToPt (ContArrowFunctor.id B) b) i) := by
  have e : HZ.ConeBar.rowMap (comBisToPt (ContArrowFunctor.id B) b) i =
      (comRowIso b i).hom ≫ (toPt _ ≫ inv (toPt (HZ.ConeBar.rowSSet
        ((Functor.const SimplexCategoryᵒᵖ).obj Δ[0]) i))) := by
    rw [← Category.assoc]
    exact (IsIso.eq_comp_inv _).2 (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)
  rw [e]
  refine (StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _).comp ((wcontr_barD_coef_id _).comp ?_)
  exact StableAdams.GammaSpaceHomotopyTheory.SSetW.isWeakEquivalence_of_isIso _

/-- **The singular comma nerve of the identity is acyclic.** -/
theorem acyclic_comCol_id (b : B.Ob) : Acyclic (comCol (ContArrowFunctor.id B) b) := by
  have hd : QuasiIso (SSet.chainComplexMap (diagSSetMap (comBisToPt (ContArrowFunctor.id B) b)) Zc) :=
    HZ.ConeBar.quasiIso_diagSSetMap_rows _ fun i =>
      StableAdams.ArithmeticFractureSquare.SimplicialModel.quasiIso_chainComplexMap_of_weakEquivalence _
        (weak_rowMap_comBisToPt b i) ℤ
  have e : toPt (comCol (ContArrowFunctor.id B) b) = (diagComBisIso (ContArrowFunctor.id B) b).inv ≫
      diagSSetMap (comBisToPt (ContArrowFunctor.id B) b) ≫
        toPt (diagSSet ((Functor.const SimplexCategoryᵒᵖ).obj Δ[0])) :=
    SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
  unfold Acyclic
  rw [e, cmap_comp, cmap_comp]
  have : IsIso (toPt (diagSSet ((Functor.const SimplexCategoryᵒᵖ).obj (Δ[0] : SSet.{0})))) :=
    isIso_toPt_of_subsingleton _ (fun _ => stdSimplex_zero_subsingleton _)
      (fun _ => ⟨SSet.stdSimplex.objEquiv.symm (SimplexCategory.Hom.mk (OrderHom.const _ 0))⟩)
  infer_instance

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
