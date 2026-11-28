module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Acyclic
public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Projections
import StableAdams.AlgebraicTopology.BarConstruction.Shapiro.FiniteCovering
import StableAdams.AlgebraicTopology.EilenbergMacLane.GroupCompletion.PositiveConeNerve
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The columns of the two-sided construction: the projection to the `B`-strings

Assume the object space of `B` is discrete. A family of strings over the connected simplex `Δ^j` then has a constant
last object `b`. Fix the outer degree `p`.

* **`comCol Φ b`**: the singular comma nerve of `b ↓ Φ`, `j ↦ {f : Δ^j → WPt Φ 0 j | σ ≡ b}` (strings
  `a₀ → ⋯ → a_j` in `A` with `u : b → Φ a₀`, in continuous families);
* `lbCol B p b`: singular simplices of the space of `p`-strings of `B` ending at `b`;
* **`colIso Φ p`**: `twoSided Φ` at outer level `p` is `∐_b lbCol B p b × comCol Φ b`; **`sBColIso B p`**:
  `sB B` at `p` is `∐_b lbCol B p b`; **`colMap_wY_eq`**: the column of `wY` is the disjoint union of the
  projections;
* **`quasiIso_diag_wY`**: if every comma nerve `comCol Φ b` is integrally acyclic, then
  `diag (wY Φ) : diag (twoSided Φ) → sgn B` is an integral quasi-isomorphism (column theorem).
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA MonoidalCategory
  CartesianMonoidalCategory

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

variable {A B : ContArrowCat.{0}} (Φ : ContArrowFunctor A B)

/-- The base vertex of a simplex. -/
def tk0 (Δ : SimplexCategoryᵒᵖ) : Tk Δ := stdSimplex.vertex 0

theorem const_of_discrete [DiscreteTopology B.Ob] {Δ : SimplexCategoryᵒᵖ} {X : Type} [TopologicalSpace X]
    {g : X → B.Ob} (hg : Continuous g) (f : C(Tk Δ, X)) (t : Tk Δ) : g (f t) = g (f (tk0 Δ)) :=
  PreconnectedSpace.constant inferInstance (hg.comp f.continuous)

/-! ### The singular comma nerve -/

/-- **The singular comma nerve** of `b ↓ Φ`. -/
def comCol (b : B.Ob) : SSet.{0} where
  obj Δ := {f : C(Tk Δ, WPt Φ 0 Δ.unop.len) // ∀ t, ((f t).σ.obj 0 : B.Ob) = b}
  map θ := TypeCat.ofHom fun f => ⟨(twoSidedCol Φ 0).map θ f.1, fun _ => f.2 _⟩
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (col_ext 0 fun t => ?_)
    change wIn (𝟙 _) (f.1 (dlm (𝟙 Δ) t)) = f.1 t
    rw [dlm_id, wIn_id]; rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun f => Subtype.ext (col_ext 0 fun t => ?_)
    change wIn (θ'.unop ≫ θ.unop) (f.1 (dlm (θ ≫ θ') t)) = wIn θ'.unop (wIn θ.unop (f.1 (dlm θ (dlm θ' t))))
    rw [dlm_comp, wIn_comp]; rfl

/-- Strings of `B` ending at `b`. -/
abbrev LbSp (p : ℕ) (b : B.Ob) : Type := {σ : B.Level p // (σ.obj (Fin.last p) : B.Ob) = b}


variable (B) in
/-- Singular simplices of the strings ending at `b`. -/
def lbCol (p : ℕ) (b : B.Ob) : SSet.{0} where
  obj Δ := C(Tk Δ, LbSp (B := B) p b)
  map θ := TypeCat.ofHom fun (f : C(Tk _, LbSp p b)) => (f.comp (dlm θ) : C(Tk _, LbSp p b))
  map_id Δ := by
    refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk Δ, LbSp p b)) => ContinuousMap.ext fun t => ?_
    change f (dlm (𝟙 Δ) t) = f t
    rw [dlm_id]; rfl
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk _, LbSp p b)) => ContinuousMap.ext fun t => ?_
    change f (dlm (θ ≫ θ') t) = f (dlm θ (dlm θ' t))
    rw [dlm_comp]; rfl

/-! ### The decomposition of a column -/

section Decomp

variable [DiscreteTopology B.Ob]

/-- The last object of a family of two-sided points. -/
def lastOb {p : ℕ} {Δ : SimplexCategoryᵒᵖ} (f : C(Tk Δ, WPt Φ p Δ.unop.len)) : B.Ob :=
  ((f (tk0 Δ)).σ.obj (Fin.last p) : B.Ob)

theorem continuous_lastFun (p j : ℕ) :
    Continuous fun w : WPt Φ p j => ((w.σ.obj (Fin.last p) : B.Ob)) :=
  (ContArrowCat.continuous_obj (Fin.last p)).comp (continuous_wσ p j)

theorem lastOb_spec {p : ℕ} {Δ : SimplexCategoryᵒᵖ} (f : C(Tk Δ, WPt Φ p Δ.unop.len)) (t : Tk Δ) :
    ((f t).σ.obj (Fin.last p) : B.Ob) = lastOb Φ f :=
  const_of_discrete (continuous_lastFun Φ p _) f t

/-- The decomposition of a family with last object `b`. -/
def decAux {p : ℕ} {Δ : SimplexCategoryᵒᵖ} (b : B.Ob) (f : C(Tk Δ, WPt Φ p Δ.unop.len))
    (hb : ∀ t, ((f t).σ.obj (Fin.last p) : B.Ob) = b) :
    (sig (fun b => lbCol B p b ⊗ comCol Φ b)).obj Δ :=
  ⟨b, (⟨fun t => ⟨(f t).σ, hb t⟩, ((continuous_wσ _ _).comp f.continuous).subtype_mk _⟩,
    ⟨⟨fun t => ⟨B.constString b 0, (f t).τ, (f t).u, (f t).hs.trans (hb t), (f t).ht⟩,
      continuous_wpt continuous_const (show Continuous fun t => (f t).τ from (continuous_wτ _ _).comp f.continuous)
        (show Continuous fun t => (f t).u from (continuous_wu _ _).comp f.continuous)⟩, fun _ => rfl⟩)⟩

theorem decAux_congr {p : ℕ} {Δ : SimplexCategoryᵒᵖ} {b b' : B.Ob} (e : b = b') (f : C(Tk Δ, WPt Φ p Δ.unop.len))
    (hb : ∀ t, ((f t).σ.obj (Fin.last p) : B.Ob) = b) (hb' : ∀ t, ((f t).σ.obj (Fin.last p) : B.Ob) = b') :
    decAux Φ b f hb = decAux Φ b' f hb' := by
  subst e; rfl

/-- The recombination. -/
def recPt {p : ℕ} {Δ : SimplexCategoryᵒᵖ} (b : B.Ob) (g : C(Tk Δ, LbSp (B := B) p b))
    (k : {f : C(Tk Δ, WPt Φ 0 Δ.unop.len) // ∀ t, ((f t).σ.obj 0 : B.Ob) = b}) : C(Tk Δ, WPt Φ p Δ.unop.len) :=
  ⟨fun t => ⟨(g t).1, (k.1 t).τ, (k.1 t).u, (k.1 t).hs.trans ((k.2 t).trans (g t).2.symm), (k.1 t).ht⟩,
    continuous_wpt (show Continuous fun t => (g t).1 from continuous_subtype_val.comp g.continuous)
      (show Continuous fun t => (k.1 t).τ from (continuous_wτ _ _).comp k.1.continuous)
      (show Continuous fun t => (k.1 t).u from (continuous_wu _ _).comp k.1.continuous)⟩

/-- The recombination. -/
def recAux {p : ℕ} {Δ : SimplexCategoryᵒᵖ} (x : (sig (fun b => lbCol B p b ⊗ comCol Φ b)).obj Δ) :
    C(Tk Δ, WPt Φ p Δ.unop.len) :=
  recPt Φ x.1 (show C(Tk Δ, LbSp (B := B) p x.1) from x.2.1) x.2.2

theorem decAux_recAux {p : ℕ} {Δ : SimplexCategoryᵒᵖ} (x : (sig (fun b => lbCol B p b ⊗ comCol Φ b)).obj Δ) :
    decAux Φ (lastOb Φ (recAux Φ x)) (recAux Φ x) (lastOb_spec Φ (recAux Φ x)) = x := by
  obtain ⟨b, g, k⟩ := x
  let g' : C(Tk Δ, LbSp (B := B) p b) := g
  refine (decAux_congr Φ (g' (tk0 Δ)).2 _ _ (fun t => (g' t).2)).trans ?_
  refine Sigma.ext rfl (heq_of_eq (Prod.ext ?_ ?_))
  · exact ContinuousMap.ext fun t => rfl
  · refine Subtype.ext (ContinuousMap.ext fun t => ?_)
    refine WPt.ext ?_ rfl rfl
    have h1 := k.2 t
    have h0 : (k.1 t).σ = B.constString ((k.1 t).σ.obj 0 : B.Ob) 0 := ComposableArrows.ext₀ rfl
    change B.constString b 0 = (k.1 t).σ
    rw [h0, h1]

/-- **A column of the two-sided construction is a disjoint union of products.** -/
def colIso (p : ℕ) : twoSidedCol Φ p ≅ sig (fun b => lbCol B p b ⊗ comCol Φ b) where
  hom :=
    { app Δ := TypeCat.ofHom fun (f : C(Tk Δ, WPt Φ p Δ.unop.len)) => decAux Φ (lastOb Φ f) f (lastOb_spec Φ f)
      naturality Δ Δ' θ := by
        refine ConcreteCategory.hom_ext _ _ fun (f : C(Tk Δ, WPt Φ p Δ.unop.len)) => ?_
        exact decAux_congr Φ (lastOb_spec Φ f (dlm θ (tk0 Δ'))) _ _ _ }
  inv :=
    { app Δ := TypeCat.ofHom fun x => (recAux Φ x : C(Tk Δ, WPt Φ p Δ.unop.len))
      naturality _ _ _ := ConcreteCategory.hom_ext _ _ fun _ => col_ext p fun _ => rfl }
  hom_inv_id := NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun _ => col_ext p fun _ => rfl)
  inv_hom_id := NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => decAux_recAux Φ x)

/-- The decomposition of the strings of `B` by their last object. -/
def lbDec {p : ℕ} {Δ : SimplexCategoryᵒᵖ} (b : B.Ob) (g : C(Tk Δ, B.Level p))
    (hb : ∀ t, ((g t).obj (Fin.last p) : B.Ob) = b) : (sig (fun b => lbCol B p b)).obj Δ :=
  ⟨b, ⟨fun t => ⟨g t, hb t⟩, g.continuous.subtype_mk _⟩⟩

theorem lbDec_congr {p : ℕ} {Δ : SimplexCategoryᵒᵖ} {b b' : B.Ob} (e : b = b') (g : C(Tk Δ, B.Level p))
    (hb : ∀ t, ((g t).obj (Fin.last p) : B.Ob) = b) (hb' : ∀ t, ((g t).obj (Fin.last p) : B.Ob) = b') :
    lbDec b g hb = lbDec b' g hb' := by
  subst e; rfl

theorem lastFun_cont (p : ℕ) : Continuous fun σ : B.Level p => ((σ.obj (Fin.last p) : B.Ob)) :=
  ContArrowCat.continuous_obj (Fin.last p)

variable (B) in
/-- **The strings of `B` are the disjoint union of the strings ending at each object.** -/
def sBColIso (p : ℕ) : sBCol B p ≅ sig (fun b => lbCol B p b) where
  hom :=
    { app Δ := TypeCat.ofHom fun (g : C(Tk Δ, B.Level p)) =>
        lbDec ((g (tk0 Δ)).obj (Fin.last p) : B.Ob) g (fun t => const_of_discrete (lastFun_cont p) g t)
      naturality Δ Δ' θ := by
        refine ConcreteCategory.hom_ext _ _ fun (g : C(Tk Δ, B.Level p)) => ?_
        exact lbDec_congr (const_of_discrete (lastFun_cont p) g (dlm θ (tk0 Δ'))) _ _ _ }
  inv :=
    { app Δ := TypeCat.ofHom fun (x : Σ b : B.Ob, C(Tk Δ, LbSp (B := B) p b)) =>
        (⟨fun t => (x.2 t).1, continuous_subtype_val.comp x.2.continuous⟩ : C(Tk Δ, B.Level p))
      naturality _ _ _ := rfl }
  hom_inv_id := NatTrans.ext (funext fun Δ =>
    ConcreteCategory.hom_ext _ _ fun (g : C(Tk Δ, B.Level p)) => ContinuousMap.ext fun _ => rfl)
  inv_hom_id := NatTrans.ext (funext fun Δ => ConcreteCategory.hom_ext _ _ fun x => by
    obtain ⟨b, g⟩ := x
    let g' : C(Tk Δ, LbSp (B := B) p b) := g
    exact (lbDec_congr (g' (tk0 Δ)).2 _ _ (fun t => (g' t).2)).trans rfl)

theorem colMap_wY_eq (p : ℕ) :
    (wY Φ).app (op ⦋p⦌) = (colIso Φ p).hom ≫ sigMap (fun b => fst _ _) ≫ (sBColIso B p).inv := rfl

/-- **The diagonal of the projection to the `B`-strings is an integral quasi-isomorphism** when every singular
comma nerve is acyclic. -/
theorem quasiIso_diag_wY (hK : ∀ b : B.Ob, Acyclic (comCol Φ b)) :
    QuasiIso (SSet.chainComplexMap (diagSSetMap (wY Φ)) Zc) := by
  refine HZ.ConeBar.quasiIso_diagSSetMap_cols _ fun p => ?_
  have h : QuasiIso (SSet.chainComplexMap ((colIso Φ p).hom ≫ sigMap (fun b => fst (lbCol B p b) (comCol Φ b)) ≫
      (sBColIso B p).inv) Zc) := by
    rw [cmap_comp, cmap_comp]
    have : QuasiIso (SSet.chainComplexMap (sigMap (fun b => fst (lbCol B p b) (comCol Φ b))) Zc) :=
      quasiIso_sigMap _ fun b => quasiIso_fst_of_acyclic _ _ (hK b)
    infer_instance
  rw [colMap_wY_eq]
  exact h

end Decomp

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
