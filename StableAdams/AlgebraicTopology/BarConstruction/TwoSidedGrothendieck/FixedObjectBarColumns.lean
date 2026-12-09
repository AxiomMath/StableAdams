module

public import StableAdams.AlgebraicTopology.BarConstruction.TwoSidedGrothendieck.FixedObjectSimplicialCategory
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.Product
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.MonoGluing
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Bar columns of fixed-object two-sided data are weakly invariant

For a fixed-object simplicial category `C` (`TwoSidedGrothendieckInvariance.FixedObj.SCat`) and `O`-indexed simplicial sets
`A, B`, the column `Col C n A B`, `k ↦ ∐_{σ : z₀ → ⋯ → z_n in C_k} (A z_n)_k × (B z₀)_k`, and its
maps induced by an identity-on-objects simplicial functor and coefficient maps.

* `SigmaSS`, `sigmaMapSS`: explicit coproducts of simplicial sets and their maps;
  `weak_sigmaMapSS`: coproducts of weak maps are weak (`SimplicialModelFunctionComplex.isWeakEquivalence_sigmaMap`);
* `colMap_weak`: if the functor is weak on every hom simplicial set and the coefficient maps are
  weak, the column map is weak. By induction on `n`: `Col 0 A B ≅ ∐_z A z × B z`, and
  `Col (n+1) A B ≅ Col n A B⁺` with `B⁺ z = ∐_{z₀} B z₀ × C(z₀, z)` (absorbing the first arrow);
  finite products of weak maps are weak (`SSetW.isWeakEquivalence_tensorHom`).
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory

universe w

namespace StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj

/-! ### Explicit coproducts -/

section Sigma

variable {ι : Type w}

/-- The explicit coproduct `k ↦ Σ i, (X i)_k`. -/
def SigmaSS (X : ι → SSet.{w}) : SSet.{w} where
  obj k := Σ i, (X i).obj k
  map θ := TypeCat.ofHom fun e => ⟨e.1, (X e.1).map θ e.2⟩
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_id_apply (X e.1) _ e.2))
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    exact Sigma.ext rfl (heq_of_eq (Functor.map_comp_apply (X e.1) θ θ' e.2))

/-- The coprojection. -/
def sigmaι (X : ι → SSet.{w}) (i : ι) : X i ⟶ SigmaSS X where
  app k := TypeCat.ofHom fun x => ⟨i, x⟩
  naturality _ _ _ := rfl

/-- The coproduct cocone. -/
def sigmaCoconeSS (X : ι → SSet.{w}) : Cocone (Discrete.functor X) where
  pt := SigmaSS X
  ι := Discrete.natTrans fun i => sigmaι X i.as

/-- The explicit coproduct is a coproduct. -/
def sigmaCoconeSS_isColimit (X : ι → SSet.{w}) : IsColimit (sigmaCoconeSS X) :=
  evaluationJointlyReflectsColimits _ fun k =>
    { desc := fun s => TypeCat.ofHom fun e => s.ι.app ⟨e.1⟩ e.2
      fac := fun s j => by
        obtain ⟨j⟩ := j
        exact ConcreteCategory.hom_ext _ _ fun x => rfl
      uniq := fun s m hm => by
        refine ConcreteCategory.hom_ext _ _ fun e => ?_
        obtain ⟨i, x⟩ := e
        exact ConcreteCategory.congr_hom (hm ⟨i⟩) x }

/-- The induced map of explicit coproducts. -/
def sigmaMapSS {X Y : ι → SSet.{w}} (f : ∀ i, X i ⟶ Y i) : SigmaSS X ⟶ SigmaSS Y where
  app k := TypeCat.ofHom fun e => ⟨e.1, (f e.1).app k e.2⟩
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    change (⟨e.1, (f e.1).app k' ((X e.1).map θ e.2)⟩ : Σ i, (Y i).obj k') =
      ⟨e.1, (Y e.1).map θ ((f e.1).app k e.2)⟩
    exact Sigma.ext rfl (heq_of_eq (ConcreteCategory.congr_hom ((f e.1).naturality θ) e.2))

/-- A map conjugate by isomorphisms to a weak map is weak. -/
lemma weak_of_conj {A B A' B' : SSet.{w}} {f : A ⟶ B} {g : A' ⟶ B'} (eA : A ≅ A') (eB : B ≅ B')
    (h : f ≫ eB.hom = eA.hom ≫ g) (hg : SSetW.IsWeakEquivalence g) :
    SSetW.IsWeakEquivalence f := by
  have : SSetW.IsWeakEquivalence (f ≫ eB.hom) := by
    rw [h]; exact (SSetW.isWeakEquivalence_of_isIso eA.hom).comp hg
  exact SSetW.IsWeakEquivalence.of_comp_left (SSetW.isWeakEquivalence_of_isIso eB.hom) this

/-- **Coproducts of weak maps are weak.** -/
theorem weak_sigmaMapSS {X Y : ι → SSet.{w}} (f : ∀ i, X i ⟶ Y i)
    (hf : ∀ i, SSetW.IsWeakEquivalence (f i)) : SSetW.IsWeakEquivalence (sigmaMapSS f) := by
  let eX := colimit.isoColimitCocone ⟨_, sigmaCoconeSS_isColimit X⟩
  let eY := colimit.isoColimitCocone ⟨_, sigmaCoconeSS_isColimit Y⟩
  refine weak_of_conj eX.symm eY.symm ?_ (SimplicialModelFunctionComplex.isWeakEquivalence_sigmaMap f hf)
  refine (sigmaCoconeSS_isColimit X).hom_ext fun j => ?_
  obtain ⟨j⟩ := j
  have h1 : (sigmaCoconeSS X).ι.app ⟨j⟩ ≫ eX.inv = Sigma.ι X j :=
    colimit.isoColimitCocone_ι_inv ⟨_, sigmaCoconeSS_isColimit X⟩ ⟨j⟩
  have h2 : (sigmaCoconeSS Y).ι.app ⟨j⟩ ≫ eY.inv = Sigma.ι Y j :=
    colimit.isoColimitCocone_ι_inv ⟨_, sigmaCoconeSS_isColimit Y⟩ ⟨j⟩
  change _ ≫ _ ≫ eY.inv = (_ ≫ eX.inv) ≫ _
  rw [h1, Sigma.ι_map, ← h2]
  rfl

end Sigma

/-! ### Columns -/

variable {O : Type w} {C D : SCat O}

lemma colElt_ext {k : SimplexCategoryᵒᵖ} {n : ℕ} {A B : O → SSet.{w}}
    {σ σ' : ComposableArrows (Lev C k) n} {a : (A (σ.obj (Fin.last n))).obj k}
    {a' : (A (σ'.obj (Fin.last n))).obj k} {b : (B (σ.obj 0)).obj k} {b' : (B (σ'.obj 0)).obj k}
    (h : σ = σ') (ha : a ≍ a') (hb : b ≍ b') :
    (⟨σ, a, b⟩ : Σ σ : ComposableArrows (Lev C k) n,
      (A (σ.obj (Fin.last n))).obj k × (B (σ.obj 0)).obj k) = ⟨σ', a', b'⟩ := by
  subst h; rw [eq_of_heq ha, eq_of_heq hb]

/-- The column `k ↦ ∐_{σ : z₀ → ⋯ → z_n in C_k} (A z_n)_k × (B z₀)_k`. -/
def Col (C : SCat O) (n : ℕ) (A B : O → SSet.{w}) : SSet.{w} where
  obj k := Σ σ : ComposableArrows (Lev C k) n,
    (A (σ.obj (Fin.last n))).obj k × (B (σ.obj 0)).obj k
  map {k k'} θ := TypeCat.ofHom fun e =>
    (⟨e.1 ⋙ trF C θ, (A (e.1.obj (Fin.last n))).map θ e.2.1, (B (e.1.obj 0)).map θ e.2.2⟩ :
      Σ σ : ComposableArrows (Lev C k') n, (A (σ.obj (Fin.last n))).obj k' × (B (σ.obj 0)).obj k')
  map_id k := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    obtain ⟨σ, a, b⟩ := e
    have h : σ ⋙ trF C (𝟙 k) = σ := by rw [trF_id]; rfl
    exact colElt_ext h (heq_of_eq (Functor.map_id_apply _ _ _))
      (heq_of_eq (Functor.map_id_apply _ _ _))
  map_comp θ θ' := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    obtain ⟨σ, a, b⟩ := e
    have h : σ ⋙ trF C (θ ≫ θ') = (σ ⋙ trF C θ) ⋙ trF C θ' := by rw [trF_comp]; rfl
    exact colElt_ext h (heq_of_eq (Functor.map_comp_apply _ _ _ _))
      (heq_of_eq (Functor.map_comp_apply _ _ _ _))

/-- The column map induced by `f` and coefficient maps `fA, fB`. -/
def colMap (f : SFun C D) (n : ℕ) {A B A' B' : O → SSet.{w}} (fA : ∀ z, A z ⟶ A' z)
    (fB : ∀ z, B z ⟶ B' z) : Col C n A B ⟶ Col D n A' B' where
  app k := TypeCat.ofHom fun e =>
    (⟨e.1 ⋙ levFun f k, (fA (e.1.obj (Fin.last n))).app k e.2.1, (fB (e.1.obj 0)).app k e.2.2⟩ :
      Σ σ : ComposableArrows (Lev D k) n, (A' (σ.obj (Fin.last n))).obj k × (B' (σ.obj 0)).obj k)
  naturality k k' θ := by
    refine ConcreteCategory.hom_ext _ _ fun e => ?_
    obtain ⟨σ, a, b⟩ := e
    have h : (σ ⋙ trF C θ) ⋙ levFun f k' = (σ ⋙ levFun f k) ⋙ trF D θ := by
      rw [Functor.assoc, Functor.assoc, levFun_tr]
    exact colElt_ext h (heq_of_eq (ConcreteCategory.congr_hom ((fA _).naturality θ) _))
      (heq_of_eq (ConcreteCategory.congr_hom ((fB _).naturality θ) _))

/-! ### Degree zero -/

/-- `Col 0 A B → ∐_z A z × B z`. -/
def col0 (A B : O → SSet.{w}) : Col C 0 A B ⟶ SigmaSS (fun z => A z ⊗ B z) where
  app k := TypeCat.ofHom fun e => ⟨e.1.obj 0, (e.2.1, e.2.2)⟩
  naturality _ _ _ := rfl

instance col0_isIso (A B : O → SSet.{w}) : IsIso (col0 (C := C) A B) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun k => ?_
  refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2 ⟨fun e =>
    (⟨ComposableArrows.mk₀ (C := Lev C k) e.1, e.2.1, e.2.2⟩ : (Col C 0 A B).obj k), ?_, ?_⟩)
  · rintro ⟨σ, a, b⟩
    exact colElt_ext (ComposableArrows.ext₀ rfl) HEq.rfl HEq.rfl
  · rintro ⟨z, a, b⟩
    rfl

/-! ### Absorbing the first arrow -/

/-- `B⁺ z = ∐_{z₀} B z₀ × C(z₀, z)`. -/
def Bplus (C : SCat O) (B : O → SSet.{w}) (z : O) : SSet.{w} :=
  SigmaSS (fun z₀ : O => B z₀ ⊗ C.Hom z₀ z)

/-- `Col (n+1) A B → Col n A B⁺`, `σ ↦ (δ₀ σ, (σ₀, b, σ₀ → σ₁))`. -/
def colSucc (n : ℕ) (A B : O → SSet.{w}) : Col C (n + 1) A B ⟶ Col C n A (Bplus C B) where
  app k := TypeCat.ofHom fun e =>
    (⟨e.1.δ₀, e.2.1, ⟨e.1.obj 0, (e.2.2, e.1.map' 0 1)⟩⟩ :
      Σ σ : ComposableArrows (Lev C k) n,
        (A (σ.obj (Fin.last n))).obj k × (Bplus C B (σ.obj 0)).obj k)
  naturality _ _ _ := rfl

lemma precomp_δ₀_map {K : Type*} [Category K] {n : ℕ} (σ : ComposableArrows K (n + 1)) :
    σ.δ₀.precomp (σ.map' 0 1) = σ := by
  set_option backward.isDefEq.respectTransparency.types false in
  exact ComposableArrows.ext_succ rfl rfl (by simp; exact (Category.comp_id _).symm)

instance colSucc_isIso (n : ℕ) (A B : O → SSet.{w}) : IsIso (colSucc (C := C) n A B) := by
  refine (NatTrans.isIso_iff_isIso_app _).2 fun k => ?_
  refine (isIso_iff_bijective _).2 (Function.bijective_iff_has_inverse.2 ⟨fun e =>
    (⟨e.1.precomp e.2.2.2.2, e.2.1, e.2.2.2.1⟩ : (Col C (n + 1) A B).obj k), ?_, ?_⟩)
  · rintro ⟨σ, a, b⟩
    exact colElt_ext (precomp_δ₀_map σ) HEq.rfl HEq.rfl
  · rintro ⟨τ, a, z₀, b, u⟩
    rfl

/-- **Column maps are weak** when the functor is weak on every hom simplicial set and the
coefficient maps are weak. -/
theorem colMap_weak (f : SFun C D) (hU : ∀ a b, SSetW.IsWeakEquivalence (f.app a b)) (n : ℕ) :
    ∀ {A B A' B' : O → SSet.{w}} (fA : ∀ z, A z ⟶ A' z) (fB : ∀ z, B z ⟶ B' z),
      (∀ z, SSetW.IsWeakEquivalence (fA z)) → (∀ z, SSetW.IsWeakEquivalence (fB z)) →
        SSetW.IsWeakEquivalence (colMap f n fA fB) := by
  induction n with
  | zero =>
    intro A B A' B' fA fB hA hB
    refine weak_of_conj (asIso (col0 A B)) (asIso (col0 A' B'))
      (g := sigmaMapSS fun z => fA z ⊗ₘ fB z) rfl ?_
    exact weak_sigmaMapSS _ fun z => SSetW.isWeakEquivalence_tensorHom (hA z) (hB z)
  | succ n ih =>
    intro A B A' B' fA fB hA hB
    have i1 := colSucc_isIso (C := C) n A B
    have i2 := colSucc_isIso (C := D) n A' B'
    refine weak_of_conj (@asIso _ _ _ _ (colSucc (C := C) n A B) i1)
      (@asIso _ _ _ _ (colSucc (C := D) n A' B') i2)
      (g := colMap f n fA fun z => sigmaMapSS fun z₀ => fB z₀ ⊗ₘ f.app z₀ z) rfl ?_
    exact ih fA _ hA fun z =>
      weak_sigmaMapSS _ fun z₀ => SSetW.isWeakEquivalence_tensorHom (hB z₀) (hU z₀ z)

end StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.FixedObj
