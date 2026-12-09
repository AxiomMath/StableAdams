module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Components
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.NerveMarking
public import Mathlib.Tactic.Lemma
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Invertibility in `π₀` of degree-`0` letters and words

The `π₀`-invertibility hypothesis of Dwyer–Kan, *Simplicial localizations*, Proposition 10.4, and
criteria for the invertibility in `π₀` of letters and words of a rigidification `𝔖 K`:

* `ImPi0Inv U`: every degree-`0` marked arrow of a simplicial category is invertible in `π₀`;
* `lt_eq_ec_map`: the class of a degree-`0` letter on `σ` is the class of an edge `θ^* σ`;
* `lt_isIso_of_edges`, `rz_isIso_of_edges`: for a family of simplices of `K` closed under the
  simplicial operators and whose edges have invertible classes, every degree-`0` letter on a
  simplex of the family, and every realized word of degree `0` whose beads lie in the family, is
  invertible in `π₀`.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0
  StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
 StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair

/-- **`im(π₀ V → π₀ B)` consists of isomorphisms**, for the degreewise marking `U` (`U_q = V_q`). -/
def ImPi0Inv {C : Type u} [Category.{u} C] [SimplicialCategory C] (U : DegMarking C) : Prop :=
  ∀ (x y : C) (f : toDeg 0 x ⟶ toDeg 0 y), U.U 0 f →
    IsIso (mk0 (show (EnrichedCategory.Hom (V := SSet.{u}) x y) _⦋0⦌ from f) :
      (toPi0 x : Pi0 C) ⟶ toPi0 y)

/-! ### Letters of degree `0` and edges -/

section Letters

variable {K : SSet.{u}}

/-- **The class of a degree-`0` letter on `σ` is the class of an edge `θ^* σ`.** -/
lemma lt_eq_ec_map {n : ℕ} (σ : K _⦋n⦌) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌)) {x y : Q K 0}
    (h : vtx K σ a = x ∧ vtx K σ b = y) :
    ∃ (θ : ⦋1⦌ ⟶ ⦋n⦌) (hx : vtx K (K.map θ.op σ) tt0 = x) (hy : vtx K (K.map θ.op σ) tt1 = y),
      lt (⟨⟨n, σ, a, b, p⟩, h⟩ : x ⟶ y) = ec (K.map θ.op σ) hx hy := by
  have hab' : a.as ≤ b.as := SimplicialThickening.Path.le (nerveEquiv (C := (a ⟶ b)) p)
  have hab : a.as.down ≤ b.as.down := hab'
  let θ := thAB a.as.down b.as.down hab
  have h0 := tf_thAB_0 a b hab
  have h1 := tf_thAB_1 a b hab
  refine ⟨θ, (vtx_map θ σ tt0).trans ((congrArg (vtx K σ) h0).trans h.1),
    (vtx_map θ σ tt1).trans ((congrArg (vtx K σ) h1).trans h.2), ?_⟩
  refine Eq.trans ?_ (lt_reidx θ σ tt0 tt1 q01 _ ⟨(congrArg (vtx K σ) h0).trans h.1,
    (congrArg (vtx K σ) h1).trans h.2⟩).symm
  obtain ⟨rfl, rfl⟩ := h
  refine eq_of_heq ?_
  refine HEq.trans (b := (pi0Map (iota σ)).map (mk0 p)) (by rfl) ?_
  have := functor_map_heq (pi0Map (iota σ)) (congrArg toPi0 h0.symm) (congrArg toPi0 h1.symm)
    (pi0T_heq h0.symm h1.symm (mk0 p) (mk0 (((tf θ).map tt0 tt1).app _ q01)))
  refine this.trans ?_
  rfl

/-- **A degree-`0` letter on a simplex is invertible in `π₀` as soon as all edges of the simplex
in a simplicially closed family are.** -/
lemma lt_isIso_of_edges (P : ∀ n : ℕ, K _⦋n⦌ → Prop)
    (hP : ∀ {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌), P n σ → P m (K.map θ.op σ))
    (hE : ∀ (e : K _⦋1⦌), P 1 e → ∀ {x y : Q K 0} (hx : vtx K e tt0 = x) (hy : vtx K e tt1 = y),
      IsIso (ec e hx hy))
    {n : ℕ} (σ : K _⦋n⦌) (hσ : P n σ) (a b : T.{u} n)
    (p : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj (op ⦋0⦌)) {x y : Q K 0}
    (h : vtx K σ a = x ∧ vtx K σ b = y) :
    IsIso (lt (⟨⟨n, σ, a, b, p⟩, h⟩ : x ⟶ y)) := by
  obtain ⟨θ, hx, hy, e⟩ := lt_eq_ec_map σ a b p h
  rw [e]
  exact hE _ (hP θ σ hσ) hx hy

/-- **A realized word of degree `0` all of whose beads satisfy a simplicially closed property with
invertible edges is invertible in `π₀`.** -/
theorem rz_isIso_of_edges (P : ∀ n : ℕ, K _⦋n⦌ → Prop)
    (hP : ∀ {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (σ : K _⦋n⦌), P n σ → P m (K.map θ.op σ))
    (hE : ∀ (e : K _⦋1⦌), P 1 e → ∀ {x y : Q K 0} (hx : vtx K e tt0 = x) (hy : vtx K e tt1 = y),
      IsIso (ec e hx hy)) :
    ∀ (l : List (NB K 0)) (x y : K _⦋0⦌) (hc : Chn x y l), (∀ b ∈ l, P (b.m + 1) b.τ) →
      IsIso (mk0 (show (EnrichedCategory.Hom (V := SSet.{u}) (⟨x⟩ : Rig K) ⟨y⟩) _⦋0⦌ from
        rz l x y hc) : (toPi0 (⟨x⟩ : Rig K)) ⟶ toPi0 ⟨y⟩) := by
  intro l
  induction l with
  | nil =>
    intro x y hc _
    subst hc
    change IsIso (𝟙 (toPi0 (⟨x⟩ : Rig K)))
    infer_instance
  | cons b l ih =>
    intro x y hc hl
    have h1 := lt_isIso_of_edges P hP hE b.τ (hl b List.mem_cons_self) (tO _ 0)
      (tO _ (Fin.last _)) (ofFl b.F) (x := x) (y := b.tgt) ⟨hc.1, rfl⟩
    have h2 := ih b.tgt y hc.2 (fun b' hb' => hl b' (List.mem_cons_of_mem _ hb'))
    change IsIso (lt _ ≫ mk0 _)
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ h1 h2

end Letters

/-! ### The edges of `N W` -/

section KW

variable {X : Cat.{u, u}} {W : MorphismProperty X} [W.IsMultiplicative]

/-- `N W` lands in the marked `1`-simplices. -/
lemma iW_mem_markN (z : (nerve (WC X W)) _⦋1⦌) :
    (iW X W).app _ z ∈ MarkedCoreRestriction.markN.{u, u} (A := (X : Type u)) W :=
  (z.map' 0 1).2

end KW

end StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap
