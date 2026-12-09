module

public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.Components
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.StrictComparison
import Mathlib.Tactic.Lemma
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Simplices of `K_W` and the component functor of the strict adjunct

For `K_W = N C ⊔_{∐Δ[1]} ∐J`:

* `kw_cases`: every simplex of `K_W` comes from `N C` or from one of the `J`'s;
* `kw_vertex`: every vertex of `K_W` is the vertex `vN a` of an object `a` of `C`;
* `jV`, `jE`, `jT`: the vertices, edges and `2`-simplices of `J`, with their faces, and the images
  in `K_W` of `jE 0 1`, `jV 0` and `jV 1` under the attaching maps `jIn w` (`jIn_01`, `jIn_V0`,
  `jIn_V1`);
* `PhiW`: the strict adjunct `Φ = ext κ_S : 𝔖K_W ⥤ S(C, W)`, and `PiPhi = π₀ Φ` its component
  functor `π₀ 𝔖K_W ⥤ π₀ S(C, W)`.
-/

open CategoryTheory Limits Opposite Simplicial MonoidalCategory EnrichedCategory
  MorphismProperty

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison

open SSet StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.QCat StableAdams.SectionedFibrationClassification.Core StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0
  StableAdams.SectionedFibrationClassification.Binerve StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc StableAdams.GammaSpaceHomotopyTheory.FreeResolutionCoherentNerve.FreeResSC

variable {X : Cat.{u, u}} {W : MorphismProperty X}

/-! ### Simplices of `K_W` -/

lemma kw_cases {n : ℕ} (s : (KW X W) _⦋n⦌) :
    (∃ x, (kIn X W).app _ x = s) ∨ (∃ (w : WIdx X W) (y : J.{u} _⦋n⦌), (jIn w).app _ y = s) := by
  have hpo := (IsPushout.of_hasPushout (wAtt X W) (wJ X W)).map
    ((evaluation _ _).obj (op ⦋n⦌))
  simp only [evaluation_obj_map] at hpo
  rcases Types.eq_or_eq_of_isPushout hpo s with ⟨a, ha⟩ | ⟨y, hy⟩
  · exact Or.inl ⟨a, ha⟩
  · have hc := isColimitOfPreserves ((evaluation _ _).obj (op ⦋n⦌))
      (colimit.isColimit (Discrete.functor fun _ : WIdx X W => J.{u}))
    obtain ⟨⟨j⟩, z, hz⟩ := Types.jointly_surjective_of_isColimit hc y
    exact Or.inr ⟨j, z, (congrArg ((pushout.inr (wAtt X W) (wJ X W)).app _) hz).trans hy⟩

/-- The edge `i → j` of `J`. -/
def jE (i j : Fin 2) : J.{u} _⦋1⦌ :=
  ComposableArrows.mk₁ (show (Codiscrete.mk (ULift.up i) : 𝒥.{u}) ⟶ Codiscrete.mk (ULift.up j)
    from ⟨⟩)

lemma jE_cases (y : J.{u} _⦋1⦌) : ∃ i j, y = jE i j :=
  ⟨(y.obj 0).as.down, (y.obj 1).as.down, ComposableArrows.ext₁ rfl rfl rfl⟩

/-- The vertex `i` of `J`. -/
def jV (i : Fin 2) : J.{u} _⦋0⦌ := ComposableArrows.mk₀ (Codiscrete.mk (ULift.up i))

lemma jV_cases (y : J.{u} _⦋0⦌) : ∃ i, y = jV i :=
  ⟨(y.obj 0).as.down, ComposableArrows.ext₀ rfl⟩

lemma yoneda_ΔJ : SSet.yonedaEquiv ΔJ.{u} = jE 0 1 := ComposableArrows.ext₁ rfl rfl rfl

lemma jE_self (i : Fin 2) : jE.{u} i i = J.map (SimplexCategory.σ 0).op (jV i) :=
  ComposableArrows.ext₁ rfl rfl rfl

/-! ### Vertices and edges of `K_W` from `N C` -/

/-- The vertex of `K_W` at an object. -/
abbrev vN (a : X) : (KW X W) _⦋0⦌ := (kIn X W).app _ (ComposableArrows.mk₀ a)

/-- The edge of `K_W` at an arrow. -/
abbrev eK {a b : X} (f : a ⟶ b) : (KW X W) _⦋1⦌ := (kIn X W).app _ (ComposableArrows.mk₁ f)

lemma kIn_map {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (x : (nerve X) _⦋n⦌) :
    (KW X W).map θ.op ((kIn X W).app _ x) = (kIn X W).app _ ((nerve X).map θ.op x) :=
  (NatTrans.naturality_apply (kIn X W) θ.op x).symm

lemma vtx_kIn {n : ℕ} (x : (nerve X) _⦋n⦌) (t : T.{u} n) :
    vtx (KW X W) ((kIn X W).app _ x) t = (kIn X W).app _ (vtx (nerve X) x t) :=
  kIn_map _ x

lemma ec_eq_of_eq {K : SSet.{u}} {e e' : K _⦋1⦌} (h : e = e') {x y : Q K 0}
    (hx : vtx K e tt0 = x) (hy : vtx K e tt1 = y) (hx' : vtx K e' tt0 = x)
    (hy' : vtx K e' tt1 = y) : ec e hx hy = ec e' hx' hy' :=
  eq_of_heq (ec_heq_of_eq h hx hy hx' hy')

/-! ### The backward edges of the `J`'s -/

lemma jIn_map (w : WIdx X W) {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (y : J.{u} _⦋n⦌) :
    (KW X W).map θ.op ((jIn w).app _ y) = (jIn w).app _ (J.{u}.map θ.op y) :=
  (NatTrans.naturality_apply (jIn w) θ.op y).symm

lemma vtx_jIn (w : WIdx X W) {n : ℕ} (y : J.{u} _⦋n⦌) (t : T.{u} n) :
    vtx (KW X W) ((jIn w).app _ y) t = (jIn w).app _ (vtx J.{u} y t) :=
  jIn_map w _ y

lemma vtx_jE_0 (i j : Fin 2) : vtx J.{u} (jE i j) tt0 = jV i := ComposableArrows.ext₀ rfl
lemma vtx_jE_1 (i j : Fin 2) : vtx J.{u} (jE i j) tt1 = jV j := ComposableArrows.ext₀ rfl

lemma jIn_01 (w : WIdx X W) : (jIn w).app _ (jE 0 1) = (kIn X W).app _ w.1 := by
  rw [kIn_app_w, yoneda_ΔJ]

lemma jIn_V0 (w : WIdx X W) :
    (jIn w).app _ (jV 0) = (kIn X W).app _ (vtx (nerve X) w.1 tt0) := by
  rw [← vtx_jE_0 0 1, ← vtx_jIn, jIn_01, vtx_kIn]

lemma jIn_V1 (w : WIdx X W) :
    (jIn w).app _ (jV 1) = (kIn X W).app _ (vtx (nerve X) w.1 tt1) := by
  rw [← vtx_jE_1 0 1, ← vtx_jIn, jIn_01, vtx_kIn]

/-- The `2`-simplex `i → j → k` of `J`. -/
def jT (i j k : Fin 2) : J.{u} _⦋2⦌ :=
  ComposableArrows.mk₂ (show (Codiscrete.mk (ULift.up i) : 𝒥.{u}) ⟶ Codiscrete.mk (ULift.up j)
    from ⟨⟩) (show (Codiscrete.mk (ULift.up j) : 𝒥.{u}) ⟶ Codiscrete.mk (ULift.up k) from ⟨⟩)

lemma jT_δ2 (i j k : Fin 2) : J.{u}.map (SimplexCategory.δ 2).op (jT i j k) = jE i j :=
  ComposableArrows.ext₁ rfl rfl rfl
lemma jT_δ0 (i j k : Fin 2) : J.{u}.map (SimplexCategory.δ 0).op (jT i j k) = jE j k :=
  ComposableArrows.ext₁ rfl rfl rfl
lemma jT_δ1 (i j k : Fin 2) : J.{u}.map (SimplexCategory.δ 1).op (jT i j k) = jE i k :=
  ComposableArrows.ext₁ rfl rfl rfl

/-! ### Vertices of `K_W` -/

lemma kw_vertex (v : (KW X W) _⦋0⦌) : ∃ a : X, v = vN a := by
  rcases kw_cases v with ⟨x, rfl⟩ | ⟨w, y, rfl⟩
  · exact ⟨x.obj 0, congrArg _ (ComposableArrows.ext₀ rfl)⟩
  · obtain ⟨i, rfl⟩ := jV_cases y
    fin_cases i
    · exact ⟨(w.1 : ComposableArrows X 1).obj 0, (jIn_V0 w).trans
        (congrArg _ (ComposableArrows.ext₀ rfl))⟩
    · exact ⟨(w.1 : ComposableArrows X 1).obj 1, (jIn_V1 w).trans
        (congrArg _ (ComposableArrows.ext₀ rfl))⟩

/-! ### The component functor of the strict adjunct -/

section Phi

variable [W.IsMultiplicative]

variable (X W) in
/-- The strict adjunct `Φ = ext κ_S : 𝔖K_W ⥤ S(C, W)`. -/
abbrev PhiW : EnrichedFunctor SSet.{u} (Rig (KW X W)) (SC X W) := RigidificationAdjunction.ext (kappaS X W)

variable (X W) in
/-- **`π₀ Φ : π₀ 𝔖K_W ⥤ π₀ S(C, W)`.** -/
abbrev PiPhi : Pi0 (Rig (KW X W)) ⥤ Pi0 (SC X W) := pi0Map (PhiW X W)

end Phi

end StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison
