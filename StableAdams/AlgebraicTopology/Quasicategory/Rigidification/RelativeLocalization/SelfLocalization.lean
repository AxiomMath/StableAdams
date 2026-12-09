module

public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.ComponentsBijective
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.Subcomplex
public import StableAdams.AlgebraicTopology.SimplicialCategory.DwyerKanFree
public import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.SubcomplexInvertibility
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.GroupoidCompletion.FreeSimplicialCategory
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# `𝔖 L' ⥤ 𝔖 L'[𝔖 L'⁻¹]` is homwise weak

The total group-completion input of the Dwyer–Kan §10 reduction for the actual pair
`V = 𝔖 L' ⊆ B = 𝔖 K_W`: `V` itself has `π₀ V` a groupoid, so its total localization at all of its
arrows is homwise weak (`lFun_weak_of_free_all'`).

* `ec_jmap_inv`: for ANY map `j : J ⟶ K`, the edge classes of `j (i → k)` and `j (k → i)` are
  mutually inverse in `π₀ 𝔖K`;
* `allMark K`: the marking of `𝔖K` by `𝔖K` itself (`markL (𝟙 K)`), `allMark_all`: it marks every
  arrow in every degree, `allFree K`: it is a Dwyer–Kan free map (`rigFree (𝟙 K)`);
* **`allMark_pi0Inv_of_edges`**: if every edge of `K` has invertible class in `π₀ 𝔖K`, then
  `ImPi0Inv (allMark K)` (i.e. `π₀ 𝔖K` is a groupoid);
* **`lFun_allMark_weak_of_edges`**: under the same hypothesis `ℓ : 𝔖K ⥤ S(𝔖K, 𝔖K)` is homwise
  weak;
* `jLW w : J ⟶ L'`, `ec_LWself_isIso`: every edge of `L'` has invertible class in `π₀ 𝔖L'`
  (computed in `𝔖L'` itself, not in `𝔖K_W`);
* **`lFun_allMarkLW_weak`**: `ℓ : 𝔖L' ⥤ S(𝔖L', 𝔖L')` is homwise weak, for every `X`, `W`.
-/

open CategoryTheory Simplicial Opposite

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration

open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.Pi0
  StableAdams.SectionedFibrationClassification.Binerve StableAdams.SectionedFibrationClassification.QCat StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm
  StableAdams.GammaSpaceHomotopyTheory.LocalizationPushoutModel StableAdams.GammaSpaceHomotopyTheory.PushoutModelStrictComparison StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair StableAdams.GammaSpaceHomotopyTheory.PushoutModelSubcomplex StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap
  StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc

section JMap

variable {K : SSet.{u}} (j : J.{u} ⟶ K)

lemma jmap_map {n m : ℕ} (θ : ⦋m⦌ ⟶ ⦋n⦌) (y : J.{u} _⦋n⦌) :
    K.map θ.op (j.app _ y) = j.app _ (J.{u}.map θ.op y) :=
  (NatTrans.naturality_apply j θ.op y).symm

lemma vtx_jmap {n : ℕ} (y : J.{u} _⦋n⦌) (t : T.{u} n) :
    vtx K (j.app _ y) t = j.app _ (vtx J.{u} y t) :=
  jmap_map j _ y

lemma jmap_self (i : Fin 2) :
    j.app _ (jE i i) = K.map (SimplexCategory.σ 0).op (j.app _ (jV i)) := by
  rw [jmap_map, jE_self]

/-- **For any `j : J ⟶ K`, in `π₀ 𝔖K` the edge class of `j (i → k)` followed by `j (k → i)` is the
identity.** -/
lemma ec_jmap_inv (i k : Fin 2) {x y : Q K 0}
    (hx : j.app _ (jV i) = x) (hy : j.app _ (jV k) = y) :
    ec (j.app _ (jE i k)) ((vtx_jmap j _ _).trans ((congrArg _ (vtx_jE_0 i k)).trans hx))
        ((vtx_jmap j _ _).trans ((congrArg _ (vtx_jE_1 i k)).trans hy)) ≫
      ec (j.app _ (jE k i)) ((vtx_jmap j _ _).trans ((congrArg _ (vtx_jE_0 k i)).trans hy))
        ((vtx_jmap j _ _).trans ((congrArg _ (vtx_jE_1 k i)).trans hx)) = 𝟙 _ := by
  let τ := j.app _ (jT i k i)
  have e2 : K.map (SimplexCategory.δ 2).op τ = j.app _ (jE i k) := by
    rw [jmap_map, jT_δ2]
  have e0 : K.map (SimplexCategory.δ 0).op τ = j.app _ (jE k i) := by
    rw [jmap_map, jT_δ0]
  have e1 : K.map (SimplexCategory.δ 1).op τ =
      K.map (SimplexCategory.σ 0).op (j.app _ (jV i)) := by
    rw [jmap_map, jT_δ1, ← jmap_self]
  have hd0 : vtx K (K.map (SimplexCategory.σ 0).op (j.app _ (jV i))) tt0 = x := by
    rw [← jmap_self, vtx_jmap, vtx_jE_0, hx]
  have hd1 : vtx K (K.map (SimplexCategory.σ 0).op (j.app _ (jV i))) tt1 = x := by
    rw [← jmap_self, vtx_jmap, vtx_jE_1, hx]
  have c := ec_comp τ (x := x) (y := y) (z := x) (by rw [e2, vtx_jmap, vtx_jE_0, hx])
    (by rw [e2, vtx_jmap, vtx_jE_1, hy]) (by rw [e0, vtx_jmap, vtx_jE_0, hy])
    (by rw [e0, vtx_jmap, vtx_jE_1, hx]) (by rw [e1]; exact hd0) (by rw [e1]; exact hd1)
  refine Eq.trans ?_ (c.trans ((ec_eq_of_eq e1 _ _ hd0 hd1).trans (ec_degen _ _ _)))
  exact congrArg₂ (· ≫ ·) (ec_eq_of_eq e2.symm _ _ _ _) (ec_eq_of_eq e0.symm _ _ _ _)

/-- **Every edge of the image of any `j : J ⟶ K` has invertible class in `π₀ 𝔖K`.** -/
lemma ec_jmap_isIso (y : J.{u} _⦋1⦌) {x z : Q K 0} (hx : vtx K (j.app _ y) tt0 = x)
    (hz : vtx K (j.app _ y) tt1 = z) : IsIso (ec (j.app _ y) hx hz) := by
  obtain ⟨i, k, rfl⟩ := jE_cases y
  have hx' : j.app _ (jV i) = x := by
    rw [← vtx_jE_0 i k, ← vtx_jmap]; exact hx
  have hz' : j.app _ (jV k) = z := by
    rw [← vtx_jE_1 i k, ← vtx_jmap]; exact hz
  exact ⟨⟨_, ec_jmap_inv j i k hx' hz', ec_jmap_inv j k i hz' hx'⟩⟩

end JMap

/-! ### The marking of `𝔖K` by all of `𝔖K` -/

section All

variable (K : SSet.{u})

lemma id_surj0 : Function.Surjective ((𝟙 K : K ⟶ K).app (op ⦋0⦌)) :=
  fun v => ⟨v, rfl⟩

/-- **The marking of `𝔖K` by all of `𝔖K`** (`𝔖(𝟙 K)`). -/
abbrev allMark : DegMarking (RigS K) := markL (𝟙 K) (id_surj0 K)

/-- **`allMark K` marks every arrow in every degree.** -/
theorem allMark_all : ∀ q ⦃x y : Deg (RigS K) q⦄ (f : x ⟶ y), (allMark K).U q f :=
  fun _ _ _ _ b _ => ⟨b.τ, rfl⟩

/-- **`𝔖K ⊆ 𝔖K` is a Dwyer–Kan free map.** -/
abbrev allFree : DKFree (allMark K) := rigFree (𝟙 K) (id_surj0 K)

variable {K}

/-- **If every edge of `K` has invertible class in `π₀ 𝔖K`, then `π₀ 𝔖K` is a groupoid.** -/
theorem allMark_pi0Inv_of_edges
    (hE : ∀ (e : K _⦋1⦌) {x y : Q K 0} (hx : vtx K e tt0 = x) (hy : vtx K e tt1 = y),
      IsIso (ec e hx hy)) : ImPi0Inv (allMark K) := by
  intro x y f _
  obtain ⟨⟨l, hn, hc⟩, hl⟩ := (nfEquiv 0 (ForgetEnrichment.to SSet.{u} x).as
    (ForgetEnrichment.to SSet.{u} y).as).surjective f
  have H := rz_isIso_of_edges (K := K) (fun _ _ => True) (fun _ _ _ => trivial)
    (fun e _ _ _ hx hy => hE e hx hy) l _ _ hc (fun _ _ => trivial)
  subst hl
  exact H

/-- **The total localization of `𝔖K` at all of its arrows is homwise weak** as soon as every edge
of `K` has invertible class in `π₀ 𝔖K`. -/
theorem lFun_allMark_weak_of_edges
    (hE : ∀ (e : K _⦋1⦌) {x y : Q K 0} (hx : vtx K e tt0 = x) (hy : vtx K e tt1 = y),
      IsIso (ec e hx hy)) (x y : RigS K) :
    SSetW.IsWeakEquivalence ((lFun (allMark K)).map x y) :=
  FreeCategoryGroupoidCompletion.lFun_weak_of_free_all' (allFree K) (allMark_all K) (allMark_pi0Inv_of_edges hE) x y

end All

/-! ### `L'` -/

section LW

variable {X : Cat.{u, u}} {W : MorphismProperty X} [W.IsMultiplicative]

/-- `J_w ⟶ L'`. -/
def jLW (w : WIdx X W) : J.{u} ⟶ (LW X W : SSet.{u}) :=
  SSet.Subcomplex.lift (jIn w) (by
    rintro n _ ⟨y, rfl⟩
    exact Or.inr ⟨w, y, rfl⟩)

lemma jLW_val (w : WIdx X W) {n : ℕ} (y : J.{u} _⦋n⦌) :
    ((jLW w).app _ y).1 = (jIn w).app _ y := rfl

/-- **Every edge of `L'` has invertible class in `π₀ 𝔖L'`.** -/
lemma ec_LWself_isIso (e : (LW X W : SSet.{u}) _⦋1⦌) {x z : Q (LW X W : SSet.{u}) 0}
    (hx : vtx (LW X W : SSet.{u}) e tt0 = x) (hz : vtx (LW X W : SSet.{u}) e tt1 = z) :
    IsIso (ec e hx hz) := by
  obtain ⟨e, he⟩ := e
  rcases he with ⟨z0, rfl⟩ | ⟨w, y, rfl⟩
  · let w : WIdx X W := ⟨(iW X W).app _ z0, iW_mem_markN z0⟩
    have e1 : (jLW w).app _ (jE 0 1) = ⟨(kIn X W).app _ ((iW X W).app _ z0), Or.inl ⟨z0, rfl⟩⟩ :=
      Subtype.ext (jIn_01 w)
    have h := ec_jmap_isIso (jLW w) (jE 0 1) (e1 ▸ hx) (e1 ▸ hz)
    rwa [ec_eq_of_eq e1 (e1 ▸ hx) (e1 ▸ hz) hx hz] at h
  · have e1 : (jLW w).app _ y = ⟨(jIn w).app _ y, Or.inr ⟨w, y, rfl⟩⟩ := rfl
    have h := ec_jmap_isIso (jLW w) y (e1 ▸ hx) (e1 ▸ hz)
    rwa [ec_eq_of_eq e1 (e1 ▸ hx) (e1 ▸ hz) hx hz] at h

variable (X W) in
/-- **`ℓ : 𝔖L' ⥤ S(𝔖L', 𝔖L')` is homwise weak** (the total group completion of `V = 𝔖L'`). -/
theorem lFun_allMarkLW_weak (x y : RigS (LW X W : SSet.{u})) :
    SSetW.IsWeakEquivalence ((lFun (allMark (LW X W : SSet.{u}))).map x y) :=
  lFun_allMark_weak_of_edges (fun e _ _ hx hy => ec_LWself_isIso e hx hy) x y

end LW

end StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration
