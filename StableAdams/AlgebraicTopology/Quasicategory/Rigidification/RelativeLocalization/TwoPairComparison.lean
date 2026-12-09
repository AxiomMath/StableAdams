module

public import StableAdams.AlgebraicTopology.SimplicialCategory.StandardLocalization.TransportAlongIso
public import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LetterFree
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.Quasicategory.Localization.PushoutModel.SubcomplexFactorization
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FatWedge
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.CellularComparison
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizedAttachingInjective
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LetterFreeUnit
import StableAdams.AlgebraicTopology.Quasicategory.Rigidification.RelativeLocalization.LocalizationUnit
import StableAdams.Topology.Homotopy.WeakHomotopyEquivalence.TwoOutOfThree
import StableAdams.AlgebraicTopology.SimplicialSet.WeakHomotopyEquivalence.FiniteProduct
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The two-pair cube comparison

Generic, for a commutative square of monomorphisms bijective on vertices
`i₁ : L₁ ⟶ K₁`, `i₂ : L₂ ⟶ K₂`, `j : L₁ ⟶ L₂`, `k : K₁ ⟶ K₂` with `i₁ ≫ k = j ≫ i₂`, such that
`k` maps the simplices of `K₁` not in `L₁` to simplices not in `L₂` (`hpb`) and every simplex of
`K₂` not in `L₂` comes from `K₁` (`hcov`):

* `cmap`: the bijection of cells (`cmap_injective`, `cmap_surjective`), with the same cube;
* `vF`: `S(𝔖 k)` restricted to the letter-free parts, `vF_weak` from the total localization
  `S(𝔖 j) : S(𝔖L₁, all) ⥤ S(𝔖L₂, all)` (through `siV`);
* `βC`: the comparison of the cube products (`vF` on the letter-free factors, the identity on the
  cubes), with `βC_φS`;
* **`sMap_sq_weak`**: `S(𝔖 k) : S(𝔖K₁, 𝔖L₁) ⥤ S(𝔖K₂, 𝔖L₂)` is homwise weak as soon as `S(𝔖 j)`
  is (the cellular comparison applied to the two cube filtrations).
-/

open CategoryTheory Limits Opposite MonoidalCategory

universe u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.TwoPairCubeComparison

open _root_.SSet StableAdams.GammaSpaceHomotopyTheory.RigidificationAdjunction StableAdams.GammaSpaceHomotopyTheory.InnerHornRigidification StableAdams.GammaSpaceHomotopyTheory.RigidificationNormalForm StableAdams.GammaSpaceHomotopyTheory.RigidificationFreePair
  StableAdams.GammaSpaceHomotopyTheory.DwyerKanFreeMap StableAdams.GammaSpaceHomotopyTheory.FreeFactorHammockSplitting.FF StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock StableAdams.GammaSpaceHomotopyTheory.DegreewiseStandardLocalization.StdLoc
  StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.SignedWord StableAdams.GammaSpaceHomotopyTheory.TwoSidedGrothendieckInvariance.PiLatch StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.SLocU
  StableAdams.GammaSpaceHomotopyTheory.StandardLocalizationComparison.StdLocNat StableAdams.GammaSpaceHomotopyTheory.RigidificationCubeFiltration StableAdams.GammaSpaceHomotopyTheory.ContractibleTotalLocalization StableAdams.SectionedFibrationClassification.ProdWeak

variable {K₁ L₁ K₂ L₂ : SSet.{u}} (i₁ : L₁ ⟶ K₁)
  (hs₁ : Function.Surjective (i₁.app (op (SimplexCategory.mk 0))))
  (i₂ : L₂ ⟶ K₂) (hs₂ : Function.Surjective (i₂.app (op (SimplexCategory.mk 0))))
  (j : L₁ ⟶ L₂) (k : K₁ ⟶ K₂) (hsq : i₁ ≫ k = j ≫ i₂)

/-! ### Cells -/

section Cells

variable {i₁ i₂ k} [Mono k]
variable (hpb : ∀ (n : ℕ) (τ : K₁.obj (op (SimplexCategory.mk n))),
  (∃ τ' : L₂.obj (op (SimplexCategory.mk n)), i₂.app _ τ' = k.app _ τ) →
    ∃ τ'' : L₁.obj (op (SimplexCategory.mk n)), i₁.app _ τ'' = τ)

include hpb in
/-- **The cell map** `c ↦ k c`. -/
def cmap (c : Cell i₁) : Cell i₂ where
  m := c.m
  τ := k.app _ c.τ
  nd := (nonDegenerate_iff_of_mono k c.τ).2 c.nd
  nl := fun h => c.nl (hpb _ _ h)

lemma cmap_m (c : Cell i₁) : (cmap hpb c).m = c.m := rfl

lemma cmap_τ (c : Cell i₁) : (cmap hpb c).τ = k.app _ c.τ := rfl

lemma cmap_s0 (c : Cell i₁) : (cmap hpb c).s0 = k.app _ c.s0 := vtx_push k c.τ _

lemma cmap_s1 (c : Cell i₁) : (cmap hpb c).s1 = k.app _ c.s1 := vtx_push k c.τ _

lemma cmap_injective : Function.Injective (cmap hpb) := by
  intro c c' h
  have hm := congrArg Cell.m h
  change c.m = c'.m at hm
  refine cell_ext i₁ hm ?_
  obtain ⟨m, τ, nd, nl⟩ := c
  obtain ⟨m', τ', nd', nl'⟩ := c'
  change m = m' at hm
  subst hm
  have h2 : HEq (k.app _ τ) (k.app _ τ') := (Cell.mk.inj h).2
  exact heq_of_eq ((mono_iff_injective _).1
    ((NatTrans.mono_iff_mono_app k).1 inferInstance _) (eq_of_heq h2))

variable (hcov : ∀ (n : ℕ) (σ : K₂.obj (op (SimplexCategory.mk n))),
  (¬ ∃ τ' : L₂.obj (op (SimplexCategory.mk n)), i₂.app _ τ' = σ) →
    ∃ τ : K₁.obj (op (SimplexCategory.mk n)), k.app _ τ = σ)

include hcov hsq in
lemma cmap_surjective : Function.Surjective (cmap hpb) := by
  intro c
  obtain ⟨τ, hτ⟩ := hcov _ c.τ c.nl
  refine ⟨⟨c.m, τ, ?_, ?_⟩, ?_⟩
  · have := c.nd
    rw [← hτ] at this
    exact (nonDegenerate_iff_of_mono k τ).1 this
  · rintro ⟨τ', rfl⟩
    apply c.nl
    refine ⟨j.app _ τ', ?_⟩
    rw [← hτ]
    exact (congrArg (fun f => f.app _ τ') hsq).symm
  · exact cell_ext i₂ rfl (heq_of_eq hτ)

lemma sumM_map (α : List (Cell i₁)) : sumM i₂ (α.map (cmap hpb)) = sumM i₁ α := by
  unfold sumM
  rw [List.map_map]
  rfl

end Cells

/-! ### `S(𝔖 k)` on homs -/

section Functor

variable [Mono i₁] [Mono i₂]

/-- **`S(𝔖 k) : S(𝔖K₁, 𝔖L₁) ⥤ S(𝔖K₂, 𝔖L₂)`.** -/
abbrev sk : EnrichedFunctor SSet.{u} (SCatM (markL i₁ hs₁)) (SCatM (markL i₂ hs₂)) :=
  SMap (rigS k) (TotalMarkingReduction.markF_sq i₁ hs₁ j i₂ hs₂ k hsq)

/-- `S(𝔖 k)` on the homs between two vertices. -/
abbrev FH (a b : KV K₁) : HS i₁ hs₁ a b ⟶ HS i₂ hs₂ (k.app _ a) (k.app _ b) :=
  (sk i₁ hs₁ i₂ hs₂ j k hsq).map (rob a) (rob b)

lemma FH_comp {a b c : KV K₁} {q : ℕ} (f : (HS i₁ hs₁ a b).obj (op (SimplexCategory.mk q)))
    (g : (HS i₁ hs₁ b c).obj (op (SimplexCategory.mk q))) :
    toL i₂ hs₂ ((FH i₁ hs₁ i₂ hs₂ j k hsq a c).app _
      (show (HS i₁ hs₁ a c).obj (op (SimplexCategory.mk q)) from toL i₁ hs₁ f ≫ toL i₁ hs₁ g)) =
      toL i₂ hs₂ ((FH i₁ hs₁ i₂ hs₂ j k hsq a b).app _ f) ≫
        toL i₂ hs₂ ((FH i₁ hs₁ i₂ hs₂ j k hsq b c).app _ g) :=
  (Ln ((rigS k).comp SSet.{u} (lFun (markL i₂ hs₂)))
    (inverts_Fl (rigS k) (TotalMarkingReduction.markF_sq i₁ hs₁ j i₂ hs₂ k hsq)) q).map_comp
    (toL i₁ hs₁ f) (toL i₁ hs₁ g)

variable {i₂ hs₂} in
/-- Transport of homs of `S(𝔖K₂, 𝔖L₂)` along equalities of vertices. -/
def castH {a b a' b' : KV K₂} (ha : a = a') (hb : b = b') : HS i₂ hs₂ a b ⟶ HS i₂ hs₂ a' b' := by
  subst ha hb; exact 𝟙 _

variable {i₂ hs₂} in
lemma castH_rfl {a b : KV K₂} : castH (i₂ := i₂) (hs₂ := hs₂) (rfl : a = a) (rfl : b = b) = 𝟙 _ :=
  rfl

variable {i₂ hs₂} in
lemma castH_toL {a b a' b' : KV K₂} (ha : a = a') (hb : b = b') {q : ℕ}
    (f : (HS i₂ hs₂ a b).obj (op (SimplexCategory.mk q))) :
    toL i₂ hs₂ ((castH ha hb).app _ f) =
      eqToHom (by rw [ha]) ≫ toL i₂ hs₂ f ≫ eqToHom (by rw [hb]) := by
  subst ha hb; simp; rfl

variable {i₂ hs₂} in
lemma ellH_heq {a b a' b' : KV K₂} (ha : a = a') (hb : b = b') {q : ℕ}
    {f : (HB a b).obj (op (SimplexCategory.mk q))} {f' : (HB a' b').obj (op (SimplexCategory.mk q))}
    (h : HEq f f') : HEq ((ellH i₂ hs₂ a b).app _ f) ((ellH i₂ hs₂ a' b').app _ f') := by
  subst ha hb; rw [eq_of_heq h]

variable {i₂ hs₂} in
lemma letsH_heq {a b a' b' : KV K₂} (ha : a = a') (hb : b = b') {q : ℕ}
    {g : (HS i₂ hs₂ a b).obj (op (SimplexCategory.mk q))}
    {g' : (HS i₂ hs₂ a' b').obj (op (SimplexCategory.mk q))} (h : HEq g g') :
    letsH i₂ hs₂ g = letsH i₂ hs₂ g' := by
  subst ha hb; rw [eq_of_heq h]

lemma enr_map_heq {O P : Type*} [EnrichedCategory SSet.{u} O] [EnrichedCategory SSet.{u} P]
    {F F' : EnrichedFunctor SSet.{u} O P} (h : F = F') (a b : O) (n : SimplexCategoryᵒᵖ)
    (g : (EnrichedCategory.Hom (V := SSet.{u}) a b).obj n) :
    HEq ((F.map a b).app n g) ((F'.map a b).app n g) := by
  subst h; rfl

/-- **`S(𝔖 j) : S(𝔖L₁, all) ⥤ S(𝔖L₂, all)`.** -/
abbrev sj : EnrichedFunctor SSet.{u} (SCatM (TotalMarkingReduction.tot L₁)) (SCatM (TotalMarkingReduction.tot L₂)) :=
  SMap (rigS j) (TotalMarkingReduction.markF_all _ (TotalMarkingReduction.markL_id_all L₂) (rigS j))

/-- **`S(𝔖 i₁) ⋙ S(𝔖 k) = S(𝔖 j) ⋙ S(𝔖 i₂)`.** -/
lemma si_sk : (si i₁ hs₁).comp SSet.{u} (sk i₁ hs₁ i₂ hs₂ j k hsq) =
    (sj j).comp SSet.{u} (si i₂ hs₂) := by
  unfold si sk sj
  rw [← SMap_comp, ← SMap_comp]
  exact TotalMarkingReduction.SMap_congr (by rw [← TotalMarkingReduction.rigS_comp, ← TotalMarkingReduction.rigS_comp, hsq]) _ _

/-- **`S(𝔖 k)` preserves letter-freeness.** -/
lemma FH_HVS (x y : KV K₁) (q : ℕ) (g : (HS i₁ hs₁ x y).obj (op (SimplexCategory.mk q)))
    (hg : g ∈ (HVS i₁ hs₁ x y).obj _) :
    (FH i₁ hs₁ i₂ hs₂ j k hsq x y).app _ g ∈
      (HVS i₂ hs₂ (k.app _ x) (k.app _ y)).obj (op (SimplexCategory.mk q)) := by
  obtain ⟨a, rfl⟩ := hs₁ x
  obtain ⟨b, rfl⟩ := hs₁ y
  obtain ⟨g₀, rfl⟩ := siq_surj hs₁ (q := q) g hg
  have h1 := enr_map_heq (si_sk i₁ hs₁ i₂ hs₂ j k hsq) (rob a) (rob b) (op (SimplexCategory.mk q)) g₀
  have ea : k.app _ (i₁.app _ a) = i₂.app _ (j.app _ a) :=
    congrArg (fun f => f.app _ a) hsq
  have eb : k.app _ (i₁.app _ b) = i₂.app _ (j.app _ b) :=
    congrArg (fun f => f.app _ b) hsq
  change letsH i₂ hs₂ _ = []
  exact (letsH_heq ea eb h1).trans (siq_lets hs₂ (q := q) _)

/-- **`S(𝔖 k)` on the letter-free parts**, with transported endpoints. -/
def vF {x y : KV K₁} {x' y' : KV K₂} (hx : k.app _ x = x') (hy : k.app _ y = y') :
    (HVS i₁ hs₁ x y : SSet.{u}) ⟶ (HVS i₂ hs₂ x' y' : SSet.{u}) := by
  subst hx hy
  exact res (FH i₁ hs₁ i₂ hs₂ j k hsq x y) (HVS i₁ hs₁ x y) (HVS i₂ hs₂ _ _)
    (fun U g hg => FH_HVS i₁ hs₁ i₂ hs₂ j k hsq x y U.unop.len g hg)

lemma vF_app {x y : KV K₁} {x' y' : KV K₂} (hx : k.app _ x = x') (hy : k.app _ y = y') {q : ℕ}
    (v : (HVS i₁ hs₁ x y : SSet.{u}).obj (op (SimplexCategory.mk q))) :
    ((vF i₁ hs₁ i₂ hs₂ j k hsq hx hy).app _ v).1 =
      (castH hx hy).app _ ((FH i₁ hs₁ i₂ hs₂ j k hsq x y).app _ v.1) := by
  subst hx hy; rfl

end Functor

/-! ### The comparison of the letter-free parts -/

section Letterfree

variable [Mono i₁] [Mono i₂]

variable {i₂ hs₂} in
/-- Transport of letter-free parts along equalities of vertices. -/
def castV {a b a' b' : KV K₂} (ha : a = a') (hb : b = b') :
    (HVS i₂ hs₂ a b : SSet.{u}) ⟶ (HVS i₂ hs₂ a' b' : SSet.{u}) := by
  subst ha hb; exact 𝟙 _

variable {i₂ hs₂} in
lemma castV_val_heq {a b a' b' : KV K₂} (ha : a = a') (hb : b = b') {q : ℕ}
    (v : (HVS i₂ hs₂ a b : SSet.{u}).obj (op (SimplexCategory.mk q))) :
    HEq ((castV ha hb).app _ v).1 v.1 := by
  subst ha hb; rfl

lemma castV_isIso {a b a' b' : KV K₂} (ha : a = a') (hb : b = b') :
    IsIso (castV (i₂ := i₂) (hs₂ := hs₂) ha hb) := by
  subst ha hb; exact inferInstanceAs (IsIso (𝟙 _))

/-- **`vF` is weak as soon as the total localization `S(𝔖 j)` is homwise weak.** -/
theorem vF_weak
    (hstar : ∀ a b : SCatM (TotalMarkingReduction.tot L₁), SSetW.IsWeakEquivalence ((sj j).map a b))
    {x y : KV K₁} {x' y' : KV K₂} (hx : k.app _ x = x') (hy : k.app _ y = y') :
    SSetW.IsWeakEquivalence (vF i₁ hs₁ i₂ hs₂ j k hsq hx hy) := by
  subst hx hy
  obtain ⟨a, rfl⟩ := hs₁ x
  obtain ⟨b, rfl⟩ := hs₁ y
  have ea : i₂.app _ (j.app _ a) = k.app _ (i₁.app _ a) :=
    (congrArg (fun f => f.app _ a) hsq).symm
  have eb : i₂.app _ (j.app _ b) = k.app _ (i₁.app _ b) :=
    (congrArg (fun f => f.app _ b) hsq).symm
  have sq : siV i₁ hs₁ a b ≫ vF i₁ hs₁ i₂ hs₂ j k hsq rfl rfl =
      (sj j).map (rob a) (rob b) ≫ siV i₂ hs₂ (j.app _ a) (j.app _ b) ≫ castV ea eb := by
    ext U g
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, U = op (SimplexCategory.mk q) := ⟨U.unop.len, rfl⟩
    apply Subtype.ext
    exact eq_of_heq ((enr_map_heq (si_sk i₁ hs₁ i₂ hs₂ j k hsq) (rob a) (rob b)
      (op (SimplexCategory.mk q)) g).trans (castV_val_heq ea eb
        (((sj j).map (rob a) (rob b) ≫ siV i₂ hs₂ (j.app _ a) (j.app _ b)).app _ g)).symm)
  have h1 : SSetW.IsWeakEquivalence (siV i₁ hs₁ a b ≫ vF i₁ hs₁ i₂ hs₂ j k hsq rfl rfl) := by
    rw [sq]
    exact (hstar _ _).comp ((@SSetW.isWeakEquivalence_of_isIso _ _ _ (siV_isIso hs₂ _ _)).comp
      (@SSetW.isWeakEquivalence_of_isIso _ _ _ (castV_isIso i₂ hs₂ ea eb)))
  exact SSetW.IsWeakEquivalence.of_comp_right
    (@SSetW.isWeakEquivalence_of_isIso _ _ _ (siV_isIso hs₁ a b)) h1

end Letterfree

/-! ### The comparison of the cube products -/

section Products

variable [Mono i₁] [Mono i₂] {i₁ i₂ k} [Mono k]
variable (hpb : ∀ (n : ℕ) (τ : K₁.obj (op (SimplexCategory.mk n))),
  (∃ τ' : L₂.obj (op (SimplexCategory.mk n)), i₂.app _ τ' = k.app _ τ) →
    ∃ τ'' : L₁.obj (op (SimplexCategory.mk n)), i₁.app _ τ'' = τ)

include hpb in
/-- **`S(𝔖 k)` carries the cube of a cell to the cube of its image.** -/
lemma FH_κS (c : Cell i₁) {q : ℕ} (p : c.Cub.obj (op (SimplexCategory.mk q))) :
    HEq ((FH i₁ hs₁ i₂ hs₂ j k hsq c.s0 c.s1).app _ ((κS i₁ hs₁ c).app _ p))
      ((κS i₂ hs₂ (cmap hpb c)).app _ p) := by
  refine (enr_map_heq (SMap_l (rigS k) (TotalMarkingReduction.markF_sq i₁ hs₁ j i₂ hs₂ k hsq)) (rob c.s0)
    (rob c.s1) (op (SimplexCategory.mk q)) (c.κ.app _ p)).trans ?_
  refine ellH_heq (cmap_s0 hpb c).symm (cmap_s1 hpb c).symm ?_
  refine (heq_of_eq (PushoutModelSubcomplex.rigS_dl k _)).trans ?_
  exact gen_heq (cmap_s0 hpb c).symm (cmap_s1 hpb c).symm _ _ _

lemma eqToHom_reassoc {C : Type*} [Category C] {X X' Y Y' Z Z' V V' : C} (e1 : X' = X)
    (A : X ⟶ Y) (e2 : Y = Y') (e3 : Y' = Y) (B : Y ⟶ Z) (e4 : Z = Z') (e5 : Z' = Z) (D : Z ⟶ V)
    (e6 : V = V') (e1' : X' = X) (e6' : V = V') :
    (eqToHom e1 ≫ A ≫ eqToHom e2) ≫ (eqToHom e3 ≫ B ≫ eqToHom e4) ≫ eqToHom e5 ≫ D ≫ eqToHom e6 =
      eqToHom e1' ≫ (A ≫ B ≫ D) ≫ eqToHom e6' := by
  subst e1 e2 e4 e6
  simp

variable (i₁ i₂ k) in
/-- **The comparison of the products**: `vF` on the letter-free factors, the identity on the
cubes. -/
def βC : (x y : KV K₁) → (x' y' : KV K₂) → (hx : k.app _ x = x') → (hy : k.app _ y = y') →
    (α : List (Cell i₁)) → (PrS i₁ hs₁ x y α ⟶ PrS i₂ hs₂ x' y' (α.map (cmap hpb)))
  | _, _, _, _, hx, hy, [] => vF i₁ hs₁ i₂ hs₂ j k hsq hx hy
  | x, _, x', _, hx, hy, c :: α =>
    βC x c.s0 x' (cmap hpb c).s0 hx (cmap_s0 hpb c).symm α ⊗ₘ
      (𝟙 c.Cub ⊗ₘ vF i₁ hs₁ i₂ hs₂ j k hsq (cmap_s1 hpb c).symm hy)

/-- **`βC ≫ φS = φS ≫ S(𝔖 k)`.** -/
theorem βC_φS : ∀ (x y : KV K₁) (x' y' : KV K₂) (hx : k.app _ x = x') (hy : k.app _ y = y')
    (α : List (Cell i₁)),
    βC i₁ hs₁ i₂ hs₂ j k hsq hpb x y x' y' hx hy α ≫ φS i₂ hs₂ x' y' (α.map (cmap hpb)) =
      φS i₁ hs₁ x y α ≫ FH i₁ hs₁ i₂ hs₂ j k hsq x y ≫ castH hx hy
  | x, y, x', y', hx, hy, [] => by
    ext U v
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, U = op (SimplexCategory.mk q) := ⟨U.unop.len, rfl⟩
    exact vF_app i₁ hs₁ i₂ hs₂ j k hsq hx hy v
  | x, y, x', y', hx, hy, c :: α => by
    have ih := βC_φS x c.s0 x' (cmap hpb c).s0 hx (cmap_s0 hpb c).symm α
    ext U ⟨p, k', v⟩
    obtain ⟨q, rfl⟩ : ∃ q : ℕ, U = op (SimplexCategory.mk q) := ⟨U.unop.len, rfl⟩
    have h1 : toL i₂ hs₂ ((φS i₂ hs₂ x' (cmap hpb c).s0 (α.map (cmap hpb))).app _
        ((βC i₁ hs₁ i₂ hs₂ j k hsq hpb x c.s0 x' (cmap hpb c).s0 hx (cmap_s0 hpb c).symm α).app _
          p)) = toL i₂ hs₂ ((castH hx (cmap_s0 hpb c).symm).app _
        ((FH i₁ hs₁ i₂ hs₂ j k hsq x c.s0).app _ ((φS i₁ hs₁ x c.s0 α).app _ p))) :=
      congrArg (fun f => f.app (op (SimplexCategory.mk q)) p) ih
    have h2 := (conj_eqToHom_iff_heq _ _ (by rw [cmap_s0]) (by rw [cmap_s1])).2
      (FH_κS hs₁ hs₂ j hsq hpb c k').symm
    have h3 := vF_app i₁ hs₁ i₂ hs₂ j k hsq (cmap_s1 hpb c).symm hy v
    change toL i₂ hs₂ ((φS i₂ hs₂ x' (cmap hpb c).s0 (α.map (cmap hpb))).app _
        ((βC i₁ hs₁ i₂ hs₂ j k hsq hpb x c.s0 x' (cmap hpb c).s0 hx (cmap_s0 hpb c).symm α).app _
          p)) ≫ toL i₂ hs₂ ((κS i₂ hs₂ (cmap hpb c)).app _ k') ≫
        toL i₂ hs₂ ((vF i₁ hs₁ i₂ hs₂ j k hsq (cmap_s1 hpb c).symm hy).app _ v).1 =
      toL i₂ hs₂ ((castH hx hy).app _ ((FH i₁ hs₁ i₂ hs₂ j k hsq x y).app _
        (show (HS i₁ hs₁ x y).obj (op (SimplexCategory.mk q)) from
          toL i₁ hs₁ ((φS i₁ hs₁ x c.s0 α).app _ p) ≫ toL i₁ hs₁ ((κS i₁ hs₁ c).app _ k') ≫
            toL i₁ hs₁ v.1)))
    rw [h1, h3, castH_toL, castH_toL, castH_toL]
    erw [FH_comp i₁ hs₁ i₂ hs₂ j k hsq ((φS i₁ hs₁ x c.s0 α).app _ p)
      (show (HS i₁ hs₁ c.s0 y).obj (op (SimplexCategory.mk q)) from
        toL i₁ hs₁ ((κS i₁ hs₁ c).app _ k') ≫ toL i₁ hs₁ v.1),
      FH_comp i₁ hs₁ i₂ hs₂ j k hsq ((κS i₁ hs₁ c).app _ k') v.1]
    erw [h2]
    exact eqToHom_reassoc (C := (markLq i₂ q).Localization) _ _ _ _ _ _ _ _ _ _ _

end Products


section Main

variable [Mono i₁] [Mono i₂] {i₁ i₂ k} [Mono k]
variable (hpb : ∀ (n : ℕ) (τ : K₁.obj (op (SimplexCategory.mk n))),
  (∃ τ' : L₂.obj (op (SimplexCategory.mk n)), i₂.app _ τ' = k.app _ τ) →
    ∃ τ'' : L₁.obj (op (SimplexCategory.mk n)), i₁.app _ τ'' = τ)

/-- `βC` preserves the boundary parts. -/
theorem QS_le_C : ∀ (x y : KV K₁) (x' y' : KV K₂) (hx : k.app _ x = x') (hy : k.app _ y = y')
    (α : List (Cell i₁)), QS i₁ hs₁ x y α ≤
      (QS i₂ hs₂ x' y' (α.map (cmap hpb))).preimage (βC i₁ hs₁ i₂ hs₂ j k hsq hpb x y x' y' hx hy α)
  | _, _, _, _, _, _, [] => fun _ _ h => h.elim
  | x, y, x', y', hx, hy, c :: α => by
    intro U p hp
    change (βC i₁ hs₁ i₂ hs₂ j k hsq hpb x y x' y' hx hy (c :: α)).app U p ∈
      (QS i₂ hs₂ x' y' (cmap hpb c :: α.map (cmap hpb))).obj U
    rw [mem_QS_cons]
    rcases (mem_QS_cons i₁ hs₁ x y c α p).1 hp with h | h
    · exact Or.inl (QS_le_C x c.s0 x' _ hx _ α U h)
    · exact Or.inr h

variable (hV : ∀ {x y : KV K₁} {x' y' : KV K₂} (hx : k.app _ x = x') (hy : k.app _ y = y'),
  SSetW.IsWeakEquivalence (vF i₁ hs₁ i₂ hs₂ j k hsq hx hy))

include hV in
/-- The comparison of the products is weak. -/
theorem βC_weak : ∀ (x y : KV K₁) (x' y' : KV K₂) (hx : k.app _ x = x') (hy : k.app _ y = y')
    (α : List (Cell i₁)),
    SSetW.IsWeakEquivalence (βC i₁ hs₁ i₂ hs₂ j k hsq hpb x y x' y' hx hy α)
  | _, _, _, _, hx, hy, [] => hV hx hy
  | x, _, x', _, hx, hy, c :: α =>
    weq_tensorHom _ _ (βC_weak x c.s0 x' _ hx (cmap_s0 hpb c).symm α)
      (weq_tensorHom _ _ (SSetW.isWeakEquivalence_id _) (hV _ hy))

include hV in
/-- The comparison of the boundary parts is weak. -/
theorem βC_res_weak : ∀ (x y : KV K₁) (x' y' : KV K₂) (hx : k.app _ x = x')
    (hy : k.app _ y = y') (α : List (Cell i₁)),
    SSetW.IsWeakEquivalence (res (βC i₁ hs₁ i₂ hs₂ j k hsq hpb x y x' y' hx hy α)
      (QS i₁ hs₁ x y α) (QS i₂ hs₂ x' y' (α.map (cmap hpb))) (QS_le_C hs₁ hs₂ j hsq hpb x y x' y' hx hy α))
  | _, _, _, _, _, _, [] => weak_res_bot _ _
  | x, y, x', y', hx, hy, c :: α => by
    have hbd : c.bd ≤ c.bd.preimage (𝟙 c.Cub) := fun _ _ h => h
    have hbot : (⊥ : (HVS i₁ hs₁ c.s1 y : SSet.{u}).Subcomplex) ≤
        (⊥ : (HVS i₂ hs₂ (cmap hpb c).s1 y' : SSet.{u}).Subcomplex).preimage
          (vF i₁ hs₁ i₂ hs₂ j k hsq (cmap_s1 hpb c).symm hy) :=
      fun _ _ h => h.elim
    have wT := unionProd_weak (𝟙 c.Cub) (vF i₁ hs₁ i₂ hs₂ j k hsq (cmap_s1 hpb c).symm hy) hbd hbot
      (SSetW.isWeakEquivalence_id _) (hV _ hy) (res_id_weak _ hbd) (weak_res_bot _ hbot)
    exact unionProd_weak (βC i₁ hs₁ i₂ hs₂ j k hsq hpb x c.s0 x' _ hx (cmap_s0 hpb c).symm α)
      (𝟙 c.Cub ⊗ₘ vF i₁ hs₁ i₂ hs₂ j k hsq (cmap_s1 hpb c).symm hy)
      (QS_le_C hs₁ hs₂ j hsq hpb x c.s0 x' _ hx (cmap_s0 hpb c).symm α)
      (unionProd_le _ _ hbd hbot) (βC_weak hs₁ hs₂ j hsq hpb hV x c.s0 x' _ hx _ α)
      (weq_tensorHom _ _ (SSetW.isWeakEquivalence_id _) (hV _ hy))
      (βC_res_weak x c.s0 x' _ hx (cmap_s0 hpb c).symm α) wT

omit [Mono i₁] [Mono i₂] [Mono k] in
lemma list_map_surj {α β : Type*} {f : α → β} (hf : Function.Surjective f) :
    ∀ l : List β, ∃ l' : List α, l'.map f = l
  | [] => ⟨[], rfl⟩
  | b :: l => by
    obtain ⟨a, rfl⟩ := hf b
    obtain ⟨l', rfl⟩ := list_map_surj hf l
    exact ⟨a :: l', rfl⟩

variable (hcov : ∀ (n : ℕ) (σ : K₂.obj (op (SimplexCategory.mk n))),
  (¬ ∃ τ' : L₂.obj (op (SimplexCategory.mk n)), i₂.app _ τ' = σ) →
    ∃ τ : K₁.obj (op (SimplexCategory.mk n)), k.app _ τ = σ)

include hcov hV hpb in
/-- **`S(𝔖 k)` on homs is weak** (cellular comparison of the two cube filtrations). -/
theorem FH_weak (x y : KV K₁) : SSetW.IsWeakEquivalence (FH i₁ hs₁ i₂ hs₂ j k hsq x y) := by
  refine cellular_weak (FH i₁ hs₁ i₂ hs₂ j k hsq x y) (FS i₁ hs₁ x y)
    (FS i₂ hs₂ (k.app _ x) (k.app _ y)) (FS_mono i₁ hs₁ x y) (FS_mono i₂ hs₂ _ _)
    (FS_top i₁ hs₁ x y) (FS_top i₂ hs₂ _ _) (FS_zero i₁ hs₁ x y) (FS_zero i₂ hs₂ _ _) ?_
    (fun d => {α : List (Cell i₁) // sumM i₁ α = d}) (fun _ α => PrS i₁ hs₁ x y α.1)
    (fun _ α => PrS i₂ hs₂ (k.app _ x) (k.app _ y) (α.1.map (cmap hpb)))
    (fun _ α => QS i₁ hs₁ x y α.1) (fun _ α => QS i₂ hs₂ _ _ (α.1.map (cmap hpb)))
    (fun _ α => φS i₁ hs₁ x y α.1) (fun _ α => φS i₂ hs₂ _ _ (α.1.map (cmap hpb)))
    (fun _ α => βC i₁ hs₁ i₂ hs₂ j k hsq hpb x y _ _ rfl rfl α.1)
    (fun _ α => by rw [βC_φS, castH_rfl, Category.comp_id])
    (fun _ α => QS_le_C hs₁ hs₂ j hsq hpb x y _ _ rfl rfl α.1)
    (fun _ α => βC_weak hs₁ hs₂ j hsq hpb hV x y _ _ rfl rfl α.1)
    (fun _ α => βC_res_weak hs₁ hs₂ j hsq hpb hV x y _ _ rfl rfl α.1)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · intro d U g hg
    obtain ⟨q, rfl⟩ := simplex_op U
    obtain ⟨α, p, rfl, hsum⟩ := cover_S' i₁ hs₁ g
    have e : (φS i₂ hs₂ _ _ (α.map (cmap hpb))).app _
        ((βC i₁ hs₁ i₂ hs₂ j k hsq hpb x y _ _ rfl rfl α).app _ p) =
        (FH i₁ hs₁ i₂ hs₂ j k hsq x y).app _ ((φS i₁ hs₁ x y α).app (op (SimplexCategory.mk q)) p) :=
      congrArg (fun f => f.app (op (SimplexCategory.mk q)) p)
        ((βC_φS hs₁ hs₂ j hsq hpb x y _ _ rfl rfl α).trans (by rw [castH_rfl, Category.comp_id]))
    change μH i₂ hs₂ ((FH i₁ hs₁ i₂ hs₂ j k hsq x y).app _ ((φS i₁ hs₁ x y α).app _ p)) < d
    rw [← e]
    have h1 := (muS_φS_le i₂ hs₂ _ _ (α.map (cmap hpb))
      ((βC i₁ hs₁ i₂ hs₂ j k hsq hpb x y _ _ rfl rfl α).app _ p)).1
    rw [sumM_map] at h1
    have h2 : μH i₁ hs₁ ((φS i₁ hs₁ x y α).app _ p) < d := hg
    omega
  · rintro d ⟨α, rfl⟩ n _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := simplex_op n
    exact lt_of_le_of_lt (muS_φS_le i₁ hs₁ x y α p).1 (Nat.lt_succ_self _)
  · rintro d ⟨α, rfl⟩ n _ ⟨p, rfl⟩
    obtain ⟨q, rfl⟩ := simplex_op n
    exact lt_of_le_of_lt ((muS_φS_le i₂ hs₂ _ _ (α.map (cmap hpb)) p).1.trans
      (sumM_map hpb α).le) (Nat.lt_succ_self _)
  · intro d n s hs'
    obtain ⟨q, rfl⟩ := simplex_op n
    obtain ⟨α, p, hp, hsum⟩ := cover_S' i₁ hs₁ s
    rcases Nat.lt_or_ge (μH i₁ hs₁ s) d with h | h
    · exact Or.inl h
    · have h' : μH i₁ hs₁ s < d + 1 := hs'
      exact Or.inr ⟨⟨α, by omega⟩, p, hp⟩
  · intro d n s hs'
    obtain ⟨q, rfl⟩ := simplex_op n
    obtain ⟨α₂, p, hp, hsum⟩ := cover_S' i₂ hs₂ s
    obtain ⟨α, rfl⟩ := list_map_surj (cmap_surjective j hsq hpb hcov) α₂
    rw [sumM_map] at hsum
    rcases Nat.lt_or_ge (μH i₂ hs₂ s) d with h | h
    · exact Or.inl h
    · have h' : μH i₂ hs₂ s < d + 1 := hs'
      exact Or.inr ⟨⟨α, by omega⟩, p, hp⟩
  · rintro d ⟨α, rfl⟩ n p
    obtain ⟨q, rfl⟩ := simplex_op n
    exact (muS_φS_le i₁ hs₁ x y α p).2.symm
  · rintro d ⟨α, rfl⟩ n p
    obtain ⟨q, rfl⟩ := simplex_op n
    have h := (muS_φS_le i₂ hs₂ _ _ (α.map (cmap hpb)) p).2
    rw [sumM_map] at h
    exact h.symm
  · rintro d ⟨α, hα⟩ ⟨α', hα'⟩ n p p' hp hp' h
    obtain ⟨q, rfl⟩ := simplex_op n
    obtain ⟨e, he⟩ := inj_S i₁ hs₁ x y α α' p p' hp hp' h
    subst e
    exact ⟨rfl, he⟩
  · rintro d ⟨α, hα⟩ ⟨α', hα'⟩ n p p' hp hp' h
    obtain ⟨q, rfl⟩ := simplex_op n
    obtain ⟨e, he⟩ := inj_S i₂ hs₂ _ _ (α.map (cmap hpb)) (α'.map (cmap hpb)) p p' hp hp' h
    obtain rfl := (List.map_injective_iff.2 (cmap_injective hpb)) e
    exact ⟨rfl, he⟩

include hcov hpb in
/-- **The two-pair cube comparison**: for a square of monomorphisms bijective on vertices whose
cells correspond (`hpb`, `hcov`), `S(𝔖 k) : S(𝔖K₁, 𝔖L₁) ⥤ S(𝔖K₂, 𝔖L₂)` is homwise weak as soon
as the total localization `S(𝔖 j) : S(𝔖L₁, all) ⥤ S(𝔖L₂, all)` is. -/
theorem sMap_sq_weak
    (hstar : ∀ a b : SCatM (TotalMarkingReduction.tot L₁), SSetW.IsWeakEquivalence ((sj j).map a b))
    (a b : SCatM (markL i₁ hs₁)) :
    SSetW.IsWeakEquivalence ((sk i₁ hs₁ i₂ hs₂ j k hsq).map a b) :=
  FH_weak hs₁ hs₂ j hsq hpb (@fun _ _ _ _ hx hy => vF_weak i₁ hs₁ i₂ hs₂ j k hsq hstar hx hy) hcov
    (dv (q := 0) a) (dv (q := 0) b)

end Main

end StableAdams.GammaSpaceHomotopyTheory.TwoPairCubeComparison
