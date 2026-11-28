module

public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.CommonPrefix
public import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Completion.PositiveRun
import Mathlib.Tactic.Lemma
import StableAdams.AlgebraicTopology.SimplicialCategory.BifibrantComparison.Roof.BackwardCrossing
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Ordinary input diagrams of a `- +^i - +^j -` hammock and their completions

Fix the stipulated
simplicial model data `D` on `M` and levels `r₁, r₂` (a level-`r` arrow `U → V` is an
`r`-simplex of `Map(U, V)`, `FixedWordRoofCompression.PosRun.QA r U V`). An *input* (`In`) records the ordinary
marked data of a hammock
`X ←a A_0 →f ⋯ →f A_i ←w B_0 →g ⋯ →g B_j ←b Y`
(bifibrant `A_l`, `B_l`; ordinary weak `a, w, b`; level-`r₁` prefix arrows `f`, level-`r₂`
suffix arrows `g`), and `In.Hom` its ordinary marked maps (weak vertical maps commuting with
everything).

* `fz`, `T`, `c`, `p`: the chosen functorial factorization `w = c p` (`c` trivial cofibration,
  `p` trivial fibration), with the maps `zMap` (strictly functorial);
* `run`: the positive prefix run `A_0 → ⋯ → A_i` over `t = p : T → A_i` (`StrongCotensorPrefixRefinement.Prefix.Run`) at
  `K = Δ[r₁]`, and `runHom` (strictly functorial);
* `st`: **the retained successive tensor completions of the positive suffix** starting from
  `c : B_0 → T = V_0`: `V_{l+1} = R(B_{l+1} ⊔_{B_l ⊗ K} V_l ⊗ K)` (`FixedWordRoofCompression.PosRun.complete`),
  legs `v_l : B_l → V_l` (trivial cofibrations), actual parameter arrows `G_l : V_l → V_{l+1}`
  with the tensor seam equation `v_l G_l = g_l v_{l+1}` (`G_seam`), all `V_l` bifibrant; maps
  `stM` natural and strictly functorial.
-/

open CategoryTheory Limits HomotopicalAlgebra MonoidalCategory Opposite Simplicial
  MorphismProperty

universe v u

noncomputable section

namespace StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input

open StableAdams.GammaSpaceHomotopyTheory.SimplicialModelFunctionComplex StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ParamSq StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.Hammock
open StableAdams.GammaSpaceHomotopyTheory.FixedWordRoofCompression.PosRun (QA dg oT tT oT_tT oT_injective oT_comp oT_tens_comp dg_comp dg_id Pre complete gC extend PreMap completeMap seam complete_ι_trivCof complete_W_cf gC_completeMap)
open StableAdams.GammaSpaceHomotopyTheory.StrongCotensorPrefixRefinement.Prefix (Run Prefix)

variable {M : Type u} [Category.{v} M] [ModelCategory M] [SimplicialCategory M]
  (D : SimplicialModelData M)

variable (M) in
/-- **An ordinary input diagram** of a `- +^i - +^j -` hammock from `X` to `Y`. -/
structure In (r₁ r₂ i j : ℕ) (X Y : M) where
  A : ℕ → M
  B : ℕ → M
  hA : ∀ l, l ≤ i → cfProperty M (A l)
  hB : ∀ l, l ≤ j → cfProperty M (B l)
  a : A 0 ⟶ X
  w : B 0 ⟶ A i
  b : Y ⟶ B j
  ha : weakEquivalences M a
  hw : weakEquivalences M w
  hb : weakEquivalences M b
  f : ∀ l, l < i → QA r₁ (A l) (A (l + 1))
  g : ∀ l, l < j → QA r₂ (B l) (B (l + 1))

variable {r₁ r₂ i j : ℕ} {X Y : M}

/-- **Ordinary marked maps** of input diagrams. -/
@[ext]
structure In.Hom (I I' : In M r₁ r₂ i j X Y) where
  αA : ∀ l, l ≤ i → (I.A l ⟶ I'.A l)
  αB : ∀ l, l ≤ j → (I.B l ⟶ I'.B l)
  wA : ∀ l (h : l ≤ i), weakEquivalences M (αA l h)
  wB : ∀ l (h : l ≤ j), weakEquivalences M (αB l h)
  sa : I.a = αA 0 (Nat.zero_le _) ≫ I'.a
  sw : I.w ≫ αA i le_rfl = αB 0 (Nat.zero_le _) ≫ I'.w
  sb : I.b ≫ αB j le_rfl = I'.b
  sf : ∀ l (h : l < i), I.f l h ≫ dg r₁ (αA (l + 1) h) = dg r₁ (αA l h.le) ≫ I'.f l h
  sg : ∀ l (h : l < j), I.g l h ≫ dg r₂ (αB (l + 1) h) = dg r₂ (αB l h.le) ≫ I'.g l h

namespace In

/-- The identity map. -/
def Hom.id (I : In M r₁ r₂ i j X Y) : Hom I I where
  αA _ _ := 𝟙 _
  αB _ _ := 𝟙 _
  wA _ _ := (weakEquivalences M).id_mem _
  wB _ _ := (weakEquivalences M).id_mem _
  sa := by simp
  sw := by simp
  sb := by simp
  sf _ _ := by rw [dg_id, dg_id, Category.comp_id, Category.id_comp]
  sg _ _ := by rw [dg_id, dg_id, Category.comp_id, Category.id_comp]

/-- The composite map. -/
def Hom.comp {I I' I'' : In M r₁ r₂ i j X Y} (φ : Hom I I') (ψ : Hom I' I'') : Hom I I'' where
  αA l h := φ.αA l h ≫ ψ.αA l h
  αB l h := φ.αB l h ≫ ψ.αB l h
  wA l h := (weakEquivalences M).comp_mem _ _ (φ.wA l h) (ψ.wA l h)
  wB l h := (weakEquivalences M).comp_mem _ _ (φ.wB l h) (ψ.wB l h)
  sa := by rw [φ.sa, ψ.sa, Category.assoc]
  sw := by rw [reassoc_of% φ.sw, ψ.sw, Category.assoc]
  sb := by rw [reassoc_of% φ.sb, ψ.sb]
  sf l h := by rw [dg_comp, reassoc_of% (φ.sf l h), ψ.sf l h, dg_comp, Category.assoc]
  sg l h := by rw [dg_comp, reassoc_of% (φ.sg l h), ψ.sg l h, dg_comp, Category.assoc]

instance : Category (In M r₁ r₂ i j X Y) where
  Hom := Hom
  id := Hom.id
  comp := Hom.comp
  id_comp _ := Hom.ext (funext fun _ => funext fun _ => Category.id_comp _)
    (funext fun _ => funext fun _ => Category.id_comp _)
  comp_id _ := Hom.ext (funext fun _ => funext fun _ => Category.comp_id _)
    (funext fun _ => funext fun _ => Category.comp_id _)
  assoc _ _ _ := Hom.ext (funext fun _ => funext fun _ => Category.assoc _ _ _)
    (funext fun _ => funext fun _ => Category.assoc _ _ _)

@[simp] lemma id_αA (I : In M r₁ r₂ i j X Y) (l : ℕ) (h : l ≤ i) :
    (𝟙 I : Hom I I).αA l h = 𝟙 _ := rfl
@[simp] lemma id_αB (I : In M r₁ r₂ i j X Y) (l : ℕ) (h : l ≤ j) :
    (𝟙 I : Hom I I).αB l h = 𝟙 _ := rfl
@[simp] lemma comp_αA {I I' I'' : In M r₁ r₂ i j X Y} (φ : I ⟶ I') (ψ : I' ⟶ I'') (l : ℕ)
    (h : l ≤ i) : (φ ≫ ψ : Hom I I'').αA l h = (φ : Hom I I').αA l h ≫ (ψ : Hom I' I'').αA l h :=
  rfl
@[simp] lemma comp_αB {I I' I'' : In M r₁ r₂ i j X Y} (φ : I ⟶ I') (ψ : I' ⟶ I'') (l : ℕ)
    (h : l ≤ j) : (φ ≫ ψ : Hom I I'').αB l h = (φ : Hom I I').αB l h ≫ (ψ : Hom I' I'').αB l h :=
  rfl

@[ext] lemma hom_ext {I I' : In M r₁ r₂ i j X Y} {φ ψ : I ⟶ I'}
    (hA : ∀ l h, (φ : Hom I I').αA l h = (ψ : Hom I I').αA l h)
    (hB : ∀ l h, (φ : Hom I I').αB l h = (ψ : Hom I I').αB l h) : φ = ψ :=
  Hom.ext (funext fun l => funext fun h => hA l h) (funext fun l => funext fun h => hB l h)

/-! ### The factorization of the central backward arrow -/

variable (I I' I'' : In M r₁ r₂ i j X Y)

/-- The chosen factorization `w = c p`. -/
abbrev fz := D.factTrivCof.factorizationData I.w

/-- The middle object `T`. -/
abbrev T : M := (fz D I).Z

/-- The trivial cofibration `c : B_0 → T`. -/
abbrev c : I.B 0 ⟶ T D I := (fz D I).i

/-- The fibration `p : T → A_i`. -/
abbrev p : T D I ⟶ I.A i := (fz D I).p

lemma c_p : c D I ≫ p D I = I.w := (fz D I).fac

lemma c_tc : trivialCofibrations M (c D I) := (fz D I).hi

lemma p_tf : trivialFibrations M (p D I) := by
  have hw : weakEquivalences M (c D I ≫ p D I) := by rw [c_p]; exact I.hw
  exact (mem_trivialFibrations_iff _).2 ⟨(fibration_iff _).2 (fz D I).hp,
    ⟨(weakEquivalences M).of_precomp _ _ (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (c_tc D I)) hw⟩⟩

lemma T_cf : cfProperty M (T D I) :=
  FixedWordRoofCompression.RC.cf_of_fact _ _ (I.hB 0 (Nat.zero_le _)) (I.hA i le_rfl) (fz D I).hi (fz D I).hp

variable {I I' I''}

/-- The arrow map of `w`. -/
def amap (φ : I ⟶ I') : CategoryTheory.Arrow.mk I.w ⟶ CategoryTheory.Arrow.mk I'.w :=
  Arrow.homMk' ((φ : Hom I I').αB 0 (Nat.zero_le _)) ((φ : Hom I I').αA i le_rfl)
    (φ : Hom I I').sw.symm

/-- The map of middle objects. -/
def zMap (φ : I ⟶ I') : T D I ⟶ T D I' := D.factTrivCof.mapZ (amap φ)

lemma c_zMap (φ : I ⟶ I') :
    c D I ≫ zMap D φ = (φ : Hom I I').αB 0 (Nat.zero_le _) ≫ c D I' :=
  D.factTrivCof.i_mapZ (amap φ)

lemma zMap_p (φ : I ⟶ I') : zMap D φ ≫ p D I' = p D I ≫ (φ : Hom I I').αA i le_rfl :=
  D.factTrivCof.mapZ_p (amap φ)

lemma zMap_id : zMap D (𝟙 I) = 𝟙 _ := by
  have : amap (𝟙 I) = 𝟙 (CategoryTheory.Arrow.mk I.w) := by ext <;> rfl
  rw [zMap, this]; exact D.factTrivCof.mapZ_id _

lemma zMap_comp (φ : I ⟶ I') (ψ : I' ⟶ I'') : zMap D (φ ≫ ψ) = zMap D φ ≫ zMap D ψ := by
  have : amap (φ ≫ ψ) = amap φ ≫ amap ψ := by ext <;> rfl
  rw [zMap, this]; exact D.factTrivCof.mapZ_comp _ _

lemma zMap_weak (φ : I ⟶ I') : weakEquivalences M (zMap D φ) := by
  have h : weakEquivalences M (c D I ≫ zMap D φ) := by
    rw [c_zMap]
    exact (weakEquivalences M).comp_mem _ _ ((φ : Hom I I').wB _ _)
      (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (c_tc D I'))
  exact (weakEquivalences M).of_precomp _ _ (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (c_tc D I)) h

/-! ### The prefix run -/

variable (I)

/-- **The positive prefix run** `A_0 → ⋯ → A_i` over `p : T → A_i`, at `K = Δ[r₁]`. -/
abbrev run : Run D Δ[r₁] i where
  A := I.A
  hA := I.hA
  f l h := tT D r₁ (I.f l h)
  T := T D I
  hT := T_cf D I
  t := p D I
  ht := p_tf D I

variable {I}

/-- The map of runs. -/
abbrev runHom (φ : I ⟶ I') : Run.Hom (run D I) (run D I') where
  α := (φ : Hom I I').αA
  wα := (φ : Hom I I').wA
  αT := zMap D φ
  wT := zMap_weak D φ
  hf l h := by
    apply oT_injective
    change oT D r₁ (tT D r₁ (I.f l h) ≫ _) = oT D r₁ (tensMap D _ Δ[r₁] ≫ tT D r₁ (I'.f l h))
    rw [oT_comp, oT_tT, oT_tens_comp, oT_tT]
    exact (φ : Hom I I').sf l h
  ht := (zMap_p D φ).symm

lemma runHom_ext {R R' : Run D Δ[r₁] i} {φ ψ : Run.Hom R R'} (hα : ∀ l h, φ.α l h = ψ.α l h)
    (hT : φ.αT = ψ.αT) : φ = ψ := by
  obtain ⟨α, _, αT, _, _, _⟩ := φ
  obtain ⟨α', _, αT', _, _, _⟩ := ψ
  have : α = α' := funext fun l => funext fun h => hα l h
  subst this
  simp only at hT
  subst hT
  rfl

lemma runHom_id : runHom D (𝟙 I) = Run.Hom.id (run D I) :=
  runHom_ext D (fun _ _ => rfl) (zMap_id D)

lemma runHom_comp (φ : I ⟶ I') (ψ : I' ⟶ I'') :
    runHom D (φ ≫ ψ) = (runHom D φ).comp (runHom D ψ) :=
  runHom_ext D (fun _ _ => rfl) (zMap_comp D φ ψ)

/-! ### The suffix tensor completions -/

variable (r₂) in
/-- A completed suffix state at `U`: the completed object, its leg and the accumulated
completed parameter arrow from `T`. -/
structure St (T U : M) where
  V : M
  v : U ⟶ V
  G : QA r₂ T V

/-- The pre-state of one completion step. -/
abbrev preS {T U U' : M} (s : St r₂ T U) (e : QA r₂ U U') : Pre r₂ T U' := ⟨U, s.V, s.v, e, s.G⟩

variable (I)

/-- **The successive tensor completions of a positive suffix** `B_0 → ⋯ → B_j`, starting from
`c : B_0 → T` (only the suffix data enter). -/
def stS {T₀ : M} (B : ℕ → M) (g : ∀ l, l < j → QA r₂ (B l) (B (l + 1))) (c₀ : B 0 ⟶ T₀)
    (l : ℕ) (hl : l ≤ j) : St r₂ T₀ (B l) :=
  match l, hl with
  | 0, _ => ⟨T₀, c₀, 𝟙 _⟩
  | l + 1, h => ⟨(complete D (preS (stS B g c₀ l (Nat.le_of_succ_le h)) (g l h))).W,
      (complete D (preS (stS B g c₀ l (Nat.le_of_succ_le h)) (g l h))).ι,
      (complete D (preS (stS B g c₀ l (Nat.le_of_succ_le h)) (g l h))).G⟩

/-- **The successive tensor completions of the suffix**, starting from `c : B_0 → T`. -/
abbrev st (l : ℕ) (hl : l ≤ j) : St r₂ (T D I) (I.B l) := stS D I.B I.g (c D I) l hl

/-- The completed objects `V_l`. -/
abbrev V (l : ℕ) (h : l ≤ j) : M := (st D I l h).V

/-- The legs `v_l : B_l → V_l`. -/
abbrev v (l : ℕ) (h : l ≤ j) : I.B l ⟶ V D I l h := (st D I l h).v

/-- The completed parameter arrows `G_l : V_l → V_{l+1}`. -/
abbrev G (l : ℕ) (h : l < j) : QA r₂ (V D I l h.le) (V D I (l + 1) h) :=
  gC D (preS (st D I l h.le) (I.g l h))

lemma V_zero : V D I 0 (Nat.zero_le _) = T D I := rfl

lemma v_zero : v D I 0 (Nat.zero_le _) = c D I := rfl

/-- **The tensor seam equation** `v_l G_l = g_l v_{l+1}`. -/
lemma G_seam (l : ℕ) (h : l < j) :
    dg r₂ (v D I l h.le) ≫ G D I l h = I.g l h ≫ dg r₂ (v D I (l + 1) h) :=
  seam (preS (st D I l h.le) (I.g l h))

lemma v_tc (l : ℕ) (hl : l ≤ j) : trivialCofibrations M (v D I l hl) :=
  match l, hl with
  | 0, _ => c_tc D I
  | l + 1, h => complete_ι_trivCof (preS (st D I l (Nat.le_of_succ_le h)) (I.g l h))
      (v_tc l (Nat.le_of_succ_le h))

lemma V_cf (l : ℕ) (hl : l ≤ j) : cfProperty M (V D I l hl) :=
  match l, hl with
  | 0, _ => T_cf D I
  | l + 1, h => complete_W_cf (preS (st D I l (Nat.le_of_succ_le h)) (I.g l h))
      (v_tc D I l (Nat.le_of_succ_le h)) (I.hB (l + 1) h).1

variable {I}

/-- The pre-state map of one completion step. -/
def preM {T₁ T₂ U₁ U₁' U₂ U₂' : M} {s : St r₂ T₁ U₁} {s' : St r₂ T₂ U₂} (β : T₁ ⟶ T₂)
    (y₁ : U₁ ⟶ U₂) (y₂ : U₁' ⟶ U₂')
    (m : s.V ⟶ s'.V) (hm : s.v ≫ m = y₁ ≫ s'.v) {e : QA r₂ U₁ U₁'} {e' : QA r₂ U₂ U₂'}
    (he : e ≫ dg r₂ y₂ = dg r₂ y₁ ≫ e') : PreMap β y₂ (preS s e) (preS s' e') where
  ξ := y₁
  Ψ := m
  hι := hm
  hF := he

/-- **The maps of completed suffixes**, with the leg equation. -/
def stM (φ : I ⟶ I') (l : ℕ) (hl : l ≤ j) :
    {m : V D I l hl ⟶ V D I' l hl // v D I l hl ≫ m = (φ : Hom I I').αB l hl ≫ v D I' l hl} :=
  match l, hl with
  | 0, _ => ⟨zMap D φ, c_zMap D φ⟩
  | l + 1, h => ⟨(completeMap D (preM (zMap D φ) ((φ : Hom I I').αB l (Nat.le_of_succ_le h))
        ((φ : Hom I I').αB (l + 1) h) (stM φ l (Nat.le_of_succ_le h)).1
        (stM φ l (Nat.le_of_succ_le h)).2 ((φ : Hom I I').sg l h))).Ψ,
      (completeMap D (preM (zMap D φ) _ _ _ (stM φ l (Nat.le_of_succ_le h)).2
        ((φ : Hom I I').sg l h))).hι⟩

lemma stM_succ (φ : I ⟶ I') (l : ℕ) (h : l < j) :
    (stM D φ (l + 1) h).1 = (completeMap D (preM (zMap D φ) ((φ : Hom I I').αB l h.le)
        ((φ : Hom I I').αB (l + 1) h) (stM D φ l h.le).1 (stM D φ l h.le).2
        ((φ : Hom I I').sg l h))).Ψ := rfl

/-- **Naturality of the completed parameter arrows.** -/
lemma G_stM (φ : I ⟶ I') (l : ℕ) (h : l < j) :
    G D I l h ≫ dg r₂ (stM D φ (l + 1) h).1 = dg r₂ (stM D φ l h.le).1 ≫ G D I' l h :=
  gC_completeMap _

lemma stM_weak (φ : I ⟶ I') (l : ℕ) (h : l ≤ j) : weakEquivalences M (stM D φ l h).1 := by
  have h2 : weakEquivalences M (v D I l h ≫ (stM D φ l h).1) := by
    rw [(stM D φ l h).2]
    exact (weakEquivalences M).comp_mem _ _ ((φ : Hom I I').wB l h)
      (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (v_tc D I' l h))
  exact (weakEquivalences M).of_precomp _ _ (ReducedFreeAlgebraMonad.MixedConv.we_of_tc (v_tc D I l h)) h2

/-- `completeMap` only depends on the vertical maps. -/
lemma completeMap_eq {V₁ V₁' Y₁ Y₁' : M} {β β' : V₁ ⟶ V₁'} {y : Y₁ ⟶ Y₁'} {p₁ : Pre r₂ V₁ Y₁}
    {p₁' : Pre r₂ V₁' Y₁'} (φ₁ : PreMap β y p₁ p₁') (φ₂ : PreMap β' y p₁ p₁') (h : φ₁.Ψ = φ₂.Ψ) :
    (completeMap D φ₁).Ψ = (completeMap D φ₂).Ψ := by
  change (SimplicialModelFunctionComplex.R D.factTrivCof).map _ = (SimplicialModelFunctionComplex.R D.factTrivCof).map _
  congr 1
  apply pushout.hom_ext
  · simp
  · simp [h]

lemma completeMap_id' {V₁ Y₁ : M} {β : V₁ ⟶ V₁} {p₁ : Pre r₂ V₁ Y₁}
    (φ₁ : PreMap β (𝟙 Y₁) p₁ p₁) (h : φ₁.Ψ = 𝟙 _) : (completeMap D φ₁).Ψ = 𝟙 _ := by
  change (SimplicialModelFunctionComplex.R D.factTrivCof).map _ = _
  rw [← (SimplicialModelFunctionComplex.R D.factTrivCof).map_id]
  congr 1
  apply pushout.hom_ext
  · simp
  · simp [h, FixedWordRoofCompression.PosRun.tensMap_id']

lemma completeMap_comp' {V₁ V₂ V₃ Y₁ Y₂ Y₃ : M} {β₁ : V₁ ⟶ V₂} {β₂ : V₂ ⟶ V₃} {β₃ : V₁ ⟶ V₃}
    {y₁ : Y₁ ⟶ Y₂} {y₂ : Y₂ ⟶ Y₃} {p₁ : Pre r₂ V₁ Y₁} {p₂ : Pre r₂ V₂ Y₂} {p₃ : Pre r₂ V₃ Y₃}
    (φ₁ : PreMap β₁ y₁ p₁ p₂) (φ₂ : PreMap β₂ y₂ p₂ p₃) (φ₃ : PreMap β₃ (y₁ ≫ y₂) p₁ p₃)
    (h : φ₃.Ψ = φ₁.Ψ ≫ φ₂.Ψ) :
    (completeMap D φ₃).Ψ = (completeMap D φ₁).Ψ ≫ (completeMap D φ₂).Ψ := by
  change (SimplicialModelFunctionComplex.R D.factTrivCof).map _ = (SimplicialModelFunctionComplex.R D.factTrivCof).map _ ≫
    (SimplicialModelFunctionComplex.R D.factTrivCof).map _
  rw [← (SimplicialModelFunctionComplex.R D.factTrivCof).map_comp]
  congr 1
  apply pushout.hom_ext
  · simp
  · simp [h, FixedWordRoofCompression.PosRun.tensMap_comp']

lemma stM_id (l : ℕ) (h : l ≤ j) : (stM D (𝟙 I) l h).1 = 𝟙 _ := by
  induction l with
  | zero => exact zMap_id D
  | succ l ih =>
    rw [stM_succ]
    exact completeMap_id' D _ (ih (Nat.le_of_succ_le h))

lemma stM_comp (φ : I ⟶ I') (ψ : I' ⟶ I'') (l : ℕ) (h : l ≤ j) :
    (stM D (φ ≫ ψ) l h).1 = (stM D φ l h).1 ≫ (stM D ψ l h).1 := by
  induction l with
  | zero => exact zMap_comp D φ ψ
  | succ l ih =>
    rw [stM_succ, stM_succ, stM_succ]
    exact completeMap_comp' D _ _ _ (ih (Nat.le_of_succ_le h))

end In

end StableAdams.GammaSpaceHomotopyTheory.BackwardIdentityInsertion.Input
