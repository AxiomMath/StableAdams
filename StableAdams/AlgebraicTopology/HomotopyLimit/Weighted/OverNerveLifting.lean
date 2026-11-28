module

public import StableAdams.AlgebraicTopology.HomotopyLimit.Weighted.OverNerveSimplices
public import Mathlib.AlgebraicTopology.SimplicialSet.Skeleton
public import Mathlib.CategoryTheory.Limits.Shapes.Pullback.PullbackObjObj
public import StableAdams.AlgebraicTopology.HomotopyLimit.BousfieldKan.Basic
import Mathlib.Tactic.Lemma
import Mathlib.Tactic.TypeStar

@[expose] public section

/-!
# Lifting against homotopy limits: the cellular structure of `N(J/–)`

Let `i : K ⟶ L` be a map of simplicial sets and `p : E ⟶ B` a map of `J`-diagrams such that each
`p_a` has the right lifting property against the pushout-products `∂Δ[d] □ i`. Then every square

```
N(J/–) ⊗ K ──u──> E
     │            │ p
N(J/–) ⊗ L ──v──> B
```

of `J`-diagrams has a diagonal (`exists_lift`). The diagonal is built over the skeleta
`Sk_d N(J/j)` (`Stage`). The nondegenerate `d`-simplices of `N(J/j)` are
`Over.map f (topLift c)` with `c` a chain in `J` (`eq_map_app_topLift`, `nonDegenerate_topLift`,
`nonDegenerate_of_topLift`). One lifting problem is solved
per chain `c` (`cellLift`), and transported along `Over.map f`. The result is natural in `j` by
construction, and is glued with Mathlib's skeleton pushout squares.
-/

noncomputable section

universe w v₁ u₁ u

open CategoryTheory Limits MonoidalCategory Opposite Simplicial SSet

namespace StableAdams.EtaleHomotopyType

namespace HoLim

namespace Lift

variable {J : Type u₁} [Category.{v₁} J]

/-- The nerve `N(J/j)`. -/
abbrev Nv (j : J) : SSet.{max u₁ v₁ w} := (overNerve.{w} J).obj j

/-- The empty subcomplex inclusion, whose relative skeleta are the skeleta. -/
abbrev i₀ (j : J) : ((⊥ : (Nv.{w} j).Subcomplex) : SSet) ⟶ Nv.{w} j :=
  (⊥ : (Nv.{w} j).Subcomplex).ι

/-- The `d`-skeleton of `N(J/j)`. -/
abbrev Sk (d : ℕ) (j : J) : (Nv.{w} j).Subcomplex := skeletonOfMono (i₀.{w} j) d

lemma Sk_eq (d : ℕ) (j : J) : Sk.{w} d j = (Nv.{w} j).skeleton d := by
  simp [Sk, skeletonOfMono, Subfunctor.range_ι]

lemma skeleton_le_preimage {X Y : SSet.{u}} (f : X ⟶ Y) (n : ℕ) :
    X.skeleton n ≤ (Y.skeleton n).preimage f := by
  change (⨆ (k : Fin n) (x : X.nonDegenerate k), Subcomplex.ofSimplex x.1) ≤ _
  refine iSup_le fun k => iSup_le fun x => ?_
  rw [Subcomplex.ofSimplex_le_iff]
  exact Y.mem_skeleton _ k.2

lemma Sk_le (d : ℕ) {j j' : J} (g : j ⟶ j') :
    Sk.{w} d j ≤ (Sk.{w} d j').preimage ((overNerve.{w} J).map g) := by
  rw [Sk_eq, Sk_eq]; exact skeleton_le_preimage _ _

/-- The map of skeleta induced by `g : j ⟶ j'`. -/
def skMap (d : ℕ) {j j' : J} (g : j ⟶ j') : (Sk.{w} d j : SSet) ⟶ (Sk.{w} d j' : SSet) :=
  Subcomplex.lift ((Sk.{w} d j).ι ≫ (overNerve.{w} J).map g) (by
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff]
    exact Sk_le d g)

@[reassoc (attr := simp)]
lemma skMap_ι (d : ℕ) {j j' : J} (g : j ⟶ j') :
    skMap.{w} d g ≫ (Sk.{w} d j').ι = (Sk.{w} d j).ι ≫ (overNerve.{w} J).map g := rfl

lemma overNerve_map_app {j j' : J} (g : j ⟶ j') {n : SimplexCategoryᵒᵖ}
    (ρ : (Nv.{w} j).obj n) :
    ((overNerve.{w} J).map g).app n ρ = ULift.up (ρ.down ⋙ Over.map g) := rfl

/-- A simplex of `N(J/j)` is the image of the canonical lift of its underlying chain. -/
lemma eq_map_app_topLift {j : J} {d : ℕ} (ρ : (Nv.{w} j) _⦋d⦌) :
    ρ = ((overNerve.{w} J).map (top ρ.down)).app _
      (ULift.up (topLift (forgetC ρ.down)) : (Nv.{w} _) _⦋d⦌) :=
  ULift.ext (eq_map_topLift ρ.down)

lemma nonDegenerate_topLift {j : J} {d : ℕ} (ρ : (Nv.{w} j) _⦋d⦌)
    (hρ : ρ ∈ (Nv.{w} j).nonDegenerate d) :
    (ULift.up (topLift (forgetC ρ.down)) : (Nv.{w} ((forgetC ρ.down).obj (Fin.last d))) _⦋d⦌) ∈
      (Nv.{w} _).nonDegenerate d := by
  intro h
  apply hρ
  rw [eq_map_app_topLift ρ]
  exact degenerate_app_apply h _

lemma nonDegenerate_of_topLift {j : J} {d : ℕ} (σ : (Nv.{w} j) _⦋d⦌)
    (hσ : (ULift.up (topLift (forgetC σ.down)) :
      (Nv.{w} ((forgetC σ.down).obj (Fin.last d))) _⦋d⦌) ∈ (Nv.{w} _).nonDegenerate d) :
    σ ∈ (Nv.{w} j).nonDegenerate d := by
  intro h
  apply hσ
  have h := (ulift_mem_degenerate_iff.{max u₁ v₁, w} (X := nerve (Over j)) σ).mp h
  refine (ulift_mem_degenerate_iff.{max u₁ v₁, w}
    (X := nerve (Over ((forgetC σ.down).obj (Fin.last d)))) _).mpr ?_
  apply topLift_mem_degenerate
  obtain _ | n := d
  · obtain ⟨a, ha, -⟩ := h; exact absurd ha (Nat.not_lt_zero a)
  rw [SSet.degenerate_eq_iUnion_range_σ] at h ⊢
  obtain ⟨k, y, hy⟩ := Set.mem_iUnion.mp h
  refine Set.mem_iUnion.mpr ⟨k, y ⋙ Over.forget j, ?_⟩
  change (SimplexCategory.toCat.map (SimplexCategory.σ k)).toFunctor ⋙ y ⋙ Over.forget j = _
  rw [← hy]
  rfl

/-! ### Maps out of empty simplicial sets -/

/-- The map out of a simplicial set without simplices. -/
def fromEmpty {X Y : SSet.{u}} (h : ∀ n, X.obj n → False) : X ⟶ Y where
  app n := TypeCat.ofHom fun x => (h n x).elim
  naturality _ _ _ := by ext x; exact (h _ x).elim

lemma hom_ext_of_empty {X Y : SSet.{u}} (h : ∀ n, X.obj n → False) (f g : X ⟶ Y) : f = g := by
  ext n x; exact (h n x).elim

lemma Sk_zero_empty (j : J) (n : SimplexCategoryᵒᵖ) (x : (Sk.{w} 0 j : SSet).obj n) : False := by
  obtain ⟨y, hy⟩ := x
  have : y ∈ (Sk.{w} 0 j).obj n := hy
  rw [Sk_eq, skeleton_zero] at this
  exact this

lemma Sk_zero_tensor_empty (j : J) (X : SSet.{max u₁ v₁ w}) (n : SimplexCategoryᵒᵖ)
    (x : ((Sk.{w} 0 j : SSet) ⊗ X).obj n) : False :=
  Sk_zero_empty j n x.1

/-! ### Stages of the lift -/

variable {K L : SSet.{max u₁ v₁ w}} (i : K ⟶ L) {E B : J ⥤ SSet.{max u₁ v₁ w}} (p : E ⟶ B)
  (u : overNerve.{w} J ⋙ tensorRight K ⟶ E) (v : overNerve.{w} J ⋙ tensorRight L ⟶ B)

/-- A lift defined on the `d`-skeleta, natural in `j`, compatible with `u` and `v`. -/
structure Stage (d : ℕ) where
  /-- the partial lift -/
  W : ∀ j, (Sk.{w} d j : SSet) ⊗ L ⟶ E.obj j
  nat : ∀ {j j' : J} (g : j ⟶ j'), (skMap.{w} d g ▷ L) ≫ W j' = W j ≫ E.map g
  hu : ∀ j, ((Sk.{w} d j : SSet) ◁ i) ≫ W j = ((Sk.{w} d j).ι ▷ K) ≫ u.app j
  hv : ∀ j, W j ≫ p.app j = ((Sk.{w} d j).ι ▷ L) ≫ v.app j

/-- The empty stage. -/
def stage₀ : Stage.{w, v₁, u₁} i p u v 0 where
  W j := fromEmpty (Sk_zero_tensor_empty j L)
  nat _ := hom_ext_of_empty (Sk_zero_tensor_empty _ L) _ _
  hu j := hom_ext_of_empty (Sk_zero_tensor_empty j K) _ _
  hv j := hom_ext_of_empty (Sk_zero_tensor_empty j L) _ _

/-! ### The cell lifting problems -/

open relativeCellComplexOfMono

/-- The cell of `N(J/a)` given by the canonical lift of a chain ending at `a`. -/
def cellOf {d : ℕ} (c : ComposableArrows J d)
    (hc : (ULift.up (topLift c) : (Nv.{w} (c.obj (Fin.last d))) _⦋d⦌) ∈ (Nv.{w} _).nonDegenerate d) :
    Cell (i₀.{w} (c.obj (Fin.last d))) d where
  simplex := ULift.up (topLift c)
  nonDegenerate := hc
  notMem := by
    rintro ⟨x, -⟩
    exact x.2

/-- The boundary of a cell, in the skeleton. -/
def cellBd {j : J} {d : ℕ} (ρ : Cell (i₀.{w} j) d) : (∂Δ[d] : SSet) ⟶ (Sk.{w} d j : SSet) :=
  Subcomplex.lift (∂Δ[d].ι ≫ ρ.map) (by
    rw [← Subcomplex.image_eq_range, Subcomplex.image_le_iff, Cell.preimage_map])

@[reassoc (attr := simp)]
lemma cellBd_ι {j : J} {d : ℕ} (ρ : Cell (i₀.{w} j) d) :
    cellBd ρ ≫ (Sk.{w} d j).ι = ∂Δ[d].ι ≫ ρ.map := rfl

/-- The pushout-product `∂Δ[d] □ i`. -/
abbrev sqC (d : ℕ) := Functor.PushoutObjObj.ofHasPushout (curriedTensor SSet.{max u₁ v₁ w})
  (∂Δ[d] : (Δ[d] : SSet.{max u₁ v₁ w}).Subcomplex).ι i

variable {i p u v}

section cell

variable {d : ℕ} (st : Stage.{w, v₁, u₁} i p u v d) {a : J} (ρ : Cell (i₀.{w} a) d)

/-- The top map of the lifting problem for a cell. -/
def cellTop : (sqC.{w, v₁, u₁} i d).pt ⟶ E.obj a :=
  (sqC.{w, v₁, u₁} i d).isPushout.desc ((ρ.map ▷ K) ≫ u.app a) ((cellBd ρ ▷ L) ≫ st.W a) (by
    change (∂Δ[d].ι ▷ K) ≫ (ρ.map ▷ K) ≫ u.app a =
      ((∂Δ[d] : SSet) ◁ i) ≫ (cellBd ρ ▷ L) ≫ st.W a
    rw [whisker_exchange_assoc, st.hu, ← comp_whiskerRight_assoc (cellBd ρ), cellBd_ι,
      comp_whiskerRight_assoc])

lemma inl_cellTop : (sqC.{w, v₁, u₁} i d).inl ≫ cellTop st ρ = (ρ.map ▷ K) ≫ u.app a :=
  (sqC.{w, v₁, u₁} i d).isPushout.inl_desc _ _ _

lemma inr_cellTop : (sqC.{w, v₁, u₁} i d).inr ≫ cellTop st ρ = (cellBd ρ ▷ L) ≫ st.W a :=
  (sqC.{w, v₁, u₁} i d).isPushout.inr_desc _ _ _

variable (huv : ∀ j, u.app j ≫ p.app j = (Nv.{w} j ◁ i) ≫ v.app j)

include huv in
lemma cellSq : CommSq (cellTop st ρ) (sqC.{w, v₁, u₁} i d).ι (p.app a) ((ρ.map ▷ L) ≫ v.app a) := by
  constructor
  apply (sqC.{w, v₁, u₁} i d).isPushout.hom_ext
  · rw [reassoc_of% inl_cellTop, (sqC.{w, v₁, u₁} i d).inl_ι_assoc]
    change (ρ.map ▷ K) ≫ u.app a ≫ p.app a = (Δ[d] ◁ i) ≫ (ρ.map ▷ L) ≫ v.app a
    rw [huv, ← whisker_exchange_assoc]
  · rw [reassoc_of% inr_cellTop, (sqC.{w, v₁, u₁} i d).inr_ι_assoc, st.hv]
    change (cellBd ρ ▷ L) ≫ (Sk.{w} d a).ι ▷ L ≫ v.app a = (∂Δ[d].ι ▷ L) ≫ (ρ.map ▷ L) ≫ v.app a
    rw [← comp_whiskerRight_assoc, cellBd_ι, comp_whiskerRight_assoc]

variable (hp : ∀ (a : J) (d : ℕ), HasLiftingProperty (sqC.{w, v₁, u₁} i d).ι (p.app a))

include hp in
/-- **The lift over a cell.** -/
def cellLift : Δ[d] ⊗ L ⟶ E.obj a :=
  have := hp a d
  (cellSq st ρ huv).lift

include hp in
lemma cellLift_fac_left : (sqC.{w, v₁, u₁} i d).ι ≫ cellLift st ρ huv hp = cellTop st ρ :=
  have := hp a d
  (cellSq st ρ huv).fac_left

include hp in
lemma cellLift_fac_right : cellLift st ρ huv hp ≫ p.app a = (ρ.map ▷ L) ≫ v.app a :=
  have := hp a d
  (cellSq st ρ huv).fac_right

include hp in
lemma whiskerLeft_cellLift : (Δ[d] ◁ i) ≫ cellLift st ρ huv hp = (ρ.map ▷ K) ≫ u.app a := by
  have h : (sqC.{w, v₁, u₁} i d).inl ≫ (sqC.{w, v₁, u₁} i d).ι = Δ[d] ◁ i :=
    (sqC.{w, v₁, u₁} i d).inl_ι
  rw [← h, Category.assoc, cellLift_fac_left, inl_cellTop]

include hp in
lemma bd_cellLift : (∂Δ[d].ι ▷ L) ≫ cellLift st ρ huv hp = (cellBd ρ ▷ L) ≫ st.W a := by
  have h : (sqC.{w, v₁, u₁} i d).inr ≫ (sqC.{w, v₁, u₁} i d).ι = ∂Δ[d].ι ▷ L :=
    (sqC.{w, v₁, u₁} i d).inr_ι
  rw [← h, Category.assoc, cellLift_fac_left, inr_cellTop]

end cell

/-! ### Coproducts after tensoring -/

lemma sigma_tensor_hom_ext {ι : Type*} (X : ι → SSet.{u}) (Y Z : SSet.{u}) [HasCoproduct X]
    [PreservesColimit (Discrete.functor X) (tensorRight Y)] {f g : (∐ X) ⊗ Y ⟶ Z}
    (h : ∀ c, (Sigma.ι X c ▷ Y) ≫ f = (Sigma.ι X c ▷ Y) ≫ g) : f = g :=
  (isColimitOfPreserves (tensorRight Y) (colimit.isColimit (Discrete.functor X))).hom_ext
    (fun ⟨c⟩ => h c)

/-- Maps out of `(∐ X) ⊗ Y` from maps out of the `X c ⊗ Y`. -/
def sigmaTensorDesc {ι : Type*} (X : ι → SSet.{u}) (Y Z : SSet.{u}) [HasCoproduct X]
    [PreservesColimit (Discrete.functor X) (tensorRight Y)] (φ : ∀ c, X c ⊗ Y ⟶ Z) :
    (∐ X) ⊗ Y ⟶ Z :=
  (isColimitOfPreserves (tensorRight Y) (colimit.isColimit (Discrete.functor X))).desc
    { pt := Z, ι := Discrete.natTrans fun c => φ c.as }

@[reassoc (attr := simp)]
lemma ι_sigmaTensorDesc {ι : Type*} (X : ι → SSet.{u}) (Y Z : SSet.{u}) [HasCoproduct X]
    [PreservesColimit (Discrete.functor X) (tensorRight Y)] (φ : ∀ c, X c ⊗ Y ⟶ Z) (c : ι) :
    (Sigma.ι X c ▷ Y) ≫ sigmaTensorDesc X Y Z φ = φ c :=
  (isColimitOfPreserves (tensorRight Y) (colimit.isColimit (Discrete.functor X))).fac
    { pt := Z, ι := Discrete.natTrans fun c => φ c.as } ⟨c⟩

/-! ### The inductive step -/

section step

variable {d : ℕ} (st : Stage.{w, v₁, u₁} i p u v d)
  (huv : ∀ j, u.app j ≫ p.app j = (Nv.{w} j ◁ i) ≫ v.app j)
  (hp : ∀ (a : J) (d : ℕ), HasLiftingProperty (sqC.{w, v₁, u₁} i d).ι (p.app a))

open relativeCellComplexOfMono

/-- The base cell of a cell of `N(J/j)`: the canonical lift of its underlying chain. -/
abbrev baseCell {j : J} (ρ : Cell (i₀.{w} j) d) :
    Cell (i₀.{w} ((forgetC ρ.simplex.down).obj (Fin.last d))) d :=
  cellOf (forgetC ρ.simplex.down) (nonDegenerate_topLift ρ.simplex ρ.nonDegenerate)

lemma cell_map_eq {j : J} (ρ : Cell (i₀.{w} j) d) :
    ρ.map = (baseCell ρ).map ≫ (overNerve.{w} J).map (top ρ.simplex.down) := by
  change yonedaEquiv.symm ρ.simplex = _
  rw [SSet.yonedaEquiv_symm_comp]
  exact congrArg yonedaEquiv.symm (eq_map_app_topLift ρ.simplex)

include huv hp in
/-- The lift over a cell of `N(J/j)`, transported from its base cell. -/
def cellMap {j : J} (ρ : Cell (i₀.{w} j) d) : Δ[d] ⊗ L ⟶ E.obj j :=
  cellLift st (baseCell ρ) huv hp ≫ E.map (top ρ.simplex.down)

/-- The tensored skeleton pushout. -/
lemma isPushoutT (j : J) (X : SSet.{max u₁ v₁ w}) :
    IsPushout (t (i₀.{w} j) d ▷ X) (l (i₀.{w} j) d ▷ X) (r (i₀.{w} j) d ▷ X)
      (b (i₀.{w} j) d ▷ X) :=
  (relativeCellComplexOfMono.isPushout (i₀.{w} j) d).map (tensorRight X)

lemma cellBd_eq {j : J} (ρ : Cell (i₀.{w} j) d) :
    cellBd ρ = cellBd (baseCell ρ) ≫ skMap.{w} d (top ρ.simplex.down) := by
  rw [← cancel_mono (Sk.{w} d j).ι, cellBd_ι, Category.assoc, skMap_ι, cellBd_ι_assoc,
    cell_map_eq]

include huv hp in
/-- The lift on the cells of `N(J/j)`. -/
def cellLeg (j : J) : sigmaStdSimplex (i₀.{w} j) d ⊗ L ⟶ E.obj j :=
  sigmaTensorDesc _ L _ fun ρ => cellMap st huv hp ρ

include huv hp in
lemma compat (j : J) :
    (t (i₀.{w} j) d ▷ L) ≫ st.W j = (l (i₀.{w} j) d ▷ L) ≫ cellLeg st huv hp j := by
  refine sigma_tensor_hom_ext _ L _ fun ρ => ?_
  have h0 : Sigma.ι (fun _ : Cell (i₀.{w} j) d => (∂Δ[d] : SSet)) ρ ≫ t (i₀.{w} j) d = cellBd ρ :=
    Sigma.ι_comp_desc _ _
  have h1 : (Sigma.ι (fun _ : Cell (i₀.{w} j) d => (∂Δ[d] : SSet)) ρ ▷ L) ≫
      (t (i₀.{w} j) d ▷ L) ≫ st.W j = (cellBd ρ ▷ L) ≫ st.W j := by
    rw [← comp_whiskerRight_assoc, h0]
  have h2 : (Sigma.ι (fun _ : Cell (i₀.{w} j) d => (∂Δ[d] : SSet)) ρ ▷ L) ≫
      (l (i₀.{w} j) d ▷ L) ≫ cellLeg st huv hp j = (∂Δ[d].ι ▷ L) ≫ cellMap st huv hp ρ := by
    rw [← comp_whiskerRight_assoc, Cell.ι_l, comp_whiskerRight_assoc, cellLeg,
      ι_sigmaTensorDesc]
  rw [h1, h2, cellMap, ← Category.assoc, bd_cellLift, cellBd_eq, comp_whiskerRight_assoc,
    st.nat, Category.assoc]

include huv hp in
/-- **The lift on the `(d+1)`-skeleton.** -/
def W' (j : J) : (Sk.{w} (d + 1) j : SSet) ⊗ L ⟶ E.obj j :=
  (isPushoutT j L).desc (st.W j) (cellLeg st huv hp j) (compat st huv hp j)

@[reassoc]
lemma r_W' (j : J) : (r (i₀.{w} j) d ▷ L) ≫ W' st huv hp j = st.W j :=
  (isPushoutT j L).inl_desc _ _ _

lemma cell_W' {j : J} (ρ : Cell (i₀.{w} j) d) :
    (ρ.ιSigmaStdSimplex ▷ L) ≫ (b (i₀.{w} j) d ▷ L) ≫ W' st huv hp j = cellMap st huv hp ρ := by
  rw [W', (isPushoutT j L).inr_desc, cellLeg, ι_sigmaTensorDesc]

@[reassoc]
lemma cell_W'' {j : J} (ρ : Cell (i₀.{w} j) d) :
    ((ρ.ιSigmaStdSimplex ≫ b (i₀.{w} j) d) ▷ L) ≫ W' st huv hp j = cellMap st huv hp ρ := by
  rw [comp_whiskerRight_assoc, cell_W']

lemma r_skMap {j j' : J} (g : j ⟶ j') :
    r (i₀.{w} j) d ≫ skMap.{w} (d + 1) g = skMap.{w} d g ≫ r (i₀.{w} j') d := by
  rw [← cancel_mono (Sk.{w} (d + 1) j').ι]
  simp [Category.assoc]

lemma r_ι (j : J) : r (i₀.{w} j) d ≫ (Sk.{w} (d + 1) j).ι = (Sk.{w} d j).ι := rfl

/-- The image of a cell under `g : j ⟶ j'`. -/
def cellImage {j j' : J} (ρ : Cell (i₀.{w} j) d) (g : j ⟶ j') : Cell (i₀.{w} j') d where
  simplex := ((overNerve.{w} J).map g).app _ ρ.simplex
  nonDegenerate := nonDegenerate_of_topLift _ (nonDegenerate_topLift ρ.simplex ρ.nonDegenerate)
  notMem := by
    rintro ⟨x, -⟩
    exact x.2

lemma cellImage_map {j j' : J} (ρ : Cell (i₀.{w} j) d) (g : j ⟶ j') :
    ρ.ιSigmaStdSimplex ≫ b (i₀.{w} j) d ≫ skMap.{w} (d + 1) g =
      (cellImage ρ g).ιSigmaStdSimplex ≫ b (i₀.{w} j') d := by
  rw [← cancel_mono (Sk.{w} (d + 1) j').ι, Category.assoc, Category.assoc, skMap_ι,
    Cell.ι_b_ι_assoc, Category.assoc, Cell.ι_b_ι]
  change yonedaEquiv.symm _ ≫ _ = yonedaEquiv.symm _
  rw [SSet.yonedaEquiv_symm_comp]
  rfl

lemma cellMap_image {j j' : J} (ρ : Cell (i₀.{w} j) d) (g : j ⟶ j') :
    cellMap st huv hp (cellImage ρ g) = cellMap st huv hp ρ ≫ E.map g := by
  change cellLift st (baseCell ρ) huv hp ≫ E.map (top ρ.simplex.down ≫ g) = _
  rw [E.map_comp, cellMap, Category.assoc]

/-- **The inductive step.** -/
def step : Stage.{w, v₁, u₁} i p u v (d + 1) where
  W := W' st huv hp
  nat {j j'} g := by
    apply (isPushoutT j L).hom_ext
    · rw [← comp_whiskerRight_assoc, r_skMap, comp_whiskerRight_assoc, r_W', st.nat,
        ← Category.assoc, r_W']
    · refine sigma_tensor_hom_ext _ L _ fun ρ => ?_
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
        cellImage_map, cell_W'', ← comp_whiskerRight_assoc, ← Category.assoc, cell_W'',
        cellMap_image]
  hu j := by
    apply (isPushoutT j K).hom_ext
    · rw [← whisker_exchange_assoc, r_W', st.hu, ← comp_whiskerRight_assoc, r_ι]
    · refine sigma_tensor_hom_ext _ K _ fun ρ => ?_
      rw [← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, ← whisker_exchange_assoc,
        cell_W'', cellMap, ← Category.assoc, whiskerLeft_cellLift, Category.assoc]
      have hn : ((overNerve.{w} J).map (top ρ.simplex.down) ▷ K) ≫ u.app j =
          u.app _ ≫ E.map (top ρ.simplex.down) := u.naturality (top ρ.simplex.down)
      rw [← hn, ← comp_whiskerRight_assoc, ← comp_whiskerRight_assoc, Category.assoc,
        Cell.ι_b_ι, cell_map_eq ρ]
  hv j := by
    apply (isPushoutT j L).hom_ext
    · rw [r_W'_assoc, st.hv, ← comp_whiskerRight_assoc, r_ι]
    · refine sigma_tensor_hom_ext _ L _ fun ρ => ?_
      rw [← comp_whiskerRight_assoc, cell_W''_assoc, cellMap, Category.assoc, p.naturality,
        ← Category.assoc, cellLift_fac_right, Category.assoc]
      have hn : ((overNerve.{w} J).map (top ρ.simplex.down) ▷ L) ≫ v.app j =
          v.app _ ≫ B.map (top ρ.simplex.down) := v.naturality (top ρ.simplex.down)
      rw [← hn, ← comp_whiskerRight_assoc]
      have e : (Sigma.ι (fun _ : Cell (i₀.{w} j) d => Δ[d]) ρ ▷ L) ≫ (b (i₀.{w} j) d ▷ L) ≫
          ((Sk.{w} (d + 1) j).ι ▷ L) = ρ.map ▷ L := by
        rw [← comp_whiskerRight, ← comp_whiskerRight, Cell.ι_b_ι]
      rw [reassoc_of% e, cell_map_eq ρ]

lemma step_r (j : J) : (r (i₀.{w} j) d ▷ L) ≫ (step st huv hp).W j = st.W j := r_W' st huv hp j

end step

/-! ### Assembly -/

section assembly

variable (huv : ∀ j, u.app j ≫ p.app j = (Nv.{w} j ◁ i) ≫ v.app j)
  (hp : ∀ (a : J) (d : ℕ), HasLiftingProperty (sqC.{w, v₁, u₁} i d).ι (p.app a))

/-- The stages of the lift. -/
def stages : ∀ d, Stage.{w, v₁, u₁} i p u v d
  | 0 => stage₀.{w} i p u v
  | d + 1 => step (stages d) huv hp

lemma stages_succ (d : ℕ) : stages huv hp (d + 1) = step (stages huv hp d) huv hp := rfl

attribute [irreducible] stages

lemma stages_restrict (j : J) {d d' : ℕ} (h : d ≤ d') :
    (Subcomplex.homOfLE ((skeletonOfMono (i₀.{w} j)).monotone h) ▷ L) ≫
      (stages huv hp d').W j = (stages huv hp d).W j := by
  induction h with
  | refl =>
    rw [show Subcomplex.homOfLE ((skeletonOfMono (i₀.{w} j)).monotone (le_refl d)) =
      𝟙 _ from rfl, id_whiskerRight, Category.id_comp]
  | @step d' h ih =>
    have e : Subcomplex.homOfLE ((skeletonOfMono (i₀.{w} j)).monotone (Nat.le_succ_of_le h)) =
        Subcomplex.homOfLE ((skeletonOfMono (i₀.{w} j)).monotone h) ≫
          relativeCellComplexOfMono.r (i₀.{w} j) d' := rfl
    rw [e, comp_whiskerRight_assoc, stages_succ, step_r, ih]

lemma W_app_nat (d : ℕ) (j : J) {n m : SimplexCategoryᵒᵖ} (f : n ⟶ m) (σ : (Nv.{w} j).obj n)
    (hσ : σ ∈ (Sk.{w} d j).obj n) (hσ' : (Nv.{w} j).map f σ ∈ (Sk.{w} d j).obj m) (x : L.obj n) :
    ((stages huv hp d).W j).app m
        (Prod.mk ⟨(Nv.{w} j).map f σ, hσ'⟩ (L.map f x) : (Sk.{w} d j : SSet).obj m × L.obj m) =
      (E.obj j).map f (((stages huv hp d).W j).app n
        (Prod.mk ⟨σ, hσ⟩ x : (Sk.{w} d j : SSet).obj n × L.obj n)) :=
  ConcreteCategory.congr_hom (((stages huv hp d).W j).naturality f)
    (Prod.mk ⟨σ, hσ⟩ x : (Sk.{w} d j : SSet).obj n × L.obj n)

lemma mem_Sk (j : J) (n : SimplexCategoryᵒᵖ) (σ : (Nv.{w} j).obj n) :
    σ ∈ (Sk.{w} (n.unop.len + 1) j).obj n := by
  obtain ⟨⟨k⟩⟩ := n
  rw [skeletonOfMono_obj_eq_top _ (Nat.lt_succ_self k)]
  trivial

/-- The value of a stage on a simplex. -/
def stageVal (d : ℕ) (j : J) {n : SimplexCategoryᵒᵖ} (σ : (Nv.{w} j).obj n)
    (hσ : σ ∈ (Sk.{w} d j).obj n) (x : L.obj n) : (E.obj j).obj n :=
  ((stages huv hp d).W j).app n (Prod.mk ⟨σ, hσ⟩ x : (Sk.{w} d j : SSet).obj n × L.obj n)

lemma stageVal_add (d k : ℕ) (j : J) {n : SimplexCategoryᵒᵖ} (σ : (Nv.{w} j).obj n)
    (hσ : σ ∈ (Sk.{w} d j).obj n) (hσ' : σ ∈ (Sk.{w} (d + k) j).obj n) (x : L.obj n) :
    stageVal huv hp (d + k) j σ hσ' x = stageVal huv hp d j σ hσ x := by
  have := congrArg (fun φ => (φ.app n)
    (Prod.mk ⟨σ, hσ⟩ x : (Sk.{w} d j : SSet).obj n × L.obj n))
    (stages_restrict huv hp j (Nat.le_add_right d k))
  exact this

lemma stageVal_indep (d d' : ℕ) (j : J) {n : SimplexCategoryᵒᵖ} (σ : (Nv.{w} j).obj n)
    (hσ : σ ∈ (Sk.{w} d j).obj n) (hσ' : σ ∈ (Sk.{w} d' j).obj n) (x : L.obj n) :
    stageVal huv hp d j σ hσ x = stageVal huv hp d' j σ hσ' x := by
  rcases le_total d d' with h | h
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact (stageVal_add huv hp d k j σ hσ hσ' x).symm
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le h
    exact stageVal_add huv hp d' k j σ hσ' hσ x

lemma W_app_natJ (d : ℕ) {j j' : J} (g : j ⟶ j') {n : SimplexCategoryᵒᵖ}
    (σ : (Nv.{w} j).obj n) (hσ : σ ∈ (Sk.{w} d j).obj n)
    (hσ' : ((overNerve.{w} J).map g).app n σ ∈ (Sk.{w} d j').obj n) (x : L.obj n) :
    stageVal huv hp d j' (((overNerve.{w} J).map g).app n σ) hσ' x =
      (E.map g).app n (stageVal huv hp d j σ hσ x) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((stages huv hp d).nat g) n)
    (Prod.mk ⟨σ, hσ⟩ x : (Sk.{w} d j : SSet).obj n × L.obj n)

lemma W_app_u (d : ℕ) (j : J) {n : SimplexCategoryᵒᵖ} (σ : (Nv.{w} j).obj n)
    (hσ : σ ∈ (Sk.{w} d j).obj n) (x : K.obj n) :
    stageVal huv hp d j σ hσ (i.app n x) = (u.app j).app n (Prod.mk σ x : (Nv.{w} j).obj n × K.obj n) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((stages huv hp d).hu j) n)
    (Prod.mk ⟨σ, hσ⟩ x : (Sk.{w} d j : SSet).obj n × K.obj n)

lemma W_app_v (d : ℕ) (j : J) {n : SimplexCategoryᵒᵖ} (σ : (Nv.{w} j).obj n)
    (hσ : σ ∈ (Sk.{w} d j).obj n) (x : L.obj n) :
    (p.app j).app n (stageVal huv hp d j σ hσ x) =
      (v.app j).app n (Prod.mk σ x : (Nv.{w} j).obj n × L.obj n) :=
  ConcreteCategory.congr_hom (NatTrans.congr_app ((stages huv hp d).hv j) n)
    (Prod.mk ⟨σ, hσ⟩ x : (Sk.{w} d j : SSet).obj n × L.obj n)

/-- **The lift.** -/
def liftMap : overNerve.{w} J ⋙ tensorRight L ⟶ E where
  app j :=
    { app := fun n => TypeCat.ofHom fun y =>
        stageVal huv hp (n.unop.len + 1) j y.1 (mem_Sk j n y.1) y.2
      naturality := fun n m f => by
        refine ConcreteCategory.hom_ext _ _ fun y => ?_
        have hσ : (Nv.{w} j).map f y.1 ∈ (Sk.{w} (n.unop.len + 1) j).obj m :=
          (Sk.{w} (n.unop.len + 1) j).map f (mem_Sk j n y.1)
        change stageVal huv hp (m.unop.len + 1) j ((Nv.{w} j).map f y.1) _ (L.map f y.2) =
          (E.obj j).map f (stageVal huv hp (n.unop.len + 1) j y.1 _ y.2)
        refine (stageVal_indep huv hp _ (n.unop.len + 1) j _ _ hσ _).trans ?_
        exact W_app_nat huv hp _ j f y.1 (mem_Sk j n y.1) hσ y.2 }
  naturality j j' g := by
    refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_)
    change stageVal huv hp (n.unop.len + 1) j' (((overNerve.{w} J).map g).app n y.1)
      (mem_Sk j' n _) y.2 = (E.map g).app n (stageVal huv hp (n.unop.len + 1) j y.1
        (mem_Sk j n y.1) y.2)
    exact W_app_natJ huv hp _ g y.1 _ _ y.2

lemma liftMap_u (j : J) : (Nv.{w} j ◁ i) ≫ (liftMap huv hp).app j = u.app j := by
  refine NatTrans.ext (funext fun n => ConcreteCategory.hom_ext _ _ fun y => ?_)
  change stageVal huv hp (n.unop.len + 1) j y.1 (mem_Sk j n y.1) (i.app n y.2) = _
  exact W_app_u huv hp _ j y.1 _ y.2

lemma liftMap_p : liftMap huv hp ≫ p = v := by
  refine NatTrans.ext (funext fun j => NatTrans.ext (funext fun n =>
    ConcreteCategory.hom_ext _ _ fun y => ?_))
  change (p.app j).app n (stageVal huv hp (n.unop.len + 1) j y.1 (mem_Sk j n y.1) y.2) = _
  exact W_app_v huv hp _ j y.1 _ y.2

end assembly

end Lift

open Lift in
/-- **Lifting against the Bousfield–Kan nerve diagram.** If `p : E ⟶ B` has, objectwise, the
right lifting property against all pushout-products `∂Δ[d] □ i`, then every square from
`N(J/–) ⊗ i` to `p` has a diagonal. -/
theorem exists_lift {J : Type u₁} [Category.{v₁} J] {K L : SSet.{max u₁ v₁ w}} (i : K ⟶ L)
    {E B : J ⥤ SSet.{max u₁ v₁ w}} (p : E ⟶ B)
    (hp : ∀ (a : J) (d : ℕ), HasLiftingProperty (sqC.{w, v₁, u₁} i d).ι (p.app a))
    (u : overNerve.{w} J ⋙ tensorRight K ⟶ E) (v : overNerve.{w} J ⋙ tensorRight L ⟶ B)
    (huv : ∀ j, u.app j ≫ p.app j = ((overNerve.{w} J).obj j ◁ i) ≫ v.app j) :
    ∃ W : overNerve.{w} J ⋙ tensorRight L ⟶ E,
      (∀ j, ((overNerve.{w} J).obj j ◁ i) ≫ W.app j = u.app j) ∧ W ≫ p = v :=
  ⟨liftMap huv hp, liftMap_u huv hp, liftMap_p huv hp⟩

end HoLim

end StableAdams.EtaleHomotopyType
