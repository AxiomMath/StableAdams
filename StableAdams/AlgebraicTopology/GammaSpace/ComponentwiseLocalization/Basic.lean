module

public import StableAdams.AlgebraicTopology.GammaSpace.Discrete
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Componentwise localization of a rank-graded Γ-space

Generic and strict. For a Γ-space `A` with a rank `r : A ⟶ Γ(M)` to the discrete Γ-space of a commutative monoid `M`,
and an arbitrary endofunctor `L` of simplicial sets with a natural unit `η : 𝟭 ⟶ L`:

* `rk r σ`: the rank of a simplex; it is constant along simplicial operators (`rk_map`) and is pushed forward along
  based maps (`rk_act`);
* **`fib r X v`**: the rank-`v` fibre of `A(X)`, a simplicial set; `fibMap r f v w h : fib r X v ⟶ fib r Y w` for
  `push f v = w`, functorial (`fibMap_id`, `fibMap_comp`);
* **`loc r L`**: the Γ-space `A_L` with `A_L(X)_K = {∗} ⊔ Σ_{v ≠ 0} L(fib r X v)_K`, based at `∗`, a based map `f`
  acting by `L(fibMap f)` on the components whose rank stays nonzero and collapsing the others to `∗`. Its rank grading
  is that of `A`: the rank set `M` is not changed, only the nonzero-rank components are replaced by their `L`-images,
  and the rank-zero part is the point;
* **`locRank r L : loc r L ⟶ Γ(M)`**, the rank of `A_L` (`∗ ↦ 0`, `(v, τ) ↦ v`);
* **`fibIncl`**, **`fibIso r L X v hv : L(fib r X v) ≅ fib (locRank r L) X v`** for `v ≠ 0`: the rank-`v` fibre of
  `A_L` is exactly `L` of the rank-`v` fibre of `A`; **`fibIncl_natural`**: compatible with every based map whose
  pushforward rank stays nonzero.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

variable {M : Type u} [AddCommMonoid M]

/-- The zero vector, the basepoint of `Mⁿ`. -/
abbrev zv (X : FinPt) : Vec M X := (ptVec M X).point

lemma push_zv {X Y : FinPt} (f : X ⟶ Y) : push f (zv (M := M) X) = zv Y :=
  ((pointedFunctor M).map f).map_point

lemma vec_zero_eq (v : Vec M (FinPt.of 0)) : v = zv _ :=
  Subtype.ext (funext fun s => by rw [Subsingleton.elim s 0, v.2]; rfl)

variable {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M)

/-! ### The rank of a simplex and the fibres -/

/-- The rank of a simplex. -/
def rk {X : FinPt} {K : SimplexCategoryᵒᵖ} (σ : (A.obj.obj X).obj K) : Vec M X :=
  ((r.hom.app X).app K).toFun σ

lemma rk_point (X : FinPt) (K : SimplexCategoryᵒᵖ) : rk r ((A.obj.obj X).obj K).point = zv X :=
  ((r.hom.app X).app K).map_point

lemma rk_map {X : FinPt} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (σ : (A.obj.obj X).obj K) :
    rk r (((A.obj.obj X).map θ).toFun σ) = rk r σ :=
  congrArg (fun φ => Pointed.Hom.toFun φ σ) ((r.hom.app X).naturality θ)

lemma rk_act {X Y : FinPt} (f : X ⟶ Y) {K : SimplexCategoryᵒᵖ} (σ : (A.obj.obj X).obj K) :
    rk r (A.act f K σ) = push f (rk r σ) :=
  congrArg (fun φ => Pointed.Hom.toFun (φ.app K) σ) (r.hom.naturality f)

/-- **The rank-`v` fibre of `A(X)`.** -/
def fib (X : FinPt) (v : Vec M X) : SSet.{u} where
  obj K := {σ : (A.obj.obj X).obj K // rk r σ = v}
  map θ := ↾fun σ => ⟨((A.obj.obj X).map θ).toFun σ.1, (rk_map r θ σ.1).trans σ.2⟩
  map_id K := by
    ext σ
    exact congrArg (fun φ => Pointed.Hom.toFun φ σ.1) ((A.obj.obj X).map_id K)
  map_comp θ θ' := by
    ext σ
    exact congrArg (fun φ => Pointed.Hom.toFun φ σ.1) ((A.obj.obj X).map_comp θ θ')

@[simp] lemma fib_map_val {X : FinPt} {v : Vec M X} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K')
    (σ : (fib r X v).obj K) : ((fib r X v).map θ σ).1 = ((A.obj.obj X).map θ).toFun σ.1 := rfl

/-- The action of a based map on fibres, with the target rank given with a proof. -/
def fibMap {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w : Vec M Y) (h : push f v = w) :
    fib r X v ⟶ fib r Y w where
  app K := ↾fun σ => ⟨A.act f K σ.1, (rk_act r f σ.1).trans (by rw [σ.2, h])⟩
  naturality K K' θ := by
    ext σ
    exact Subtype.ext (A.act_naturality f θ σ.1)

@[simp] lemma fibMap_val {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w : Vec M Y) (h : push f v = w)
    {K : SimplexCategoryᵒᵖ} (σ : (fib r X v).obj K) : ((fibMap r f v w h).app K σ).1 = A.act f K σ.1 := rfl

lemma fibMap_id {X : FinPt} (v : Vec M X) (h : push (𝟙 X) v = v) : fibMap r (𝟙 X) v v h = 𝟙 _ := by
  ext K σ
  exact Subtype.ext (A.act_id K σ.1)

lemma fibMap_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) (v : Vec M X) (w : Vec M Y) (z : Vec M Z)
    (h : push f v = w) (h' : push g w = z) (h'' : push (f ≫ g) v = z) :
    fibMap r (f ≫ g) v z h'' = fibMap r f v w h ≫ fibMap r g w z h' := by
  ext K σ
  exact Subtype.ext (A.act_comp f g K σ.1)

/-! ### The componentwise localization -/

variable (L : SSet.{u} ⥤ SSet.{u})

/-- The nonzero ranks. -/
abbrev NZ (X : FinPt) : Type u := {v : Vec M X // v ≠ zv X}

/-- The simplices of `A_L(X)` at level `K`: the basepoint, or a nonzero rank `v` with a simplex of `L(fib r X v)`. -/
abbrev Elt (X : FinPt) (K : SimplexCategoryᵒᵖ) : Type u :=
  Option (Σ v : NZ (M := M) X, (L.obj (fib r X v.1)).obj K)

/-- Simplicial operators on `A_L(X)`. -/
def eltMap {X : FinPt} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (e : Elt r L X K) : Elt r L X K' :=
  match e with
  | Option.none => Option.none
  | Option.some ⟨v, τ⟩ => Option.some ⟨v, (L.obj (fib r X v.1)).map θ τ⟩

/-- The value `A_L(X)`, a pointed simplicial set. -/
def locObj (X : FinPt) : PtSSet.{u} where
  obj K := { X := Elt r L X K, point := Option.none }
  map θ := { toFun := eltMap r L θ, map_point := rfl }
  map_id K := by
    refine Pointed.Hom.ext (funext fun e => ?_)
    rcases e with _ | ⟨v, τ⟩
    · rfl
    · change (some ⟨v, (L.obj (fib r X v.1)).map (𝟙 K) τ⟩ : Elt r L X K) = some ⟨v, τ⟩
      rw [Functor.map_id_apply]
  map_comp θ θ' := by
    refine Pointed.Hom.ext (funext fun e => ?_)
    rcases e with _ | ⟨v, τ⟩
    · rfl
    · change (some ⟨v, (L.obj (fib r X v.1)).map (θ ≫ θ') τ⟩ : Elt r L X _) =
        some ⟨v, (L.obj (fib r X v.1)).map θ' ((L.obj (fib r X v.1)).map θ τ)⟩
      rw [Functor.map_comp_apply]

/-- A localized simplex of nonzero rank `w`, produced from a fibre map with target rank `w`. -/
abbrev mkL {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w : Vec M Y) (h : push f v = w) (hw : w ≠ zv Y)
    {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) : Elt r L Y K :=
  some ⟨⟨w, hw⟩, (L.map (fibMap r f v w h)).app K τ⟩

lemma mkL_congr {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w w' : Vec M Y) (h : push f v = w) (h' : push f v = w')
    (hw : w ≠ zv Y) (hw' : w' ≠ zv Y) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) :
    mkL r L f v w h hw τ = mkL r L f v w' h' hw' τ := by
  subst h
  subst h'
  rfl

open Classical in
/-- The action of a based map on `A_L`. -/
def eltAct {X Y : FinPt} (f : X ⟶ Y) (K : SimplexCategoryᵒᵖ) (e : Elt r L X K) : Elt r L Y K :=
  match e with
  | Option.none => Option.none
  | Option.some ⟨v, τ⟩ => if h : push f v.1 = zv Y then Option.none else mkL r L f v.1 _ rfl h τ

lemma eltAct_some_of_eq {X Y : FinPt} (f : X ⟶ Y) {K : SimplexCategoryᵒᵖ} (v : NZ (M := M) X)
    (τ : (L.obj (fib r X v.1)).obj K) (h : push f v.1 = zv Y) : eltAct r L f K (some ⟨v, τ⟩) = none := by
  simp only [eltAct, h, ↓reduceDIte]

lemma eltAct_some_of_ne {X Y : FinPt} (f : X ⟶ Y) {K : SimplexCategoryᵒᵖ} (v : NZ (M := M) X)
    (τ : (L.obj (fib r X v.1)).obj K) (w : Vec M Y) (hw : push f v.1 = w) (h : w ≠ zv Y) :
    eltAct r L f K (some ⟨v, τ⟩) = mkL r L f v.1 w hw h τ := by
  have h' : push f v.1 ≠ zv Y := hw ▸ h
  simp only [eltAct, h', ↓reduceDIte]
  exact mkL_congr r L f v.1 _ _ rfl hw h' h τ

/-- The action of a based map, as a map of pointed simplicial sets. -/
def locMap {X Y : FinPt} (f : X ⟶ Y) : locObj r L X ⟶ locObj r L Y where
  app K := ⟨eltAct r L f K, rfl⟩
  naturality K K' θ := by
    refine Pointed.Hom.ext (funext fun e => ?_)
    rcases e with _ | ⟨v, τ⟩
    · rfl
    · change eltAct r L f K' (some ⟨v, (L.obj (fib r X v.1)).map θ τ⟩) =
        eltMap r L θ (eltAct r L f K (some ⟨v, τ⟩))
      by_cases h : push f v.1 = zv Y
      · rw [eltAct_some_of_eq r L f v _ h, eltAct_some_of_eq r L f v _ h]
        rfl
      · rw [eltAct_some_of_ne r L f v _ _ rfl h, eltAct_some_of_ne r L f v _ _ rfl h]
        change some _ = some _
        congr 2
        exact NatTrans.naturality_apply (L.map (fibMap r f v.1 _ rfl)) θ τ

lemma locMap_id (X : FinPt) : locMap r L (𝟙 X) = 𝟙 _ := by
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
  rcases e with _ | ⟨v, τ⟩
  · rfl
  · change eltAct r L (𝟙 X) K (some ⟨v, τ⟩) = some ⟨v, τ⟩
    rw [eltAct_some_of_ne r L (𝟙 X) v τ v.1 (push_id v.1) v.2]
    unfold mkL
    rw [fibMap_id, CategoryTheory.Functor.map_id]
    rfl

lemma locMap_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) :
    locMap r L (f ≫ g) = locMap r L f ≫ locMap r L g := by
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
  rcases e with _ | ⟨v, τ⟩
  · rfl
  · change eltAct r L (f ≫ g) K (some ⟨v, τ⟩) = eltAct r L g K (eltAct r L f K (some ⟨v, τ⟩))
    have hc := push_comp f g v.1
    by_cases hf : push f v.1 = zv Y
    · have hfg : push (f ≫ g) v.1 = zv Z := by rw [hc, hf, push_zv]
      rw [eltAct_some_of_eq r L _ v τ hfg, eltAct_some_of_eq r L f v τ hf]
      rfl
    · rw [eltAct_some_of_ne r L f v τ _ rfl hf]
      by_cases hg : push g (push f v.1) = zv Z
      · rw [eltAct_some_of_eq r L _ v τ (hc.trans hg)]
        exact (eltAct_some_of_eq r L g ⟨_, hf⟩ _ hg).symm
      · rw [eltAct_some_of_ne r L _ v τ _ hc hg, eltAct_some_of_ne r L g ⟨_, hf⟩ _ _ rfl hg]
        unfold mkL
        rw [fibMap_comp r f g v.1 _ _ rfl rfl hc, CategoryTheory.Functor.map_comp]
        rfl

/-- **The componentwise localization `A_L` of a rank-graded Γ-space.** -/
def loc : GammaSpace.{u} where
  obj :=
    { obj := locObj r L
      map := locMap r L
      map_id := locMap_id r L
      map_comp := locMap_comp r L }
  property K := ⟨fun a b => by
    rcases a with _ | ⟨⟨v, hv⟩, _⟩
    · rcases b with _ | ⟨⟨w, hw⟩, _⟩
      · rfl
      · exact absurd (vec_zero_eq w) hw
    · exact absurd (vec_zero_eq v) hv⟩

/-! ### The rank and the unit -/

/-- The rank of a localized simplex. -/
def eltRank {X : FinPt} {K : SimplexCategoryᵒᵖ} (e : Elt r L X K) : Vec M X :=
  match e with
  | Option.none => zv X
  | Option.some ⟨v, _⟩ => v.1

/-- **The rank of `A_L`.** -/
def locRank : loc r L ⟶ gammaSpace M where
  hom :=
    { app X :=
        { app K := ⟨eltRank r L, rfl⟩
          naturality K K' θ := by
            refine Pointed.Hom.ext (funext fun e => ?_)
            rcases e with _ | ⟨v, τ⟩ <;> rfl }
      naturality X Y f := by
        refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
        rcases e with _ | ⟨v, τ⟩
        · exact (push_zv f).symm
        · change eltRank r L (eltAct r L f K (some ⟨v, τ⟩)) = push f v.1
          by_cases h : push f v.1 = zv Y
          · rw [eltAct_some_of_eq r L f v τ h, h]
            rfl
          · rw [eltAct_some_of_ne r L f v τ _ rfl h]
            rfl }

lemma rk_locRank {X : FinPt} {K : SimplexCategoryᵒᵖ} (e : Elt r L X K) :
    rk (locRank r L) (A := loc r L) e = eltRank r L e := rfl

variable {L} (η : 𝟭 SSet.{u} ⟶ L)

/-- The unit on a simplex of rank `w`. -/
abbrev mkU {X : FinPt} {K : SimplexCategoryᵒᵖ} (σ : (A.obj.obj X).obj K) (w : Vec M X) (h : rk r σ = w)
    (hw : w ≠ zv X) : Elt r L X K :=
  some ⟨⟨w, hw⟩, (η.app (fib r X w)).app K ⟨σ, h⟩⟩

/-- The image of a fibre simplex under the localized fibre map. -/
lemma unit_fibMap {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w : Vec M Y) (h : push f v = w)
    {K : SimplexCategoryᵒᵖ} (σ : (fib r X v).obj K) :
    (L.map (fibMap r f v w h)).app K ((η.app (fib r X v)).app K σ) =
      (η.app (fib r Y w)).app K ((fibMap r f v w h).app K σ) :=
  (congrArg (fun φ => φ.app K σ) (η.naturality (fibMap r f v w h))).symm

/-! ### The fibres of the localized rank -/

variable (L)

/-- The inclusion of `L(fib r X v)` as the rank-`v` fibre of `A_L`. -/
def fibIncl (X : FinPt) (v : Vec M X) (hv : v ≠ zv X) : L.obj (fib r X v) ⟶ fib (locRank r L) X v where
  app _ := ↾fun τ => ⟨some ⟨⟨v, hv⟩, τ⟩, rfl⟩
  naturality _ _ _ := rfl

lemma fibIncl_bijective (X : FinPt) (v : Vec M X) (hv : v ≠ zv X) (K : SimplexCategoryᵒᵖ) :
    Function.Bijective ((fibIncl r L X v hv).app K) := by
  constructor
  · intro τ τ' h
    have h1 := congrArg Subtype.val h
    change (some ⟨⟨v, hv⟩, τ⟩ : Elt r L X K) = some ⟨⟨v, hv⟩, τ'⟩ at h1
    exact eq_of_heq (Sigma.mk.inj (Option.some.inj h1)).2
  · rintro ⟨e, he⟩
    rcases e with _ | ⟨⟨w, hw⟩, τ⟩
    · exact absurd he.symm hv
    · change w = v at he
      subst he
      exact ⟨τ, rfl⟩

instance (X : FinPt) (v : Vec M X) (hv : v ≠ zv X) : IsIso (fibIncl r L X v hv) := by
  have : ∀ K, IsIso ((fibIncl r L X v hv).app K) := fun K =>
    (isIso_iff_bijective _).2 (fibIncl_bijective r L X v hv K)
  exact NatIso.isIso_of_isIso_app _

/-- **The rank-`v` fibre of `A_L` is `L` of the rank-`v` fibre of `A`**, for every nonzero `v`. -/
def fibIso (X : FinPt) (v : Vec M X) (hv : v ≠ zv X) : L.obj (fib r X v) ≅ fib (locRank r L) X v :=
  asIso (fibIncl r L X v hv)

/-- **Naturality of the fibre identification** in every based map whose image rank is nonzero. -/
theorem fibIncl_natural {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w : Vec M Y) (h : push f v = w)
    (hv : v ≠ zv X) (hw : w ≠ zv Y) :
    fibIncl r L X v hv ≫ fibMap (locRank r L) f v w h = L.map (fibMap r f v w h) ≫ fibIncl r L Y w hw := by
  ext K τ
  refine Subtype.ext ?_
  change eltAct r L f K (some ⟨⟨v, hv⟩, τ⟩) = mkL r L f v w h hw τ
  exact eltAct_some_of_ne r L f ⟨v, hv⟩ τ w h hw

end StableAdams.AlgebraicPermutativeCategories.RankLocal
