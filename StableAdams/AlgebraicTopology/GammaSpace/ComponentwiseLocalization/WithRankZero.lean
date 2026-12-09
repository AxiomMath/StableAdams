module

public import StableAdams.AlgebraicTopology.GammaSpace.ComponentwiseLocalization.Basic
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# The corrected componentwise localization: every rank fibre localized, including rank zero

`loc` collapses the rank-zero fibre to the point, which is wrong for
a virtual model such as `S⁻¹𝒰`, whose rank-zero fibre is a whole component. Here, for a rank-graded Γ-space
`r : A ⟶ Γ(M)` and any `L` with unit `η`:

* `ptS`, **`ptIncl X v h : ∗ ⟶ fib r X v`** (`v = 0`): the basepoint of the rank-zero fibre;
* **`IsPt v τ`**: `τ ∈ L(fib r X v)` lies in the image of `L(∗) ⟶ L(fib r X 0)` (only possible for `v = 0`); it is
  closed under simplicial operators (`isPt_map`) and under every based map (`isPt_act`);
* **`locV r L η`**: the Γ-space with `locV(X)_K = ⋁_v L(fib r X v)_K / L(∗)_K`: EVERY rank fibre, including rank
  zero, is replaced by its `L`-image, and only the image of `L` of the basepoint is collapsed. It is reduced because
  at arity `0` the fibre is the point (`isIso_ptIncl_zero`); the zero fibre is NOT collapsed at positive arity;
* **`locRankV`** (the rank, `M` unchanged), **`locUnitV`** (the componentwise unit `σ ↦ [rk σ, η σ]`) and the strict
  rank square **`locUnitV_rank`**.
-/

open CategoryTheory Opposite Simplicial StableAdams.GammaSpaceHomotopyTheory StableAdams.GammaSpaceHomotopyTheory.MonoidGamma

noncomputable section

namespace StableAdams.AlgebraicPermutativeCategories.RankLocal

universe u

variable {M : Type u} [AddCommMonoid M] {A : GammaSpace.{u}} (r : A ⟶ gammaSpace M)

/-- The point simplicial set. -/
abbrev ptS : SSet.{u} := (Functor.const SimplexCategoryᵒᵖ).obj PUnit.{u + 1}

lemma act_point {X Y : FinPt} (f : X ⟶ Y) (K : SimplexCategoryᵒᵖ) :
    A.act f K ((A.obj.obj X).obj K).point = ((A.obj.obj Y).obj K).point :=
  ((A.obj.map f).app K).map_point

/-- **The basepoint of the rank-zero fibre.** -/
def ptIncl (X : FinPt) (v : Vec M X) (h : v = zv X) : ptS ⟶ fib r X v where
  app K := ↾fun _ => ⟨((A.obj.obj X).obj K).point, (rk_point r X K).trans h.symm⟩
  naturality K K' θ := by
    ext x
    exact Subtype.ext ((A.obj.obj X).map θ).map_point.symm

lemma ptIncl_fibMap {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w : Vec M Y) (hw : push f v = w) (h : v = zv X)
    (h' : w = zv Y) : ptIncl r X v h ≫ fibMap r f v w hw = ptIncl r Y w h' := by
  ext K x
  exact Subtype.ext (act_point f K)

variable (L : SSet.{u} ⥤ SSet.{u})

/-- **`τ` lies in the image of `L` of the basepoint.** -/
def IsPt (X : FinPt) (v : Vec M X) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) : Prop :=
  ∃ (h : v = zv X) (y : (L.obj ptS).obj K), (L.map (ptIncl r X v h)).app K y = τ

lemma isPt_map {X : FinPt} {v : Vec M X} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') {τ : (L.obj (fib r X v)).obj K}
    (h : IsPt r L X v τ) : IsPt r L X v ((L.obj (fib r X v)).map θ τ) := by
  obtain ⟨h, y, rfl⟩ := h
  exact ⟨h, (L.obj ptS).map θ y, NatTrans.naturality_apply (L.map (ptIncl r X v h)) θ y⟩

lemma isPt_act {X Y : FinPt} (f : X ⟶ Y) {v : Vec M X} (w : Vec M Y) (hw : push f v = w)
    {K : SimplexCategoryᵒᵖ} {τ : (L.obj (fib r X v)).obj K} (h : IsPt r L X v τ) :
    IsPt r L Y w ((L.map (fibMap r f v w hw)).app K τ) := by
  obtain ⟨h, y, rfl⟩ := h
  have h' : w = zv Y := by rw [← hw, h, push_zv]
  refine ⟨h', y, ?_⟩
  rw [← ptIncl_fibMap r f v w hw h h', L.map_comp, NatTrans.comp_app_apply]

/-- The simplices of `locV(X)` at level `K`. -/
abbrev EltV (X : FinPt) (K : SimplexCategoryᵒᵖ) : Type u :=
  Option (Σ v : Vec M X, {τ : (L.obj (fib r X v)).obj K // ¬ IsPt r L X v τ})

open Classical in
/-- Normalization: a localized fibre simplex, collapsed to the basepoint when it lies in `L(∗)`. -/
def nrm (X : FinPt) (v : Vec M X) {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) : EltV r L X K :=
  if h : IsPt r L X v τ then none else some ⟨v, ⟨τ, h⟩⟩

lemma nrm_of_pt {X : FinPt} {v : Vec M X} {K : SimplexCategoryᵒᵖ} {τ : (L.obj (fib r X v)).obj K}
    (h : IsPt r L X v τ) : nrm r L X v τ = none := by
  simp only [nrm, h, ↓reduceDIte]

lemma nrm_of_not {X : FinPt} {v : Vec M X} {K : SimplexCategoryᵒᵖ} {τ : (L.obj (fib r X v)).obj K}
    (h : ¬ IsPt r L X v τ) : nrm r L X v τ = some ⟨v, ⟨τ, h⟩⟩ := by
  simp only [nrm, h, ↓reduceDIte]

/-- Simplicial operators on `locV(X)`. -/
def eltMapV {X : FinPt} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (e : EltV r L X K) : EltV r L X K' :=
  match e with
  | Option.none => Option.none
  | Option.some ⟨v, τ⟩ => nrm r L X v ((L.obj (fib r X v)).map θ τ.1)

lemma eltMapV_nrm {X : FinPt} {K K' : SimplexCategoryᵒᵖ} (θ : K ⟶ K') (v : Vec M X)
    (τ : (L.obj (fib r X v)).obj K) :
    eltMapV r L θ (nrm r L X v τ) = nrm r L X v ((L.obj (fib r X v)).map θ τ) := by
  by_cases h : IsPt r L X v τ
  · rw [nrm_of_pt r L h, nrm_of_pt r L (isPt_map r L θ h)]
    rfl
  · rw [nrm_of_not r L h]
    rfl

/-- The value `locV(X)`. -/
def locObjV (X : FinPt) : PtSSet.{u} where
  obj K := { X := EltV r L X K, point := Option.none }
  map θ := { toFun := eltMapV r L θ, map_point := rfl }
  map_id K := by
    refine Pointed.Hom.ext (funext fun e => ?_)
    rcases e with _ | ⟨v, τ⟩
    · rfl
    · change nrm r L X v ((L.obj (fib r X v)).map (𝟙 K) τ.1) = some ⟨v, τ⟩
      rw [Functor.map_id_apply, nrm_of_not r L τ.2]
  map_comp θ θ' := by
    refine Pointed.Hom.ext (funext fun e => ?_)
    rcases e with _ | ⟨v, τ⟩
    · rfl
    · change nrm r L X v ((L.obj (fib r X v)).map (θ ≫ θ') τ.1) =
        eltMapV r L θ' (nrm r L X v ((L.obj (fib r X v)).map θ τ.1))
      rw [eltMapV_nrm, Functor.map_comp_apply]

/-- The action of a based map on a fibre simplex with target rank `w`. -/
def actW {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w : Vec M Y) (hw : push f v = w) {K : SimplexCategoryᵒᵖ}
    (τ : (L.obj (fib r X v)).obj K) : EltV r L Y K :=
  nrm r L Y w ((L.map (fibMap r f v w hw)).app K τ)

lemma actW_congr {X Y : FinPt} (f : X ⟶ Y) (v : Vec M X) (w w' : Vec M Y) (hw : push f v = w)
    (hw' : push f v = w') {K : SimplexCategoryᵒᵖ} (τ : (L.obj (fib r X v)).obj K) :
    actW r L f v w hw τ = actW r L f v w' hw' τ := by
  subst hw
  subst hw'
  rfl

/-- The action of a based map on `locV`. -/
def eltActV {X Y : FinPt} (f : X ⟶ Y) (K : SimplexCategoryᵒᵖ) (e : EltV r L X K) : EltV r L Y K :=
  match e with
  | Option.none => Option.none
  | Option.some ⟨v, τ⟩ => actW r L f v (push f v) rfl τ.1

lemma eltActV_some {X Y : FinPt} (f : X ⟶ Y) {K : SimplexCategoryᵒᵖ} (v : Vec M X)
    (τ : {τ : (L.obj (fib r X v)).obj K // ¬ IsPt r L X v τ}) (w : Vec M Y) (hw : push f v = w) :
    eltActV r L f K (some ⟨v, τ⟩) = actW r L f v w hw τ.1 :=
  actW_congr r L f v _ _ rfl hw τ.1

lemma eltActV_nrm {X Y : FinPt} (f : X ⟶ Y) {K : SimplexCategoryᵒᵖ} (v : Vec M X)
    (τ : (L.obj (fib r X v)).obj K) (w : Vec M Y) (hw : push f v = w) :
    eltActV r L f K (nrm r L X v τ) = actW r L f v w hw τ := by
  by_cases h : IsPt r L X v τ
  · rw [nrm_of_pt r L h]
    exact (nrm_of_pt r L (isPt_act r L f w hw h)).symm
  · rw [nrm_of_not r L h]
    exact eltActV_some r L f v ⟨τ, h⟩ w hw

/-- The action of a based map, as a map of pointed simplicial sets. -/
def locMapV {X Y : FinPt} (f : X ⟶ Y) : locObjV r L X ⟶ locObjV r L Y where
  app K := ⟨eltActV r L f K, rfl⟩
  naturality K K' θ := by
    refine Pointed.Hom.ext (funext fun e => ?_)
    rcases e with _ | ⟨v, τ⟩
    · rfl
    · change eltActV r L f K' (nrm r L X v ((L.obj (fib r X v)).map θ τ.1)) =
        eltMapV r L θ (eltActV r L f K (some ⟨v, τ⟩))
      rw [eltActV_nrm r L f v _ _ rfl, eltActV_some r L f v τ _ rfl]
      unfold actW
      rw [eltMapV_nrm, NatTrans.naturality_apply]

lemma locMapV_id (X : FinPt) : locMapV r L (𝟙 X) = 𝟙 _ := by
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
  rcases e with _ | ⟨v, τ⟩
  · rfl
  · change eltActV r L (𝟙 X) K (some ⟨v, τ⟩) = some ⟨v, τ⟩
    rw [eltActV_some r L (𝟙 X) v τ v (push_id v)]
    unfold actW
    rw [fibMap_id, CategoryTheory.Functor.map_id]
    exact nrm_of_not r L τ.2

lemma locMapV_comp {X Y Z : FinPt} (f : X ⟶ Y) (g : Y ⟶ Z) :
    locMapV r L (f ≫ g) = locMapV r L f ≫ locMapV r L g := by
  refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
  rcases e with _ | ⟨v, τ⟩
  · rfl
  · change eltActV r L (f ≫ g) K (some ⟨v, τ⟩) = eltActV r L g K (eltActV r L f K (some ⟨v, τ⟩))
    have hc := push_comp f g v
    rw [eltActV_some r L (f ≫ g) v τ _ hc, eltActV_some r L f v τ _ rfl]
    unfold actW
    rw [eltActV_nrm r L g _ _ _ rfl]
    unfold actW
    rw [fibMap_comp r f g v _ _ rfl rfl hc, CategoryTheory.Functor.map_comp, NatTrans.comp_app_apply]

lemma isIso_ptIncl_zero (v : Vec M (FinPt.of 0)) (h : v = zv _) : IsIso (ptIncl r (FinPt.of 0) v h) := by
  have : ∀ K, IsIso ((ptIncl r (FinPt.of 0) v h).app K) := fun K => by
    refine (isIso_iff_bijective _).2 ⟨fun _ _ _ => rfl, fun σ => ⟨PUnit.unit, Subtype.ext ?_⟩⟩
    exact @Subsingleton.elim _ (A.property K) _ _
  exact NatIso.isIso_of_isIso_app _

/-- **The corrected componentwise localization.** -/
def locV : GammaSpace.{u} where
  obj :=
    { obj := locObjV r L
      map := locMapV r L
      map_id := locMapV_id r L
      map_comp := locMapV_comp r L }
  property K := ⟨fun a b => by
    have hnone : ∀ e : EltV r L (FinPt.of 0) K, e = none := by
      rintro (_ | ⟨v, τ, hτ⟩)
      · rfl
      · exfalso
        have hv := vec_zero_eq v
        have := isIso_ptIncl_zero r v hv
        obtain ⟨y, hy⟩ := ((isIso_iff_bijective ((L.map (ptIncl r (FinPt.of 0) v hv)).app K)).1
          inferInstance).2 τ
        exact hτ ⟨hv, y, hy⟩
    exact (hnone a).trans (hnone b).symm⟩

/-! ### The rank and the unit -/

/-- The rank of a simplex of `locV`. -/
def eltRankV {X : FinPt} {K : SimplexCategoryᵒᵖ} (e : EltV r L X K) : Vec M X :=
  match e with
  | Option.none => zv X
  | Option.some ⟨v, _⟩ => v

lemma eltRankV_nrm {X : FinPt} {K : SimplexCategoryᵒᵖ} (v : Vec M X) (τ : (L.obj (fib r X v)).obj K) :
    eltRankV r L (nrm r L X v τ) = v := by
  by_cases h : IsPt r L X v τ
  · rw [nrm_of_pt r L h]
    exact h.1.symm
  · rw [nrm_of_not r L h]
    rfl

/-- **The rank of `locV`**, with the rank set `M` unchanged. -/
def locRankV : locV r L ⟶ gammaSpace M where
  hom :=
    { app X :=
        { app K := ⟨eltRankV r L, rfl⟩
          naturality K K' θ := by
            refine Pointed.Hom.ext (funext fun e => ?_)
            rcases e with _ | ⟨v, τ⟩
            · rfl
            · exact eltRankV_nrm r L v _ }
      naturality X Y f := by
        refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun e => ?_))
        rcases e with _ | ⟨v, τ⟩
        · exact (push_zv f).symm
        · exact eltRankV_nrm r L _ _ }

variable {L} (η : 𝟭 SSet.{u} ⟶ L)

/-- The unit on a simplex of rank `w`. -/
def unitW {X : FinPt} {K : SimplexCategoryᵒᵖ} (σ : (A.obj.obj X).obj K) (w : Vec M X) (h : rk r σ = w) :
    EltV r L X K :=
  nrm r L X w ((η.app (fib r X w)).app K ⟨σ, h⟩)

lemma unitW_congr {X : FinPt} {K : SimplexCategoryᵒᵖ} (σ : (A.obj.obj X).obj K) (w w' : Vec M X)
    (h : rk r σ = w) (h' : rk r σ = w') : unitW r η σ w h = unitW r η σ w' h' := by
  subst h
  subst h'
  rfl

lemma unitW_point (X : FinPt) (K : SimplexCategoryᵒᵖ) :
    unitW r η ((A.obj.obj X).obj K).point (zv X) (rk_point r X K) = none := by
  refine nrm_of_pt r L ⟨rfl, (η.app ptS).app K PUnit.unit, ?_⟩
  exact (congrArg (fun φ : ptS ⟶ L.obj (fib r X (zv X)) => φ.app K PUnit.unit)
    (η.naturality (ptIncl r X (zv X) rfl))).symm

/-- **The componentwise unit `A ⟶ locV`.** -/
def locUnitV : A ⟶ locV r L where
  hom :=
    { app X :=
        { app K := ⟨fun σ => unitW r η σ _ rfl, (unitW_congr r η _ _ _ rfl (rk_point r X K)).trans
            (unitW_point r η X K)⟩
          naturality K K' θ := by
            refine Pointed.Hom.ext (funext fun σ => ?_)
            change unitW r η (((A.obj.obj X).map θ).toFun σ) _ rfl = eltMapV r L θ (unitW r η σ _ rfl)
            rw [unitW_congr r η _ _ _ rfl (rk_map r θ σ)]
            unfold unitW
            rw [eltMapV_nrm, ← NatTrans.naturality_apply (η.app (fib r X (rk r σ))) θ ⟨σ, rfl⟩]
            rfl }
      naturality X Y f := by
        refine NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun σ => ?_))
        change unitW r η (A.act f K σ) _ rfl = eltActV r L f K (unitW r η σ _ rfl)
        rw [unitW_congr r η _ _ _ rfl (rk_act r f σ)]
        unfold unitW
        rw [eltActV_nrm r L f _ _ _ rfl]
        unfold actW
        rw [unit_fibMap r η f _ _ rfl ⟨σ, rfl⟩]
        rfl }

/-- **The strict rank square**: `locUnitV ≫ locRankV = r`. -/
theorem locUnitV_rank : locUnitV r η ≫ locRankV r L = r := by
  refine ObjectProperty.hom_ext _ (NatTrans.ext (funext fun X => NatTrans.ext (funext fun K =>
    Pointed.Hom.ext (funext fun σ => ?_))))
  exact eltRankV_nrm r L _ _

end StableAdams.AlgebraicPermutativeCategories.RankLocal
