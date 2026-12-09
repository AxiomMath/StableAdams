module

public import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Basic
import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic

@[expose] public section

/-!
# The zero section of a Γ-space with rigid sections

For `X : RigS G`, the zero sections `B_I := E_I^{0}` form a Γ-space `zeroGamma X`, a sub-Γ-space of `E`:

* `inZero`: membership in the image of some `emb n I {0}`; closed under simplicial operators (`inZero_map`) and
  under every pointed map `d` (`inZero_act`), since `d_I({0}) = {0}` (`rigidImage_base`);
* **`inZero_point`**: the ambient basepoint lies in the zero section. Apply condition (2) to `{0} → 𝐧`: the
  source `E(𝟎)` is the point, which lies in `E^{𝟎}(𝟎)` by full support, and its image is the basepoint;
* `zeroGamma X : GammaSpace` (reduced since `E(𝟎)` is), `zeroIncl X : zeroGamma X ⟶ G.E`;
* **`zeroProj X : G.E ⟶ zeroGamma X`**, the retraction `E_I(𝐧) ≅ E_I^𝐧 → E_I^{0}` assembled over
  grades. It is natural for **every** pointed map, including non-surjective ones
  (`zeroProj_fiberAct`): naturality on the inverse arrow `𝐦 → {0}` gives compatibility with the
  retraction from `E^{d_I(𝐦)}`, which is the restriction of the retraction from `E^𝐧` because
  `d_I(𝐦) ↪ 𝐧 ↠ {0}` and `d_I(𝐦) ↠ {0}` are the same rigid map (`incl_retr_zero`).
  `zeroIncl ≫ zeroProj = 1` (`zeroIncl_zeroProj`).
-/

open CategoryTheory Opposite StableAdams.GammaSpaceHomotopyTheory StableAdams.SectionedFibrationClassification StableAdams.SectionedFibrationClassification.RigidSubset

noncomputable section

universe u

namespace StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections

namespace RigS

variable {G : GradedGamma.{u}} (X : RigS G)

/-- Membership in the zero section. -/
def inZero (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (G.E.obj.obj (FinPt.of n)).obj K) : Prop :=
  ∃ (I : Vec n) (y : ((X.sec n I).obj (zeroRS n)).obj K), ((X.emb n I (zeroRS n)).app K y).1 = x

theorem imageRS_zero_le {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    (imageRS d I (zeroRS m)).carrier ⊆ (zeroRS n).carrier := (imageRS_zero d I).le

/-- Pointwise application of an equality of maps of simplicial sets. -/
theorem appEq {A B : SSet.{u}} {f g : A ⟶ B} (h : f = g) (K : SimplexCategoryᵒᵖ) (x : A.obj K) :
    f.app K x = g.app K x := by rw [h]

theorem inZero_map (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) {x : (G.E.obj.obj (FinPt.of n)).obj K}
    (hx : X.inZero n K x) : X.inZero n L (((G.E.obj.obj (FinPt.of n)).map θ).toFun x) := by
  obtain ⟨I, y, rfl⟩ := hx
  refine ⟨I, ((X.sec n I).obj (zeroRS n)).map θ y, ?_⟩
  exact congrArg Subtype.val (ConcreteCategory.congr_hom ((X.emb n I (zeroRS n)).naturality θ) y)

/-- Lifting the zero section and returning to `{0}`. -/
theorem lift_zero_emb {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    X.lift d I (zeroRS m) ≫ (X.sec n _).map (incl (imageRS_zero_le d I)) ≫ X.emb n _ (zeroRS n) =
      X.emb m I (zeroRS m) ≫ G.fiberAct d I := by
  rw [X.emb_incl, X.lift_emb]

theorem inZero_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ)
    {x : (G.E.obj.obj (FinPt.of m)).obj K} (hx : X.inZero m K x) : X.inZero n K (G.E.act d K x) := by
  obtain ⟨I, y, rfl⟩ := hx
  refine ⟨MonoidGamma.push d I, ((X.sec n _).map (incl (imageRS_zero_le d I))).app K
    ((X.lift d I (zeroRS m)).app K y), ?_⟩
  exact congrArg Subtype.val (appEq (X.lift_zero_emb d I) K y)

/-- The unique grade on `𝟎`. -/
def vec0 : Vec 0 := ⟨fun _ => 0, rfl⟩

instance : Subsingleton (Vec 0) :=
  ⟨fun a b => Subtype.ext (funext fun i => by rw [Fin.fin_one_eq_zero i, a.2, b.2])⟩

theorem zero_full_eq : (zeroRS 0).carrier = (fullRS 0).carrier := by
  ext x; simp [zeroRS, fullRS, Fin.fin_one_eq_zero x]

/-- On `𝟎` the zero section is everything: `E^{0}(𝟎) → E(𝟎)` has the explicit inverse. -/
theorem zero_section_zero (I : Vec 0) :
    (X.fullIso 0 I).inv ≫ (X.sec 0 I).map (retr (zeroRS_le 0 (fullRS 0))) ≫ X.emb 0 I (zeroRS 0) = 𝟙 _ := by
  have hr : (retr (zeroRS_le 0 (fullRS 0)) : fullRS 0 ⟶ zeroRS 0) ≫ incl (zeroRS_le 0 (fullRS 0)) = 𝟙 _ :=
    RigidSubset.hom_ext (by simp [retr, incl, zero_full_eq])
  rw [← X.emb_incl 0 I (zeroRS_le 0 (fullRS 0)), ← Category.assoc ((X.sec 0 I).map _), ← Functor.map_comp, hr,
    CategoryTheory.Functor.map_id, Category.id_comp]
  exact (X.fullIso 0 I).inv_hom_id

/-- **The ambient basepoint lies in the zero section** (condition (2) for `{0} → 𝐧` and full support). -/
theorem inZero_point (n : ℕ) (K : SimplexCategoryᵒᵖ) : X.inZero n K ((G.E.obj.obj (FinPt.of n)).obj K).point := by
  let p0 : (G.fiber 0 vec0).obj K := ⟨((G.E.obj.obj (FinPt.of 0)).obj K).point, Subsingleton.elim _ _⟩
  let z := ((X.sec 0 vec0).map (retr (zeroRS_le 0 (fullRS 0)))).app K ((X.fullIso 0 vec0).inv.app K p0)
  have hz : (X.emb 0 vec0 (zeroRS 0)).app K z = p0 := appEq (X.zero_section_zero vec0) K p0
  refine ⟨MonoidGamma.push (FinPt.fromZero (FinPt.of n)) vec0,
    ((X.sec n _).map (incl (imageRS_zero_le (FinPt.fromZero (FinPt.of n)) vec0))).app K
      ((X.lift (FinPt.fromZero (FinPt.of n)) vec0 (zeroRS 0)).app K z), ?_⟩
  refine (congrArg Subtype.val (appEq (X.lift_zero_emb (FinPt.fromZero (FinPt.of n)) vec0) K z)).trans ?_
  change G.E.act (FinPt.fromZero (FinPt.of n)) K ((X.emb 0 vec0 (zeroRS 0)).app K z).1 = _
  rw [hz]
  exact G.E.act_point _ K

/-! ### The zero-section Γ-space -/

/-- The zero section at `Y`. -/
def zeroObj (Y : FinPt) : PtSSet.{u} where
  obj K := ⟨{x : (G.E.obj.obj Y).obj K // X.inZero Y.n K x}, ⟨_, X.inZero_point Y.n K⟩⟩
  map θ := ⟨fun x => ⟨((G.E.obj.obj Y).map θ).toFun x.1, X.inZero_map Y.n θ x.2⟩,
    Subtype.ext ((G.E.obj.obj Y).map θ).map_point⟩
  map_id K := Pointed.Hom.ext (funext fun x => Subtype.ext (PtSSet.map_id_toFun _ x.1))
  map_comp f g := Pointed.Hom.ext (funext fun x => Subtype.ext (PtSSet.map_comp_toFun _ f g x.1))

/-- `d` on zero sections. -/
def zeroMap {Y Z : FinPt} (d : Y ⟶ Z) : X.zeroObj Y ⟶ X.zeroObj Z where
  app K := ⟨fun x => ⟨G.E.act d K x.1, X.inZero_act d K x.2⟩, Subtype.ext (G.E.act_point d K)⟩
  naturality K L θ := Pointed.Hom.ext (funext fun x => Subtype.ext (G.E.act_naturality d θ x.1))

/-- The zero-section functor `FinPt ⥤ PtSSet`. -/
def zeroFunctor : FinPt ⥤ PtSSet.{u} where
  obj := X.zeroObj
  map := X.zeroMap
  map_id Y := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => Subtype.ext (G.E.act_id K x.1)))
  map_comp f g := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
    Subtype.ext (G.E.act_comp f g K x.1)))

/-- **The zero-section Γ-space** `𝓑`, `𝓑_I = E_I^{0}`. -/
def zeroGamma : GammaSpace.{u} :=
  ⟨X.zeroFunctor, fun K => ⟨fun a b => Subtype.ext (@Subsingleton.elim _ (G.E.property K) _ _)⟩⟩

/-- **The inclusion `𝓑 → E`** (the zero section). -/
def zeroIncl : X.zeroGamma ⟶ G.E where
  hom :=
    { app Y :=
        { app K := ⟨Subtype.val, rfl⟩
          naturality K L θ := rfl }
      naturality Y Z d := rfl }

/-- The projection on underlying elements: `x ∈ E_I(𝐧)` goes to `ι_0 r_0 x`. -/
def zeroProjVal (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (G.E.obj.obj (FinPt.of n)).obj K) :
    (G.E.obj.obj (FinPt.of n)).obj K :=
  ((X.emb n (G.grade n K x) (zeroRS n)).app K ((X.proj n (G.grade n K x) (zeroRS n)).app K ⟨x, rfl⟩)).1

theorem zeroProjVal_fiber (n : ℕ) (I : Vec n) (K : SimplexCategoryᵒᵖ) (e : (G.fiber n I).obj K) :
    X.zeroProjVal n K e.1 = ((X.emb n I (zeroRS n)).app K ((X.proj n I (zeroRS n)).app K e)).1 := by
  obtain ⟨x, rfl⟩ := e
  rfl

theorem inZero_zeroProjVal (n : ℕ) (K : SimplexCategoryᵒᵖ) (x : (G.E.obj.obj (FinPt.of n)).obj K) :
    X.inZero n K (X.zeroProjVal n K x) := ⟨_, _, rfl⟩

theorem zeroProjVal_of_inZero (n : ℕ) (K : SimplexCategoryᵒᵖ) {x : (G.E.obj.obj (FinPt.of n)).obj K}
    (hx : X.inZero n K x) : X.zeroProjVal n K x = x := by
  obtain ⟨I, y, rfl⟩ := hx
  rw [X.zeroProjVal_fiber n I K]
  exact congrArg Subtype.val (appEq
    (show X.emb n I (zeroRS n) ≫ X.proj n I (zeroRS n) ≫ X.emb n I (zeroRS n) = X.emb n I (zeroRS n) by
      rw [← Category.assoc, X.emb_proj, Category.id_comp]) K y)

theorem zeroProjVal_map (n : ℕ) {K L : SimplexCategoryᵒᵖ} (θ : K ⟶ L) (x : (G.E.obj.obj (FinPt.of n)).obj K) :
    X.zeroProjVal n L (((G.E.obj.obj (FinPt.of n)).map θ).toFun x) =
      ((G.E.obj.obj (FinPt.of n)).map θ).toFun (X.zeroProjVal n K x) := by
  let e : (G.fiber n (G.grade n K x)).obj K := ⟨x, rfl⟩
  have h1 := X.zeroProjVal_fiber n _ L ((G.fiber n _).map θ e)
  have h2 := X.zeroProjVal_fiber n _ K e
  refine h1.trans ((congrArg (fun z => ((X.emb n _ (zeroRS n)).app L z).1)
    (NatTrans.naturality_apply (X.proj n _ (zeroRS n)) θ e)).trans
      ((congrArg Subtype.val (NatTrans.naturality_apply (X.emb n _ (zeroRS n)) θ _)).trans ?_))
  exact congrArg ((G.E.obj.obj (FinPt.of n)).map θ).toFun h2.symm

/-- Rigid identity: `d_I(𝐦) ↪ 𝐧 ↠ {0}` is `d_I(𝐦) ↠ {0}`. -/
theorem incl_retr_zero {n : ℕ} (T : RS n) :
    (incl (le_fullRS n T) : T ⟶ fullRS n) ≫ retr (zeroRS_le n (fullRS n)) = retr (zeroRS_le n T) :=
  RigidSubset.hom_ext (by
    simp only [comp_supp, incl, retr]
    exact Finset.inter_eq_right.2 (zeroRS_le n T))

theorem retr_incl_zero {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    (retr (rigidImage_mono (zeroRS_le m (fullRS m))) : imageRS d I (fullRS m) ⟶ imageRS d I (zeroRS m)) ≫
      incl (imageRS_zero_le d I) = retr (zeroRS_le n (imageRS d I (fullRS m))) :=
  RigidSubset.hom_ext (by
    simp only [comp_supp, incl, retr, Finset.inter_self]
    exact imageRS_zero d I)

/-- **The zero-section retraction is natural for every pointed map**, surjective or not. -/
theorem zeroProj_fiberAct {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (I : Vec m) :
    G.fiberAct d I ≫ X.proj n _ (zeroRS n) ≫ X.emb n _ (zeroRS n) =
      X.proj m I (zeroRS m) ≫ X.emb m I (zeroRS m) ≫ G.fiberAct d I := by
  rw [← cancel_epi (X.emb m I (fullRS m))]
  have hL : X.emb m I (fullRS m) ≫ G.fiberAct d I ≫ X.proj n _ (zeroRS n) ≫ X.emb n _ (zeroRS n) =
      X.lift d I (fullRS m) ≫ (X.sec n _).map (retr (zeroRS_le n (imageRS d I (fullRS m)))) ≫
        X.emb n _ (zeroRS n) := by
    rw [← Category.assoc (X.emb m I _), ← X.lift_emb, Category.assoc, proj,
      ← Category.assoc (X.emb n _ (imageRS d I (fullRS m))), ← Category.assoc (X.emb n _ (imageRS d I (fullRS m))),
      X.emb_fullInv, ← Functor.map_comp, incl_retr_zero]
  have hR : X.emb m I (fullRS m) ≫ X.proj m I (zeroRS m) ≫ X.emb m I (zeroRS m) ≫ G.fiberAct d I =
      X.lift d I (fullRS m) ≫ (X.sec n _).map (retr (zeroRS_le n (imageRS d I (fullRS m)))) ≫
        X.emb n _ (zeroRS n) := by
    rw [proj, ← Category.assoc (X.emb m I _), ← Category.assoc (X.emb m I _),
      show X.emb m I (fullRS m) ≫ (X.fullIso m I).inv = 𝟙 _ from (X.fullIso m I).hom_inv_id,
      Category.id_comp, ← X.lift_zero_emb, ← Category.assoc ((X.sec m I).map _), X.lift_lower,
      Category.assoc, ← Functor.map_comp_assoc, retr_incl_zero]
  exact hL.trans hR.symm

theorem zeroProjVal_act {m n : ℕ} (d : FinPt.of m ⟶ FinPt.of n) (K : SimplexCategoryᵒᵖ)
    (x : (G.E.obj.obj (FinPt.of m)).obj K) :
    X.zeroProjVal n K (G.E.act d K x) = G.E.act d K (X.zeroProjVal m K x) := by
  let e : (G.fiber m (G.grade m K x)).obj K := ⟨x, rfl⟩
  have h1 := X.zeroProjVal_fiber n _ K ((G.fiberAct d _).app K e)
  have h2 := X.zeroProjVal_fiber m _ K e
  exact h1.trans ((congrArg Subtype.val (appEq (X.zeroProj_fiberAct d (G.grade m K x)) K e)).trans
    (congrArg (G.E.act d K) h2.symm))

/-- **The projection `π : E → 𝓑`.** -/
def zeroProj : G.E ⟶ X.zeroGamma where
  hom :=
    { app Y :=
        { app K := ⟨fun x => ⟨X.zeroProjVal Y.n K x, X.inZero_zeroProjVal Y.n K x⟩,
            Subtype.ext (X.zeroProjVal_of_inZero Y.n K (X.inZero_point Y.n K))⟩
          naturality K L θ := Pointed.Hom.ext (funext fun x => Subtype.ext (X.zeroProjVal_map Y.n θ x)) }
      naturality Y Z d := NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x =>
        Subtype.ext (X.zeroProjVal_act d K x))) }

/-- **`π ∘ s = 1`.** -/
theorem zeroIncl_zeroProj : X.zeroIncl ≫ X.zeroProj = 𝟙 _ := by
  apply ObjectProperty.hom_ext
  refine NatTrans.ext (funext fun Y => NatTrans.ext (funext fun K => Pointed.Hom.ext (funext fun x => ?_)))
  exact Subtype.ext (X.zeroProjVal_of_inZero Y.n K x.2)

end RigS

end StableAdams.ConnectiveComplexKTheory.GammaSpaceRigidSections
