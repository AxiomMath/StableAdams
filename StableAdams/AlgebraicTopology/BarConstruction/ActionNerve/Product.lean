module

public import StableAdams.AlgebraicTopology.SimplicialSet.Homology.QuasiIso.FiniteProduct
public import StableAdams.AlgebraicTopology.AdamsConjecture.PointsZigzag.FieldPoints.RigidNerve
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Products of set-level action nerves and the first splitting of the `(S, N)` rigid sections

* Generic: the diagonal action nerve of a product of simplicial actions is the product of the
  diagonal action nerves (`ptDiagProdIso`, landing in
  `StableAdams.ArithmeticFractureSquare.Bar.prodSSet`); a coordinate functor with bijective object
  maps and a fixed bijective label map is an isomorphism (`isIso_ptDiagHom_of_bijective`).
* The model rigid section `D_J^S(F) = ptDiag (oSimpData F J S)` splits as the action of `G^J` on the sphere
  coordinates over `S` (`sphSimpData`) times the regular action of `H_J` on itself (`hSimpData`): `splitIso`.
* `hTeich`: the Teichmüller map of the comparison-group factor `hSimpData`.
-/

open CategoryTheory Opposite Simplicial StableAdams.AlgebraicPermutativeCategories StableAdams.AlgebraicPermutativeCategories.GradedPermCat StableAdams.ArithmeticFractureSquare.TeichFrob

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.PointNerve

universe w

section generic

variable {S1 S2 : Type w} {H1 H2 : Type w} [Group H1] [Group H2]

/-- The product of two right actions. -/
def prodAct (A1 : RightActData S1 H1) (A2 : RightActData S2 H2) : RightActData (S1 × S2) (H1 × H2) where
  act x g := (A1.act x.1 g.1, A2.act x.2 g.2)
  act_one x := Prod.ext (A1.act_one x.1) (A2.act_one x.2)
  act_mul _ _ _ := Prod.ext (A1.act_mul _ _ _) (A2.act_mul _ _ _)

lemma prefixProd_fst {r : ℕ} (g : Fin r → H1 × H2) (m : Fin (r + 1)) :
    (prefixProd g m).1 = prefixProd (fun k => (g k).1) m := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih => rw [prefixProd_succ, prefixProd_succ, Prod.fst_mul, ih]

lemma prefixProd_snd {r : ℕ} (g : Fin r → H1 × H2) (m : Fin (r + 1)) :
    (prefixProd g m).2 = prefixProd (fun k => (g k).2) m := by
  induction m using Fin.induction with
  | zero => simp
  | succ k ih => rw [prefixProd_succ, prefixProd_succ, Prod.snd_mul, ih]

lemma nerveOp_prodAct (A1 : RightActData S1 H1) (A2 : RightActData S2 H2) {q r : ℕ} (α : ⦋q⦌ ⟶ ⦋r⦌)
    (x : S1 × S2) (g : Fin r → H1 × H2) :
    nerveOp (prodAct A1 A2) α (x, g) =
      (((nerveOp A1 α (x.1, fun k => (g k).1)).1, (nerveOp A2 α (x.2, fun k => (g k).2)).1),
        fun k => ((nerveOp A1 α (x.1, fun k => (g k).1)).2 k, (nerveOp A2 α (x.2, fun k => (g k).2)).2 k)) := by
  refine Prod.ext (Prod.ext ?_ ?_) (funext fun k => Prod.ext ?_ ?_)
  · change A1.act x.1 (prefixProd g _).1 = _
    rw [prefixProd_fst]; rfl
  · change A2.act x.2 (prefixProd g _).2 = _
    rw [prefixProd_snd]; rfl
  · change ((prefixProd g _)⁻¹ * prefixProd g _).1 = _
    rw [Prod.fst_mul, Prod.fst_inv, prefixProd_fst, prefixProd_fst]; rfl
  · change ((prefixProd g _)⁻¹ * prefixProd g _).2 = _
    rw [Prod.snd_mul, Prod.snd_inv, prefixProd_snd, prefixProd_snd]; rfl

variable {X1 X2 : SimplexCategoryᵒᵖ ⥤ Type w}

/-- The levelwise product of two simplicial sets (functors to types). -/
abbrev prodF (X1 X2 : SimplexCategoryᵒᵖ ⥤ Type w) : SimplexCategoryᵒᵖ ⥤ Type w where
  obj s := X1.obj s × X2.obj s
  map α := TypeCat.ofHom fun p => (X1.map α p.1, X2.map α p.2)
  map_id s := by ext p : 3; exact Prod.ext (X1.map_id_apply _ p.1) (X2.map_id_apply _ p.2)
  map_comp α β := by ext p : 3; exact Prod.ext (X1.map_comp_apply α β p.1) (X2.map_comp_apply α β p.2)

/-- The product of two simplicial actions. -/
def prodSimpAct (D1 : SimpActData X1 H1) (D2 : SimpActData X2 H2) : SimpActData (prodF X1 X2) (H1 × H2) where
  act s := prodAct (D1.act s) (D2.act s)
  equivariant α x g := Prod.ext (D1.equivariant α x.1 g.1) (D2.equivariant α x.2 g.2)

/-- **The diagonal action nerve of a product action is the product of the diagonal action nerves.** -/
def ptDiagProdIso (D1 : SimpActData X1 H1) (D2 : SimpActData X2 H2) :
    ptDiag (prodSimpAct D1 D2) ≅ StableAdams.ArithmeticFractureSquare.Bar.prodSSet (ptDiag D1) (ptDiag D2) where
  hom :=
    { app := fun s => TypeCat.ofHom fun p => ((p.1.1, fun k => (p.2 k).1), (p.1.2, fun k => (p.2 k).2))
      naturality := fun s t α => by
        ext p : 3
        obtain ⟨x, g⟩ := p
        exact congrArg (fun z => ((z.1.1, fun k => (z.2 k).1), (z.1.2, fun k => (z.2 k).2)))
          (nerveOp_prodAct (D1.act t) (D2.act t) α.unop _ g) }
  inv :=
    { app := fun s => TypeCat.ofHom fun p => ((p.1.1, p.2.1), fun k => (p.1.2 k, p.2.2 k))
      naturality := fun s t α => by
        ext p : 3
        obtain ⟨⟨x1, g1⟩, ⟨x2, g2⟩⟩ := p
        exact (nerveOp_prodAct (D1.act t) (D2.act t) α.unop (X1.map α x1, X2.map α x2)
          fun k => (g1 k, g2 k)).symm }
  hom_inv_id := NatTrans.ext (funext fun _ => rfl)
  inv_hom_id := NatTrans.ext (funext fun _ => rfl)

variable {X1' X2' : SimplexCategoryᵒᵖ ⥤ Type w} {H1' H2' : Type w} [Group H1'] [Group H2']

end generic

section bij

variable {X X' : SimplexCategoryᵒᵖ ⥤ Type w} {H H' : Type w} [Group H] [Group H']
  {D : SimpActData X H} {D' : SimpActData X' H'}

/-- **A simplicial coordinate functor with bijective object maps and a fixed bijective label map is an
isomorphism of diagonal action nerves.** -/
theorem isIso_ptDiagHom_of_bijective (Ψ : SimpCoord D D') (e : H → H') (he : Function.Bijective e)
    (hF : ∀ s, Function.Bijective (Ψ.Φ s).F) (hL : ∀ s x g, (Ψ.Φ s).L x g = e g) : IsIso Ψ.ptDiagHom := by
  have h : ∀ s, IsIso (Ψ.ptDiagHom.app s) := fun s => by
    rw [isIso_iff_bijective]
    refine ⟨fun p p' hp => ?_, fun p => ?_⟩
    · have h1 := congrArg Prod.fst hp
      have h2 := congrArg Prod.snd hp
      refine Prod.ext ((hF s).1 h1) (funext fun k => he.1 ?_)
      have := congrFun h2 k
      change (Ψ.Φ s).L _ _ = (Ψ.Φ s).L _ _ at this
      rwa [hL, hL] at this
    · obtain ⟨x, hx⟩ := (hF s).2 p.1
      refine ⟨(x, fun k => Function.surjInv he.2 (p.2 k)), Prod.ext hx (funext fun k => ?_)⟩
      change (Ψ.Φ s).L _ _ = _
      rw [hL]
      exact Function.surjInv_eq he.2 _
  exact NatIso.isIso_of_isIso_app _

end bij

/-! ### The first splitting of the `(S, N)` model -/

section split

variable (F : Type) [Field F] {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The sphere-coordinate part of the model of `O_{J,S}`. -/
def sphSimp : SimplexCategoryᵒᵖ ⥤ Type where
  obj s := ∀ k : Fin S.card, MX F (J (sEnum S k)) s
  map α := TypeCat.ofHom fun v k => ((sphereModel _).obj (unitsDisc F)).map α (v k)
  map_id s := by
    ext v k
    change ((sphereModel _).obj (unitsDisc F)).map (𝟙 s) (v k) = v k
    rw [CategoryTheory.Functor.map_id]; rfl
  map_comp α β := by
    ext v k
    change ((sphereModel _).obj (unitsDisc F)).map (α ≫ β) (v k) =
      ((sphereModel _).obj (unitsDisc F)).map β (((sphereModel _).obj (unitsDisc F)).map α (v k))
    rw [CategoryTheory.Functor.map_comp]; rfl

/-- **The action of `G^J = ∏_t N_{J t}` on the sphere coordinates** (through the support `S`). -/
def sphSimpData : SimpActData (sphSimp F J S) (∀ t, Normalizer (J t) Fˣ) where
  act s :=
    { act := fun v g k => mAct F _ s (v k) (g (sEnum S k))
      act_one := fun v => funext fun k => (mActData F _ s).act_one (v k)
      act_mul := fun v _ _ => funext fun k => (mActData F _ s).act_mul (v k) _ _ }
  equivariant α v _ := funext fun k => mAct_map F _ α (v k) _

/-- The constant simplicial set on the comparison-group model. -/
abbrev hSimp : SimplexCategoryᵒᵖ ⥤ Type := (Functor.const _).obj (HModel F J)

/-- The regular right action of a group on itself. -/
def regAct (H : Type) [Group H] : RightActData H H where
  act h g := h * g
  act_one := mul_one
  act_mul _ _ _ := mul_assoc _ _ _

/-- **The regular right action of `H_J` on itself**, constant in the simplicial direction. -/
def hSimpData : SimpActData (hSimp F J) (HModel F J) where
  act _ := regAct (HModel F J)
  equivariant _ _ _ := rfl

/-- The identification of the model action on `O_{J,S}` with the product of the two actions. -/
def splitCoord : SimpCoord (oSimpData F J S) (prodSimpAct (sphSimpData F J S) (hSimpData F J)) where
  Φ _ :=
    { F := fun o => (o.1, o.2)
      L := fun _ g => (g.1, g.2)
      tgt := fun _ _ => rfl
      one := fun _ => rfl
      mul := fun _ _ _ => rfl }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

theorem isIso_splitCoord : IsIso (splitCoord F J S).ptDiagHom :=
  isIso_ptDiagHom_of_bijective _ (fun g => (g.1, g.2))
    ⟨fun a b h => Prod.ext (congrArg Prod.fst h) (congrArg Prod.snd h), fun g => ⟨g, rfl⟩⟩
    (fun _ => ⟨fun a b h => by cases a; cases b; exact h, fun o => ⟨o, rfl⟩⟩)
    (fun _ _ _ => rfl)

/-- **The first splitting of the model rigid section**:
`D_J^S(F) ≅ (G^J acting on the sphere coordinates over S) × E H_J`. -/
def splitIso : ptDiag (oSimpData F J S) ≅
    StableAdams.ArithmeticFractureSquare.Bar.prodSSet (ptDiag (sphSimpData F J S)) (ptDiag (hSimpData F J)) :=
  have := isIso_splitCoord F J S
  asIso (splitCoord F J S).ptDiagHom ≪≫ ptDiagProdIso _ _

end split

/-! ### Teichmüller maps of the factors -/

section teichSplit

variable {q : ℕ} [Fact q.Prime] (E : ComplexEmbedding q) {n : ℕ} (J : Fin n → ℕ) (S : Finset (Fin n))

/-- The Teichmüller map of the comparison-group factor. -/
def hTeich : SimpCoord (hSimpData (Fqbar q) J) (hSimpData ℂ J) where
  Φ _ :=
    { F := fun h k => normalizerMap E.teich (h k)
      L := fun _ g k => normalizerMap E.teich (g k)
      tgt := fun _ _ => funext fun _ => map_mul _ _ _
      one := fun _ => funext fun _ => map_one _
      mul := fun _ _ _ => funext fun _ => map_mul _ _ _ }
  F_natural _ _ := rfl
  L_natural _ _ _ := rfl

end teichSplit

end StableAdams.ArithmeticFractureSquare.PointNerve
