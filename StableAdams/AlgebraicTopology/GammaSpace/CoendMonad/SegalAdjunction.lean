module

public import Mathlib.CategoryTheory.Widesubcategory
public import StableAdams.AlgebraicTopology.GammaSpace.OperatorCategory.EnrichedCategory
public import Mathlib.Tactic.Lemma
public import StableAdams.AlgebraicTopology.SimplicialSet.Pointed.MappingObject.Basic
public import Std.Internal.Order.Automation
public import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The Segal adjunction `L ⊣ R` on reduced `Π`-diagrams

For reduced
`Π`-diagrams `X` (`Π ⊂ ℱ` the based maps whose nonzero fibers have at most one element,
`DegreewiseHammockComparison.BEOp.IsPi`; reduced: `X(𝟎)` is the point), `L X = X(𝟏)` and, for a pointed simplicial
set `Z`, `(R Z)(𝐧) = Zⁿ`, partial injections acting by projection and basepoint insertion.

* `PiCat`: the category `Π`;
* `pow Z n`, `powMap`: `Zⁿ` and the action of partial injections; `R Z` (`Rdiag`) is a reduced
  `Π`-diagram;
* `segalAdj : L ⊣ R` on reduced `Π`-diagrams, whose unit at `X` is the Segal map
  `δ : X(𝐧) → X(𝟏)ⁿ`, `x ↦ (X(ρ_j) x)_j` (`segalAdj_unit_app`);
* `LR = 1`: the counit `L R Z = Z¹ ⟶ Z` is an isomorphism (`isIso_counit`).

This is not the coend monad `D`, the free-algebra monad `T` or their comparison, which are not
formalized here.

Universe-general version of `StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.PiSegal`.
-/

open CategoryTheory Opposite Simplicial

universe u

namespace StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal

open FinPt PtSSet
open StableAdams.GammaSpaceHomotopyTheory.DegreewiseHammockComparison.BEOp hiding EDiagram ofGamma isReduced_ofGamma

/-! ### The category `Π` -/

/-- The maps of `Π`. -/
def piProp : MorphismProperty FinPt := fun _ _ α => IsPi α

instance : piProp.IsMultiplicative where
  id_mem X := isPi_id X
  comp_mem _ _ hf hg := isPi_comp hf hg

/-- **The category `Π`**, a wide subcategory of `ℱ`. -/
abbrev PiCat : Type := WideSubcategory piProp

/-- The object `𝐧` of `Π`. -/
abbrev P (n : ℕ) : PiCat := ⟨FinPt.of n⟩

/-! ### Powers of a pointed simplicial set -/

variable (Z : PtSSet.{u})

/-- `Zⁿ`, degreewise the `n`-fold power based at the constant tuple. -/
def pow (n : ℕ) : PtSSet.{u} where
  obj k := ⟨Fin n → Z.obj k, fun _ => (Z.obj k).point⟩
  map θ := ⟨fun z i => (Z.map θ).toFun (z i), funext fun _ => (Z.map θ).map_point⟩
  map_id k := Pointed.Hom.ext <| funext fun z => funext fun i => map_id_toFun Z (z i)
  map_comp θ θ' := Pointed.Hom.ext <| funext fun z => funext fun i => map_comp_toFun Z θ θ' (z i)

variable {Z}

open Classical in
/-- The value of a partial injection on a tuple: the coordinate of the unique preimage, or the
basepoint. -/
noncomputable def powFun {X Y : FinPt} (α : X ⟶ Y) {k : SimplexCategoryᵒᵖ} (z : Fin X.n → Z.obj k)
    (j : Fin Y.n) : Z.obj k :=
  if h : ∃ i : Fin X.n, α.toFun i.succ = j.succ then z h.choose else (Z.obj k).point

lemma powFun_of {X Y : FinPt} {α : X ⟶ Y} (hα : IsPi α) {k : SimplexCategoryᵒᵖ}
    (z : Fin X.n → Z.obj k) {i : Fin X.n} {j : Fin Y.n} (h : α.toFun i.succ = j.succ) :
    powFun α z j = z i := by
  have hex : ∃ i : Fin X.n, α.toFun i.succ = j.succ := ⟨i, h⟩
  rw [powFun, dite_eq_left_of_eq_true (eq_true hex)]
  congr 1
  have := (isPi_iff_injOn α).1 hα _ _ (hex.choose_spec.trans h.symm)
    (by rw [hex.choose_spec]; exact Fin.succ_ne_zero j)
  exact Fin.succ_injective _ this

lemma powFun_none {X Y : FinPt} (α : X ⟶ Y) {k : SimplexCategoryᵒᵖ} (z : Fin X.n → Z.obj k)
    {j : Fin Y.n} (h : ¬ ∃ i : Fin X.n, α.toFun i.succ = j.succ) :
    powFun α z j = (Z.obj k).point := by
  rw [powFun, dite_eq_right h]

lemma powFun_map {X Y : FinPt} (α : X ⟶ Y) {k l : SimplexCategoryᵒᵖ} (θ : k ⟶ l)
    (z : Fin X.n → Z.obj k) (j : Fin Y.n) :
    powFun α (fun i => (Z.map θ).toFun (z i)) j = (Z.map θ).toFun (powFun α z j) := by
  by_cases h : ∃ i : Fin X.n, α.toFun i.succ = j.succ
  · simp only [powFun, dite_eq_left h]
  · simp only [powFun, dite_eq_right h, (Z.map θ).map_point]

/-- The action `Z^m ⟶ Zⁿ` of a partial injection. -/
noncomputable def powMap {X Y : FinPt} (α : X ⟶ Y) : pow Z X.n ⟶ pow Z Y.n where
  app k := ⟨fun z => powFun α z, funext fun j => by
    by_cases h : ∃ i : Fin X.n, α.toFun i.succ = j.succ
    · simp only [powFun, dite_eq_left h]; rfl
    · simp only [powFun, dite_eq_right h]; rfl⟩
  naturality k l θ := Pointed.Hom.ext <| funext fun z => funext fun j =>
    (powFun_map α θ z j)

lemma powFun_id {X : FinPt} {k : SimplexCategoryᵒᵖ} (z : Fin X.n → Z.obj k) :
    powFun (𝟙 X) z = z := funext fun j => powFun_of (isPi_id X) z rfl

lemma powFun_comp {X Y Y' : FinPt} {α : X ⟶ Y} {β : Y ⟶ Y'} (hα : IsPi α) (hβ : IsPi β)
    {k : SimplexCategoryᵒᵖ} (z : Fin X.n → Z.obj k) :
    powFun (α ≫ β) z = powFun β (powFun α z) := by
  funext l
  by_cases h : ∃ i : Fin X.n, (α ≫ β).toFun i.succ = l.succ
  · obtain ⟨i, hi⟩ := h
    rw [powFun_of (isPi_comp hα hβ) z hi]
    have h0 : α.toFun i.succ ≠ 0 := fun h0 => by
      simp only [comp_toFun, Function.comp_apply, h0, β.map_zero] at hi
      exact Fin.succ_ne_zero l hi.symm
    obtain ⟨j, hj⟩ := Fin.exists_succ_eq.2 h0
    rw [powFun_of hβ _ (show β.toFun j.succ = l.succ by
      rw [hj]; exact hi), powFun_of hα z hj.symm]
  · rw [powFun_none _ z h]
    by_cases h' : ∃ j : Fin Y.n, β.toFun j.succ = l.succ
    · obtain ⟨j, hj⟩ := h'
      rw [powFun_of hβ _ hj]
      refine (powFun_none α z fun ⟨i, hi⟩ => h ⟨i, ?_⟩).symm
      simp only [comp_toFun, Function.comp_apply, hi, hj]
    · rw [powFun_none _ _ h']

variable (Z)

/-- **`R Z`, `(R Z)(𝐧) = Zⁿ`**, a `Π`-diagram. -/
noncomputable def Rfun : PiCat ⥤ PtSSet.{u} where
  obj X := pow Z X.obj.n
  map α := powMap α.hom
  map_id X := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun z => powFun_id z
  map_comp α β := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun z =>
    powFun_comp α.property β.property z

lemma Rfun_reduced (q : SimplexCategoryᵒᵖ) : Subsingleton (((Rfun Z).obj (P 0)).obj q) :=
  inferInstanceAs (Subsingleton (Fin 0 → Z.obj q))

/-! ### Functoriality in `Z` -/

variable {Z} {Z' : PtSSet.{u}}

/-- `fⁿ : Zⁿ ⟶ Z'ⁿ`. -/
def powMapZ (f : Z ⟶ Z') (n : ℕ) : pow Z n ⟶ pow Z' n where
  app k := ⟨fun z i => (f.app k).toFun (z i), funext fun _ => (f.app k).map_point⟩
  naturality _ _ θ := Pointed.Hom.ext <| funext fun z => funext fun i =>
    (app_naturality_toFun f θ (z i))

lemma powFun_powMapZ (f : Z ⟶ Z') {X Y : FinPt} (α : X ⟶ Y) {k : SimplexCategoryᵒᵖ}
    (z : Fin X.n → Z.obj k) (j : Fin Y.n) :
    powFun α (fun i => (f.app k).toFun (z i)) j = (f.app k).toFun (powFun α z j) := by
  by_cases h : ∃ i : Fin X.n, α.toFun i.succ = j.succ
  · simp only [powFun, dite_eq_left h]
  · simp only [powFun, dite_eq_right h, (f.app k).map_point]

/-- `R f : R Z ⟶ R Z'`. -/
noncomputable def RfunMap (f : Z ⟶ Z') : Rfun Z ⟶ Rfun Z' where
  app X := powMapZ f X.obj.n
  naturality _ _ α := NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun z =>
    funext fun j => (powFun_powMapZ f α.hom z j).symm

/-! ### Reduced `Π`-diagrams and the adjunction -/

/-- Reduced `Π`-diagrams: `X(𝟎)` is the point. -/
def redProp : ObjectProperty (PiCat ⥤ PtSSet.{u}) :=
  fun X => ∀ q, Subsingleton ((X.obj (P 0)).obj q)

/-- The category of reduced `Π`-diagrams. -/
abbrev RedPi := redProp.FullSubcategory

/-- **`R : sSet_* ⥤ reduced Π-diagrams`**. -/
noncomputable def R : PtSSet.{u} ⥤ RedPi where
  obj Z := ⟨Rfun Z, Rfun_reduced Z⟩
  map f := ObjectProperty.homMk (RfunMap f)
  map_id _ := ObjectProperty.hom_ext _ (NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext fun _ => rfl)
  map_comp _ _ := ObjectProperty.hom_ext _ (NatTrans.ext <| funext fun _ => NatTrans.ext <|
    funext fun _ => Pointed.Hom.ext <| funext fun _ => rfl)

/-- **`L X = X(𝟏)`**. -/
def L : RedPi ⥤ PtSSet.{u} := redProp.ι ⋙ (evaluation PiCat PtSSet.{u}).obj (P 1)

/-- The projection `ρ_j : Y ⟶ 𝟏` in `Π` for any object `Y`. -/
def rhoY (Y : PiCat) (j : Fin Y.obj.n) : Y ⟶ P 1 := ⟨FinPt.proj Y.obj.n j, isPi_proj _ j⟩

lemma proj_comp_of {Y Y' : FinPt} {α : Y ⟶ Y'} (hα : IsPi α) {i : Fin Y.n} {j : Fin Y'.n}
    (h : α.toFun i.succ = j.succ) : α ≫ FinPt.proj Y'.n j = FinPt.proj Y.n i := by
  ext x
  simp only [comp_toFun, Function.comp_apply, FinPt.proj]
  by_cases hx : x = i.succ
  · subst hx; simp [h]
  · rw [ite_eq_right hx, ite_eq_right]
    intro hx'
    exact hx ((isPi_iff_injOn α).1 hα _ _ (hx'.trans h.symm)
      (by rw [hx']; exact Fin.succ_ne_zero j))

lemma proj_comp_none {Y Y' : FinPt} (α : Y ⟶ Y') {j : Fin Y'.n}
    (h : ¬ ∃ i : Fin Y.n, α.toFun i.succ = j.succ) :
    α ≫ FinPt.proj Y'.n j = FinPt.zeroHom Y (FinPt.of 1) := by
  ext x
  simp only [comp_toFun, Function.comp_apply, FinPt.proj, FinPt.zeroHom]
  rw [ite_eq_right]
  intro hx
  induction x using Fin.cases with
  | zero => rw [α.map_zero] at hx; exact Fin.succ_ne_zero j hx.symm
  | succ i => exact h ⟨i, hx⟩

lemma isPi_toZero (Y : FinPt) : IsPi (FinPt.toZero Y) := fun j => Fin.elim0 j

lemma isPi_fromZero (Y : FinPt) : IsPi (FinPt.fromZero Y) := by
  rw [isPi_iff_injOn]; intro x y _ h; exact absurd rfl h

/-- The zero map `Y ⟶ 𝟏` in `Π`. -/
def zeroPi (Y : PiCat) : Y ⟶ P 1 :=
  ⟨FinPt.zeroHom Y.obj (FinPt.of 1),
    (FinPt.zeroHom_eq _ _) ▸ isPi_comp (isPi_toZero _) (isPi_fromZero _)⟩

/-- `Y ⟶ 𝟎` in `Π`. -/
def zY (Y : PiCat) : Y ⟶ P 0 := ⟨FinPt.toZero Y.obj, isPi_toZero _⟩

/-- `𝟎 ⟶ 𝟏` in `Π`. -/
def z01 : P 0 ⟶ P 1 := ⟨FinPt.fromZero _, isPi_fromZero _⟩

lemma zeroPi_eq (Y : PiCat) : zeroPi Y = zY Y ≫ z01 :=
  WideSubcategory.hom_ext _ (FinPt.zeroHom_eq _ _)

/-- A reduced diagram sends the zero map to the constant map. -/
lemma red_zero (X : RedPi) (Y : PiCat) (k : SimplexCategoryᵒᵖ) (x : (X.obj.obj Y).obj k) :
    ((X.obj.map (zeroPi Y)).app k).toFun x = ((X.obj.obj (P 1)).obj k).point := by
  rw [zeroPi_eq, Functor.map_comp, NatTrans.comp_app]
  change ((X.obj.map z01).app k).toFun (((X.obj.map (zY Y)).app k).toFun x) = _
  have := X.property k
  rw [Subsingleton.elim (((X.obj.map (zY Y)).app k).toFun x) ((X.obj.obj (P 0)).obj k).point]
  exact ((X.obj.map _).app k).map_point

/-- The adjunct `X ⟶ R Z` of `f : X(𝟏) ⟶ Z`: `x ↦ (f(X(ρ_j) x))_j`. -/
noncomputable def toR (X : RedPi) (f : X.obj.obj (P 1) ⟶ Z) : X ⟶ R.obj Z :=
  ObjectProperty.homMk
    { app := fun Y =>
        { app := fun k => ⟨fun x j => (f.app k).toFun (((X.obj.map (rhoY Y j)).app k).toFun x),
            funext fun j => by
              rw [((X.obj.map (rhoY Y j)).app k).map_point, (f.app k).map_point]; rfl⟩
          naturality := fun k l θ => Pointed.Hom.ext <| funext fun x => funext fun j => by
            change (f.app l).toFun (((X.obj.map (rhoY Y j)).app l).toFun
                (((X.obj.obj Y).map θ).toFun x)) =
              (Z.map θ).toFun ((f.app k).toFun (((X.obj.map (rhoY Y j)).app k).toFun x))
            rw [app_naturality_toFun (X.obj.map (rhoY Y j)), app_naturality_toFun f] }
      naturality := fun Y Y' α => NatTrans.ext <| funext fun k => Pointed.Hom.ext <|
        funext fun x => funext fun j => by
          change (f.app k).toFun (((X.obj.map (rhoY Y' j)).app k).toFun
              (((X.obj.map α).app k).toFun x)) =
            powFun α.hom (fun i => (f.app k).toFun (((X.obj.map (rhoY Y i)).app k).toFun x)) j
          by_cases h : ∃ i : Fin Y.obj.n, α.hom.toFun i.succ = j.succ
          · obtain ⟨i, hi⟩ := h
            rw [powFun_of α.property _ hi]
            have e : α ≫ rhoY Y' j = rhoY Y i :=
              WideSubcategory.hom_ext _ (proj_comp_of α.property hi)
            rw [← e, Functor.map_comp, NatTrans.comp_app]; rfl
          · rw [powFun_none _ _ h]
            have e : α ≫ rhoY Y' j = zeroPi Y :=
              WideSubcategory.hom_ext _ (proj_comp_none α.hom h)
            change (f.app k).toFun (((X.obj.map α ≫ X.obj.map (rhoY Y' j)).app k).toFun x) = _
            rw [← Functor.map_comp, e, red_zero, (f.app k).map_point] }

/-- Evaluation at the unique coordinate, `Z¹ ⟶ Z`. -/
def ev0 (Z : PtSSet.{u}) : pow Z 1 ⟶ Z where
  app k := ⟨fun z => z 0, rfl⟩
  naturality _ _ _ := rfl

/-- The adjunct `X(𝟏) ⟶ Z` of `φ : X ⟶ R Z`. -/
noncomputable def fromR (X : RedPi) (φ : X ⟶ R.obj Z) : X.obj.obj (P 1) ⟶ Z :=
  φ.hom.app (P 1) ≫ ev0 Z

lemma rhoY_one : rhoY (P 1) 0 = 𝟙 (P 1) := by
  refine WideSubcategory.hom_ext _ (FinPt.hom_ext fun x => ?_)
  fin_cases x <;> rfl

/-- **The bijection `Hom(L X, Z) ≃ Hom(X, R Z)`.** -/
noncomputable def homEquiv (X : RedPi) (Z : PtSSet.{u}) : (L.obj X ⟶ Z) ≃ (X ⟶ R.obj Z) where
  toFun := toR X
  invFun := fromR X
  left_inv f := by
    refine NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun x => ?_
    change (f.app k).toFun (((X.obj.map (rhoY (P 1) 0)).app k).toFun x) = (f.app k).toFun x
    rw [rhoY_one, CategoryTheory.Functor.map_id]; rfl
  right_inv φ := by
    refine ObjectProperty.hom_ext _ (NatTrans.ext <| funext fun Y => NatTrans.ext <|
      funext fun k => Pointed.Hom.ext <| funext fun x => funext fun j => ?_)
    change ((φ.hom.app (P 1)).app k).toFun (((X.obj.map (rhoY Y j)).app k).toFun x) 0 =
      ((φ.hom.app Y).app k).toFun x j
    have hn := congrArg (fun ψ => (ψ.app k).toFun x) (φ.hom.naturality (rhoY Y j))
    change ((φ.hom.app (P 1)).app k).toFun (((X.obj.map (rhoY Y j)).app k).toFun x) =
      powFun (FinPt.proj Y.obj.n j) (((φ.hom.app Y).app k).toFun x) at hn
    rw [hn]
    exact powFun_of (isPi_proj _ j) _ (show (FinPt.proj Y.obj.n j).toFun j.succ = (0 : Fin 1).succ by
      simp [FinPt.proj])

/-- **`L ⊣ R` on reduced `Π`-diagrams.** -/
noncomputable def segalAdj : L ⊣ R :=
  Adjunction.mkOfHomEquiv
    { homEquiv := homEquiv
      homEquiv_naturality_left_symm := fun _ _ => rfl
      homEquiv_naturality_right := fun _ _ => rfl }

/-- **The unit is the Segal map** `δ : X(𝐧) → X(𝟏)ⁿ`, `x ↦ (X(ρ_j) x)_j`. -/
theorem segalAdj_unit_app (X : RedPi) (Y : PiCat) (k : SimplexCategoryᵒᵖ)
    (x : (X.obj.obj Y).obj k) :
    (((segalAdj.unit.app X).hom.app Y).app k).toFun x =
      fun j => ((X.obj.map (rhoY Y j)).app k).toFun x := rfl

/-- **`L R = 1`**: the counit `L R Z = Z¹ ⟶ Z` is an isomorphism. -/
theorem isIso_counit (Z : PtSSet.{u}) : IsIso (segalAdj.counit.app Z) := by
  have e : segalAdj.counit.app Z = ev0 Z := by
    refine NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun z => ?_
    rfl
  rw [e]
  refine ⟨⟨{ app := fun k => ⟨fun z _ => z, rfl⟩, naturality := fun _ _ _ => rfl }, ?_, ?_⟩⟩
  · refine NatTrans.ext <| funext fun k => Pointed.Hom.ext <| funext fun z => funext fun i => ?_
    change z 0 = z i
    rw [Subsingleton.elim i 0]
  · rfl

end StableAdams.GammaSpaceHomotopyTheory.UniverseGeneralGammaRectification.PiSegal
