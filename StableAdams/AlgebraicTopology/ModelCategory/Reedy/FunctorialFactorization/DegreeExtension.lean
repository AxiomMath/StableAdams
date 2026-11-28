


module

public import StableAdams.AlgebraicTopology.ModelCategory.Reedy.FunctorialFactorization.LatchingObject
import Mathlib.Data.Finset.Attr
import Mathlib.Tactic.Lemma

@[expose] public section

/-!
# Extending a Reedy diagram by one degree

For `H : R_{<n} → C` and `deg x = n` there is a canonical `κ_x : L_x H → M_x H` with `(a, b)`
component `H(b a)`. An extension of `H` to `R_{≤n}` is the same as an independent choice, for each
`x` of degree `n`, of a factorization `L_x H → H_x → M_x H` of `κ_x`; lower transformations extend
precisely by components commuting with the latching and matching maps.

The extension is built from normal forms: an arrow `f = f⁺ f⁻` is sent to the composite of the
pieces assigned to its inverse part and its direct part.
-/

open CategoryTheory Limits HomotopicalAlgebra MorphismProperty

set_option linter.unusedSectionVars false

namespace StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization

namespace Reedy

universe u v' u'

variable {R : Type u} [SmallCategory R] {W₁ W₂ : MorphismProperty R}
  [W₁.IsMultiplicative] [W₂.IsMultiplicative] (r : ReedyStructure W₁ W₂ ℕ)

lemma obj_eq_of_identities {y z : R} {i : y ⟶ z} (h : MorphismProperty.identities R i) : y = z := by
  cases h; rfl

lemma not_identities_of_deg_ne {y z : R} {i : y ⟶ z} (h : r.deg y ≠ r.deg z) :
    ¬ MorphismProperty.identities R i := fun hi => h (by rw [obj_eq_of_identities hi])

lemma lt_le (n : ℕ) : lt r n ≤ le r n := fun _ (h : r.deg _ < n) => (le_of_lt h : r.deg _ ≤ n)

variable {C : Type u'} [Category.{v'} C] [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C]

variable {n : ℕ} (H : (lt r n).FullSubcategory ⥤ C)

section Kappa

variable {x : R} (hx : r.deg x ≤ n)

/-- A factorization `L_x H → X → M_x H` of `κ_x`. -/
structure Factor where
  obj : C
  ℓ : latching r H hx ⟶ obj
  m : obj ⟶ matching r H hx
  fac : ℓ ≫ m = kappa r H hx

end Kappa

/-- Extension data: a factorization of `κ_x` for every object of degree `n`. -/
abbrev ExtData := ∀ x : {x : R // r.deg x = n}, Factor r H (x.2.le)

/-- Strict extensions of `H` to `R_{≤n}`. -/
abbrev Extension := {G : (le r n).FullSubcategory ⥤ C // ObjectProperty.ιOfLE (lt_le r n) ⋙ G = H}

namespace Glue

variable {H} (D : ExtData r H)

/-- The objects of the glued diagram. -/
noncomputable def Xo (y : R) (_ : r.deg y ≤ n) : C :=
  if h : r.deg y < n then H.obj ⟨y, h⟩ else (D ⟨y, by omega⟩).obj

variable {r}

lemma Xo_lt {y : R} (hy : r.deg y ≤ n) (h : r.deg y < n) : Xo r D y hy = H.obj ⟨y, h⟩ := dite_eq_left h

lemma Xo_eq {y : R} (hy : r.deg y ≤ n) (h : r.deg y = n) : Xo r D y hy = (D ⟨y, h⟩).obj :=
  dite_eq_right (by omega)

lemma Xo_congr {y z : R} (hy : r.deg y ≤ n) (hz : r.deg z ≤ n) (h : y = z) :
    Xo r D y hy = Xo r D z hz := by subst h; rfl

/-- The piece assigned to an inverse arrow. -/
noncomputable def invPart {y z : R} (i : y ⟶ z) (hi : W₁ i) (hy : r.deg y ≤ n) :
    Xo r D y hy ⟶ Xo r D z (le_trans (r.le₁ i hi) hy) :=
  if hz : r.deg z < n then
    if hy' : r.deg y < n then
      eqToHom (Xo_lt D hy hy') ≫ H.map (ObjectProperty.homMk i) ≫ eqToHom (Xo_lt D _ hz).symm
    else
      eqToHom (Xo_eq D hy (by omega)) ≫ (D ⟨y, by omega⟩).m ≫
        matchπ r H (n := n) (le_of_eq (by omega : r.deg y = n))
          ⟨z, i, hi, not_identities_of_deg_ne r (by omega)⟩ ≫ eqToHom (Xo_lt D _ hz).symm
  else
    eqToHom (Xo_congr D _ _ (obj_eq_of_identities
      (r.identities_of_prop₁_of_eq hi (by have := r.le₁ i hi; omega))))

/-- The piece assigned to a direct arrow. -/
noncomputable def dirPart {z y : R} (p : z ⟶ y) (hp : W₂ p) (hy : r.deg y ≤ n) :
    Xo r D z (le_trans (r.le₂ p hp) hy) ⟶ Xo r D y hy :=
  if hz : r.deg z < n then
    if hy' : r.deg y < n then
      eqToHom (Xo_lt D _ hz) ≫ H.map (ObjectProperty.homMk p) ≫ eqToHom (Xo_lt D hy hy').symm
    else
      eqToHom (Xo_lt D _ hz) ≫
        latchι r H (n := n) (le_of_eq (by omega : r.deg y = n))
          ⟨z, p, hp, not_identities_of_deg_ne r (by omega)⟩ ≫ (D ⟨y, by omega⟩).ℓ ≫
        eqToHom (Xo_eq D hy (by omega)).symm
  else
    eqToHom (Xo_congr D _ _ (obj_eq_of_identities
      (r.identities_of_prop₂_of_eq hp (by have := r.le₂ p hp; omega))))

lemma invPart_lt {y z : R} (i : y ⟶ z) (hi : W₁ i) (hy : r.deg y ≤ n) (hy' : r.deg y < n) :
    invPart D i hi hy = eqToHom (Xo_lt D hy hy') ≫ H.map (ObjectProperty.homMk i) ≫
      eqToHom (Xo_lt D _ (lt_of_le_of_lt (r.le₁ i hi) hy')).symm := by
  rw [invPart, dite_eq_left (lt_of_le_of_lt (r.le₁ i hi) hy'), dite_eq_left hy']

lemma invPart_eq {y z : R} (i : y ⟶ z) (hi : W₁ i) (hy : r.deg y ≤ n) (hy' : r.deg y = n)
    (hz : r.deg z < n) :
    invPart D i hi hy = eqToHom (Xo_eq D hy hy') ≫ (D ⟨y, hy'⟩).m ≫
      matchπ r H (n := n) hy'.le ⟨z, i, hi, not_identities_of_deg_ne r (by omega)⟩ ≫
        eqToHom (Xo_lt D _ hz).symm := by
  rw [invPart, dite_eq_left hz, dite_eq_right (by omega)]

lemma dirPart_lt {z y : R} (p : z ⟶ y) (hp : W₂ p) (hy : r.deg y ≤ n) (hy' : r.deg y < n) :
    dirPart D p hp hy = eqToHom (Xo_lt D _ (lt_of_le_of_lt (r.le₂ p hp) hy')) ≫
      H.map (ObjectProperty.homMk p) ≫ eqToHom (Xo_lt D hy hy').symm := by
  rw [dirPart, dite_eq_left (lt_of_le_of_lt (r.le₂ p hp) hy'), dite_eq_left hy']

lemma dirPart_eq {z y : R} (p : z ⟶ y) (hp : W₂ p) (hy : r.deg y ≤ n) (hy' : r.deg y = n)
    (hz : r.deg z < n) :
    dirPart D p hp hy = eqToHom (Xo_lt D _ hz) ≫
      latchι r H (n := n) hy'.le ⟨z, p, hp, not_identities_of_deg_ne r (by omega)⟩ ≫
        (D ⟨y, hy'⟩).ℓ ≫ eqToHom (Xo_eq D hy hy').symm := by
  rw [dirPart, dite_eq_left hz, dite_eq_right (by omega)]

lemma invPart_id (y : R) (hy : r.deg y ≤ n) : invPart D (𝟙 y) (W₁.id_mem y) hy = 𝟙 _ := by
  by_cases h : r.deg y < n
  · rw [invPart_lt D _ _ hy h]
    erw [CategoryTheory.Functor.map_id]
    simp
  · rw [invPart, dite_eq_right h]
    exact eqToHom_refl _ _

lemma dirPart_id (y : R) (hy : r.deg y ≤ n) : dirPart D (𝟙 y) (W₂.id_mem y) hy = 𝟙 _ := by
  by_cases h : r.deg y < n
  · rw [dirPart_lt D _ _ hy h]
    erw [CategoryTheory.Functor.map_id]
    simp
  · rw [dirPart, dite_eq_right h]
    exact eqToHom_refl _ _

lemma invPart_congr {y z : R} {i i' : y ⟶ z} (h : i = i') (hi : W₁ i) (hi' : W₁ i') (hy : r.deg y ≤ n) :
    invPart D i hi hy = invPart D i' hi' hy := by subst h; rfl

lemma dirPart_congr {z y : R} {p p' : z ⟶ y} (h : p = p') (hp : W₂ p) (hp' : W₂ p') (hy : r.deg y ≤ n) :
    dirPart D p hp hy = dirPart D p' hp' hy := by subst h; rfl

omit [HasColimitsOfSize.{u, u} C] in
lemma matchπ_w {x : R} (hx : r.deg x ≤ n) {b b' : MatchObj W₁ x} (g : b ⟶ b') :
    matchπ r H hx b ≫ H.map (ObjectProperty.homMk g.hom) = matchπ r H hx b' :=
  limit.w (matchDiag r hx ⋙ H) g

omit [HasLimitsOfSize.{u, u} C] in
lemma latchι_w {x : R} (hx : r.deg x ≤ n) {a a' : LatchObj W₂ x} (g : a ⟶ a') :
    H.map (ObjectProperty.homMk g.hom) ≫ latchι r H hx a' = latchι r H hx a :=
  colimit.w (latchDiag r hx ⋙ H) g

@[reassoc]
lemma H_map_comp {y z w : (lt r n).FullSubcategory} (f : y.obj ⟶ z.obj) (g : z.obj ⟶ w.obj) :
    H.map (ObjectProperty.homMk (f ≫ g)) =
      H.map (ObjectProperty.homMk f) ≫ H.map (ObjectProperty.homMk g) :=
  H.map_comp (ObjectProperty.homMk f) (ObjectProperty.homMk g)

/-- Pure inverse composites. -/
lemma invPart_comp {y z w : R} (i : y ⟶ z) (i' : z ⟶ w) (hi : W₁ i) (hi' : W₁ i')
    (hy : r.deg y ≤ n) :
    invPart D (i ≫ i') (W₁.comp_mem _ _ hi hi') hy =
      invPart D i hi hy ≫ invPart D i' hi' (le_trans (r.le₁ i hi) hy) := by
  have hzy := r.le₁ i hi
  have hwz := r.le₁ i' hi'
  by_cases hy' : r.deg y < n
  · rw [invPart_lt D _ _ hy hy', invPart_lt D _ _ hy hy', invPart_lt D _ _ _ (by omega)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [H_map_comp (y := ⟨y, hy'⟩) (z := ⟨z, by omega⟩) (w := ⟨w, by omega⟩), Category.assoc]
  · by_cases hz : r.deg z < n
    · rw [invPart_eq D _ _ hy (by omega) (by omega), invPart_eq D _ _ hy (by omega) hz,
        invPart_lt D _ _ _ hz]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← matchπ_w (H := H) (le_of_eq (by omega : r.deg y = n))
        (b := ⟨z, i, hi, not_identities_of_deg_ne r (by omega)⟩)
        (b' := ⟨w, i ≫ i', W₁.comp_mem _ _ hi hi', not_identities_of_deg_ne r (by omega)⟩)
        ⟨i', hi', rfl⟩, Category.assoc]
    · have hid := r.identities_of_prop₁_of_eq hi (by omega)
      cases hid
      rw [invPart_id]
      exact (invPart_congr D (Category.id_comp i') _ _ hy).trans (Category.id_comp _).symm

/-- Pure direct composites. -/
lemma dirPart_comp {z y w : R} (p : z ⟶ y) (p' : y ⟶ w) (hp : W₂ p) (hp' : W₂ p')
    (hw : r.deg w ≤ n) :
    dirPart D (p ≫ p') (W₂.comp_mem _ _ hp hp') hw =
      dirPart D p hp (le_trans (r.le₂ p' hp') hw) ≫ dirPart D p' hp' hw := by
  have hzy := r.le₂ p hp
  have hyw := r.le₂ p' hp'
  by_cases hw' : r.deg w < n
  · rw [dirPart_lt D _ _ hw hw', dirPart_lt D _ _ hw hw', dirPart_lt D _ _ _ (by omega)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [H_map_comp (y := ⟨z, by omega⟩) (z := ⟨y, by omega⟩) (w := ⟨w, hw'⟩), Category.assoc]
  · by_cases hy : r.deg y < n
    · rw [dirPart_eq D _ _ hw (by omega) (by omega), dirPart_eq D _ _ hw (by omega) hy,
        dirPart_lt D _ _ _ hy]
      simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
      rw [← latchι_w (H := H) (le_of_eq (by omega : r.deg w = n))
        (a := ⟨z, p ≫ p', W₂.comp_mem _ _ hp hp', not_identities_of_deg_ne r (by omega)⟩)
        (a' := ⟨y, p', hp', not_identities_of_deg_ne r (by omega)⟩) ⟨p, hp, rfl⟩, Category.assoc]
    · have hid := r.identities_of_prop₂_of_eq hp' (by omega)
      cases hid
      rw [dirPart_id]
      exact (dirPart_congr D (Category.comp_id p) _ _ hw).trans (Category.comp_id _).symm

/-- **Mixed compatibility**: a direct arrow followed by an inverse arrow is assigned the composite
of the pieces of its normal form. -/
lemma dirPart_invPart {z y w : R} (p : z ⟶ y) (i : y ⟶ w) (hp : W₂ p) (hi : W₁ i) (hy : r.deg y ≤ n)
    (fac : W₁.MapFactorizationData W₂ (p ≫ i)) :
    dirPart D p hp hy ≫ invPart D i hi hy =
      invPart D fac.i fac.hi (le_trans (r.le₂ p hp) hy) ≫
        dirPart D fac.p fac.hp (le_trans (r.le₁ i hi) hy) := by
  have hzy := r.le₂ p hp
  have hwy := r.le₁ i hi
  have hZz := r.le₁ fac.i fac.hi
  have hZw := r.le₂ fac.p fac.hp
  have := r.subsingleton_mapFactorizationData (p ≫ i)
  by_cases hy' : r.deg y < n
  · rw [dirPart_lt D _ _ hy hy', invPart_lt D _ _ hy hy', invPart_lt D _ _ _ (by omega),
      dirPart_lt D _ _ _ (by omega)]
    simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
    rw [← H_map_comp_assoc (y := ⟨z, by omega⟩) (z := ⟨y, hy'⟩) (w := ⟨w, by omega⟩),
      ← H_map_comp_assoc (y := ⟨z, by omega⟩) (z := ⟨fac.Z, by omega⟩) (w := ⟨w, by omega⟩), fac.fac]
  · by_cases hpid : MorphismProperty.identities R p
    · cases hpid
      obtain rfl : fac = ⟨w, i, 𝟙 w, by simp, hi, W₂.id_mem w⟩ := Subsingleton.elim _ _
      dsimp only
      rw [dirPart_id, dirPart_id, Category.id_comp, Category.comp_id]
    · by_cases hiid : MorphismProperty.identities R i
      · cases hiid
        obtain rfl : fac = ⟨z, 𝟙 z, p, by simp, W₁.id_mem z, hp⟩ := Subsingleton.elim _ _
        dsimp only
        rw [invPart_id, invPart_id, Category.id_comp, Category.comp_id]
      · have hz : r.deg z < n := by have := r.lt₂ p hp hpid; omega
        have hw : r.deg w < n := by have := r.lt₁ i hi hiid; omega
        rw [dirPart_eq D _ _ hy (by omega) hz, invPart_eq D _ _ hy (by omega) hw,
          invPart_lt D _ _ _ hz, dirPart_lt D _ _ _ hw]
        simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
        rw [reassoc_of% (D ⟨y, by omega⟩).fac, latchι_kappa_matchπ_assoc,
          ← H_map_comp_assoc (y := ⟨z, hz⟩) (z := ⟨fac.Z, by omega⟩) (w := ⟨w, hw⟩), fac.fac]

/-- The arrow assigned to a factorization. -/
noncomputable def mapOf {x y : R} {f : x ⟶ y} (fac : W₁.MapFactorizationData W₂ f) (hx : r.deg x ≤ n)
    (hy : r.deg y ≤ n) : Xo r D x hx ⟶ Xo r D y hy :=
  invPart D fac.i fac.hi hx ≫ dirPart D fac.p fac.hp hy

lemma mapOf_eq {x y : R} {f : x ⟶ y} (fac fac' : W₁.MapFactorizationData W₂ f) (hx : r.deg x ≤ n)
    (hy : r.deg y ≤ n) : mapOf D fac hx hy = mapOf D fac' hx hy := by
  have := r.subsingleton_mapFactorizationData f
  rw [Subsingleton.elim fac fac']

variable (r) in
/-- **The glued extension** of `H` to `R_{≤n}`: an arrow is sent to the composite of the pieces of
its normal form. -/
noncomputable abbrev extend : (le r n).FullSubcategory ⥤ C where
  obj y := Xo r D y.obj y.property
  map {y y'} f := mapOf D (r.mapFactorizationData f.hom) y.property y'.property
  map_id y := by
    refine (mapOf_eq D _ ⟨y.obj, 𝟙 _, 𝟙 _, by simp, W₁.id_mem _, W₂.id_mem _⟩ _ _).trans ?_
    rw [mapOf]
    dsimp only
    rw [invPart_id, dirPart_id, Category.comp_id]
  map_comp {y y' y''} f g := by
    let ff := r.mapFactorizationData f.hom
    let fg := r.mapFactorizationData g.hom
    let fm := r.mapFactorizationData (ff.p ≫ fg.i)
    refine (mapOf_eq D _ ⟨fm.Z, ff.i ≫ fm.i, fm.p ≫ fg.p, by
      simp only [Category.assoc, MorphismProperty.MapFactorizationData.fac_assoc,
        MorphismProperty.MapFactorizationData.fac, fm, ff, fg]; rfl,
      W₁.comp_mem _ _ ff.hi fm.hi, W₂.comp_mem _ _ fm.hp fg.hp⟩ _ _).trans ?_
    rw [mapOf]
    dsimp only
    rw [invPart_comp D ff.i fm.i ff.hi fm.hi, dirPart_comp D fm.p fg.p fm.hp fg.hp]
    simp only [mapOf, Category.assoc]
    rw [← reassoc_of% (dirPart_invPart D ff.p fg.i ff.hp fg.hi y'.property fm)]

lemma extend_map {y y' : (le r n).FullSubcategory} (f : y ⟶ y') (fac : W₁.MapFactorizationData W₂ f.hom) :
    (extend r D).map f = mapOf D fac y.property y'.property :=
  mapOf_eq D _ _ _ _

/-- **The glued diagram restricts to `H`.** -/
theorem extend_restrict : ObjectProperty.ιOfLE (lt_le r n) ⋙ extend r D = H := by
  refine CategoryTheory.Functor.ext (fun y => Xo_lt D (le_of_lt y.property) y.property) fun y y' f => ?_
  change mapOf D (r.mapFactorizationData f.hom) _ _ = _
  have fac := r.mapFactorizationData f.hom
  rw [mapOf_eq D _ fac, mapOf, invPart_lt D _ _ _ y.property, dirPart_lt D _ _ _ y'.property]
  simp only [Category.assoc, eqToHom_trans_assoc, eqToHom_refl, Category.id_comp]
  rw [← H_map_comp_assoc (y := ⟨y.obj, y.property⟩) (z := ⟨fac.Z, lt_of_le_of_lt (r.le₁ _ fac.hi) y.property⟩)
    (w := ⟨y'.obj, y'.property⟩), fac.fac]
  rfl

end Glue

section Data

variable {r} {H}

variable (G : (le r n).FullSubcategory ⥤ C) (hG : ObjectProperty.ιOfLE (lt_le r n) ⋙ G = H)

include hG

omit [HasColimitsOfSize.{u, u} C] [HasLimitsOfSize.{u, u} C] in
lemma objEq {s : R} (hs : r.deg s < n) : H.obj ⟨s, hs⟩ = G.obj ⟨s, le_of_lt hs⟩ := by
  rw [← hG]; rfl

/-- The latching cocone of an extension. -/
def extLatchCocone (x : {x : R // r.deg x = n}) : Cocone (latchDiag r x.2.le ⋙ H) where
  pt := G.obj ⟨x.1, x.2.le⟩
  ι :=
    { app := fun a => eqToHom (objEq G hG (lt_of_lt_of_le a.deg_lt x.2.le)) ≫
        G.map (ObjectProperty.homMk a.hom)
      naturality := fun a a' g => by
        subst hG
        dsimp
        simp only [Category.comp_id]
        erw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.id_comp, ← G.map_comp]
        congr 1
        ext
        exact g.w }

/-- The matching cone of an extension. -/
def extMatchCone (x : {x : R // r.deg x = n}) : Cone (matchDiag r x.2.le ⋙ H) where
  pt := G.obj ⟨x.1, x.2.le⟩
  π :=
    { app := fun b => G.map (ObjectProperty.homMk b.hom) ≫
        eqToHom (objEq G hG (lt_of_lt_of_le b.deg_lt x.2.le)).symm
      naturality := fun b b' g => by
        subst hG
        dsimp
        simp only [Category.id_comp]
        erw [eqToHom_refl, eqToHom_refl, Category.comp_id, Category.comp_id, ← G.map_comp]
        congr 1
        ext
        exact g.w.symm }

/-- The latching map of an extension at a degree-`n` object. -/
noncomputable def extℓ (x : {x : R // r.deg x = n}) : latching r H x.2.le ⟶ G.obj ⟨x.1, x.2.le⟩ :=
  colimit.desc _ (extLatchCocone G hG x)

/-- The matching map of an extension at a degree-`n` object. -/
noncomputable def extm (x : {x : R // r.deg x = n}) : G.obj ⟨x.1, x.2.le⟩ ⟶ matching r H x.2.le :=
  limit.lift _ (extMatchCone G hG x)

@[reassoc (attr := simp)]
lemma latchι_extℓ (x : {x : R // r.deg x = n}) (a : LatchObj W₂ x.1) :
    latchι r H x.2.le a ≫ extℓ G hG x =
      eqToHom (objEq G hG (lt_of_lt_of_le a.deg_lt x.2.le)) ≫ G.map (ObjectProperty.homMk a.hom) :=
  colimit.ι_desc _ _

@[reassoc (attr := simp)]
lemma extm_matchπ (x : {x : R // r.deg x = n}) (b : MatchObj W₁ x.1) :
    extm G hG x ≫ matchπ r H x.2.le b =
      G.map (ObjectProperty.homMk b.hom) ≫ eqToHom (objEq G hG (lt_of_lt_of_le b.deg_lt x.2.le)).symm :=
  limit.lift_π _ _

end Data

section Trans

variable {r}

variable {G G' : (le r n).FullSubcategory ⥤ C}
  (α : ObjectProperty.ιOfLE (lt_le r n) ⋙ G ⟶ ObjectProperty.ιOfLE (lt_le r n) ⋙ G')

/-- Compatibility of degree-`n` components with the latching and matching maps. -/
def Compatible (φ : ∀ x : {x : R // r.deg x = n}, G.obj ⟨x.1, x.2.le⟩ ⟶ G'.obj ⟨x.1, x.2.le⟩) : Prop :=
  ∀ x, extℓ G rfl x ≫ φ x = latchingMap r α x.2.le ≫ extℓ G' rfl x ∧
    φ x ≫ extm G' rfl x = extm G rfl x ≫ matchingMap r α x.2.le

namespace TransGlue

variable (φ : ∀ x : {x : R // r.deg x = n}, G.obj ⟨x.1, x.2.le⟩ ⟶ G'.obj ⟨x.1, x.2.le⟩)

/-- The components of the glued transformation. -/
noncomputable def app (y : (le r n).FullSubcategory) : G.obj y ⟶ G'.obj y :=
  if h : r.deg y.obj < n then α.app ⟨y.obj, h⟩ else φ ⟨y.obj, by have := y.property; omega⟩

lemma app_lt (y : (le r n).FullSubcategory) (h : r.deg y.obj < n) : app α φ y = α.app ⟨y.obj, h⟩ :=
  dite_eq_left h

lemma app_eq (y : (le r n).FullSubcategory) (h : r.deg y.obj = n) : app α φ y = φ ⟨y.obj, h⟩ :=
  dite_eq_right (by omega)

variable {α φ}

lemma natural_inv (hφ : Compatible α φ) {y z : (le r n).FullSubcategory} (i : y ⟶ z) (hi : W₁ i.hom) :
    G.map i ≫ app α φ z = app α φ y ≫ G'.map i := by
  have hzy := r.le₁ _ hi
  have hy := y.property
  by_cases hy' : r.deg y.obj < n
  · rw [app_lt α φ y hy', app_lt α φ z (by omega)]
    exact α.naturality (X := ⟨y.obj, hy'⟩) (Y := ⟨z.obj, by omega⟩) (ObjectProperty.homMk i.hom)
  · by_cases hz : r.deg z.obj < n
    · rw [app_lt α φ z hz, app_eq α φ y (by omega)]
      have b : MatchObj W₁ y.obj := ⟨z.obj, i.hom, hi, not_identities_of_deg_ne r (by omega)⟩
      have h₁ := extm_matchπ G rfl ⟨y.obj, (by omega : r.deg y.obj = n)⟩
        ⟨z.obj, i.hom, hi, not_identities_of_deg_ne r (show r.deg y.obj ≠ r.deg z.obj by omega)⟩
      have h₂ := extm_matchπ G' rfl ⟨y.obj, (by omega : r.deg y.obj = n)⟩
        ⟨z.obj, i.hom, hi, not_identities_of_deg_ne r (show r.deg y.obj ≠ r.deg z.obj by omega)⟩
      simp only [eqToHom_refl, Category.comp_id] at h₁ h₂
      have h₃ := matchingMap_matchπ r α (le_of_eq (by omega : r.deg y.obj = n))
        ⟨z.obj, i.hom, hi, not_identities_of_deg_ne r (show r.deg y.obj ≠ r.deg z.obj by omega)⟩
      have h₄ := (hφ ⟨y.obj, by omega⟩).2
      change G.map (ObjectProperty.homMk i.hom) ≫ _ = _ ≫ G'.map (ObjectProperty.homMk i.hom)
      rw [← h₁, ← h₂, Category.assoc]
      erw [← h₃, reassoc_of% h₄]
    · have hid := r.identities_of_prop₁_of_eq hi (by omega)
      obtain ⟨y, hy⟩ := y
      obtain ⟨z, hz⟩ := z
      obtain ⟨i⟩ := i
      dsimp only at hid
      cases hid
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      simp

lemma natural_dir (hφ : Compatible α φ) {z y : (le r n).FullSubcategory} (p : z ⟶ y) (hp : W₂ p.hom) :
    G.map p ≫ app α φ y = app α φ z ≫ G'.map p := by
  have hzy := r.le₂ _ hp
  have hy := y.property
  by_cases hy' : r.deg y.obj < n
  · rw [app_lt α φ y hy', app_lt α φ z (by omega)]
    exact α.naturality (X := ⟨z.obj, by omega⟩) (Y := ⟨y.obj, hy'⟩) (ObjectProperty.homMk p.hom)
  · by_cases hz : r.deg z.obj < n
    · rw [app_lt α φ z hz, app_eq α φ y (by omega)]
      have h₁ := latchι_extℓ G rfl ⟨y.obj, (by omega : r.deg y.obj = n)⟩
        ⟨z.obj, p.hom, hp, not_identities_of_deg_ne r (show r.deg z.obj ≠ r.deg y.obj by omega)⟩
      have h₂ := latchι_extℓ G' rfl ⟨y.obj, (by omega : r.deg y.obj = n)⟩
        ⟨z.obj, p.hom, hp, not_identities_of_deg_ne r (show r.deg z.obj ≠ r.deg y.obj by omega)⟩
      simp only [eqToHom_refl, Category.id_comp] at h₁ h₂
      have h₃ := latchι_latchingMap r α (le_of_eq (by omega : r.deg y.obj = n))
        ⟨z.obj, p.hom, hp, not_identities_of_deg_ne r (show r.deg z.obj ≠ r.deg y.obj by omega)⟩
      have h₄ := (hφ ⟨y.obj, by omega⟩).1
      change G.map (ObjectProperty.homMk p.hom) ≫ _ = _ ≫ G'.map (ObjectProperty.homMk p.hom)
      rw [← h₁, ← h₂, Category.assoc]
      erw [h₄, reassoc_of% h₃]
    · have hid := r.identities_of_prop₂_of_eq hp (by omega)
      obtain ⟨y, hy⟩ := y
      obtain ⟨z, hz⟩ := z
      obtain ⟨p⟩ := p
      dsimp only at hid
      cases hid
      erw [CategoryTheory.Functor.map_id, CategoryTheory.Functor.map_id]
      simp

variable (α φ) in
/-- The glued transformation. -/
noncomputable def trans (hφ : Compatible α φ) : G ⟶ G' where
  app := app α φ
  naturality y y' f := by
    let fac := r.mapFactorizationData f.hom
    have hf : f = (ObjectProperty.homMk fac.i : y ⟶ ⟨fac.Z, le_trans (r.le₁ _ fac.hi) y.property⟩) ≫
        ObjectProperty.homMk fac.p := by ext; exact fac.fac.symm
    rw [hf, G.map_comp, G'.map_comp, Category.assoc, natural_dir hφ _ fac.hp,
      reassoc_of% (natural_inv hφ _ fac.hi)]

end TransGlue

end Trans

end Reedy

end StableAdams.GammaSpaceHomotopyTheory.ReedyFunctorialFactorization
