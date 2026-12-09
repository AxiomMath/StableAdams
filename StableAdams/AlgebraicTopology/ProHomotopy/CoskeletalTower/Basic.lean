module

public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.Section
public import Mathlib.CategoryTheory.Monoidal.Mon
public import Mathlib.Tactic.Bound
public import Mathlib.Tactic.Monotonicity.Lemmas
public import Mathlib.Topology.Sheaves.Presheaf
public import StableAdams.AlgebraicTopology.ProHomotopy.CoskeletalTower.IsomorphismTest
import Mathlib.Tactic.Lemma
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The coskeletal ♮-tower and its isomorphism in `Pro(Ho)`

For a pro-simplicial set `P` (index `I`) the **coskeletal ♮-tower** `natObj P` is the pro-object of
`Ho` indexed by `I × ℕᵒᵖ` with value `coskSection n (P i)` at `(i, n)`. Its transition maps are the
levelwise maps of `P` followed by the tower maps `tau : coskSection m ⟶ coskSection n` (`n ≤ m`).
These are characterized uniquely by `coskEta m ≫ tau = coskEta n` (`coskEta_comp_tau`), using that
precomposition with `coskEta m` is bijective on maps into any Kan `cosk n V` with `n ≤ m`
(`bijective_coskEta_comp_le`).

**Theorem** (`isIso_natMap_of_coskWeq`). If `φ : P ⟶ Q` passes the coskeletal ♮-test after `toHo`
(`Pro.CoskWeq`: for each level separately), then `natMap φ : natObj P ⟶ natObj Q` is an
**isomorphism in `Pro(Ho)`**. The inverse is constructed by the pro-Yoneda criterion from the
germ bijections. These are computed by the bijection
`Germ (natObj P) (cosk m V) ≃ Germ (toHo P) (cosk m V)` (`natGermEquiv`). It uses only levels
`≥ m` through the tower, so no refinement common to all levels is assumed or needed.
-/

noncomputable section

universe u w₁ w₂

open CategoryTheory Limits Opposite Simplicial SSet StableAdams.GammaSpaceHomotopyTheory

namespace StableAdams.EtaleHomotopyType

namespace CoskTest

variable {m n : ℕ}

lemma isIso_trm_unitC (W : SSet.{u}) (hmn : m ≤ n) :
    IsIso ((SimplicialObject.truncation m).map (unitC W n)) := by
  suffices h : ∀ c, IsIso (((SimplicialObject.truncation m).map (unitC W n)).app c) from
    NatIso.isIso_of_isIso_app _
  intro c
  obtain ⟨⟨k, hk⟩⟩ := c
  rw [isIso_iff_bijective]
  have hk' : k.len ≤ n := le_trans hk hmn
  exact bijective_unit_app W (k := k.len) hk'

/-- Precomposition with the level-`n` unit is bijective on `Ho`-maps into a Kan `cosk m V`,
`m ≤ n`. -/
lemma bijective_unitC_comp_le (W : SSet.{u}) (hmn : m ≤ n) (V : SSet.Truncated.{u} m)
    [KanComplex ((coskT m).obj V)] :
    Function.Bijective (fun f : toHo.obj ((coskT n).obj ((SimplicialObject.truncation n).obj W)) ⟶
      toHo.obj ((coskT m).obj V) => toHo.map (unitC W n) ≫ f) := by
  let A := (coskT n).obj ((SimplicialObject.truncation n).obj W)
  have hiso : IsIso ((toHTr.{u} m).map (unitC W n)) := by
    have := isIso_trm_unitC W hmn
    change IsIso ((CategoryTheory.Quotient.functor (tRel.{u} m)).map
      ((SimplicialObject.truncation m).map (unitC W n)))
    infer_instance
  have hpre : Function.Bijective (fun φ : (toHTr.{u} m).obj A ⟶ (⟨V⟩ : hTr.{u} m) =>
      (toHTr m).map (unitC W n) ≫ φ) := by
    refine Function.bijective_iff_has_inverse.2
      ⟨fun ψ => inv ((toHTr.{u} m).map (unitC W n)) ≫ ψ, fun φ => ?_, fun ψ => ?_⟩
    · simp
    · simp
  have hc : (fun f : toHo.obj A ⟶ toHo.obj ((coskT m).obj V) => toHo.map (unitC W n) ≫ f) =
      hTrToHo W V ∘ (fun φ => (toHTr m).map (unitC W n) ≫ φ) ∘ (hTrHoEquiv V A).symm := by
    funext f
    simp only [Function.comp_apply, hTrToHo_naturality]
    congr 1
    exact ((hTrHoEquiv V A).apply_symm_apply f).symm
  rw [hc]
  exact hTrToHo_bijective.comp (hpre.comp (hTrHoEquiv V A).symm.bijective)

/-- **Precomposition with `coskEta n`** is bijective on maps into a Kan `cosk m V`, `m ≤ n`. -/
lemma bijective_coskEta_comp_le (K : SSet.{u}) (hmn : m ≤ n) (V : SSet.Truncated.{u} m)
    [KanComplex ((coskT m).obj V)] :
    Function.Bijective (fun f : (coskSection n).obj K ⟶ toHo.obj ((coskT m).obj V) =>
      (coskEta n).app K ≫ f) := by
  have hw : IsIso (toHo.map (iR.app K)) :=
    (SSetW.weakEquivalences.{u}).Q_inverts _ (iR_weq K)
  have hc : (fun f : (coskSection n).obj K ⟶ toHo.obj ((coskT m).obj V) =>
      (coskEta n).app K ≫ f) =
      (fun g => toHo.map (iR.app K) ≫ g) ∘
        (fun f => toHo.map (unitC (fibR.obj K) n) ≫ f) := by
    funext f
    change toHo.map (iR.app K ≫ unitC (fibR.obj K) n) ≫ f = _
    rw [Functor.map_comp, Category.assoc]
    rfl
  rw [hc]
  refine Function.Bijective.comp ?_ (bijective_unitC_comp_le (fibR.obj K) hmn V)
  refine Function.bijective_iff_has_inverse.2
    ⟨fun g => inv (toHo.map (iR.app K)) ≫ g, fun g => ?_, fun g => ?_⟩
  · simp
  · simp

/-- The inverse of precomposition with `coskEta n`, into a Kan `cosk m V`, `m ≤ n`. -/
def etaInv (K : SSet.{u}) (hmn : m ≤ n) (V : SSet.Truncated.{u} m) [KanComplex ((coskT m).obj V)]
    (g : toHo.obj K ⟶ toHo.obj ((coskT m).obj V)) : (coskSection n).obj K ⟶ toHo.obj ((coskT m).obj V) :=
  (Equiv.ofBijective _ (bijective_coskEta_comp_le K hmn V)).symm g

@[reassoc]
lemma coskEta_etaInv (K : SSet.{u}) (hmn : m ≤ n) (V : SSet.Truncated.{u} m)
    [KanComplex ((coskT m).obj V)] (g : toHo.obj K ⟶ toHo.obj ((coskT m).obj V)) :
    (coskEta n).app K ≫ etaInv K hmn V g = g :=
  (Equiv.ofBijective _ (bijective_coskEta_comp_le K hmn V)).apply_symm_apply g

lemma coskEta_cancel (K : SSet.{u}) (hmn : m ≤ n) (V : SSet.Truncated.{u} m)
    [KanComplex ((coskT m).obj V)] {f f' : (coskSection n).obj K ⟶ toHo.obj ((coskT m).obj V)}
    (h : (coskEta n).app K ≫ f = (coskEta n).app K ≫ f') : f = f' :=
  (bijective_coskEta_comp_le K hmn V).1 h

/-- The target `V` of the level-`n` coskeletal section. -/
abbrev secV (n : ℕ) (K : SSet.{u}) : SSet.Truncated.{u} n :=
  (SimplicialObject.truncation n).obj (fibR.obj K)

/-- **The tower map** `coskSection m K ⟶ coskSection n K`, `n ≤ m`. -/
def tau (K : SSet.{u}) (hnm : n ≤ m) : (coskSection m).obj K ⟶ (coskSection n).obj K :=
  etaInv (m := n) (n := m) K hnm (secV n K) ((coskEta n).app K)

@[reassoc (attr := simp)]
lemma coskEta_comp_tau (K : SSet.{u}) (hnm : n ≤ m) :
    (coskEta m).app K ≫ tau K hnm = (coskEta n).app K :=
  coskEta_etaInv _ _ _ _

lemma tau_id (K : SSet.{u}) : tau K (le_refl n) = 𝟙 _ :=
  coskEta_cancel K (le_refl n) (secV n K) (by rw [coskEta_comp_tau, Category.comp_id])

lemma tau_comp (K : SSet.{u}) {k : ℕ} (hnm : n ≤ m) (hmk : m ≤ k) :
    tau K hmk ≫ tau K hnm = tau K (hnm.trans hmk) :=
  coskEta_cancel K (hnm.trans hmk) (secV n K) (by simp)

@[reassoc]
lemma tau_naturality {K L : SSet.{u}} (a : K ⟶ L) (hnm : n ≤ m) :
    (coskSection m).map a ≫ tau L hnm = tau K hnm ≫ (coskSection n).map a := by
  refine coskEta_cancel K hnm (secV n L) ?_
  rw [← Category.assoc, ← (coskEta m).naturality, Category.assoc, coskEta_comp_tau,
    coskEta_comp_tau_assoc, (coskEta n).naturality]

end CoskTest

open CoskTest

namespace Pro

variable (P : Obj.{w₁, w₂} SSet.{u})

/-- The diagram of the coskeletal ♮-tower. -/
abbrev natF : P.I × ℕᵒᵖ ⥤ Ho.{u} where
  obj x := (coskSection x.2.unop).obj (P.F.obj x.1)
  map {x y} f := (coskSection x.2.unop).map (P.F.map f.1) ≫ tau _ (leOfHom f.2.unop)
  map_id x := by
    change (coskSection x.2.unop).map (P.F.map (𝟙 x.1)) ≫ tau _ (le_refl _) = 𝟙 _
    rw [tau_id, P.F.map_id, CategoryTheory.Functor.map_id, Category.comp_id]
  map_comp {x y z} f g := by
    change (coskSection x.2.unop).map (P.F.map (f.1 ≫ g.1)) ≫ tau _ _ =
      ((coskSection x.2.unop).map (P.F.map f.1) ≫ tau _ _) ≫
        ((coskSection y.2.unop).map (P.F.map g.1) ≫ tau _ _)
    rw [P.F.map_comp, Functor.map_comp, Category.assoc,
      ← tau_comp (P.F.obj z.1) (leOfHom g.2.unop) (leOfHom f.2.unop)]
    have e := tau_naturality (P.F.map g.1) (leOfHom f.2.unop)
    simp only [Category.assoc]
    congr 1
    rw [← Category.assoc, e, Category.assoc]

/-- **The coskeletal ♮-tower** of a pro-simplicial set, a pro-object of `Ho` indexed by `I × ℕᵒᵖ`. -/
abbrev natObj : Obj Ho.{u} := ⟨P.I × ℕᵒᵖ, natF P⟩

variable {P}

/-- Germs of the tower at a fixed level from germs of `P`. -/
def natGermOf {n : ℕ} {c : SSet.{u}} : Germ P c → Germ (natObj P) ((coskSection n).obj c) :=
  Germ.lift (fun i a => Germ.mk (X := natObj P) (i, op n) ((coskSection n).map a)) (by
    intro k i b a
    refine (Germ.mk_restrict (X := natObj P) ((b, 𝟙 (op n)) : (k, op n) ⟶ (i, op n)) _).trans ?_
    congr 1
    change ((coskSection n).map (P.F.map b) ≫ tau _ (le_refl n)) ≫ (coskSection n).map a = _
    rw [tau_id, Category.comp_id, ← Functor.map_comp])

@[simp] lemma natGermOf_mk {n : ℕ} {c : SSet.{u}} (i : P.I) (a : P.F.obj i ⟶ c) :
    natGermOf (n := n) (Germ.mk i a) = Germ.mk (X := natObj P) (i, op n) ((coskSection n).map a) :=
  rfl

lemma natGermOf_post {n : ℕ} {c c' : SSet.{u}} (h : (coskSection n).obj c ⟶ (coskSection n).obj c')
    (h' : c ⟶ c') (hh : (coskSection n).map h' = h) (g : Germ P c) :
    Germ.post h (natGermOf (n := n) g) = natGermOf (Germ.post h' g) := by
  obtain ⟨i, a, rfl⟩ := Germ.mk_surjective g
  change Germ.mk (X := natObj P) (i, op n) ((coskSection n).map a ≫ h) =
    Germ.mk (X := natObj P) (i, op n) ((coskSection n).map (a ≫ h'))
  rw [← hh, Functor.map_comp]

variable {Q : Obj.{w₁, w₂} SSet.{u}}

/-- **The ♮-tower map** of a pro-morphism. -/
def natMap (φ : P ⟶ Q) : natObj P ⟶ natObj Q where
  app y := natGermOf (n := y.2.unop) (Hom.app φ y.1)
  compat {y y'} f := by
    change Germ.post ((coskSection y.2.unop).map (Q.F.map f.1) ≫ tau _ (leOfHom f.2.unop))
      (natGermOf (Hom.app φ y.1)) = natGermOf (Hom.app φ y'.1)
    rw [Germ.post_comp, natGermOf_post _ (Q.F.map f.1) rfl, Hom.compat]
    obtain ⟨i, a, ha⟩ := Germ.mk_surjective (Hom.app φ y'.1)
    rw [ha, natGermOf_mk, natGermOf_mk]
    change Germ.mk (X := natObj P) (i, y.2) ((coskSection y.2.unop).map a ≫ tau _ (leOfHom f.2.unop)) =
      Germ.mk (X := natObj P) (i, y'.2) ((coskSection y'.2.unop).map a)
    refine Eq.trans ?_ (Germ.mk_restrict (X := natObj P)
      ((𝟙 i, f.2) : ((i, y.2) : P.I × ℕᵒᵖ) ⟶ (i, y'.2)) _).symm
    congr 1
    change _ = ((coskSection y.2.unop).map (P.F.map (𝟙 i)) ≫ tau _ (leOfHom f.2.unop)) ≫
      (coskSection y'.2.unop).map a
    rw [P.F.map_id, CategoryTheory.Functor.map_id, Category.id_comp]
    exact tau_naturality a (leOfHom f.2.unop)

variable (P) in
/-- Germs of the tower into a Kan `cosk m V`, as germs of `P` in `Ho`. -/
def natGermFwd {m : ℕ} (V : SSet.Truncated.{u} m) [KanComplex ((coskT m).obj V)] :
    Germ (natObj P) (toHo.obj ((coskT m).obj V)) →
      Germ (mapObj toHo.{u} P) (toHo.obj ((coskT m).obj V)) :=
  Germ.lift (fun x g => Germ.mk (X := mapObj toHo.{u} P) x.1 ((coskEta x.2.unop).app _ ≫ g)) (by
    intro x y f g
    change _ = Germ.mk (X := mapObj toHo.{u} P) x.1 ((coskEta x.2.unop).app _ ≫
      ((coskSection x.2.unop).map (P.F.map f.1) ≫ tau _ (leOfHom f.2.unop)) ≫ g)
    rw [← Category.assoc, ← Category.assoc, ← (coskEta x.2.unop).naturality]
    simp only [Category.assoc, coskEta_comp_tau_assoc]
    exact Germ.mk_restrict (X := mapObj toHo.{u} P) f.1 _)

variable (P) in
/-- The inverse of `natGermFwd`, through level `m`. -/
def natGermBwd {m : ℕ} (V : SSet.Truncated.{u} m) [KanComplex ((coskT m).obj V)] :
    Germ (mapObj toHo.{u} P) (toHo.obj ((coskT m).obj V)) →
      Germ (natObj P) (toHo.obj ((coskT m).obj V)) :=
  Germ.lift (fun i g => Germ.mk (X := natObj P) (i, op m) (etaInv (P.F.obj i) (le_refl m) V g)) (by
    intro k i b g
    refine (Germ.mk_restrict (X := natObj P) ((b, 𝟙 (op m)) : (k, op m) ⟶ (i, op m)) _).trans ?_
    congr 1
    change ((coskSection m).map (P.F.map b) ≫ tau _ (le_refl m)) ≫ _ = _
    rw [tau_id, Category.comp_id]
    refine coskEta_cancel (P.F.obj k) (le_refl m) V ?_
    rw [coskEta_etaInv, ← Category.assoc, ← (coskEta m).naturality, Category.assoc, coskEta_etaInv]
    rfl)

lemma natGermFwd_bwd {m : ℕ} (V : SSet.Truncated.{u} m) [KanComplex ((coskT m).obj V)]
    (g : Germ (mapObj toHo.{u} P) (toHo.obj ((coskT m).obj V))) :
    natGermFwd P V (natGermBwd P V g) = g := by
  obtain ⟨i, a, rfl⟩ := Germ.mk_surjective g
  change Germ.mk (X := mapObj toHo.{u} P) i
    ((coskEta m).app _ ≫ etaInv (P.F.obj i) (le_refl m) V a) = _
  rw [coskEta_etaInv]

lemma natGermBwd_fwd {m : ℕ} (V : SSet.Truncated.{u} m) [KanComplex ((coskT m).obj V)]
    (g : Germ (natObj P) (toHo.obj ((coskT m).obj V))) :
    natGermBwd P V (natGermFwd P V g) = g := by
  obtain ⟨⟨i, ⟨n⟩⟩, a, rfl⟩ := Germ.mk_surjective g
  change Germ.mk (X := natObj P) (i, op m)
    (etaInv (P.F.obj i) (le_refl m) V ((coskEta n).app _ ≫ a)) = Germ.mk (X := natObj P) (i, op n) a
  have hm : m ≤ max n m := le_max_right n m
  have hn : n ≤ max n m := le_max_left n m
  rw [Germ.mk_restrict (X := natObj P) ((𝟙 i, (homOfLE hm).op) : (i, op (max n m)) ⟶ (i, op m)),
    Germ.mk_restrict (X := natObj P) ((𝟙 i, (homOfLE hn).op) : (i, op (max n m)) ⟶ (i, op n))]
  congr 1
  change ((coskSection (max n m)).map (P.F.map (𝟙 i)) ≫ tau _ hm) ≫ _ =
    ((coskSection (max n m)).map (P.F.map (𝟙 i)) ≫ tau _ hn) ≫ a
  rw [P.F.map_id, CategoryTheory.Functor.map_id, Category.id_comp, Category.id_comp]
  refine coskEta_cancel (P.F.obj i) hm V ?_
  rw [coskEta_comp_tau_assoc, coskEta_etaInv, coskEta_comp_tau_assoc]

/-- **Germs of the ♮-tower into a Kan coskeleton are germs of `P` in `Ho`.** -/
def natGermEquiv {m : ℕ} (V : SSet.Truncated.{u} m) [KanComplex ((coskT m).obj V)] :
    Germ (natObj P) (toHo.obj ((coskT m).obj V)) ≃
      Germ (mapObj toHo.{u} P) (toHo.obj ((coskT m).obj V)) where
  toFun := natGermFwd P V
  invFun := natGermBwd P V
  left_inv := natGermBwd_fwd V
  right_inv := natGermFwd_bwd V

lemma natGermFwd_pre (φ : P ⟶ Q) {m : ℕ} (V : SSet.Truncated.{u} m) [KanComplex ((coskT m).obj V)]
    (g : Germ (natObj Q) (toHo.obj ((coskT m).obj V))) :
    natGermFwd P V (Hom.pre (natMap φ) g) = Hom.pre ((map toHo.{u}).map φ) (natGermFwd Q V g) := by
  obtain ⟨⟨j, ⟨n⟩⟩, h, rfl⟩ := Germ.mk_surjective g
  obtain ⟨i, a, ha⟩ := Germ.mk_surjective (Hom.app φ j)
  change natGermFwd P V (Germ.post h (natGermOf (n := n) (Hom.app φ j))) =
    Germ.post ((coskEta n).app _ ≫ h) (Germ.map toHo.{u} (Hom.app φ j))
  rw [ha]
  change Germ.mk (X := mapObj toHo.{u} P) i ((coskEta n).app _ ≫ (coskSection n).map a ≫ h) =
    Germ.mk (X := mapObj toHo.{u} P) i (toHo.map a ≫ (coskEta n).app _ ≫ h)
  rw [← Category.assoc, ← (coskEta n).naturality, Category.assoc]

/-- Bijectivity of germs transfers from `toHo` to the ♮-tower. -/
lemma bijective_pre_natMap (φ : P ⟶ Q) {m : ℕ} (V : SSet.Truncated.{u} m)
    [KanComplex ((coskT m).obj V)]
    (h : Function.Bijective (Hom.pre ((map toHo.{u}).map φ) (c := toHo.obj ((coskT m).obj V)))) :
    Function.Bijective (Hom.pre (natMap φ) (c := toHo.obj ((coskT m).obj V))) := by
  have hc : Hom.pre (natMap φ) (c := toHo.obj ((coskT m).obj V)) =
      (natGermEquiv (P := P) V).symm ∘ Hom.pre ((map toHo.{u}).map φ) ∘ natGermEquiv (P := Q) V := by
    funext g
    apply (natGermEquiv (P := P) V).injective
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
    exact natGermFwd_pre φ V g
  rw [hc]
  exact (natGermEquiv V).symm.bijective.comp (h.comp (natGermEquiv V).bijective)

/-- **The ♮-tower map is an isomorphism in `Pro(Ho)`** when `φ` passes the coskeletal ♮-test
after `toHo` (levelwise). -/
theorem isIso_natMap_of_coskWeq (φ : P ⟶ Q) (h : CoskWeq ((map toHo.{u}).map φ)) :
    IsIso (natMap φ) :=
  isIso_of_pre_bijective _
    (fun x => bijective_pre_natMap φ (secV x.2.unop (P.F.obj x.1))
      (h _ _ (kanComplex_coskSection _ _)))
    (fun y => (bijective_pre_natMap φ (secV y.2.unop (Q.F.obj y.1))
      (h _ _ (kanComplex_coskSection _ _))).1)

end Pro

variable {Ω : Type u} [Field Ω] (X : AlgebraicGeometry.Scheme.{u})

end StableAdams.EtaleHomotopyType
