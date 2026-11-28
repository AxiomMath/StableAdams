module

public import StableAdams.AlgebraicTopology.BarConstruction.SingularNerve.QuillenTheoremA.Comma
import StableAdams.Topology.Algebra.Monoid.UnitsTopology
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# Pushing comma objects along a transformation, and acyclicity by factorization

Let `Φ : A → B` be a continuous internal functor and `b` an object of `B`.

* **`commaPush P K τ`**: for a functor `P : C → b ↓ Φ`, a functor `K : C → A` and a continuous transformation
  `τ : P ⋙ forget ⇒ K`, the functor `C → b ↓ Φ`, `c ↦ (K c, u_c ≫ Φ(τ c))`, with arrows `f ↦ (K f, u_{src f} ≫ Φ(τ_{src f}))`;
* **`commaPushNat P K τ : P ⇒ commaPush P K τ`**, with components `(τ c, u_c)`; hence **`commaPush_homologyMap`**:
  `B_sing P` and `B_sing (commaPush P K τ)` agree on integral homology;
* **`acyclic_of_factor`**: a simplicial set with a vertex is integrally acyclic as soon as every homology class is the
  image of a class of an acyclic simplicial set.
-/

noncomputable section

open CategoryTheory Simplicial Opposite StableAdams.SectionedFibrationClassification Topology

namespace StableAdams.ConnectiveComplexKTheory.HomologicalFibre

variable {A B C : ContArrowCat.{0}} {Φ : ContArrowFunctor A B} {b : B.Ob}

/-! ### Composites `u ≫ Φ(x)` -/

section Psi

theorem phi_ok {u : B.Mor} {x : A.Mor} {a : A.Ob} (hu : B.tgt u = Φ.obMap a) (hx : A.src x = a) :
    B.tgt u = B.src (Φ.morMap x) :=
  hu.trans ((congrArg Φ.obMap hx).symm.trans (Φ.src_morMap x).symm)

theorem phi_comp (u : B.Mor) (x y : A.Mor) (hxy : A.tgt x = A.src y) (h1 : B.tgt u = B.src (Φ.morMap x))
    (h2 : B.tgt (B.comp u (Φ.morMap x) h1) = B.src (Φ.morMap y)) (h3 : B.tgt u = B.src (Φ.morMap (A.comp x y hxy))) :
    B.comp (B.comp u (Φ.morMap x) h1) (Φ.morMap y) h2 = B.comp u (Φ.morMap (A.comp x y hxy)) h3 := by
  have pxy : B.tgt (Φ.morMap x) = B.src (Φ.morMap y) :=
    (Φ.tgt_morMap x).trans ((congrArg Φ.obMap hxy).trans (Φ.src_morMap y).symm)
  have p4 : B.tgt u = B.src (B.comp (Φ.morMap x) (Φ.morMap y) pxy) := h1.trans (B.src_comp _ _ _).symm
  exact (comp_assoc' u (Φ.morMap x) (Φ.morMap y) h1 h2 pxy p4).trans
    (comp_congr' rfl (Φ.morMap_comp x y hxy).symm _ _)

/-- **A commuting square in `A` gives a commuting square of composites after `u ≫ Φ(-)`.** -/
theorem phi_square (u : B.Mor) {x y z w : A.Mor} (hxy : A.tgt x = A.src y) (hzw : A.tgt z = A.src w)
    (e : A.comp x y hxy = A.comp z w hzw) (h1 : B.tgt u = B.src (Φ.morMap x))
    (h2 : B.tgt (B.comp u (Φ.morMap x) h1) = B.src (Φ.morMap y)) (h3 : B.tgt u = B.src (Φ.morMap z))
    (h4 : B.tgt (B.comp u (Φ.morMap z) h3) = B.src (Φ.morMap w)) :
    B.comp (B.comp u (Φ.morMap x) h1) (Φ.morMap y) h2 = B.comp (B.comp u (Φ.morMap z) h3) (Φ.morMap w) h4 := by
  have h5 : B.tgt u = B.src (Φ.morMap (A.comp x y hxy)) :=
    h1.trans ((Φ.src_morMap x).trans ((congrArg Φ.obMap (A.src_comp x y hxy)).symm.trans (Φ.src_morMap _).symm))
  have h6 : B.tgt u = B.src (Φ.morMap (A.comp z w hzw)) := by rw [← e]; exact h5
  rw [phi_comp u x y hxy h1 h2 h5, phi_comp u z w hzw h3 h4 h6]
  exact comp_congr' rfl (congrArg Φ.morMap e) _ _

end Psi

/-! ### The pushed functor -/

section Push

variable (P : ContArrowFunctor C (commaCat Φ b)) (K : ContArrowFunctor C A)
  (τ : ContArrowFunctor.ContNatTrans (P.comp (commaForget Φ b)) K)

theorem push_ok (c : C.Ob) : B.tgt (cU (P.obMap c)) = B.src (Φ.morMap (τ.app c)) :=
  phi_ok (cU_tgt _) (τ.src_app c)

/-- The pushed connecting arrow `u_c ≫ Φ(τ c)`. -/
def pushU (c : C.Ob) : B.Mor := B.comp (cU (P.obMap c)) (Φ.morMap (τ.app c)) (push_ok P K τ c)

theorem pushU_congr {c c' : C.Ob} (e : c = c') : pushU P K τ c = pushU P K τ c' := by subst e; rfl

theorem pushU_src (c : C.Ob) : B.src (pushU P K τ c) = b := (B.src_comp _ _ _).trans (cU_src _)

theorem pushU_tgt (c : C.Ob) : B.tgt (pushU P K τ c) = Φ.obMap (K.obMap c) :=
  (B.tgt_comp _ _ _).trans ((Φ.tgt_morMap _).trans (congrArg Φ.obMap (τ.tgt_app c)))

/-- **The pushed connecting arrow of a target**: `u_{tgt f} ≫ Φ(τ_{tgt f}) = (u_{src f} ≫ Φ(τ_{src f})) ≫ Φ(K f)`. -/
theorem pushU_tgt_eq (f : C.Mor) (h) : pushU P K τ (C.tgt f) = B.comp (pushU P K τ (C.src f)) (Φ.morMap (K.morMap f)) h := by
  have hP : (commaCat Φ b).tgt (P.morMap f) = P.obMap (C.tgt f) := P.tgt_morMap f
  have hS : (commaCat Φ b).src (P.morMap f) = P.obMap (C.src f) := P.src_morMap f
  have eU : cU (P.obMap (C.tgt f)) = cTgtMor (show CMor Φ b from P.morMap f) := (congrArg (fun p => cU p) hP).symm
  have eS : (show CMor Φ b from P.morMap f).1.2 = cU (P.obMap (C.src f)) := congrArg (fun p => cU p) hS
  unfold pushU
  rw [comp_congr' eU rfl _ (by rw [← eU]; exact push_ok P K τ _)]
  unfold cTgtMor
  rw [comp_congr' (comp_congr' eS rfl _ (by rw [← eS]; exact cmor_tgt_ok _)) rfl _
    ((B.tgt_comp _ _ _).trans ((Φ.tgt_morMap _).trans
      ((congrArg (fun p => Φ.obMap ((commaForget Φ b).obMap p)) hP).trans
        ((congrArg Φ.obMap (τ.src_app _)).symm.trans (Φ.src_morMap _).symm))))]
  exact phi_square _ _ _ (τ.naturality f) _ _ _ _

theorem pushOb_mem (c : C.Ob) : (K.obMap c, pushU P K τ c) ∈ CObj Φ b := ⟨pushU_src P K τ c, pushU_tgt P K τ c⟩

theorem pushMor_mem (f : C.Mor) : (K.morMap f, pushU P K τ (C.src f)) ∈ CMor Φ b :=
  ⟨pushU_src P K τ _, (pushU_tgt P K τ _).trans (congrArg Φ.obMap (K.src_morMap f).symm)⟩

theorem continuous_cU : Continuous fun p : (commaCat Φ b).Ob => cU p :=
  continuous_snd.comp (continuous_subtype_val.comp (continuous_kspace_val (Y := CObj Φ b)))

theorem continuous_pushU : Continuous (pushU P K τ) := by
  have := C.cgOb
  exact ContArrowCat.continuous_comp_fam (continuous_cU.comp P.continuous_obMap)
    (Φ.continuous_morMap.comp τ.continuous_app) _

/-- **The pushed functor** `c ↦ (K c, u_c ≫ Φ(τ c))`. -/
def commaPush : ContArrowFunctor C (commaCat Φ b) where
  obMap c := (⟨(K.obMap c, pushU P K τ c), pushOb_mem P K τ c⟩ : CObj Φ b)
  morMap f := (⟨(K.morMap f, pushU P K τ (C.src f)), pushMor_mem P K τ f⟩ : CMor Φ b)
  continuous_obMap := by
    have := C.cgOb
    exact toK ((K.continuous_obMap.prodMk (continuous_pushU P K τ)).subtype_mk _)
  continuous_morMap := by
    have := C.cgMor
    exact toK ((K.continuous_morMap.prodMk ((continuous_pushU P K τ).comp C.continuous_src)).subtype_mk _)
  src_morMap f := Subtype.ext (Prod.ext (K.src_morMap f) rfl)
  tgt_morMap f := Subtype.ext (Prod.ext (K.tgt_morMap f) (pushU_tgt_eq P K τ f _).symm)
  morMap_ident a := Subtype.ext (Prod.ext (K.morMap_ident a) (pushU_congr P K τ (C.src_ident a)))
  morMap_comp f g h := Subtype.ext (Prod.ext (K.morMap_comp f g h) (pushU_congr P K τ (C.src_comp f g h)))

theorem commaPush_obMap_fst (c : C.Ob) :
    (show CObj Φ b from (commaPush P K τ).obMap c).1.1 = K.obMap c := rfl

theorem cU_commaPush (c : C.Ob) : cU ((commaPush P K τ).obMap c) = pushU P K τ c := rfl

theorem pushNat_mem (c : C.Ob) : (τ.app c, cU (P.obMap c)) ∈ CMor Φ b :=
  ⟨cU_src _, (cU_tgt _).trans (congrArg Φ.obMap (τ.src_app c).symm)⟩

/-- **The transformation `P ⇒ commaPush P K τ`**, with components `(τ c, u_c)`. -/
def commaPushNat : ContArrowFunctor.ContNatTrans P (commaPush P K τ) where
  app c := (⟨(τ.app c, cU (P.obMap c)), pushNat_mem P K τ c⟩ : CMor Φ b)
  continuous_app := by
    have := C.cgOb
    exact toK ((τ.continuous_app.prodMk (continuous_cU.comp P.continuous_obMap)).subtype_mk _)
  src_app c := Subtype.ext (Prod.ext (τ.src_app c) rfl)
  tgt_app c := Subtype.ext (Prod.ext (τ.tgt_app c) rfl)
  naturality f := by
    have hS : (commaCat Φ b).src (P.morMap f) = P.obMap (C.src f) := P.src_morMap f
    refine Subtype.ext (Prod.ext (τ.naturality f) ?_)
    exact congrArg (fun p => cU p) hS

/-- **`P` and the pushed functor agree on integral homology.** -/
theorem commaPush_homologyMap (q : ℕ) :
    SSet.homologyMap P.singNerveMap Zc q = SSet.homologyMap (commaPush P K τ).singNerveMap Zc q :=
  (commaPushNat P K τ).singHomotopy.congr_homologyMap Zc q

end Push

/-! ### Acyclicity by factorization -/

theorem homologyMap_toPt_comp {X Y : SSet.{0}} (f : Y ⟶ X) (q : ℕ) :
    SSet.homologyMap f Zc q ≫ SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt X) Zc q =
      SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt Y) Zc q := by
  rw [← SSet.homologyMap_comp]
  exact congrArg (fun g => SSet.homologyMap g Zc q) (SSet.stdSimplex.isTerminalObj₀.hom_ext _ _)

theorem isIso_homologyMap_toPt_of_acyclic {Y : SSet.{0}} (hY : Acyclic Y) (q : ℕ) :
    IsIso (SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt Y) Zc q) :=
  (quasiIsoAt_iff_isIso_homologyMap _ q).1 ((quasiIso_iff _).1 hY q)

/-- **Acyclicity by factorization**: if `X` has a vertex and every class of `H_q(X; ℤ)` is the image of a class of an
acyclic simplicial set, then `X` is acyclic. -/
theorem acyclic_of_factor (X : SSet.{0}) (x₀ : (Δ[0] : SSet.{0}) ⟶ X)
    (h : ∀ (q : ℕ) (z : (SSet.homology X Zc q : ModuleCat ℤ)), ∃ (Y : SSet.{0}) (_ : Acyclic Y) (f : Y ⟶ X)
      (w : (SSet.homology Y Zc q : ModuleCat ℤ)),
      (SSet.homologyMap f Zc q).hom w = z) : Acyclic X := by
  unfold Acyclic
  rw [quasiIso_iff]
  intro q
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso (SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt X) Zc q)
  have hsec : SSet.homologyMap x₀ Zc q ≫ SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt X) Zc q = 𝟙 _ := by
    rw [homologyMap_toPt_comp]
    have e : StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt (Δ[0] : SSet.{0}) = 𝟙 _ := SSet.stdSimplex.isTerminalObj₀.hom_ext _ _
    rw [e, SSet.homologyMap_id]
  refine (ConcreteCategory.isIso_iff_bijective _).2 ⟨fun z₁ z₂ hz => ?_, fun w => ?_⟩
  · have hz' : (SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt X) Zc q).hom (z₁ - z₂) = 0 := by
      rw [map_sub]; exact sub_eq_zero.2 hz
    obtain ⟨Y, hY, f, w, hw⟩ := h q (z₁ - z₂)
    have hiso := isIso_homologyMap_toPt_of_acyclic hY q
    have e1 : (SSet.homologyMap (StableAdams.GammaSpaceHomotopyTheory.SignedWordHammockDiagram.ThmA.toPt Y) Zc q).hom w = 0 := by
      rw [← homologyMap_toPt_comp f q, ModuleCat.hom_comp, LinearMap.comp_apply, hw, hz']
    have hinj := ((ConcreteCategory.isIso_iff_bijective _).1 hiso).1
    have hw0 : w = 0 := hinj (e1.trans (map_zero _).symm)
    rw [hw0, map_zero] at hw
    exact sub_eq_zero.1 hw.symm
  · refine ⟨(SSet.homologyMap x₀ Zc q).hom w, ?_⟩
    have := congrArg (fun g => g.hom w) hsec
    simpa using this

end StableAdams.ConnectiveComplexKTheory.HomologicalFibre
