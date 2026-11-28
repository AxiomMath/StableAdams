module

public import Mathlib.AlgebraicTopology.SimplicialSet.HomotopyCat
public import Mathlib.CategoryTheory.Groupoid.FreeGroupoidOfCategory
public import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.SmashComparison
import Mathlib.AlgebraicTopology.SimplicialSet.NerveAdjunction
import Mathlib.Tactic.TypeStar
import StableAdams.AlgebraicTopology.SimplicialSet.FundamentalGroupoid.SingularComplex
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.ConeModelConnectivity
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.PushoutExcision
import StableAdams.AlgebraicTopology.AdamsConjecture.UniversalSphereBundle.CollapseQuotient.SphereFiber.WeakEquivalence
import StableAdams.AlgebraicTopology.GammaSpace.RigidSection.Straightening.Normalization.QuotientWeakEquivalence
import Std.Internal.Order.Automation
import StableAdams.Tactic.Extensions

@[expose] public section

/-!
# The realized quotient fibre is simply connected

The combinatorial fundamental groupoid `Π₁ K = FreeGroupoid (ho K)` is a composite of two left adjoints
(`SSet.hoFunctor ⊣ nerve`, `Grpd.free ⊣ forget`), so it carries the pushout square of the quotient fibre
`QF = Sing ∏_t V_t ⊔_W Δ[0]` to a pushout of groupoids; the realization comparison
`StableAdams.EtaleHomotopyType.Realization.realizationEquiv : Π₁ K ≌ Π |K|` identifies it with the topological fundamental
groupoid of the realization.

* `GTriv`, `GConn`: a groupoid with exactly one morphism between any two objects, resp. at least one;
* `overGroupoid`: the slice `Over b` of a groupoid is a groupoid;
* **`gTriv_of_isPushout`** (generic): a pushout in `Grpd` of two trivial groupoids along a nonempty connected one is
  trivial (the natural contraction to the basepoint is glued in the groupoid `Over b`);
* `gTriv_fundamentalGroupoid`, `simplyConnectedSpace_of_gTriv`: `X` is simply connected iff it is nonempty and `Π X`
  is trivial;
* **`simplyConnectedSpace_quotFibre`**: for every block `A` with a positive-rank index, the realization `|QF|` of the
  actual quotient fibre is simply connected (base `|Sing ∏ V_t|` simply connected; overlap `|W|` path
  connected; and `|Δ[0]|`);
* **`isWeakEquivalence_qfSphere_of_pos`**: hence the actual quotient comparison `qfSphere : QF ⟶ Sing 𝕊^{2N}` is a weak
  equivalence (`isWeakEquivalence_qfSphere`), with no remaining hypothesis.
-/

open CategoryTheory Limits Opposite Simplicial StableAdams.ConnectiveComplexKTheory

noncomputable section

namespace StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle

universe u

section Grpd

/-- A groupoid with exactly one morphism between any two objects. -/
def GTriv (G : Type*) [Groupoid G] : Prop := ∀ x y : G, Nonempty (x ⟶ y) ∧ Subsingleton (x ⟶ y)

/-- A groupoid with at least one morphism between any two objects. -/
def GConn (G : Type*) [Groupoid G] : Prop := ∀ x y : G, Nonempty (x ⟶ y)

theorem gTriv_of_equiv {G H : Type*} [Groupoid G] [Groupoid H] (e : G ≌ H) (hH : GTriv H) : GTriv G :=
  fun x y => by
    have := (hH (e.functor.obj x) (e.functor.obj y)).2
    exact ⟨⟨e.functor.preimage (hH _ _).1.some⟩, ⟨fun a b => e.functor.map_injective (Subsingleton.elim _ _)⟩⟩

theorem gConn_of_equiv {G H : Type*} [Groupoid G] [Groupoid H] (e : G ≌ H) (hH : GConn H) : GConn G :=
  fun _ _ => ⟨e.functor.preimage (hH _ _).some⟩

/-- The slice of a groupoid is a groupoid. -/
@[instance_reducible]
def overGroupoid {P : Type u} [Groupoid.{u} P] (b : P) : Groupoid.{u} (Over b) :=
  Groupoid.ofIsIso fun φ => by
    have : IsIso ((Over.forget b).map φ) := inferInstance
    exact isIso_of_reflects_iso φ (Over.forget b)

theorem overMk_eq {P : Type u} [Category.{u} P] {b x x' : P} (e : x = x') {m : x ⟶ b} {m' : x' ⟶ b}
    (hm : m = eqToHom e ≫ m') : Over.mk m = Over.mk m' := by
  subst e
  rw [eqToHom_refl, Category.id_comp] at hm
  rw [hm]

theorem over_hom_heq {P : Type u} [Category.{u} P] {b : P} {X X' Y Y' : Over b} (hX : X = X') (hY : Y = Y')
    (φ : X ⟶ Y) (ψ : X' ⟶ Y') (h : HEq φ.left ψ.left) : HEq φ ψ := by
  subst hX hY
  exact heq_of_eq (Over.OverMorphism.ext (eq_of_heq h))

section Pushout

variable {G₀ G₁ G₂ P : Type u} [Groupoid.{u} G₀] [Groupoid.{u} G₁] [Groupoid.{u} G₂] [Groupoid.{u} P]
  {f : G₀ ⥤ G₁} {g : G₀ ⥤ G₂} {h : G₁ ⥤ P} {k : G₂ ⥤ P} (hw : f ⋙ h = g ⋙ k)
  (hdesc : ∀ (D : Type u) [Groupoid.{u} D] (F₁ : G₁ ⥤ D) (F₂ : G₂ ⥤ D), f ⋙ F₁ = g ⋙ F₂ →
    ∃ F : P ⥤ D, h ⋙ F = F₁ ∧ k ⋙ F = F₂)
  (huniq : ∀ F F' : P ⥤ P, h ⋙ F = h ⋙ F' → k ⋙ F = k ⋙ F' → F = F')
  (w₀ : G₀) (h₀ : GConn G₀) (h₁ : GTriv G₁) (h₂ : GTriv G₂)

/-- The contraction of `G₁` to the basepoint. -/
def eta₁ (x : G₁) : h.obj x ⟶ k.obj (g.obj w₀) :=
  h.map (h₁ x (f.obj w₀)).1.some ≫ eqToHom (Functor.congr_obj hw w₀)

/-- The contraction of `G₂` to the basepoint. -/
def eta₂ (y : G₂) : k.obj y ⟶ k.obj (g.obj w₀) := k.map (h₂ y (g.obj w₀)).1.some

/-- The contraction of `G₁`, as a functor to the slice. -/
def contr₁ : G₁ ⥤ Over (k.obj (g.obj w₀)) where
  obj x := Over.mk (eta₁ hw w₀ h₁ x)
  map {x y} a := Over.homMk (h.map a) (by
    have := (h₁ x (f.obj w₀)).2
    change h.map a ≫ (h.map _ ≫ _) = h.map _ ≫ _
    rw [← Category.assoc, ← h.map_comp]
    congr 2
    exact Subsingleton.elim _ _)
  map_id x := by ext; simp
  map_comp a b := by ext; simp

/-- The contraction of `G₂`, as a functor to the slice. -/
def contr₂ : G₂ ⥤ Over (k.obj (g.obj w₀)) where
  obj y := Over.mk (eta₂ w₀ h₂ y)
  map {x y} a := Over.homMk (k.map a) (by
    have := (h₂ x (g.obj w₀)).2
    change k.map a ≫ k.map _ = k.map _
    rw [← k.map_comp]
    congr 1
    exact Subsingleton.elim _ _)
  map_id x := by ext; simp
  map_comp a b := by ext; simp

include h₀ in
theorem eta₁_f (w : G₀) :
    eta₁ hw w₀ h₁ (f.obj w) = eqToHom (Functor.congr_obj hw w) ≫ eta₂ w₀ h₂ (g.obj w) := by
  obtain ⟨δ⟩ := h₀ w w₀
  have := (h₁ (f.obj w) (f.obj w₀)).2
  have := (h₂ (g.obj w) (g.obj w₀)).2
  have e1 : (h₁ (f.obj w) (f.obj w₀)).1.some = f.map δ := Subsingleton.elim _ _
  have e2 : (h₂ (g.obj w) (g.obj w₀)).1.some = g.map δ := Subsingleton.elim _ _
  have hc := Functor.congr_hom hw δ
  simp only [Functor.comp_map] at hc
  rw [eta₁, eta₂, e1, e2, hc]
  simp

include h₀ in
theorem contr_compat : f ⋙ contr₁ hw w₀ h₁ = g ⋙ contr₂ w₀ h₂ := by
  refine CategoryTheory.Functor.hext (fun w => overMk_eq (Functor.congr_obj hw w) (eta₁_f hw w₀ h₀ h₁ h₂ w))
    fun w w' a => over_hom_heq (overMk_eq (Functor.congr_obj hw w) (eta₁_f hw w₀ h₀ h₁ h₂ w))
      (overMk_eq (Functor.congr_obj hw w') (eta₁_f hw w₀ h₀ h₁ h₂ w')) _ _ (Functor.hcongr_hom hw a)

include hw hdesc huniq h₀ h₁ h₂ in
theorem exists_contrP : ∃ F : P ⥤ Over (k.obj (g.obj w₀)), F ⋙ Over.forget _ = 𝟭 P := by
  obtain ⟨F, hF₁, hF₂⟩ := @hdesc _ (overGroupoid _) (contr₁ hw w₀ h₁) (contr₂ w₀ h₂) (contr_compat hw w₀ h₀ h₁ h₂)
  refine ⟨F, huniq _ _ ?_ ?_⟩
  · rw [← Functor.assoc, hF₁]
    rfl
  · rw [← Functor.assoc, hF₂]
    rfl

theorem comp_eta_of_forget {b : P} (F : P ⥤ Over b) (hF : F ⋙ Over.forget _ = 𝟭 P) {x y : P} (a : x ⟶ y) :
    a ≫ (eqToHom (Functor.congr_obj hF y).symm ≫ (F.obj y).hom) =
      eqToHom (Functor.congr_obj hF x).symm ≫ (F.obj x).hom := by
  have hc := Functor.congr_hom hF a
  have hw := Over.w (F.map a)
  change (F ⋙ Over.forget _).map a ≫ _ = _ at hw
  rw [hc] at hw
  rw [← hw]
  simp

include hw hdesc huniq w₀ h₀ h₁ h₂ in
/-- **A pushout of trivial groupoids along a nonempty connected groupoid is trivial.** -/
theorem gTriv_of_pushoutUP : GTriv P := fun x y => by
  obtain ⟨F, hF⟩ := exists_contrP hw hdesc huniq w₀ h₀ h₁ h₂
  let η : ∀ z : P, z ⟶ k.obj (g.obj w₀) := fun z => eqToHom (Functor.congr_obj hF z).symm ≫ (F.obj z).hom
  refine ⟨⟨η x ≫ inv (η y)⟩, ⟨fun a b => ?_⟩⟩
  have ha : a ≫ η y = η x := comp_eta_of_forget F hF a
  have hb : b ≫ η y = η x := comp_eta_of_forget F hF b
  rw [← hb] at ha
  exact (cancel_mono _).1 ha

end Pushout

/-- **A pushout in `Grpd` of two trivial groupoids along a nonempty connected groupoid is trivial.** -/
theorem gTriv_of_isPushout {G₀ G₁ G₂ P : Grpd.{u, u}} {f : G₀ ⟶ G₁} {g : G₀ ⟶ G₂} {h : G₁ ⟶ P} {k : G₂ ⟶ P}
    (sq : IsPushout f g h k) (w₀ : G₀) (h₀ : GConn G₀) (h₁ : GTriv G₁) (h₂ : GTriv G₂) : GTriv P :=
  gTriv_of_pushoutUP (f := f) (g := g) (h := h) (k := k) sq.w
    (fun D _ F₁ F₂ e => ⟨sq.desc (W := Grpd.of D) F₁ F₂ e, sq.inl_desc (W := Grpd.of D) _ _ _,
      sq.inr_desc (W := Grpd.of D) _ _ _⟩)
    (fun _ _ e₁ e₂ => sq.hom_ext (W := P) e₁ e₂) w₀ h₀ h₁ h₂

end Grpd

section Space

theorem gTriv_fundamentalGroupoid (X : Type*) [TopologicalSpace X] [SimplyConnectedSpace X] :
    GTriv (FundamentalGroupoid X) := fun x y =>
  ⟨⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x.as y.as)⟩,
    inferInstanceAs (Subsingleton (Path.Homotopic.Quotient x.as y.as))⟩

theorem simplyConnectedSpace_of_gTriv (X : Type*) [TopologicalSpace X] [Nonempty X]
    (hX : GTriv (FundamentalGroupoid X)) : SimplyConnectedSpace X := by
  rw [simply_connected_iff_unique_homotopic]
  refine ⟨inferInstance, fun x y => ?_⟩
  obtain ⟨⟨p⟩, hs⟩ := hX (FundamentalGroupoid.mk x) (FundamentalGroupoid.mk y)
  exact ⟨@uniqueOfSubsingleton _ hs p⟩

theorem gConn_fundamentalGroupoid (X : Type*) [TopologicalSpace X] [PathConnectedSpace X] :
    GConn (FundamentalGroupoid X) := fun x y =>
  ⟨Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x.as y.as)⟩

end Space

open StableAdams.EtaleHomotopyType.Realization

/-- The combinatorial fundamental groupoid functor `K ↦ FreeGroupoid (ho K)`. -/
abbrev pi1G : SSet.{0} ⥤ Grpd.{0, 0} := SSet.hoFunctor ⋙ Grpd.free

theorem gTriv_pi1G_of_sc (K : SSet.{0}) [SimplyConnectedSpace (SSet.toTop.obj K)] : GTriv (pi1G.obj K) :=
  gTriv_of_equiv (realizationEquiv K) (gTriv_fundamentalGroupoid _)

theorem gConn_pi1G_of_pc (K : SSet.{0}) [PathConnectedSpace (SSet.toTop.obj K)] : GConn (pi1G.obj K) :=
  gConn_of_equiv (realizationEquiv K) (gConn_fundamentalGroupoid _)

theorem simplyConnectedSpace_of_gTriv_pi1G (K : SSet.{0}) [Nonempty (SSet.toTop.obj K)]
    (hK : GTriv (pi1G.obj K)) : SimplyConnectedSpace (SSet.toTop.obj K) :=
  simplyConnectedSpace_of_gTriv _ (gTriv_of_equiv (realizationEquiv K).symm hK)

/-- `Π₁` carries pushouts of simplicial sets to pushouts of groupoids. -/
theorem isPushout_pi1G {W K L Q : SSet.{0}} {f : W ⟶ K} {g : W ⟶ L} {h : K ⟶ Q} {k : L ⟶ Q}
    (sq : IsPushout f g h k) : IsPushout (pi1G.map f) (pi1G.map g) (pi1G.map h) (pi1G.map k) := by
  have : Grpd.free.{0}.IsLeftAdjoint := Grpd.freeForgetAdjunction.isLeftAdjoint
  have : PreservesColimitsOfSize.{0, 0} SSet.hoFunctor.{0} := nerveAdjunction.leftAdjoint_preservesColimits
  have : PreservesColimitsOfSize.{0, 0} Grpd.free.{0} := Grpd.freeForgetAdjunction.leftAdjoint_preservesColimits
  exact (sq.map SSet.hoFunctor).map Grpd.free

variable {n : ℕ} (I : Fin n → ℕ) (A : Finset (Fin n))

/-- **The realized actual quotient fibre is simply connected.** -/
theorem simplyConnectedSpace_quotFibre [Nonempty (PosIdx I A)] :
    SimplyConnectedSpace (SSet.toTop.obj (quotFibre I A)) := by
  have := simplyConnectedSpace_realSingFib I A
  have := pathConnectedSpace_realFibreW I A
  have : Nonempty (SSet.toTop.obj (quotFibre I A)) :=
    ⟨(SSet.toTop.map (pushout.inr (fibreW I A).ι (toPt0 I A))).hom StableAdams.ArithmeticFractureSquare.ModP.uniqueRealPt.{0}.default⟩
  have hpt : GTriv (pi1G.obj Δ[0]) := gTriv_pi1G_of_sc _
  obtain ⟨t⟩ := (inferInstance : Nonempty (PosIdx I A))
  have hP := gTriv_of_isPushout (isPushout_pi1G (isPushout_qf I A))
    (FreeGroupoid.mk (SSet.Truncated.HomotopyCategory.mk (wBase I A t)))
    (gConn_pi1G_of_pc _) (gTriv_pi1G_of_sc _) hpt
  exact simplyConnectedSpace_of_gTriv_pi1G _ hP

/-- **The actual quotient comparison `qfSphere : QF ⟶ Sing 𝕊^{2N}` is a weak equivalence**, for every block with a
positive-rank index. -/
theorem isWeakEquivalence_qfSphere_of_pos [Nonempty (PosIdx I A)] :
    StableAdams.GammaSpaceHomotopyTheory.SSetW.IsWeakEquivalence (qfSphere I A) := by
  have := simplyConnectedSpace_quotFibre I A
  exact isWeakEquivalence_qfSphere I A

end StableAdams.ArithmeticFractureSquare.RigidGLSphereBundle
