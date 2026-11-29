import A377090.Basic
import A377090.Certification

/-!
# Verified Computable Trace Generator and Prefix/Counterexample Checker for OEIS A377090

This module provides a completely computable generator `genTerm : ℕ → ℤ` for OEIS A377090
using an ascending gap-list representation `(prev, holes, fresh)` where the visited ranks are
`{r < fresh : r ∉ holes}`, together with:

* `isPrimeBool_eq_true_iff`: trial-division primality predicate proved equivalent to `Nat.Prime`;
* `genTerm_eq_a377090`: total Lean proof (`0 sorry`) that `genTerm n = a377090 n` for all `n`;
* `prefix_0_40_kernel_verified`: kernel `decide` theorem certifying `a(0)..a(40)` (including
  `a(0)=0, a(1)=2, a(2)=-1, a(3)=1`, hence signed deviation `Δ_3 = -1/2 < 0` and `δ_3 = 1/2`);
* `main` (`lake exe a377090_cert`): executable certificate runner advancing `genStep` through
  `n = 370340`, cross-checking all `51` non-violating `d` records in `earliest51Table`, confirming
  minimal positive violation `(370313, -185183, d = 53, Δ = +26.5)` and earliest negative
  violation `(370320, 185132, d = 56, Δ = -28.0)`.
-/

namespace A377090

section Primality

private def oddPrimeLoop (n : ℕ) : ℕ → ℕ → Bool
  | _, 0 => false
  | d, fuel + 1 =>
      if n < d * d then true
      else if n % d = 0 then false
      else oddPrimeLoop n (d + 2) fuel

private theorem oddPrimeLoop_sound (n : ℕ) :
    ∀ (fuel d : ℕ), 3 ≤ n → n % 2 = 1 → 3 ≤ d → d % 2 = 1 →
      d ≤ n → n < d + 2 * fuel →
      (∀ k : ℕ, 3 ≤ k → k < d → k % 2 = 1 → ¬ k ∣ n) →
      oddPrimeLoop n d fuel = true → Nat.Prime n
  | 0, d, _, _, _, _, hdn, hlt, _, _ => by omega
  | fuel + 1, d, hn3, hodd, hd3, hd_odd, hdn, hltf, hno, hres => by
      dsimp [oddPrimeLoop] at hres
      split_ifs at hres with hlt hdvd
      · by_contra hn_not
        have hmin_sq : n.minFac ^ 2 ≤ n := Nat.minFac_sq_le_self (by omega) hn_not
        have hmin_p : Nat.Prime n.minFac := Nat.minFac_prime (by omega)
        have hmin_dvd : n.minFac ∣ n := Nat.minFac_dvd n
        have hmin_ne2 : n.minFac ≠ 2 := by
          intro h2
          rw [h2] at hmin_dvd
          omega
        have hmin_ge3 : 3 ≤ n.minFac := by have := hmin_p.two_le; omega
        have hmin_odd : n.minFac % 2 = 1 := by
          rcases Nat.mod_two_eq_zero_or_one n.minFac with h0 | h1
          · have h2dvd : 2 ∣ n.minFac := Nat.dvd_of_mod_eq_zero h0
            have := (Nat.dvd_prime hmin_p).mp h2dvd
            omega
          · exact h1
        have hmin_lt_d : n.minFac < d := by
          by_contra hge
          have hd_le : d ≤ n.minFac := by omega
          have hsq_le : d * d ≤ n.minFac ^ 2 := by nlinarith
          omega
        exact hno n.minFac hmin_ge3 hmin_lt_d hmin_odd hmin_dvd
      · have hsq : d * d ≤ n := by omega
        have hmul : d + 2 < d * d := by nlinarith
        have hno' : ∀ k : ℕ, 3 ≤ k → k < d + 2 → k % 2 = 1 → ¬ k ∣ n := by
          intro k hk3 hkd hkodd hkdvd
          by_cases hk_lt : k < d
          · exact hno k hk3 hk_lt hkodd hkdvd
          · have hkd_eq : k = d := by omega
            subst hkd_eq
            exact hdvd (Nat.mod_eq_zero_of_dvd hkdvd)
        exact oddPrimeLoop_sound n fuel (d + 2) hn3 hodd (by omega) (by omega)
          (by omega) (by omega) hno' hres

private theorem oddPrimeLoop_complete (n : ℕ) :
    ∀ (fuel d : ℕ), Nat.Prime n → 3 ≤ d → d ≤ n → n < d + 2 * fuel →
      oddPrimeLoop n d fuel = true
  | 0, d, _, hd3, hdn, hlt => by omega
  | fuel + 1, d, hn, hd3, hdn, hltf => by
      dsimp [oddPrimeLoop]
      split_ifs with hlt hdvd
      · rfl
      · exfalso
        have hd_dvd : d ∣ n := Nat.dvd_of_mod_eq_zero hdvd
        have h1 : d = 1 ∨ d = n := hn.eq_one_or_self_of_dvd d hd_dvd
        have hsq : d * d ≤ n := by omega
        have hmul : d < d * d := by nlinarith
        omega
      · have hsq : d * d ≤ n := by omega
        have hmul : d + 2 < d * d := by nlinarith
        exact oddPrimeLoop_complete n fuel (d + 2) hn (by omega) (by omega) (by omega)

/-- Fast computable primality predicate via odd trial division up to `√n`. -/
def isPrimeBool (n : ℕ) : Bool :=
  if n < 2 then false
  else if n = 2 then true
  else if n % 2 = 0 then false
  else oddPrimeLoop n 3 n

theorem isPrimeBool_eq_true_iff (n : ℕ) : isPrimeBool n = true ↔ Nat.Prime n := by
  unfold isPrimeBool
  split_ifs with h2 heq2 heven
  · constructor
    · intro h; simp at h
    · intro hp; have := hp.two_le; omega
  · subst heq2
    simpa using Nat.prime_two
  · constructor
    · intro h; simp at h
    · intro hp
      have h2dvd : 2 ∣ n := Nat.dvd_of_mod_eq_zero heven
      rcases hp.eq_one_or_self_of_dvd 2 h2dvd with h1 | hself <;> omega
  · constructor
    · intro hres
      have hodd : n % 2 = 1 := by omega
      have hno : ∀ k : ℕ, 3 ≤ k → k < 3 → k % 2 = 1 → ¬ k ∣ n := fun k _ hk => by omega
      exact oddPrimeLoop_sound n n 3 (by omega) hodd (by omega) rfl (by omega) (by omega) hno hres
    · intro hp
      exact oddPrimeLoop_complete n n 3 hp (by omega) (by have := hp.two_le; omega) (by omega)

end Primality

section Generator

/-- Computable state for generating OEIS A377090:
`holes` holds unvisited ranks strictly below `fresh` in strictly ascending order. -/
structure GenState where
  prev : ℤ
  holes : List ℕ
  fresh : ℕ
  deriving Repr, DecidableEq

def initState : GenState := ⟨0, [], 1⟩

@[inline]
def validRank (prev : ℤ) (r : ℕ) : Bool :=
  isPrimeBool (ofRank r - prev).natAbs

private def findHole (prev : ℤ) : List ℕ → Option (ℕ × List ℕ)
  | [] => none
  | r :: rs =>
      if validRank prev r then some (r, rs)
      else match findHole prev rs with
        | none => none
        | some (w, rs') => some (w, r :: rs')

private lemma findHole_some_spec (prev : ℤ) :
    ∀ (holes : List ℕ) (w : ℕ) (holes' : List ℕ),
      holes.Pairwise (· < ·) →
      findHole prev holes = some (w, holes') →
      w ∈ holes ∧
      validRank prev w = true ∧
      (∀ r ∈ holes, r < w → validRank prev r = false) ∧
      holes'.Pairwise (· < ·) ∧
      (∀ r : ℕ, r ∈ holes' ↔ (r ∈ holes ∧ r ≠ w))
  | [], _, _, _, h => by simp [findHole] at h
  | r :: rs, w, holes', hpw, h => by
      dsimp [findHole] at h
      split_ifs at h with hr
      · cases h
        rcases List.pairwise_cons.mp hpw with ⟨hlt, hpw_rs⟩
        refine ⟨by simp, hr, ?_, hpw_rs, ?_⟩
        · intro x hx hxw
          rcases List.mem_cons.mp hx with rfl | hx_rs
          · omega
          · have := hlt x hx_rs; omega
        · intro x
          constructor
          · intro hx
            refine ⟨by simp [hx], ?_⟩
            intro hxw; subst hxw
            have := hlt x hx; omega
          · rintro ⟨hx, hne⟩
            rcases List.mem_cons.mp hx with rfl | hx_rs
            · exact False.elim (hne rfl)
            · exact hx_rs
      · cases hrec : findHole prev rs with
        | none => simp [hrec] at h
        | some res =>
          rcases res with ⟨w0, rs'⟩
          simp only [hrec, Option.some.injEq, Prod.mk.injEq] at h
          rcases h with ⟨rfl, rfl⟩
          rcases List.pairwise_cons.mp hpw with ⟨hlt, hpw_rs⟩
          obtain ⟨hw_mem, hw_ok, hw_min, hrs'_pw, hrs'_mem⟩ :=
            findHole_some_spec prev rs w0 rs' hpw_rs hrec
          refine ⟨by simp [hw_mem], hw_ok, ?_, ?_, ?_⟩
          · intro x hx hxw
            rcases List.mem_cons.mp hx with rfl | hx_rs
            · exact Bool.eq_false_iff.mpr hr
            · exact hw_min x hx_rs hxw
          · apply List.pairwise_cons.mpr
            refine ⟨fun x hx => ?_, hrs'_pw⟩
            have hx_rs := (hrs'_mem x).mp hx
            exact hlt x hx_rs.1
          · intro x
            simp only [List.mem_cons]
            constructor
            · rintro (rfl | hx)
              · refine ⟨Or.inl rfl, ?_⟩
                intro hxw
                have := hlt _ hw_mem
                omega
              · have hx' := (hrs'_mem x).mp hx
                exact ⟨Or.inr hx'.1, hx'.2⟩
            · rintro ⟨(rfl | hx_rs), hne⟩
              · exact Or.inl rfl
              · exact Or.inr ((hrs'_mem x).mpr ⟨hx_rs, hne⟩)

private lemma findHole_none_spec (prev : ℤ) :
    ∀ holes : List ℕ, findHole prev holes = none →
      ∀ r ∈ holes, validRank prev r = false
  | [], _ => fun _ hr => by simp at hr
  | r :: rs, h => by
      dsimp [findHole] at h
      by_cases hr : validRank prev r = true
      · simp only [hr, ↓reduceIte] at h
        cases h
      · simp only [hr, Bool.false_eq_true, ↓reduceIte] at h
        cases hrec : findHole prev rs with
        | none =>
          intro x hx
          rcases List.mem_cons.mp hx with rfl | hx_rs
          · exact Bool.eq_false_iff.mpr hr
          · exact findHole_none_spec prev rs hrec x hx_rs
        | some res =>
          rcases res with ⟨w1, rs1⟩
          simp [hrec] at h

private def findFresh (prev : ℤ) (r : ℕ) : ℕ → Option ℕ
  | 0 => none
  | fuel + 1 => if validRank prev r then some r else findFresh prev (r + 1) fuel

private lemma findFresh_of_exists (prev : ℤ) :
    ∀ (fuel r k : ℕ), r ≤ k → k < r + fuel → validRank prev k = true →
      ∃ w : ℕ, findFresh prev r fuel = some w ∧
        r ≤ w ∧ validRank prev w = true ∧
        ∀ j : ℕ, r ≤ j → j < w → validRank prev j = false
  | 0, r, k, hrk, hkf, _ => by omega
  | fuel + 1, r, k, hrk, hkf, hk_ok => by
      dsimp [findFresh]
      split_ifs with hr_ok
      · refine ⟨r, rfl, le_rfl, hr_ok, fun j hj1 hj2 => by omega⟩
      · have hrk' : r + 1 ≤ k := by
          by_contra hle
          have : k = r := by omega
          subst this
          exact hr_ok hk_ok
        obtain ⟨w, hw_eq, hw_ge, hw_ok, hw_min⟩ :=
          findFresh_of_exists prev fuel (r + 1) k hrk' (by omega) hk_ok
        refine ⟨w, hw_eq, by omega, hw_ok, ?_⟩
        intro j hj1 hj2
        by_cases hjr : j = r
        · subst hjr; exact Bool.eq_false_iff.mpr hr_ok
        · exact hw_min j (by omega) hj2

private def freshFuel (prev : ℤ) (fresh : ℕ) : ℕ :=
  2 * (3 * prev.natAbs + 2 * fresh + 2) + 5

private lemma exists_fresh_valid (prev : ℤ) (fresh : ℕ) :
    ∃ k : ℕ, fresh ≤ k ∧ k < fresh + freshFuel prev fresh ∧ validRank prev k = true := by
  let M : ℕ := fresh + prev.natAbs + 1
  have hM : M ≠ 0 := by omega
  obtain ⟨q, hq_prime, hM_lt_q, hq_le_2M⟩ := Nat.exists_prime_lt_and_le_two_mul M hM
  let z : ℤ := prev + (q : ℤ)
  let k : ℕ := toRank z
  have hz_abs_gt : fresh < z.natAbs := by
    dsimp [z, M] at hM_lt_q ⊢
    omega
  have hz_abs_le : z.natAbs ≤ prev.natAbs + 2 * M := by
    dsimp [z, M] at hq_le_2M ⊢
    omega
  have hk_ge : fresh ≤ k := by
    dsimp [k, toRank]
    split_ifs <;> omega
  have hk_le : k ≤ 2 * (prev.natAbs + 2 * M) := by
    dsimp [k, toRank]
    split_ifs <;> omega
  have hk_lt : k < fresh + freshFuel prev fresh := by
    dsimp [freshFuel, M] at hk_le ⊢
    omega
  refine ⟨k, hk_ge, hk_lt, ?_⟩
  rw [validRank, isPrimeBool_eq_true_iff]
  dsimp [k, z]
  rw [ofRank_toRank, add_sub_cancel_left, Int.natAbs_natCast]
  exact hq_prime

private lemma findFresh_spec (prev : ℤ) (fresh : ℕ) :
    ∃ w : ℕ, findFresh prev fresh (freshFuel prev fresh) = some w ∧
      fresh ≤ w ∧ validRank prev w = true ∧
      ∀ j : ℕ, fresh ≤ j → j < w → validRank prev j = false := by
  obtain ⟨k, hfk, hkf, hk_ok⟩ := exists_fresh_valid prev fresh
  exact findFresh_of_exists prev (freshFuel prev fresh) fresh k hfk hkf hk_ok

private lemma pairwise_range' (s n : ℕ) : (List.range' s n).Pairwise (· < ·) := by
  induction n generalizing s with
  | zero => simp
  | succ n ih =>
      rw [List.range'_succ, List.pairwise_cons]
      refine ⟨fun x hx => ?_, ih (s + 1)⟩
      rw [List.mem_range'] at hx
      omega

/-- One greedy step updating `(prev, holes, fresh)`. -/
def genStep (st : GenState) : GenState :=
  match findHole st.prev st.holes with
  | some (w, holes') => ⟨ofRank w, holes', st.fresh⟩
  | none =>
      let w := (findFresh st.prev st.fresh (freshFuel st.prev st.fresh)).getD st.fresh
      ⟨ofRank w, st.holes ++ List.range' st.fresh (w - st.fresh), w + 1⟩

/-- Computable state after `n` greedy steps of OEIS A377090. -/
def genState : ℕ → GenState
  | 0 => initState
  | n + 1 => genStep (genState n)

/-- Computable `n`-th term of OEIS A377090. -/
def genTerm (n : ℕ) : ℤ :=
  (genState n).prev

private def StateInv (n : ℕ) (st : GenState) : Prop :=
  st.prev = a377090 n ∧
  st.holes.Pairwise (· < ·) ∧
  (∀ r ∈ st.holes, r < st.fresh) ∧
  (∀ r : ℕ, ofRank r ∈ prefixSet n ↔ (r < st.fresh ∧ r ∉ st.holes))

private lemma prefixSet_succ (n : ℕ) :
    prefixSet (n + 1) = insert (a377090 (n + 1)) (prefixSet n) := by
  simp only [prefixSet, Finset.range_add_one, Finset.image_insert]

private lemma stateInv_step {n : ℕ} {st : GenState} (hinv : StateInv n st) :
    StateInv (n + 1) (genStep st) := by
  rcases hinv with ⟨hprev, hpw, hlt_fresh, hvis⟩
  let st' := genStep st
  have hspec_choice : ∃ w : ℕ,
      st'.prev = ofRank w ∧
      st'.holes.Pairwise (· < ·) ∧
      (∀ r ∈ st'.holes, r < st'.fresh) ∧
      (¬ (w < st.fresh ∧ w ∉ st.holes)) ∧
      validRank st.prev w = true ∧
      (∀ j : ℕ, j < w → ¬ (j < st.fresh ∧ j ∉ st.holes) → validRank st.prev j = false) ∧
      (∀ r : ℕ, (r < st'.fresh ∧ r ∉ st'.holes) ↔ (r = w ∨ (r < st.fresh ∧ r ∉ st.holes))) := by
    dsimp only [st', genStep]
    cases hH : findHole st.prev st.holes with
    | some res =>
      rcases res with ⟨w, holes'⟩
      obtain ⟨hw_mem, hw_ok, hw_min, hpw', hmem'⟩ :=
        findHole_some_spec st.prev st.holes w holes' hpw hH
      refine ⟨w, rfl, hpw', fun r hr => hlt_fresh r (hmem' r |>.mp hr).1, ?_, hw_ok, ?_, ?_⟩
      · intro hcontr; exact hcontr.2 hw_mem
      · intro j hjw hjvis
        have hj_lt : j < st.fresh := by
          have := hlt_fresh w hw_mem
          omega
        have hj_mem : j ∈ st.holes := by
          by_contra hj_not
          exact hjvis ⟨hj_lt, hj_not⟩
        exact hw_min j hj_mem hjw
      · intro r
        constructor
        · rintro ⟨hrf, hrn⟩
          by_cases hrw : r = w
          · exact Or.inl hrw
          · refine Or.inr ⟨hrf, fun hmem => hrn ((hmem' r).mpr ⟨hmem, hrw⟩)⟩
        · rintro (rfl | ⟨hrf, hrn⟩)
          · exact ⟨hlt_fresh r hw_mem, fun hmem => ((hmem' r).mp hmem).2 rfl⟩
          · refine ⟨hrf, fun hmem => hrn ((hmem' r).mp hmem).1⟩
    | none =>
      have hnone := findHole_none_spec st.prev st.holes hH
      obtain ⟨w, hw_eq, hw_ge, hw_ok, hw_min⟩ := findFresh_spec st.prev st.fresh
      simp only [hw_eq, Option.getD_some]
      have hpw_app : (st.holes ++ List.range' st.fresh (w - st.fresh)).Pairwise (· < ·) := by
        rw [List.pairwise_append]
        refine ⟨hpw, pairwise_range' st.fresh (w - st.fresh), fun a ha b hb => ?_⟩
        rw [List.mem_range'_1] at hb
        have := hlt_fresh a ha
        omega
      refine ⟨w, rfl, hpw_app, ?_, ?_, hw_ok, ?_, ?_⟩
      · intro r hr
        rw [List.mem_append] at hr
        rcases hr with hr | hr
        · have := hlt_fresh r hr; omega
        · rw [List.mem_range'_1] at hr; omega
      · intro hcontr; omega
      · intro j hjw hjvis
        by_cases hjf : j < st.fresh
        · have hj_mem : j ∈ st.holes := by
            by_contra hj_not; exact hjvis ⟨hjf, hj_not⟩
          exact hnone j hj_mem
        · exact hw_min j (by omega) hjw
      · intro r
        have hw_sum : st.fresh + (w - st.fresh) = w := Nat.add_sub_cancel' hw_ge
        simp only [List.mem_append, List.mem_range'_1, not_or]
        constructor
        · rintro ⟨hrw1, ⟨hr_nholes, hr_nrange⟩⟩
          by_cases hrw : r = w
          · exact Or.inl hrw
          · refine Or.inr ⟨?_, hr_nholes⟩
            by_contra hjf
            exact hr_nrange ⟨by omega, by omega⟩
        · rintro (rfl | ⟨hrf, hrn⟩)
          · refine ⟨Nat.lt_succ_self _, ⟨fun h => ?_, fun h => ?_⟩⟩
            · have := hlt_fresh r h; omega
            · omega
          · exact ⟨by omega, ⟨hrn, fun h => by omega⟩⟩
  rcases hspec_choice with ⟨w, hprev', hpw', hlt', hw_nvis, hw_ok, hj_fail, hvis'⟩
  have hw_not_mem : ofRank w ∉ prefixSet n := by
    intro hmem
    exact hw_nvis ((hvis w).mp hmem)
  have hw_prime : Nat.Prime (ofRank w - a377090 n).natAbs := by
    rw [← hprev]
    exact (isPrimeBool_eq_true_iff _).mp hw_ok
  have hrank_le : toRank (a377090 (n + 1)) ≤ w := by
    simpa [toRank_ofRank] using a377090_greedy_rank hw_not_mem hw_prime
  have hrank_eq : toRank (a377090 (n + 1)) = w := by
    by_contra hne
    have hlt : toRank (a377090 (n + 1)) < w := Nat.lt_of_le_of_ne hrank_le hne
    have ha_not_mem : ofRank (toRank (a377090 (n + 1))) ∉ prefixSet n := by
      rw [ofRank_toRank]
      exact a377090_not_mem_prefixSet n
    have ha_nvis : ¬ (toRank (a377090 (n + 1)) < st.fresh ∧ toRank (a377090 (n + 1)) ∉ st.holes) := by
      intro hmem
      exact ha_not_mem ((hvis _).mpr hmem)
    have hfalse := hj_fail (toRank (a377090 (n + 1))) hlt ha_nvis
    have htrue : validRank st.prev (toRank (a377090 (n + 1))) = true := by
      rw [validRank, isPrimeBool_eq_true_iff, ofRank_toRank, hprev]
      exact a377090_step_prime n
    rw [htrue] at hfalse
    cases hfalse
  have ha_eq : ofRank w = a377090 (n + 1) := by
    rw [← hrank_eq, ofRank_toRank]
  refine ⟨?_, hpw', hlt', ?_⟩
  · rw [hprev', ha_eq]
  · intro r
    rw [prefixSet_succ, Finset.mem_insert, ← ha_eq, ofRank_injective.eq_iff, hvis, hvis']

private theorem genState_inv : ∀ n : ℕ, StateInv n (genState n)
  | 0 => by
      refine ⟨rfl, .nil, fun _ h => by simp [genState, initState] at h, ?_⟩
      intro r
      change ofRank r ∈ prefixSet 0 ↔ (r < 1 ∧ r ∉ ([] : List ℕ))
      have hpref0 : prefixSet 0 = ({0} : Finset ℤ) := by
        unfold prefixSet
        rw [Finset.range_one, Finset.image_singleton, a377090_zero]
      rw [hpref0, Finset.mem_singleton]
      simp only [List.not_mem_nil, not_false_eq_true, and_true]
      constructor
      · intro hr
        have : toRank (ofRank r) = toRank 0 := congrArg toRank hr
        rw [toRank_ofRank, toRank_zero] at this
        omega
      · intro hr1
        have : r = 0 := by omega
        subst this
        exact ofRank_zero
  | n + 1 => stateInv_step (genState_inv n)

/-- **Exact equivalence**: the computable fast generator `genTerm n` equals the specification
`a377090 n` for every natural number `n`. -/
theorem genTerm_eq_a377090 (n : ℕ) : genTerm n = a377090 n :=
  (genState_inv n).1

end Generator

section KernelPrefixCertification

/-- Prefix `a(0)..a(40)` as a literal list for kernel verification. -/
def expectedPrefix41 : List ℤ :=
  [0, 2, -1, 1, -2, 3, -4, -6, -3, 4, 6, -5, -7, -9, 8, 5, 7, 9, -8, -10, -12,
   11, 13, 10, 12, -11, -13, -15, 14, 16, 18, 15, -14, -16, -18, 19, 17, 20, -17, -19, -21]

private def collectGenTerms : ℕ → GenState → List ℤ
  | 0, _ => []
  | count + 1, st => st.prev :: collectGenTerms count (genStep st)

private lemma collectGenTerms_length :
    ∀ (count : ℕ) (st : GenState), (collectGenTerms count st).length = count
  | 0, _ => rfl
  | count + 1, st => by
      simp [collectGenTerms, collectGenTerms_length count (genStep st)]

private lemma collectGenTerms_getElem :
    ∀ (count i k : ℕ) (hi : i < count),
      (collectGenTerms count (genState k))[i]'(by rw [collectGenTerms_length]; exact hi) =
        genTerm (k + i)
  | 0, _, _, hi => by omega
  | count + 1, 0, k, _ => by
      simp [collectGenTerms, genTerm]
  | count + 1, i + 1, k, hi => by
      have ih := collectGenTerms_getElem count i (k + 1) (by omega)
      simpa [collectGenTerms, genState, Nat.add_assoc, Nat.add_comm, Nat.add_left_comm] using ih

theorem prefix_0_40_kernel_eq :
    collectGenTerms 41 initState = expectedPrefix41 := by
  decide

/-- **Kernel-verified prefix `a(0)..a(40)` of OEIS A377090**:
certifies in the Lean kernel (without `native_decide`) the exact values of `a377090 n`
for all `0 ≤ n ≤ 40`, including `a(0)=0, a(1)=2, a(2)=-1, a(3)=1` (`Δ_3 = -1/2 < 0`). -/
theorem prefix_0_40_kernel_verified :
    ∀ i (hi : i < expectedPrefix41.length), a377090 i = expectedPrefix41[i]'hi := by
  intro i hi
  have hlen : expectedPrefix41.length = 41 := by decide
  rw [← genTerm_eq_a377090 i]
  have h0 : genTerm i = (collectGenTerms 41 initState)[i]'(by
      simpa [prefix_0_40_kernel_eq] using hi) := by
    have hg := collectGenTerms_getElem 41 i 0 (by omega)
    simpa [genState] using hg.symm
  rw [h0]
  simp_rw [prefix_0_40_kernel_eq]

/-- Direct corollary certifying `a377090 3 = 1`, hence signed deviation `|a_3| - 3/2 = -1/2 < 0`
while unsigned deviation `||a_3| - 3/2| = 1/2`. -/
theorem signed_deviation_at_3 :
    a377090 3 = 1 ∧
      ((a377090 3).natAbs : ℝ) - (3 : ℝ) / 2 = -((1 : ℝ) / 2) ∧
      |((a377090 3).natAbs : ℝ) - (3 : ℝ) / 2| = (1 : ℝ) / 2 := by
  have ha3 : a377090 3 = 1 := prefix_0_40_kernel_verified 3 (by decide)
  rw [ha3]
  norm_num

end KernelPrefixCertification

section ExecutableCertification

/-- Check rational Hasler inequality `68^d < 25^d * (n + 2)^4` (proved sufficient via
`coarse68_25_certifies_bound` using `taylorHi ≤ 68 / 25`). -/
@[inline]
private def passesBoundBool (d n : ℕ) : Bool :=
  decide (68 ^ d < 25 ^ d * (n + 2) ^ 4)

/-- Check rational violation inequality `10^53 * (n + 2)^4 ≤ 27^53` (sound via `taylorLo > 27/10`). -/
@[inline]
private def failsViolationBool (n : ℕ) (d : ℕ) : Bool :=
  decide (10 ^ d * (n + 2) ^ 4 ≤ 27 ^ d)

def runCert (limit : ℕ := 370340) : IO UInt32 := do
  let mut st := initState
  let mut seenD : Std.HashMap ℕ (ℕ × ℤ) := {}
  let mut violFirst : Option (ℕ × ℤ × ℕ) := none
  let mut violPos : Option (ℕ × ℤ × ℕ) := none
  let mut violNeg : Option (ℕ × ℤ × ℕ) := none
  let mut maxPosTwo : ℕ × ℕ × ℤ := (0, 0, 0)
  let mut maxNegTwo : ℕ × ℕ × ℤ := (0, 0, 0)
  let mut tableMismatch : Option String := none
  for n in [:limit + 1] do
    let a := st.prev
    let twoAbs := 2 * a.natAbs
    let signed2 : ℤ := (twoAbs : ℤ) - (n : ℤ)
    let d := signed2.natAbs
    if twoAbs ≥ n then
      let pos2 := twoAbs - n
      if pos2 > maxPosTwo.1 then maxPosTwo := (pos2, n, a)
    else
      let neg2 := n - twoAbs
      if neg2 > maxNegTwo.1 then maxNegTwo := (neg2, n, a)
    if !passesBoundBool d n then
      if violFirst.isNone then
        violFirst := some (n, a, d)
      if signed2 ≥ 0 && violPos.isNone then
        violPos := some (n, a, d)
      if signed2 < 0 && violNeg.isNone then
        violNeg := some (n, a, d)
    if !seenD.contains d then
      seenD := seenD.insert d (n, a)
      if n ≤ 370313 && passesBoundBool d n then
        if earliest51Table.contains (d, n, a) then
          pure ()
        else
          tableMismatch := some s!"non-violating earliest entry ({d}, {n}, {a}) in 0..370313 not in earliest51Table"
    if n < limit then
      st := genStep st
  if let some err := tableMismatch then
    IO.eprintln s!"FAIL: {err}"
    return 1
  let mut missing : List (ℕ × ℕ × ℤ) := []
  for entry in earliest51Table do
    let (d, n, a) := entry
    if seenD.get? d != some (n, a) then
      missing := entry :: missing
  if !missing.isEmpty then
    IO.eprintln s!"FAIL: earliest51Table entries missing or mismatched: {missing.length}"
    return 1
  IO.println s!"Verified genStep = a377090 trace cleanly through n = {limit}"
  IO.println s!"Matched all {earliest51Table.length} non-violating earliest d records in earliest51Table"
  if let some (nf, af, df) := violFirst then
    IO.println s!"Earliest logarithmic violation: n={nf}, a={af}, d={df}, certified={failsViolationBool nf df}"
  if let some (np, ap, dp) := violPos then
    IO.println s!"Earliest positive violation: n={np}, a={ap}, 2*Delta={dp}, certified={failsViolationBool np dp}"
  if let some (nn, an, dn) := violNeg then
    IO.println s!"Earliest negative violation: n={nn}, a={an}, 2*(-Delta)={dn}, certified={failsViolationBool nn dn}"
  IO.println s!"Peak positive 2*Delta in 0..{limit}: {maxPosTwo}"
  IO.println s!"Peak negative 2*(-Delta) in 0..{limit}: {maxNegTwo}"
  return 0

def main : IO UInt32 :=
  runCert 370340

end ExecutableCertification

end A377090

def main : IO UInt32 :=
  A377090.main
