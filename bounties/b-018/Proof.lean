import LeanMultisig.Model.Proofs

open LeanMultisig.Model

private theorem approvedRun_invariants
    (ms : Multisig) :
    ∀ (votes : List (Bool × Pubkey × Int)) (p p' : Proposal),
      p.approved.Nodup →
      p.rejected.Nodup →
      (∀ k, k ∈ p.approved → k ∉ p.rejected) →
      (∀ k, k ∈ p.approved → ms.memberHasPermission k .vote = true) →
      (∀ ts, p.status = .approved ts → ms.threshold ≤ p.approved.length) →
      votes.foldlM
        (fun q v => if v.1 then proposalApprove ms q v.2.1 v.2.2
                    else proposalReject ms q v.2.1 v.2.2) p = .ok p' →
      p'.approved.Nodup ∧
      p'.rejected.Nodup ∧
      (∀ k, k ∈ p'.approved → k ∉ p'.rejected) ∧
      (∀ k, k ∈ p'.approved → ms.memberHasPermission k .vote = true) ∧
      (∀ ts, p'.status = .approved ts → ms.threshold ≤ p'.approved.length) := by
  intro votes
  induction votes with
  | nil =>
      intro p p' hA hR hD hP hT hrun
      simp only [List.foldlM, pure, Except.pure] at hrun
      cases hrun
      exact ⟨hA, hR, hD, hP, hT⟩
  | cons v vs ih =>
      rcases v with ⟨flag, member, now⟩
      cases flag
      · intro p p' hA hR hD hP hT hrun
        simp only [List.foldlM, bind, Except.bind] at hrun
        cases hstep : proposalReject ms p member now with
        | error e =>
            simp [hstep] at hrun
        | ok q =>
            simp [hstep] at hrun
            have hpres := proposalReject_preserves_disjoint_and_nodup
              ms p q member now hA hR hD hstep
            have hreq := proposalReject_requires_vote ms p q member now hstep
            have hPq : ∀ k, k ∈ q.approved → ms.memberHasPermission k .vote = true := by
              intro k hk
              have hmem : k ∈ p.approved := by
                have hs := hstep
                unfold proposalReject at hs
                split at hs
                · cases hs
                split at hs
                · cases hs
                cases hst : p.status with
                | active t =>
                    rw [hst] at hs
                    dsimp only at hs
                    split at hs
                    · cases hs
                    split at hs
                    · cases hs
                    cases hs
                    exact mem_removeKey_imp member k p.approved hk
                | _ =>
                    rw [hst] at hs
                    cases hs
              exact hP k hmem
            have hTq : ∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length := by
              intro ts happ
              have hs := hstep
              unfold proposalReject at hs
              split at hs
              · cases hs
              split at hs
              · cases hs
              cases hst : p.status with
              | active t =>
                  rw [hst] at hs
                  dsimp only at hs
                  split at hs
                  · cases hs
                  split at hs
                  · cases hs
                  cases hs
                  simp only at happ
                  split at happ <;> cases happ
              | _ =>
                  rw [hst] at hs
                  cases hs
            exact ih q p' hpres.1 hpres.2.1 hpres.2.2 hPq hTq hrun
      · intro p p' hA hR hD hP hT hrun
        simp only [List.foldlM, bind, Except.bind] at hrun
        cases hstep : proposalApprove ms p member now with
        | error e =>
            simp [hstep] at hrun
        | ok q =>
            simp [hstep] at hrun
            have hpres := proposalApprove_preserves_disjoint_and_nodup
              ms p q member now hA hR hD hstep
            have hreq := proposalApprove_requires_vote ms p q member now hstep
            have hTq : ∀ ts, q.status = .approved ts → ms.threshold ≤ q.approved.length := by
              intro ts happ
              exact proposalApprove_approved_implies_threshold ms p q member now ts hstep happ
            have hPq : ∀ k, k ∈ q.approved → ms.memberHasPermission k .vote = true := by
              intro k hk
              have hmem : k = member ∨ k ∈ p.approved := by
                have hs := hstep
                unfold proposalApprove at hs
                split at hs
                · cases hs
                split at hs
                · cases hs
                cases hst : p.status with
                | active t =>
                    rw [hst] at hs
                    dsimp only at hs
                    split at hs
                    · cases hs
                    split at hs
                    · cases hs
                    cases hs
                    simpa [mem_insertKeySorted] using hk
                | _ =>
                    rw [hst] at hs
                    cases hs
              rcases hmem with rfl | hmem
              · exact hreq.2
              · exact hP k hmem
            exact ih q p' hpres.1 hpres.2.1 hpres.2.2 hPq hTq hrun

theorem LeanMultisig.Model.approvedRun_threshold_distinct_voters
    (ms : Multisig) (multisigKey creator : Pubkey) (txIndex : Nat) (created : Int)
    (p0 p : Proposal) (votes : List (Bool × Pubkey × Int)) (ts : Int)
    (hcreate : proposalCreate ms multisigKey creator txIndex false created = .ok p0)
    (hrun : votes.foldlM (fun (q : Proposal) (v : Bool × Pubkey × Int) =>
        if v.1 then proposalApprove ms q v.2.1 v.2.2 else proposalReject ms q v.2.1 v.2.2)
        p0 = .ok p)
    (happ : p.status = .approved ts) :
    p.approved.Nodup ∧ (∀ k ∈ p.approved, ms.memberHasPermission k .vote = true) ∧
      ms.threshold ≤ p.approved.length := by
  have hstart : p0.approved = [] ∧ p0.rejected = [] ∧ p0.status = .active created := by
    unfold proposalCreate at hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    split at hcreate
    · cases hcreate
    cases hcreate
    exact ⟨rfl, rfl, rfl⟩
  have hA : p0.approved.Nodup := by simp [hstart.1]
  have hR : p0.rejected.Nodup := by simp [hstart.2.1]
  have hD : ∀ k, k ∈ p0.approved → k ∉ p0.rejected := by simp [hstart.1]
  have hP : ∀ k, k ∈ p0.approved → ms.memberHasPermission k .vote = true := by
    simp [hstart.1]
  have hT : ∀ t, p0.status = .approved t → ms.threshold ≤ p0.approved.length := by
    intro t ht
    rw [hstart.2.2] at ht
    cases ht
  have hfinal := approvedRun_invariants ms votes p0 p hA hR hD hP hT hrun
  exact ⟨hfinal.1, hfinal.2.2.1, hfinal.2.2.2.2 ts happ⟩
