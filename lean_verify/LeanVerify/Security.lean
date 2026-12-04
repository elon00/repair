import LeanVerify.Invariants
namespace LeanVerify
theorem repair_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : repairMint st amt val = none := by
  simp [repairMint, hLock]

theorem repair_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * repairUnitCostWei) : repairMint st amt val = none := by
  unfold repairMint
  simp [Nat.not_le_of_lt hUnder]

theorem repair_zero_owner_rejected (st : ContractState) :
    repairAcceptOwner st 0 = none := by
  simp [repairAcceptOwner]
end LeanVerify
