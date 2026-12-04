import LeanVerify.Correctness
namespace LeanVerify
def repairInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (repairMint repairInit 2 (2 * repairUnitCostWei)).isSome = true := by decide
example : repairMint { repairInit with locked := 2 } 1 repairUnitCostWei = none := by decide
example : repairAcceptOwner repairInit 0 = none := by decide
end LeanVerify
