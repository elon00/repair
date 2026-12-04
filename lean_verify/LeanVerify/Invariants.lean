import LeanVerify.Transitions
namespace LeanVerify
def repairSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= repairMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
