import LeanVerify.Transitions
namespace LeanVerify
def decryptx_kitSupplySafe (st : ContractState) : Prop :=
  st.totalSupply <= decryptx_kitMaxCap ∧ st.senderBalance <= st.totalSupply
end LeanVerify
