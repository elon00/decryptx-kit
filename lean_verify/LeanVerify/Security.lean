import LeanVerify.Invariants
namespace LeanVerify
theorem decryptx_kit_reentrancy_blocked (st : ContractState) (amt val : Nat)
    (hLock : st.locked != 1) : decryptx_kitMint st amt val = none := by
  simp [decryptx_kitMint, hLock]

theorem decryptx_kit_underpaid_rejected (st : ContractState) (amt val : Nat)
    (hUnder : val < amt * decryptx_kitUnitCostWei) : decryptx_kitMint st amt val = none := by
  unfold decryptx_kitMint
  simp [Nat.not_le_of_lt hUnder]

theorem decryptx_kit_zero_owner_rejected (st : ContractState) :
    decryptx_kitAcceptOwner st 0 = none := by
  simp [decryptx_kitAcceptOwner]
end LeanVerify
