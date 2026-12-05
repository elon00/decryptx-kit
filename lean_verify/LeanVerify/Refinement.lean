import LeanVerify.Correctness
namespace LeanVerify
def decryptx_kitInit : ContractState :=
  { owner := 1, pendingOwner := 2, locked := 1, totalSupply := 0, senderBalance := 0 }
example : (decryptx_kitMint decryptx_kitInit 2 (2 * decryptx_kitUnitCostWei)).isSome = true := by decide
example : decryptx_kitMint { decryptx_kitInit with locked := 2 } 1 decryptx_kitUnitCostWei = none := by decide
example : decryptx_kitAcceptOwner decryptx_kitInit 0 = none := by decide
end LeanVerify
