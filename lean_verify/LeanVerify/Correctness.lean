import LeanVerify.Security
namespace LeanVerify
theorem decryptx_kit_mint_preserves_cap (st st' : ContractState) (amt val : Nat)
    (hOk : decryptx_kitMint st amt val = some st') :
    st'.totalSupply <= decryptx_kitMaxCap ∧ st'.totalSupply = st.totalSupply + amt := by
  unfold decryptx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  rename_i hL hA hV hCap
  injection hOk with hEq
  subst hEq
  dsimp only
  omega

theorem decryptx_kit_mint_conserves_supply_diff (st st' : ContractState) (amt val : Nat)
    (hInv : st.senderBalance <= st.totalSupply)
    (hOk : decryptx_kitMint st amt val = some st') :
    st'.senderBalance <= st'.totalSupply := by
  unfold decryptx_kitMint at hOk
  repeat (split at hOk; try contradiction)
  injection hOk with hEq
  subst hEq
  dsimp only
  omega
end LeanVerify
