module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2243

private def images : List Nat := [
  0x1156408d3ab1d001154408d79b1d001152408d7a31d012215200d3b398a12257200cbac1cc01196408cbaba1201154408d3b31d085e465d5c2011891008c91916a2a2f00914819d651193011d66285581912b38804cea2341ab12a97200cf6a2500119492856719101008c81914929f71008a71a14921b7b41026d66033965a28808de46121afa28808da46121af92880b5206121af92880a5a06121af71a1510093b314841a4f00951bd18412a57200d5821ccb2a91011834cdc662ad3011c34d60601a164095371194012166284f91914920406d2ee341655327671014408d012a97200cd9220eb3e8a3c6602312355a3461012408cea4ecc1a620229e79d6cc1a620229e7b55cc1a66022a27addcc1a66022a2700956711879a6b012a97300899b1d0552f1011834cdc650804a5a33624ef40804bc9f4544ed00914611478da6e011543090dbca0ea5dea9204c200d040804bd1f3544ed40804a59f3544ed40804951f6544eda28408de6e231271225730091a298e54e3661014408ce33ab310091b3148b3e2aa204c200d2011543090fbc9b06a0408de8e22a6755a33011834d5c6510027d2f0449a7646755101771848920407de8c22a27]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89720 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (64, 0x4f2b793a78f267eac727eb5796289a49653a420727e94f26994e8522686993cadd4e9e38727e24f269126317268510d188844612cf20b11c9fc909d1a3c5624eadc4307778d1b8530777cb1be10f46803b7821ca9b83d15e2991d49a1a30f467c3b7811ca99c3d15c2992449a14020d1b0834661ca9a46b9c41ae714522da10fda03b7800062e0018bf0062f8018c90a6310298a70a6478019330a647c2991606d08c1b4090061940186d0061ac01874)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89721 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89722 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 9, 8, 6, 3, 0, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89723 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 6, 3, 0, 3, 0, 6, 4, 1] 9 319 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (87, 0x34882bea2d23987cbd220b78869edc244364cc5d6b52758f2cd220b30d29bcfcc16054ba714e7da4e046938c6dc55eb19ce6b2531b7156f2736ac6ed2a8bb50a2ed471bb49c34a76f67b7814ca6e610769214aa92efaa4bc2a92f1aa4bb6a92eeb71582c6737ac9426a92f7aa4be2a92f9a28f6a8a3dba28f669a327a68c9a9a328a28df28a37da28dee79f4d9e7d3a79f4c9a7c4269f0e9a7c3e5401c93c911d5cfc8d1769a4e10271bd87170f8b29661da55816695fe0f17bdb71d5cf871a31da4de3714ed1a4e056938c89ca016d314db4c526d3145b4c506d313da4e30664e518972f625cb979bac5a785969e15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89724 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 3, 0, 6, 4, 1] 10 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89725 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 3, 0, 6, 4, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89726 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 6, 4, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89727 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89728 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89729 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 3, 0, 6, 4, 1] 5 27 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89730 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89731 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89732 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 1, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89733 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89734 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89735 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 1, 0, 0, 1, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89736 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 1, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89737 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 3, 0, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89738 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89739 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89740 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 1, 0, 0, 1, 3, 0, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89741 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 3, 0, 6, 4, 1] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89742 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 0, 6, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89743 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89744 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89745 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89746 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89747 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89748 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89749 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 1, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89750 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 1, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89751 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 1, 3, 0, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89752 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 3, 0, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89753 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89754 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89755 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89756 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89757 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89758 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 3, 0, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89759 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 3, 0, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2243
