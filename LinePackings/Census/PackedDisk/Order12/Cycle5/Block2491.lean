module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2491

private def images : List Nat := [
  0x3328201151b3e48012903091653e4d33a0a20055bb5128cea0232c34adc613660342cbaa5c4bc660232834adc604660232834adc6b39834ce8022a27122c4019cbace2c1214e30097a45933398810093b45540125030914bbdab342440090d7de8a122c4019cb9c68c0124e30914bb60ba39834cee022a270389681854629129c6a0232c34adc6bbe2022a834cd86a3e2022ac34cd86a4660232c34adc67c66022ac34d586839834d6c022a67102b15118eba66733282011517de4812a66011914d6ce136a0342cb4cdc4045e4552e33b648332c2011538be885c1c34d6c02326703e2022a834cd8613a84019898de4a04662332c55d5c804ea233ac55b6083328201151bbe4854660232c34d5c69b05671014520d012aa6011919a6ee142a4019cbba66cab9834cec022a27039834ce8022a27b324022a878bd021390c300978495462a6023ac34d606201503091463e561566033acb4c5841b1c99daa0341659b8d6610158204a1ba0b9daa0321a515a40332898bd4415a2033a8b9a584980d6611ca12215b520022a477b502a5a0022a477b5020520022a477b502b324022a877c1028aa60232c34d5c680a6033acbaa58463a8022ac78c902ac986859c34a8801414e300924519614d16718158288ca80968184e62912980967185462910]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 0, 7, 6, 4, 1] 5 20 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (7, 0x10c4e002b5c00769001dac0076a001da00076e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 3, 0, 5, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 5, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 0, 7, 6, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 5, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 7 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 0, 5, 0, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 0, 5, 0, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 0, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 0, 7, 6, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (11, 0x817991e83b8648080ec7a853e960ec79c3ce940ec7a0442160ec7a428d94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (11, 0x132d25492f2510c0b438ff0f4f97381ae4d4586318d04b1f0d287d2c90183)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (5, 0x1641d3562b394c1e10ec79081f83)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 1, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (62, 0xb61f5eb8efd72bb36bad2762c6cd8b0ccaa32ba9910ea6e5a1cb1b772c616c8b6d7242cec8b4a7242a589032724096c8986ae3c15890b06242bd8af6f72bcc2bad2e62c6c98b1b1aa32b29910da0e2c9cb0cf72c2a5cce4972c376724da733905b66e39aa22255aa7902662335c2733a2dcce5e6d9c9a2dc7a72c6e5cb1dc72c619cb1018601ad780a2801c49f85ea7a271dd24cc653081cccfc6d9cc5ab40462bb8192ac062bb7d7828a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (4, 0xb220f308e58bc397aeb161)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (47, 0x308e89e23a3f08e8ae23a4788e90c2b3578acd9c2b35b8acdbe2b36ac8a30e2396b8ac84623e7d89010b228cd89055dc7dbd8aee2da966d89033b228d6b8f0e6242c752ee1aeb4d58b1b46241af422c7cebdfec8b937241c1cb1beb22e51c90bd623e658900fb228c589054c87bb18aee1c453b2eb15dba4266eb15abac53aeb14d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (26, 0x62f3e9ca87f732d25ca901732f79caa39fc940dccb2943a1bdab2eaf2dcf7e2f00f69432ba739ae9ce2eaa62ae9cdeeaa61f2dce1e891ded4cbdb67deea9c76ba727bc3a7f9823d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 0, 5, 0, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 4, 0, 5, 0, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2491
