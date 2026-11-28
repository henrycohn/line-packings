module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1722

private def images : List Nat := [
  0x10468b28b4bef2120047aa913b6f2010487aa4d3c6f40008a8b2834cdc6100ce822456de8a1008a922076d6ce000047aa433b608008869bac95b6b0201548b2c34cdc6abaf0118124288ca5e6e118104288c600949bac34ae060008c9ba834ae06100d0922856beca100c8ac2c56be4a10088ac2c76ae6e201968aa833be48756f0118124288cbd26e118104288c0008291a0d5a6ae011428225769df4308089bac55c68c1180c9bac55d6080100a8b2834cdc6100c49220dbaeae30810abac55a66c3080e9d2e55a62c1180eac2c55b648a4eee118104288c01142819d7aa66c610149bac34ae06000829228d79e2a008c4a2acf8a66cb4e8e118104288c04e8e118104288c756d0118124288c000828224b69df4008c492a8d7a63611008ac2c76ae6e01046b32898be4a0024e118104288c0104892a877c6cc001d0118124288c12010acae569deabbab0118124288c00886a3acb9b6080104aacae77a62c03ab0118124288cada6e118104288c008c4a2a4fbb6080526e118104288c75ab0118124288cb526e118104288c20142819d7aa66c00082819cbaa66cb3ab0118124288c0026e118104288c0000e118104288c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 2, 0, 0, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 2, 0, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 3, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 3, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 3, 2, 0, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 3, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 2, 3, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 2, 3, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 2, 3, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 2, 3, 2, 0, 0, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 3, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 3, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 0, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (1, 0xf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (34, 0x3a65acd9b3c0a6c8cd9b3b0a6c7429b1e264d6c9935c32491829b210a6c70b92451a6c9869b2a2a05109935a264d6481252164cc4780d81a6c9469b271a6ca429b19164cb05932b164cb45933010356829b150a6c5c3009a0a6c4018005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (42, 0x962e36412078e17ce280f9841992019835a6c8969b205a6c7d69b1b7c48f1d9329764ca9e89b35a6c6969b18764ca169b247034fd69b286e6b69a80b9662a358932f624cb9780d75a6c4d69b165a6c5169b125a6c4569b0f56024d4862b4c1d9d21340424d85207703e004518004421e5cf8010)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (34, 0x367684d9da20a7630d9da00a761c29d88265b1c996c8165a5829d8a0a761a796931a764869d962a05b4996c6265b145969b165a807811a1a764469d931a765429d81165a6859699165a745969f10355429d7c0a75fa600bc0a75d41800c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (47, 0x29d840a760029d821a763469d8fc65adc59695165a605969c0a75e029d740a75db2933cc2798718ae9c2797869d891a762c69d85be5a4af96941a760c69d7fbe5a4469d8e1a7642e8ebc1a7650a816c165a5c5969eb6029869d791a75ec69d7d1a75eac9a7d1a75dc69d732a05aeb9206a84cde89e63a2798a91b2ca2798289e5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (30, 0xa757869d68c65bb059676e4491f81972c62c2b798dc1a759469d61be59bc69d5c2a05ab680781a756069d59d64ac3412b22a05a289e58a2795e91b2ba2795a89e550a759029d621a75a4596770a756b30005)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 0, 0, 0, 0, 4, 2, 0, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1722
