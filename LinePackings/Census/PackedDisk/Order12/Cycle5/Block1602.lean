module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1602

private def images : List Nat := [
  0x8d1bd48b6b912121c401a17a315233ac810214611520118811953b3a151220a202567199490950302d4611c9132a6011135ba171224034155b388c92856a3226011c9532a023849bc0d29901563922342eb85da6950057a04a55a6023049ab8d089013b312233aab12aa6012134b1d789017a29e61224d7a056a2a260119392056a29e601191999c4009978215471a0400997921547009030ad45224d14aa0341574b88c69815942ea23923756e6848056a04a33282012177a91298054612f0429e7552e2448056c0ce80817922ac229e7b981383aaa23123619c400a9682152532c023849ac0d233a0201113b31548090e302d45119341a0a1025671194819c8102566115461a0400a969214f1220401955b399381813b3aaa2312312a8601111b31d39181583aea23123919c81029661151019c400995821525090c202d5819d3342c40098f92154552e0230499b8d0331c201217a291255a80230499b8d05090c20296819d312206011d79299433282011d792910142a033913b308a33ac4009958215213ac401911a31521224e3021451196]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64080 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 6, 4, 1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64081 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64082 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 7, 4, 0, 6, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (18, 0x2a665c9cb132d29b4aa7ed269fbc9a7ab20665c627ed1f29b4627ab192c4c627ef1618d0412510c37a4292510418d008de9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64083 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 7, 4, 0, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64084 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 6, 4, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64085 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 6, 4, 1, 0, 3, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64086 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 4, 0, 6, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64087 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 4, 0, 6, 4, 1, 0, 3, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64088 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (57, 0x212ca084b27212ca684b29612ca884b28dfd7be6cf46e057937f5e1dfd7947b3119ca6d3729b49d26d0729b3dca6d1729b392aca634c66c9cb12272bcd7dadc4cb5989a7ee269ea9b3d4a6859c1a167167208881989569e7546915624d2d8a07e1f29815a79e5f6a19664ec569e854691b4cb5ad3276c4c83604124b3b433929abf451bd50c8093b4340fc5df3b433cd375116173c4124d0c3798c80d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64089 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64090 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (2, 0x8e4d8629b30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64091 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (58, 0x56c6815b19e56c66d5b19f56c6955b1a3b36f9ecc3b9815e52cdb73c3abceadc51a72fe29aa59749b469cb40bfa2667b0314ab2a0d31a5a72f469aa2bb36efc4124cb94f5d29ac0451bd29cbb6b36d70fc5deb59d64d3752b36f9acc3b8815e1ecdb72ad6dceadc36a72fde9aa58749b3e9cb3fa12d027b0304ab294d319f9a6c4669b0f94dc504124a90a91129abe909d7e427b690a916427b790a91e42a46)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64092 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64093 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 4, 0, 6, 4, 1, 0, 3, 1] 6 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64094 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 4, 0, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64095 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 4, 0, 6, 4, 1, 0, 3, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (11, 0x2933a0a4cecaad11d016f42933ecc81b328d940a4ce710ac3c422bb10ad6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64096 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 4, 1, 0, 3, 1] 10 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64097 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 4, 1, 0, 3, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64098 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 3, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64099 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 6, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 6, 4, 1, 0, 3, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 4, 6, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 6, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 6, 4, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 4, 1, 0, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 6, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 6, 4, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 4, 1, 0, 3, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 22 [
      (1, 0x35864e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 4, 1, 0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 6, 4, 1, 0, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1602
