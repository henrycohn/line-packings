module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block2576

private def images : List Nat := [
  0x1208119cc5ced5121440198e8da92120803328e8de4a0110233a8c5ced03304022a4fada0894594b38cb408041380664ec98d14465804546877c902120c022a4f8de8c1020822a4f3b6b604592a38cb408040088033a8b4c64c85a545100c71848010c243ad35c68c3304022a917de488cd94b38cb4080461880122507de8a00880332914be4a1398601148952d1a45969b8cb408048cd96ab8cb408041200454a8f8d98685e545100c718481010454aef3b6b0008c02324a4c68e201c61220a6d6d3408c022a507de8c200c2442ca6ce8e009860114884a8f202ce3090c92a1570acc300909215498acc3008e82154b0a8c3008e821521228a200d69b991a30698da40229e7bbc0454a834c586b30698d240229e780a6e30094b29896cab78204a200ce33102011538bed48b2965101371848b8a2e30092a2989730699da8022a279b0698da80229e7009ea22250adda781a4810096a314f03c8a95ea33b60833102011517da926194400915bc24f93c04552c34c58654404652c34cdc65b8699da8023227b325451011718480518455a271a66ebb2545101171848048c2442ed2aeae04446652c55cdc88aad461012408ce03c0454a834c586011c6122126deab7c404552c34cd86030698d240229e7a30698de40229e794004552c34bd8613a8c3009682152a44697de40229a7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 4, 0, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 0, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 4, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 4, 0, 7, 7, 6, 4, 1] 8 223 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 7, 6, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 4, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 0, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 4, 0, 7, 7, 6, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 4, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 0, 7, 7, 6, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 7, 6, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (4, 0x30e580a170c0c3940085b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (1, 0x386b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 2, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0xb18661630942c613058c430b18985e2f94bc5ec178bdb2f17b45e30a0bc611178c262f18485e3110bc621178c430b186416308c2c612058bf10b17b2162f68d0e5699a41c232768422c5484577908acf21157c422394844488e8ef61d1dee4220047473710878a210ec25a2260b44499688922d0db8421b64b43b29687622d15a85a2b44b456819a40b21111e3a3c78b4447989f7f313efc1630c42c610858c220b188416312cbc5f2178bd70b17b05e2f64bc613978c212f184a5e308cb4560958bfd283dfe4c17382402e92160b1b3f02464f088458a108aee2115da422390844719088901f1d363e3a347471c8d9f7f1b3efc2e7dac64b0a8b9f6c142c2a1630c04c2e7081eff0f00ba181b742c5f8048053),
      (70, 0x8c9d9908b172115e2422b4c845601088e721112a42200c7472e10878c210ec87a1ca4f43a996889f2d112a5a2250b43701686da3d0d385a1d98b43b2168ad52d15a65a1d8cb4569168ac22d15805a2afcec3971d87293727646e4eccdc9de108b162115e0422b488455f9088e62111283e39807c72e1088021d1ca0421e2c843b196881d2d10065a2008ec3551d869c394838422b44844498f8ef7210ec45a2244b436c9687612d159e5a2af8dc9da108ad02111243e39b8b4400989f811d1d1a5a2240dc9e10f8e39)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 2, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (40, 0x400d607a1c8c1c34b108b182115e44223a0843c6838672070e000e1ca88458c908af32111d2421e381c34e908b132115d8422388843c4838670070dfe7e1cd4fc39b1f8734070e600e1cbcf43911e87213d0e407a1c98f43929e87523d0ea27a1d40f434c9e86983d0d2e7a1a6cf434d0386b1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 0, 7, 7, 6, 4, 1] 4 9 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (12, 0x480e7a8e30d11457b228af5450f228e30d5143c8228b1e4516388a2c751458da18757)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 1, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 6 47 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 2, 0, 0, 5, 0, 7, 7, 6, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (59, 0x1001cb60c33dc18708830e79061b12003a0400756830e77061b0e003a2bf072c7d0ce8fa1c058cacb3d121a793cfec65479d0df83c9e8276143ac65675acfbe33193e653d56ca7ab18ca92b29eaa7437feca7acdcc34f329eb5700da4de05bdb004e2c8757632b60d67df5a02c7b31570653d4eca7aa18cab4b000475f13f2ae7ddd74f51ab9f765b3d76b21a915cfbcaa06d45302dea01bfd403802807074f0e84981b053039ca58048)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block2576
