module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0001

private def images : List Nat := [
  0x8008674aeb1a6ac0100c74d235d60600086742ab1a66c0308e11a4bbc68830810755654cecc0184e232698de8a02052229e78d6cc1100a449e76d6d010088542ad3bef20008663a6b1a63470086642ab1a67622ac063a6919e340094623ad34c68c0104665a698be8a01048551e78cecc9de27aa5840094f50914011d3bb6069d523bc584019cb5008c1224fbd6060008a1220dacdc67008c342abbc902a2880b322919df203563aa60401a4f4b563bd60401a4f010c2652f14ae6e20154119d3bb60863880b42a919e6a02563acdc401a0d03080a3a6919e2a03804855235b64665880a3a6919e2a01142742d549e6c73080b42a919e6a010c2732d34aeb02014263ad349e340008063a6919e2a01046552297b6f20104862a279d6ce53080b3a6919e344d563bcdc401a0d100ce2224dbc68a4dd63acdc401a0d1008a3220dacece01802849a55a6ae0008c11a0babe480094801a0dacdc40114263ad349e341008a342edaa66e1008833aab9c6cc00046232698be8a55080b322919df2bb563aa60401a4f040c2711934aeb650048232279d6ce00048229e78ce8c50804452277b6f262880b3a6919e3402880a322919df2010c2732914ae76acd23bc584019cb201cc30912baeb001046532698bef4001639a5c401a0d0104a33a69ab6f0000805322919df240a5401191badc62300ab52271a66e0088685aab6be48201541220dbcdc62018e342abbc90212ac801a0dacdc40114c11a15bbe4800906232d38be8a95df44080682cad01186122577c68a6100eb4d233c68a259c062a9138d330184483aa95b6f20008a1224f6d6060100e64d233c68a8008e34aeb6d1020184475a695b6b071010655233ceca00944342d56be480008e342ab6c902100c8552ef8cd841008884aed5d5c61008885aad5cdc60118e11a4bbc688ab2d37246b81804041c4309146aef20094c01209abe4603142242d549e6e0188284aed5a6ae008865228f8cecc0104e65a693c68a1014623ad34c68c10106232d38be8a20182342d55a66e2028a119d3bb6087120062ad338d355098801a4fbd6042014c11a15bbe480104c75a695d60620186122577c68a0118271a155a676300901228d7ceca100ca232914cece011c262a913a67610088342ad5cece000c412a917b648100c822a8f8cecc0090433ad35b6b00114063a6919e34000c2232914ae6e0098a01a4faa6040014411a156be480014223a9349e2c231c0b2a9138d3350916011d3ab6065090c01215bbe4623a0062ad338d35bca8d82c6971006008c4532d38be88201cc12291bae4623140b3a6919e342018a1224fbd60601a0412ad37b688,
  0x18828224d5d6ce20182322155cece1214091a0d2bef4008c4532917de48018827220d5cef410106232917de4a2018e11a4bbc688008c442a4f6d6d000904332915cece0100a652271a66e000c222a4f4c68c000823220d5ce8e040c0711891aeb230044732d35d6080184c22a4fbd6080100a1220dacdc60288c11a15bbe481180854aef8d1840184c22a917de481181044aed7d14450082a224f3c6cc008c462a914cece510161224f6d606000825224f3c68c100c884aed2aeae01046532917de48000041220d5cdc601882722155cecc301c222a914cecc0088643ad36d60a0104c552f13be480104a732d34d6060104a652f14cdc601142619d34c6f43008e122576c68a3004e232d34c68a011825224f3c6f4008c442a156cece1008833ad35c68c00082321d35c68c0114271a154cecc1298041a4f2c6f401844732d35d608019c412a916de4820142619d34c6f4201825224f3c6f4008c462a4f4c6f40104a332914cece00000119cb2b60801046652297de4a12004549e76d6d001142442ad3bef230044652295cece100c4442ad5cece50082442ad3bef201882442ad5cece010c254aef4c68c0088675a6b6d6080114233ad34c68c008c454aef6d60800904652f15cdc60008233a6b4c68c000035b606011c900000229e71a62c000001220d2adc63004e85aab2b64800082442ad3be4a008c454aef4c68c2014233ad34c68c200cc12a4fbd6083008e1224dbc68a22a80b322919df22004a332299d6ce200cc12a917de4801186742ab1a67661016552277c9020118254aef3a6342004c33a695d6d011810449a57de8a30808849a55d6ce1180e855656de480184e65a698d1441100e532678de88100c442a917b6f26100e55a678d102bada3aa60401a4f1008644aed7c68a0118a1224fbd6066285601209abe4600906511938bef43008284aed5a6ae100865228f8cecc0284c01209abe4602da3aa60401a4f100c484aed5a6ae10086552ef8a66c0100e532678d1020100c552277c9023004483aa95b6f23004475a695b6b0008c822a8f8cecca1140b322919df2100c48224f6aeb630082742ad5a676100865224d7c6f401140a322919df20008271a0d5a67401810121a57ce8a100c4742ad5a6761008654aed7a63461140b3a6919e3410086442ab6bef20004433a695b6b0028941220dbcdc60308e342abbc90260086b3a6b1a63460086742ab1a6767100c855235de466101674d235d60602ac411a156be4870086b42ab1a66c1524801191badc6100ca44aef2b6b0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g40 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x225adb19b24619b25221f209199d9f199da52064f11f64051e197117e3eb2064ec1f691b1e276c1d4b131c97a51bdd611a6290198d5918e4e617d04018e4e117ca7f09cd8f10f63b1664e615d54115d3eb024e9c09cdbf14e40513e4f1109971123bf11105701099120fa7440e03d20d848d0c05510b833e0a049c03114b09cd7e010d0b08df9407e290010d5906dd630577b6011d9f047209011da50053eb0339a4011c89024e93011cab006981)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g41 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g43 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x27914b26f7b6255d63248551237245)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g44 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x344d86395b85344d7e395f94388d0b344d8f37763b344d94344d9236f5d435ca70344dbf344dc5344dc1344dc709cd8608db852d5d612fdd6306dd6533cd2d0577a32fdd652d5d6332dadb00554131033e3003cb2fdd622ecaa92d5d672cd4e92b83ca2abc1a2abc02291a7928196d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g45 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0x3dce9c0132460132523dcee1224e4f012fac3eafad3dcf2f014d93014dc33c99963b17a53acdc53acdc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g47 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g48 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (45, 0x423c11422906421a005b1268590d524d0b115ab753590d50585f20470d3c10c6b45859cf5789bd565f90470d465546ab54045946008e53814352052d4e013d515050504be7470d3e4f09264e0244470d5c4d0b774710e34c61044bd98f4ac02e470d5e4ac02549813b484028470d5d46009045c94944115e434db7424b4c41003040cb4e3f0001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g49 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x5ed99519b1f6199d9a67c94c1c97a4651148668aeb198d54651147585f285f11435859e95f114664045c6300ae5150575f11444e03b46284510b833b628452585f270311495f1149610c455859e5010d01010d575f114b011da3605f9f0339a25f114a011ca15ed12944117d434dbf19ce9c4100315d505c5c0002)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g50 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g51 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x3e90444d09d43b0b780110d601324c7227f472199e3b1773719a794d0b1271999d565f93470cee565b846a08dd388cee395f9370f214565fe5470ced565d3f6fd9e5470d01585af25859cd6e10446d3d2a565f946bcd7e470d0b565b856bcd866c011b605f9c565fe66bcd78470d082cd4d146007a470d546a0aeb279148470d53470d574d0b784710d64c61054bd990686290470d59255d6169046e686293470d5846008f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g53 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g54 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x7cb9a17a27a17b0df87a3c077b0df97a3c0379991578197578199875460675472877f5bb760363754605744f4573538d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0x7c91467a4aeb803bec803be784ca6285da8284ca6e84ca6085da8684ca6d82460183be9882460081917d81ba847f53eb7f55418076ee7d04047f53ea744f4673538f7e83ac7d0370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g56 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g57 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x89178988cd948647278745e386504086472b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g58 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9516f689182cab3d4cab3c1a97a70697bbe9aa8de8a90de495182ca86fa58c1d9a8c31f6a759959696c48c1d99969458a66ccf8c1d6ea66cd18c3130389d6e85eccf371af79be9548c1d6c372d6ba4d129a57386a31d9ca4ccc68c31e6a31c7c8c1da38c324ca2f3868c1d9ca13d4ca072098c1da58c1d9f9fdadb8c32528c324691011b9e846e0e033e9d05511104049c0d519bd3e18c1da48c1d9e370f570e02e10e033b9a04519903a69903ac0e02cf9903a9989d6a98b0ec9516f28c3d3f98bd3e7a16e17a16e396a0d8968e1c97968796a091968de595182b799afa8c1dbb9427ec9369178c1dad92a7a99364038c1dbd8c1db092caf28c32c38c32ad91011c90049a0e03368f84078a832d8e0ac58dc5f28c1dbc8c1daf8b89128a8235),
      (2, 0x8c3d2aacd990)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g59 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g60 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (24, 0xb31773b317a5b31789b545e3b317a4b31788af49c9743e98b4c6014f12774f149cb31772b317a3b29265b29275b16904b063ebaec6bdaf49eeaf4a6eaec6aeada7efad999bad9999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g61 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g62 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g63 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g64 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb9bc00b8805eb785cfb60ac3b61685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g65 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0xba7889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g66 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xbcf88bbbf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g67 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xc345c23dce13c2c5c2c1924f3acdc2c01689344dc2bf124dbe98deb60ad6b616a7bd005e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g68 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xc78ad6c788aec78ac3c6924daa8de6bd00d9c505cfc49689c496a7c008aeb880d97a3c00c49685)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g69 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0xc9124fc818de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g71 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g73 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g74 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xcc85bdcb9685cb8ac3caf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xdf45f2199daf199dbcdc198ddec5f5dd91ffdc1999dbc028198d5dda998cda9998d9198cd8c605d745f5d6998dd511ffd41200d30552d24028010d5dd1f243011dafd0c5f2011dbccf4605ce1998cd9999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g76 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0xed9268ec061beb0090e6cbe7ea8d3eb9bc01e6cb30e9d38ee80a8fe78df9b9bc03e6cb4ee5891280538de44f45e38235e383ade20de5e11687198d50e10ac5e00001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g78 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0xf645eb199c85199ca8f51209f4b9a3d9196315e98014e915d69989f3134bf29307f183c7f08361ef036bee8406ce196ccd9997)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g79 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0xfa53e1199d9e199da42064efdec5f6f51239f946bd1a6293198d5818e4ee17c72bd9196f15d3ea14e402d6998ff318e1f29238f08559f8c02e010d5ed1f245011db0f76403011dbdcf4606ce1975cd999b)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0001
