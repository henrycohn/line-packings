module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0215

private def images : List Nat := [
  0x32040742c55ce8c020462298f8d27611006441cd5cef41288044a076d6ce01002331c95ceb011006722cd5ce34100ce822ad2ae763080463a8b4c6f231002732c95ceb0138c0442456de8a1180443a0b6d6f2011cc340579228a75ab382cc81008c55848018959ba2c708c0b32055d648101845510fbca060188c12917ac26e12154010d76c1f20184042a056d66eb527172cc81008c408c083a456de8a009c623151bd24830102849cbad9840104a321d59da2c71840822c55d66c1014444a0dad9c601840722855ce2c008c043a056d64a008c0732055d6480120e3484da22ca71880b32035d64812156010d56c1f212006512917ddb250880a32477de0801942231c99dab0b46b372cc81008c5088063a878de4881880732435de8800880532477d60820154120d79ba2c201cc340579228a00806511117d1b20008a120d59ba2c1280441a8f8de6caa563bb66023a27acd23bae20231e71200491a8d7de2a02563ab66023a27010c2741899da8a01046521919daae000041190d7ca2a5080441a8f8de6c4d563bb66023a279d523bae20231e740a54018978b1ea65880a29c34ce0601142651c99da0630048229919daae100ce23151bd2482004a321d59da2c000462214f8d26c0104861a938ddea63880b2a034d646010465228f8de6c0088a331d3ada0800806512517d5a803080a29c34ce0600080629c34ce061280441a4d7de34018482298f8d27610144448cdac2ce01840821c55d66c028041190d7ca34008c0441457ca8c008c0839056ca8a12006512517ddb5558041190d7ca34030462214f8d27650880a31077caf00308a120d7ac26e140064124f6dd75010c2639498d2f200880531077cab02014c120d7ac26e010465218f8d276000041190b6c1f2000462214d7ca34010c2532497deb00088042a076d66e1208082ac76d66e010465224d7de34200c2532497deb00104833991bd24a010464414fbca8c00080549834c5c62004833991bd24a010464394dac2f2008062290dac26e010c2651497cad0120062314fbcab00104643a0dada4a01102859477ca8c128043390dac2f251040442477de8c01840441c55ce8c008c0651c55ce0850880652477de08010c2759898d24a12004331cb9dab0009c43410dbca8a6580471a6b1a6342018e55851a2246202cc5504f92206120c075a056d64a120c083a456de8a33840822c55d66c010c263a898de4a128c0442457de8c33040b3a854c64a33040742c54ce8a0098433a0bada48010c2652497de0a3384044a055d6cc1208092a076deae12080532477deb001102941477d2cc01102542477de8c1208054a076d6ce,
  0x119650a8f3c5333008c121577ca34b2880651c34ce0620048331d35d6f0408043398b8d2f2200ce129176cab051002650c99bad01008a339934c6f4110065310fbcab0118048390dbca8a5008c119177ca3430804821cbada6c1100642a0dada6e308047228b9de2c110065324fada08118047320bada4831002629c99dab0008cc221577ca34308047218b9da340008a119156c1f211006429cd9da3431002549898d2ce100cc22917ac26e30804441cb9da8c11804651cb9da08110065490dac2ce0598474ccbac1023100264a895c6ce130c075a055d648130c0b51c55ce083308075a035d64813080552477de0811006531117d2f202046550919b2ce110065510f6cad0118048590d7ca8a3100283a4b6de8860956018954c26e3100275a0b6d648bb563abd202426771002858cb6ca8800912231513bef4118044494f8d2cc7008c81aab1a67630804849cb4d6cc018041214f8d26c03563abd20242670094c018954c26e01002750cb6c248a2880b49834c5c602880a49834c5c61100642a4f6deb002046229919daae1100644a0d5d6ce11006532917de48110065524f6de0862880b51c34ce06008ce612d14cd7530804742cb4ce8c02880651c34ce0600804341cb4ce8c1180483a4b6de881180475a0b6d6486008e50ad13cd35708043220d5d6763284044a056d6ce138c0859056ca8a32040849c55d6cc31002651c95ced0b008c50a8f3c53360804341cb4cef413080551077cad01100642a0f6d6760308a119177ca34118045218f8d27601848231517d2f2100d042a4f2b6b6008ce229914ceb601154119176c1f292040850c55bacc310028390b6caf40288c120d7ac26e308047418b4cef43004883a4b2b6f4010061290f6cab0118044414d7caf40008c50a8f3c533018041214d7ca34008043398b4c6b20008e509913cd3502840448c56c28e000d01290f2b6b202040848c55ba8c01002648c95ba90]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (39, 0xd96c40c4aeb1149ee12e4f10d99710ae40509061a080aac12e4ef0e92390545f60c4ae81149e60f4a62105a82080a970f4a610546b80d9af70e930b0d93580c4ae707a7ab07998f0b18e10ae40209061b080a8f07998d0611ff0545f5041277033bf1001238029277001202019202019238001200)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x1c0d940ea06c14133e1b85bd1a930c19c67b18f5a91700cb1386c716804b15468115467b0e8d9414076e1387410605a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0x22876e23130c22933e21800b2007461f85a00007410006c71a87461e004b1d05bd000667)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0xda0912e1486040926032d42030f1f0289263bd0503453f73af5853950503802443783ce3684d4358244314b4e0c3c0134538e314b3033cf450ad38d328a8f314be7300d3e0d8de50c3c032f0df92d03ad2e09122d02352b8ac52c0d502b96872a80012586332607460186c701874129804b2805cf0c3c0027005e260bc5258635240634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x4eb0ec4ece4f580b112c3d3f5816f257cdc154df9c53ecc156045955008e54df9f41b9a253eef941b9a052ba8451b75341b9a44ebd3e41b9a150852d3d81434f4cc64e8d512c0d524e9d6a4d8002408b0f4cdf984befaf4ab76b49376b489aec47d07c46c5e24512b14446fa43808d421af041b9a34096f13f92ad3e04003d81423c802a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x5e46ab62dd675b54e95b54d15ae9813bd05c0c3c065f53dd61e3b133cf460ad38f328aac60df90300d460d8e1c0c3c072f0df83783d40d8f573782e15e46fa0c3c045f539c5e46e133ce145dd38b0ad38b5cf5915b54bc5ae9800b0da20c3c052f0df759036b0b0782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0xda0d80c27a112e4ec0da76c0ae91b0c279e0f4a60105a860dad6b0b207e0c279d0799890b134b0ae91503274402949c0193076ed9cf6bc6b46716e174cd9273f5d4725d3f7189bd6716e37064e13bd0575f54cc6f75c1328a976edf20300d3c38013d3783d26d048d3583b43782cf3bd07c6bc5e26712b15f53fe6cf58c6bc6486a3c0469539c6846e16716e26619636500cf3783c764836163808d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x77933e7f206c7e8d947d05bd7c08ae7c0ad67c0ac3790de678124d7b80d97585cf7a0634790de9781251779251768de9758634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (48, 0x9a2d6b98ca609eda869d64ec9c691b9a276c9719899c691599934b9ba79e9ba7a19ba79d9a20d899a07e98ca6d964b139719979627ab9627ef9627ed9549497e930b8b27a9949dad93e91792135888a07e91598f9096e28e1afa8f982b8e1af988c94c8de9548c1d6c8b16f1790de48abc02890370888da28783a78683638500d084845283049c82040681013b808131)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xbb4af2bcbd4cbb27a9a5b1f6a5b130a5b246a5b252b130eca5b2ada5b2c3a5b24cbaa7eca59d9a9eeccfa59d6eb9f209a59d9fa59da5b11d6ab7e403a59db0a59dbda59da3a59dbbb87386a59d9cb7e917a59dadaa5129a99af78abd4c949d9cb6f3869216c49220d89159909096e3b5efa58f982cb41afab3d995b26ccf8c1d6eb13d3e790de88abc1a8783ac920e1c8783a6b08404a1032d848451af8551820407ae046ead849aa5bd2a9096e1ac982cac96f6ac982ba5bd3fac96f2a2833ba2833ea28336ab811bab811caa4cc6a9ad6ba98f57a80912a32706949c7ca5b1e6921458922091a59d99a76954a59d6ca753e1a59d9ea59da4a31687a645f2a59dafa59dbca48de4a33be98783a9920de5a282cfa282e1a10235a08d519f8ac5),
      (2, 0xb26cd1bd5adb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x9a1af798ca629eda829d64f19c64059a197197198f9c64029998e19bcae89bcaeb9bcae798c9e6c3c9ee9727ab9a16c49a13587f130b98ca6176c6b89d64ef76c5f67f123997198d76c5f5c291ffc18a97c18aacc18a8fc0861ac0861b98ca6ebfe3eb97199b98c9eebfe9049727efbe46aebe46bd971999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xc89227c08619c70619c61227c58633c40633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (34, 0x9a19129a14587f1209c085f5d54aa9d52706d22906a5afac4aafadd4a7f4d21a00d3ce93a59c89a59caba59ca1d3b1e6a59c7ccc861ad23c11ca808fca807ad10782cc85f5d01255cf45eba59c85a59ca8ce8b0fcd94869a2091cc861bcb1268ca8090c905a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0xda9277d84601ddc9c9dcc5e3d61275dbbe98ac9788ac9789d61265ac97a4ac97a5ac97a3ac9773ac9772da949cd91202d84600d7990e8e1915d61256)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x8f8b12)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0215
