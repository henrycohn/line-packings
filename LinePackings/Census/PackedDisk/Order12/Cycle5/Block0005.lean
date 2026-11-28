module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0005

private def images : List Nat := [
  0xbca8d341634b88001844941d54adb7008c4429969c5f420154309106de6e0094c300904d5f20008a309127b6b00100e5326919e340314271216aa4f38008e11a575b6880184483ad34adb571010532a919e760094441a16ab5f201882742576ad352300e55a6919e342300a75a9138d330008e11a155b6482018e11a155de48008c4b41127b57500904b40ce9adb5001c481848935750104c819d34aeb600044819d34adb510106a288c9c5f7611c09d95489c69008c822a977c66c00888342576aeae00888342d56ae6e00886442d55b5f251014309106de6e30044441d6aadb23004443a979adb00184c411527deb0100c474112bb5755100c309127deb01008662912bbe349a6a35de2c200ce0100a309106d66e100c463a16aad331008662a56abd3161140a59d348cf11008652216ab5f215948200d06d66e0288c408d0addf27008665a1558d330184c411548bef21180822a977c66c11810222576be8a3004e442d5595b21100a322577b6b0500826525779d3103a0491848a357751016309127b6b00100a309127b6b08008663a5758d35100ca82257795b522ac0a31d348cf1500827329789d3395e146a0403396500946611d69a6340008262a5579d31100c87425769575008c4732978a5731200434a977b57020154408ce9ddb001048332978cd6e025636d66e200d000806229147c66c0008a408ce9d5b030048511969c5f401142a31d69a4f1100ce61154bc5331008a619d6acd310080622a557c52c03080551d348cf100046411548bdb240a543008c8dd6e4d5636de6e200d050804322978bdb265880551d348cf19d5235de2c200ce7308055a1548cf30104642a978bdb2010c2839969a575acd235de2c200ce01046429969c5f400004309127b5700104a419d69d5b000080531d348cf10188263a16aad3310146611d69a6340088652216ab5f20104c42a9789df22028a408ce9ddb01200a34a97795b00104a332978a66e01182b38d0aad333008e50912bb6343004e511969a634011c2b315489d33100c861152bbe3410088619d69ae3401140a31d348cf100046511948a5f200144408d0ab5f20400623a5558d2c509163008e9d5b05090c30090addf223a00ab15699c695080c32297895f201844441d6aadb2201cc309148dd720184443a979adb02018a309127deb001a04409569bdb40088662912bbe34010cc409548bef2008c474112bb57500904940ceaadb7201cc8184895d7523140a59d348cf12014c408d0addf2231c09d95489c69011c09b15489c690104c419d69aeb000044419d49adb00104682152bbdb5000809299148cef0104871994bc573,
  0x1c62004a9452c000695cdc401a0d000714cd84019cb50994200d0bcd2e50988200d0bd66e2024a408ceb55b040952200cebd62c010ce129959c6c84d4735ddc401a0d9dc695d5c401a0d30202711969a575010cc12ad38be881020641154bbdb204ce98d1840094f00a04719969a5754d8735d5c401a0d9d8714d584019cb50284408d0bb5f250282611d69a4f19dc714d584019cb03844342d54adb20098a200d0acd2e00948200ceace2c00244408ceaadb003ac48184893575b4c714d584019cb919101008cbd5eaaa4735ddc401a0d201ca30912bb6b0acce98d9840094f0090a3008e9d5b0201cc30912bd5702018a30910bd66ebcc714d584019cb01a0440954bbdb20114063a1548cf3001c430912ab57000a083008ca4d6e019101008cacdea2014e11a15bb6489d4714dd84019cb950d70090d7c5440004a711913a6746004a811d33a6b60098a200d27d53000142611d49a4f101882b3a156ad3340a92200ce5de2c00886922155b5f700886629147c6760104e532d349e342018271a16aad3371200ab15699c6950988200d27deb02018e408d25de3450ac8200d06d66e10106511969c5f40104c33ad34aeb0bc9f46a040341652018650912bbe34bca8f121a55c0c01008a819127b6b600046611d35a6340100a7329138d33008c4822577b5750008271a156ad3330090509146be76100ca711948a6761008871a156ae76000c4409548bdb2100c8611547c67600904819d69adb5000c2711948a573ab2d3239235c0c0259c09b15489c69041c491848a3577]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x2133e00930c02076e01000b008746)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0xdbbe90c47270c472b0b199e0a999d094dc7084d93084dc307cf2f06cdc40583ca04c6bd03836b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x274af207b2ad07b2c30de403079db0079dbd24198f2664022598e124199b24198926691525934b2419972397a322402522402e078d5e21996f21997521996321996c06cd871cf5bd2064ee1fc7281fc60612cb4c06cdb71e45f61de4ef1c92391b12381905591c92091b13071a03c719036117040718833617040611114a06cd780f0d0816dfe615e2930f0d5814dd621372450f1d9e12d3e10f1da40e53ea1139a30f1c8510c5eb0f1ca80e6980)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x2b3d3e07bd3f4096f22b30ec2b1d6a2e16f1413753408b11078d523f9af0336ef92f39a0336cc12f39a13e052d3601433d84593c808e3b45e23a507c3992b13812ad37840036014235008d325f9f2f39a2325f9c2f39a42b0d5134b76b336faf325f98311aec30376b2f39a32e0b0f2dccc62c3a84094dc12b4e4f2a000229c6fa28002a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x4ec6ab565f90558d4650bc065463b152d3dd530aac518df850bc0750bc044ec6e152d39c518df750bc054f505c4ec6fa47d4d14a698147d4e94d5d67430f5749538f4c4f464b02e14b03d44a698042878249538b484e1447d4bc46f59145538b44836b430e1c428da2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x630b12629a0062a90662bc1160061a6192556005f5581ca15f27f45e31e6581c7c5da7065e4e93581cab581c895dcaa95c2fad582fac5b007a5b008f5a0b0f59c5eb581ca8581c85578782)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x67bc1a67bc02661a7965196d649996)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x693c1a68cd940c50400a9a79094dc5084ee106cdc50583cb0c63eb1a03d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (13, 0x693c020c4a700c4a7f6e19966d996d094dc407cd93084f2f07cdc306cdc76c03ca6bcb136a83ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x11114b06cd8606cd7e16db8516df940f0d0b755d6115e2900f0d5982f7b677dd6314dd6514dd6381cd2d805d6377dd657f77a3755d637f77b60f32467edadb7d72090f1d9f0f32520f1da50e55410e53eb724dbf71ce9c7c17a57b85517a033e724dc571cee17903cb6fcdc51139a478724577dd620f2fac76caa9084e930f1c8934afad0f1cab755d670e698174d4e9724dc1734e4f724dc70f4d9371cf2f7083ca6fcdc40f4dc3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x6cd928f75d42064e114dd678e54e989e9817ece4f06cdc188e91b1de4ec85a76c8727448c83d28d048d8c83d48b1486872d42870f1f1a03ce8384d48a03ad06cd8f85f63b2064e689d54189d3eb084e9c06cdbf88e4051de4f1859971873bf186057085991284a7441a03d283848d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (43, 0x95b9a49d4aa907afac9c2fad71ce93079c89079cab9319129b9486735adb07b24607b2529af209079d9f079da59964f126640593197190e3eb9964ec26691b93276c984b132397a5724d8697dd61945b85724d7e96629095914b945f94078d0b078d59724d8f92e4e693763b724d9490d040724d9292e4e191f5d490ca7090ca7f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 8 94 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0xa0f245805d62a1849ca0f2439f055118833e9e049c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xa2b8e868cd950c50aa0a9a78094dc6084ced06cdc60583cc0c646e1a03c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xbb304fbb3050c85333c759a9c75ac5bb3051c50f87c689c0c68919c50f5cc45cfd078c5ac36fd3b8369ac04e0ec04e3ab83044b83043c2689c97e677b8369bc1e418b8369dc04de8934b0ebf09b990ca1b06cd90aeef902064e5b34d2e89d50e89d3e4084cc806cdc088e4041de4f0859970873befbe850d85990f84cab384a7431a03c283848cbd8b24bc6eccbb36a2b7dc8dbabdb3bb36a4babd5fb96521b8369eb7dc8ab604c8b5023e9e049bb48103ac0ee506cd80ab08d8ab091e16d55d15e144ab0aeaab0af8b34d2fb236a314dd64aeed01af3db5b173ceb0704caf31edab16b8aeeffdab16c9a953b5ad8412a700aca4ce33a33a31ac2d15ab1432084cbeab1492a963b0aa369ca968c8a80465a70298a6823aa504e2a4ce2fa33a32),
      (15, 0x735ad3c52daac52d6ec36cc3079b3a079b3f99644526640893199390e3bb99644026691d9327cd984b12c69489)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x92ccc292ccbccb8034ca003ac90027c90028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0005
