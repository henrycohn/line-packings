module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0113

private def images : List Nat := [
  0x128c408d672e701228a3009164ece012d0309156ae6e64d4271008342f520151b326f38d352028fb2a2d38d3358db24de143008e74c06ada02434ab41af20094fa458450acc30093726b0658029d14643cb1010d063ad2aac697a23312ac7ab080009d641a13aacad12a92200cd85d2e6d1f1122c79a88010215619d75953381af20090da3d44009d641a149acad750069da02434ab919cc10095546c804aed351eb2c50202ad3232b138d2e41a0e1009564eca011543090f936f03008e942ac48d77451f112ac79b0800091422acf89e6c100d0a224e595b795daf122878a880bc9af122878a880a49af122c78a880049af122878a880122540114fb45860091422ad279e2c332ce2005044a8a12a48200d0756cc1220e200d564eca008ce51190aa676052446184a43ad1552426100833ad113ac83009054a8c1224a30094646ce619d61009354688032847184a442d31224a8180c23ad541a540094fb458491a140090db3d4401a120090da3d44059847184a442b35328271008342d3a21f112ac79b080142487180a232d580af5019cb9a584802b711a4b695e8702d511a13595a89d8028d146434af702923091769570102d15119349df48d0069d9c2434ab12a3301189addc6019af122858ceca102b35118989df680a8a300966266e8d002bc946434af81acc1009353e8801ab00090d93d44102d44115179db2002923090f69570012f51220d9adc600ad52221369dea00293119d1595a81410a3009465a6e13a0830092552cc04c46611c885d75b8d704d5d23008c546826100833ad3156087180a232d3058d0611d2aac69b029122a6f38d2c12a50200d77552c756066100812ad304d847184a442f558eaeba60c200d233ab3011898d94212ad3011914d5c6b01d35119548cf1801567119499c699b14271008342f59b806ada02434ab33af00090d95144122f5019cb9c58413ab3019898d944322f20094fa4584aba066100812ad3122ca3009164eae6594271008342b343e3312ac7ab08002ad430911795b2b30029d14643cb1b314271008342b300a5722a8f89d2c33af02004d44a8a201d3b299548cf112250200cb75eac201ccb2a7548cf120193b2a3548cef65671011477d902ab271011477d902032847184a442f3039848184a44af5b3271011477d10263ab3011478d902702155119748cf3a35f1122c79a88003271011477d102001d35119548cf1341cc1009355a8833acc100915524833a120090da594412217019cbacd8401296119d19ada8342f20090da3d44322540094fb4584142f5019cb9a584a38069da02434ab01a1523a7758d2c00a1722a5579d2c,
  0x1214c3009674eb040a9201a0dbadc440a5701a0daadc450af4300916266e01a044094e64ef4342ce4080c22a9212a48200cd856ce61af41009153e48122ce200d36468a012cc408d372eb0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 2, 1, 1, 0, 0] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (88, 0x25950b24458321e930230b5a230b580348d00348ce22e30521e94621e94121e93f20b3db20b0141f67e41d57431ef2601d56341cf0c21b67e11ad25b19a5b219a5b119a5b31437c21437c31824261437c41732db1437ae1437af1437b4162c1e1437b01437b11437b51517ca1437b91437bd1035481035461035491035441336831035420dbee71207340dbee0110eef110ef20dbee90dbee60f45100e3f230dbedf10353d10354010353e0dbed50dbed20dbeeb0dbee20dbee50dbede0dbed70dbed30f450f0e3f100dbeda0c02f50b01dc0a1d250a1d2709159a0915a00a1d2a0a1d2c0915a408afc508afc7072056069ef005adfd03253004e82603252e02534801631f00c55f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (22, 0x2c61c5276dce2c61bd276feb2653612b693e292440276f6e29243e2aa69829243f276f67276f6f28eaca276dcf276dcc276dcd28eac9276fec26535e276fea26535f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x37cd3237ce9137b1e334b4fe34b4e437b1e233473137ce9237b1e5368ad5368ad4368af433504435642334b62134b5ff30b4b534b4ad33472d2ee4222d0e1f2d0e022d0e27328d972f2b51316b5130bf3530bf342f2b3930b4f72f2b852ee95b2d0afa2d0b222d0796)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x4a47954a47964d532b4ce52b48a26248a263110e88110eee4b8f294a47a24a47a149eabb49eaba48a26448a265110c503fe32d3fe32e3e28203fe32b3fe32c3e2de747e49b44459a4445993e281f4445a14445a046229a4622954622923fe33040a6003fe3313e2de845458945459440a5ff44459f43c7373fe2bf3e283824464f3fe2be42e12a414c1c40a5f73fe2c13e2e073d80e83c080a3b01cd3a0693398690388177)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x5e89ed0a1d2809159b0915a70a1d2d08afdd55a09605ae1b03252204e8db5dcb975c929a5c929d5b45c65b45f05a0a0d5746a95746e02ee3c72ee3c959515d57467c2ee3cc328d925805a15746bc5746825746f956874455c6bc2ee3d0368af637cbfb2ee8eb37aa70541bb8541bc050b7b7110c5452d36f53078052d3714b8f2c51efb250b9b450b9b250b9b64d54e84d54d04d54bb4f82a24e0771)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x230b7d0348c821e94421e94a672f0d66d5c51d570465e54c64d928629bed629bfa629bec629bf9629bfe629be0629beb629bf8629be3639b56629bc9619b7b619b83619b7a609de553072f609dea110ef1609de4619b89609ddd609ddc609de35f8152)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x65e5d02aca9b686d706b3806276fd7686d57686aa8686a8b6ae1d02b6958276f6b2aa69f276f6c686bf465e59765e568276fd8276fd469e001686e0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (93, 0x4ce58f629bd47c6fdd89e7b008afdb4ce5504ce5524d53394ce5414ce5435745922ee3f64ce52f619ba1619ba9609df3609df8609dfc6eae146eae176eae194d54dc8869ca87698f5746a82ee3ca2ee8e85746bb2ee3d12ee8ec86c7cb76d63b52d36d4ce5458560de843bd08353652ee3f4619b92619b91609e04609e03609e028213886ea84f6c46536c4f8d6c4f8b5c92935b45fb6c4f8a55c64a8108be8088287f86af7ea0292596187ea2da7d1ee824207f7c6f6879e05479e0437b90fe7a8cad79dfff78535c6e99c177e2c477e2a62f4c622ee95976d66475f0ca7457cf73f25d72d245715c5a1f67e31f67dc1337bf70c0dd1337bc70c0e86f08416ea82a6c53446eadfb51e7176dd1e82f4c4e2ee8e36c5343)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g4559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 3, 1, 0, 0, 2, 0, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0113
