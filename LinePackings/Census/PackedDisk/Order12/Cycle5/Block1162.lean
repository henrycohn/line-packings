module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1162

private def images : List Nat := [
  0x302965c88d1a60e010c2941c86deab1200622a90732d301046451506cacf8248063aa255a67712a9bc00b6c8c20088c740c95de5423993b2811a20462399650214408d20104a41a0f6d257201954ba071aef27548c50216408d2654808392695d630104a419d46ca17231d5801579184874c806592255227101166d0cf2ae507548064d2255a27754805326245a27a3d0255a202326764c8055a22451e705ea99b8833c58a04ef56c0cb2bd020548c740cbbc90243e8dbc8455c0c024d8ab3809ac0c264c8a03ac811a151480622910732d40404642892a598ea3d0db48455c0c0a3d0a14ac401a0d202174d5cb19e6c01046459527d22c01046451506c9f6128043510e849b6201c99d9833c68a7248c042ca11a55201934d5c71aef00088c740d55de48101567d1112b64692aefaa0456c0c07248c042aa11a57a2aef920456c0c0101567a0d12b6920088a638d54de12802f56c8cb2bd020104645950951ec008d073093b51485008e65051b49064514c14ae401a0f040d2111d4429969510a142e4019cd0008e62851a49069a48c03aca11a155524fba0456c0c0ab80411a0c522574cc8c03aaa11a17bc48a03288119d30128c92851bbd06b454c1228401a4f4524dbc0455b8c044aedac0455b8c0a448a032c8119d3a3d0a14ae401a0db4c8c501d4408d001984b504e8c948009c4ac0cc5de48120c07424465aab120c075a046526b229ccb4009ac8c222a8cb38099c0c27540411a0c52257612d3ab8095c0c285c0620a4e6291474c0411acc5221542a8fbc8456c0c0009849d8ca4d5d03400223ac8532933480223a08532d5b448c02a8e3091264c8e02ad030914010c2839885d6d3128c08490475a8d33840442a454aed3384044a04552ed010c2759885ce91246cca280f920469b0807552685d631010f9d54589eecab00412ad2321f1bca067556023123201899d9c35d6067248065a625522764c807552685d639b00412ad03228f8a14265a6023aa710144acd0cb9e2fa214265a2023a6764c0412af03228f64c0412ad03228f4454265a6023aa705c8c848cb751022468ab30099b8c273004342ca12255546cfa20456c8c0808c0756e464d2b43c405566465cf1532d1a20457c8c09b00412a90321f7552ef920456c0c0b3804342aa121b34ba0495d60351a320191b51477c9022018ea2851b4906008d27309585948a3d0295da03416501216129923228e0184823a16532b20009062853751068b00412a8e32257a300433aca1221350880656c67267100a06ab892ba58a55a8f920456c0c0612b3bb8095c0c2922edac0455b8c06440412a8e3225700984ab8ca4de12,
  0x8a880a5de2449a7a808c341ca122570308ea2851b4906118049510e85daa138c09d604626eb8dc8a03268119d52028cbc52a93ce3202ceacd26835638380411a4c522979b08a03aa811a17408c0849a475aab8d88c02a8e309122268cb380b9c0c2a454c122e401a4f028c294088a5dcc408c0849a4756eb012ac4cecb19e2f81840449a4552ef8d88a03268119d510206addae9a56524d8eb2811a2046225ccb400bac8c2054d0111d2429960104642ad2a35f1858806392255267056d37a8512b506011934c6cb19df4ab88064d2255a27740806592255267a590a149e401a0d740806552255a67120062315283af501046459526d1f10184853093ad9d0bb646855602392325593501d6408d0502d37d0512b506b454265660239270104642ad26be910104644af05b6af201d54cd8b19e366588074d26855632018e4d6cb19e71201954cecb19e2f9a48c03aaa11a1701142a5a686be2712806232b283ae9b300430a909214fbc00411a4c5228fb4c8c7015581848232d3a28117a046231c9b400bac8c264c8a03aa811a170584a4188da4a0eb4d4c1222401a8f8540411aec5224f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (17, 0x1e40a08e2e008e2df0745ea0676dc05428a0468b80468df01e4bc01e4b9039b3c01e4b2022cd401e4b301e4c201e4c300b44a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0xf4bec0e67d00d114b0cf7b60bf2450add63090551)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x15783d1471e813f0881263a411535410781d0463bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 2, 0, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x1af3ce1998541853cf176f1a169e62)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 2, 0, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x28724b27f7f026f51025f0ac24e2f823d6862270a921f0a92061501f77b71e56a81df2421cf24b1b61b91b61b8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 6, 2, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x1853d9294be9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 2, 0, 2, 0, 2, 0, 1] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 2, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 6, 2, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 6, 2, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 6, 2, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 6, 2, 0, 2, 0, 2, 0, 1] 5 28 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 2, 0, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 6, 6, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 6, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 6, 6, 2, 0, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 6, 6, 2, 0, 2, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 6, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 2, 0, 2, 0, 2, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x422ccc422ccb476605046975461ace45673d44ef1d432b0d432e0f432b0c432e0e411ad14221e9411aea40b73240b6aa05428e04693e0469580468b70468de30ce4d2fdda62ded003f4e463e675330ce9830ce7e3caaea2fde1d3dedd73caaf02decda2b31393b9f9a39c73d3ad5ca3ad5cd39c73b39c73c30ce9a30ce802fde1b386ed12decd42b3134379b1a379b22379b20379b11379b16379b1430cf7130cf6f356367364bd130cf5835684a022cc7022cbd022cc5022cc6022cc3022cc42c272f31b99830cf2e30cf2c2fddde356366346cea2b372d00c21c2e21b02e21b22fdda72ded0633a1c933a1c832ace631b99a00bec730cede30cedf00b46a2e21b72fde472fde5f2fde1e00b4672e21b92decdc2c272d2b372f2b31502a1ea1),
      (13, 0x42220a432b4c432b4b4222074222064a64384a643649687804693204694e2b315547665f486e8f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x1577f01471f06074ed0463d344f1e81471e744ef200463be5fc31d5ea30c5df7c61577ef5c56863440213440205b6aae14720d5aea9759eeef0cf7245871cc021ac5021ac434661d34661c576380566ada55641d5474bc53b91852d48e52d48d52deee52deed0f4bee51b38e500ee54cb0504f53334eeecc4cb6a24ddc8d4cb04f4b04c8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x476683486e8c6a5d016a5d0069d38169d37f68e92d67367019984967367119984e67366f67366e66b45866b45b65399a411ae240b72e40b72f63de4e645e5f63c4d5623a2e61ba3716b433)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2fddd2737443226bdd745da4737442566b09566b082fde322fde562fde1179f28d23ec76226c03226c01785da1785dd1785e55785e0d2fdda15aeaa7226aa72fde552fde0d5aeaa2226aa2226a98776aee2fddb47674ab226ed571de5871de152fddd02fddcf7374c475f25f226e27226d6c745da02fdd9f7374c35ae54d566b02566ab9566ab82fde312fde302fde542fde0c5ae547226f5d226fb3226d825ae53e70e8a02fddb3726e0470e8a671de372fddce54728570e8376f40ea6f40f56ee96f2fde2f6ee9726c41566c41a16c41546c419f6bb75e6c41506c419b6c414e6c41996bb75c6bb1236c44916dc4d76bb2336bb1176c448c6dc4d66bb21953c40053c4016bb1216bb1186c44906c448a53c0ce53c0d16bb2316bb21c6bb202),
      (96, 0x226d7c8f6d988f6e698f6d9a8f6e6b8e67296c44986dc4d26c44976dc4d46bb20040c02184eaae40c02044f20d226a9783409173747b83408e737474226d7b5670b98c6d538d74a58c6df88b646b8aee018973d06ee3e586e54e88f3974765f58774f786e555856a7747661420740283418181f50483417881f4fb81f4f040b6d784ea5640b6d625eaa825eaa9833ab08341878271c681f508566ad630cf262fddbb8071c17f784f7d575f2fdd9b7e6a4b566ad430ced72fddf82fde437e6a4d7d56e77ca3c6566aeb30cf242fddba7aeaf07aeaef7d57612fdd9a7e6a7a7d6ad630ced52fddf72fde427e6a7c7d56eb7ca3c0745da37bf4fc2fde107bf4fd23ee8c2fdda278668b2fde0e7bf4a423eda77adc9b7adc987adc977adc9a71ddd6),
      (12, 0x91ea1e91ea5590a12284eaaf84eab15b70c77373e7226a995670dc73747c5670db737475)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (56, 0x5671a5834192a0ed032fdbe95671a95671a28b63e683419e83416881f4ff9ff1852fdbe12fdbdc30cbf44766898774fd6a5dc76a5dc647667b9e7217286fc09d6319286fbd286fbe9ce3e99ac4809bf1869ac47f99f2059877f28f6e5744f1f025ed8797b4d696f7de5b6aaf84f0c75b6ab175f3e75aea9959ee2a927203566ae97aefa6566ae495f368566ae7566ae295f36195f36753b8fc94667e9371692feb1192720424e2ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0xa8d7b44763e2ae4153a8dd74add67faccbf6653996411ade40b721abe2f2aaef59645d8040b720a96cf4a1ccc261ba31a8d740a8d747476469a76edba63d86a51db5a4beae833a788341458271c781f507653995411add40b71e294c07a35c0ba35bf940b71da2eb15a1ccc761ba30)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0xb21d5bb1e367a51e57a51e62b064b2af74f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 6, 2, 0, 2, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 2, 0, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 6, 2, 0, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0xb79d95b6697fb567cbb4ed01b3a449)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g46519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 9, 6, 2, 0, 2, 0, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1162
