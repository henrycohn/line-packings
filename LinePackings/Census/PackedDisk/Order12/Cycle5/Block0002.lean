module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0002

private def images : List Nat := [
  0x110233ad35c68c856574080672cad0388c12291bae4650880952ef3b6086188075a691aeb0028c223ad34c68c0098433ad35d6080300471a1558d3312804442d569df234002732d34957500880532913be480088054aaf3b60850acc01a4faa60420154119d3bb6082018a11a15bbe48ac2574080672cad0088a419d69b6b00004622a557a62c008045225579e2c0008a119d3ab608008044429369dea2018e12291bae4650ac8011d3ab6062014c1224fbd60612004942d569dea0104654ad57a62c0180283a93595a80008c1224faae06010485329789df20104662a978a66e0004a01a0d9a5c4002134080672cad33040b3a6b2a63410144322156cece008c043a6b2b6b01010433ad35c68c0184063a6b2a63400944332914cece0088042a4f3b6b05088044aef3b6b00384622a978a66c2284064aef3a63412004542d569df233840642ab2a6760104662a577a6341208082a4f3b6b6010c2532914bef212240819cb2b6f401142619d34c6f43008e1224dbc68a2004a332299d6ce011825224f3c6f461016552277c9022004c33a695d6d011810449a57de8a028941220dbcdc630808849a55d6ce1180e855656de48008c822a8f8cecc300828224d5d6ce10086442ad7de4a100c4532917de480118a1224fbd60600900819cb2b6b20094041a0d2beb2000c412a4f6d6080100e532678d1020100c552277c902000861224d7c68a30044732695d6d0100c442a4f6d6d090900819cb2b6f400082619cb4c6b201810121a57ce8a00044332295ce8e60086742ab1a6760308e11a4bbc688008ca232914cece6101674d235d606019c222a914cecc01182322155cece1524801191badc600904332915cece000825224f3c68c0100c74d235d60630810755654cecc0184e232698de8a500829220d3bef41100a449e76d6d085e55434ab71802000825220d3beb20104663a698de8a01048549e78de8c1008a442ad9d9c60008a1220dacdc650acc01209abe4600804532277d6482014c11a15bbe480004a011c99b60601046532297d6d212004929e76d6d001802821a55ce8e0008c11a0babe4800046232297d64aac257434ab7180200804429e76ce9000213434ab71802018828224d5d6ce2300ab52271a66e2018a1224fbd6060088683aab6de48201541220dbcdc62018e342abbc90212ac801a0dacdc40114c11a15bbe4800906232917de4a01186122577c68a6100eb4d233c68a1214091a0d2bef471010655233ceca01844732695d6d0019c412a916de480008a1224f6d6060100e64d233c68a008c4532917de481008884aed5d5c60118e11a4bbc688040c0711891aeb2,
  0x9c4342ab6de482018e55a678d102202cc552277c902338408224d2aeb633040742ab2a6760098433a695d6d0010c26522b4bef23384044aed2aeb012080532913bef201102942ed3be8a01102542ad3bef20128a1220dbcdc6408c083aab2b6f2011cc342abbc902858d20094faa5842014295de74c68cb300471a1558d3310184552277de48ac9b782c6971006710c0b42ab1a66cb018474d235d60612154011d3bb60681ad201189abd42010c0742ab1a66c0188e12a91bb6480018474d235d606610c0b3a6b1a63430102849a55d6ce010ce1224dbc68a408c075a6b2b6b0009c6232698de8a30102855a55cece0104a342edaa66e10144449e76d6d0228029329149df741840742ad2ae763200283ad3595b500880549e93b6b0012ca1224f6d60661880b52291ae6e0508a119d3bb60804848232d589dea01880652291ae6e7300481a5758d35202ca652271a66e01942232914cece71880b32691aeb081880732a91aef27188065a691aeb0128c0442ad2bef201880732691aeb02028a1220dbcdc6201cc342abbc902008c8232d38be8a0288c11a15bbe48800c275aab4cd84801c434aeb6d10202563ab606011d30180283aa9595b2a2880b49e71a62c008ce22a91bb64803080a2a271a66e011cc11a4bbc688b3080a2a271a66eaa563bb606011d3acd23badc6011910284823ad599e2c010c2742ab4cecc010c275a6b4c68cbb563abe4601209bce27abd420118903563abe4601209000482329389dea0104863ad599e2a01046552ef8a66c00948011d3ab606001639b606011c955080b49e71a62c201cc11a4bbc68801142732674d6d001142652274cece2004a342edaa66e101443224f6d6d000888332d19aeae0004622a8f8a66c02880a49e71a62c6a563bbe4601215ba563ab606011d3010c263a6b4c6f463880b2a671a6b00380481a4d58d351280444aed79e340104654aed7a6340088a33a69ab6f053080b52271a66e01048532d389df40104662a8f8a6760008062a271a66e00080549e71a62c120c083aab2b6f2120c075a6b2b6b01208092a8f3b6f00110254aef3c68c1208054aef3b6b071840b42ab2a66c0118a11a15bbe481291401a0dbcdc410106552ef8cd84010cc12215bbe4a0098622a917de481014444aef6d606708c085aab2b6484184084aed2aeae130045225779e34756d381802434ab0388c30912baeb0018408224d2aeae008c0442ad2be4a3200283ad5595b20088a33ad3ab60801840742ab2a66c001441224f6d60601840442ad2ae6e008c083aab2b648008c07526b2b60812254019cbbc5846580471a1558d33009c6232d34c68a,
  0x806511938be881280441a4d7c6f41200491a0b6bef4010465228f8cecc0000411a0b6be485080441a4d7c6f44d563bb606011d39d523badc60119140a54019cbbc58465880a2a271a66e3004822a8f8cecc100ce232698de8a2004a3220dacece000462224d7c68a01048619cb9c6f4010465224d7c6f40088a332299d6ce00806511898beb21280441a156bef20184822a577c68c0280411a156be4812006511948bef25580411a156be4803046222577c68a50880a32d13be480308a1224fbd60614006411547b6f2010c263ad34c68a01046522577c68c00004119d35b60800046222156be4a01046522156bef2200c2532914bef20104833a6b8de8c01046442ad7de4a2004833a6b8de8c0104643ad36d60a0080622a4f6d608010c2652f14be4a12006232917de4a0104643a6b6d6d00110285aad3be4a1280433ad36d60851040442ad3bef2008c0652292ae6e50880652293bef212004332915cece]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g80 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g81 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x512d3024655a1232c309e6e184f364c249e5e11999e080bd183f371c149af00e5fe606c684029361c18eb7a0bc7270526db829371013804a085d6203e5790191ca00a066c0403ca019df48086674032294008407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g82 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g83 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x2421c6100b771213f60906658202ee423996d072ff283633b444eb8c21011c00c8a388384103e09341e9d990f46a98483570243b761d80300e092a86c6bc03408001981420c006785dd6282c026215003f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g84 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g85 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x5124ca344a7014493a8d129fc672288294ae7195df38c72984618d702f46ae1748af0b7d6ec59065a2b83a91449568a49e74541bee293c0514492b09c65b04ceb1e2580d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g86 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x14264549e321c4ec60016c9011364958994fde4ccb132653d592d29b4954fda4a999724ecc792060ac754f52473c022346f20e26be87292984593582234aa03675b018261643c94921348b90476b48102763f849c1f01b18f4114878074e3b83701d4b788a45b887240fc390da21c4d7c8dc04c46d080c3580d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g87 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g88 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g89 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g90 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g91 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g92 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xadeba25598df2a06fd14e4940a431be511250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g93 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0xbe0c32511227290986161d6a4bc8cf65d80cb2e036396c012cb02d4e5816892d44571640364b02d0a57bc00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g94 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0xab31bc53924f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g95 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0xc54fd8719dbb394bb91cd8410e321c6728b7738c6ae1c3d628dfeb8c6e80cf36c24d1b20470d702626a114734eff29a033b4d01aa6681d9933cd7819a4954cb0800640142318cb698a6658c2006060803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g96 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g97 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x10422bc814a6140235c1fdd6ecfdeb1e57cae72bd3ce9f049d4f824ca7c12563e88a21f04ab4f794fe7bca703d1df39e71ab8f0075277996c3b46fb95ef014ea065a7400d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g98 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x13928b09c99122f82faa6e482534293899a7444c0983a55673d1e8d689709bd4b469e2557c8129a99893f5c149054ba274ff8fdeb188f4648484b71a425b85212dc491505748a83e2424ac51e8bc469dd3f477270a35d751189b248b03b4430167a180f4915091a77996344e9ce15ef011118dc287008d4301e3a140d8509027a8380cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g99 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g100 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x9fa7f438ce50aca2c4961bf38b1b9a2586fcfabf415d5fa0b8afd0505725a72a374fd5aa9a2ab83b45644932ae091155011eaa807a554048286354d51bfcaa18ced5348a3aa78a4d431ab0a8dfe64626bc28634214d2294a7494c5348a22941149431aa0a4c02850c6aea8e49a14597cea18d3e500ccea7e66793d00049d8001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g101 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0x71b24c38ced19ca5dcd75c20a7190d63945bc1c6355d75c208b9721455c09eae211b8d90236b7013b3508a41a77e4cd019dc680d54340ecd2d8dd4d6b3400b4852d3200a1a8069e5670062b38030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g102 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g103 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x1a0c7d8d09d38b5a9065ae5a62ca2bad6511ba100aeb594588b305e91979b7ecbcdb75fece6aff6bc9042088968d015fecf2aff67a57fb39eca46b4642cc8326f4a990b31ea8db8463eeb0aa36e15189b0cc6845c43019daf50095118d56c5845950c86b3122de17d2088c489d450c871b122ddd86137ac280ae554047286355d2ab3caa18d0160c8a4aff7c9d81188aa691495fef9429a450d7d22faa18d5c5fef9028634f17d22bca18d54546fc9a8633b94d2290a9e29050c6acaa37e51189afca18d0b5348a5af166554d228ca5045150c6a92f500b9431abcb5bc11546fc8286351978a252bb4949)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g104 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g105 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g106 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x1047508814a606a2d4334f3d19a5a71ed3cf456969c6b471801a1a7d4cfc6053de3959ef1c9d9d77ce814a6d66c1b81de6660ed1bf257bc03)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g107 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x10422fa814a626a2d4133bdbb930eb7657caeb2bd3d0b63178daf2f12d619153e88a31f4e684f7a0808c4d94675df620529b8f007587799753b46fc15ef01d9b0808d58363)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g108 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x1b27d30d0d54167e3943471805a1a7d6cfc606)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g109 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x1d5b3d2f417887966c7bcfd8edd5d982f2cd87717adebc7c851e1eb8cef49c97732733b993b92ab3d2c191434aaf943b5de71d8ede6e14ae844ea66363d704af95d057a79e75e4e4b5e5e20ef321ceadf283e88a1babbbe4fa7340e9721447727323dd8ed189b1e7803a67402b81de65bd13a7ba57bc0673b1d8a141565cd074ce683a74ab660b06e6812addf2e454cc72bae0b849e79c2780ce453dd71f1d8b6f4fddc5eb0ae13c017029c737d2cc1bc321cde196f6f0cc6375d7191dc9dcdc75bd4626c39e00e9cbb0ab277998c6de9c715ef005459660da0552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g110 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g111 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x2725b11f895d68149ee7ff278a7265c59dc80a5f061a7d85563ff93bd372472f845f67e25742052799fa94c4fe5a827d854bbf52985f08d709c9af74dc985a724d61f895cefaa7ab7d4cc7a9c63859dc8045f061b7d8547bea6635f223fef845f54d093bbdcefc5302470f692774c09013d64809eb2470981200)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g112 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g113 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g114 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x8386ca26e81b176267d0685bd82c98641319ee07eb528500cb804363c0a012e028d0301467b4dc6ca2ec1dba010e82f905a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g115 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x8643b74344c3219267c9d800b8583a342a1681300e829806c782c3a3424012e100b7a980667)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g116 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g117 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g118 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x4e5048c4c521934124cf72d427b878fbda249a39a0a11953f78dfac2a4541411604891a83ce45426a21209122c969cfc3c018ca9c74592cc2319e8aced38d8bc547c592f9e2a1a7c9c8de57e1e01c5037e4ea075b1309123a811ac4a2b14d01aa112968788c000c3e18cca40e8cf586c77ac3a0c42012ca20b9efc3c002c802f1482f161f0c6b0e0634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g119 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x95d8764af393c201622683d3f080b7932f37065bbf38bfecc197022c884023a5bbf3ea6b9a25ff77ca9ae6817d75092cb753535cd24aef4f94d7342c6852d6140a1af1331a571aa2680d5295ceb54aa000a3f161f29df989477d7c9eddae4c6ed7259aec57e83e493178a4625632246fa90c046c806bc14d73471f96f18f4956c7410018502849e802a)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0002
