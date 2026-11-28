module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0130

private def images : List Nat := [
  0x110233acd9ae34856574080c339650388c122878dd7250880952e979db06188075a7148d75028c223acd9a6340098433ac99aeb00300471a12aac6912804442d3ab4ef34002732d49a4ab008805328989df20088054aa979db050acc01a457d53020154119c99ddb02018a11a09addf2ac2574080c339650088a419d1b4db50004622a4dabd31008045224dabcf10008a119c99d5b0008044428b9b4ef2018e122878dd7250ac8011c79d5b02014c122477deb012004942cbab4ef0104654acdabd310180283a899acad0008c122477d5700104853293bc4ef0104662a8fbc5330004a01a056cd2e002134080c3396533040b3a7559531101443220fab676008c043a71595b51010433acd9ae340184063a7559531009443328f8a6760088042a5179db55088044af179db50384622a8dbc5332284064af579d3112004542d3ab4ef33840642b7595330104662a55bbd311208082a5779db5010c2532938a5f712240819d5595b701142619d59a6373008e1224b6de342004a3322f4ceb6011825225579e3761016552233be482004c33a714aeb611810449ab2bef402894122076de6e30808849af2aeb61180e855692b6f2008c822a8d7c676300828224f6aeb610086442ab6bef2100c4532898bef20118a122477deb000900819d3595b50094041a13695f5000c412a497b6b00100e532633c6880100c552233be48000861224b6be3430044732714aeb6100c442a517b6b690900819d5595b700082619d35a63501810121ab2be74000443322f4ae7460086742b758d330308e11a495de34008ca2328f8a6766101674d271aeb0019c222a8d8a676011823220faae7615248011878dd6e009043328f8ae76000825224d79e340100c74d271aeb0308107556d2a6760184e2326b4c6f4500829221569df71100a449f13b6b6b469372ca76a040000825221369df50104663a6b4c6f401048549ed3c6f41008a442a76cece0008a122076d66e50acc012074d5f200804532293beb22014c11a09addf20004a011c74cdb001046532334beb612004929f13b6b601802821af2ae740008c11a095d5f2000462322b4beb29da9172ca76a04000804429f13b6740025172ca76a040018828224f6aeb62300ab522f38d332018a122477deb00088683aa95b6f220154122076de6e2018e342a35de4812ac801a056d66e0114c11a09addf2009062328b8bef2011861224bbbe346100eb4d2b19e341214091a15695f7710106552b19e7601844732714aeb6019c412a898b6f20008a122477b6b00100e64d2b19e34008c4532898bef21008884ae76aeae0118e11a495de34040c07119348d75,
  0x9c4342a95b6f22018e55a633c688202cc552233be4833840822576957533040742b7595330098433a714aeb6010c2652335a5f73384044af169575120805329389df701102942eb69df401102542b369df70128a122076de6e408c083ab3595b7011cc342a35de48858d2009457d52c2014295ded3a634b300471a12aac6910184552293bef2ac9b782c674b880710c0b42ad58d33b018474d271aeb012154011c79ddb081ad2011834d5ea010c0742ad58d330188e12a898ddb20018474d271aeb0610c0b3a7558d3130102849af2aeb6010ce1224b6de34408c075a71595b5009c62326b4c6f430102855af2ae760104a342ef6d53310144449f13b6b622802932968a4ef41840742b7695733200283ad49acad00880549f149db5012ca122477b6b061880b522f48d730508a119c99ddb004848232cbac4ef018806522f48d737300481a54bac69202ca6522f38d33019422328f8a67671880b327148d7581880732b348d777188065a7148d75128c0442b3695f7018807327148d752028a122076de6e201cc342a35de48008c8232cb9c5f40288c11a09addf2800c275aa55a66c801c434ae35b68802563ab6123008e0180283ab34acada2880b49ed38d31008ce22a898ddb203080a2a2f38d33011cc11a495de34b3080a2a2f38d33aa563bb6123008eacd23badd03008c0284823acdaccf1010c2742ad5a676010c275a6d5a634bb563abe4830090bce27abd481008c03563abe4830090000482328b9c4ef0104863acbaccf101046552ed7c53300948011c79d5b0001639b6083008e55080b49ed38d31201cc11a495de3401142732713a6b6011426522f3a6762004a342ef6d53310144322517b6b600888332cf8cd750004622a8d7c53302880a49ed38d316a563bbe5430090ba563ab6123008e010c263a755a63763880b2a7138d350380481a546ac691280444af56bcf10104654af56bd310088a33a714d5b753080b522f38d3301048532d59c4ef0104662a977c5330008062a2f38d3300080549ed38d31120c083ab3595b7120c075a71595b51208092a9179db70110254aed79e341208054af179db571840b42ad595330118a11a09addf21291401a056de6e10106552e57c66c010cc1220baddf20098622a898bef21014444ae77b6b0708c085aa9595b24184084aef695751300452255bbcf1756d38180a121a50388c3091195d75018408224f69575008c0442ab695f23200283ad3aacad0088a33ac99d5b001840742ad5953300144122477b6b001840442af69573008c083aa9595b2008c075269595b012254019c55de2c6580471a12aac69009c6232cb9a634,
  0x806511899c5f41280441a556be371200491a155b5f7010465228d7c6760000411a095b5f25080441a556be374d563bb6123008e9d523badd03008c40a54019c55de2c65880a2a2f38d333004822a8d7c676100ce2326b4c6f42004a3220f6d676000462224b6be3401048619d55ce3701046522556be370088a3322f4ceb600806511934c5f51280441a13ab5f70184822a4dbbe340280411a09ab5f21200651193a45f75580411a09ab5f2030462224bbbe3450880a32c989df20308a122477deb01400641153a3db7010c263acb9a634010465224dbbe3400004119c99adb0000462220bab5f20104652213ab5f7200c2532938a5f70104833a6d5c6f401046442ab6bef22004833a6d5c6f40104643acb9b6b00080622a497b6b0010c2652eb8a5f2120062328b8bef20104643a715b6b60110285aab69df21280433ac99b6b051040442b369df7008c06522f49573508806523349df7120043328f8ae76]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5200 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x512d3024655a1232c309e6e184f364c249e5e11999e080bd183f371c149af00e5fe606c684029361c18eb7a0bc7270526db829371013804a085d6203e5790191ca00a066c0403ca019df48086674032294008407)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5201 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5202 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x2421c6100b771213f60906658202ee423996d072ff283633b444eb8c21011c00c8a388384103e09341e9d990f46a98483570243b761d80300e092a86c6bc03408001981420c006785fd6282c026215803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5203 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5204 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x5124ca344a7014493a8d129fc672288294ae7195df38c72984618d702f46ae1748af0b7d6ec59065a2b83a91449568a49e74541bee293c0514492b09c65b04deb1e2580d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5205 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x14264549e321c4ec60016c9011364958994fde4ccb132653d592d29b4954fda4a999724ecc792060ac754f52473c022346f20e26be87292984593582234aa03675b018261643c94921348b90476b48102763f849c1f01b18f4114878074e3b83701d4b788a45b887240fc390da21c4d7c8dc04c46d080c3580d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5206 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5207 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5208 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5209 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5210 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5211 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xadeba25598df2a06fd14e4940a431be511250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5212 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0xbe0c32511227290986161d6a4bc8cf65d80cb2e036396c012cb02d4e5816892d44571640364b02d0a57bc00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5213 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 5 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0xab31bc53924f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5214 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0xc54fd8719dbb394bb91cd8410e321c6728b7738c6ae1c3d628dfeb8c6e80cf36c24d1b20470d702626a114734eff29a033b4d01aa6681d9933cd7819a4954cb0800640142318cb698a6658c2006060803f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5215 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5216 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x10422bc814a6140235c1fdd6ecfdeb1e57cae72bd3ce9f049d4f824ca7c12563e88a21f04ab4f794fe7bca703d1df39e71ab8f0075277996c3b46fb95ef014ea065a7400d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5217 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (42, 0x13928b09c99122f82faa6e482534293899a7444c0983a55673d1e8d689709bd4b469e2557c8129a99893f5c149054ba274ff8fdeb188f4648484b71a425b85212dc491505748a83e2424ac51e8bc469dd3f477270a35d751189b248b03b4430167a180f4915091a77996344e9ce15ef011118dc287008d4301e3a140d8509027a8380cf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5218 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5219 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x9fa7f438ce50aca2c4961bf38b1b9a2586fcfabf415d5fa0b8afd0505725a72a374fd5aa9a2ab83b45644932ae091155011eaa807a554048286354d51bfcaa18ced5348a3aa78a4d431ab0a8dfe64626bc28634214d2294a7494c5348a22941149431aa0a4c02850c6aea8e49a14597cea18d3e500ccea7e66793d00049d8001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5220 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (25, 0x71b24c38ced19ca5dcd75c20a7190d63945bc1c6355d75c208b9721455c09eae211b8d90236b7013b3508a41a77e4cd019dc680d54340ecd2d8dd4d6b3400b4852d3200a1a8069e5670062b38030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5221 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5222 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (75, 0x1a0c7d8d09d38b5a9065ae5a62ca2bad6511ba100aeb594588b305e91979b7ecbcdb75fece6aff6bc9042088968d015fecf2aff67a57fb39eca46b4642cc8326f4a990b31ea8db8463eeb0aa36e15189b0cc6845c43019daf50095118d56c5845950c86b3122de17d2088c489d450c871b122ddd86137ac280ae554047286355d2ab3caa18d0160c8a4aff7c9d81188aa691495fef9429a450d7d22faa18d5c5fef9028634f17d22bca18d54546fc9a8633b94d2290a9e29050c6acaa37e51189afca18d0b5348a5af166554d228ca5045150c6a92f500b9431abcb5bc11546fc8286351978a252bb4949)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5223 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5224 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5225 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x1047508814a606a2d4334f3d19a5a71ed3cf456969c6b471801a1a7d4cfc6053de3959ef1c9d9d77ce814a6d66c1b81de6660ed1bf257bc03)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5226 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x10422fa814a626a2d4133bdbb930eb7657caeb2bd3d0b63178daf2f12d619153e88a31f4e684f7a0808c4d94675df620529b8f007587799753b46fc15ef01d9b0808d58363)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5227 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x1b27d30d0d54167e3943471805a1a7d6cfc606)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5228 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x1d5b3d2f417887966c7bcfd8edd5d982f2cd87717adebc7c851e1eb8cef49c97732733b993b92ab3d2c191434aaf943b5de71d8ede6e14ae844ea66363d704af95d057a79e75e4e4b5e5e20ef321ceadf283e88a1babbbe4fa7340e9721447727323dd8ed189b1e7803a67402b81de65bd13a7ba57bc0673b1d8a141565cd074ce683a74ab660b06e6812addf2e454cc72bae0b849e79c2780ce453dd71f1d8b6f4fddc5eb0ae13c017029c737d2cc1bc321cde196f6f0cc6375d7191dc9dcdc75bd4626c39e00e9cbb0ab277998c6de9c715ef005459660da0552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5229 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5230 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (39, 0x2725b11f895d68149ee7ff278a7265c59dc80a5f061a7d85563ff93bd372472f845f67e25742052799fa94c4fe5a827d854bbf52985f08d709c9af74dc985a724d61f895cefaa7ab7d4cc7a9c63859dc8045f061b7d8547bea6635f223fef845f54d093bbdcefc5302470f692774c09013d64809eb2470981200)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5231 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5232 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5233 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (16, 0x8386ca26e81b176267d0685bd82c98641319ee07eb528500cb804363c0a012e028d0301467b4dc6ca2ec1dba010e82f905a0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5234 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x8643b74344c3219267c9d800b8583a342a1681300e829806c782c3a3424012e100b7a980667)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5235 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5236 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5237 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x4e5048c4c521934124cf72d427b878fbda249a39a0a11953f78dfac2a4541411604891a83ce45426a21209122c969cfc3c018ca9c74592cc2319e8aced38d8bc547c592f9e2a1a7c9c8de57e1e01c5037e4ea075b1309123a811ac4a2b14d01aa112968788c000c3e18cca40e8cf586c77ac3a0c42012ca20b9efc3c002c802f1482f161f0c6b0e0634)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5238 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x95d8764af393c201622683d3f080b7932f37065bbf38bfecc197022c884023a5bbf3ea6b9a25ff77ca9ae6817d75092cb753535cd24aef4f94d7342c6852d6140a1af1331a571aa2680d5295ceb54aa000a3f161f29df989477d7c9eddae4c6ed7259aec57e83e493178a4625632246fa90c046c806bc14d73471f96f18f4956c7410018502849e802a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g5239 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 4, 5, 2, 0, 0, 1, 0, 1, 0, 0, 2, 2, 1, 1, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0130
