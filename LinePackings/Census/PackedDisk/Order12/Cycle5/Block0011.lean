module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0011

private def images : List Nat := [
  0x12a88200ceb4e2c12250200cca5dea9ac69ad9c401a0d100d0222576be8a1008a322577b6b09a471ad984019cb819d20090dbd14441a120094fbd18480916019cbacd849a471bd584019cb019d00090dac94402471acd84019cb02c69acdc401a0d00910019cbacd843005023ad55a66c100c822a577c68c6100e55a6919e3410088342576aeae0100c5522919df20004623a155a66c1009033ad55a66c12250200ccaddea1011222a8f3c6cc008ce511934c6f42019612a913be48038c2611548a67603882819126aeb6142483008cb556e1490a3008eaddb0859c09184869575101543224f2b6f041a540094f8d984848c0b388c48d7580a56019cb4d5840088e41a155b6f201a120090d7d1442280eb326919e3490a90019cb4dd8450054232d13a66e10112342ed2aeae000d023aab1a66c00894332d14ae6e010ce129959c6c84d4735ddc401a0d9dc714d584019cb010cc12ad38be8804ce98d1840094facce98d9840094f12900a308e99e37011c26291489e76201ca30912bb6b02018a30910bd66e019c440952bb6b00090a3008e9d5b00018430910aae6e2014e11a15bb6489d4714dd84019cb00142200ce9a62c100c4429948bef200888342576aeae00886441d55b6f201882a39106ae770104e532d349e342018271910aae7650988200d27deb050ac8200d06d66e2018e408d25de340104c33ad34aeb010106511948bef22018650912bbe340100a7329138d3300082719106ae7430090509146be76100ca711948a676008c4821527b6b600904719948ae76000c2611527a63412140a48d0695f771010532a919e7601844839934aeb6008c4429948bef201882741126aeb620154309106de6e040c09388c48d750008a309127b6b02300e55a6919e342300a75a9138d330100e5326919e342018e11a155de4830044439969aeb00184c411527deb00100a309106d66e0288c408d0addf21180822a577c68c0184c411548bef211810222576be8a3004e442d5595b2500826511279e36008c4731548a676100ca82257795b551016309127b6b0000826291279e34100c8742576957501046429948bef200004309106ae6e0188263910aae76301c2611548a67600886521d69b6b00104c42a9789df20104a339969a6b02014c408d0addf20104a332978a66e01142a30ce9a6373008e50912bb6343004e511969a63401182a291279e37008c472150ab67610088619d69ae34000826190e9ae3401142638d0aa67612980a20d27963701844439969aeb02018a309127deb0019c4409548b6f220142a30ce9a63720182a291279e37008c4a31527a6370104a719948a676,
  0x38143426b2b5020105633a6b4c68c01056442ad3be4a00240408ce595b0322501008ca5dea50a8c011c99de0683a462004ab552c2020e532a79d902201d6532678d102201cc55a678d10220196552277c902a5d40408d0695f25b469bd60401a4f2281063aa919e76010467424d5a6b62280e65a6919e3430212121a57de8a10112341a55d6ce0089633a695b6b050a54011898d9c6010d075aab1a66ca5942200ce9a62c854c0b388c48d73010ce65a6b1a634011521220dbd5c66ac69bd60401a4f01196119cb9d6087009585d235b6468008e95d235b68605a843090e9ae2ca100c95a2919dea0100e6526919e2a011523090dbd62e0118e11a0bade48aac69bcdc401a0d008ce232a99c6ca008d6232698be8a00914229e78cecc5100ca5a2919df2008ce511899c6f4b100c5522919df24ac73bd5c401a0d4ac73ad9c401a0d1228a011919ddc6011d6342ab6c90212a8c011c99de061314801a4fbd604156083008cb4d6e81ace011899d1422380ab329138d332400a732d338d3503046242575a6ae0188c12ad38be8833ad00090dac94420156732671a6b0342480094fbd584756062004ab4d2c2015465a271a66ea5940408d0695f200954232274ceceb3a75341656a040040c4409547b6f2b01d3231233c68a058c2611527a63405082719106ae76855c0918486957783ab7349656a04070215231233ceca0088e342a95b6f240a120114fbd1862018a1224fbd606201521220dbd5c640a4a01191bd5c640a540114f8d98640a8a011919ddc6201541224f6de06342ce1008a955a801156119919d5c812a8801a0dbcdc40114c119d3ade08100c855a8f8cd84008cc22ad38be88008d622a917b648142c83008ca4d6e6100ea5a6919e2a1224a01191bd5c650916011919d5c65090c011d3ade06032c430910aae6e1224a3008eb55b09c4e9bd1840094f9c4e9bd5840094f50096122917b64683ac62004aa4d2c01844839954aef27101065aa919e6a024719d184019cb0090a011919d5c602a82200ce9a62c33a120090dbd14412216019cb9d18412250019cbad98475a062004aa4d2c008ce232d34c68a34a0e1008aa5da80289011a576be881291201a0dbd5c4800d275aab1a58455a82200ce9a62c15a083008ca4d6e142480114fbd58650acc011d34d60671a16011899d14250a96011914cdc6b01541224f2b6060408a309147b6f2b2a7143cada1802b466a7a040351a52380a65a9138d33532c2200d0aa66e801d634aab2b5020088e342d55b64803a062004aa4d2cb5140408d0695f22014c119d3ade082280ca5a2919df271ad00090dac94440a50019cbad984,
  0x201523090eade2c12006941cb2b6f420196119d35d6083004823a155cecc100d0229147de6c2004a332914cece100ce222156de4a1008a322156cece0008c119d35d608008065220d2beb200806441cb2b6b201048619d35c6f4800d223aeb1a6ac12912200ceade2c50048232913cece0388a309126deb0322501008caddea81ad20090d7d14440a5601a0d5d5c412004929913beb6140049214f3b6b60088c419d35d6f000a14019cb4cd84019120094f8d1840088a332914cece0004822a4f3c68c000d00090d7c9440004801a0d5cdc4120048494f3b6b601046929914beb60088a322156cece9da91339656a040008048214f3b674018027410d2ae740008c408d05d5f200046511914beb250acc300904d5f200804429913beb20008a309106d66e0104862a4f3c6f401046531d34c6f400251339656a0400004a3008e4cdb01200e91a0b2b6f40189412a4f6de08010d01224d7de8a01050619cb4cef400894332295cece010525228f3c6cc011521220dad9c6008d4232297de4a10092429e76d6d0011541224f6de06b4dc081848695750185222a8f4c6cc010523220d5d6ceacdc0818486957704dc08184869575201521220dad9c6a59c08184869573000921220d5d5c6b51c08184869573051c08184869573010505224d3bef4000502224d3be8a00050019cb4cd84012c26291279e34bb46f5d64601209001c22291489e6cb2814232271a66ebac6d4d606011d302814232271a66eb38143426b2b5028381634aab2b502]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g440 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0x616f4012d0a008ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g441 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g442 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g443 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g444 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x5917c8233b5e119dbc098cc685717d42923fe1319990960140463574213318109998078cc603b18141a8bea0c998d0588ff8284800120aa40840280286ae81fc90c0a3b5e06c5f2028ede0111814063330029999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g445 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g446 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g447 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g448 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x4d24d025061b12004807b2f9c471a7c1fbc010f659808b4e3842151e208df90fde0187b2d383b12241c538d0da7a286a08d435075a190de50c0b43846354030158a170001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g449 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g450 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (64, 0x1edcd190917ac23390a119ca81d89048b94f84233b3c119da420b27785717d87624724046bd1526bc0fd8a4c7cbfcc3d914a08c6840463560549b0e3ce4ee1dbade8eb1c9c758e562c8406078cb18dfa6006dd22a0c99891a89a58d24c1c73078e3383611c01b583c65bc6fa7d436e402064cc78d463846924703385591960128cb00b80a1abc315d6203f922814cab46195e42f6403028ed8014cb0c0a3b7a0447280223030a936dc5c96982d17a31642038ac0cd8549b8829cd9314e6e18a00f284f9b8e054f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g451 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0xc65b005332e031975014ccd914efa488333a43999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g452 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x2e53e008cd9c8466cf882c88415c5f41d89271011af8aab9fc118c592a37e914cda64a49c243ac6fe078cb70df4f8c6dc8020c998e1a8c700d248dca309fe32c02c2605881302c80a1d9e44d3d3127b90593b00ac9a61cc4c16f317b2561305c30968bb64a841124804092338d88e7460031974014ccd0f3331c8c005e460026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g453 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g454 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0xd418ba69d0012fea2b1a13fbcb69c0668539e33bafb967a7b8cd9f906554e22cea7818f6fc0c91fd061543131e1e117f7ac4c2a98059d4bf312aeb16753b4c2a9dc5e3040307659978c108bfa7a85e2a102eea1d972099cb69c5e5a3a322cea699603d48ae09bc568785)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g455 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (46, 0x1042caa8215fb40cfc42085985042c3283966e410af42067e15005cfa7a2e6f3fa8579f82f1ce192a67a2e733eb3bc1c33ed8f918287c8a753865581e8b9c4f45ce87b53f83d17391e6992cec668a79aacb3cd5651e6ab30f1d0e27728623b19a39d607d0eb03ea75818a3a01579d00948e6099272025538b4919bc71f4e14e226f1ca23713f99b403ecd8093c6b0b0c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g456 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g457 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (63, 0x272f0953978529b0db9312ae898957552ab6f6955bf24d07f5a67ac5d309f9693293749949c25cf0952e78529741f84b6251a51515d28bd609543c449a5f4a4d2cc928bd5e932a444946dca463524d41a928ecbe947659917f7abcb69aee6255d4486dc623aa9111ed62e66cfcb32aa7223aa4dd1d52708d3e9443eae898f6ded0fabaa63dbf23247f597f515d18894663c3c42fef581895748c4aba06255d3312aeba1f574916f0448af82243eae9a1f575d139aee885b8c43eaea21b53910b0a0684be94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g458 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (92, 0x5d442daea2171750d90b80a235c87a02de3d69701284821495410a1dadeb5b16d12bab5afc25a26dea12f88d397eaeab2d023d13e72ccee8d6677429cbf584d06f5a6837b1397844b28626312ae6293b34d6114d4ab2d0758a9efac22aad2ab786a4ef4349a603aac6b752696deab2cfb4cf2ababf7e3d5c1a8a932a80558d6a2b42999591b6e648e2b55968baab4168f46262a9cf4d3f060b2a73c14f4626ca9cf4154e7b62a73d54c4ab96a8dddf3d1899aa6c9e5536844a8c49b52f58918f6de8f4626ea7094e5369c9297b740c91fdc63dbf12fef3518f0f0cc4ab9a6255ca52766a28d786cf46268a2eb153d1b8ea8772d110b816885bf93d1b8f280e65510b760885b813d189aa7c08e13d07a69e82e04421f4a210f30f46e389d025c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g459 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g460 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x4e5569272ab59953f16be56105f2b05327787191d9dc9a314363673eb1fac6d8d9d2e932912499489b16f6dd89c9765fd3d82fea2c17f7ad0b69e46be560861fb662f1433984ebec66cfc732aa703052031818b62bf467e5e2b0d18f6ddd78ac2c63dbed3247ef17f516918894063c3bf2fef5aaf958397cac24be560c5f2b04af158317bee0ebdf7085e2b072f15825139b0a885b875e2b02aef6b690b0a0084be95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g461 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (58, 0x13978609cbc344d87022f958457cac16955baa4aae03268421d8fd63cc7eb1c49949da4ca4f12e7876973c414e60fe2551341a2e78ac8f3cd4aa1f224d2fb126966ac7e560499523b4236fd231a9c5fd3d92fea2c96d3b519ee1fa5fd3d747b6ea19b3f28caa9c2cecd076062d92fd19fcc7ba4063db7931eefd18f6fbcc91fc65fd45b46225098f0f057cac1ebe56135f2b06b37760916f0468b7825462ef1a2de091139afa885b8966392db2dc7ed0b0a0484be96)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g462 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g463 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x6a54b9b4f349d8b7a68d2e7d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g464 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x5587743841cdd559f9a918d4b6b2da21e841f0faa5c48f64732fef35af95855acb68a7a10796b2d2e19b3f24caa9bed65c0031edbc1e841f54e12967d52e352f87a9923f98c7b7dc5fde6d31e1e02f9585d7cac36d65c016b2dd31e841e9aab324885bf850089cb556bddaab3b47a107b3981ff2210f29c0014e9cb5046c853c32a915d396a0a9caacf6f8fb0af95861acb780d90a1e6c854c3754cd9bd5a14c8ecec6477a424d2d59b213aadd533563f2adb70de09b64f30da99f76c8589b596c74f41fc07d52d452f879b6143bd7cac28d65b1e3d07eeb59683ccd9f866554de6b2df63596dd8f41fc2d7093b3ea96aa97c3d0c91fc263dbec2fef3618f0ef97cac2cbe561a6b2df6b596ddcf41fbcd5598b442df59bc3409aab5d2d559c33d07ef9cc0ff110877a6d007b),
      (40, 0x6c84952ab2615ce295ad908e273307d3642bb1397ebcab0ed0655dd3a72fd7d39785ae58d845f2b0cb596f2d561d8eab0ed76ea9a0b7a3b692ab79ca4f1fc49a5b82ac3b01baa680c7e55e6e28d024ca4e92e7874973c404e60fca5511e1c9b6b0e3e1fd4aa1d1a4d2fa9269666e3e1fe499522aac30e9a11b7ce205c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g465 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g466 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x16cf705d98af6ecc5672d991b96cf731f5a63efad3016b21ef3edc245d3a3e2d644ce6b21efbcdce4de6e7048216b97d73d23c0f6b9f3e4f2f373857818f3a72fd69397eb69cbc2b6b223ab590e81f0c454f7599e781eacbd968a1ea93c2f54a1849949cbd2f650b67c00f3737274e8f796cca84b67c28f3738c79b9bcb590ef9dfbcd8e9d1f07922503590efddfbd6aefd45a410b7bbc5be91e07a56efd7d8771ea3bb69c0dd98a8ceb53b0752561ba89d7dd3a694e845d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g467 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g468 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g469 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g470 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x3f84ce5fb2676fe07697e4004bf20021fb0ed6fc8007)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g471 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g472 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0x4c0b182605899302c7e0f4e0907caa883d381c12fa560f4e0501c73f24803e12401ec9200fd06f371536fcd416116a097bd103c3bd81419c4071cfa01a172ff8371)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g473 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g474 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g475 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x8f5ba8af9433e3a8bbebe50d08a2404c731bd636357ebe50ce8d4925c66f4f628901d0a96ed8c0b74445215e200710be50cd6f4d6bc5c49062c31b51003878a9e9c45120162290acbe50cc8a2403c400e197ca196be50ca4d1b91c51201a278bc31246ed88a42ac400e161e160ab430e987239ec340218c4a1730c473e8581b8c2a2c2e130119080028)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g476 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g477 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g478 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (26, 0x25a35e12c125508cecc8f97f947b228e118ced08c6a9cadd71a55eb1529013194020049e050a4c019e0510e30286ae49784105a16ef2127ec028edd8b45dca48093523011c914cb6c84665a41007f1f8030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g479 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 2, 0, 5, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x130389a920c834894ea41caf6cb44fc28f293a279ca59153a15198e2cfea15d45cbcb3f05e31c319f689eb5f4386f1a123039d607d8eb03174180ffa04245cfe04ce78a2553c517435062d9a741fe7ceb266846dc9f3ade4f5b32e786e1e66c9809ded5d9923f9cc2a81d3a3e1a9cb9d99855352714c945e30449bb44e178c10cbc60833664b19a8cb04d318e8b904d133022b99426ccc20e6261075d31891698411b8466cc42318a44c0b21260b86cbe00865c007446002d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0011
