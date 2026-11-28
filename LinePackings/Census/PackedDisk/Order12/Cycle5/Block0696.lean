module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0696

private def images : List Nat := [
  0x14117200d26b9750114c408d68ba75bbcf16d6434a880009065119283af534a14200575a1af14257200d46b96915112200d67c1ab448d06da802396335248200576a9f17100a9d98245227040d6611c89556371200ab15230916028547118895a27448d06d2c0239639204a7d2c02322762a827101241a17b44f36be834a8808ccf56bec34a8800118a718549221704cf56be234a88003cf16d6434a880100c4bd15073269100c4bc90e62a91008c8b309092a8f10086a290e84aed711804d60a11a5730044bca0a63aa9100c4a2150732d300086a284e8224d0100a9b9824522710086bca0a63aa962ac28101441a4f008c861150952ef029828101441a4f611c09d9503091470082ac0cc522573080aac10464aef1180e9220465aab30808aba0454aedb11808d14e309121100c92146752f1059d511a134acadb80c49204e62a911dab25b60f4180488086a284c722577890a9181661215a880a8190464aef05a8f22a3269c69b080871a0454aad05e8f122513b4ab052cf122513b4aba880871a0454aed900c4a204e62ad1991808d94e30914a00869284c7221705e932322e5a467052d32322e5a467100c4ac10e62a5710086a314e822570114c9205671a1500906a2890732d3100869290c742d5300449220a63ad50118a81856a224f000c49204e62a91011808d14e30912000869284c72215011c09b150309140080a8190464aaf0080871a0454aad308089d9c4542ad008c8a308e82a571100aac10664aefa80449b8c8532d1b00449b8c853291000449b8c853291100c49d9cc52215300449d9c8532911180ebc904642abba4728be876a880a101682a4663d230328471852522163ddf24c6856a8401cd357c6c55b0c01cd754c6c56b8c0700829b15032297a29827101241a160205271a0aa5da5600828d14e3225703096819caa4d233ddb28be855a0401d5778a6656b8c0a00828b14e3225704dd511a0c4dd653d5b07de455a0401de345a6677b0803cd357c6c35b0803100cac1c255a693100c9bac2552296bcf195e834a8806c4f3a3ec34a880a100a7de42441a7055d711a134acadb100a8b282449e705e8f22a3269c69355cc100974aa71a284c8a2c023a67729828101441a577100a9b2c245227b29827101241a1505dd5232705a4677c4f36de834a880510127d2c2441a79100a7d6c2441a76100a8da82449e7031c48185452257bc4f36be834a880044f36be834a880031c49185652291a100a8b2c2449e74284c8d2c023a6703890408ccacaebb284c8a28023a67510148b2c2449e76100a9bac24522701850611c895aab0100a8b282449e70284c8a28023a67,
  0xb24707d6476a880b1012542a663d237a4749c6c76a8807a4728de876a8805101684a8663d235101484ae663d236101654a86745236101454ae6745235101265a82441e751012652c2441e700904ab8d2532d1510169b98245227232c08d14e3091201186928567221510088a30ca83ad3019c49205662a912004a71988952f19c4f56bec34a8808a4745cec77b0802004e91a0a65aa94081271a04552ed3bdb28de855a04030808bc244551ed1d5377c6655b0c01d5774c6656b8c01a5778cea56b8c03c5f44cec56a8401c5337de855b0c03080a84904652ef2d5737b6e34c0c05308e9d2c034123118105224475aad3080874244552ed9090a81814611d62cd716d6c34b8c01180e44a0465aab01850b31c8955650184ea32c884d651180cac1c455a691180c9bac4552291d5b74ae657c0c0059d311a0c4d565041d511a4c4dd657080881a44552ed800c49204e62a9780044ab8c8532d360086a284e822571100ea298685a691ce365a6a77b0801100c92a8675a291100cbc946752296c4f3a5de34a8807ccf56de234a8805100c952c674523940ce5d6c02312304257309147b4ab33291100934a9f704a90309167b4ab05a93119d14acad03ad511a134acad6ccf5b3e234a880159d5012133a56d98086b284e8228d1ddf45b65141804a900a9b98245a27aa9828101641a4f9900a8b2c2451e7331d5100974aa7133a0c100974aab3332d3100954aa2fb0086a284e8224d8100aab98245a679090a81816611d51d52e5de136100671a08200556aa57619d0200555a257059d5232705a467059d351190aa46760086b28509228fa91c09b1503091671a12200555a1b7448d06d6c02396312916300947b23312212300956a9f71224a300957b237051573090c8c9e53424e100975b13512a96300927b229b11c09b1503091481a48200556a9f791a0e4081661154040d523ac86cd63a2a4261010419d6]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27840 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x10a64e10a64f0f86420d8e1e0e862e0d8ad90761440d8af80d8aea0d8af90761260c0ee00ba64d0a8223038d53076293038d58091148038d54088aeb07629006dd61038d59056105048b78038d570390d602599001808f00046e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27841 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0x10a6500760fa0d8aec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27842 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (29, 0x1b99531c92361b99521b995110bbe410bbe310bbe50d8e1b1ba6511a862f188ae9199e61179c36188ae8179d9616344e0d8af3138d56156289156217147387138d55111da11267b411324907611a0d8af70761190d8af2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27843 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27844 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (30, 0x25189a25189b2111da24c9cb24caf52d62f92d62fa2c88f92bc54027e4cf2af2392967b227e4e527e4d4284d2027e4ee27e4e626c9c92521e024a7ad23e4a922c857211eb41ed0aa1dc64d2026c31fe8981ec72b1ed0401dc5e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27845 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27846 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27847 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27848 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27849 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x3005b12f05c32e07282e072c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27850 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 6, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27851 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 6, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27852 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27853 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x592d6b58ca605dda865c64ec5b691b59276c5aa79e5aa7a15920d858ca6d574b135727ab5727ef569d78569d74569d7655472a54ee8053c60452e2925164b24c1973179b1e179b1d179b23509b3b509b3c4f196b4e1d624e1d614e1d5c4d1e584d1e574c19724b473a4ace1149c5e648169148169248169347169e47169f4716a046494938930b45e917449dad43135842c94c41e954401d6c3f03703e83a73d83633c84523b049c3a013b32933e39206c388d943708ae370ad635933c36935e36934036936135933d3593373480d9330634329251318de9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27854 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5dda7f7a304d76bd6179704c78f3ce76b1ed76bdb577effd0d96b80d96c958ca195dda3176bd5b72f3b476bdb158c9e275699673d43574e22d7143a273d43272f3b57143e20d96ca70679f0d96bf7052f970531813bdd26eb8e9689af56faaf4449b364317080baadb6eb8ea6d168f6c830f0a82690a826a0a826b0a826c0a826d6b818c6b818d6b818e039d996a6954039d6c6a53e1039d9e039da4694cc668ad6b688f57695129689af703b1e6449c7c431458057386449d9c4316c467d995039d9a03b1f65deccf5decd1666ccf401d6e039d6e03b13065f209645adb039d9f03b246039da503b2523e83a93e83ac6282cf6282e13e83a66384043c845162833b00055162833e618d51039da303b24c6073865fbd4c039d9c5e046e01811b),
      (20, 0x10aadf7f286b10aadd10aadc10aade10aae010aae110aae210aae37d9f947d9f937e96017d9f957c1cda0d96aa7bb8ea0d968f7a36a158ca7a58ca56)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27855 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x8a90db10aaec10aaed10aae710aae810aae910aaef10aaea10aaf010aaee10aaeb10aaf110aae410aae510aae6898860888e677d9f9b58ca18873d945dda2876bd5986727976bdae58c9e107738585a93976b1e784d99e74e22a7144757143a00773820773937144ce7143df7067a40d96b970530170531f13b23713bdcc823f5b823f5a83f0917143de80457b13bdc1823c2b8151f1804567)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27856 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x7052fd139d9d13b23e13bdd1901d77901d83901d7b901d7c901d89901d8a901d94901d90901d95901d91901d96901d924ace018ee11c94d5589373d312529e90318b9031919031929031a19031a29031a39198c79198c592e2bb7143e580457713bdc691a4a692e6d480456491a49e9031979031984acbbf8f480e5dd83876bd5c72f3cc76bdb24acba18ef3ca76b10f76b1ea8ddb5874e1fd7144787143a30773c572f3cd7144d07143e47067a30d96c37052fc70531d13b24213bdd44acbc04acbc176bd5a76bdaf4acba20773b076b10e76b1e88ddb597144767143a10773af7144cf7143e10d96bd7052ff13b23d13bdd08cb5158cb51183ed657143e380457513bdca823f66823f6583f0927143e080457d13bdc5823c448bf302804569),
      (96, 0x1baaf81baaf91baafa1baafb1baafc179c28179c27179c2c509c95509c9a509c964e1c264e1c254e1c1f4d1e424d1e3e4d1e3d1c9fa01c9fa11c9fa2509ccf509cd1509cd04d1cca4d1cc34d1cc2554a7b55503f9cb4269cb4369ff4f19ed3e952e28f9cbea89df4f39cbeae9b62899a982f179d64179d88179d63179d66179d87179d8c509da0509db9509da2509dba509da11896b64e1b1c4e1d864e1b1b4e1b184e1d854e1d7f4d1e634d1db74d1e624d1db54d1e619a982e993ec899421d4b4bc24ace384ace3797188976bdb09934709844e39721cf76b1e995ba8395bab64ace0c4ace0b4ace0296d3c996d3c78ee11e8ddcfb8ddcf794db5d95c16d71447a7143a472f44172f4c20773ae95c1a37144d17143e60d96be1460f51460f6),
      (96, 0x1c92d11c92d71c92d51b9a9f1c92d21c92d81b9a961b9a971b9a981b9a991b9a9a1c92cb1c92cc1c92cd1c92c81c92c91c92caa8c09710bc3d10bc3e10bc3810bc3910bc3a10bc4010bc3b10bc4110bc3f10bc3c10bc42a8c09810bc4e10bc4f10bc4910bc4a10bc4b10bc5110bc4c10bc5210bc5010bc4d10bc538cb50c10bc3610bc3710bc4610bc4710bc4810bc4310bc4410bc45a411cc1c9fb11c9fb31c9fb41c9fb21c9fb59198b91c9fac1c9fada6c1faa6c1fda6c1f9a6c1fc0da0d7a6c1fba6c1ff10c200a6c1fe10c201a720d6a6c200823f6410c1fe10c1ff56b18c1bab001bab011bab021bab031bab041c9fae1c9faf1c9fb0a51f2aa41eaaa31f7ca29695569d84a29698a2969c569d80569d82a19d8da19d8f1896b7a0b8eb),
      (19, 0x1b9aa01b9aa11b9aa21b9aa31b9aa41c92d91c92da1c92dba99a8c1c92d31c92d41c92ce1c92cf1b9a9b1b9a9c1b9a9d1c92d01c92d61b9a9e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27857 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27858 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27859 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x84d9a05acff128500026f5ea5acff55916c228507e7052f85ac6dfb80c12b80c13b706f039130b58ca6131c6b85c64ef31c5f6391239591af758ca625dda825c64f15b6405591971b68a97b68aac5acae85acaeb58c9e626c9eeb5861a5916c4af9b302521d62521d72521d82521d92521db2521da24a75f24a7b624a7b724aa4524aa4724aa46b046f44acbb649c5de8ddb5cb4e759b13752b046f5b3c80949c5dfb2d0d0b2d0cfb1375135933835933b35933a359339211ead211eae211eb0211eaf211eb1211eb2af999c58ca7e58ca6f1ee46eb04a02af97102026c258ca1158c9efaee8da2026c058c9d22026c1aed3c5ac2a1484d9a2ad5436ac2a151fe8b1ad543fac2a131460f2ab4642aa46aeaa46bd58ca6e1ee3eb58c9ee1ee904),
      (96, 0x24c9d324c9d424cafb24cafc24cbea24cb3374e1fe24cbec24cb35c26560c61d9b24cbeb24cb3470531cb049fe4acbc64acba72d62f64acbb5aed3be8ddb5bbbd9a32d62f82d62f71460f37052fec58bab2c895f2c89602c89612c89622c8963c4c5572bc5482bc5492bc54a2bc54b2bc54c8cb513c3cf56804576823f67c2647b80457ec186cbc186ccc186cd823c452bc5692bc56ab04a0058ca0f5dda29c0662558c9e5aee8cd58c9d0aed3c084d9a184d99f74e22bbf76d0be7696bdf550bc1d721460f470530070531e58ca0e58c9cfaed3a8bbd4b9ba758929529c823f5cb9d0f080457c823c2c83f301804568591af558ca7c58ca635dda815c64f05b6404591970b049ff58ca105ac9bb5ac9c058c9e7aee8d258c9d12849ed284ffe),
      (28, 0x25188e25188f2518902518912518952518962518972518922518992518942518982518932111d12111d52111d72111d62111d82111d9c7188bc7188cc7188d2111d22111d32111d424c97124cac35dd839c2655f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27860 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 5 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27861 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27862 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (63, 0xda063bda063cda063dda063eda063fd905aed905afd905b0ca0dbcca0dbdca0dbeca0dbfca0dc0ca0e06ca0e07ca0e08ca0e09ca0e0ad80627d80628d705edd60d85d60d86d50d7f7d9f967d9f997d9f977d9f9a7d9f98d49f62d49f63d39f3ad292760baad80baad90baada7d9f8d7d9f8e7d9f917d9f8f7d9f927d9f90d2949cd29277cd4601d1be98d0c9c9049788cfc5e30497890497a40497a5049773ce1202cd4600cc990ec81915ca0dc1cbb01dca2080c9efa504982cc81afa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27863 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 10 158 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (3, 0xdc059edb058bdb059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27864 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 3, 4, 3, 1, 0] 8 38 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27865 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27866 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27867 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27868 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27869 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27870 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27871 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27872 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27873 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27874 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27875 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27876 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27877 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27878 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27879 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 2, 0, 3, 1, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0696
