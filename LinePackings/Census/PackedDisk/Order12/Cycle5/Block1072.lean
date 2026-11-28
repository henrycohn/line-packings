module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1072

private def images : List Nat := [
  0x68914b00ca23a12320402524a7ddb03100242a927de2c138c024eec4d570138c0246ac4cd77020469368b2be3611006732d54ce2a11006731554ce366008ab08d444a0e308045224fa5db06288015a28a3cf31180463ae99d5701180463a09add72100ce8914965a9290914b00ca231d01100673151b52481100662a4fa5a08300489119455a2e130c025a2aa3d33a808cb090e3424a30804542f4449aea32d19a84e200c8118046425575d689204025deaa44ed8d944051e2449a732880152c893e2cb808ca090e3424a159c6052646452b130803522eb4d2a1518405a6672d31138c025aac9a570a008cb090e3424aa0912b80903398a30804542f2436ae11804722578368a118046425772e88008ceb115044a8c100d0b2a8e2324820048932d033a8a0008ca090e3424a110066221253eb630048a3aca232709514205a24624ef1180474a9782da81100662254545f78808cb090e34a8a31002431d455a705008cb090e3425431002432d25522e138c025a0ca4d6895102059e4544ed0120815aa674d6d6120604aa243eeb5ce15b38cc200487098605a6455229b098605224549e9041847553758cf3809c605aa464d2b8190204ae4551edb022c24d2eaac67982cc2452aa3ce3882cc24d2eaac670022c24d2eaac676ae57ac0ce20048699020524455a2f6188012a8895df10098455232bbce9509c405a66836a9509840522675a691488033990ba6aa14080332aeba66a128c023aac9a6f0158067115462632609c405a668556995848a00ca231d0348024119453e360120615aa893dab989c405aa6835691540671153646c815404719178364aa998405a6253e291540461a1772e48009c40526683569a4c4ab00cc23a087c657a284c200c81208032a8cb4e2f6594405222449e795e88129e02322795c48a00ca231d095048b00ca231d0340024119453ed3120068119672e74a0102349b0bacaf508803326eb55319b14405a22451e7408c0242aeb4d6d818402224aa5ded009c685577695334184022a8cb4e2f4504ab00cc23a12b018474d3558cf1981847553758cf1bc848a00ca231d04b98405a62552277180241196546757d2c812a20232671280461a1575e4813806611165525004848a00ca231d012004519d664675a4ac8129e023227bca88129e02322704a88129e023227ab004508d644a0e718024119455a33bae159b8cc20048abe578a84c200c8138c02326aa5e29140067115662674718801326aa5e29b018474d30aac676088033a70b5569b314405222449e765804508d444a0e6394405a62452276d048b00ca23a12808c023aacb4d2b82ed59b8cc20048,
  0x1154b88cd44a0e00914b919154dc612257a00ca231d0a288015de8934f1a288015e286bcf300912b9191551c6a100242a3679e6c1308035a6eaad313204024aeaa45ed3204024a0aa5ded1100673235b4d2a3204025a8a9c5ed31002429967c67578956a80cc2424831002532b68cd2e3080462a93b45e8100ceb115462632320402524ab45ed3100242ad2a3e2c7308015a6aa44e93004aa11d162676100cea9153646c89b08015a2aa3ce91008ca9a1772e48030801522a93ce9320402524a8dded1180463a13b5568138c025a6ca452b9c544059e2451a7a0956980cc23a08a3ec812a2023267b4544051e2449a7b5144049e2441a704544051e2449a7100cea914964e36a284025a2c9a4ef8d98404d267556364d4405a22451e77d2f19a84c200c830048a119155a6e4cd8405a22551e7300489118f55236100ce9914965a3492040251eab44ed32880152e8935f1a0048b119154dc6155c605a646452b34902052e4545edb808aa08d2441ccb8048a119154dc61308035a6eaa62a3284025a8c9c5e8055847266b19e363204025a8a8bdb23100242ad47c66c31002429947c676138c025a6c8a5754514205a2464cef02046849b7595f41100673277aa62ab8912a00ca231d0b8952a00cc23a0890048a1191559c6320402524ab3db03204024aeaa3db03204024a0aa3db711006839954ceca048c2436ef2aeb0020468364b2bef411006732d34c68a11006731534c6d488914b80923398a20806822576be8a8d10205da692caf31002532768a6ae0308eaa66b19e36118047424bbb688308045224fa36f03080462a91b3e481180463a09aaef24284025a2c99df44004ab11d3656061180463aa99aef021802442adbae6e308045220f936b61100673153b46881100662a91b3e481180463a15bae483004891194546ce92040251ea89db700912a00ca231d000952a00cc23a0800048a119154dc611804532768a6ae02040251ea89db211804532347a6770308e4cec33c68a0388c9a6a71aef078954b00cc242481100683ab75a66c40954b00cc23a1230048b119154eae0388c4d6035de46018486c2c55d66e018486ca055deae3004ab11d3626b0008d26a2857c6ca011954ba035de4611804742e9aadb290954b00cc23a087d14205a64624f130048a118f5467630048a11965466e01848941cbbd584100ceb115165248100ceb115364688bc94205224624ef1008cb1a1572e481180463ab69a5700494205224624ef100ccb111454a0e1180463a768a575100ce99149646d46d10205a2454cef9a880159e8a34f1bc902051e4544ed04902051e4544ed9808ab08d4441cc,
  0x5e023556e9a4ad01196a890e3424a01194b090e3424a129f7a80cc242489b08015e2aa3ce940804551f689db2ab08015e6a7c4e912a97980cc23a08a284025e2c9a4ef51002451f2bb4f19a58405a22551e7a5df19a84c200c8bc544051e2449a740806836ab2bef21008cb29117d246a284024e2c49df7b284024e2c49df49204025dea89db5a204025dea89db200954991c965a06129f7a00cc24248bbd4205264624f100956991c9656066100255a6f89d3501154b88d2441cc12a57a00cc23a08121b7a00ca23a12]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42880 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x12343a0892cb8057e78092ae01114458892f94445484043590015f8d088a07047799c22280811141b038e0f01b5e0e02bf2d10d9e0836bbf83338ca18ea661073c487cbde83c1e0e11334808173b840b9e00363bc102e7500d53a040b9d81c706c17ba05015f85838e0dc2f741002bf21015f9a87394e831d46018ea350eb535075a8d43ad5241a695c0e72b906da25434d2b6199c530c7531863aa3c31d52418ea6a0bdd0a058e8202c7428163a050b1d03858e84c2b4d5a140b9009c0b204a288022668c09264e08173803c0ac01c70760daf02015f8c8318b78178cae0bc65600d8dd806c6e80363be01b1c100d8df806c70015161c02bf3b01df8b824ab781255b801ce8d04748681d94400cd240059c7e02ce51810d63c057e3003b4fb015f8b8073a3800c5c40062ed),
      (9, 0x2a0a7314d1a20a0b9e4086b2602bf2e071c3409e70ac4d3c8825a86c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42881 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42882 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42883 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0xf14cc8768b0c3b45881d21fc8e4cb586b39343667c71b33e4810d72871679e371f921671fd8d99f486b392834ae761987720c9bd7064db86326fae189a180c39cc05fd26c2eaaa3168263810d70859c7f82bcf97)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42884 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (47, 0xccb4509929184b76182531a08af197c9314a0498a732442fb8e90fe07265a8279c2c015f9d024ab8888c832446501021ae48e2ce5c6e3f223ea4d71671fc91dbc104f3848269e411a573a91b2f948a28bc42641721327510f17cc88ca2243c5dd189a17909905884c82a2eaaa220824f901c6bc57a6ac0435cd015f8b010d7047d49ec3f3b551f52708fa93b07b9f2e2bcf96)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42885 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42886 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42887 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x33512e1969c70c14e4864a726318f591889c78c14e6c52b73730d8bb942a038c14e6a60a734295b9e142a208be7a0650a8022865a5142a410a197c250aa3c2f127e1432ca8bbd1525cb2ec2dc48e1694cc8b2ec3058823c2865e515c1c58a150f450a8012865ee942a8e0ad760a50cb282ab1889530ff8a19792530c3c295ba0142a23ca3394650aa7427ca4f13a7e409a39264d1c92268e4c134725c9a39324d1c96)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42888 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (23, 0x1b29dbcd94ee050a80f2854481432f8ca154806b28ac2865961ab7bd4d355f850a8102f9e3c942a988a1512250aa1c33cf2099e78fccf3c76679e3a33cf1e19e78f4d038da679e51)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42889 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x3b9affa6f95fce339e292e35348b88b26acc0533cae09171174b9f84260eb952e859e721f554b753b245c57d22e2bc95d6ae4291f5a53b2b927b22692e31448b8a09c673712150028f97c2471e57a3483351862f88b632e45b196a2aa08113217288048943832521a3878eb7fc275bfd5268d1e9d6ff61087fb6843fde421fec210ff550a47ce839a61421ff0a0e68f4eb7fbc843fe241cd2713468d104329882194b410ca3a0404e0fc5b96801a4e3fdff11f8a004fb273a7ca3e73e51f59f28fb0f73eaa7b9f563dcfa89eb0b3cf256d4782bea3b9af21d6d804eb6c4475b5f43adb0a1d6d77c9a39cc4d1cdc268e6e9d6d848e339f275b5ff3adb039d8b828eb6c4275b62e3adb019d2979ce757d4721f5138ce6d1c03878de0c846e9621268e661347340db0c946d864c),
      (96, 0x3b9feaa7d5b593ead929eeacb4f75669dcd850ee6c40773fde4ef8a0adfd9315ecb2a9ed6c957b2e71dcff853be2c2aee5954ef88cadbdd28ee6c447fbfd83fdfef277c5793be2beaee549577299a77c45d68cae0b5e9575a32b51dcd8b8ee6c429be58038ce79a4b8d5167de9eb22e1d4cf2b52c5a55d616b60ada51f5855b51c87d595ecaa8af653357b2a4a575ab50a47d8a61bca38cd1ea4b8cd15dcb9cadc8c549718aab1d930e339baab139d38ce6baa842e55216f4a795385454e1a9e82851862fea61c02530e00a98700d4b0270a4848951c0a7a8a2de942029e87064c5043211eafc20f26b607836033b9afc245c46122e2329eead14fb5659dcd7d0ee6bfa5563142ab18aa45c5853dadac5563344ef88c245c50cee6c029df1162ab1a9a71bd3caac6a8773607),
      (61, 0xc39947669410306700cff7fb6cc6a765772aa200698596d95cc19bca651980b26b875915c14719a3430d8be186c5fd8f419abf20a138ce6831995fd8ccb0077361262de57b10a70ce3399875b5f83adb0c9d6d7909a39e24d1cf3268e7c9d6d8b0eb6bfa75b62038ce73242b72c9a39ae4d1cda61cca630e652d85c65cc2e32d60ce013067005802f84bf15385f0b109dcd8b100347a7fbfe15eac89ae92314ff7faabc56ae5e2b56aeeeb95744a3eb925e73b9b0c9dcff613be286b8774a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42890 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42891 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x187329ad0229a60ce0033c64e9873278c2e32a617194b3a6df5a53bced3956861cc9c3469db9a53bccd1a74d68105830e64f8c63d66c19bff678c9c1889c859d36fe62273c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42892 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x3b9af526f9608e339f4762dec39db039d297a0e757e2721f53374b1039691fdcb3f44e48e14724709b6afb5db57dac77360e709bd8310a64ce3399cd7e5416bf2a01dcd7bdc73bf0e39df733cbef35f9635c5c7ecd7e52d38ce74242b729c137a2df96016da744b7e5975a83a86e137b1704df1b84deb5c137c4719cc66fcb0fb7e58793dad5ad7e5496bf2412575b250a47ccd7e3c96bf22a36d2f99afcb2ad7e5ce6bf299b6d39a1b69cd2679ce333ce8199e7410cf3a02de814f6e9a7235f8f41b8c7a2db4bfb6da748b6d3a48cf3a58679d2d33ce9536afb4cf25688782be73b9af135f94adb3a8d67735dd33cd17b626f8dafc8fe719cfb3b16e31ced7fce94bcad693a139d5e21c87d41aa46bad41d2d6a0e99b5074f8dd2c3e679cc433ce6119e7514cf3a8c679d44),
      (63, 0x3e09d35dc4864f722ee709cd9b84e6d0e33992e4a73c7b0fbb3d47aede88570c9ab1679d9793b907d1db4086719cd17978febc7b3a0ee6c20c5bcad6214ca9c67335d9dc42ecee1d3b9af8ad1ad4d68d6a07735ec7835d6b8b8fddd9dc3e719ce74856e6226c6cdde3f2aee3b8e76d2ef1c673213dad5cecf15e4b752f2575b590a47d2e9e40d7678b0ba78cd1d9e2beebe6c274f1b8ba8d0c9d3c828e9e41374555039e1225cc83ba7d9fb85c902c9eb0b44f2568c782be93b9af1a7bab1db3bd8e7735de)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42893 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42894 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 5 22 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0xc3993a7cdcd9b4055a19e3278f9b9b4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42895 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42896 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x33ce959a062ca233290ff3f628872adc3f51b1fe6a130e9878340c2f9a06180d030c6ff3f608378acc1f91d20de1e70df6c97f9a83c0862ca04314d0c6f4b7d4c23bfcfdb214c8f10a647985b239c2d91d1fe6a210218c385323e3fa6212103105081883840c42424611a12308f0918457ecca440864e61036f9081b7e7f9fafc15c3d60fc8e706f0f482b879bfcd41604314a8b62f57d4c233fcfdae0de2b504e47883787ac15c565fe6a1f0218c245b191bfa620dfb319101e32382723e4078bd607de96fd9873810c9bc078ca1fd36f900bf6a7ddfb5beefdb1f77ebefbbf607f9a872086305043190fe98827ecc60bf26309f93186fc98a57e4c533f661bdf93164fd99367e4c9bbf264e5043290fbb50e7dda87beed441f76a0afbb5077dda8320861bd0430e6fa9845),
      (33, 0x100bf6b8bf8fe453c81dfe6a2d0218c87ecc6144f8fc62dc7fefd98708b72003f664de2a3a56ff3f638a77a443f7b21fe6a150218a9805fb6443957a21cabaff3514874c413f6630e27c7e110e5627ecc38c439625fb3272679d028931bc4498de5fb30d9126400)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42897 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42898 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 7 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x2334edce09de68c539e4206dfe314e42fc9938)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42899 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42900 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 3, 1, 0, 1, 0, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42901 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 3, 1, 0, 1, 0, 1] 7 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x11a8e29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42902 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42903 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42904 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 3, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42905 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 3, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42906 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 3, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42907 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 3, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42908 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 3, 1, 0, 1, 0, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42909 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 3, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42910 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 3, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42911 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 3, 1, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42912 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42913 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42914 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0, 1, 3, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42915 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 3, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42916 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 3, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42917 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 3, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42918 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 3, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g42919 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 3, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1072
