module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0551

private def images : List Nat := [
  0x2028e609478c90405192128ef8200430991a2dd348086139945c269011025468d93ce0220527d57069d80309d1a157349a126a0027d1441224d800cbab8803560e230699a8c06126ea0d704328e998808204a00a08911477d182452502016e3318e9a68021e2a13a154b0043cd420128c5184f92202040d2520afa3004a31c232e704008e640465d64810144442477d1a2040c8550af932ae9a58021e2a151d34b0043c54203a69600878a84202090750ed9ac4041a0a915f46080a249103bead752133100d409400184e648ab8a44071aa8815b253d538d4041a5860110254592a3ce0608c4aca0853e8a8be6020d2c331538d4041a5c610144438d4941a0545f30106961a8a9c58020d2e301538b0041a5c6010c25468e64d347ce2a01069618022010f9315139a0013a74511892028c5184f922002184e53250aa480639461468892054928c08b08e2028c708cb9c1002205462a1279c0440a4aa3a0d3a04604954741a5101c68110dac9402398650ab04488c5501372046840d4938404b08a0304625250429f2308146c1487954c01054940c87b80c250465ce08019d02205362a80708c4a324854691629c7980891800c238465ce08128044524e341b0308126d5487944801952a388c880c24120ea2993102064114f9519074aa6201a812804128cc74910a8808240ce6caab000c27118b84d2675570009b24118eaa66021e2a1008a11aae6ca0910088942a76adce202a964d633c58404d348ac6778914019b274165a45ea61e60224738bd4c3d40448c04508cc7525048048230ce8ceaba2a4f880834b0cc5523301069718402220e355ab9804823206a4dcb9d57070d20230e0230488d17279c4890091a398a3808e1218a952270118242a9093cef5523301069618046091154a8f3815411984941c903a2451854921a05488c11a3472013a88ca241cc4825511944839895090025592838e055046740ad9241564e2450cef401d02315419e68349b5808097114051292309ed4400232a8463e334808e550c28c90d0118e808cbac90074c8a30a34434d56ca02025c45024aab4c2795105d1b280d20238ea010488d24d79d51a4d8020d2e329f48cc041a5860114235592839207ca2a01069618c2021f56ce25580c2855d32ad2cac9e8136040196051292309b0438c2021f26d2255a804121f4849a701850991cbaa58030991512b34bc061398a25669880c27124aa3131,
  0x94604914741a5aca2f500834b0c024d91550677a174849c34808c38094740465cda85088064eb0724ea8d66c010697186983a4ba80cd2cd8020a8a8190f5d61270d20230e024dd53406b6a014231c680d7244e2c538f5011230128c518517a24032854231f19a40a30a0473655482517a8041a5866455411012419ceacd2c010f1509935504403d0680050355d32ad2c0128c909478bd060204f936912ae34629c7980891805034c8e5d52c009c6628959a620138c492a8c4c6558bd4020d2c354119bc8a19da8010465524d43e2a1522c0113371802228d28258ea100cab8d01ae48754808a66a61c603090483aaa6480474cca13608a0804622123aa8e008d025149732403090483a6a65606009d2ab0895894022292819af532931100f41a0a100cc4520474c04644ca155c893a0404d35530e3a38808a66a61c6011a0442a6e65040440ca24dcca308a982ae408d0201913285572242019c8612b05488064d4613e888118a982ae408d0019d52205162a402090c33a6aac004119546490f8804671208a315200910238d253280008c49320853d2383a4ba80cd2900c74d5419e28202ae9a9833c5002184e8d1ab9a40430a0ea3573490136455419de864c0415150321e02184e6520b9a40261266745355808814a355b5e7544041564e321a24100a8d1cc99c0440a4aa41af3a80fa34c28951298dcc826a032cb40466f228676a0552010f931513804e34d942a62a0126ca99c35c1120288f854676a048ab60032e6e20a50438065d584501848caa33bd0c9baa6202081298e01054548c88818e240465d648012ae808cb6c90e9c2a6201a81281174cc4035025180813e54895aba300414950321e0140d5239699b002819ca2552c9809071942ab512aae1270d20230e074266201a8129548be6020d2c32a938b0041a5c6a4a2f500834b0ce98086ac1424359401052540c879815740482b64a732153101240946041d2120ada2840822a67157362a4020ab07190d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22040 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22041 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 1, 1, 0, 0, 2, 0, 2, 1] 8 191 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3422f59854260cc62586479bd31327f18541d0bd01b85e80d62f406d1693d3cbd01bc5e80db2f406a97a0364bd01ba5c810c2e40869691d00b26e585729922aa672148d4d8a262221633d427a86a134eab894756c49523d239b63914c368868ec6404c191f1be78f551707c6f9c3d544d121da38916d587458823829101c148b824c3481261b00930d304986a875377420d5601d4dde1b3e780d1fe643a9bc23215df183fcc87537885cf6142c24a20fc6d487537a05701062850d513c041891437048d560227b9a10128e07df3c03a9bc81930db0da6f4064c3483261a61930d50c9867064c33c369bba1b4dde0da6f086d3788369bc81930d80c987c858577c2a05ce0930ce093dcd024c3e420a1b80930cf079b7b030810c14f6140930db03286a810810c04494400251c),
      (25, 0x6148ab323c93191e7d8c8f366647998323cfb991e6d0c2a12e6479b5368c3918993c4c4c9e46a60c035305f98993d4c4c9a2647928323cfe191e6ecc8f3326479fd3132d6991e6f0c4c9f86264d4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22042 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 2, 0, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22043 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22044 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 2, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22045 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22046 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22047 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22048 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0xa94a3b531fed2853715529478a65fdc522093289e0094295e29f566b4e9c6f26c27f8f8934077696145c382a660a4cf893427769814b8b9425594c0f4e52c92625249312ba2dc1b120e89272716247879d231273516e1048956844339609e9cb150a3a54828a834082a01fd9598eae35a7c49333d39039d5c8c8f2e4047749943abcab1c995bce013d86e0228)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22049 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x182679cc133cb6099e52fd2009765896b94d0d5e87a62ecb11176588ebb2c425d96232ecb115765890b94d0b5b1fbd2d40b71669822b34c1258826a2b82f8d5a60e4aa00ed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22050 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x368d633c5b201b6963edb3e0677261a3a5640dd2b208e959056192f63b187e5d6a8c8e959007393c8b8985e9c4c2eee42f6b3e2478b898375c4c2dee261697130b69f123c9c0f044dd49a7703c24b81e12dbc9764dd69b26daebf365d8ccf891d6d638e163b25fb1d65018eb3e0c759f163acf935524c1a4c768d0616267031d330256d96d16ac857d163b864b1dc3298803e8c316f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22051 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xf21fa1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22052 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22053 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x152945507655683b2ac3e0914602b10b0c834985c37a425695952946b07655183b2a9be0ef160ac68902296280ac433f9c205f8b122fa392d54a5273e89d1152949a7579573abcac3e0ef31ee76f0f50c4b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22054 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22055 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (58, 0x25ab2ef2d59679c0bd9cdd67d2683f492d597978b640cc928fe5ab2d730220e9724264b565aa5ab2d0e260df7130b5b81e08dc0f040e0784a71306db81e086571a5329809893bb513498ed50a38d325711092b889471b0ee460b09208acb8fc2edc71460d16da77177ad08bbd66c69d02632d9d48b6d2f8bbd6622db4891e1b208b6d3745b696219b7e4eaf2d0851c6b8a83a344cb1762658c3114c2788a611c4530ad7658b4bd0d8d5ca687ae53439729a210f2922)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22056 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22057 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x51d91b2b4e6cb5a7383ad39cb41d965aa4a06307719a83b8cb5694beab0a5995045a271305a381e071c0f03747646fa7c708d3e25be9f12e5567a3869319a1d5e5aaa8698b5250333abe60c95c438eaf9815066e5a3b22e51d91ba8ec8db177ace8bbd67d3e25c4eaf2d34c34d63abe5fd2cd8217658b6b94d1192b26a524e9e68ec8bf4466f7a19af1b04cf3e80af653e1bd39f0de94f04d527826a33a1505)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22058 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22059 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0x5129f61e9b0ced481f36a60a3c1bff0255c3f8f4dbab6868653cb25223c26950ccd967a6e04428c7920a2a1702d9fb7e8bbcbe3de79e9b72505150879704ebbc16eded6584f2b901665a9ebcc596dde0b7ae89ab3722883b842c35bd659ada5dc55f286cb51835da1a17accb2cd65685e5d962baecb162c68456bb2c495d96252ecb10d729a18b34c1359a60a580aa2ebe55275d0101)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22060 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0xf4d5827a6b22cb9e23b498f60f4d641958453cac22e63e0b831f05bf9333c9c8c141e3e0b85c4c37ae0786470343db4186b1a4c776d061ad6830d7635e892ef05b78b71c3c2ba313898a89c0f1617782dcc5b8e7e209bfb0c95eb857463)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22061 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22062 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x198134e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22063 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22064 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 2, 1, 0, 0, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (44, 0xe139706b18dcf8312abbf7acbd74207eb188237adfadac620dd63104eba106b5d0831bb8272dc45706da01c76b00af298096d94012445308a2658b9114c1e428e1bec40a375d094dae84973e2651eb1883b58c6ebac620bd631b6eaa2e8b50a1bba6868ad23d69379f82748f91ba28a86d02868678926f3652239b2912cd9489e7094873652319b2919)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22065 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 2, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22066 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 2, 0, 2, 1] 5 23 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (22, 0x358c2fd4f89d4e8c076d3e2722229843cf291ee63f5072df3a38b0ae1c67a14e4bfbff19e85b8a9e8dc54f4756983b2b4c1dd5a60f0ad307e5698402b4c1fd5a6102ad3082)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22067 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22068 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22069 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22070 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22071 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 1, 0, 0, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22072 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 0, 2, 0, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22073 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 2, 1, 0, 0, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22074 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 2, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22075 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 0, 2, 0, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22076 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 1, 0, 0, 2, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22077 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 1, 0, 0, 2, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22078 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 1, 0, 0, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g22079 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 1, 0, 0, 2, 0, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0551
