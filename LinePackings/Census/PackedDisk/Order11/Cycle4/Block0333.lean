module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0333

private def images : List Nat := [
  0x129802191583e42428043426e6d60e01852a95696514c945022bcc00080a249077b600700c284cab4b00a64a28115e603a860088c8a933038c011191526668340274d444d6691ba90580cd2a80411a126a1f422a548b009718503340274d444d6066804e92889ad4cd009d151133aa46e9c160334a064446251c85480e988c46410aa54808c9ea19da8a446c9392032cb388d947240659602700c89308aa19d5009915113312a402220e336ae99d948240458e913b24e4808b1cd237559101147249548b0097185533802645444ce12455ae1156600194118927215071a401320a226b433802645444cc4ea80c88308a92040a2a462b60e700861558b8266e3400264d444d4067004c8a88998a8e019106115270094640cb92044a280264dc64c4103090474d4ca180e94044a214c301d0a88924298ea180264d444c0d04004eab08b9100e64c46a29109d06e4b220228e03404823a4a6508caaa60720468308aa4dc04c0c2a38c01326a2261499d917240458eb31b92c8808a3d263725910114700a867111262a001511021a4a63a1444dae115660224aabe022b4c0102067111462a4892a8f808ad30270455ae1156604a08ab5c22acc0ac1136b845598148226d708ab3001044dae1156600208935c22acc0001823124e42a0282004749865d404708ca64911a081044886a298e1010aa10d363a001488a3228c74040522462560e601c60099051133201424325033a802304654a087d650551e8115a6040c8009d261175849557a0456980814006549c465080608ca9410fa900e1194c92234100c472911652420188c441ea95004732623514884a0aabd022b4c0009c03220c22a420288c322ae848041314e326b090808228d09b1d4008867214d84a8082a6f408ad3004092206255cc54e860098f511311200a252477b60ea1802645444cc0c708c4a410a900d274082ab1481410023a6c32ea03088a7412cac8d04004e9b08ba8a0e019126115400944619157424201912512346380233a0444d8aa01c6009915113300a067111462a401411221a8a63a48555f0115a60490aa3e022b4c0512548b0097185222a916012e30a8454a2c025c61028c118927215001a0ea90536291471802645444ce933004c7a88988a4a01110719b51410032a4e2328244006549c465055700c88308a9494cac5022bcc083806156655a59253291408af301d53004c8a8899ba060099351135,
  0xe330041428a4484a400c4a45cc94ea78bd8901163730c0112b35260021942ab2334b84041a0e24e8c5284c010c8ac1f2018825220da49d59350f1408032c40819cc24e8a4090a010d0ab9b202a42418958398c718022566a4c2333d1ec4808b1ce27a3d8901163044f27b12022c602404832a8e64a911cd2c7808a3805022146ac98e009c03111262a0e050d0112485300071a022490a602438a58f011479a4755ba20230e68200223aac5c848800c4551cc94e23aa58f011474cc755ba20230e01188e62a34920043090a646937204a010d09b9b500900219d162e603300413a4a44102700c48518a90008835c22acc0201823215583e440284833270750003004463d498d10a93e022b4c0a49a878a040196020986a29317c8c08090a2564c70044331c85d6121201034a856bd403104a439b28504a400c464e0ea100c74cc2ac10a010c24298f9468e6180224e2a4d6ac99140720468289464dc04c0c20104a451878cdc2020d281175731d001852a9569600825218e3ceb075006142655a588a184053e712b60e3004464d49ac84081aa82b5ea1008a620cfa4a0061802245ea4cc48700c48518a94aad43c50200cb049a878a04019620110a919b5838024114c34e8e81a080088e9b175011823215583e401188c521f4940045090664e0ea00480188a8b992049ea88904019a00184851232638025008644dcd80a00412553b56e1390021a7162ea6730041428a4485250086455cd8214ca46422bcc0638c011271526aca1802245ea4cd9599140720468080a452462b60ea35e888a4401960249516012e30808549f0115a60008a945804b8c2141c03111462a401288c7193584848800c454dcca00c22298e4ceb010248a28878b1cc53a93408b1300041190e62e71a0a08010ce9b175]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13320 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x1f317d8f48c2444718c2238c2111c5e088e2ec4071c22238c5111c60880e38c4071d42038d3101c668048f747618543868910b31740598ba42a460e3709630e9720088e2284470e4223888111c45874b9044470e6301706111c44874b9084470e22901fc1b84b10455f8867048a0c495d1ab0688ce07846703c40e68aa063489831a500602eb43017820634e7022195c5aef2608866a04433382219605f07ca04865b16bcf88a87bd05203f62632ef12968507c4c3844341a221a050f898d8886830443408201a2e0f899387c4c70403430201a1f0f899807c4c4440342e1f132c0e89740744ba43625e21908ee0b33d78548c2c26425c1157cd0437ae839a2c010dec80c68eb050b71021bd7010deae086f630437b101941a008debe046f5b0237b4811bd9c06461a0123df),
      (15, 0x7cb9743e5cd61f2e6c0f973387cb9dc3e5cf03d230819c11f822194c090caa4229000f973f8f48c287a461841212f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13321 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (69, 0x8a095a4504ada28256110b0c2885860422c37a18b2bd0c5f3a845863422c3920027010412c68209624004e39f8257500138c7e095c3e04ac9e8006cf400347800263b80041d4270044b04e22584306249e9cd0c54df09b8225826112c211c4cc50e25fb46f84df102c1788960dc602e0e22581e112c1b1b4a23cd4976c6902103317201415f3cca1caa5057cc312bed1415f34a0af9c5057e2282be598609c8c304b05e57be2e24af16ca7bcb286405284182b4271950be24a508345057d0282be891015949c02124d841725c299124bd548e9762440564)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13322 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (46, 0x14704ee9984fd4cc27f2a5a0494ec02aa760165291ec28e09d9410f50a087a939a18a27d23b0e6863a4228c9369410a659cb132ce540c69c44d3433a7592fd32ce5a99672b4eaeb0a69a18d32ce5e3b0c2b1c3409859805c2cc0309723d706348a0c05e1018d39e948b0b4a45852522b9126920a9148ea48a475a4523a52692089148e8131978094b42d1c54ae8d2a91)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13323 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13324 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13325 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (10, 0x22af960e68b4580b6fabdc63156f1921157ce0734590285b8d591d62ab78ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13326 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13327 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13328 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (78, 0x17a429cc521615a9129ad490d96a44a8b5242f063465a69a1993ac89ec108ec5a921aafc93659eafa6cc8df05a9287031a31418d1a6ba16e6654575b2a2bc13adf6eb5242e64a46a325234d929192c108eb5f926bb252349742dd0c948d15a921baf48d797a46c0bd21525e90a8ad489556a44a4b524305e91aeaf485416a449eb5225163897e31c4bfd8e25eec521606104f0308277d8413c2c209e23f04bf9f025ecf812f8225859112c2c08161b58211d2b524385a9219afc93617a46be7a00202f2be91795f4d6a4a185e57d40634692e85b94bcaf805e57d55c429dad93240bcaf825e57d65a9218ad490c96a4858b301c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13329 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13330 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x3448575a242aed1215a6890aa1f825f8fc12fad123636890af3448571a246c4d123616890acb448561a242acc1168b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13331 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x1a42d72c712f4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13332 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13333 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (47, 0x1f82698fc134aed48af76a445bb52228447100223881111c61ba8ed9dd476d0ea3b76441c4cb1cb8e5ca9158e9484173972f378ed5d84140e7e09a73e04d19f0269044b0b622585a102c3737424e5ca915ce548ad71a459b85222444717c2238bd101c7137424e1bc76b6de3ba66d8c2db78ee95ba2d68dd16b36d8f7d3604ab1ac185ad60c306b0617b5830b9ac1858d40c67)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13334 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13335 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13336 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13337 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13338 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13339 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13340 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13341 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13342 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13343 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13344 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13345 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13346 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13347 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13348 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13349 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13350 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13351 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13352 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13353 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13354 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13355 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13356 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13357 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8f92444480e7a2407434501daa09b45d08958e6856d941368da09b47504da327639b53f03769f81bacfc0dbe78cf413b32959cc1294dca7e6685990fd581b7fc334cc8b946600d012f082d968392cac15a1e4106cef022f9408434540be43e26721f131e110d0508868083e26841f133a0f899407c4c7c40342c201a1e0f899907c4c4c40342a1f132e93848cc91578a466f62fa53599037cac81be823e49131d23a30f8985888682c4434061f13330f898a08868243e26761f13340f898ac68ebe61c4ceb1a3af18c26b545d42a22402a51500cc8900aa444032a14d2af0e175786c2ac4353cb1f0deeaf86f7c8524bf0f998f1f0dee9095aee83a78e411f1da04b39efd582d8084f3bf56125ff0ce2fd38847d29ad3e94d6df0df06f606007a025bbc81c81e24a28ef0224),
      (66, 0x2e071617038b1b81c5787cb9883e5cdc1f2e6f0f973d07cb9eeba4a336c2b19b79ba5da4ad92d856736b70cbb4945859d0221f10cdb64594ab13d56586104ebeb3643e4513aca73f549391eb29cf3594e820f974087cba283e5d041f2e880f974807cba26ba49155d251aae929f0f8761eb475e759460daca303d65182ab28c1e3e1d881f21f90f98b3aa49c8d5762dbaa46260f914507cc839524e48a8bc5ec12351c7cc70b4e4a27a6459452c9519fa33442238c47e9bf6080e3484071991f2286922b70d25086a48abc74677cb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13358 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x8a0956c09bef211618afe00262258249b8710889608ef80a312b0384bd12b24fc0dd2f122337729fbbb87325d04c0ee85ca9739132)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13359 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 2, 0, 0, 2, 0, 0, 0, 0, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (68, 0xde2b7168a068f5ce50fba68dcd140d160d98bf52b001b881d0db92936b4da5ede6eab6f3754dab1cf5adc33364973db16f58d140cbeb9c6dec4f561a28196c1b3194dc384e6e1cb3ad369fb79ba76a848030f05a5a919b3922a766a4dfe664b9dd2456e3d3256749157934a49d1413694a112b2cd0bce2826d2d4136959f81bc4fc0dde7e06e13b2f68d140e54dca7ce685f49a0818899172ccc01a133c0fdb9c0ca9cd932766435232c049d960108cab149e4c192322048d41369ec7c160e360a0f1b04d58a495cc4937d61e0b83090801838453)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0333
