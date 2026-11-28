module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1388

private def images : List Nat := [
  0x10c2441925ddd5508c02428e4de4d95eb030162611c901902551ec9de251288034192ad9c995e8a10226711899b804658d1a28483014244acd2be91101c685e6d2aea9b1802451d28a88c8d2ca10266711891280465913ab8d0b4a8a10226711899184022a8c8d90f12006859559b88c0184895c8f8d14ca4aca10226711890104aa5ccf6c910bca8a102267118904a8a1022671189101045520f3b657000c2449cd2ae15a08c023a4c4de0b1020675d0b2b654b4e8e3022251189bce8e3022251189700c244acd2ae1581802459d49a88c10144659113be92700c24520d2ae579d6ce302225118901802451d28a88c04e8e30222511895440465053b38c803a50b54cb2b5020444665093b390a43e54bb4455c0c054c04758556c0c80304aa5cd12bd1214080339554cd9624dccadc095c0c25440465853ab8c8130c0239155de129228a102c67119104e0eb54cb2b50204c46758956c10a24dccb54095c0c224594bcc095b8c205142458913cd8e54514bbc456c8c004c4aa5ccf2b5103388012190bc95448ed363aa401a0b202cc9c54919df464d4400ac68228f8b14400ac69228fbb14400a868224fa314400ae68224f93688102c671151b314400a868224f1214401a4e8b29712080339509d994120803324e8d954856ce3026251189011023414e6de54138c022ac895191140c0229c8a599370206122cd2ae7455112bbc456c0c01388033114bc9500484665091b390a1400675913a308a22996a44099b8c212080339568d1925480465051b38c8128c0231149d9d03304022a167d11245212bb4455b8c061880122d07c95424994bc4095b8c255004658519b8c85300475853ac0c833840231168d15285912ab4c57a840819020124c7aa97809c6012ca4b293120c0229d28d19633040229d4bc91001880121907c95413986012c892a91229968cc09ab8c2231d69d4095c0c2251968cc095b8c27ca88102c6611510304675893ac10a94288102c66114fb4248102866114fbc248102866114f04248102866114f3394400a556a217011c811ab68b26b1224a2029671991012d040a74619cb9d4047584b6c0c892a2fbd0e023123009f2321b4bc4ab102745122eb312740ad030274611cb7194400a976a25133102012177aa556c173ad860239276194400a968224fb4c04650d17a84801a4a1228d2bef1129c6012d14b29312186012977aa51129c6012b68b26980ace302745118941a4a102967119181a48102966114f102f2411eca2a27b0a8e302325118904d8ea5c833c548054468588d7c90a15406759138b08aa8ace30232511899194400af56a20f0194400a556a20f,
  0x1848858957c94c301025520f2b6570104a958d56c10e808c0232f34d5cb231569d0117a0468184022a567d10d908c0232154ddcb00948a5c913cd8e408c023a555de0d0184022a147c90d02804650519b8c801840231148c94f01142459d13cd95bd250301a45090f0184aa5e0f2b512201d69d44b6c0c83004895c8f8d14c008ceb550b2b612011424518f3c6d3000468548d7c90a10148a5c913cd8e01002449955c0ce0000474c4b6c0c801142451913cece611568d00f9204630048858957c94c100ceadc934c58a2004a958d56c10e00046750936c10a01048959955c0ce12804759156c0d2611569d0117a0460088ca5d113bd520088aa5cd14cd8e00806851534b88c011548c80f6a0460560e302445090d0004a954cf2b51000a04754cb6de4830250bb4457d10a009c4654c95de121010aa3cc56de500088aa44c99d98e0120695dcb1a6ac611d34d40bbc0c2bb650302845090fbb648102a471a0b2018eacc478d948201969c4477d148011c68558b1a6760114c8dc4fac9061018474d478de88009c6854899d98a1010693d458de8c00948a44879d98e0104a95ccdac10e008ceacc898d98a00912bbc878d14c0114c9dc517d106202ce9a5833c68a55004758536c0c82394c9d811a2046202caa45871a66e53004858557c8c8a3648102e471a0b231d34d40bbc0c20098ab4c874d5d0712154dc0b6c8c203046858957c90a0188c9dc517d14802804750536c0c8001d0aa4833cd8a12806959954c08e0104685d4d7c9140088eb4d493c5942018ab4dc71a6b00088cb4cc95d5d01208033950bd5930198474ecb1a6342026caa63758cef0098455a6f3c53599e9662a240090f3d6d362a240090f64c047544bbc0c8202ca6468919df22018eacd4919e362014c9c6c919df448eb363ae401a0ba9ed362a240090f01902559ecace25202ca64e8919e2f202ca9c68919ded3010253e54895b71024683517595f483804658d3a28481010683655595f70098674ecb2a63499ed562a240090f0104aa5cd17b512038468548dbc90a01a12bd48b1a5cc801c4626b338d775018474ec919e340088aa4dd13a596001446468919df2231568d00f92046009c685e6d2aea914806859554b88ca3eca10266811890404695d4d2bd14bbe8a10266811890504a95ccf2b51024d568d00f6a046ab6d030262511c91aeb7839260119374c04658d1a28480394464ec919e34638048544bbc8c8011023428e5de4d120803328e9d9511208033950ad993010c2449cd5de15a46ca102667118948ed5732660115148eb7732660115101046759556c11234002451d2b288c00984558d34d5d0,
  0x101c6656092aef2b184022a147c90d91840231168d14f301c4656091aef289ecfa2a62011899184022a917d90d88e69ab2c60114f48eabbba660119100e69ab2260114f41840232568d14f03804650d192848008c0239135d60d008c0232134d5cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55520 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 7, 7, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55521 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55522 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 0, 1, 7, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55523 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 0, 1, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55524 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 1, 7, 7, 5, 2, 0, 1] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55525 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 7, 7, 5, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55526 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 7, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55527 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55528 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 8, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55529 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 0, 8, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (35, 0x4251e82427b411e742084a0903da1981da5220dc65204b39c020944c1546600aa33105519902a8cbc15465c029f15014f8c00a7c50053e32029f16014f8b80a7c4c190d180bcf4f055301025a118104a1e070c03034f8000a7d140a1d24048c4e01879980a7d18033da0008176)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55530 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (2, 0x213f8a13c1b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55531 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (9, 0x18efa304b35184e89502ed01c1660ef0551810554104154c1014e73d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55532 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55533 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 8, 7, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x1c9ed10dc30e8681c6c340d22198731)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55534 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 8, 7, 5, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55535 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55536 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55537 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55538 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55539 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55540 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55541 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 7, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55542 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (36, 0x13446b09a23684d11c0221c8f12c5d4088722c443918221c94110e4d09241d8471578221c90110e4a88872443c28c81e14740f0a3a8861da4402f2a1f14600f8a310805e50402f2c1f14610f0a3287851b03c28d01e146a0f0a3387851983c28da1e146b0f0a3487404043a02001d0102)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55543 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (37, 0x2b2e7b15973e8aa7e146c8d0235c67b1d03a08861db8730b40380d941409378c8a1946f29683646201ae30a8bb4fd0698b802ce84c1594328861d546634322aa44e19152e0c652e86125f82fc63d1552280bb50b45ac97a2aa4521674268acb9fc5650ce2a9f8614c2fe0a049c8431b38278105)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55544 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x1597390d7181c5da7f02b2e741e10800acb9d8553f242fc60c15522d8ed4fe8565cf02a9f8f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55545 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55546 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55547 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 5 19 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (12, 0x21858210c23248615c640c8082118f50d719f882129e40c7ab1fd6a40fe3c9c7d16143d8d5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55548 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55549 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0x9929204b3afb24d487128a39493531244a503229db991a93a48a76e4453b742252809129488916b9448b5c8225284912942c8f49c0453b7912cbb7114ede08a76f444a52e10c3a8114edd88a76f846a4f211cb42114edd48a76f6453b77229dbe9129420894a6044a519)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55550 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55551 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (33, 0x5ed04f272fcd96bbeb8ada0ac4e5f9e272fcb9778424740e7a5c86312945848cc9a74b66e80509ab22c25e195b41a0b5bf2e55e8fa2737d71658424b09c4c3326a32be04415b4198ada0c455e8e02a315814f4d68a5160e51c01c284cb093f73f09ce4884d53cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55552 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55553 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x476909245c4f920c6188f5113476908236ff8918cffc8b3ff1457988a2033950e72dc87111644c64622033990e732687113342b1fe0d716190383ce81bb4e42b247a18f3290ac920839e15424dd620e785905419681bb473f8c0c99f1618cf8b0a82a0c440dda82026eb0fe303c67c55b3f70c79f7d50cf8c18c7b5ec43d31a81e5a0a8f1d05677262e3ab1fd1930b80eac91675648c3ab1fd9a70fe4c985c676c1e03ab2469a70feceac91c74cfd639b1891c90e30e2a8466d630f386a0d9a2a9b4dec6446e4fe831a59b994f190dac62064c2dd31952618d2fbcc1063c6c04863602439ac25f4d404ee61c59630e2c59a70fdccf8aba66c5593362ad1a2a398cf8ab866c55830e2b8194f174c38ae264c2e731988b18715b4c481ba61c56f30e2b71820c88bf06b65f835c),
      (83, 0x2ac991d0376ec4a2a6d5521ec2a4aaf90376f24a28e6541f3fa9f85a94fc2d6a6616252a1ae2909ae546e0ba917112516cb9a4dc48d42dbec917113506977a45c4453e11548ed32f47697823b4bb51da5dc8ed2ef47697623b4bac5dcf8e2ee77338a987a7b85c13dc2de9ee16e4eaf532723a4126e2489458c748b88a26bad0526e24a99597349b893265661136c1d09171154d759f24dc49d32b2d298d4504b811123b4ca51da6788ed338476951259213d1da5408ed2a147694f8861c811da61e8ed30647698623d32091da61a2ed2ee47698723b4c151da6168ed30a47698224dc55d26e29c91713f46340fa5524f128acf293714c49b8a6a4babd11da4268ed211)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55554 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (13, 0xb234ca439a432c5a21560a3a4afa60c5770662bb833559dac27a635156f0fdab3b9f959dcf66f635f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55555 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (70, 0x1b3e35ec3d32d5b5888b636cedaf8076b6ce6c6b38e02dac7b16d9d2cd592706a2ea834f35e9a79b1ace4d7a693b6eb47db5da0e4b4cf64ed6726db33592a198e1dcc25cfc4b27081c31bd9968038caf2446422ed2fb3671938054b983f2643adfb1c5c3d8d3664c5723a6224c4b03ce2187a664bb8ee45cc2639c5669584b9f0964e054b2719259378ce19402c1ca59607078ad369557fedb86e53b4373463afb36d97d9b7cbdf25a5e6ea82daf58179baa8715ac15dc75dae92b857307eab804565bb9c42daf6d16aca406e76f25a7306acf905d0c9c346e63af)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55556 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x828ae779ee7c3c9db71e2a79ab760f17872703b73815dfa768eebbf576e7193b202adc435b2e1ef5775f91d20a5ad5be32cade99806e81faba8157dd30070e8eaec61e998aee3b7d73098ae74df87362e0b9449cdc88b82e3805b710d67b87bb25c0d5d882968c6f8d771c56615bd2db6dd03f16e01c22e60fc5b60ab0da03ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55557 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55558 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g55559 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 1, 1, 0, 3, 0, 0, 8, 7, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (78, 0x5dcf7efa2b8a3465bf0bb9d8614d8bcfa2b8b346605c322e0d42dc1a2ee7d27cd96b3e8ae32163fa42ee7817cd96ec29b17df4571b09e95c84254d4178f021098a3084c4f4b2718421314e1098a5084c5010c388c1ce4e85da5690699e482f2273d60d58e2a9ce9c8eb582f2e3c08121209028e74cfdc7bf46fbe89a90e2a842def5e8386a0f1a2aa19fcd1ca6e4fe931a59d3f2a15206d100fa2b8f31952798d2fc9ec042502048280c2689ac280a01054e2ee7b61773efbe6cb54e2a7e2964df57fe30e9a2a541fcd1c4fd45b731a6893f2a14df6aebcfa2b8e31988f98d39d5f36f7ef8dc817bf76a3d80845eb06baf404b5)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1388
