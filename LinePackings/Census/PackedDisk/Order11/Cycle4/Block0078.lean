module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0078

private def images : List Nat := [
  0x100cc222159adc23008c74d2bac046011948a573736157c9020196511006522156cdc62004ca45e95cc0e30a9359531628489008eac4ec1180484aab6bd067428012a6d2a00454846756296004671152ac52c009100119379d4610090755ab4cc0a230468566971840222157b573118048224b6be82200c8855ed5ccc2011d49b5698888032a914bdb211804442ab6be423008ea4d2b6c1b2abe08100cb2a80460912abcf1909100119579d51955ea200466264022848855a77804661152abd3174aad8204032ca0011424426d3bc440190e9d5ab8cdb57c10201965ab60f9204032ca24100aa3e276c9ed94688100cb280881515179e6c6beb19204032ca06cdf0408065940d83e48100cb28044429948cdc60464f5100233120208c8542ad7c848201527c4eda80881494f69e3400806222136adc02184c546697d20dabe48100cb280440290f89db220048332335be8021850755699b00411910aadaf9008814a8f69e2a408c0855ab2be4e01850aaca99b04e01888955ab802067004a9b4a804048019d3595a2400867566b6c0022298e9a6b0300c0111938a56e408c0849ab2be803090a23233ab8c040a506957570082520d06d66e000c2839654cd8e3004464e295d400309d359531642867004a9b4a812804322156be467004464e295d542201948a4ef93280208d09ad2e84848019d5595a25181243da58d11212806855a57a8440399349e34010c27326b4c6824008674e2b6d4480188aa45ed90082321547c66c201cc81a4ba20440328e3417240a5012006755656bab34b08011a0b01048332938bd40100c454a2f6a0002314243e5030940219126be34201d062aa79a04e9d530200c25308063aaa99e28142467004aab4a80104833aab9c580208c8955af8a8119a5c40184a60082321526be34508043224d7c69375530200c25300612912795b580940311934c5f42015411a0d9a5c60090a23233ab840341c4626745008a151913a66e008062224f6ae000090033a2b2b480120cc9ae2fa0040219d34adb0010c27526b4c5867004cace292ac04309948ad2f942424008cabcea01102549ed3c6934d22c2004672c1222846756296380c252091ae460104a342ad9a5c01114e84d35698101200464de751a0ea004a9b4a87269361002341734d62c2004672c04128ceab6698880a2224f3b6b0928041221569dea90082442ad3bd5212004756276398021a1592c69,
  0x1046539949a60402a8261a0e4ce905cdae308044800450986839331200482a5579d938556e69802416b09adcd300482d2135b9a600905041736b8c20113582e6d71840226b19adcd300482900ca094893cf19d22b734c0120a2019c442a926c2935c5ae30804480023118a9452e0104862a5489df1acd6e69802414119adcd300482ceab8b5c6100890088c41a159adc01114643a936c0135c5ae30804482715b9a600905000805090f834c0208ca64ab14b8801194c956297000b8b5c610089000002090d72cc02284864a34719d49456c30804488c06388884a8a04dd15b0c2011220188863a748a9d1a4d6c308044808a11a4c8d1e80100a608ce849137d22b618402268e9456c308044a880650487ca06a3a335b0c20112001046532327a1d1a4d8b30048289860388884a8a008cc251527a622200c863a935c4041190c5424fa00861310a942ae12080519d3a45957466c598024140e8cd8b300482c5d3ab16600905a3a3362cc0120a24181022a547b004309885524f80082329cca4533000041291069de24101033ab35b0044094664a91700023118a93d31010c2522159b5c40090c54a913bc041194c955e98900612910acdae01142919948a5c030984722505d4040284c341c99814460a8893cf1011426225489de09ba2c598024163474d8b300482d24e8b16600905951d162cc0120b48ba6c59802415f3a458b3004828004128cc9452e008c4621d49ae040284c44a913be8f9c58b300482800000888734ea000005b0c201120208d262910abc04309c85325580088140cc54a8e122140119379d4022a42442ad3bcc01208ca466b73004508d0acd2e4095201a15695e23008e8556d920403388a946ad440cea004a9b4a880912019d5595a610088855ab9b8002284674e2960880329127b6b0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3120 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3121 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x4d204052a03131fdb0946cc04450902025810f9772809a45c0e54441c817c082b5000184601d1610026938013483809251c04d25e1a0c8a01348a0659ca819031216707a0ab6f784808dc20add000624d074581809a4ec04d21402494b0640bb82969c010689c072a30003127814a80004929800624e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3122 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3123 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (37, 0x6243db30b174958aca0bef0785d615b2d9c75145cac0b115fc5405f72b0864950107ca40c725172cb273d119362cac94d0b44a6861242b0a91875e88c87d0452b4921840310c2020821f883f729a1ec5950e9f35c70e37e365d1318b2be8d5c57c6496f631658a17005b0b64588541eec2900c6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3124 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0x752ce7381724129e0f5388af0453a164d85b6a64cedc1d16088772bd3e9ffa1bce34cd70cb67855b90e40bda5dc76d283b20775a99312d4903a2c1924212e0e8b0a0cb395a4015191e07228d112345b36822410e4eeb5f087717b3ea5e198967281d16028571e7379c53a09c5c500cc927e017c3287749f52f08f402bc726538379c669a1e7c4f0ab767265213bad841d4a410c4b24a7265823817271bce280daf99a6b8677343ce599848f0ca1ede220b81)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3125 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 4 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x3048b957e460ebc165a5d91eeae47bd1322cae991558519188a8c8c3d464620b725295a80f92cc07f16603f6b301fd2b07832c454955c0360ad0a86550ad82a4553d522b50a600395205f028c7e754001d69e0cea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3126 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3127 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0xce173165871e33898d59c2e6ef52875790d44b450ca59c4c6ef0699568a18dbbd0ad5dec3eace263867131b3b15a75d4195ae6010c7486a0b980949a2c4b8d1433d72201d3897461c10ec8df40cc628048b703ec192165ada286e6c2cc33458955aeb25ed5121f699175b2c3a15a2394cce1730661031b1c7c998e3e4acb0e83648598b1c7c858a0128c20a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3128 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x1073828790d44440b9e20e704d132b1b88173643e19561a80770a39a9842add41ce0a60e704f042bc281013cc004961fc157afd123e7d85bd3e48c21f24626f60b89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3129 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3130 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x1d44f19150e5c8a870b4585b762c4bbb150e6e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3131 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3132 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3133 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3134 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3135 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3136 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3137 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3138 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3139 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3140 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3141 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3142 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3143 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 1, 0, 0, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x4742dda341721191348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3144 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3145 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3146 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x11f910a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3147 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x2543e43290094938598c904cb6443e4521910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3148 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x27e1d07321f9d9e05f04e803ae7229c93613129a00c84b07e7a583f412c1f9f960fd0cc07e56643f47321fa2980fca4b87e5a4826632c1fa4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3149 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3150 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3151 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x1561f99ab0fcbd707e72b03f4b561f9aad00c8d607e9aac3f37551a82a907e2d4448229f2243430b88a607acd303b6a961ecd490042a30568d104d22861721400b76)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3152 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0x5a87e62d217b3670b22b2053ed8c2a1ec0150f5e0ce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3153 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3154 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3155 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x6144cc70a262585132dc18fca6042f82fe03217c0b31bd8fd1dec7e92f01d077700ebba8f90dd47c8ae63f2b731f96b78fd0dbc7e7ede3f416f1f9eb78fd15c05392de3f3b6c0094)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3156 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 3 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x186910b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3157 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3158 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x37e8677b24852de0a5b6b5213b78640dbb484ada242bec121235e091db800e5da242c6d12167609093b0484bd824256dce26b6890b5ad484fd6a4286c92137609099af0490d78247eb5214b1a1cd9aa4817d5240c6a9204754902da931ecd1a404699203b4850f5a3480dd08047e78b8eb3890259a048ccca406634a7ff2c5d95952836c98245e40122b1d22c14412e4a2171de3439e316541589916b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g3159 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 0, 2, 1, 0, 0, 1, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0078
