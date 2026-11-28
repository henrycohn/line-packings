module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0649

private def images : List Nat := [
  0x11006721538b2949b0807c4cb48c00232481456674848854805b8cc130c024e8a7c52261804751519a4c40090e64a8a889c60111064eab3204023a0aa49b20115440a2c339402328814dc680046651449b91030804531d4922000115240a2c3384c3008ea2a5148880331c8a49508b25470d2601142618048d1527a4d02004c521f4989040194c7567133880131489522241006929948bc04408d0732755ca02450c07a88c0110232a0e9d5a022046839949ac48200d0532927808811a6e6522b20292545e869c640564a8bd0d38c80a31538a1e71d140230464cdd095004608c95ba08909543022c239b21228604544742aa93c0438d2caccd0680457a15499a0d008af428d00090c249eaa49a2450c08a88e88e934b1c55980e1d52b848ad3006baa61371804649a6854404b88a0508a9b9871a60c9808a309f4441cc011461468890e33a312e200cb854d2680457a14aa008c119337400e511949a4678d242434062ae0e54994880871a5c91ceab740ad3010f12a8604d848028453c483b6506994203e844ce22800ce51269652465080da1131781a2448c08a88e04cd0680457a1406008a30a2f44a60a28917a1a71d0125122f434e30024a245e869c6241804731519d675341a0115e8500c8101b222a2f338024309092a8c310029a9147c5cc0114614e28a09460110e6467599e917b1454080e31002629148cc4e200c853232a8aa0331048bd52120c02398aa46731d52b740ad3022f9d147608044c8c8101b422a2f65404518517a24031002629127c4483009362a8f8b0145127143ce394154780871a58670804429919562061853aa1cb2d00c30a3343965881c614ea86acae040c29d50d59680718519a1ab2800e30a334356512006728959b228140c06d48e9ac4e0198824e2aa30c400a2a44a8f84848a180f5118e3100262912a46027180ba91934c0c8101b222a8f001861466872ca24008a71a546458071853aa20b280861224c7522b8cdf460d2601140240c29d50f6ac0471853aa20d5b280228c27c910330402490a8beb3a008a309ed4414261011a19d34b6a2448c08a88e6d4d0988097114251804839934d64f5522021c6965666744404b08a854ce9880961146608048214f956151224603d44609460120e62675011c6146886cd624180473151a4ccc1008e42a50ab280228c28bd12128c0221cc8d2624180473152a44483009162a547808c30a3443a6b,
  0x453ea814d86809127d4805c0cc9d14403e2662462442b32016e3300454aa814586702b25122f434e33288014e886be20a38c28cd0d59414618519a1cb2898401a9372d31138c02566c8a562200ce532b34c58023aa23257093448954c08a88e6008aa18517a254011931192b74266855a0115e854c04550c27b5103204024a8a8bda640804849547b55461011999c91be8a2023333123ac94403e2662462200cc42a717d6545100f899891824a201f13312311804551927a63401151119336384c200d2a2d31799020121253ead5008c988c9aba13a4523730ea20044019ca64d31a98801218a93e9180912a980f5118fa30808cccb48c403328823e4a83004550c27c91011804539914ceb2a30807c4cb48c4033288245ea9024c201f132d2311006621517caa64080474152ab40fa28938a1a7182ae30a3343565055c61326882ca0ab0c28cd0e594c400914649ea888803324aa452f78912a900b8198f0119440a6b341e022a8814d8684152abc0438d2c7d5440466662472121f5201703315561011999c91d26a201f133123a89109900b7198251006951898be402328814566719020121253e8d31002439948aa7212215201ab33848955e021e2a63eac2023332d2301152a984d821c284a8b018a9730024426402dc66088033208a3d52008cea28936a20022a55309ed441957101199969188c022a0e9a595]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25960 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25961 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25962 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25963 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x58f5d43072f213392f0c1be7860df382c768e142add099a4a04cd47022bc1a0e0ccd07066803833381a2b3e000b84051416020c5800eb1ce050f650005c28002e340614ea000b92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25964 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (19, 0x79451c507368243a1c10a94187949943ca4c61e52621318a8890b1241098260841541132f10854a043ca4c2084c0f0f292e87588b41082a01b20d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25965 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0xb04cb858265e2a1205)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25966 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2a4179115c3747a7d74384b570b1e94858f4a02c7a4e1839560c1caa860e55026725c18379d0c1bce060de6c306f34163b2a0b1d94858eca02855b645711e209478850bc288ae1b84128de099a49820c5a07e6c4e13351a099a8c8fcd6e822bbf654836322b88e115c3787e6e1a384b5c1c25b08c837fc641bf6320dfe1907008c837e06422ca32115d1908b10c845a06422d63211661908af0c845a46422c6520bc92905e39482f18a01612500b082805831402c289c19c44e0ce326096a12832909825aa4a0ca324002f92001849000c00d15470b1d968d800f48251f20a282b232c8f104a3801062e60831611f9b1081d638c8ae1903d4b652108bb104a3e864364e4128e1190d968fcdc087a96cc3b1b1e0287720e12d906c007c350f83178f938c86cbc6014a62f1f23),
      (6, 0x8251ee142f0922b86d904a3745055d83f4047)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25967 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4086ae2043595021ad2810d674086b320435a0ea7e206d53bd53a70a1d50184ea80b2604c4c3aa02d290b170b228a2a24c1d51260f28906094031029f53842c8a3227d4e193ea70a604ea430261fa74e6f8b228aa9a4e174c29529ed2bd8b228b426314d2c8a33195bb912efb7e75300c3aa02f97911bcb228b0725402392a02255b450b228ce656ee349c0979813b08c098b4901532472bd9108555914ad1a8c6475452b46224142d0e09848404d341880420c4029021aec810d4b4086bc2043530fe00f27f007c3f803d9f45904f695ee7804a83a98081dca0a48cb28e7530022f1a02978cffce49ed47158eb373f4c9b53b30d41b444211533405b099c43403ac48459145e32b77298a0470c09d965e446d2e82120d43354b615ce571fd52c8a2e95c7f58ae3fb0571fd7),
      (61, 0xb32f02373f639d4bff9485a5aa24c654ab51e1b9fb254483ae604eb55429d7aa14e94c09d469d39e14e9ce82614a916e959ab54aca4fa735850ab5d2efb627530055997829b9fc5cea5ffe5e34023927b61791268bc892eb1506f08aef0a55a8fcdcfe326e7f1a36a3289813b04c09d92af17c1578be9abc5f295af642a24c6356bd902a14f8156a46e8c5c39512631195b12550a7468c3d10462e4d1c93da4cad896656c4a418800a0c3ffd062000830ffe4187fea04357d021aba810d5e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25968 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25969 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (57, 0x2829775126638f4faec3ca22a1e51161c25a78a0e6d576a546c139f35f9cd28854a08f695c67b4ae43da5709ed2b887093cc26314422b897104a38c485894084c140420aaaed411d7aff2e45712c1e9f5c0e12d7442a5007b4ae70426081ed2b94f695cc1d621f22b8a88e12d881082a2bb50465c8fde2e47ef5723f763211821908c38c845f46422f83211891908bf0c8462064232a32119828058d9402c7ca01638500b161c25b18ec6c91723f74321b31)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25970 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25971 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (30, 0x13a73b8b74ad06da0b88b0f604587b062c3d8258929f2c494d8547450d729db6c0d9235ce7ed624a5ed40b2b6985f2b282dfd9415bcd13703678d3b3342cdd9a171aca0a8664852fb2429ed8a1b46c70da76286d330c52bd862960c314ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25972 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25973 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 2, 1, 0, 0, 4, 2, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25974 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 3, 4, 2, 1, 0, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25975 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 3, 4, 2, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25976 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 4, 2, 1, 0, 0, 4, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25977 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 2, 1, 0, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25978 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 1, 0, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25979 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x1da1baef32c2c789cfdbb8bd31dc57c4ed0dd6758e34ba42c51cc51dce5008271879a3802a0dbe45cedd0a7c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25980 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (76, 0x8f07a6c78398dda1f6b1e0ecd8f070fc7037d5da1b6ced0d598d8b6dc60dc59da21f2eb1d5a7c0873be03c3df0240317336a75a1b8bb448a5da21f0eb1cf97c0846450d509d68464ed0dda8a0c0bbac7116204def1026f688137e4409bee262b091026f988137c4409bea04920eeb43b87e13233f0991df84c90fc26497e1328bf09949f84ca6fc2654870594c092425f84caafc2658860ed23f0995dd686d2fc26567e132cb94025e14011b080f90838654ba42bf1f84c94fc264e8206a44092421f84c96fc264c8087fc3f09941f84c9aeb422c7f1fb43f0993df6049ce500697d80843e04049ee1f16f51561)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25981 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x968bbc4ac4eaa5626cf2e14a8970ac8cb8540dd66de72b147d9589f43ac644a562ae52e142b958a944b853ca5a4dc93335239589d7cac4db25a2ef8eb18d6758c564c07e165629632e1508970a83cb853da5c29eb2d26e1969371cb45de65a2ef72b13ab9589d73ac62525626d12b136b948ffd4886489da13f12219209209883b42682443b2ced09f7758d044904c26443b35221d97930aed49857664c2bad24130f9007f9c803fd6401fe9200ff19007fc4803fde401fed10178c880bc5c405e3a202f1b021efc810f7ebf05ce9f82e76fc173c7e0b9ebf05d15f82e8f021f017e0ba3394008610137ae90a427e0b9f4087bf9f82e7efc17407e0ba23f05d0df82e83021f00810f7fbf05d09ca003d221d9b910ed0c803fe6401ff5200ffb9007fe3940071c011e4e90a40),
      (14, 0x25c2b292e1506958aba4ac56ea562a552e14f4969372cac4ee25627632b136e968bbecb854125c29e72d26e0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25982 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25983 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 4, 2, 1, 0, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (28, 0x958a88cb853c65a4dd92b1352968bc0cec4e527627333b139a9589aacec4e6e5c2a052e14ef9693714b45dea5627593b13909589b4ce032e2701979380cbb9c065cce032ea681495340b5b9a05aecd02d726c1aeb340b61)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25984 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 1, 0, 0, 4, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25985 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25986 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25987 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25988 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x2ba17b15a16c38e06aac7036ca381ba5482c3fac1a9155c6e3ea25879543532a90d82544b0fa9e6a374c26cca61366d309b2e984d954c26dd898a9fd309b46984db54c26dba613695309b42984d9f4c26ce9f07bdd2829a6841df94425d6a212e5d109756884baf482c2fa212e4d10972a8e22f5400247a385ec510971684161d4002457b84df3dc3e45ee1f26f70f926e8542cf82e16785050dd0a84)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25989 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xb409b25a04d8ed026c5620d4fb106a6d88353ac41aa1620d55b106a9d883546c41aa9620d52b409d45a04ea6d0274f6813a6b409d2d8836bec41b5b620daeb106d858836cac41b636813b6b409dada04ed2cc1b37660d9ab306ccd983672d4386f620dcdb106e7da8710ec41b9d620dd2b50e225883742c41ba34c1765a60bb35305d92982ec74c1776898aa0d305daa982ee74c1774a60bb5d305da6982ed14c1767b20aaed282962841dd94416d4a20b64d105b4e882dab54186aa20b63d105b22882d95400102a20b61d105b0a8415e5400101b409a85a04d4ed026a3681354b0000ed88341ecc19fb620d08b3067e580019ac000cf600068b409cf5a04e82d0273f6813a1a104d0d983602c41b13660d7fb0003ed8001fac823cf420af1a10497d88374ec001035f0a36),
      (8, 0xb50c655a86356a83013541808aa0c19d5060cad026cb681366)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25990 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25991 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25992 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x5742f5aea3689703a24b9a5635c0b162ea3677703a1fc01fa5dc0b14aae37135d0bd5ba8da1dec7c769053b54839fab81d11da908a6d484236a422ab72036dc0b15ed48457764172bd8f8ddfcfd9efe7ed57f3f69bf9d14df0e776f63e3579527fb9a56cdd9306eea3675751b39b81d10dc0e882e695af734adab8162a5c0b14edc5a776c2c2e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25993 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25994 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25995 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0xb81d12dc0b167121a8d890d4aba8d9c5c0e88b0e7e07702c55b811e2dc088e6e041a3820b0fc105886082c4f081945840ca0c10520e082be70415f5820afb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25996 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 6 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25997 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 4, 2, 1, 0, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25998 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 4, 2, 1, 0, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (26, 0x3202b2b93155cc98aace4c543b26274593139cc989a7638273f1c13ab901593c80a82e383f271c1fa38e0fd2c707ea6383f2b1c1fab8e0fd3c707efe303d3b161ef18b0f26c5875462c367f161b078b0d00)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25999 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 4, 2, 1, 0, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0649
