module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0452

private def images : List Nat := [
  0x1222550cd921c205144620ef9400a8808c14dc64009271a0c1a6aa8504e3026c2256604048911f453004ab8d060d33500925090c3c68e302a24408f929840444aa19b243800988ce2360853089752605c0c2012623394d822801548a91931638062204a945f46b266200548214f20192a45433bd0ea988013248544809d19150cef4246eace0b019a55504401a707312404d948a8677a00c8ca8f20cea456009184d521e593450302aa2393568a0604d447240d140c09a88e4d142200d383989ac808119ae82cb2a0102335d0595808caaf20cea4446c9d1c90196560232a3c833a900a10c24325072c15128887c24d38011649e419d489b0c400a90429e064655790675200e9b29120cea455c62004c9215189d92a29e0120ae818801328854e4d32040a388a89a6c1008ea291050095932033bd111a67472c06696634d62e580cd28a6e200c8a3150051823389382140ac4466126e42814988ce2360852ab1011829b8c890814411ec544e204ccea113162a14138c09a88c4800e11a046c90a011c23414d9228204d10a90ef53002911543262c72c709d5c9011876112e9d40b8184603a50a88ad42994310029410a78082a38cc5c26962a60238558190031102541f49344054914315b071a082004ea2993742a0230d35090020a06439b2aac485180484d8ea9a0e10088a315244850302ac23968a0a060498472c40442543156e642a6408126114f2023454d834b8c205208918ab73215138c09a88c49a120090ea288c3398201214522424480682aae2308e9a994045023120e532809a0462322aa480f408cc7188015248545546008e14e06448c0a204f62a2530050921c56d562530c0222ae84aab93a06608044c90281815611cb448ca1028e232202384a61a34448046095433e4880806941c82b68a940c81028c229e2838803228c5480c988ce2560850291119849b90a03aa23408d9215033040249ea4508c4ba7502e0615186200528214f55220230537190c00a8e344ab9a54c9808e156064298e01202ac8c830094732035c900351d0910696280693a1520d2c551c62004c9215114814411ec544e063846812b242a12138c0aa88c4d2027181351189ac04e3026a23120809c604d4462402999d42262c50053442a43bd4c33a640099042a8684c80131e8551e0241029b0cbab004838d250914549e8854456980a01208149c66d60242880938cca40047205361975,
  0x289593e033b50030a8e830ab9a5c0240c2ac90d582b1649e419d4871a040099242a90121c60514464ccc9880475148830d0200547a15212a860111363a0834142049c46504e990064518a8404a7181449192819c81024c22a8f121440520664d4243080a40ce98a15200ca4b9929009040aae32da0a3846811b2429e024902ab0d05c80482055619cb85412309aa43cb2a888032a0e625b2140c0aa88e48dd0aa64b019a5a08135122e624e09c59479067522a0246697ac676d0048cd2f58ced1cdd54c160334a0ab846811b2429519808c155c642a6c011c2ac0c881904009d453272102b032d8e496a204e065b1c928275119c46c10a012023494d7a284046557a8676a040848cd42cafa4906508147119101a424508f8a98a04184750679a00374d30580cd28d709d5c901187102b03350b2be48130c02426b755c6608048514890e2c9d1c9019651a5d59c160334ab1c2a99340679406a891223e2a600d4509048cd8e89d949a9e0120a024c4aa19ed441c09b089a9c6b80aa83008e92991a2a2023053719003110254a347b5237526c8808a3808e408ca6c25430270754456a150a89c604d844ac029b88c32eb040815822462adcc012461218b83a84625d498170308488100654dcca552c83892100cb838923028a121b240a06055c45b6064100274d4caa850200d44b99201a4a12091a31d58026e2254c38c049894c33e888380a818542a24c01aae848834b140140803292e64ab0138c09b0895d202718136112b01a024488fa298203a46820ada2a12138c0ab089580d5742641a58a00a4a450878b1c05300470a70320048a99413e4831815711901ae48121e0349558118035448811f253040ac0ce415b254ea08b889530e3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18080 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 0, 6, 3, 1, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x1e59ba0f2cde079d1e03cb3681a5d0e0b0bf905860702153b40cafd80537ee028cd300832a80212040108f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18081 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 6, 3, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18082 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18083 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 0, 0, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18084 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 0, 0, 6, 3, 1, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18085 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3b43ef1d21eece6bdf070840437c3ba9b61ebcd46790683fa9341fd518cf5ccce6294633d24319e91990c020c67a44633d2130a5e1971c6fcbc5f865e3ffd2e394c969d6e4b4eb70587c1c2b2e899597440acba22565d142b2e8a954cb64aa875a3e402317ad6b0bd6c005eb6102f5af815b94d0bd6aec5eb5d42b729814be5414dc108a6e0b84d717b28459513a07209b0f324b8ea324c4c7926220c8d1440447cd72138b4109c60c824dfa3e46f21f229c0f056c0761f883b0fc20e8abe0e42a186e2b9834342719ae5c0c4a9244eaa482f5a991611888adcac056e5962755b715b9578adcb2852f954297cae13ab4d091e88c44e8cc22746710a1c707858b02e7ae4173d7b0e8abf86d17d4327a0a193d060da2f986d17d0327a08173d340b9e99854102c245520112a3b),
      (16, 0x44c2e1a261714e904de5e2ced43ae59a0ca934bc5f7a85675c419520a012744fee57e7c5ee13cc22d9da1310f50ab27987c4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18086 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x2584b70c67546933a88499d44a50a1a526750e9100f6319d4623cd12d1a5d928b287d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18087 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (51, 0x8509706252d02f5a8f29b810085097442993eb72c5a5a04d48bd6998a6e008b144af590c7dac5343cbc5ee65e3f4e2d3a64961ef38aa63e25542742aa6538bd6af45eb5d853704329b82eabdfd255efe90af7f4a57bfa5ab51f355aa01aaa51d054143d2892044aa63d8a4480d532404289205d48901ca2481851240b2803d993e1e569d0a7d4d87cf8c4a5a532b4ea2f5a904cad3614dc084a6e01e21425e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18088 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18089 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (85, 0x5e2c8c6c35a4b84b230bc5ee0d86b6e70964ab899ec5b0d598d86b486c35a3b61aafdb0d638d86b1a39afb1361ae01b0d6c8d86b7f6ea27c37534cdba9a685e2f6e6c289e384b251b0a1d2d8511b6c288d3614531b0a296de3c466ea69ab3d4ea59ea754cf53a667a9d3b3d4ea1b0a344da423d6c28f6358e891ac7446d442290f0b0db3545059aa224cf52e966a884b35444da0a726d209aa6829c82c863f1a0a722cd513c66a8a5b3d4bd19aa1e0cd50f167a97933d4bcd9aa1de1d157966a88e33d4bc19ea5dccd511a65827c0c4e6958ea504c83a1c63a941b154a2062734cbe16cd5f0b673085b198030bec01860600c33b0061858030d0c018695f0b652f03bb1762a1cb80102)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18090 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18091 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x7c342ebddf669eab2f294286d762cbda4403a10ecd0e8f326b46976f22ca1ede4c49cf1625577ac97a50a1b9d8b30ceb00c674b2ecb9cb63d1a5dbee52859)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18092 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x9ac17f0ce0ce22ecc585536dd992f92cc9962c5ecafc2b79ca17b2b3c9ddd8c52f892536d0d26b8bacc240709b0f252e901a96c74111a192888f99c42710d21388c0f8de3c782b483b123b1d891c07452147216fe3716861a19e78bd94e45eca6c2f651f15bcf18ade7c05eca542b79e215bcf78a5f13452f8aa536ce9123d12889d1b044e8da2136d695c41e4ae20f45ecb4e2f65a61e0ad18ec49107217063b1b612f25bdc19f35e50ba262f658a17b2bec9dca689ae2bf258b2a9138df8ec48f85eca692056e915bcf9479d120e635885e4b7c1d8daf470178e36fb7d1b7dc00e8a45419f1ba32fb71175ad88aa37844df969fcb2eb105c8887a6a64341bfa1507fb0987ac1d8920c19f38603059d0559db819fe1c060af9fcb3043444707e1fb9bec199c24552a3125c6),
      (38, 0x1130b888985c744c2e4178b16e8eca6a7f79eba23b3a9e61b68ff14184685f739af28cc9910a648afd433616993177d050f7a7afb7e67314d47a185cfd7858c860188f62469ebedccee1044ce62f4733a0f2f1f854e0bc366c55f50182ca4192e29792df60cf99c5e3f0b833e54c19f12a0cf7453582fd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18093 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18094 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (88, 0x2f162d1fde75db0d580d86b1f6c358f1cd7ce264ba6d323db26c28a7dbd4e4db0d8c2d86be96c3619361b289b0a34eda42416c28f89cce870bc7e10d86bea399f75b61b28cbc7e0eda423b6c28f93849941c24c9ed4422cb606c1d85b41866cd216b6e4bb43fb3da1fdcaacdba8d209b7ab36e35606466acdc03547bceb43fa5c19f18ed0fe8567668914be23d3e003e98e3201d14828832540a5f152c8f7a510705db10360585b416b44c8b5f68e580c15ed7605f6b44c88d209b8ab36e3d606462acdc05547c1c15c510419f2d69f001d5365d7a8bc46d3e003698e3403b12341a137a8ade7b696adf310705c7d83318c496e44291d0b7264458a48215523b4624b743c12145f0b6daf85b72921974b80108)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18095 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18096 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18097 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (38, 0x2fcd7697e6bb2bf35c4dcc709f082e0b841704c20b81ded9af2f2f21c214225c12aa65e5e44700aa757b66a1bf3708ac8644afa2cd7711261bdb3655ed9b0ef6cd5c2b6df7bdb35d0adb7d452f6c379790dbbc2fa0ae1826d10dc2214366ba8f408adb79856dbc8297b5fb98e128dc52f86e297b711260)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18098 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18099 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x31ca7378c398267a97633544359ea5ceb219130da2f885cf4bf0ccb298b520ec43d766105d67082eaf841758c332ca86d1a1052f69a371487)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18100 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 6, 3, 1, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18101 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18102 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0x19a18a4cd1b4ee704e6f34c2e1985cfacb8bec65cd4372a28ee9b121dc98a13e4c5507222113910fed)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18103 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 6, 4, 2, 0, 0, 6, 3, 1, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0x6bd09db647925b016d8d7a1db8bd94f85eca6e2b79ecd7a1daeb4f347545209067ccdd497274c96c205ecb042b79cbd3ac92e9219df3c7141a20f6f1d891e0e42e045eca702f6521d0aadd8ade7c73c719a371684)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18104 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 6, 4, 2, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18105 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 4, 2, 0, 0, 6, 3, 1, 0, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x6bcc8636c3f81b420d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18106 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 0, 6, 3, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18107 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 6, 3, 1, 0, 1] 8 190 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x3ca8541e556a0d2e5a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18108 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 6, 3, 1, 0, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18109 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 3, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18110 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 0, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18111 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 6, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18112 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 6, 3, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18113 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 6, 3, 1, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18114 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 6, 3, 1, 0, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18115 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18116 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 6, 3, 1, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18117 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 6, 3, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18118 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 6, 3, 1, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g18119 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 6, 3, 1, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0452
