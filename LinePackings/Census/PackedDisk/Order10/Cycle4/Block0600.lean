module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0600

private def images : List Nat := [
  0x100d25110e64402540c82324f019c81022c2280812a0e019a50008e3098a440714be4c2acc0100d25120e6240e988d0625659808e3098a440128114f434e3049e244147694cc9880472d319c5e0225a71ae517808969c6b64e20225e71ad06828409388c8090d3024a238cc9880472551619c400a6b440727a62c3a880300537110a64502540c09308e8090e3024a231c0240c262912510136384682606720409b08a028916484879cd162dd3011230288e6484889c48818049b54f0114c30a50438509100643dab142440190d72c04538c264910331c201269545cc9880482547638cb9c0024154813e50019a533a6400a2b434cc888049a54f64a22011c951d440464c119c95100f848466254813250019e513a6401a0d5a44e9900682d89042461214f6960403e4a1198904e2233989595e024902530d003e445450d38c527808c51e29031d2510d048dcc9880482d279008f4094c340137119132d23849a01216579d4243080940ce900904094c339d032d92009050114e30a50435c40266c30951700938198a1214243880940cd0090c2020e32c0023d02530d0011503099243c0024102530ce1180d4414474dd362cd0011235008f40a4c3414024102930ce139060126d5400c21848829d35cc4e302082323302cc26110e1a62f930ab30232130c07208a102066488a7a403825ec3a8800444c301c8229237ce2c3a88048df1930ea20080649513392348e2b9b8ec200805424f331232018a944ce48d92310028ad0e7198b84c0448dc662e710112373260226271add3320408b08a69df09286920002240ce5326901053719488350253e12011873400d409c454e12680ce415639b6077a8a81004803606511d301888129cc945c66221301163010ca1218e84c485180493d914404e3024a23040419d022a4d936077a8a8100d003502711520088e3310a9440414586521d348e517b0ea200809414f331237480b30984441d312cc08208c74c4c302082292383e4c3a8802024a83ccc48e33130c07208a2014f9404869c8054592121e789e6d7a869201e78b64a1a4802014e6484889c4803d44819932014c9404879c4803d4481992740c81026c2280413d4861a13,
  0x1c813671019657204a84c06694045204693d917204d84c065944883080938cb1220a2026e3300453d02930d00115040a4c3384034104731523398b9c40448cd262e2f011233498b7440448cce62e13011230288f9404869d8e9808989c6b4094f3024c240f28b5ea1a4803be2d92869200f27b60a1a480819ca1024c224c014d848214f3398884c0458dc6810029ad0d0288c9404879e50680ce41563018519308872cc013984821525008811a4c745b281dea2a040018536388882c4602e0e4119330051611c854980240c29290f6008e30a4a442481360e019650204d83806595e813650019658204d9b8065940403e0a11989100d2411cc5440813d50019a5010115304672402438c08288c100937190a64400240c26290f300507110a64c023288863a137c9a78a8a81004024106531d3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24000 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24001 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 4, 0, 4, 2, 0, 0, 3, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x1aad82404a8c167de02cfc01aad3c355a7c6ab500d569820253c355a648094e0089ac0392802427287d1f509cbee1213963e8fbc4e5f78909c91e3f14272fc0484e90909d31213a239522454b9a8e9733152e683a5cc474b990e548714474e3669d0511978d6ea519b4943178cc5ed0f8b08aa12138c2a5dc44e5360909c514474c2729b4484e70909cd11076e2001e43c20f8743cb0e879a1b05c4360ac8603af0b00d81601c82a03d83c712068d980f1e442603a0441e104188211079416175820c440585de0830e41061981c114010dde0f19f01a32082c2ea04187e0b0bb81061b020c320382260227a0025f8004bef0097dc012fd4025fa004bf30217a4021ba8085e88089e30097d4012fa4025f6004beb),
      (80, 0x2e07885c0f14b41d91604f32c09ea561790ac2f295007d2909d80f1c4c1e38a03c715068d9e0d1b401a3688346d2068da6021b309a39f93473e288d044f1dc89e3b993c774268e784d1cf49a39d9090c32129503e8fac8096412e58f08949e11294c848611094a71f47e0404aa88b50e02cb430596904252906ab598d56b41ca93c355b1c6ab641012a4059f7a0b3f046ab518d56a41aad4a404a7c8094e9206c2078cfa0f19f81e33f83464a068c960d19301a32683464e068c9e4717f48e2ff11c5ff2121824252987d1f49012a922d4360b2d08165a39094a31aad58355ab472a4e0d56c0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24002 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 2, 0, 0, 3, 5, 4, 1] 8 46 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (11, 0x6f00c0d80049ac4ef3589e2680eecce0051940763280ee630018c189197f0ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24003 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 2, 0, 0, 3, 5, 4, 1] 5 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24004 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 1, 4, 2, 0, 0, 3, 5, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24005 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 2, 0, 0, 3, 5, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24006 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 2, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24007 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 0, 3, 5, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24008 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 5, 2, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0xea3b01dd49b3ba934775208eea3f1d479a39969471297ce65b59c4af4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24009 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 5, 2, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24010 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 2, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24011 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 5, 2, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x2217c8442d72885ad50c08ba1811843025085761900954a15d70402554826cf9009641fb17c3f62fa7ec61cf41799f71dc3d05e87dc774f41839e71cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24012 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 5, 2, 0, 0, 3, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (91, 0x8c36d16cb88230e5f5b2e228c397510c24a2184a40254e885b6110b6ca012a85b2d028c39796cb40230e605d1618ba3ce1707732216d5402588b659e918858ad9675462172b538896631b2d4e195a9c3aaa259958a282a89625628bcac5159544a5ab1449551294ac513558a25acc6c254a53aa94a7d52950ac093e5711c08f4c55544a4ab144c562894aa25015294e2a529e54a540a620654c1e6a901595012baa2256d404af274cbe4f92ce9d333d36596264847461ccc932d9d0aec3a30e644996cc96650d0aec42012ab4a30bc8575c900956215d71461cca932da918733a4cb694621c68b2b451657fa4092147a628826c3d0096ba09b2e4621a08b2b3d1887122cad0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24013 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 2, 0, 0, 3, 5, 4, 1] 5 11 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x16cb36a30e615b2cd28c43018a030b1420e461cd2932da118872a2cace5b2cdcb659ad8403d3080a86025b08c398d7c88b2310c75e03da7dc77d781521e71d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24014 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 2, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24015 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 2, 0, 0, 3, 5, 4, 1] 9 511 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0xc91a399235532c1c339966ac70b58e659b1ccb5a3996a4c91a198e16a9c4a453894d47129dce65a11ccb4338949e732d2ce65a61c4a603996a67129e4e65b01c4a7e3996d8712bdce65a39ccb483894a6732d34e65a71c4a613996c2712a30e65b71c4b06)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24016 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 2, 0, 0, 3, 5, 4, 1] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24017 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 2, 0, 0, 3, 5, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24018 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 2, 0, 0, 3, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24019 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 5, 2, 0, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24020 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 4, 0, 5, 5, 2, 0, 0, 3, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x561f80ac3ef152951ab0fb554a54acc3f7d6a7232d4e495a9c8eb539096a720340cbe789658b533a5da4ad3a89087715feed259dd4490ba175e6fa598d045a59d26a36c6a76d8d4cdb1cf9b01e5ab1b9371cd76ac6e45be96538292c6822cece9359b630eb6c61b73b1f0ac6e89cac72b958e671bef4ac6e7928c31ab1b8d4a2fa0945f45af4f8ab1b8b563706d7a7c158dc0b7d2d270525ed045a19d2692b1b7e6fa59cd045a99d26833076c660ed4cc1e39983c63307506e1630d34365a0667b4118d6749a6d8211db649b36c9356d9d10d8205d1e989ab1b8c5c1dbeb83b81af4f7ab1b8a563704d7a7b958dc034d0d26ad6e6d046319d268ab1b7d69a1a8d046399d267b30f2a661e50cc3f89987f0330eaa),
      (84, 0x68299cdb2499b673ead971e68297ab65c75a0a5f36c61a6d8d40f50169b639d2d97256fa596b65c91b6354b6c73f5b2e4edf4b256cb9336c61e792058886145e48372216db5b2d16df4b456cb452d96896fa59ab65a21983b5b3078d660e9eba2c2da686c2d97136d9270db3a257076ea216da5b2d0ad343456cb422d968369a1a6b65a0998794b30fe1661d52db249d604712d4e506d924ab538f56a72a2d4e3b5a9ca2db1865b634fad4e3a5a9c9edb1aa16a71a2d4e375a9c98ac3f2d587ea2b0fcf561f88ac3f21587e32b0fc1561f7aa94a91587db2a52a6660f16db24e56049d2d4e4e6d926eac3f0d587e3ab0fc5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24021 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 5, 2, 0, 0, 3, 5, 4, 1] 6 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x5a89b4b51361400982d44d650025f1700656a26a2801315a8996a004a56a26846f0e28a61f911c4f22987c43b1437ce2411904096a2072d44088b8026b5134940096ad44db5a89c4b513822987bc3b1427ce23f1209e62413d44827f80b588fe685d58dcc405ac57f3430ac6e2602d633f9a1956371111c86e1d91bc3721b85848d0b091e16120c231dc8463bb08c77d6cb3937d2cf5b2ce2cc1e196cb3834d0d65b2cdecc3f618a029b141ef8130b1026159be9684098596822d702615d983c2b30784660e9707a95158dbb34d0d7705752d046419d267330fd7661faccc3a9a0a0fc41420081312702625a04c4a37d2d381312f02625602d303f9a2b5636f4d34355c15c7bf23fa7d62eaf9c5e5ed8e63db1d1),
      (15, 0x119040e2e00e47402e8e805b17008a2e011c740288b8014b5103d6a204ad44d550025cb513756a271ad44e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24022 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 2, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24023 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 5, 2, 0, 0, 3, 5, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (93, 0x52c68ca78d1b4d1a0a9237a52c6a2a48deadb18728e037ce50de9c9885202cdd960e8ce96b5a2cb0939438672622c80b396385bd3a5ae6876634e4c408f1489375a4e3c5234d476b660f1f33043d983a8d046699f8cd53d187d7076f4e4c3a9016b8c70b7674be4356b209c986f1e29a66eb48c78a6b9a9e52cc3f8e660874ace9b919371202cc8ef1e048c9b9901668778efe464e0c80b59983f172609fe4c13d49827997013b2e02665c04c49452c9193772514ae464de4945299193872d2f563c5244a1736660f0ecc1d325a5edc78a70705750cc3f665674f48c9bd8f148f285dca464e2478a6e3bc7432609da4c13ac9852991937d2514a2464e3c80b3b90167b202d7a3c525c78a74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24024 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 2, 0, 0, 3, 5, 4, 1] 6 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x4480dd8901bd12037ea00625400c7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24025 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 2, 0, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24026 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 2, 0, 0, 3, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (34, 0x2b600956c01a550269580e995408d5603aaab007d56012ab6008aa8119ac07c356053aac0bf5542eeaa85df530796aa16ed542dea983a3550bceaa17a54c1edab00c1560836aa18154c245ab00a55607baaa185554307a9857b530a92aa18454c2ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24027 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 5, 2, 0, 0, 3, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0xb0800761003ac2002d84002b08010aa04795409daa8128550270aa04615408a2a810faf873b6100015408baa811355021d5f0e72ba03e5740b2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24028 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 5, 2, 0, 0, 3, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24029 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 0, 3, 5, 4, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24030 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 0, 3, 5, 4, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24031 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 3, 5, 4, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24032 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24033 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24034 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24035 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 2, 0, 0, 1, 0, 3, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24036 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 2, 0, 0, 1, 0, 3, 5, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24037 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 3, 5, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24038 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 3, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g24039 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 1, 0, 3, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0600
