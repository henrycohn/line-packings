module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0707

private def images : List Nat := [
  0x339020424c22a891d271730ea20048200d2539948890401a8c83a6b54c04608c9aba067100262a0895448200ca641d49d226748404b08a0110234dca65232a808a309ed44255011461360874aa2440c07a88c011e814eac34160249027d58682e500090c23a8a3d220228464cd8e0120814e8c33960218489b950ab4043090e82a556ac4e3027441191981c612ea4441a0038c25cc88834027180b9a08c8804c302324114f3be71a3145408034d233638ab30004a31538a1e71b6a2448c08a88e8544a9180f61128140c06d54474eb164d2021c6b7384b30275411917020612ea4449b4038c25cc88836a27180b9a08c8d04e3017341191a098604648229f3130c08d10453dc62004c54112ab0c400a2a72255809c602ea82326e3204084984551c261813a208a889460120ea3133338024309582a428100663aab4cc50200ca655c9989c033144acd3115006628938a5ee3100262a48a46662004c541147c4c400a8a7224d4484aa1811611d332040ac18453ea6408109308a7b642450c08a88e699420566e2262d32840a4dc44c5a65080fac0899c2666d4404b88a7300451851a2255049447c4cc48c120114613da880a80331047c950048045184d821cd140c09d14472450019ca24d2ca3c52301b551209330402410f54aa251804732299d640a288f899891b0c400a8a8224f699020564e22a2d32040951c45441375562324ad80900339448559313806620938aa82a00cc4122f54a428180daa88e4c2a674c405a48c919020368e22a30a8912301ea230101224603d44600c8101b27115112004538d2a32225008c81a5472450019ca24aac4d22c9a40438d6e6188014d50451e0310028a9c8934d00090c23e4aa3c14512333312313d12a80878a986608047224a85448019ca2428c989460110e8b29379e919a983490027100642a2c9540c119c442eb0940c8102b26114f84848a180f5118e055844cc4a89e0271813a288c4c0c8102546114f019020424c229e2418049b20aa3c483008e649548808c30a34521d39b4d0a80457a14ca008a30a2f448d00090c2564a7b666850404b88a650045184f92200251cc9c50a38db41224604544709460120ea3269850489180f51186608048228a93d4261011a20ce98946012ae932299c4cea080961150999d41012c2280481853aa90f6808e30a745220d140803214e64aa2700cc41234548543008e6215288a860122c42a4f,
  0xca200549410d7cc04550c27b510a808a908c98b1d101154309b243aa24424603d4465004548c27b510a008a9184d821c082046acd8e596a2442603156e6194400a927220d9008aa08c98b1c251006951cc8a6a022a481458670a8e30173411911518604648229e261006951cb8a4c40090e64a8a898801228c8494f320402560c549f5122132016e3304401992552297cc801228c741479090fa900b8198a12235201b233846011d28552b6980244a0ea288c8d5c402662335623008e442755b642442a40356674848854805b8cc1180464a154b97071804acd4c48d4023a8814e06681d49ac46495b033a159880961140711951192b84a334900fa184a68a12aac062a5cc008ceaa8936a2060095583a6923000232681456671840229d0a490d1180462213ab96022a55309ed44208100959314f3c68c20133119cb50912a900f69a000119240a2e32c44019904524a78046651449b910008cea2893821a2200ce92a146265461009888ce588c022a8e84989010024498e828f1a28807c8c243448955e021e2a6008a954c26c10e6514404646121e08399311935596925100f818486a804651029b8d050912a900d819c00115240a2c338024426402dc66194400a74821af7808caa05359a0f1225520170331e022a8814d8684c487d4805c0cc328801468e449b40119340a2b33a4023288145c65894401ab2732299008aa2051619d3122142016e33123ace2e61d44010145323333923]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28280 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 5, 6, 4, 2, 0, 4, 2, 1] 8 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x216f2010b890307360102c64061cd8010b88)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28281 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 4, 2, 0, 4, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28282 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 5, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28283 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 5, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28284 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 4, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28285 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28286 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (8, 0x509980284bf0101ce608121b04090f020487c101f36080f9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28287 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x274acf09328b09104f83a32301b252c11935508143b03c73a41d18fa0d929c05c8c802e46e60c3b1c071bcb0658e5c2e6ad812651c093291850ad3024ca3a115a7b061e83838e5441c697c0c3a8a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28288 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 4 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (7, 0xac56a45a1eec2b15b61405bc8a02de85014fc280b82)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28289 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28290 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28291 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28292 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3725991b92cd8d896e24f4b81358cec8ac31841876440c3b21061d8f830ec806045440e37901700e613cc178884ffc68596c27982c090c4cc48625037366020ac9d0fdf998bc9dba3c0cce3308b49902bec9e819a232b11292fa213d0320bc97aa24311f1b9b2f0d58ee8c6ed445e4c73158872865909c328a466376a0303ee91793b44ba6aa85b03562c026695c49409e60c4553d96168578050ad2c467426523ef028c0bc13cc1749a0516335c0c1ba0438cd702c187d824b2b740f15b9920c24c90612447153e2389600e0bc9c88500c4259491c1793078aef03c570637408620ac808fdf98860604a3c0f7c1d87780e0ac6c46562a335d7f1c158d0e0a23c3c56c23740801ab1d98cd75f8605a902b111a061e8b830f458187a280c3d15181813038e5345c05982e028a),
      (36, 0x3eb5690dd0244fad5a60c3ec3061cff9e96ef86e81207d6ad0061e859e8f284f4b7f83736693cbdf51e5efb0ec4d441e2b6d24184b120c2549061284425523914ac1c8a564ea4160751f932212a59c8a568ea40c472295b389f351b12a10187d84713e87389f311b129e09e7e366e4b38)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28293 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x43267088143cd22a552797be848a82f9e5efacc6ea48a020a143267188143c83c530e7229893914c41c8a630e4531472298b3914c7a787d943c531a72298e36254c13cfc653aa78e9b40d43625ef264a2d04e95b0274adb13a56a09d2b592efeac3563d431bb50a5dfd48bc9dce5e4c791220a009104d522a0bc91505c11935608c984cc6ed3e51817927982e13d03252850021e2995432673a48acb840a1f82050f910287d08143f4606062302d570f1ce9878e72122a5509152a6472b5aa315b251092548e56a2472b55a315b0114af6e86488133063196c07fc66b6383724a719ad8da2124ac8e2a70040c2243244d96c08209061944830c9241864210a5b10852d684296a4214b68788214c812508201b224186187888409061844830c1238a9ca00237c3c44027e018c),
      (26, 0x4e9590274ac713a562aa56f6c7efdc05e4ee61220a509104e522a0aea725541fbf6a13cc16c3c53661e299c4326740c0cde040a1e82050f5181818078e7843c73a09152a452247ba8905103c53581e39dc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28294 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28295 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (85, 0x274acc13a565b34608d9cfd56c5713559a59e89104fd22a0bacd18176589f2b2494a8464d50c5713458944d88143b440a1dcac28bf0f1ce8a454a9d9a3010cb13e364929b9748c54ba46c80c3b1e061d8eab087341c6f300e37970cb1c6315c55566967c5d354e1b9aea31df61832cda4b128a10a15a5315c54d62513cc3817708ad38030f424187a10ac28a8071ca9838e5481c697e0c3a8b608b96af874c97c3a62af1d86558829aac4165562096c117325f0e812f873b57c39dcbe1d33578ec72ac429156213aab109f558850af0696578351ab50b1d5d8d4d2ec6a65763526b91a885b855eadc2af16e1574b50b1959a59fabc6de1625144af1b6558944fabc6d99585156ab0baf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28296 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x1b42a98dc0ee96d0aa4b586bfdb2360eb50b216c8da5b586c2db235c6d91ae96b0dab1ac6761763536d4015a6980af2d42ead6e157ed1003a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28297 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28298 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0x2043094fc17ec800c5b3842f85f82f60fc17c12e918c1748d9cba46185d23607f11b4820a81dea530cf21ab87e1a8d820b2cc10596c083a2f7d05d03e82d5810596ef83a087c0d3f3dc6e05ea569ef21ad1041547820aa45e0697aef0ae27785c13b08195d43ecce922ef7491a7b9cb8f1ca658ce532f6719379b842f89be5474df2a57)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28299 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 4, 2, 0, 4, 2, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28300 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 4, 2, 0, 4, 2, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28301 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 1, 5, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28302 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 1, 5, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28303 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 6, 4, 2, 0, 4, 2, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28304 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28305 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 4, 2, 0, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28306 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 6, 6, 4, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (43, 0x45053f62829d31920cb8b8bc1c4c4ece262773131375898ad344c553a282b571315b38a0aa845056aa282b0b1314b4898a4044c4fae262aed1315bd898a9641c25b62025cf0709ad8384c2c10394e081c1b0f1f90868b73c1c37920e1b77070d65858bcbc202ca60e1ee7040ede8207aec103cc60e24a5071233838885c1c3ef6081d71040d0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28307 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 6, 4, 2, 0, 4, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28308 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x908e6457d11b280c9e1214215aeadf0c79097ebab7e55d5bf38f2129478716abab7ef5d5bf8ada8b3508b1968458cd422c6bac8cd054d54ae3c86732b15878f219055929a2aa9b295354dba9aa6e4a02ca280b03d501c878f218ac6802329e19554d56e4a206a152c093e9602132161c490a13dd20f98680b451405a27a3a02d50168aa80b459405a2ba02d14d1034e242c35d405a1ca02d11508c4d680b43721425e90a128cf945aa0e1b97211c67908e2cc7401c27a022d3a0f3f9c85824dc34c268b3e532598c992cc84c4321e5e04692d2e2b9697154b4b8c25a5c5f2b158293a579c850eea464f6f2327b89193dcc8c9eda464f8b2327c69193e3c8c9f1250160b274af59193dec8c9f2a4a4a632327bc90a1c748c9eee464f930710d9908e8d478732a3a01371a0071),
      (17, 0x121627690a1b7c1c436e4239f1601087b11aa6c8508c60e1b99621826908e214798a463c87211e1d1cb00873501790a80bc8321435a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28309 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (66, 0x2426de51313de908c88c50508e262a3f2136bc8989af4846352423157722047909b6fc4c4f5e4231f31414228f1b67478638e2828432136ab908c5fcb4a7aa4231bb1314158f0c42dc49592423123211884909b49484da2a426dad2d29eb9694f6c4c4f664231d913140f908c7145050962828496c672c909c634846836dc261d215861b63395484e30a42340b6b4905b334e2484e2f242b0b72138beb49283c856166ccd1976548d48e800dce830be72147f2d225396912949d222a42718723215b9190ae48c85764642b51d0020)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28310 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 3, 0, 6, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28311 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 0, 6, 6, 4, 2, 0, 4, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28312 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 0, 6, 6, 4, 2, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x45053c22e4ddd1717848989bb4505642262aef1315be898a96dd03882f84a990d16e88386b4dd03d3e0e1f7f740ece8a0a7745c9bb62e2f052118978989bbde4987628294f14158f909b6bc4c520a2627db2118f0898abcc50509a262a5d601011b11acdd88616ef6676d2142618386f2c8471b6c42fc5792b28b11a8858047fef6675f273db883891a41c4432423a47601088898a5b588d66ae81c59740e2b8692f2c3497921a2dcd0d16e5b10bf0c1c35a20e1acf792f31bb15e0d80421ae81dab740ed4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28313 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 6, 6, 4, 2, 0, 4, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28314 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 6, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28315 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 6, 6, 4, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (25, 0x107096e88097641c26ba0e130d830966880976e0c26a7061303040e6282070f43c81761a2dc9070dbcc186d341c359a162f310f28b58207a5c1c3efb061eff040ecc82068dc2c5e470235157f0ac7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28316 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 4, 2, 0, 4, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28317 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28318 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0xc50d3566c81f73641891920d0cd90fcc6488e33041a1870b97cb85c3e1c2d1b283f279020c4c3855b6387e372647379021f9c8103ee387deb1a34d58d1a68c50d346247deb123f1b0f1f93c2055b6102d1b08172f080b87c385cc61c2d1f08168f840b98)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28319 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 5 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0707
