module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0725

private def images : List Nat := [
  0x58e29acdc4019af3c592a2880122237a674610065824451848851cc34d94100917a910308159208a7b68600a4c221ea8a80c24a9148cef908c0ac1c44adb2409503028c238d24500253e2c2326671002ac10a54848200d0ab9825220401ab373227a31f251002401424100684dcc04048200ce93142700d04119454852201e85199488a040490a3328f34c0273088a2a331d1c98b0c02284f20248519948bcf454e2c1008979e4a8d18201130a890e3024a23123a3a3261804549148894c3b88048eae8cd860114ca808e3095244163ac1337180465613599cc1a48010248342ad2adc0208d2521cd854ce00a6c2228a8804c240ce526759428f1214761015849e2428ec2000430a2c72175999c20560822a4d120c0941c46556670054611125444a30248811d569a001398445153448d050815711802184c7410bace12339020558454260220465518e9404871814511802204f940cbab40440a2a919b5789040424a3328f638048184aa224241012530cea440440952819b57b280238c25491054804408cca3a02a3a64019316284ea4c066262a20a0ea80cc4cd44151d3019898a882a4a203312f5118030a54720ab8ccc01518443d51ab0047184a9220074d24650678a98030a8e820ab98a08918047d14c71802ab0888aa7095566730692004071a4882cada30061468e41573600c29ba082aea02091261a0b750404126e828edac2b27890a3b080018029b0887aa20600903094f4480030a2c720ab982127890a3b080122920114f8b0c025142449ed81848550046466e342a6720409b08a54848200d0a398282240229f4618d06384024e8a419cca08048c948301027424a2b6a8909503028c238488480672eac2080e32215595b233994100938a90e11813a30898ae66102ae411506b980240c25511284848718145118603090755235c8528540672d2c2204604a0e22ead71840ac104549b46008e309524420610248511947b286710029c10a808c0ab9844cd6c71a0400ab242a5033902055845080a2225461df012804820cc9baa2400d2511d1652909acce60d24001823288875612320028388a9b2a2800c8511d464848548c02562c709c881804ac94c0184074104549a06008e3095244006102085119278186710029c10a040ce408136114050088119937400411a0a4326ea890403e4a33291011027aa46855a0100d04118f548801226c32a0ea900c91848ac14e,
  0x1aa0139844495188e8c4cdc401973800881195463a120110232a8c70200220465498e048465110ca3a02a900f428cc944552020851992789060365023aab010c2742486aea91cdcbac08033480532548a4677d6327808a3b502654048184a7a240218537410d5d5c66504024e2a44cf463e2a20048730d020055921491c5959b88032e150110232a4c71012542af48ced120807d14664e2022051a48cb6bd93011c612a88809040514c33a71a30ce20053821525090401a1573123a3271710065a4726468e200cb84c48200cea31402204fa48d05b404409f591a0b688082564f544ed01048a30ce9ae201111592a0d3bc0201a4a2322979a12a80486bd443be8a9c582011234d1d1930c02280482a5579c6960d347466c3008a1a66e8d186011402494ca44e34b80261a548aca97804e3519359531730049184a8a288118149408e5b6501208033a8c5400614ead43cab800c2ac9a879572008d5821cb2b41454dc461c6984c061560d43caba00c29c1a879575118138388c4ac0aa448c99c69702547915138d2ca08c06ca047256f6d56694069201c600a6c2228a88e7572d30200cd9c68f011476a0559b220228ef409c600a8c2224a8c840351446452f908c0ac1c4625736008e3095444071a3133710065c94022046651d034dd50090d82882922003397561054544c02266c7400a24eaf48ced80144ac9e919db202890abd233b640512147a46768aae990064c58a155d3019898a8829d2203312f510d385402435ea23aac9808a3c502418407d14464e35300536110f54511a4c4a61dc40090aa18048cd8e89e6c7d1440090022986122717d15212080336b074c714aeae200cd0488a3090dac1c292a860122963a8600a6c221ea881d0a88d2595a8936ab341c34900ea9a04009b2429d03488013688549a682040ab88a14a15200cb4b9927d222428ec202936440451de81000a2424f48ced12004ab8ca8b2748c9e0228ed4084e01a482322aa32748808a3bd020464f011476a0409b220228ef408554400453e4c33cf46424a20048]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29000 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 4, 2, 0, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29001 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 4, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29002 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29003 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 2, 0, 0, 5, 2, 1] 4 8 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0xce9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29004 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 4, 2, 0, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29005 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 4, 2, 0, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29006 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29007 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 2, 0, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29008 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 4, 4, 2, 0, 0, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29009 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 4, 4, 2, 0, 0, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29010 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 4, 4, 2, 0, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29011 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 4, 2, 0, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29012 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29013 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 4, 2, 0, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29014 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 2, 0, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29015 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 4, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29016 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 4, 4, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29017 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 4, 4, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29018 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 4, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29019 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 4, 4, 2, 0, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29020 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 4, 2, 0, 0, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29021 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 0, 0, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29022 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (1, 0x20cef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29023 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xb0a85040ad901c551c0e2b3e04003d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29024 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x349bec9c085b8d26fb46937d83811b39a4df98e042d26937e7349bf29a4e0f4d2707e6e2261349c1f1a4e100ce05ba1402d33081cc9a82424c403366c0eb3349bc81a82614d26f2e693796349bcc188081cce05bc6403113100e61840e20be25465c1dec2d8f3f8c4aa886255422d33161521ea960e820b0740e561b062a8902148cc10a054f6502a7d1b13018fd03289d03663f446626c3c30e606cc948194312a7d18953d8b4cc10924c06190b3c231960914806c8c6588362612228fb2108954c6c4d564033bb2019de0fd118c7aaa7a2f20fc1790500e918ac65059239818f1cc0df8d89a9c6856803282d71895348bc83ec5a66022a43f1141c0e8a067604eb332245a7111474a8843c543f07ba1c5f980dad368643c582c04c21402d70904028440ad41c077c0d015e),
      (80, 0x3d10692087ee4f441ae7a20d6380fea1c07f4cdc41ca701fd23710721b8838d1824048a1099440b1d22058ed0c2130840ab841109ca088d090258c64033813d111f1e8905074cec4812c643f15cf9f1857cf4447a7a240e3810a91c08d80e042a270235e37112a9b890dce042a070235d3711289b890c0dc44a46e224f3a2af99d157dce8abf07744b71fa0649d157c88088c67455f43a2afa9d157d8b07f02583f8015236e9249984f2239c3d55303810b39d1574cee89707023651fa2310f554c4dc44b86e243c3a2ae91d15744b07efc6e225a15236e0a91448506f546937dc349bee9a4df6cd26fd06937e9349bf51cc9694d27082693842)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29025 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29026 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x4b19c12bc9315a0fcc0ad2a166215d1339f78d526510c42ba3673ef229091e9447fe6cd3a17549943b10ae918e6bbc312a7c659a7023c6a28483490b223a55d963fa58cdf9644372b738b652129e2ecb2012c66fea4251664c3372ecb1f5885730c7374a5d963f310ae65870b80b2201552122c890e8b5765ade9633a35224f2b015565765ada902b1f602aac2a4c97920564274561a521de928903a17c6128bd1a845a9bf22ecb5c5725ba0b227505b9c362d4de55644eaab03a125695a1a58cef95e7ddeab87a25695a0a40ad09570ef0a933bd4815a229a1e91487836a23ff2481d0aa842b201025b40812c94b19d3a6cedf53637ea9d0c494e8633274308c1025969f37324e8630a6c6fe13019bc9633c34a1ecaa50708d20568e902b49498ce224ce02920742c8f1b07),
      (2, 0x15e4782ad2a17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29027 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (13, 0xdc0b4d6e05a5b702d31b816a2dc0b5569099e36852ddb0249ed72d736215d3b54d1f9aa68fad215bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29028 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29029 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x1b81638dc0b1b6e058fb6852e1b4296ad81251)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29030 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x8b21534210a761085450842a384214f1dcec188083ef1551b08aa8d945546c62aa35d1551af0a015144909ee0808d91001958786b9c2133161852e9084cb38508a242132fa109973084cc283014d99011320809bc5b1ca5749684ba4b41c5a64262d42a72b1d178d0e700ac360afa1f267d0f92954481e061ea85232cc281527940a945e86d58404c8480bec49290815fcfb10fd7d9d251f8d3a4b3b9d259d42d32032b1d15be87cb5f43e54fa1f2b7d0f960642c55f014c046329f7b15453d8aa208c6546f436b3799a75900c3cc8061e840420475c5160e906c1e0fb4cef7e631d20d8bb603a1d71426342982749670ba4b3945a63fa2d320116a1428d0e6fdcc3616e45992122c6138df639b81e18e37d8f0e2fcb86d6820321e101402a408814e0440eedc002b4de0039),
      (96, 0xa30fe0d107f46883f9f421fdca20fe85087f7a843fbb401206440b14cf8465a7c23293c0b149d976d4ecbb667654a04030e62020f43c1f6a9d709ba3a61293f14d0ba4b3d45a64102d42993f1cea420c86e106439083212841907420c83e1064044041e09c2816ce140ae70a046f07dbe9b4099cd4d77c8083c2f07dc099c68e3b6007e3a8a071b47d38ea6a646d4099c6fe6931615298b0ac1dcec108098f2e37f352020fcb8dfcce5eff312c7d208ea6a5475351a36a0492a529a942414ca120aa50905928482b3c88cbc983aba3d016b255dee92aee447a02e4ee760b2335822020fc47a02d08083ecf07db38f405b485d13a3d016f1e80b88ea6a1c75351236a03d1b50218c28dd8d0e6ea10856308428c84214b4210a5c8098f11551b38aa8da0843bce10856d0842b7),
      (13, 0x2d3218a793fbd3165c05a64170832178419054e140a296b2e32f81218da814d187f02903f71461fc2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29031 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29032 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x23194f118ca8ab66a6a404c8520187b1010819d714577d8a0e76c04b8d0a60c685308e92ce47496700b4c8005a85082d4cb0731d1a0d0e704687385511b4ba88d71b986d5af417533b2ed8bb29650b4c81610643308320c9c28155e1438aeca5bd1b47d28da812de143e2eca5f11b501c842159c210a7e2aa35b084cbf7b1543d5d168c5a63f7752368ba91b3900c39c8061c04030e1201876900c3d6e0a20b734e22b8289f5b943cada7897581f78ac0fbb5607ddeb03ef3581f7a3f14d45ad3294fc73b36929a6b494e2d8cd766b03efe40418ab3aa105922acaa853cf5218dd8ea67646d508aa431b95139b9b19aed5607df880831360524b9c2a10c750bf6bc58b75c4d11ad9aabd607e0080832f57417a75c31dd50a7a6a853d4e929e416a0be548db29d27405511ae9),
      (71, 0x644ca808061d04041e9c73f5a1f8a690fc534a2d429c16a65e9f8e758fc73af8917aec38bd7e345e431a2f238b08be8418ff100c3888083c538501fb19ac6100c38c8083c6ed8096c48c431f8a67f0e310f1851b8c285ff544e6de3d00791e803fb19ae4100c3bc8083f71e803b8f401f47a00f46852f31d4d428da81046146dea2737108429084214d4210a6ec66b92404c7a8aa8d5900c3b88083f51551ac8aa8d545546a62484f312427a89213be0824021852e30c29738614b942132d2109977084cbcb19ae3df93d47002f9b124ca98aa86c5f91d062499551550d9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29033 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x842661c2132c610996b084cb6bf27a8455435a2aa1af98142a82026e658237f2a130392018c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29034 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29035 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (79, 0x90e5e9765ab2963245e4a9e3ee5f9d9765aabaa2d54e235ad2a4c91f545ab1c46b7de329a8c614f491e73fea93246d516abf1145263a9a908f39ac121cabaecb5692c6489bc4a988aa89eaecb55b545aa7c4512ee11e49ef0b8bf8052dcbb2d52df19ebef0f5ae2aa1b4e92d0ad01a5eee8db4d5a564496325d579f8cee5f9495a5641aa2d6e71bed1aa4ce8b545ae0e37da4dba0d86dd30e91e74585232cbd516b96d0d349d259dfa0349e2b0d45ecc2af92c64a29642d7d516af6b46eab603ff3ad3b13d709c8eb4eb8b5a379c9632634b217b6a8b5f7545affa81ca3d39cd5a3ce8c34835ffa22307d01172e782ae73a2c519b1539)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29036 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 6 11 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x1d61854eb0c2b7586157ac30a7d92ba5d516baf58d647ac6b21aa2d82479d137542b1fa61757d1003ae7852bf3c29879825f1ca0f80)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29037 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 2, 0, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29038 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 5, 4, 2, 0, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g29039 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 5, 4, 2, 0, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0725
