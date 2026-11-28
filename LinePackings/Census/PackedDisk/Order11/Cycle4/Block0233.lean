module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0233

private def images : List Nat := [
  0x15664019898bd425cc067513161052a180453e2960910200ce5d66c1494e30094626224394401aac9c4066204024d51789d4510069b131141ca200d5626624418401aae5cc50430c02494fa4a15200486bcea341d45080c2266022ab030a487b41091002435e7501428b880419b3028516100833a62848c022aaf4b00c988ceac56542a828b880419b384aa4019cd58d2061270309487d448538c025191999cc508049a6349a620232877a842532060128e4ccce62840255338b1429b88041a15342440090da3d4e81aac2010254dc025606129126cc04ab8c25220da00937184a441b3012b0309487b68024e061290f68a286180472a54544536100833aac3504022a717a0ce6204025152809486100683a74550516100833a6c351020122a7c9c6a80488364a2090a71804932348cde022a876a04f6c448950ea2004a9980464535709953008e9a570342a012a4d7a482acc067456961050a80ce9ad2c202692329119dea8a8546100833a75129c60124c4c62a14dc4020cda9a15009126bd448094e30094626624398401a6b8d0ce828801490da40cc40804a29f21220033a8b9b08674080121b2a284a8980462675745429b080419d513a64019898d14275480331338a853880cca25ea209123008a7d22c12a86011919a5d450a2c2010674e066204024d4fa008c408ce9d57033988100915524285480339734b1938808aa1de81198e5100282254121ca200d364680331020122a7ca717808aa1da81008c82046a39736be2244a87510158bc04548ed40a917808a91da81022f011523b502035e2442475100244004549f461848818045564f609523008cac52e33aa01220d9288274c06651714924a15184020ce8b0d020048ac9ea331c4009158494243880332748aa06700489368a2090e51006a3232141147180a23262721860120a9501124d861290ea82848b0c2521d3044946184a43a609128c309487462024dc61290dac404a38c2521b3700938184a436b40122e309486cc00245c61290d9c804a38c2521b140a0c3009253e8402a061224f6d480538c244a0dab60f122543a8807090c3009254693121860120a7d04e980cca262a255cd122123a8800114e408d264680121860120a7caad7891091d4400a08ab8c051193835e244a87510006126e3094885480549861410ea100a7204693234201903091253eb10128c3094874c54880cc925ea200048b0c2521d3,
  0x1869a840255317cd89011d51ae061290e200d06d66403a6a6560919c8074e8a641233900c8d1537246761a8810093545e25218401a0eace50a1002435e7529829c080419f5010d592850435ea60a6e20106854062564813151791808ceaa3090f1010d81a4aa3ca0112747194c8a4043562a13912680c4ac10262a4f230119d146121e021ab2509c883448556060308e98044ac0ce532697198a100954ce3034880121b47aab091002435e755613200ce6ac69008d5611d282d2201234429cc99c10a9848749a5580468d144732691008fac90c544e022a06122927b40464102351d3580469a88c83aa90091161152a3ce6731020126a8d0698327572cc020048ab8d0934ab03aa811a13595a35c9c9ac1a601202538c025193482916115379c6904aa61220f695607cc466562b2a012791548b4e34b269011d51ae0603ab35119048cf19a4046546b7180eaa88c9c12339a1251002a21af8cd2023aa35b4c285480339699b20023eb25312338a4a618047a63433282011517c915011338394c38ccda804893e2a219b5009527c524136a03426b4b88c84880122af3a854998046452b748cc40804aaa2f351881009153e52011358394c38cd3a0804545ed419941008a9c5e89198810094545e24398401aab9c6714808ca8d6e31a8e51002821b2a4520232635b8c274d8401aab4c45073080355699d229011d31ada61220e200d56ae738a4047546b699d348090a8d6d30a71200cc4be8a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9320 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9321 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 3, 3, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9322 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x816ee040b840205bc00000c80411f6000037)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9323 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 0, 3, 3, 1, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x9c26644825c6220ee51107b48847ed8423f5c1f15a00f8acf8743db8323e6e170a450a8012868310c323e5c170b3a0a805204c7e6c2235040f1fa60607e28282dd8121720061348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9324 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9325 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9326 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9327 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9328 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 0, 3, 3, 1, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9329 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x300cc11906658c833306419ae300ccd1806618c03340601988320cd919066c0c033385c256e020aa20104860b031e85400b2280c77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9330 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x1e87b20f43d8c7a1eca3d0f6c1e87b68e82e5874172a360b851c05420d029e06c171a340a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9331 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9332 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x3036dc181cfa0c0fb7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9333 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9334 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (76, 0x44178c13ca0610cb264492f174296199a8c638d463060f360341acb42016c44e4601e7e12463e0b370684114f416147a0af43d04989e824b03418a87910ff3b8e401d168d4ee852a745a2e3a2d1d9c8c040dc51f4711b271e85bf9a4a3f4cc172e111a9e37161103cd5e8d482e86c3e7b3520b69a90598d251e8660b46088d4e1900b04c441a06220cf31106716881f0b440fa5a207b2d103d16881e4264608611a6a088d4c03c8c8cbe4a5c0f23242e1059168830cb441885801b82c00db15c07e8aa19a8530ad4288d2093c95e0983ed24c2021252cc7124bc548e506a440b2d1e85c090c9aec80170e3f1a89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9335 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x1a8c6581e6af68f5c8b079b0223d72291eb9129a3d754895669a8c62500cb30a33f1b4e1cbca449d20d4610c9269de50a9fd244e4bd3ea8b89f544d4d2dab270df3d386f9c9a3b4744156e26193cd2cc9dc9558ae4934faa0199c11ebc18722d283520b51a90474d482c65f5039489a4a244d4711ebc1a882add079a4e03cd274d49832692062348fc9a30952cb452b65a295a459068188b144c458a058029745911c18888dcc4446c5a21f82d10fc96887dcb443ec5a21f507919f17c94d01e467e5801e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9336 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9337 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (82, 0x16ccd1ea958e637146d84cd2ec2669780f34d13715efad0c58152b1ceb2282c099a3904cd1d42668e2133474099a399a487942668ee133476079a3e170a53cb8529c5c294d2d14b3968a598b452ca5c21ea2e10f497087a0b444005a21ff2d10ff04c8cc826466a13233109919a04c8ccc26466c13233809919b9a4a3f160b22aae5af654ac8b9b8a3e55855b41334b8099a5a84cd2dc26696c6928f3099a5d04cd2e41e69a05c20bb2e105d17081b8b840da5c206c2d1042168820cb441041322fd09918004c8bf02645fe1322fe09918084c8c0c264604ab25725592b8aac95bd52b230472833529d2aa98c2bd4c458ea52402529d41a9884954c4232a523d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9338 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 0, 3, 3, 1, 1, 0] 7 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x2e429d17214ea360b92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9339 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 3, 3, 1, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9340 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 4, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9341 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 4, 0, 3, 3, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9342 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9343 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 4, 0, 3, 3, 1, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9344 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 0, 3, 3, 1, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x1842992c215d060093830049bd80240abe0fa35f07a9af04cc9782672bc133a5e09a12f04cb9782688bc13435e0997af04c097425fcba12f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9345 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 4, 0, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x1a0aaf8ce83b067410633619798e8822ce81b96740dbb361c6594ac4ec8867e64433fb1cdc498b04d4c587ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9346 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 0, 3, 3, 1, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x1b0d1c0d67e496b3f12b504c1d5cb032d35879699c792b96c65a6c882d3457d572c0c33a08095cb630ce81b064433eb161eb0181d040c0fc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9347 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 4, 0, 3, 3, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9348 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 4, 0, 3, 3, 1, 1, 0] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xc0e8106073f0303a00181f820c0fba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9349 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9350 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 2, 0, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9351 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 2, 0, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9352 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 4, 0, 3, 3, 1, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9353 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (55, 0x1f847be001728fe125a3e0b343f060d5f835eafc1b037e0d783f0675df83398fc19c93c86efbec37d0ee38a47742493a2d319b8b085f073ec3d0b7d63a20abdce5d0d87d04c872a23a2d341a4a3c1e817a8111a9d79018da2cb145e01522ec5fb27707fbb3a0645167de88b3a1e761fd233a06319d0316111a9769b00d3ac48419b0e58d34033749b4b3995b8c223366e44ace7181bc3801a11bc0b4c530a396e851f94468ddb646a0db2144)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9354 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (83, 0x4d1892668861d32218e988fc5a59945500cb448065a3403352499451e5c7c3280659b4032ce28cfc625c73691a3eeb95a4f04b5afa924d3cd2d6ca34934f3c8cfc2142a7f31a3a1c95a941ca559be52acc329564e932932c99498e4ca4c5163150929b4ea6194452cca07235f664934fea019a7900cd4f2033fa8f1a90321b7863ae78c9269fc40334ea019a96345893184c138c20aa259978a2c62a2d054a8699c2f0f42505a0ab00f737c83490309a47e4a284b2513608a89b044830692916419f111f8f87afd942899421ebf62de056e45911bc305ad20cd27b0a174384b49e22c932916478906495182b4c2415a60c183498d35853758506c0dea45a6715cde056f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9355 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9356 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (59, 0x550eb4590dc008066aa40336054c6e95a0aafcc86f933a2c08a2c83361ebf610f5fafa82ee9a2c88d60cd21d09693e81bd4931d104d90e576745a973a2d50b3a060916589eec5e7b6740c03361c4590dbdb4f5c3aa79e74d2d88b29aa5fb4b622d3a2d3f36c7f1900cd9d4945bf8c20a8518d5528a3e9143223fa1906c32958a682de19416f093a2c094e86e927242593d68189f2722cf5a0567245c9376a02639b8ab21cab990e592745a989d1d7e3160a0e7267933782e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9357 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 4, 0, 3, 3, 1, 1, 0] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x1ccae70e43d89722e8fb59f922cc9e50e657a0b2279b4ad275d24d3c09269e150a9fb4ad4a0652acfd2652614c3288249a7e292cddb184c0f3e0b333f06b61f8338f461831700340d885a62c0516b5e32c569ac3534ce369a6c5d95c43df45926322c8f0ab65439056982ac181fa2cfbc1d874275b2b4b6740bc560c1767249ad5746df9ca23455d1b8252ac8326525d4c328737815c1f83372de05aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9358 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 4, 0, 3, 3, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g9359 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 4, 0, 3, 3, 1, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (88, 0xcd2a915b95d8732d791996c6bccb6351a487932cd144ae5815572c0be51507626c5631362b089b1fac4d8ab626c7e51363f134902fe494cb32083338265b882b4cdc15a6fa0ad3350569bd82b4de22c93220ad37eae5814572c0b638c502da6c5f737125673f28611ca5cd251d58c591f572d7aab96c18dc5836e93697c59baae058e7b0ee199736f58732b7133a065d9d0347887ab06c346e5dd8412eec1ef8770c3b9b836b3a065708e5268b3ef26740cd2b96b895cb5f5825a45c0b1db5d5640ae6df0cd67e6fbf279edf4b2d6f0b367056999bdaca5c15a6620ad377714dafbc2cddddd866aeab21f7371d66740c95c536fedcac4ace850c67411bdb4dc62d66d28ce81ca6740e4da1f8459d0462ce81c7)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0233
