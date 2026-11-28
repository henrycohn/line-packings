module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0886

private def images : List Nat := [
  0x156640198b4c5e25cc06750a98b052a1804535f148910200ce6aeb31494e30090a31224394401a1564c066204023a6a889d45100684d89141ca200d2ab1224418401a5572c50430c02564a7ca15200485b5e7341d4508126112022ab03099243c109100242daf381428b880920cd0285161012419c2848c0229b57a40c988ceaa62b2aa828b880920cd84aa4019c86ac606127030a8a43c48538c024a8c899cc50804acd319a620232833bd425320601254724ce62840242a99b1429b880a20d0342440090b6d1ee81aac20248129c0256061314894c04ab8c262910a00937184c52213012b03098a43e8024e061314878a2861804ab9525445361014419cc35040229338bcce620402468a9094861006ac1d35505161012419cc351020127153dc6a8048815b25090a71804ac9918cde022a833b50e640699d4065944a9980463e29a89953008e8cd2b342a012a456bd22acc06744ab4b050a80ce99569602692329158cef8a85461012419d5129c6012126262a14dc40510669a15009122b5ea8094e30092a31224398401ab35c4ce82880156486c0cc408049d14f1220033a855cd86740801216d9504a8980463d33ac5429b080a20ce13a640198b4c68275480331699c453880cca152f509123008a6be9112a860118f8cd3450a2c2024833a06620402566a7808c408ce8ceab33988100938aa8285480339ab9a5938808aa0cef4198e51002ac112121ca200d59b220331020127153e717808aa0ced4008c82046951cb63a034cea032cb58bc04548676a2917808a90ced4022f0115219da8031c34c66032ca244004548efa304881804536b2789523008c7d62933aa0122056c94274c06650ab8a64a1518404106730d0200485d64f331c40090bac2424388033173a460670048915b45090e510069d19114114718125118272186012b05481124d8615148702848b0c29290e0449461852521c09128c30a0a43a2024dc6151486c404a38c29290d7009381854521b40122e30a4a43400245c6149486c804a38c28290d40a0c30095929e402a06122927b480538c2452506b22e1a675019657090c3009592a3312186012b053c4e980cca1531551ec1a633019650114e408d593220121860127053e8c70d31980cb28a08ab8c09288c8b1c34cea032ca06126e30a8a4408054986156087100a72046ac9912019030914929f10128c30a4a43854880cc9152f500048b0c29290e,
  0x8d5611c89416201234428ce64c10a984872a4d280468d144439931008fac90662a2022a061219493c046410232a8e980469a88c441d50091161146951e673102012b354469832757156600048ab8d0549a503aa811a0c9aca35c9c9ac0ad30202538c02228c982916115343ce304aa61220a7b4a07cc466553159412791548a1a71b269011d538d7003ab351186824719a404654e35b80eaa88c99a0919a12510027510d8cd2023aa71ada285480339ab4ce0023eb25198918a4a61804abd3133282011498be55011338384a61ccda8048915f1519b5009522be29136a0342655a5cc848801217579c549980463e295c8cc408047555135188100938a9f2011358384a61cd3a08045262f699941008a4ce2f919881008ea2a224398401a155ce714808ca9c6b71a8e510029c10da4520232671adc274d8401a155a4507308034aab4d229011d338d6d1220e200d2ab5738a404754e35b5d348090a9c6b68a71200cc5a5f4]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35440 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 4, 5, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35441 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35442 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35443 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (6, 0x816ee040b840205bc00000c80411f6000037)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35444 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 0, 4, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (23, 0x9c26644825c6220ee51107b48807ed8403f5c1f15a00f8acf8743db8303e6e170a450a8012868310c303e5c170b3a0a80520487e6c2235040e1fa60607e28282dd8121720061348)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35445 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35446 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35447 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35448 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35449 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 0, 4, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35450 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x300cc11906658c833306419ae300ccd1806618c03340601988320cd919066c0c033385c256e020aa20104860b031e85400b2280c77)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35451 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x1e87b20f43d8c7a1eca3d0f6c1e87b68e82e5874172a360b851c05420d029e06c171a340a7b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35452 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35453 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x3036dc181cfa0c0fb7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35454 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35455 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (76, 0x44178c13ca0610cb264492f174296199a8c638d463060e360341acb42016c44e4601e7e12463e0b370684114f416147a0af43d04989e824b03418a87910ff3b8e401d168d4ee852a745a2e3a2d1d9c8c040dc51f4711b271e85bf9a4a3f4cc172e111a9e371611038d5e8d482e86c3e7b3520b69a90598d251e8660b46088d4e1900b04c441a06220cf31106716881f0b440fa5a207b2d103d16881e4244608611a6a088d4c0388c8cbc4a5c0e23242e1059168830cb441885801b82c00db15807e8aa19a8530ad4288d2093c95e0983ed24c2021252cc7124bc548e506a440b2d1e85c090c9aec80170e3f1a89)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35456 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (63, 0x1a8c6581c6af68f5c8b071b0223d72291eb9129a3d754895669a8c62500cb30a33f1b4e1cbca449d20d4610c9269de50a9fd244e4bd3ea8b89f544d4d2dab270df3d386f9c9a3b4744156e26193cd2cc9dc9558ae4934faa0199c11ebc18722d283520b51a90474d482c65e5039489a4a244d4711ebc1a882add071a4e038d274d49832692062348fc9a30952cb452b65a295a459068188b144c458a058029745911c18888dcc4446c5a21f82d10fc96887dcb443ec5a21f507119f17894d01c467e5801e3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35457 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35458 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (82, 0x16ccd1ea958e637146d848d2ec2469780e34d13715efad0c58152b1ceb2282c091a39048d1d42468e2123474091a399a487942468ee123476071a3e170a53cb8529c5c294d2d14b3968a598b452ca5c21ea2e10f497087a0b444005a21ff2d10ff0488cc824466a12233109119a0488ccc24466c12233809119b9a4a3f160b22aae5af654ac8b9b8a3e55855b41234b8091a5a848d2dc24696c6928f3091a5d048d2e41c69a05c20bb2e105d17081b8b840da5c206c2d1042168820cb441041222fd0911800488bf02445fe1222fe0911808488c0c244604ab25725592b8aac95bd52b230472833521d2aa98c2bd4c458ea42402521d41a9884954c4232a423d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35459 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 0, 4, 5, 5, 2, 1] 7 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x2e429d17214ea360b92)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35460 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 5, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35461 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 4, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35462 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 1, 0, 4, 0, 4, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35463 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35464 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 4, 0, 4, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35465 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 0, 4, 5, 5, 2, 1] 4 13 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x1842992c215d060093830049bd80240abe0fa35f07a9af04cc9782672bc133a5e09a12f04cb9782688bc13435e0997af04c097425fcba12f3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35466 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 0, 4, 0, 4, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x1a0aaf8ce83b067410633619798e8822ce81b96740dbb361c6594ac4ec8867e64433fb1cdc498b04d4c587ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35467 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 4, 0, 4, 5, 5, 2, 1] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (18, 0x1b0d1c0d67e496b3f12b504c1d5cb032d35879699c792b96c65a6c882d3457d572c0c33a08095cb630ce81b064433eb161eb0181d040c0fc6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35468 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 4, 0, 4, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35469 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 4, 0, 4, 5, 5, 2, 1] 5 29 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xc0e8106073f0303a00181f820c0fba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35470 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 4, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35471 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 4, 2, 0, 4, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35472 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 4, 2, 0, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35473 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 4, 0, 4, 5, 5, 2, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35474 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (55, 0x1f847be001728fe125a3e0b343f060d5f835eafc1b037e0d783f0675df83398fc19c93c86efbec37d0ee38a47742493a2d319b8b085f073ec3d0b7d63a20abdce5d0d87d04c872a23a2d341a4a3c1e817a8111a9d79018da2cb145e01522ec5fb27707fbb3a0645167de88b3a1e761fd233a06319d0316111a9769b00d3ac48419b0e58d34033749b4b3995b8c223366e44ace7181bc3801a11bc0b4c530a396e851f94468ddb646a0db2144)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35475 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (83, 0x4d1892668861d32218e988fc5a59945500cb448065a3403352499451e5c7c3280659b4032ce28cfc625c73691a3eeb95a4f04b5afa924d3cd2d6ca34934f3c8cfc2142a7f31a3a1c95a941ca559be52acc329564e932932c99498e4ca4c5163150929b4ea6194452cca07235f664934fea019a7900cd4f2033fa8f1a90321b7863ae78c9269fc40334ea019a96345893184c138c20aa259978a2c62a2d054a8699c2f0f42505a0ab00f737c83490309a47e4a284b2513608a89b044830692916419f111f8f87afd942899421ebf62de056e45911bc305ad20cd27b0a174384b49e22c932916478906495182b4c2415a60c183498d35853758506c0dea45a6715cde056f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35476 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35477 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (59, 0x550eb4590dc008066aa40336054c6e95a0aafcc86f933a2c08a2c83361ebf610f5fafa82ee9a2c88d60cd21d09693e81bd4931d104d90e576745a973a2d50b3a060916589eec5e7b6740c03361c4590dbdb4f5c3aa79e74d2d88b29aa5fb4b622d3a2d3f36c7f1900cd9d4945bf8c20a8518d5528a3e9143223fa1906c32958a682de19416f093a2c094e86e927242593d68189f2722cf5a0567245c9376a02639b8ab21cab990e592745a989d1d7e3160a0e7267933782e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35478 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 0, 4, 0, 4, 5, 5, 2, 1] 5 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (50, 0x1ccae70e43d89722e8fb59f922cc9e50e657a0b2279b4ad275d24d3c09269e150a9fb4ad4a0652acfd2652614c3288249a7e292cddb184c0f3e0b333f06b61f8338f461831700340d885a62c0516b5e32c569ac3534ce369a6c5d95c43df45926322c8f0ab65439056982ac181fa2cfbc1d874275b2b4b6740bc560c1767249ad5746df9ca23455d1b8252ac8326525d4c328737815c1f83372de05aa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35479 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 4, 0, 4, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0886
