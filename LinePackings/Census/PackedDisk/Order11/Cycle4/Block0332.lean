module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0332

private def images : List Nat := [
  0x5008c8cc557191071804655235ca081008a93ceda8880332888bd528ce8c2012672c60119d3a91b04280234275235e85004664664ab90a008ce8cc956a151acd4403c4869cc40091263e2aa42481009551ded3204022a0f6caaa0119488a6e3218a20048a3cf198046752646c10a1100664915829c2200cc922af540023329124dc8546b25100f121a7121ec202a65ce2023e48154d05b6541008a43ced800938185543dab3394400a486d62024dc6155106ac04a38c29a20d58090408d574d6d1214401a8c9c5e023902355919ac4851006932357808e408d36522b848801214d3be8989193a81ea11a120091423cea62055718132322ba026e30968834b514d860448a7a6025b4c0a91d34c0cd4081522a4f1500464cc95ba0690048a11f1531a692840a9131780cd508132262f354024488f8a982a18046392b9c20c40804928efa9a82011487b650982346112a79c6c91002429e78d01020048534ef90a20332847c94815404548d14b1c291804531e98d04a718049b229a80546115193ce9854024488f3a993328801510d7c40651002921af88a4022a868a58e01a081026453da2a80ce9913162854011d33256d800cd4081322a2f14c06650917a90241804531f19d4483008a651f19890c30094549f114880341cd5a6a281006732ab4cccc50804925f58090c200d472e7133040229147ca02538c0251898cc48200ce65573889cc200d45a6321394401a4c4c6b4491919816e3084e200cc54d31a1a040090a6be54041c6122ad2ae62a1006731698c854200cc5452f9028c22a3338d2e048c2441cd2aead349020548a8bc14119d342cad844ca20054449af14804650d14adc662840251317c80e511959a4678caa0121e43c54c9500243c878a99149193a816e30a292329302dc61198810092545f56194400a8893e2ca0804522277ca2923a9302da613813a3089544e334080121526be90155c604c8c4ae2923a7502da6140d240815229ed331020120a7d66c3288014910abe2f22a7503502338d04081522a4d702b030968934b012dc60548c9a450200ce62d33a4c157184b441a5a896e3026464522430c02494fac5c651002921b58c5e454aa06a04658aae302646452004dc612d10694025b8c0991914cc5461811229e900a6c3022453d2241804531f1a4c483008a649f48b8556181322a29121860124a855ed7a215909440184861804a29f1980916185343aab,
  0xc400910655ea9088033a6a4c594]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13280 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x62b36000b99)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13281 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13282 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13283 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13284 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xc14ab060a5543052261829120c1488860a4643052301b25211693f10b89c483052a42d27d2151620060a43c30521c18290d0c148b060a4543052281822260c111286088903044541822290c111406087bc3043dc1821ed0291930a0a06830416c1820b50c105a060830030417e1820be0c103986081c83040e20522f1130e5209872e84a3bc8221d120488aa85c6c88403718201b8d0f8d800442c2c2e33f41719e20b8cfd85c678c2e33e61719f70b8ced05c67802e33c81719e50b8cf584c053022128411094408849784424b43a132e1d0ed60e876b8743b70364a38182d970c113306083a42e36e8171b110b8daa05c6d8c2e3610171b0e0b8d8f85c6cc82802ae1301640980b40442e842215e20f003c068ab002c3e140a3f30090bd903852901c294c0a3f60051fa7),
      (4, 0xc14aa060a54c5a43a6182957)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13285 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13286 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 0, 5, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x36abe28fcbac45c4e2a455b141f975090d693486b4986d588e382d2f0eda340dab1b22e27d019b4708fcbaa47e5d5e6e2c311e18bb0f0c594dab1ae2e27fb352cac8c0bbfc605e006825d6340b6a19833f4cc1b00660d9b32ad339956988448712221d143108bc984a580bc4eec2e390d2e0d2e1682c107e7d7259322b1f9eeb958ae38605596544b2d2993af144a3b0a251d64f25c5262a8f93156c48acd464565a11f91559287aec92629e49314e2399fc11ccfe486ca284365e121b28910d97807e5d663f3df32016e1100f05c8acd3845659a1f97528fcf7b486ca044365dc21b28010d976c76d3963965eb1db4e50e597b4805d36403dea19b4fc8cda78c7e5d563f3df118177c0c0ab307862da3c315b1dc15c8e597006e5e24372ae31aaf0c0ce0b2c605e02302ad0),
      (8, 0x392a2f1156c5c7e454e4931762498ba91cd01886b4bc435a5d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13287 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (87, 0x2b4b4e9087486aa567742201a2a95a1954ad04af3f4a552b342b501b154acb8aa56655402aba602df8fc2424890db12b0d86a9cabf54a735c84601b42201aa88d42d446a12a2350c4e98b8a80ab953eb34e9d31594d81492602e00fc2426970d9c4a858100c27e80621580310ae018861a4d615d26717093609e49a07924d827d2681e69360a149a07b90d944c86ca02916522479a8695127410880628d3efa469f7ca34fbe11a7e025449db469f8022c08ad1608268b04153f0908a24354d0c04d8544b0c421c561512c54a896268349342a258d1512c38a8962e8004c73f050713c5b08fa2cc87b12483c85669e42b808052664039993b29fe0cda7887e5d5a402afa1b9d079d0fc28670594302f0d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13288 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13289 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x2016df115811c5a4fa8bf309e21af3510d79ac8ac088435e6722b01f86cf6fc3695fe3b690c19b4b58eda42c66d2d41b3dc40da583100ba6466d2d02d27da14140d8f0c5a9766c38bc81875cac6e8a09cdc504fd8372f105cac6e0a0a09086bcd293585522b02a2c0947486bccc45603e58257d24d81ac66d2d8b04b0149b036ae563c8504fb8435e8422b02b10d79a08ac0863b690f19b4b6a3cd405766b6a43582b21ac14900a4c466d2cc2d27df20157c2e563d450505a261cbd130e5d89872f04c397c251de5128ef089477884a3bfe251e00128f0202444d412226c091156130e5f894778c4a3c02091137128f0502445ed6c349a1f1b010f8d7587c6bf8221618b50b6358128f2cc7c096095f6251b845825810946e1c504fba090bc31693f08946e2050505c090bda),
      (13, 0x4c551c22b02c8b487589262784733fc16902310d7a148ac0ae435e8322b02a86c92b8364a462d27e4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13290 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (17, 0x315430b8d918442c342e3620171b3408858705c6dd42e3624171b550b8db205c6c242e361e171b200b8d9984c0594fc140c110af2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13291 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13292 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 6, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x67905b33c88999e521ecf29136794abb40f6d9a05d26c91a51380d6e1c06bcce035f6cf23b8679cbeb3ce6051e6a20cc2a38661686330b435945528c93a3c648db03182bdd8c1692c50bbf628525b142d998a16cec50b6861053eb0829598414c0c10a87)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13293 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 6, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13294 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 8 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (5, 0xd626ae6a9940354cb91aa65ccd22946)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13295 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 3, 4, 4, 2, 1, 0, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13296 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 4, 4, 2, 1, 0, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13297 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 4, 4, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13298 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 4, 4, 2, 1, 0, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13299 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 4, 4, 2, 1, 0, 0, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13300 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 4, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13301 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 4, 4, 2, 1, 0, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13302 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (14, 0x1d655f8e55a74741a81398bc45cab4bee331697087d0b6c2a1dbc14e6dc0f5a6d853e36481d1b24182d920b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13303 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13304 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13305 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13306 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13307 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (35, 0x3acb71a064e2eeb293580303abfd9b31d65d3aff66a27fb34dbd449b9bc14e0dc0f567885ca36487c1b24456d922277b2fd13d97e91fabe5ef65fa37b2fd33d97e95f46142f8159b7885ccbd449c9ecb08af658477a8936bcc4d15b81eaaf10b9377866e364a45db25220ed2c41)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13308 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13309 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13310 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13311 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 4, 4, 2, 1, 0, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13312 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 4, 4, 4, 2, 1, 0, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13313 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 4, 4, 2, 1, 0, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13314 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 4, 2, 1, 0, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13315 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 4, 2, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13316 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13317 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13318 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13319 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0332
