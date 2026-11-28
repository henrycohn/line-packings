module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0679

private def images : List Nat := [
  0x40812342ca7d5a5200523328a7de2912240bd14671191011c2b3146922914081271a0aa5da52004cb40caa3a6901182bd1468224f610164094e9d22733a150118b1a6761dd709d5cd418048998e200555a2571d5709d9cd418041dd2e9d58b818041d52e9d98b818041cd2ebd18b81804151570118f3c533151560118f3c53313156011d13cd3571a08200526aa97830d6100934aa8f938cc100954aad1820d40094d2bef3a198e200535a217a0948200d06bad3baa8261008819d3819cc100934aa9735192100914a9f734a170090b2b5f4331d4100934aa3734a140090b2b5f61491701a0f2b575322540094d2be369114c4081671a152d5706de4971802040d7122555b4af1180e442cc9d56502054342567b4ab0185063ab2baca9b22026d640229e721810b31c89556330808b3a0aa49a51180e9220cb55653080a8490cb51e513154300978b93341a5050816711948da8a3cd82011c9118105224eadda5308087424ab51a51180c941cab55251180c83acaa4d2571a12200555a1b71180e44a0cadd650309333ab68a46b15617019cd2ad3315a15019cd2ad3314257019cd2ad35a8082bc988819cb04257309147b4ab056d3119d14acadb8900aca04619cb05dd511a134acad059d511a134acad82856300947b269a808662850922cf1ddb25d60f41804900c44094eab2d18aac261008919d51dd704d5cd91804055d3342e91acad059d3342a91acad359d30118b1a6347890a9181661215b18105090eac9a5b080871a0aa49a505a8f22a3269c6904a971220f3b4aba80c48204cb2a4f9100c4094eada2798086b284e8228da8044b38ca9322905e8f22a3269c69b0044a38ca93229056571220f3b4ab05a551220f3b4ab35994100934aa2f352570090b2b5f161812b2850a21e5331d6100954aa71352560090b2b5f17094881016a1a4d609487101491a1715a5501a0f2b569351170094d2be33b0086a284e8224d14a9701a0f2b569322960094d2be337080881a4ab51a57298281008a1a57640d2200575a28f720d2200576aa9160086b28509228fa0900bca04619cb055d7232705a467b094861012819d5438d6100955b2717008662852a22d13dd2e9d58b81002b29827100891a15619d0200555a25760948200d27c2f5059d5232705a4671d66c4ddd1510068090a300947b2d304dd551190ba4671100ea2990b4d271100c92a8eb452790900ada04619cb800c49204cb2a8f90082bd188819cb80044b38caa3269a0940bc90471a0d33a16100955b13370082b40caa224d9090a81816611d562ac27100891a1591a0e40816611543100c941cab5523b2a8261008819d3,
  0x13a88300906aa57046e46184a921d5b9011551ec9a467052e46184a821d3b10136522e5a467b1011551ec9a46791010552e86bce3146e83008e6aa551220e200d35b2970114c408d68ba7512215019cd2ae7651011a59ec9a467011561198f4c67533a8c100914aa56a3ced9c6c55a040bbced9c6855a04093ced8de855a040abced8de455a040619d4100914aa57abced95e055a0403328e200535a216abced95a055a04030090a2856921af00904b38caa32333009262856a21f100904838cab3275ba46b8cea56b8c0aac6d4cec57c0c03009050916ac9af1008871a14bc9abaa46b8cec56b8c0aac6d4cee57c0c0aa46b8cee56b8c03424e408166115412988200d48c9f75101265a8883ce330090628569228f00904838caa32d3200ce40956ab271200cc409569d22f40952200d77c1b5100c861150acaef01186a284e822573008e509169c2ad10088619d2bc2ab12a8861012819d650914300977b233011c662850922971224a81814611d601a044094eab277408143424a7dda512240ada04619cb12280bca04619cb12a80bc90471a0d019c48204ca2a574081471a0ab49a52004a71992bd2292004ab38d2a322912240bd204619cb01142bd188819d33008ea28568224d00904b38ca932916101355a2eaa467b30d4100934aa2fbc8d40090b2b5f17c4edacec55a04071990200555a2577c4ed9de855a04071a0c100934aa977c4eda5e455a040200cc4094eada7101186aba0244aeb5a46d9d6e57c0c03009250910bd1af1009271a08a5dab83aa6610124095651014732c8944e3552c261008819d351012652e883ce301182b51468224f2004e41a0c9daab819d2200555a1b740952200d47c1b783ac66101240954300905090eacaed10090619c895aab508143224c8dde5532c27100891a15552c09204471a0d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x266292255fb0255fd5246e80246c6a23eeee22c72a22c7251bd55404dfad04df3f04da1421701715f50520f04b1f403c1e6232035a340918dc191e550892b21a9972191e57111d5c191e58111d61111d621d994f1ce4ae0a50a618509615f3d81bd52104d51015f3d91459ab1a99941934071130ac1934081130b01130b11130bb1130bc1130bd193e9d1850a8113ce417637a113ce516e143113ceb04d3e6113cec15f3cf113ced1459b013a48e1268cc0049d813bbb413bbb6113ce71253bf113ce80049cd104396004a0b0fc9f30b996907e4e30a4a690918da0e48550896ed07e43b0d69e50d69e70d54de0d54e00c46ac0b996a07e4e40a4a6a0918d907e4ab0896f007e43c066dd50569e804da1101f1f9035a33023c3901f3ca0049d4),
      (96, 0x45935b45935c2e924644996b439b3c429b23439b3b429b1d429b1e41cdea40d55738e11b3feda73e54c813bbac1253a93d51660fd0813cb7573cb75b3cb7583cb75c3cb75f3cb76d3cb76f3cb7713cb8c03bc78e3ac7493ac74a3ac74b3ac74d3ac74c13bbb83ac7483ac747004a0c33465139680431c73838e12837e8f53627972f9c162f9c142f9c18359c8b359c8f359c8d2d13d82d13d72c13cb2d13d62c13ca2c13c93417493417483417473092483345e6324e1131c73a3092472f9d762f9d742f9d782d13312d13302e92452d16a02d169f2c16932d169e2c16922c16912b18562ab6752ab6740918d82ab0240896ef0918dd29e1210892b31a99731a99951a9a7707e4b207e4b307e4c30a46040a47260a503b28346328345e27ba2f),
      (96, 0x62b67f63218e63218362b035255fc023e9d01bd55304df3e04da1360ef4a616ef8616cba60ef58501da71e6230035a1a035a6a1d994e1ce4ad0a50a41850955ff5d81bd52004d50f5e76951459aa1850a717642916e14204d3e55de3b81459af1398a34cd15f5cc9ac13a4841268ce0049d713bbb25b4ba60049cc004a0a0fc9f2004a735a0c0e0b995907e4dc0a4a6756c97a56c97f07e42c5976650569e504da0f56cfc35875f656cfc75716e0035a0e56c6b30b995a54d2c30a4a6806647255662907e42d54e7630569e604da1053715852771151f557501dab035a19035a694f8d2f4f8d344e89bc4dbf5d4cd1a2004a40023c384bcba10049d344995b4a2cd4492ca74a2cd3492ca4492c9f4839614839601f37874718d5461f1a2e9311),
      (96, 0x16e13e38e1173ff5373e5f1913a4751268d43d514e13bbae1253c13d51680fd0040fc9f16c18ca6b3f7f76cf7d76cf7e76cf7f7591fd6845cf74cf780fc6e66612db3cd1323cd1363cd1333cd1373cd13a3cd17e3cd1823cd17f3cd1833cd18613a46d3cd14b3cd14d13bbab3cd18f3d51670fd0030fc9f0738d60738d64738d61738d65738d68728c69728c6b728c6d728c6e718bd11d995070c98870c98670c96770c9656fc96e04d5126ed9eb1459ac1850a91764a516e14104d3e85e770e1459b11398b16de4a4004a4313a4951268d90049d913bbba1253c30049ce004a0d0fc9f4004a746c18b76c18b56b3f7b04d3e76af23b1459ae6991f36845ce6749c10fc6e76618af6612c66511a064a68064a67e1a9a7507e4c20a5039631848),
      (6, 0x3963421bd46e38e0e977716d3e59b8176492)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 9, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (79, 0x9a0e2c99184f98b6777d3d439744df9744e09692be95420895420995420d8e3d3295420a95420e80bd6595420c8b27af9421a09341a480bd648aa0c88aa0e079a7a879caf17d3d477cdada926cd289a7b489caf97d3d467cdadf916cd087aad190c4748cb1278cb1f08cb0e787bc2f865a5f8deb1f8fda5b8e3d3a8deb228cbd69815ade8cbdb980bd638cbd368b4af58a96ae8b27ad8a96e589a7b589cafa7d3d497cdae088e9e987bc24865a1285eb1884ca6c8316ee82643a815add80bd627f19667e98db79a7ee79cb1279a7aa79caf37d3d4a7cdadc7b2d667aa7ed7a999779a7ef79cb1379a7ab784a6d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 9, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xc2d3d5c19266a499f7a3e4bba245d6b2599cb149caaec6f8a59908c0e11fbf92b9a499f8a3e4bca245d7b25f17b14ff9aec6fba499f5beb344beb343baae6ebaae6c8cafa8baae6db8afaebb2905a499f6b053b7a2463eab507abde777aec6e2a8d404bcd3b3bb3c10aad006baa860aacff6baa85ea9d4b7b8a95ea8d3a1baa85fb9e7ceb8a960a753dbb8a95fb73be3b594a7b6611ab594a88b49cb8a941f8a9487a59904b4d3dab39267a499f2a3e4b9a245d9b254b8b146e3b146fca499f1b053a2a2463fab5079aff5abaec6e3adc63fadc5d9ac1267ab5083aad079a9d4b8a8d3a28264b9a753daa619f1a619f27f1904a59906a599059cc5fd9b9201a499f3a3e4baa245d8a12933a0942fa094919f92569e99159d190e9cc6009b9202),
      (43, 0xc491f2c31e79c31e7ac31e7bcb11f0991855ca3449bf92b8a499f0ca344ac9343fca344bc93440c9343e969235c8215ac72114c8215bc72116c7210cc72117c7210dc7210ec8215cc72118c7210fc72119c72110c72111c72115c7210ac7210bc611bbc611b6c51e6ec51e71c51e6fc51e70c491eec31e6bc31e6cc31e6da59907)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 9, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 9 254 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (9, 0xd00707cf8792d0067acf8af7cf88f4cf8b1fce0d9ecd0658cc85fe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 10 158 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0xd886fed3064fd88701d70644d60643d505b6d40dfdd30649d29f79d1859e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g27199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 1, 0, 4, 2, 0, 0, 0, 3, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0679
