module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0403

private def images : List Nat := [
  0x23146009d2442b6010ca1218f95236450503024c2397710110950c55baec854c81024c229f71201281af572cad0188812a0fa49b7b3aa68480d40944010ca1228d849f683ae69500d409440105461aeb74d310088e332c99d57020296545834cdc610290448c55bacc730c400a9242a37b29802385581a48629c02405791a880104c521d1b4cf544850302cc239751201651293644ef758c40099242a3412014512f3644ef9404e302ca231358544e302ca23133abae68480d40944848c81028c229f7bcaa24400b71984bd2424400b71984a5a424400b7198414012412f453ced1019033a455de88ac04e302ca231338381230af4434ab0381030ab2434ab122b09580b719848484e302ca23135b404e3028a23133b381030ab2434ab1018822a477d2f00404e3028a2313303086122d58397303086121d7941750484a222b6834ef0504a22256834ef012aa9584d821c6ac00811a7672cad8480811ab672cad12270b500b7198400ac6750898b24a00ac8854877aa4c0400811a7472cad0480811a1472cad1224aa5811611c601190758cbac9023426eb50096114283aa0230d650912552e24480d819c455a824480d819c412ac02311571a12129802391781a5412a889580d819c4122909580b7198422a4012195819d601a024488fa2acca44ecb4d497100201182558cfa2250740c40099442a76031c2340979228a33982012515229614ae034149711943228012a13611d615240341497119663934b4c878a84024a2ca580b71902aa050302cc2397380946012c963ab2419c20125162a96819820124f52296a30c400a50429f7552c02305371a08532c02385581a48531c02405791a88559802385581a48341c20111362ad4a101250aed43cf17412cb54879a84092050302cc2397501a4e854834b2caa28881024e341b7920ca1028e2323703ac6854456a24ab38c40099242a34011c23414d9229613906012925323735182011d252216339820121452256032c2338958224a122403415571196448ca1028e2323714a003391661154149003415671194638c400a9242a37019820120f52254030c400a50429f5149040195673234141c40191662a92742a0230d65091234104009d4532761220401953732d40184c229d1b4d35341c20111662a92149460111663ab014106011d4532761298601115742f202a802305371a08029802385581a48019c20111162a92020ca1024e23235038c40099242a34121460121363ab675aa68480d40944940c81028c229f703aa68480d40944040c81024c229f5952e24400b719841009242ac77d5b004aa24400b71984052424400b71984,
  0x7581030ab2434abbbe824480b8198401157a3e433b60815e040195373288055ca23051b224604eca2304fa220634d82011d45221613d003495681194040ca12097a326e155c40191662a5004d82338978228a046c2330957224a355820120f5225613e803494981196546c02305571a4854d802385781a8835dc20111162a92151860110b742f2151460120963af2546c24500d919c403e824480b81984a3ee24480b81984b3e824480b8198420194b45433be4848e75b3960341a548e77ab960341a52018ab46833be48202d4645433be48202d453e433b60874c1030af4434ab85c0811a7472cad95c0811a1472cad64cc400a90429f75484401ad573131a4844019567313193450302ca23935756e68480d40944754c40099242a36ab450302ca2393395ea24400b71984a5e424400b7198481a6eb5009611420188812a4fb51b0121460121563af258ef3ab9202322720156a45834cdc648ef3ab220229e71201581af372cada2ae24480d819c448eb69b220229e71290401a93732372314600a9043a77301d285c456a28a650c400a50429f71201781a5572cad1201281a9772cad10152450c56c2ee3401240af453cad62ac02385581a48129040199583a76]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16120 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 5, 4, 1, 0, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16121 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 5, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16122 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 5, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16123 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16124 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16125 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16126 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16127 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16128 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 1, 5, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16129 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 5, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16130 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16131 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 1, 5, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16132 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 5, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16133 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 5, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16134 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 1, 5, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16135 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16136 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16137 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16138 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16139 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 5, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16140 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16141 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 5, 2, 0, 1, 5, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16142 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 5, 2, 0, 1, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16143 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 1, 5, 4, 1, 0, 1, 0] 8 191 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16144 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 5, 4, 1, 0, 1, 0] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16145 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 4, 1, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16146 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 5, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16147 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16148 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16149 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16150 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16151 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16152 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x26674c2667c21aacf10627d30627d4321d4b2850c93192f330c9772fd9cc2fd9e42ee2332ee2352dd9ed2c6fe82bf6422a775129ed4a29ede429eb272855ff28560027f67c26678425d22025d22124acea06314c1aad111aad142016db08a0dc23be0b1d6ec91a9acf2285cc20198021123e2027921f8de21e5b331d6f571c102f1b535a1a9ad91a9ad21aacf81901390a04c51880d214e3af1746ba134b15160b2315660d15660c15660f14e8c71327f512cde311641708cae110c5f30f89b80ee92508a7920d839c0c84560b049f0a04c709829704023c07cc2b08ad9207cc2c07cc2a06373607cc3207cc2e07cc3407cc2d07cc3307cc3107cc3007cc2f06314b0583bf0583be04023b0314e50314e60314e4031476020e2f0100f5000125),
      (91, 0x321d494bbc1b3192f230cb1530cb0a2fdac82ee2432ddb394ad7c54ad7ca24ace930a7f530a7c9473d56463ea7463dec2fdab72ee23a321d4e4953453192f430cac92fdaf12fdb002ee2442ee2452ddb07486cca26679924aceb30a769473d26473daa463e9e463ead463e2445d0a544dfcd4364c04364c11aad1306276f421a71421a7231930220197f2027901e55191e5f481e5a221d6f564175e626676640d0a540d03a1a9ad81aacf70627d930ca7d134a1a30ca6430c9e82fd9ad2ee2312dda2d2dda7b1164ea0ee8d03ff78029eddf29eb251d6f5c3e55193e554c3db9940637370631591f88dc3c8cf93b36f43a58a739f1db38604929ede329eb2637761426676536f5c435e68f34ca80336393)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16153 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16154 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x68a23368a22a68a22c7219d468a23268a2356c340c6c4f5a69b5986ee24c6deec26c4f3168a4dc1d688871acf36c32576c4ee569b59970d9ee6fe2346c340d6c4f5b69b59b6ee24f6deec36c4dc868a4dd1d68c96c4f3268a4df1d68a36bacec66315c6a30f567cc3b69b59a67cc3c67cc3a67cc3968a4de67cc3866315b6513df03174f63183764174c6318386207db6207da6207fa6207f96207fb6207fc5ba2115f349f5ba213618c8e60a26460a2655f34915a22003c8d075e01b95e01b85ba21b5ba21c5d19555cb4a25ba2185ba2195cb4a35cb4a45ba2175a224b5a22495a224e5a224d5a224a5a224c5881be5881bf5881c1590fb55881c05706d5560c0d55867554867d53123a529e80519eb45018d54f13104e92df4d81704c8173),
      (96, 0x8692e685a69381db0691515514e43815660e8fe7368fe7148fe7188fe71990cbae1164168fe7058fe7306bacee7b27327b27352019798daaa18692e48aa6888aa8258aa8268daaa28daaa38e93927b27368db2cf8db2d07b27338ca4b88b3d9d8b3d9c30a98b30a95c8aadf784aaa782686779507d8946358875947ed40f08c6d46de85c6627db2016d46de85b8692fa20197887d0f18692e585a85281d9ec7949df84aaa8826868794ffc14e4378365c983663182698d81ecc06de98a80543a7f75e97ed43308cfe208c9ab1164156de85e6de85d7de9367c1dd9662a607b27317b27347aa83978cc297946e578cc2878cc2777c64408d06b76d1b9662a5f75136f03175074953d68a22b68a22e68a23068a23468a23768a22d7395bf68a236),
      (5, 0x2016d89251ea8692fb20197b8fe6e8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16155 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16156 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (46, 0x20195ca234059b967ea232b9a232baa2342fa23430a42cbea33177a23398a23399a12eff0314e86317aaa00e789f09739e23bb9e23ba9e23bc9e23bd9d9e7e9c9ea90314e36317a86317a96414e198c2379b967d9a1fe930c98f98c2382dd9ef98c23a96b0d196bd0399202395c1b097cc5598c23997cc5496bcff95c1af9413e093174d93174e9314e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16157 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x9e2312a51e289e2311a51e47bb2201bb2202a51e26a61b43a51dc0a51dc1ba1b41a61b42a51dbea51dbfba1b40b914ebadb74ba8413224ac86a61c3aa61c39a51e45a51e46a51cd2adb70dadb705a84109b84e4cb830e5b75bc6b64bccadd17bace08badb74dadb717a84131a84148b512afb461091a9ab21746eaadd16db3df9710c5dd1d6fae063740b20796b18b89b0864daf1a70af2a16ae617b1d6dc11a9ab11aac88add143add131ace061ace06dab6511aae87c29ea171d6dc33db96f06373c0631600f8999a9cc55a9ab71a8667ca8667f06373ba61b4ba61b4aa61b49a61c0ca61c0aa61c0ba51e24a51e25a51e23a70145a51cd5a61c3ca51e4da51e4ea51cd7a61c3ba61c3ea61c3da51e4ba51e4ca51e4aa51e49a51cd6a51cd4),
      (15, 0xa61b46a51dc3a61c09a51e29a51cafa61c38a51e48a51cd3a61b45a61b44a51dc2a61c08a51e27a51cae9e2310)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16158 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g16159 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 6, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0403
