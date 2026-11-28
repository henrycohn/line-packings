module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1306

private def images : List Nat := [
  0x9428a7d8e0231230104871ab76c173010d250a976a1f19c5950104bbb8c86c84830216511d51280491a89742ed50806612b78393385cce1011361154900c27d1b6444ab7ca8a8d8e023123008d2ac1c55dd2c011919a6af38d77b45930104bab8c8a2040b2a2e23267011d3aa6f138d6d010c284af443dab5459301055b38c864dd50104bbc0c80308e940c35de885c2ae9d860231270388c128d1b5112010469228b836ef89e8abc9e0121a5754d0009979208a5444820197919d5b4d91010cfa2848201c9b4d8b19e3420189b468b19df28be8a9d8e02312393502b42a4019cb934d0101167115430215bb643595e853c482029681993434d0102567115482cce102566111475593010d1b28480088ab31c79a6b0a3d02bc9a401a0b0104a3220fa365743c4a302566121510116a36477957020193726b138d7774c0430af45220dbd440921ec22a27934d010115711569d591010cfb28487540430a165224d120065125673291ac2ce5cc60231279344830216511d5bc2ae5cc6023127010c2742b2436eb48e6ead960341a5754cc10216511120104871a8d5c2d33400440a5662a8f201d3659433c68820191a59433be480104861a935bad1bbe4a8d0e0231230088a332134d5d743c40b2a70232a720189756071aef2010d050a976a24fbb6505d460239270088c33a554de0ba3440b222e22a671200481ab663a6b936d05d46023927b4048301d451193b3848302925119174048302d451193bd40261232429e7b540261232429e7612697580bac0c2848ce1011661154758483029251191758cc1021451112010469228b742ed1200651293732d185848301d451193848ce10115611564484a30216611d5612715580fa204674195010d3b284845040b2a2e2326720193758c35d608bc840a21ec22a2775993010d1a2848940ce10116611542399355811a204601a151208fbc94c232d15500f92046011d53404dbc90a232697580bac0c2920ce1029161156b38cc102145111283995010d3b28481008ca29077da5000912550878d98e1415201117a30ce019d323051bd148040ce101146115234112009d7a288c1221501953b388c01848229d1a59934080491a8b742ed638d0202d2409548008cb38c35d64800954230c99d9d0440ce1025661154838cc1025651114038cc10214511121008a922076d2ce3004a922056d2ce01154309cd922160080481a4963aab100ce941056de8a100d0449457de8c008d0239499d99401194128cfbc91003993010d1a2848040ce10113611547c8482015681994754d020192409569404820156719948280440ad2619d49280440a14619d6,
  0x120c083aea23275338026129042a5764c04309d452216120c083aaa232d3a9802612f2429f1a9802612d2429f141840a2aee2327141840b2a8e232715459401053b38c8854ce10116611521280481a4963af40548c838c35de4874048302d251194454ce10216611521400651113732d484848301d4511964484a30214611d66c8d01011571156b80c2849aa451e5808c0b3aaa23269908c083aea232a9]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52240 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 7, 3, 0, 5, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52241 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52242 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52243 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0x4199b04199904199a03ca7f0212750192460092b3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52244 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52245 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 7, 3, 0, 5, 2, 0, 1] 9 382 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52246 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 3, 0, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52247 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52248 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 5, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52249 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52250 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52251 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52252 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52253 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52254 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52255 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 3, 0, 5, 2, 0, 1] 5 17 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52256 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52257 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 7, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52258 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52259 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 7, 7, 3, 0, 5, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52260 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 7, 3, 0, 5, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52261 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52262 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52263 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52264 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52265 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52266 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (61, 0x1e53e32745fd264e841e53e42745ff264e83234d08234d33255d3c234d1c24c958234dbc11497e114fc6100d310753900ab1410d6ca807688722e4eb0ab72209ef5a21cd2e21cd282047071f09ac1e550e1d29151cbdbb18d39e173be616ce0314f5f71bf5bc1a4af30f008c06036f1903ae18d3a0173beb16ce0615ecb409d9dc14f5f913f0fb11766d12e3b711497d114fc5100d300f008b0e0c610d73b40c49c00b826a0a908509daf9083db10763830603db0503bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52267 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52268 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52269 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (35, 0x35c8063392411145e13209b7302fa8304d892f997e344e852de4e9304e0f3392401145e03209b6318960302fa9304d8b2f997d2e4f6b2de4e818d2562c666d2b55552a66822a666c18d2582a666e2b5f8d2a668429e33e281d59281d5a281d58281d69281d68281d65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52270 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52271 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (47, 0x4b3d1d4b3d1e4a0a8c4627664b3da14b3da246275b475af011469b4a0a8b4921704869e3464ac741eb45475aff2de446475b02464ac045119e44534b439a8e2753d042727541eb4d40c7823ff0dc3ec0b43d41473cc8753bf0c32de5c039932c3a9b1939932b389b2739932d389b29399330389b2537b69b37b69a37b69d36b6a337b69c36b6a237b69e36b6a4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52272 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52273 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5e5238688fd55c470969d26369d26469d262688fd75c4711615ae65f75dd5e52375d0fd95d0fd85c50105c501e6645c730764867772058f0b558f197535be3535be5535df45d0fc25c47136556465d0fc15c50216645cd65567a64478163545e5e52235d0fc45c5016635eb9635eb8535bea44534d44534c2557815e522a5d0fcd5c470862f5d958f18d615ae45d0fca5c471060d8995f75db5e52295d0fcc5d0fc95c500f5c501d5bb55230764d5af71b596d5558f18c535bde535bdf5740ab42726b56ea212a667455275d51376355275e51376755275c5137665527b251378a5527b351378c36b72336b71f36b72536b72136b72436b720541ad7541ad6541adf541ade535df95246025136e050486f4fe2c34ec0374de2ca4de2cb4c47a4),
      (6, 0x6aa26f3047f3514042535dee58f0ce69d261)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52274 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (55, 0x7f45ad73e50b535e4573e50f535e347aecfb73e505784edc7e225f7dea1b3d413d535e467ce529535e36535e35784eda3cc7977ce52873e4f47bbdfd7adc1c6ef256795a8c73e50a73e504784eac7761c77761d17761cc76466a764fa573e4f374c79073e4f273e4f56ef2556ef24f7542a373e2f074c7a373e2ef73e2f17265ec71d6d27056d46fe41d6fe41c6ef20d6ef20c6df4bc6df4b96ce3406ce33f6b5eed6b5eec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52275 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52276 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52277 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (38, 0x835e37835e5888932f859b2890b0448fb04f8ce3808e6aae8d6ada8ce4064a0bbf8ce3818b4aca4a0bbe8ab02989eedc784c05864f448892448745b64a0bc1863426864f6f859988784c0684e3676ce8036b5eee835e1582449d824480100d3981b0b180ba78100d3881b19281b18e80bab0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52278 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g52279 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 8, 7, 3, 0, 5, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x94a37a9392e692197b4de6e891a22e)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1306
