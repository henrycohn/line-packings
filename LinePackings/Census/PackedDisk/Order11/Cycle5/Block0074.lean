module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle5.Block0074

private def images : List Nat := [
  0x4cdc405542341a850804a41cc99c4033a645d52c8c9020128e62a27a99d388069611499b080a40c253cc2011488d1f26b08012150951e780912a00ef511823008c74533aadf49204a81804601f2409503008c100cca112f92a023008a642547a411a2893339891c44a950074b08e62040251d3544e692840a41c4624ca20054741126bc04550476c91090048a11a77aa22ab8c09a144644d2408147308a8bc48950078a88c14d84055103397500912234ef546a2442403bd4460a6e302905118912880351d36452765671515e81001361151451e7199020128c9aa2f3100242a4da3e22718049aa8c8a408119d064eab2c0024488d3bd543204024991551f30114f11db44404401a0e6aea99c0024508d3bd53048c24369179560408d06ceab2bc44019ccaae698a0025508f3c593740c015552434ac0115111df4449c0342a2595a893448a44079a88e78954980e961200611549a1f138ea35cdc93008c89880129927d22930804522717d1a61008c54d31a3e0e30093551891c00674c8b1a5941180463a914cd7040804a326a79e42552203a584710c0122127b6ab42840251d3644f21228f01e2a23044019cc5a67488880331534c68f01848839a55d662019d322d3165208100926514f3804893c078a88c00952880e9611c000912234ef544460114c93e91481020124c8a9e70308e4ceab19e20711934d2271ac0c22a91449e7198024508d7c5530288c8d1233be559ac6971e2c20006121b093caba9e7562a240090f0288c9d1233c5e011a4d455657c40464e2a48cefa08c023a0c9a6ab7d14204cd02312600912235f454402342a8595b2788c0231ca8d26904942044ce2312da2040899c454e6a2004f341146b14400a269228f9510203ccc22a2012215334ab74c124080f3308a8d5cb1a6079b0801180474989ac16fa28808a04664df59204d200d05a804650499b8d08d18404d0233972122150156e3323451012718486d24a2020e3090d1100662234929e651002a41a893e60232824adc680a8e30268511911518404d103396082046ab26e594103091553e4d2cc04654495b8d004d44644ceaa471011951256e34a82449a02ae0670e69ab2260114f308045428f921a23008e44d7583446011909a6ae580467548b6c112100d0a2a697118012215234ef54800232624adc681802451d28a88c5008c9893571a12a2840899c4624061224e69570acc48850055b8cc,
  0x8a66405542339a600a55235f152406149b0a3cab4beb2202281198b1100eab20b4cce201ab322d3163d3389015508ce68804a4cd14adcdacdc02244a644e04c4809a846735f5910106184858a8c01a688396512215980ab71980232931256e3400464ea24adc685248101e661151920403558e82ca201193524f17d14400914849af38912abc078a88c510024520d93cee3008c9aa9148c4aa46603a58474e2c202a8119cb0114fa88ed922117d102548c02304893e803c5446452c2028e309528bd4404d02332b57a880930c2441f1510146184894902011e662a9100952891e74b2934b080a40c253c02449e469e2aa090dac8078a88e00954891e74b266836b300d2e22ab030093531c91808a954477b51001152a88ed821d19a880a38c243448856403bd4464902012ae62a2700914791a78aa6033a9122c6964a8e300535410d29804756091adb2a38c0245526246022a8f11db24426e30091551891c102012ac929e720048929a77d23240804ab22a79c0674e2458d2ca3880342a893563a288013cd0449a012255234ef54502011526468f3c4ce9d0034b08a3410204a8c229e29b0c0a410453c51618147208a93c024508d3c5539100242a0da3ce2610069a20eaac4e30093429948998400a9042a4f31002429afa4667a4e2f515a8100c20118a7267489880121506ca8f9d5235b8ad818111228d0157233a5030095531c91b880121526d2270100242a0d93cedaac6981e6e2026243da02ae86840069344b2bd14800d4689657a260811c9acce35b5c40094c44a913c50f6d04b91804810025310fa4ce040951a32677940a121f4934b138232509883008e8ce8a13106011c60095423e33625cc20053321548cd8400a2642a8f040d26d50f2ac62019d522d3364440232668a6ae5818400a2642a4f9514403d02332327d102540c02328f510126184883e913cd434b080951e78a869610134b880aa8468365461011408ce5c5ea2028c309124c584051c612a498b0809a8467562961013508ceabe8a2024c3091003d44049861220251006a41cc9a4c40090aab64f8b28a2024e309103204024a2c551e6408048518a93c4c200d4821d35b22a2028e3091211006731759a62d342b300d2e229f1a204a9180464e2a2028e3090d6008aa08ef9220812a5401e2c23a06756601a584501c46267138d7530048911b57aa319b080aa04672c460118e8cd35588067448b9a594,
  0x355a204a0e229229acc0a410463c0c2522993ce35c5f42024c3090b]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2960 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 6, 6, 4, 1, 0, 3, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2961 : ∃ w, groupOk (mkPar 11 5) tab11 300 [6, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2962 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 7, 6, 4, 1, 0, 3, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 5 16 26 [
      (66, 0xacfe582b3f95000a8f82b3f9801d01ec07609301d0394163e3f01d818c15877b04d06f4073ed002529d8075e201022f243f53330f041c0393e280ec7378094a750cd2a28334a8b0cd2a30393f980d0acb4363f260d0ab78333d560ccf554333d520ccf544333d530ccf5503139640b83cf02d3ce10acfc942b3f230a4fc88263f26094ab541d46940890df82140d8078c00c1d469f01d01e81a4d1601d81c00740d001d824819332f058f9780760620561e0813441604444800e70760363b380b043701cfb3c094a7401d787c0482ee009072c002a39)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2963 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 5 16 26 [
      (96, 0x24d776c935dd52913ac49f8b7d24177749f8b3628e3c548683502853a94a14ead27e2ddc9d762f2417148905c4e26e0bb86b5e1f2661e086b6062214ccbc66609225910586660622521e088f3e5e24d7150935c4e24d7148935c501e8ab54852fe722e0bd0905dd523d77548682f4230bf9c8b82e82223c588682e8214cc90821ce920043d4552bea1f8afa87c3a0d14d0e2c7a2ae81e8ab9c7a2aeb1e40bfc77080c1d40ae07310f51c00ae0568b361ba21800482e815a2df46d75750120bd0568b3f15a2dac6b60921a5072c665e1f1920bb8624a74185f4405e762f15a2ddc5d755a16903605976f615a2d90568b7015a2cec568b62154e7c0534368110aba0511ce91382030494eb11253a7c462fe71253a944c4ea91313ab44c4ea51313a7c4b30031313ac44b2fe71253ab4462fe3110ab9c4202ff),
      (57, 0x252ae7094aba0b92aeb2853aa4c47d102417150b4300330d0360b92ad5301072cbf4416214bf8c2243680890e2cb639f02f4e834bb2bea12518cc46332f1251920494639118cc90b92ae82e4ab9cb62bea2911920b42fe72853ac49f8b7027e2d90b276f62c4bf9ca982f42a97754a14e9f2b9d568905c502b529d0aa3e5e29118cca44ea527e2dac9f8b3f2a60d40a68f152913a7c6e7575241776c6d88601b62188a446392913ab49f8b6227e2ceca982e829a3c58935ddd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2964 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 0, 0, 6, 7, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2965 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 6, 7, 6, 4, 1, 0, 3, 1] 4 11 w = true :=
  ⟨unpackIndexed images 55 5 16 26 [
      (25, 0xd82f43348f3c4b92ae9360bd34d82f473899d54e182f3334aae4d72d15378cd4cdc873e36cb034d82f4535503f4d72d14354ffb0d23a1a344bd14ce40d7334aaec263f4432ca070c939422e4abb4c60b40)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2966 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 3, 0, 6, 7, 6, 4, 1, 0, 3, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 5 16 26 [
      (96, 0x4a9776c3c10ca4b167352a5ddd4a977552a5c4e0f043303c10f54a4af45292be84a4afa9292be349c0ae124106b464f4d5233cbd484e5d91e3978470e52cef2bc946963491933423bcaf20ad4a772a8f8f9163ea4438fa59146ff13d6256514709d3d620ed0e3e920ccfa7111463b44518e4fc88931b5d59d114648451c2a4f588253d620990e3e9f4494cc11141ce4494cbd1141cc438fabc3339f11a4cd2cef2f474360d990a5df23bcaf6d0a5a1642993ac9644034260ba894874840d19b08f3e5941caaecef2f45411035d0341ec400e594fe871b3f2204cfc8826175d59cfa3d573c50ffcf144020d8fd108f5dce3d6224cf846483d962e0f588123d6204cef2bd13c8ab783643643c4cc90552bf13bcbd0c333cf70ccf3d8ed39e83a8f3e0ea3cec3a8f3ecea3ceb1cc4198e803fe3982b64e50b3d),
      (96, 0x59230906d886653a2d8962900b1b5d5d94e8b645863fb95f90021ad824c6941ca1920d5c6483581892a014d88245763091589002175d5d95b86e2165dbe158900b55e2d91548fc354e30905539ef51114f5434054144739550083d52e2d906d755a53a2dc14b8b7753620454b8b6252e2dac5d757552612394b8b7d5260bd146762f51114f14340405042030bb2be34a97105312d174a977392a5c3f0f041993b2ade4f82cf53c40404ecab9d39762f4d1d57d114ead3d62df53475644493ac53475614d1d58d114c511a50739375e1f4dd7880624a8a0d8730cfe70a93d62cd8f58bce175d5a0361cf33f9c7f13476f34d1dbe13476f64d1d5813475620d87378361ce50d873a45539f13a8fa7cea3e8d3a8fa80ea3e8c1447378e804204c8697d2f82f44a97141312fe74a971492c58b84be0ba12f8350),
      (67, 0x17c5ff25f0ffb1713cfb4f10ff93c43ff5ecfd11798365464cd1979873e464cd4d7753332fd06f4bb39ef5c4e7b8bb2be85d1f1f06b40e55ca224d4b89591450d91713ea02b529d8aa3e3f29118d49f8be75be3f0c6d88611b6218ca4463b53a2f954e8b3b5addbe06d75685addbd89f8bce5b23f60fc8bce27e2f246b5e202661dec6b6063214ccc509835425910290983522521d248f3e665add5bd6b75625add58d6b75643c501088f5ddd3f22df5694eb122e0d40888f153f22cd8552be83b4fa80ed39ee5111524f140543c50100f140561cc4331670420)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2967 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 0, 6, 7, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2968 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 6, 7, 6, 4, 1, 0, 3, 1] 5 22 w = true :=
  ⟨unpackIndexed images 55 5 16 26 [
      (24, 0x344bd3ce18365604cd18de33463720d94d22f4f3557fc8d12f4d3860d918133485fd0ff8d22c0d32ca0518858d2604cd08de3342325634986281461441ad830b40344bd1ce18366604cd2d7f43ff)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2969 : ∃ w, groupOk (mkPar 11 5) tab11 300 [6, 7, 6, 4, 1, 0, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2970 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 6, 7, 7, 6, 4, 1, 0, 3, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 5 16 26 [
      (96, 0x6ecb701b3708c6cdc2399c2eba6cdc259a72de86a12771db3efe764bbc1d73eb369ccd29b7834e6421ee1a733416de0d3549847b7557b05a73340628b05dcb2eba74e11d1b7834c3f9dfe4fe77887407925ce2ef073118f5a7333d72cbad9c9834d7260d2d2c5fd74b17abdc612974b17ac5c52ab770ccd01c3333c4a4af952c5ebf4b17b05292c17700bac1292c306c12bf9b471446fe0ce5b470a16f621b9b03dbe6b89f4dad45886ecb6f1b94b086d1c521b7833c6d1c2b9b3870f6c0f729ae27e76b51635a72de46ac9f9da83bc86a0ef25a83c0b6a0f031ab272e6aca045a83cc069ccd11a4588d68a3ad59c2eb0670ba81a187b70349c519f588f67d62359c2eb666d62518d27406509d0198271465cb0c1942ab7650aae1942aba64962519087b7634aae18f2eb663cba818f2eb0634aadd8a2c30),
      (4, 0x6fe0ce9df8f0a670ba91dc8a10)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2971 : ∃ w, groupOk (mkPar 11 5) tab11 300 [6, 7, 7, 6, 4, 1, 0, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2972 : ∃ w, groupOk (mkPar 11 5) tab11 300 [7, 7, 6, 4, 1, 0, 3, 1] 7 63 w = true :=
  ⟨unpackIndexed images 55 5 16 26 [
      (10, 0x75cf859e340fe78d03f5e340204ecb451e62a48794fd11942abb78d035de02f45)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2973 : ∃ w, groupOk (mkPar 11 5) tab11 300 [7, 6, 4, 1, 0, 3, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2974 : ∃ w, groupOk (mkPar 11 5) tab11 300 [6, 4, 1, 0, 3, 1] 8 62 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2975 : ∃ w, groupOk (mkPar 11 5) tab11 300 [4, 1, 0, 3, 1] 7 30 w = true :=
  ⟨unpackIndexed images 55 5 16 26 [
      (22, 0x78d0066064afd8146b6def5ec180d70fa012eb07f98e45fd3bc37bd7afdef5ec07e934b1f80f247d91be1f440197c990b9f262e27c4fe1def5f1f7bd7c75ec06147ac9ca1e81adb)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2976 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2977 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2978 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2979 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2980 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 0, 0, 1, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2981 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2982 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 0, 1, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2983 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 0, 1, 3, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2984 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2985 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 1, 0, 0, 1, 3, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2986 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 0, 1, 3, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2987 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 0, 1, 3, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2988 : ∃ w, groupOk (mkPar 11 5) tab11 300 [2, 0, 1, 0, 1, 3, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2989 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 1, 0, 1, 3, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2990 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 1, 0, 3, 1, 0, 1, 3, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2991 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 3, 1, 0, 1, 3, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2992 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 3, 1, 0, 1, 3, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2993 : ∃ w, groupOk (mkPar 11 5) tab11 300 [3, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2994 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 4, 1, 0, 1, 3, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2995 : ∃ w, groupOk (mkPar 11 5) tab11 300 [0, 5, 4, 1, 0, 1, 3, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2996 : ∃ w, groupOk (mkPar 11 5) tab11 300 [5, 4, 1, 0, 1, 3, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2997 : ∃ w, groupOk (mkPar 11 5) tab11 300 [6, 4, 1, 0, 1, 3, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2998 : ∃ w, groupOk (mkPar 11 5) tab11 300 [4, 1, 0, 1, 3, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2999 : ∃ w, groupOk (mkPar 11 5) tab11 300 [1, 0, 1, 3, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle5.Block0074
