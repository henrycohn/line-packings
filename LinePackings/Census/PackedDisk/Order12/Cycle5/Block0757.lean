module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0757

private def images : List Nat := [
  0x114e408d68b27512215718125119633aca200556a212121ca200d38b2d401190408d69b97512216718125119433ad040814611525100f8da82449a70114e408d48b2761220c200d55ba76b45e022a876c9020115671852821b5856e01224d3bd440114e408d2a3236121ca200d68b292121ca200d59b236121ca200d69b2340115682054619d30115782054619d30115682052619d40115582052619d612212510167199430053b3088a29f130057a3088929f16cae01228f3c5440288fbd22c9a467600957184a92217600967184a92215a99d04081661152b19ca200556a2128090a200ce9b2d41cd2ca59cb8180403093b522a79c6971013ab14245a276a04fbca8022a278204dbca80229e7a90119b142459e799011b3142451e7b10119b142451e703ac811a13aacadb204dac240229e7980977184aa220daa04dbc240229e7b00957184a9220d30053b388aa3229710099d98255227610119d942451e7700978184aa224d9204f6d2c022a2769a12408167115401a4c5090f2c6f4bc4ea9518971002332c8100917aa921224401a0d5d6ce732a2011533c6c812a4e300914b29633288100977aa5012204019d55cecc03aa811a0b2b6f213aa4019934c6ca05a2c22a671a6ae04ae61220d2aeaea8916718125119175a62011893c68a33aca100934b2347c8cb6d6c0241236c0cb9d6c023923b891571812511911290e300968b2751220c300977aa5464d2023ac35d60633a0a100954b27612a8e300978b13395da0342ab1a5c4940cb6d6c023923819d24081661154100d79208ca2a2f8091671814511938cd20232c35d5c6a4520232c35cdc6100d79288ea313165a66011c91aeb04095781814611d30095581912bbcad65a62011513be88951a0122cf3c544019d04081461152122460114f8d2cc12206011577ca8c331c8100938aad4331c8100968aa92121cc3009782a54121cc3009682a54331c8100959aa36332c8100938a9f4951478d982011c941a125081671194619ca2005782254331c8100969aa3433288100978a9f2838cb9da8023123619ca2005682254809177181451193]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x49a3f20654411cfafa2cf50334c02834d74d929fa2cf51014c6219a120d929ea2cf52014c607558e4d929f2186a7430d5c861a85069b29ec810334c0c834d90cd17d20d398364aac6c9550d8ffa9f65453d90260298dc333f680a3c00ccdb26c953cd92a61b1ff23aac767b203c0531b1d563a01477e7351bcd92a81b254d363fe6683018d06039a0c02318bf65f16fccd30218c5fa2f8b7c593e34af43180a63429ce804d4a5091427922851014c6646f8e08df1d90017b2002f24005e87c6260e87531a2fce02986c3b39f05964f182ada029868167b901956a170b322a164048f01881725014c4c1d9cfc051d48666e20b2c8e16590805033041b910626e2029894167c600a3a8058ca80655100ca9d00a065),
      (76, 0xb2cb4c853959f3a18595ff2f8baa5f174d7e32aa0d3af364a8a9d92e1a70772fc5ea67ce746c950d909413153af0b2c7e1659480caea1219e06080cabf17a12f0771b25445c242eb5174c0ca8f81959733463e668c79647952b093a513e18aa748d44f8529158e513e16206d2ccd1ad0666bf0b2be4a27ce0be2ea19a2fd2f8ba4834eb4cd17fa0d3ac3644de6c957944f822764b7014786199a9d3317000a3c60ccd6a6c89b0d92ad239f4910334a028fdc3335f059639473ec048677c051e111c0624bc176028f152f05e1b226d364ab68e7d2018c7200a3f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (30, 0x1aa0dbb541b56a836c16813c0d00405a05d0b40681681482d02d81a02d03401c0680942d02c81a01c0b406cd50705aa0df05a0546a837e06803daa0e33541bc6a8386d506e5aa0e23541ba0b40941681180cffe819ff9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x36457c6c96313b25b0666a44cc5be199ac8d915c9b2588103344199ae02cb1e1219de2380a6e29a962e1c69b22ba364b120c638a21d930195133d8f7a834ff0d92bf9ec7bf0ccdaa6c95cdc54adb63e4e364ae85f1868be30c15e8640ccd2048a1408df188817220ccdba165910189b7c31750032a7a66bc98cd75a19aeb7015f6202bec8057dcc2aac485558b06a428cd74280afb081520efe8cb9f09ed85a0387a41f4f483ec2d02b3d20f0034020f483e1e907cbd20ef0b408ef05009450461b201a36402cec8258d900bbb2088319fb2634194cd43818cfd4335d06634185d720539e4be0152cc539f34057d794e77b244d22e26868054b2b043886e5f16d901c8d91551b22a63645186c8a18d91469b2287),
      (52, 0x6a8398d50725aa0e5478e9b8f1d1b1a38e42d02681a00041a4d466a1c9069349b25813640187d9510054b48667ea364aec6c8010eab1c00a9683aac6e6c95dcd900298c6ca3350dc631b18b242d80a96329cea848a138054b111be2c3645506c8a24d9145091e0101524e1d9d482cb251b20aa08372002a4981642d019547034146206d143335d8595f52f8c765f18d906a0ba0d416)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (23, 0x14267ba60a5818c999a133df3052c4a73eecf990096284b3aeb7cd91561b229036452334552268aa2cd153b900c0f30530660a614b148a943df5287bde4cf7a480609)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 6, 3, 0, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 3, 0, 0, 5, 4, 3, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (61, 0x66861fcd0c439a188ae86d65d0db4c51b6b867b672cf7ee49ef1c60b3760164eb8310d605e0ba1b558a36b3146d6e19edec03db37e4a9ab830fd605debd0bbd7a1782f42f0dd0dadba1b6b7436dae09535b1ef1b52791601686cc2d0d98593b00b295c188ab02f0d10726a20e43441c8aac398548736a90e6b441a6e8834c510699a20ea3441d4a8839251071ea20e3f4e1c3a9438cd28718a70cff4a1a4294347d2873da50d8b441d12883a751074f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 0, 5, 4, 3, 1, 0] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 5, 4, 3, 1, 0] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 4, 3, 1, 0] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 6 55 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 2, 0, 5, 4, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 5, 4, 3, 1, 0] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 4, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 0, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 5, 4, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0757
