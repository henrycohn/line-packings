module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0801

private def images : List Nat := [
  0x99009ad9ca11a0d4c2435bac0351a5356e0122456be2a34ae0122856be2a04aa61220fbb4ab99011bd14e3090db895581812611c913aa6012134dd6d9a8557101641a0d152e60118f8cd2b152c60118f8cd2b052e6122517b4aba9011bc988119cb34ea0122056ddea342a0122456ddea8198810093b2a8f81988100959aacfa094f9181661209152e401a517b5693398810097aaa71332c810093a2a2f34a840090bbb5f1600d5b2850921e53398810095b2a71728558101641a4d7190c2005792a91a204dbca04019cbb285161012419d5731479da8012225628537101441a1733aca100959b131a10099d9ca11a0d80055b48cc521e503a7651190aa467332c8100959aa2f61a0a200579228f64e2022ac33be8803aaa23270ba4671214e30097a32331224c30097a29f10115030916a49ed9b1c34d6c034165341ca10097ab1331299030094b3a6912a8e30092b322902a903090cb49e563a034d6c034965142e033aa55a66c132a023ae79a570b894e30092a32291220c200d5b39730094e30092a322913aa0332c54ce2a141157181251196a31478de40121e533a0a20055921b73410c20055929f71220c200d7ab97301190408d4b3a6ba31c34cec034165008d65119283aa93224c20057a29f114a0c200d4bb9691224e200d4bc1ab91011bd188119cb14a0c200d4b3969a284fbc90401a0d10097a2150732679204dada04019cb0091661150951e73424a20057a21af142cc200d2ab96961a4a20057a21f1a9a0a20057921af01a0a20055921af031478d240121e50285161012419d5919d44081661151b1a0a20055921afb090e200d4941ab8a85661012419d5031c34ce803416515ea033a655a62c35660232c34c5ea04d2465a2b19df415e60232a78a56e15a60232a78a56e356e012a457c52c34ae012a857c52c49013bd1ca11a0d78957918146120924ea0342e35b5e8b80944095073267980d7a284e821a515ea0342656ad2ea0096409507326789013bd188119cb7a04dbd24401a0b0522455a6d79c6900915b3090929e771009ada0a11a4d010099d1ca11a0d0094f9181461209031479ba8012225100d7a290e849a59204dbd204019cb0115371856a220d01011ac988119cb000d3a284e821a50204daca04019cb0284fac90401a0d00094409507326715660332c54c5ea1566033ac55c52c890179d14e3090da00d79284e821a5a895681812611c92466033ac35d5a89a8567101441a0d00917a3090929e7bce2022a833bda8011979205471a0b008d7a289073269b4e2022a833bda8ace2022ac33bda801156718549220d04e2022a833bda8030937185452217,
  0x61ac810093a2a2f3398810091a2a5771aca100959b131010d3a2856821af010d562856921f148eec8cea55b8c048eac8cec55b8c061ac8100959aa2f331ca200558225779e4a8de856a04033988100938aa9750a8e30092b3229010d3628568228f0189440956732711290e200d7941b55505161012419d6230099d9ca11a151214f9181661215a31478da40121e54484dada04019cb4504dbca04019cb5504fbc90401a0d1011771a0aa49a5b31c34ce8034165018958205662a4f201924094eb52274484dbd204019cb22811bd188119d3010d1a28567224d00895b38d25322979e8a9c6c56a04089e8c4cec57a840819ca10097ab133819ca10095b313383a435de80321a5732034d6c034965201d791a0a65523010d5b3a0a1224d9d62022ac33bda812a860118fbc533b31478d240121e533988100959aa373328810091929f7342440090bbb5f43398810093a2a3712a4e30097a31311299030097a393312ac60118f8cd35332c2011498d1f2a285661010419d361a040090bacaef142a4019cdbad3333288100938a9f7342e40090b6c9f4342440090b6d1f6042ae30912bb4ab04a0e30914bb4abba04daca04019cb05aa8119d19acad03ae811a13aacad8094e30094b326903aa2342e99acad142a033ac55cd2c6090e200d4942eb8a85361014419d735aa20118b4ce2f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 5 21 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (12, 0xaf3000b19000aec000af2000b13000b1800078e00078900078d000af7000b1f000792)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x2f46c22e01a72e01a92e01a62d4be82d4be92d4beb2d4bec2d4bea1f1abe2d2a442d2a462d2a472d2a452664b122d3d425e0f22c68b12359a22b507f2b50012b507e2b50002b4ffe1f19602aaa1029aa1329aa1529aa1428e2f422d3d925e0f327e2f8205b5b26637f22d3d825e0f424f6d02359a11f1ac022d3d71eb752216759205b5c1f1abf1dd0ce1eb7511dd0cf1dd0d01c9afa0516e317d9901b6fa515182c1a049a13840719846e188551100451169af90516e217d98f169afa15182b14013113840612813b11849c1004520f095e0f095d0f09630f09620f09610e45470e45460e454c0e454b0e454a0dca8c0cd34a0bd29c0af5890954b9089aef072ac9069ad00516dd042af303301d02168a01026801026701026d01026c01026b),
      (83, 0x48a64f46208045945b49e7d3431c7948a64c3b9aab45945a47e918431c7a44216a46208145945c44216c431c7b39b01d3826c342e8984136a2406ecc3c5c8d3acd203ace833ab12d3b9aef3f18d63b99683e369e3de5213c5c8a3b99673ace843ab12e39b0323826ce03303103302b03302d03302f03303003302c03302e37c3822d4bee2d4bed2d2a492d2a4a2d2a4836aa0d2c68b42f4fd036aa0c2b4fff2f4fcf36aa0b29aa2229aa2137c38327e2ff2f4fce36aa0f3068c02f4fd11eb7092167582f505d36aa0e1dd0c42f505e3582233484c83303d812813a11849b3303dc0f096f0f096e0f096d323acf0e45450e454431a67f3068c2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (51, 0x5888f9570f4c59ccba572d625888f8570f4d59ccb9572d635888fd570f4f5621c25621c553caf554dade53a7ad523d63556b223b996654dadd3f18db523d623de43a51420c51420e53a7af523d6551420a2f50035038c04eca0b4eca0a4fc3962f50044eca0d2f50814eca0c48bbe4460dc1000e1b4c83ab48bbe24d0dbb000e224c83aa4b0c6e2f46e62f46e744211b460dc84a8da12e01a1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x5c995266e4b06450255ca6515a34335a34345a3eac64503d6b18566ab6753f18d86ab0243f18dd69e121659973659995659a773de4b23de4b33de4c3683463676292625fb0625fd53f18dc5a1e556599725a1e575a1e585c994f66e4ae6450966599945a34075a34085a3e9d6450a81b723963f3895e48575e4856626f356162fa5570fe6064a95f735f556ddd3b99693de4e33f18da5e48553de43b3b996a3de4e43f18d93de4ab3de43c5d1bc45b2c495b2c425b2c415b2af75b2af65b2afc5b2c2e5b2c3c5b2afb5b2c2d5b2c3b5b2c485b2afa5b2c2c5b2c3a5a1e2d5a1e2e5a1e3d5a1e3e5a1e425c9a5f5b2c1a5b2c185ca9f45b2c005b2bfe5a3e5351422603303a033037033039033036033038514217514219514211514212514215),
      (96, 0x742f580e1ed40e1ed30e1ed27d98537d98547c98987c98997c98975b1a925b1a915b1a9f5b1a9e5b1a9d806f4922d3cf25e0f67e74c2205cf77f661e22d3ce25e0f57e7441205cfb5b2aff5b2afe5b2b045b2b035b2b021f1abd7da18b7ca1da7ca1db7ca1d9741b2a741b29741d96741d95741d947b13317b13307b16a07b169f7b169e72919f72919e7191d97191d87191d65b1a8f5b1a8e5b1a9a5b1a995b1a987ad0dc0cd34b79d29e78f3d377555876aca375acb97431a37431a27431a17312de729e81719eb2719eb1719eaf7015cf6f17ff6f17fe7015ce70166b6f18235d189b6c3eca5d21e06c421e6064aa69e1226ee2896ee21763f3876d74f363f38a63f38b6c347467628f625f42625f7b5a1e5e5a1e5f5a1e615a1e625a1e63),
      (96, 0x5621d35621d55621ce9115eb91166591162790464c8f98fd86b24986b24a86b24888995b8e2cd48e2cd35b1d395b1d385b1d37562e3f562e42562e3d8d1eb4891f1b7318d5891f1a8c95ec8b98288a1ec9891f138796c78796c8869da1869da2869da087935b87935c88996b869b3c869b3b5b1a955b1a945b1aa45b1aa35b1aa2879470879475869c96869c9a869c9585ce2c56354f85ce2a85ce29562b1b85ce2b85ce2584c78e2f46ee56354e8147396446fd83223b7c9ba77c9ba87c9ba65b1d175b1d155b1d145ca6be8268ee81504b5ca6bc8268ef8150b65ca6af562e43562e3e5ca6bf7cae4a7cae49741c36741c35741c347b13d87b13d77b13d671937e71937d71937b5b1d0f5b1d0d5b1d0c5ca9fc8268f88147365caa00742f59),
      (60, 0x5c995392d14a64502664503e6f18d05c99509ac9889ac9676450a97018b78d11da983ad199e7b499e7bd9821dd625f5d5c995166e4af64502464503c9711a096a680659a753de4c295218e625fc05c994e66e4ad6450956450a749e7b249e7bb49e7c194c54093d2c493e76a3b99593de4dc3de42c3b995a93d2c33de42d5c9a6e92cdb56447156447296f1a688d138d8baa09562e2d562e31562e35562e2c5c9a57562e30562e2b562b2144218744218a442184)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x4421f4b822f4b7159c44216e44217444216d44217344217244211d44212344211c44212244212144217744217b44217a44212544212944212856215f5621e3b6c9cbb5d3dbb0e11aafe7ceb454b748bbe3b353a1b24ff6b25006ae9904b5d3daad99f2ace4b9b454b8ad99f1b353a2b25079b2508344210b44211144210a44211044210f44211544211944211856215ca9464db164d4a5c5ffb0e126afe7cbab2934ae9906ae9905a5c5fdad99f3ace4baab2933aa2168442161442165442160442164442163a49275a945e3a849c9a5c601a49256a79915a6190ea5c600a49274072ada072ad9072ad8a33451a3344ca26b14a26dd2a26b13a26dd19e348c9e34569e3443a16b20a06b199e343d9f6f449c69539e34539deccf9c69549b38ea),
      (63, 0xba189aa3344da3344ea3344fa33450b99236b8215db8215eb8215fc11855a33449ad99f0a3344aa3344bb99235b8215ab8215bb8215cb711e4c011bbb164cfbed3d6b0e0faafe7d0b4599bbf62f9bde120b0e119afe7cfb45f1648a650bcb38ebbaeea48bbe5b353b6b24ff7b25007bba8a7ae9907bed3d5ad99f7ace4bbb4599cae9908bde11fad99f8ace4bcb45f17ad99f5bcb344bbae6ead99f6b353b7b2507a59d006bba860ba1bba4421f14421eb4421f04421efb992994421f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 8 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 7 111 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 3, 0, 4, 5, 4, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0801
