module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0070

private def images : List Nat := [
  0x510147890d940c02014f121b28188053262355d0408083388c8d24a9d2091b98a200c0011931196e820403220453e5460804440ce5ce8cace091b98a200d49c12373144018c203a6462634508c0754886c24a0100c988cb7410201912740abab0041324851df580082548cc4c68e000091b98a200c020948332349b800100c82454f69006129c8ac1b30118a1469279d260104862ab27c440219ca65669890023310e9d57030810411cbacd801188862ab27c44a400923520d7814412186aba7130810911cbaa59193e8a3b00448c48500cc255d38d66b8b86901187009046495489de24480481a8e5b6907c947600891808c121c6ac17302840220d3835e00184a8224f2b402500cc24dc9881522022c72467030823291593e33aae2e1a40461c023114e6562998880428d27d5b00204451991a4dc030048229f28b000119c884d6568046611d49452b3005072255595a00114264a0f3a406111885468f9205201206a396d20142430d574e2022846922906be147c9476008918048012069396d00082430d372e2254806612ae4c404608ca4564f8a840a30c89c4af50a80220d3835e02098e42ab33c4117c947600891900c121c6ac17300040220d172da02098a33a754c080608ca4564f88082550cc8cd2e041f251d802246001046522706bc001118854e2778940a208c8ccee945f451d8022460120065126c8bc0011146646697000a2022c724670104a6229389de00288063a0919e938bd834808a380c2229c8ac1b301002430d372e33a45ec1a40451c80508d24520d7808253248a44ef00040238d062573354406c1487944e04e8682565682848cd4f19da8a01461119074d2080a75338ab4b242a1808831cb2c414119447224d902823288e441b3154807a18a89c0c988ca2411478a55201e862a2702a861119074d34201f2545a71a452a1808831cb28291119447224d1566403d0c544eaa4404409c693448a180d93a0b2d52392dd06980451011a326f38d201218433a33aae8a945e020d2c3004861206a3a6b0118235150449e20120861aae5cc0451853641d54ceab7406901187342a014dca23120129c441a70ab4045184c74a154a840950c88bcad20054519919a5c810254341ed2ae919b1c34808a3a8807d27169c6951011a4d8f38d20231028aa5479c046204aa424f39002a30ce8cd2b1224403e8c544f09d58e1a40451c48a1011539933808a409f4849a7,
  0x49068080b239804484a30184740402224aa35e7888c0855122b5ea3081093aa55a5801188a732334d400119d2825656814c201d09246702a44031d048ce03104a821b2ab88072982446923101453c486ca0640a8a88093638c020a48550ef8b00433a0ca8d335485543c048a98600a4878091530c25510f019b281004a326232dd04008e340486ca8a012069284f4518a151930112e81a0e01855915ab4a98011a882c66e0104643a0bacd80149510112c71804138cca26715564b48e0e6100684aa67080c22912a40ce1018452004130d2a262f50082522923be2c00808242477b560040ce10184520805090e336159900e341426a25400082430cb74e240394c30a28a488062a8613d12800861218a7d2330104e32989ace2a10106650b19ba917ccea62480100c28208e5d66c40a4032895645f2abe2753124008c01114e62675808062310a7cab020046431cbace2000888628f19b80222146836b3700443310e5ceb00004032889645e400986551338bc801290ca1e3370000119482be2c12010352456bd403104a721b0acc8053982356124180e1208aaca2c0104a439879d604051931196e820c08090453e93608103388c4ce8a0104a432878cdc02284861aae9c4025008834e0d78004730465c248008c46214f956020110a341b59b8024114664693700061208a7ca2c000825190d84dc24280491ab06bc045090e336159808e341426a254550403308974e229200481aae5b6927c4ea624801180e854482b64a03044451478cdc81524d019707100c2090e32e1598142019844ba710018e988c55c111a3e67531240084802892a1e2f680c2229cc4ceb010208911477d192a3e2753124008041190c72eb38891201944ab22f14a003209453da03388c12a349200251186726758014011a482be2c049f13a98920040019d0230699a804130caa26717894041a922be2cac9f13a989200408484830144638020288891e2f6900c544487d246201547890d940c02299311aae82000229e2436503008c754465c2489c2a91b98a200d484d2373144018109a46e62880300823418e4ce8a9d2291b98a200c4031d511970920041220a91df46023348dcc5100600046711898c951acd237314401a938a46e628803027148dcc5100600048811477c980208ce53131ac8041224c51e34710023394c4c6b2002291b98a200c030991229f49200a23262355d04524f2022c5a467,
  0x6514e980834c0c0309d05112c9d00613a8a225919094801246ac1af02882438cd856668480440aaa7b44aa008834e0d7c004919d56ac6921810931c34d54230114628b19b8c204a8e81569608c0a49482be2c0308ea88cb84914548808b1c919c440229091dab7018411a885c9f1a494c880834b8c03088ca29317c8023115463e299808a11a48ac1af009046515389de6940027128c4ac52400ca2559179840922152b56e142403209553da47300650a888ce04051c690d6d4380481a756ac6902844619c99d6022014c450f17c80811a0472eb363a152012c54ce37101499a035b50220154448ef6c18aa1013741233824a644041a5c6041c69100812980530809ba0919c068004e2498958880922153b56e100d2442af6956201a089d5ed2acc0141d2aa5656880642a548bcad0118613a12aad30ac8ce101246284604a08a15af508c0449542be2c01844729899c688a484a301847404402152a1ded80184128c87cab004a024180a231c0011428c9af3a4002284c93e2748212338404918a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2800 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 6, 2, 0, 2, 1, 0, 0, 1, 1, 0] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (96, 0xbd37e03545f8044c3801130ed044c3841130e7044c3d41130dd044c3ac1130de0bd37b82f4dfe0bd37bc2f4df5044c3902f4e05044c3c02f4df6044c3941130ea044c3702f4de90bd37e81130e9044c3e03545c9044c3dc3352b50c54b483152d306931dc3152d40bd16c82f45c10bd16cc2f45b70bd17142f45b806907d42f45be0b4dcb42b208603ced54292e5e088b5240f3b5709ce910222d8609c6dc4273a4007d2900242f1c088b610217f5707d4a641f4a3f0760cdc1a4c8e06217ac14365c05cc49414365d050dce413231304c8c201130fb044c3e80247b002c65400b372d03ced6c0f3b5800458c801155701859580d480400459180d1ef30185a08061655009a2400247fa0087ba80614dd0091ec8021eb000459ac01160e02c655c0936d701855600616570148f7401165a0087bd0011675),
      (11, 0x2f48a30bd229c2f48a40bd22842f4dea0bd37ec2f4deb0bd37c42f4e020bd37c82f4de6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2801 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 2, 0, 2, 1, 0, 0, 1, 1, 0] 9 126 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (19, 0x431b7d100529c3d226d0f489bc3d226e0f888cc3d2d9d0f4b67c3d2d9e0f8888c3d2da40f4b6983d2da50ec9260390ba50e42e98390ba30d84bb83612f0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2802 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 1, 1, 0] 7 22 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (18, 0x15124ac535b1c14d6c6c4b24a7140c3045030c3140c3084e2210130b7d44c2df4130b7cc4b24a61242e90490ba711c2ad84412ec1104bb44412e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2803 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2804 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 2, 1, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2805 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 2, 1, 0, 0, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2806 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 2, 1, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2807 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 2, 1, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2808 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 2, 2, 1, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2809 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 2, 1, 0, 0, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2810 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 2, 1, 0, 0, 1, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2811 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 2, 1, 0, 0, 1, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2812 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 2, 1, 0, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2813 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 3, 2, 1, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2814 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 3, 2, 1, 0, 0, 1, 1, 0] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2815 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 3, 2, 1, 0, 0, 1, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2816 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 2, 1, 0, 0, 1, 1, 0] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2817 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2818 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 3, 2, 1, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2819 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 1, 0, 0, 1, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2820 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (7, 0x631f2e1802ce85e00a41747ca05b1203160542457911d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2821 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (36, 0x264755c9610f42650f08962b56231c4a09510ec249f61c9106032380acc8c713122c751c887c6621dc2fc8770b92107b0c8207a216cb2d85b121e20056ac8032f61fe45f45b2b501f47ac47b43b31e4537c76079e1d40ac47203241c5f1306e7d901b018146614e31ac0c78689181198c9c064918d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2822 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2823 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2824 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (39, 0xd8591735d6bd8d55915348a3f0d128f93392d907500a13342cdccb7729320b27cc64c8b311f67cc2772c2acb270c17d8a254b270be32f42f59e68ba7d8a2e0cbd0b707371d81e80b407492c81d24b005b627d3210af32cc2b5f6249a2cee2ace8aca867a229ccbac9d05812941d10a304cc28469ac9f4b7f27416089a1b6a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2825 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 5 14 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (4, 0x258481c962c9a37452b0da9120)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2826 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (1, 0xde910e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2827 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (24, 0x3f8597cec3a864102f98fc00f640c4aad00268d3f8d12cfc032a3b8ea8cfb2d913e0bb8cf63a883d8ea1cf500c33cca194f0286a3b8ea30ec3a893a8a1f4e90b6a39c0b80e41b2a388bb24e12869)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2828 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2829 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2830 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2831 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (22, 0x430ad350b1d20478d28d1d344746c43c91b12244600ce4f502df4580ac11434c8448d28910033643043a50f02ae41a455906915741a454d0b1585430b2cd0b32c6420486d069158)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2832 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (24, 0x4c07bad2e16594b85a11263a98480cb812e346046cad511b2cba498ea592d12a5498ea5d2203c74a80ca1263a9d4a47971291674498ea7d263a9e490e9fd201d464880f3920158f3ecb65868915d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2833 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2834 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2835 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 4, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (84, 0x63cd97d557e5463164758b4c8d3ecb60cfb2d854e8c4a589593f3e0a0013a313454946c9526c79535f6d987788a535f6d51d4d3f614b2591d4d4147513fd7f1c885fd0a89835f63600bdbd7f61e6535f6d17f42b65fd87d8f35e315f0b395637da65ec1cd13f07a45e41355557e5322ccb01762a685d178a1732a8a1b019a93f07a35c416756e05875b5dde56d77e85a93511695c7a58df6b96674d75947721637db3585c339396d85549b7a15c776b57c50b55c79d156858913f07a75041b8d3f07a85601db157011a4e5b6b1557e595211a59526d974ddf6b1515ad153cbd654d7dc55296af94867ef5184dcd445dee50d2e313206aa5041b413f07a64f0189d3a13f84e5b7c1377dab4d411313206b0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2836 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 4 7 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (47, 0x1c10dbb6f80471bc91656e9140dba63ea2584945ba4d4c258b3d5b95c886d802c1b478576c98665b15b016b93f7d557e58535f70187502d535f6a98c59215ec1ce91d63db5fc52edad7c6e6adf969a871116991bc07b32d3695f6e1a35975680a1499e5ad867403913a31c260dc6a06c066d535f6f97f320e668bb6999283f4c81bf93f07a565a459594148a650c71d7f14cc64cc86d919191)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2837 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (46, 0x4c07b75301ee74b85915ec5e5279d1e453047eb4c11fd9ca36db7a9bd493068854c1a235e815765fd3309e7680579d1b21e832b279d1c292e3385794a6c5e26326784501ddf00e4771f29ddb11f9749ff89d9662e5b5db99d7753b755e5116674d8749ff85396dc8549b3f9c88809745efedc8880a739c13d4471087341959ca18f34e5b80dc8880671905d9c641757111cf5c209a6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2838 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g2839 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 3, 0, 0, 2, 0, 3, 2, 1, 0, 0, 1, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 26 [
      (96, 0x982357a5e90a497639e62f82fc9693dce3188378be0bee2a749d8a9d2a6597a759516ea25763d19516e68b005b8829a2360a47f68287b9e52164586d30ea5133a293df6924c2d7092ce8b21878b89091bc4c289eb7d59089f5451c8be1ac2492b67918ce69f64e9e9161439485ea19099f2e42681990230bcc28e228f85775486525845de163d8fd78ee2d1a3886da8e21b663783ef8d1e7ae328f7c845e79dfb67df7d930de3188368be0bea2c65358a9d25a1172b881416762907a47cc135603072c89c229e24076a84c7b5df91d0088c20fcb005b388051e61e1ce487069a60d864f86d30ee1877c585987360a680c851f8fa147e3d84c791a1177f683936da0d85c48291b4a08843f81c0dca05059c80c1cbe0007bb7f821f9fd08337ed1c45f91b3f7d930e5f652b27d535c5f304e37c01e5dee06b4),
      (19, 0x26978bb999145666641d9be29965a54089998e1a2a74ac9b139866a4a3e9a5df2a664d6b8c6212cbd1cf52f589d0bd436c99231c2648c6098dc2f63886d8)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0070
