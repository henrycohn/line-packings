module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0253

private def images : List Nat := [
  0x30804521ed94000232265b9020284023d276c0440198a8be48308045224d838460118e9ae0811804532299b8081008f51db011804531e98c806121b02ae6e3004a9122963802341a82be4a300489122a639c0232628a9066008e99970409b250811224ef308045222f6c8440198a9c5e8300488124a63a125080f224ed1180463a695c0105080f224ed1180463a295cdb240811228ef9a88013d0d3c44033a648b1489c10203c8a3b4104080f228ed11006731338a8460118e4cd7030804521f26c220232665b90211006629f2820440198a8c9e8008ce9a1b0510119b08953ce314d660448c7a45261811229e914dc4044cd5a444019ca931318808c919424399349011129e732040241527b450300937256d310024324a7c4c40090c8aa6e038c244cab8b0c40090c7aa3332840249317b400232265090e7008c999424404e300936452b4c9840444a79cc2011507a1b37008c91942441840090f928f19204023d513b59371009341638cd84024ce58cc012a6e49190100ce921845423261009339639284023d313b4114900f129a7649440444879e325100f121a71180453a4c4c4040090c828ef328801490d7c453698112392b32880149106bc4c200d15cd2f12880345934bc536101132d2f13080345697c8c81009253db031002431ea8c99074d662a040138c0245895cc44019cc5a63211006732698a8440198a8a5f2320402414f6ce2023a626990a8a992788a8300c40090c829f2110067292c940460118e4ae7003991598a8100c40094c8a66e1100672a2c9200e232665c1026008e98a06429b350811224ef118047412b6c802342647a14c0454203c893b6515080f224ed32040241526b84c300934c56e449420448c3bc44019ca4b232628801450f3cc46011904b97232040239506ce60232265090e328402492f6c00a2004f434f1310024324a8b84e3009064d681100672a6c8a2124080f228ed100ce9a184540440198892a0e110066224a7c00233a648214c130c02454f4cc48718132322b0120614d0f6ac48200cc5ce2f339020408a934cc2004a4424f12080331d28a80471853441ab12080329928bc486101332e2f011e814cd05b404820533396d,
  0x402322a3be481008a7a0ed941420119149df24080453e276c8801220a69df200912890ea6380464e227a90600952890e963a335100f121a75100243e4d3c64a1008f49db0200487a8f19b26d50811224ef011d1989a64288012a2c3a66e9c584024ce58d02011523bdb040804540ed9b8801222c3aa6e9288013d0d3c620232427a90688804628ef921881009151df281002429a77c8cd4081222a2f12da604c8e8a4137184b441a512dc604c8c8a45361811229e9145c404ccd5a58a1009149df291002429e78b0c40090a6be3370804628f1920c810092545ed04dc4626271ad706cdc62004831002429b27c60f9204a011879004a890e9638cc2005353e2904d847260b19c137118938d70040c2435e55ccc20118a9c5e8308045224f6c260232227a90604d84725633c40464d2e1ae069b0801454f3a40474d2c19e2a030801454f3a6327a84c01127045ea1300449cc40090a7ca2c8a9f2608803204401a0e5a66c02046835657c8c012a448b12e0388c9a4e35c0c40094c8cd2e9a5c402cd068dc96101312a279a5840444a79e51610093396364d440444879e715100f121a71008e9996d82040232664add00004a890e96384023a664adb04cd840444a79e4a10091624ef025640444c79c0961011129e704584024ce58c440198a4c5f2008d26a0af8a840342644b98a11006839734b1ea94582200c811006731734c40a7c582200c800804520ef6c00a1008f4c4ed11804532334b8460114c7c5330204023d513b4460114c9452e0454403c4869c460114c93d3134942044897b6420118a3be083354204c898be42011483b60e60804520ef940138184d43cab14dc60448c4acd040812229ed1388034dab4c44c200d372d3114984044cb4bcc40090a7c66c9008c8996e408c40090a93e2c008ce9a1656c044019cc4c64a118047416d922081008f51db33080462a2f9200c2393319e2a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10120 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 4, 1, 0, 1, 0, 1] 7 94 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (23, 0x123ee4247e1054e3609167c122d24245af8403be070e5c0d17f010525020a52051cfe0829c40c04c8107bf020f84041fb00659f00cb3c009494032d7c065ae804a71)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10121 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 4, 1, 0, 1, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10122 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 5, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10123 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10124 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 4, 1, 0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10125 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 0, 0, 5, 5, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (22, 0x744188e45fa1b4e5e343ddc668e10c50fa1710ce2ca3c054b7a85c02c0f099a29c5604e56f894ea8113adc2245904048c07850b0e019e1a07683228205c0e2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10126 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 5, 5, 4, 1, 0, 1, 0, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0x1a87f5341bae673460cacd78a977d319c302734e0b83028da73e304d6e5e9ae4b831f0cd1c419a380202464b447d166943152e8c2a5c04ad3c195a7822a8fc24d5ec4a470b11eb272890224115949f97e135721251caa49a8443227907002a0c89e247ac746878891188721a51c4115907d94c889aea111e463c5d203407d8644ef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10127 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 5, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10128 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 5, 4, 1, 0, 1, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xee3231d529b398bec700f1cdc06e1b07ca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10129 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 5, 5, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0x4bcec88c87a4fe9c817063b4bd32a8a7518fa5d311e813453a9c7d2ea1190f8a29d3d3fa7ec7d28312f3c7a5e7621a3648343dd12f4dea5e98e4a1ff08a730d14e620c50f6494f1e47a0f508e25229cc545398c8a753522428a38ca718b9e08c87bd14e9e2184c544b034846751039582184054233aa825d6d039591fd3bf1122487d2c94fa5938681d60c89f8190f34f608c1e717d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10130 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 5, 5, 4, 1, 0, 1, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (41, 0x294eff509aa259a52d3cc53aa55e6139a425c18108f5749826b62f4d705c18f48f57411eae623d5cea1365cb34a3a798814f306e59a5194e405a95122510e6447adb4687bb11eb6c18a1f8a1428459478a798124c89ca1e133939a0e09ca5c128e9c2274e844892a6aa160e019c1a076432282a64552)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10131 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 5, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10132 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 5, 4, 1, 0, 1, 0, 1] 5 19 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x381014a1376cb349fa797e84f2f4aad5f254e41aaa8d3e5751d49e5e3532729ac0ea44f2e38aea3a15abb62a8ae6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10133 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10134 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 5, 4, 1, 0, 1, 0, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xb96888e63159cc6b5399344b70ef96a04caca939)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10135 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 4, 1, 0, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10136 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x60b4822a5d0854b7eb05a4460b486682a4e10e2ac210887f212ae4a8f60f5d5945022289d68eb60f1d2a294108f17f18204da77dc951e40aa2128b7f04dae0a0153abf8ae97ee626facad5f015a2ec50e6609b0f626c8bcd46392a3b7ab482f306c9e18d4bbc076633df2c64839ce9f6b8186a7030d0ec50edceaf43ad83974a8a6e06215ce9bf392a397030e8e061c9c0c3838eb8a7030dcde52d1a994ab532986e06d6bb14259826b36d2e52f3bd2d85d05b0ba135c5826a6570d313bda09bdb41379679816d04df99e60834137c67981ec8c5819826a8808e46511b6c8c688743f90e45fc633aacc645398481f8cd1c719a39ac54161847618e886d60b4802a5bc42e0170a715a5f0196bc074d7628405c0e4),
      (24, 0x350ff5113274d0695c3da13152ef263386e1a55018ce991b4e78369d08bce1497906a19a3a0334724668e78cd1cb19a38cde44344048708090b101218202442163969a090c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10137 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10138 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x3b8c9c771990ee32fb05a1f932d3324a56244b724808998f262e771b4cee3771dc6e93b93ce772788ee4fe9d529c8e28991e4c54ea94ec7144d8e28931c517a38a2846ce198c0e7c771d40ee3a59dceaa3b9d4d183a222c2f2c585e78b0bd114152a282a5c5054d398bfc731810e63009c03c5380792700f28dc06b9b80d83701b5121f1a243e4c48800)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10139 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10140 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x4718e68e3284fa5cdd3ea8ca7cf534fa9bacb6b258ae52b15cc8de31c519183229ee7453dd0d77ba2b8e26d86d5eafd3868c94e2b8e26564c71ada9d95931c0fa5023ad82a74a8af57a5169f51455485575b0e94fa8f1d6c50a29d4540e5814bd186a7971d2742fa3668ccc1384fa5be1f4b7895e3ab4083c286a82d329c7a6538d5149ba9f51cd329df453a948a752d0395f52f460a3660f49d0c28d9a433040f3e96fc7d2dea578eb319138630afd4406a18481cb15051611d8140873e87259d015a447193e8e32711c651b15c159ececd3d9d967d1a84f670962bbb0c2287a74d3fa29ee662b4fc81caee739ebcdb20640e57b34cafa6995fccc31298834d2ec75a5d8ec3305466608bb2d0512578ecca407a),
      (27, 0x14f9eaed9291981bfdb5a87a6040a0bc82cb791c9a7d5214fa9d2cf53c10ec436f220e8a7bb914f77b5d1fd69a0f27d2e62b2636c2c72fb4ce794faa46cf259a29d4c3e97355931ce16348238c9d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10141 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10142 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10143 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x88a21989a62d3cc4fe1945b869d8565afc8bc82d3791cfc257e567af6dbc8866090016ba2730b1cba228e7e02a214f30e49e60a2fd4fcc3503d75b050e9516efb4fcbad872bdd442eb627ef14c5ddf4206609c6eb602ee946a5cb40a510e5cc644e58481eb1505a611d85714006df46a27980b4c89c739d029982a8264550)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10144 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10145 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (60, 0x8b2599164b3a2c9684510d48a21af144364e04041c080b381019983bbb0152c2797e2cc1db39d31413cbd02797a84f2f5aad5feb3556a478d8c56affcad5ff32f5302a6b25c7b0bea9ac9b3079a660f42cbd4bea9add32f5262a6b76869f195b466ab68cda64e664c9cce9939a5328712650e54ca1c6aa340f29025a797885519ed9327e532728264e514c9ca8aa39ed54743640ce9c7b0b38f61631b5d4e2aa544f2e3b1e363a3c6c52a8933)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10146 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 5 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10147 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10148 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (45, 0x6d29ead952c720225f40be9e817d8d02fabb03b8b5e458e7cdce8c0d4e771e38ee3c29dcfe23b9faf1824da30364eb07ab3b8f49ac51c0eea34c6097d398c627318f4e631c4606bd398d92731b10e64be9cc9758c1350b70f27562f3ea04f6d38a95a714c34a06badc3c5d58bcba813d74e2a6e9c533d281b5a2a4eb40be767cdcf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10149 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 4, 1, 0, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10150 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 4, 1, 0, 1, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10151 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 5, 5, 4, 1, 0, 1, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (15, 0x1c15f3b8749d6f0dcfe0af9bbe75137ccf26f9d49de1b96825d591c58bee88b4dc9dcbb71c3b6e5b86dc678)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10152 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 5, 5, 5, 4, 1, 0, 1, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x17ba45ef750bf42917eb193dc7327b834d1742a3aee5441da3037a148d7629afe7b0bbd630b7aa43ff34c47e854714ca6ee994dd74d378e852334ca74b9ec2dd329d8423893cd31211c5c7a38b8c47171bcb300396601f2cbfae39936825d511c58aa38b13471629ba221790b9dc108d5e39863c45b7f88c41edc710db96e5b72dd19446cedc67a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10153 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 5, 5, 5, 4, 1, 0, 1, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10154 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 5, 4, 1, 0, 1, 0, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10155 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 4, 1, 0, 1, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10156 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 1, 0, 1, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10157 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10158 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10159 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0253
