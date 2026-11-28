module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0631

private def images : List Nat := [
  0x58a6e30208231c09c0c25110d03c8a8cc676a1609c0c26110f00a2b301c8232209b8c25110d0022e3094443622930c07208a00a0c301c8229c2930c08208a90a0c301c8228ce009106c94433102011f254192011503bd026194400a6e441aa3be5101123828ed9bc0448e0a3b64f0112383c045486961a2c1a5f2011476026e3094444162938c08208c8826c309444380471848829b3121860126e5422f32e6c1a48088a6b301c82306c4be51019655826e309844400c1a5f001147148066412f51220930c25110e0022c30944438048b0c29290e4c40474c6b699427c648200cd93102011e75414293080820ce4c4046486b718ce200486ce0a7c8044c4ed509428b880920cd64004548ef409f0011523b5025b0d09b869201428b080920ce50a6e202083358f4080489d5293c80121a78aa4f2004a69e293414400a6d43e29011921adc633a6a1020c2245071006935691398401a135a4506100692dc9340801226d7a84c718049452b331020125153c4a71804849898a40464c6b71989011d31ae06331020127153cce200489b60a129c60125162413408ce6456514c80331cb8a4d220048835ea6c40254de7491110095279d8471a4c2020812931011923bd426444022a677a0cc4080474d5134080121cd928049c0c26290f1224e3020a23053200d06ad2e1448033a6b4b0d21008a8bda8889f262806414513008c93d2b619737400241451019b35a5c488a6e20148334092327119dea1440464de95980f0095169d24019716380241591011333bd4289a4c201c8128d22004a6be293488012a0d7a6668b0807204a144065cd2f610513008c7a66b03c044c4ed508068b0807204a03c4022a276a0cc408048bd52331020124f5404a6180493d31131c6011514cd829b880520d033142011d34c44a718044499193c02545a7490069b08e1220b1394401a29648d0200486be4a129c60122964853200ce5a62c14480332697a851019924bd4434840229ed8200c4080479d50144c0229e99b0486180483d5264404548ef4084a71804445930126e3098a4422f011523b50271a6c2020812a0f0091269d4412186011d0548cc4080474552140803390b9b0489b8c08288c,
  0x14080339699b04e200cc9a62a83c48928ec20266820407308a919440098e440d3009106bd447c448928ec202029b8c04288c00a2c228c893c0f0091069d44120c0229f1930483008a83e4c7c44a930e920106928408388c81a48101cc22806820407308a331020123253df1011521a5868826b30984439c29acc08208c93c046446959850200ce5cd2c129860126f4c4d02004a6cde98b0697480451d86510029c10f34440229f36a0cd009107c94434c40231317a8523008c7c52b130c023a334adf1011931a56669a081026e22a26510029390d0194400a2e43411119d32ada83340254df1491a69a8408388903c04644695984a718048a59370a2c3024a226468a84073089544046486971848200ce5c24c144803312f9284e200cc4c64a04446648ab720483008a7c24c121860127053c4e200cc5ce29730698c80451dc6820409b08a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25240 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25241 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 3, 0, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25242 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 3, 0, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25243 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 0, 5, 0, 5, 5, 4, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25244 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 0, 5, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25245 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 0, 5, 5, 4, 1] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25246 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 0, 5, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (33, 0x981181295cc233a90402a90780e207079a0c2c9c3804c8689a20c62fa1703702a0eb0541d90a83b4124efc22892045d3a08a24a1175b8228b20384fc070a0a0e14101859282ea160492300703380e067810a5c010e9c042b7c0475400450b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25247 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 4, 0, 5, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (30, 0x7041a830a0c0927ec38202c6c3f08d463b1a8c7a3518f86a3020d4605061750124e406735c0ce6b906174c30ab9c1248c810d21021a701503ec0e015045aea089e462e5c845a72a8384ef0709e22b5d20515088384f2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25248 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 0, 5, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (49, 0x1257a524b06e475c04c8af3188e18262f9256a518c032317e7822fcf065d1fd492bf415a93f24b10256a51c8eba315a94324b14e56a52c8ebbe9699af2c253656a4e4a8d1114c7ca28e5324ecbf092b8e080e531009ca1e00b03431593176c25d1d0412028342fb12578d25d1d44960488b47891d6f522d1e0420ef83435a8fb2b220878e3ecac07ba0e0eb158)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25249 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 0, 5, 0, 5, 5, 4, 1] 4 13 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0xd02b21a056533880a671314022670044cd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25250 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 4, 0, 5, 0, 5, 5, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (71, 0x9971290ee6321dcc55010a29f329d3abada659d53fb6489b3fe10ee6221dcc34cb3a8966069289472488114839e08775352087b2410fc4821f482376d0ee9ea161f1411b2e8f23e90eea72161e946cd6c8d9add0eea30c2ae63723808235451468c1fcf11449c2c2534f90ee9e2161ef41214281219cfe7ba1fcf763f9eee7d1cc8f42fd0c2813384ec830aba4eb39f1c29951855d06e4710d877f9e4dd718563a2e5ec4eec438c2b2739cf1e30a0f4e13c79c27621856da759cbce74de9c298e1856d86e4708d88911ac831)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25251 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 0, 5, 5, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25252 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25253 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x28a939)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25254 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 8, 5, 0, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (52, 0x5a336c2e5d6168cda2d19c05dc0daa281957314f28a06d5a322ab61ee93abac2cd9b659b22ab467b166ce02cd9b4588f74ae59d9590360ad68e5640e8ac81cd5cb352b970d572e0eac822812344aa923c52337ca466f45cb8f8b9720552432a81a5548cde0ad747523396a4672950307a919cd52339ea825a5549aca998a2523404a825a14cc500249170214b4042b7548d60291ac8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25255 : ∃ w, groupOk (mkPar 10 4) tab10 300 [8, 5, 0, 5, 0, 5, 5, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25256 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 0, 5, 5, 4, 1] 9 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25257 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 5, 5, 4, 1] 6 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x380c80708d17803aaf008b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25258 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 5, 5, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25259 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 5, 5, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25260 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 5, 0, 5, 5, 4, 1] 4 13 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25261 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 6, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25262 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 6, 5, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25263 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 5, 0, 5, 5, 4, 1] 5 23 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25264 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25265 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 7, 5, 0, 5, 5, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (53, 0x36c0756c8774d90ee5b21dc36c0706d80dad90ec5b21d83643c36c8784d90f05d244839888e72128ee42511c64c6b806496f0be6dc17e9b82fcb785ef6e0be4de17b9b82f8b705f063079ac60f2db603cb5441f6c876ed60565ac0b8b185046309f8c614158c27f3544f9600144d202b9a4057b480b7680060cf002598340b2c3bb640014c613bd8c278b1712361000cc001d98003bafb0ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25266 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 7, 5, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (37, 0x3544056a87fefc0b15f8164bfc4cd6a898aff1339fe269b544c17a0248f404a9e8095bd01326a8802d5130df81653d013365873cfa0599f02b23e05657be23cf40435e808abd01167961e8ed03bdda0773c401778802af10059e200a3b40f478803aefc37dda07e3ac006)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25267 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 7, 5, 0, 5, 5, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (35, 0x117633e2683e894ae18c9d4a495c8e2ec7d880e4a899cb50021aa26ceb4516f6129a751335ea00435c2c0a68580f1002241624cfc41a3180111f00224618111c3808c8700210c04061605142c0778580ed0904ee0e050ac47e2820c050418e606479400892)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25268 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 7, 5, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (76, 0x9a9722e6223626e1c4d4b939a972f352e55b2434b648676c90cd3f1f71b243844dc4a89a0ed3c6cc9b24340e08511c1064e61fa2762f992575b89b3ab1339662672c4e56f789b3a33723a26e474cd4ff89a9fe7353fca6a7facd4ffc9a9ff513675238c0d44ce57899cad3218fe623cac4d9d08e30332ea3da38c0dcb481295a51f13360e266c144cd818191f90323ee0647c40c8fa8191f30323de52425ca484a8192010323fe0e00dc0c8fe8191fb292125243fa4a4848908249261e564a31fc8f14b90822d2104563eb674716cd8e5d4f1c5b3a378bdc6f17a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25269 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 7, 5, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25270 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 7, 5, 0, 5, 5, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0xa2831b4506662620cc4c41889882d4505868a0ae5141679487bf290f7a0621240c4239487c103108a8c47dc4cd187193132920a65241440cd1d819a38e31885c635740c41d81883903106e0668d40cd19718d6d290f72521edca43da94904f29209a52412ca43a9948751290e9e523e9ca47d2948fa345062e8a0c6514198a2808f4501068a02144c4138988251310428a0afd14160a282b54500ee8a01ad14036588fcb133459c64d1b183d3a28284d51081aa20d51415b9487bb031085ac0b9b581466b028f410f75ac0e53b41bd768282ed0509da0adbb41f76a89f513107e841dbb480b878814ef101e5c635bd043bd718c59291f2dc64d23b4098)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25271 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 7, 5, 0, 5, 5, 4, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25272 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 7, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25273 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 7, 5, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25274 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 7, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25275 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 7, 5, 0, 5, 5, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25276 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 7, 5, 0, 5, 5, 4, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25277 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 7, 5, 0, 5, 5, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25278 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 7, 5, 0, 5, 5, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g25279 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 4, 0, 7, 5, 0, 5, 5, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (64, 0x13022e122daac672159859cb203cc252b96c67208805510f01c34a2ae29455cd28abaa515774a2ade944ecd7c9a2b0133d5f26901859587009dae933c18c5f02e06d8541c20a838a15071ab678756cf0cad9e1b5b3c3e945e0045d3908a2475970ca9f369d28bbe08bad411457eb2dff9d6980a5177a0c2caaaeef5824912a4637148c6daab8d2d4c2eba883c34a301e9455e81c0ab03815804295c043a680878aa7cda14a30200856b008ea7011fbd4ca7b6946035231c3)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0631
