module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0274

private def images : List Nat := [
  0x8c45310f944002090a3360f201cc928f1408806464a3bd02201899b86b81944945804b8c20119371970408402324a3be088cd240314233992718048204a008d071133629802266e1ae06880899b06b7198033a444c542020403408b7340233a444c58a100cd820af928c01220e2ae6c1008a920ed83804545804b8c2011d38196d40993718048204a718045cd236c006129849a5d0341cc2026a12013718448214c53c40248c9644c4742405b5020404a21a69639cb200d31220d94584029c612048019b0595f20088e8196d9200e2304692910018045b9236c004122466ae0e50804649277c08a945804b8c253251408af30184945c04acc20088c9992b74004119cc5a6320088c7192b84a0a93d022b4c080249710676280a83d022b4c020152809ed418041222a79e6c12004549877c1cc49010508d2008cc9122f520403224a7c5842004a9b22971802339849c548808066c9657a140232428bd0664d240394234000231428bd062298e801323088a931c04c0c222993701303080233a249a58a50804649c78a193200ce1220b008d0712696288e649408a046241cc50268118103094444d8e500489b2277100c240c29bd0a900488a9e76124d79a0b0112303a0611248531cc200d31220b0284681249731937100a818480088c99a2b72002231c69ae08801d369965408020118a71e28611d25022811840440c49b98a010c2531119398454dc04c0c2011423311074c40341049bd4c031240394234004731408a04601046732099a804121ea69e3212004541877cc4033a049b50a1008a41a4d838402220692dcc008066a1657c0060090e515b103a2d418aa10040549a6795100288e80a6d3210a93e022b4c08224d708ab30006838829b1485004899227639420118871e320088a99a2963808835c22acc0128067a1a58c8041198a7263233802441456cc4a01910695f20088a61a697404054906795b083a6d418aa100020114861df09410d708ab30004339829c548011c6132085498e49010508d2201423311074c00435c22acc0001cd418aa10048780923315112260240cc53c02680c823a0b00a003208c72c02780883315100a045191263802800883314f,
  0x2892809ed41a6c4900e508d0118106c9657a2668008e12989020528a9e76108c53a004c8c233a0c2026a120c01326e22e0801a025111263a069008e1298914240220cc53c023114c4464e00082428cf8304a900c823a0d14260220cc53c024118654dd00114c701303089154d804b8c224d4c701303088c54dc04c0c23004c8b8899ae0d9bd062a840118106a1657c90f936022acc080900248cc53c0814a2479d4c6008674c4882d40209123360f71a0024c4a6264f436022acc050900248ce644402220a3364f7004c9988982dc021a0c1224b009468111273002400903314f100ca9208c83e4d83d062a840]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10960 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10961 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10962 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 3, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10963 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 2, 0, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10964 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10965 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 3, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10966 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10967 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10968 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10969 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 2, 3, 2, 0, 2, 0, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10970 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 2, 3, 2, 0, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10971 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10972 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10973 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10974 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 2, 3, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10975 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 2, 3, 2, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10976 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10977 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 2, 3, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10978 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 2, 3, 2, 0, 2, 0, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10979 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10980 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10981 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10982 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10983 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 2, 3, 2, 0, 2, 0, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10984 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 2, 3, 2, 0, 2, 0, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10985 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 3, 2, 0, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10986 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 3, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10987 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 3, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10988 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 2, 0, 2, 0, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10989 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x619ac0c33501453b02727604e4ea07c6f40617a0131dd0185e604c770061838031cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10990 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (75, 0x361fc46c3f90d87f314140a4a10006c3f69342c62685804a101c946740d88511b10a04906687149f0d88311b10603620c88ce029190301663062cc618881328b318021e49640cf507fa0d0d884b1b10b43621646c4250d88581b10ba38a50c672288e29471c527e3c66bc7714f8e294b1b10503620f46c41e0d88291b107c269c206722907e8fe1841e63055b440ff30ce44f0fd1fa34882c500a30ae5c219c8a81fa3e0610788bc2511663222b96a8500a509a71612bf2e230cb44100d07e8f30e63d01a216c30ec205dc560a333c12720c2185003f0d2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10991 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (13, 0x16db772f37085c2f84b6dbc165d662b38f8552f508ca4414b2ff28666e4e74dc2ee2b849c80)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10992 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10993 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (56, 0x272242a267f542f3e278cf047328c8e654138cd8a6821b4cc72e97bca5282e224d2754847286f94fd211c5a399454732908e653d19a26a2e4c545c98c896ced0eeb4211a0215cb4871bfb105072202eb43f46ae7a92acf8d861eabda3cc98c77b4d4eb6849cd3be31c0a2638140c701b9c6fed37ca346380d8d97600ae5c5352c3c6a92acd369a9a6d3433b4282b96bc56b2293856f31c01c657838c7006983436)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10994 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10995 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x6ae062d3b869717cdb46d783d49587c6c34f35eb9e64a667608475b4299ae6432af491dd5f2269c69938299be51b63ddb0c4bedc572e39a961c354950c3a600572d98ad649608bb2269c8d7f7342f2e415de8ba384ae47095f8e12b61c2586384b596a5210e12ad1c255e893e050e8afa1d1645c39d82b96843f48f2d9f1d134e261fa4996cf8fae1e8a0fd23a1fa4703f49287e9245b4ce4b5074d652ec0d83fb58820238834c7106b0e20d81c41b4360f786c1fb0d83f51b07be360fdc710588e20a51c415a3882e0710518e209d1c41963882f4710628e20cf1c4174360f747104c9a961a1c41303882687104babdbff1662582b96b056b212b041c134e28257e654d2f52adebc0fd21ca881e94d2fe293381),
      (10, 0x1aed3ab5ddd06bc752b699cd17263a2e4c844b6788775a90eeb70ae5a7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10996 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 7 126 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0x473282ee63344d37d3052645fd89c8e6509dcc673b98ca7d43acf86e81f0dce3d41cc7a839e3882bc710643d41ca473280af40d44d37dab0d195440f0269c09568f42a20790fd2209e3375eedb03ddb5f7a837e4d2c69e6d12bc295a4732968e654ddcc67bb703069df6cea94f9d2ca5ba595347329ce96535d2ca53a595273b19ee4c0c0df29f312fb64732948e65351cca938f4881c2578384acc70963ad4a4d5a94a2384ab9127c138107d6e32621fa47db8cc707e9286fa6bcdc65503f493ad41e35a83beda22acb21bd0e20d447320c360fa46c1f40d83ea1c416a3882a4710508e209c1c419a3882fc7105ca399494732988e6545b3886293380)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10997 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10998 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g10999 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 0, 0, 0, 0, 5, 2, 0, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (88, 0xa533ef486d2673238c54e25a3a52d456c8e2a71450d3c09eacfd1659fa83240495b669eacfb1659f67d819ce6480473ace8e7591392474f6ea29dc7371659b27323b4e647598a93b085add1ce9b239d389b18688e74351ce99a39d34842dac9c91da0d20194b3288140d92dbcd26a16d4cf25198a9108e759a5c5ea4b5c7c95e5ff1c49ee5257648c69993a22b1c49de4a7cfc8c6988b2e1321b2fa2cb85c7d2778a9c551c49e2344ae4645578b2e1f1538a62094ac412968728bb136d2626da444128d858eb508611a10be2c394557f83830d67091ce9542c7984739fe8e748d1ce934218454e48e3069006098dc94b32681411501b30dfe0e4bf7214)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0274
