module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0769

private def images : List Nat := [
  0x4d4808cd86129f5700928198a12134202336184a7a84ea100684d8900a55511106bce0990114b0c253df2202b05184868090a98486cdcb00a145110e9b4e09100f828c2435f1202b2518486822403e4a3090dac8048204a619d2a00904094c33a34201f2518486a22a14e8c3008e530487101491a0e640cbac8024144801a92541c464d954808e1ae06732a9012035c8c0208d5929d0435c6854801364850812434d0551e554c487101469a0c89014928c243c06232481522a7808674942a410d654808a666129e01115033a936240222a2e34a8c4aa4403eb03090d550807ca06121b0aa04f928c023275202296184a7d22403e4a3090d7c8808d142331319900fa28c2436b1201f2518486d5e404e0a3090da3c049204a61a1489012628c243eaf012481298681011a266c53ce3a444861012599ca880944098e349511218405246732640468a3090f754809a58612a2ea80928198a121d001292331424081092dc6451a5449428d186011caa00924098e3419420232518487c6824308092cce8a9027d240334b3638cbac00241660119b453a0828a4aa18047c52c14152300957a58684aa4009af42a0e012923314240912a10066ae0e740d26101440954008cd929d04145584c8032d2e6314243880a48d0042ad11a4b2bd026d66034169710d365040245ea454023364a7410515153300914b1c09c524650677aa8a1218404a067008a648c2a450f550487101269a02048cd451d059450449c605144640c014eae4288c908068d14e6112c9d5202386b81a8a01248131c6851934808e1ae061215281814611c06115030a8f4480a121c4049a68014024902638d0a4669011835b8c0309146121253c0412aae34a086804a445c4951878cea9011835b8c0008cd929d0414d16504023e4a41a6ea90026c10a14910200cbab99142853a30c023854544c02266c70aae990064c58a12eb3019c98b0825d26033931612b071973608044890a918048d18e0124a3090fa41a282246011f4530047310234e9058910910065d5cc849c65d58201126742a4009b24284ea4c8032e2c48a0ea90065cd89941c65d582011201510c22a1279e90719736080448184538c2a4910041c65cd82011205090c2025033a2a01288131c6909b1a80ce5cd244b8809d58612a2673282012715222c202b2518487a5c404e8c309518a84861014919cfa00924094c3426c20234518487aa8243080940ce,
  0x121f5510138198403246122b053a62750803262c51a02055a871152120c0ab60a23a60218559b948834ce102b04308a919c01526c8208a12080abd503326a9009040a8c33aaf84c0451da81440a23eb2121a7155523008f8a5931390dac00451c4855206049847298024902a38d0028c2611d2442a09114e30aad44152121c4055a68380c2267412a270280482052619c69ba84009b0428554408032e6e60a2aa18044cd8e02e93119c56c10674284009b242989a4c0470d7030a0ea10065cd895484861015819cc8ca80228ef40a4f8540451da8145349808c1adc6718809d18812a2e6009281aaa120ce850024364a209d1a00cc5cd247a8049205461a125009040a8c33aaa012081498673232a808a3bd028be55011476a05151013a30467240454a06151e8680469308ea2e09ab0808a666129e01228c22a4f89c0233a6a242ac4804893d8485147530808d246121f15100fac8c2435f240a34518046494403eb03090d941027d146011958204f928c023010409f2518046400ea204664d65]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30760 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (20, 0x298c0014c2b4006c740314b307b1ee04d40340a64ae0b0e7808240b02c39b01ed0260f689106247480c5300161ce8096298032379014ced0062984003662)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30761 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x3fc48d9e1deb40081625b4d912ebbd696d33341884ce0040c43eab441e8f660e8d6525b4d223c3bd016d3474f0ef465b4d1e3bba5716d3480e8a1ec5b4d23391fa51c55a08e2ad0c6f3f04379d129b16960d47e6c576ae12bb59495d43d8baef485d77a22ebbd19a1d2b8ccd558666aa72ebbd01953d44c63078616aa02f10f1175bb58baddb45d6ed72eb76816d3338b2d506576d2c2a09fa1481ab4a209b24f5f7a26ad2c12962408ecfe64949c523b3f911415688450e44128721f2cbd0f1cf1c76b2f43812621b0c1e0d0601c4eaed433568719ab440c4f66000820a2e382b168931094fd184a7e94283a25159e0106d5a1436ad0c283f0413abb486d5a0436ad040040ec1293270887e083eadc42020c30fab7187d5b843a71601b56830dab4206044902e0ab414043a),
      (5, 0x7f891c002060215099d04f00e80891c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30762 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (27, 0xd918269f760646b0481d38000d8e4269f70786ed709a7fa1e1bb40269fe48f6aa009a7fb1e1bb68269fe08c21e24610f0a2d5b8d16adc272264e449061a1c7e080ccfe406469a0333f98191a6c78f736003661)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30763 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30764 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 1, 0, 2, 0, 5, 3, 0, 5, 2, 1] 9 511 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (80, 0x6739992953e0daaaaeea2681151236bb81efa1bcddf4a54fa25134032891b25b84986dc24c26d2523365b115b2d882d77b1f4aa678b54f829aabb02d3265113ab9c09d5cdc4eae6cd049b267398b2846f7d4238faa11c84508e41b34691194b436c7602a63b011b2567a18ebed49f762562a70f30c9ef182190ec10cc46086432f066417e1936bc19915e0cd1aed77996a2774b90db75799aeabccd995e66caaf30d95b14ed2d44edd661b40b10a2e579a232b439a1566590a95b68531d311a8d9814a9fb2a114b8508a64a891c2d42296e9a780f4fb3b827184f92a99d09a780e4c0d17259be1926260e9313014989801a902192a9b5e9312f8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30765 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 5, 3, 0, 5, 2, 1] 7 30 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x7bc0d1e1dd1cbaf1440c42653a35951e1dcf0f0ee7c7774b18e265f9b16698aed5a31a3c4f8d2dda175e256309ea51760282eb7a64554890a40d4f122c4d8893784445e1e1e37250d12c1850df34286f761437bd0a1bfa850dfd8d861020c33ed0419a1830ced424328a0c33650619f3830cfbc2432a60c33670419a28100a33ed7e05f6c4eeb629ae7186dcbcc28ca0245d8f820647fb334bf18415f8c20cfc61077fb01abfd84b1f8c1fefc61007e3073ad8a6b1f6b45afc61087e3084bed792d6c535af8206e7b8c42bd417e5c62572e312bb71895e3cc31e9e01218ef095676802cb79bb9c301baea114c752a813814c8980a66d6e30dab5799fd2acc5455e67fcaf34055799fb2bccfdd5e67f6b629db5598b9ad44ee1d61b44e9008372969439cab75ca5a58e312b8),
      (15, 0x1e1ba64f0dd271c4cc0018e4302c69080ccf691c4cc14298ec83de8541ef43278774b352f2b03dde610a84d00f7807)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30766 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 5, 3, 0, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30767 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30768 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 5, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (21, 0x127313593989949cc716564bbb2731c893995e49cc8724e643327321b93990bca07f46503f4327330093998d49ccc664e68cd252d12929689c8caa624095a71e2e23)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30769 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0x93985449cc4ce4e638d2732ba9631d6494a6ce62bf5b2f5a459295de494b36e4e642d2c63ad)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30770 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 5, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30771 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 3, 0, 5, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (32, 0x93989549cc49e4e63812b25de9398e1c9ccae64e65e527320f93990649cc83a4e6415281fcf939936ca07e7e4e65fd273308939983c9cd13a4a59f7252cf992967d494b6464654dd204ac49025694812b5668959b204aca9a25684c89e82644f351e2e22)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30772 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 6, 3, 0, 5, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (42, 0xf4ba707a3db692964ac94b252465483536b569631cd4edc00a94d5114a6a50a8a654d395a369819fb2c639d9631cdd29a92a92cbcb25297f98ad27cc5695658c739316510a38149108a1d28a50df42592e9b2f88d05661e7e2d8d365fa19b1fb84f4fce05082233b86b89b2fe34d97a6a6c7f0d2c639e9c105dcd97a0a6cbc93252b39)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30773 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 6, 3, 0, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (11, 0x49cc45e4e63e32731ec9398b4c9cc59ab21a015720b7aa046e49ccb664e6233273160)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30774 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 6, 3, 0, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30775 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 3, 0, 5, 3, 0, 5, 2, 1] 3 4 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x49cc27e4e62512731c193995bcb18eaa94d49325299c98af3acc57a0658c76d365e819295c1c94b3524e64132c63ab)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30776 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 3, 0, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30777 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 3, 0, 5, 3, 0, 5, 2, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (12, 0xb43520d74a5c6c23577674bb2b2201ad8978ceba54ef611ad3ad13cc578bdaaba553b5a2799)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30778 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 3, 0, 5, 2, 1] 8 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30779 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 3, 0, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30780 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (3, 0x5a82e42d417196a0b74)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30781 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30782 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 0, 5, 2, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30783 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30784 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 5, 5, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30785 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 5, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30786 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 5, 5, 3, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30787 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 5, 5, 3, 0, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30788 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 5, 5, 3, 0, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30789 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 5, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30790 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 5, 5, 3, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30791 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30792 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 0, 5, 2, 1] 4 8 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (2, 0x2dc26916c0ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30793 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 6, 5, 3, 0, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30794 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 6, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30795 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 6, 5, 3, 0, 5, 2, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30796 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 6, 5, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30797 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 0, 6, 5, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30798 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 6, 5, 3, 0, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30799 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 6, 5, 3, 0, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0769
