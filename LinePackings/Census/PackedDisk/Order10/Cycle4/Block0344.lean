module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0344

private def images : List Nat := [
  0x8cd4403cc2435f251011119897c544048c2435440090f849a78bd4404c466248a8be406a046019d38906962a4a1008f8a4ed8204023e4a3b6481008f8a8ed200487a9a78ce6d508117112700910990ef532704080f61147011d19896d3208012a2c79d339c5840244672d020115289ded9284023d8989e481008f62a2740804541e76cc801222c79d539288013e0869c51598124118f14d660450463c4b69813411d104dc612c888340b718532220d12dc604d0464453618114114f32880141c86ce2453e404b0c28918f9812b3081171853221ab145860490453de464a204acc2791509012c309a874e222acc00458614c8872e401222479d4c3354204dc44c4d2508116112f8808c908ef520099b091129e788804629277ca420114879db00466a23c4869d88100919a8ef8100242a6d3bc119288f121a733502049c4544ca20052821af32880149c8834d0408126114f145c404d066ad8a100919a4ef78048910f1531e012a443c52c91002429af3c640129e43c52c04902335d05944c200d38396913080345cb9a4cc20053429f104d84724d058de44c6406a846491919816e308c40090a935f170804629278c9820114889df264524048c253d93490113094f9004a891e74b0c81009262a2f491d19816d3081371189544e35458404c4672593510113090f64544048c243d706cdc6490023100242a0d93c4e3009353229320402418a93de454a006a04683e48128c023002341a8595f2011934b8e35c26c20051429e7011d34b1633c44023a664adb061133881ea1180c20051429e7100ce9913162840232264cd6e5cdb033840224c012a447c52c8c9ea130c0224044c5e06a846045ea130c02244e200d36ad311308034dcb4c62464d205b8c204dc4626271ac103090d93cab31002531f19a4123090d8bcab11006731734c4c0122447c54c0308e4cd633c4c20118a4ce2f0388c9a6271acc2011489c5ed30048811f2531f19284c3008930804522327b4460118e8cd2b008ce9a22b2b4ca100924b22f31002429af8ce60232223bd4832840249898be4012a243a58e1388034e0d5a52464e207a84604d847260b19c50300936392b90048790f1530c40090a6c9f1,
  0x8c945205b8c292840245893be4810091628ef5100243e4d3c5840095193ce900952890e963802549e43c52c22a71781a81188a93e204b0c2231f19812b3088a7c6604b0c21008a7a0ed9408e8a6605b4c28bd8404c465a4402322a49df21008a7a2276c88c8a6605b8c250804646693bd020114f9c4ed2004882a6d3bc02449e43c54c23131901ea1180244a2479d4c8a584048c253c0464e223bd4800952891e74b13161013119cb92840245cc49e3261009119cb]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13760 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 3, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] 7 127 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (70, 0x709370d88550199461331c46aea600cca11aba963575282688384d10c1aba8a0e6284674c583989f162a0a30515c60a2d804a1e02ab48013b0002761022a8c0455220331cc115480bebf215382a2c92cc548288a905a149ddc08a9b8113d48811cf134966089eac495f9022a7411d7b62044303e6818727650e4ecc1a40043289c0651390b8e5c149cf00664e8369df045472134724268e7822a3c0730e810a8841cc390160f00730540e60a01b4e38369c605528a08a8a00d4fc8161cf01993e0332700281c80503d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13761 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] 4 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x20af404160a0aaa2d9297fa29d3f2415f88a352c10587228d44241627c9d4c5918e6626a5984a5ff094bff0f32be1e658049d0808c7281184e3229010415e208702590580b1f51a83ccaf47995d8eb40a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13762 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13763 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 4, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x854b00e5f88d876e1b0ed93c98a0793130e6bf01cd79e072f400e5eac1cbd40397ad331cd6735f68e6bcc1c57fa35c11e76ab50e86c61d0dcd39afd2735ecce6bd31c57fe38aff86b81c4d70351a6a6002d64a6f617c0b593198e6a331cd86c3cdcd879a1b0f42361e8a6b81c0d70349a6a5f02d6e869a9300b5bb19912633227c633b9c0664c18ced1319da4633d80027c618cf2b319e58654668ca8cd974e5f2e9ccc5d3980ba733974e692e9cc25d42e4ba8711750e52ea1805d36d0c679c1750e32c131e582640b04b616096e2c131c5a340cb04b596096d3040960e5e20b0358968cf62f93f2581898b04939609252e9ca0581a7cba728974e542c0c32581a4cb473d968e862c0c1a582570b04ad158ce9),
      (8, 0x3db41a033264f6d119eda0e361de26c3bb8f6d0f0397e4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13764 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 4, 0, 5, 6, 6, 5, 2, 0, 1] 7 95 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (83, 0x7b6accf6d571ae0963a1ba27b6724f6ce41ae07537af9e84734d08e6a00cc9a44aeb27b671d0ea5f0292cb0525980a4b34149670292d005259e84434d0886a2110d74221ac8753390886c2110d92c124882201d0440416069c411016822030b030a96095d072eac74373ce86e59bd7ce37af9a666790d858b9ae93a333a88667524f8b881f16803e2cda7c59d4f8b3498cb0c3e2e487c5c94f8b441f168937b0b26f6160f8b389f16723e2d047c5a0d035d49faa543e2cde7c59c0f8b8998cb0b2c124c581a801cb8e96061a2c124458248cb034e96069e3a1b1c743628b030b1606172c0d285a24ccb030716095b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13765 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 5, 6, 6, 5, 2, 0, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13766 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 5, 6, 6, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13767 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 5, 6, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (10, 0xf6ea49edd444952747b679120be6a417ce47962e8d5d59166e5a2cdcf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13768 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 7, 5, 0, 5, 6, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (86, 0x13233c2908b4589dca991c39325b82b1675562cf4ae5b55627732b1680562d02ae5b655cb6c2b984a5730928f2c3158b882b17113dbaf8a97251554f52a5cd75352c6a4225d461299ed9e5482fa4905f4d20beba417d8482faaa3095140770a80ee24f91629d05ed1e58b235755459b948b3739283502506a94a0d4e991e35323c72647854c8f0c993f85327f1264fd74c9fb09424992849c2509364a0d96941b25323d52687ab4c8f48991e9532a37a694704ca8d29951a9284bfa5097d4a0d289718c12e318a5c63c4b8c7a9718e0b030c25c6bc4a0d7a581a292e364a5c6c42c0c12581a112e4bea5c9752c0c1094256cb04732509a8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13769 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 7, 5, 0, 5, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13770 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 7, 5, 0, 5, 6, 6, 5, 2, 0, 1] 5 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (54, 0x1a21da33c3c96409dacd179d9427b2c807e640a02c715298e2982c80bf5d8122c5035da21d933c3c56409d8cd17959427aac807d640a00c715358e299ac80c05d8136c503698631a2fc84c5f909ac31b01723d930417e60829cbf0f857808cb0404a60807cbf0ea97808d2fc3a65e0268bb0045760092ec01a5b800ab70009721ceac807c5c8738b202c96e001adc0005b80e4b701b1681d7ac807b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13771 : ∃ w, groupOk (mkPar 10 4) tab10 300 [7, 5, 0, 5, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13772 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 6, 6, 5, 2, 0, 1] 8 126 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13773 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 6, 5, 2, 0, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13774 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 5, 6, 6, 5, 2, 0, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13775 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 5, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13776 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 6, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13777 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 6, 6, 6, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x3588b46a9dcad31c39a65b834c678)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13778 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 6, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13779 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 6, 6, 6, 5, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13780 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 0, 6, 6, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (7, 0xe15f35bcea23799e46f3a92dc372db4bab360b17)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13781 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 6, 6, 6, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (3, 0xe15f39c749d370dcf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13782 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 6, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13783 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 6, 6, 6, 5, 2, 0, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13784 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 0, 0, 5, 6, 6, 6, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (42, 0x1ce4cd3c9a096b1106d62215ce4b9bc173a782e78f05cedd8470bb88d47711aaec2419ce4ccba16dc759852eb30c5ce4b93a16e0742dbce85b7dd0c423a1882743106e724b1c8345b4c711698e1ed31c41a65bab4cb716996e4d32dd9a65b9b4cb747211ace4235dc846c3908d9698cd6d319eda633cb4c67a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13785 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 0, 0, 5, 6, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13786 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 5, 6, 6, 6, 5, 2, 0, 1] 5 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13787 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 5, 0, 5, 6, 6, 6, 5, 2, 0, 1] 2 3 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (93, 0x488bfe8cb568eb30ae225c5c65e188cbc2119785e32f07c860d78f07f8fb1bc6225c7465c968233bce1a68a32e4ac65c8b84547504783e39510468c0d7b066119677e32cef42291a823c2116a6be0ec2ebd83318a18571430b62643fbf01577d9610fb2dfdf64f4bfcc478897010ea73a08cefc22a3887536d047256054ddc11e178153750d4de1ec19f42e9ce82392d08a46608f0c40a9d283b0b6f60cfe08d5a40a9d8803892fc061df6584becb807d93d4ff3121b05c0360b8e6c171ed82e2db05c6360b8d7b0682f92ff9f26003e4c037e032cfb2ee9f65103e4bfa7a1440f427a9e84f4bacc9b7a1774f42e01e85bfb697547a1612f42c21b058abd06f16c1626d82c51ec1a03d0b29)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13788 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 0, 5, 6, 6, 6, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (47, 0x122300e72e24b5887f88971b36616e6cc2ecd137899981b112c52446004be9d875985b112e325f4e93869af97d37531a88222589c44b8f28d23251a468a348bcbe9bb28d47451a85ca351c45a9a284522f112c565abaa450c9b8a193d222fea546244a8c4775993d29065a520c3ca4157928683250cfe4a198c9433e928661270ff24e42f494340)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13789 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 0, 5, 6, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13790 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 5, 6, 6, 6, 5, 2, 0, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13791 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 6, 6, 6, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13792 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 6, 5, 2, 0, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13793 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 6, 5, 2, 0, 1] 7 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13794 : ∃ w, groupOk (mkPar 10 4) tab10 300 [6, 5, 2, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13795 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1] 7 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13796 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1] 6 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13797 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13798 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g13799 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0344
