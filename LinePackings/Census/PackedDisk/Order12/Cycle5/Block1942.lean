module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1942

private def images : List Nat := [
  0x2014235a4ca3910201823514eb41120104aa38c89599101a00151c89288c000823494ca391000044649067515112816438869519110104538d0bc99400044538c895191001109804d3bd440104a6490675a910104c540c8a59d32004a6490675a9100002540c46490f555f2b80834c5869090405156719915d9d3a0d202322712206059d251194542a241013b38cc54ae022051a30ce3396205a146111274d2cb00878d1427090605e92511917198205a145111299982059d4511103004c255d68aa6980906059d4511935d5d3b0d2023227951eab00834c586b42a24100b9b8ccbbd4022053a30d095deaa00834c586a3e424100bbc0cc53e4241015b40cc546824100dbc8ce93d4022057a30d05458022055b38d2a3d4022053b30d075580240d3b2848b8e5462624019cb53e34b80834cd865c1d5b0d2023267a3e2ab00834cd8695d4022051a30ce79e54546c20118992a0241017ab8cc48eb6646660114f48ef5646660114f58ef572666011910104e34ecd5c2a9ab92c980878d94248eb3646c60114f83ae69100da204a952024100bbb8cc120123368ebc1650104e332d25c2a9bc9eaa00834c5867aa34b80834cd8682dd5b0d20232677d22ab00834cd86a30c405e504094f2ae15936e0121e754a0241015b38cc0118eb1a035d64895a024100bab8ccb3980240d3a28481a5d3b2ea0341a563aa6810179204a03234b91433be488494022057a30ce75aa68100d9204a7552c980878d942742e69100da204a1228ab18119b08e0118ab18517d1125518022053b38d002a92b984f2b51075980240d3a28485b615b0d2023a679514022051b30ceaadd3b0d2023227549f4b80834c58610096549113be8d5522cb00834cdc6929f4b80834c5869add7a0d2023227029f2a80834c58602dd3a0d2023227a49eab00834c586049eaa00834c586549e022057a30d0122040515371996122040495671994551e022053b30d0028977caa919db03ddf3836a0121653be35936e012165aa9e241013b40cc030938daa71a56e7326ab00878d102ba9e022053a30d0b322aa00877c9026de51a1de0229236be93b1e20229231c5f5b266033165929e022057a30d0929e241015b40cc1220a9008fbd186142aa4008fbc986929e022055b30d01224e800cbad984549e241015b40ccab4b045e460094f029e241013a40cc53234b00877c902b222ca09479b88001190708cbada4863a6ab00878d1025322022055b38d2552224100dbc8ce0322aa00877c9027ddb3a1e2022923a29e022053b30d0bbdb3a1e2022923029e022053a30d0551f2b00876c10265a2aa00877c902a5dea900876c102,
  0x1882531d4bc9102014ca20579b8d0301c243090bc95410106728968d1920114245192b40ce3008e62856ac1123004e42892ac196011823514eb4112100c873096ac15200904538d0bc994000c4620547c950201ca618568d1125090ca18179b890011c233150bc91401844521d49d9902018aa18577c910019c4620568d1520104c321509bad40104a419928d2ce40a4025a0aa30ce2014245192b40ceac112b804d3bd44009002520a930ce50816648c4751110104c7510685953009402490ca38d0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77680 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 5, 3, 0, 4, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77681 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 3, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77682 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77683 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 5, 3, 0, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77684 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77685 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77686 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77687 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (70, 0x1699071699591699691518da010b130599f71019741699061699681518d610196e169905169967010b20010b21010b1009c02c0599f316990816990416995a16996a1708f81699661518d91518db010b25010b18010b1f0599f80599f210196c1492561396851019751019981299151116e210196310196f10198c10190e0f758a0e01310d0b770a10e30ce1040bd98f0a0d5e0a0d5d0a0d5c09c02e09c02508402807009003813b0599f506264c06264b063be20599f60599f104264a03813a020641010e2602064e010e22010e29000636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77688 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77689 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] 4 11 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0x1f98552091a01f98561518d81e18d51d935b1518dd1c0d5a1c0d5b010b190599f0059a751b995b1b996b059973059995059a771518dc1a0b0a05997219123518194e18194f059994000632)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77690 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (5, 0x2113311a0b082116a01819502113d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77691 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77692 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 6, 3, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (10, 0x1018df24177225996d1018de1a0b12241773229a7922999d23140c229a78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77693 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77694 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77695 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (72, 0x43f59e3e4a804276183cca664112533a921839ca0139c9fd384e1940d44c3f127334bbf53092833d53313e4a813d53323b08b33b09083b091c3cca593b08ce3a921739c9fc384e1d384e1a37da5530928236be0b324a85355b3334bc0931d985333bc2324a8431dab531dac131d9a53092812e948b2e948c2e940e2e93e62e94262e94272fa8812fa8822fa87c2e96b42e96ea2e96b52e968c2d334e2cbdbe2cbd302cbd602cbdb42b92e22aa71c2b92ed2b92f22b92ee2aa71d2aa6c42aa71b2980d228822f28823c27965a27965b2796592797a0268104)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77696 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] 6 47 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (58, 0x5324fb5324fd5324fc5324c75324fa52127b50b2eb51ae0850b2ec4fe8a8324a834fe8a94e3ad84d4e1c4d4e1b4cab184cae234bda574bda564a12ac34bc0a2ac9402ac93f2acaab49c3f52fcadc2fcbe02fcadb2fcbe12ac94e324a822fcb2a2fc9a32fc9a2482b242b93442b93452b93472b93142b93152aa7082fa78b2fa7512fa7532fa78d2faa3b2fa7522fa78c2faa3c4794832794c02794bf469abc45b6f245b749449c9d2acaa42fcbca)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77697 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77698 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (15, 0x2ac956594a8d2fcb4a2fc9fb2e93e52fa9032fa90427965c580715580716579ab156b6be56b73c559c9b549221)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77699 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (37, 0x2798266095dd4795d22798255a99a05c98e26198e65a99a25a99a16095e05e195f5c98e35f1a1f5d401b5a99a45e198a384d9c5d402a5c98e43b08b8384d9d5a99a55bbffd31daa85a99a32e939c2fa8022e967d2e96e42cbcf92cbd032cbd352797972681175a99485a99405a9926)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77700 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77701 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77702 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 1, 0, 0, 0, 6, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0x6396546595186095d16095dc1699006a4cc505991a0599ef64cad70599ee2e934964a78764a74d6094846396582e92ff69920e2e93006807cb6705db64a7d7669de665993865954e64a7d864a76e60947b6394bd6394be639657621225)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77703 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 1, 0, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77704 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 1, 0, 0, 0, 6, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (20, 0x1018e16a4e9c22991222997122999327965d1018e06a4cc822990f2299702299926e91a56d11ff39cb4c6c92096c92396c924e6b0db72fa7ce279655)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77705 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 6, 3, 0, 4, 1] 6 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x7192dc70147d6fa72660947d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77706 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 6, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77707 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 6, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77708 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77709 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77710 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x869af085196d7d977284f58a83813182610481114780849a7f92557490e37ea7ec7e99967d8b777c84007b80cf7a014279dfe578f5c6750ced77811c76803f748d5c751d99749dbb730d53720030)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77711 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77712 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77713 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77714 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77715 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77716 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77717 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77718 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77719 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 2, 0, 0, 0, 0, 0, 1, 0, 0, 6, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (27, 0x9945f598998d989999881daf97c5f29611ff881dbc879daf879dbc95198d94c5f593460592998c9192009091ff8f05528e40288df2438cc0288a198c8bc6058a19988945f2880d5d8519997e9998878d5d)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1942
