module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0490

private def images : List Nat := [
  0x756d3600878a90264c0415150321f7936eba9a034b880bb6ab99a034b88050ad4600899ba063404044a9653cad128c092297834af009c4b1a0b9d5a848dd764ea022a272026aab9834de062026a63ac34d60648dd564ec022a272018a9bac34d6062022a9b2c34d5c671ad58004d9214440ad2800cbab98440a54800cbbb9845480415a0e321b55500414a0e321b774c0435a0a121b533840942f4434ab302ee809056ca8a3020e909056d2ca10208b99c55d66c34040456f253cad6500414950321f7120c08525772cad5480415e0e321b5202ce609478d248202cca09477ca0874c043560a121b7128c045257834af120c084af572cad01102a2acd93cf101102a594d93cf112080552d3644ef70af3a00c98b144602b6708c55c2481229250091b31c60128a9090dbc1c633ad09004da214433ad58004d92144342924004fb298430102a42456dd6e12a96400cd941c455a5411010419cc5525711010419cc75a15310124094c122d2800cbab98400a48a11477da2c12a5441017819cc03996218545225014257418145118e638041515232237029c4808d5b49a841ad09004fa298481ace9004da214480a48b00cbab98491ad04004fa298400a48800cbab984532961101241a0e8380435a4a121b501a1220955732c883a57310144094c028c2811d79552c0300414950321f563af3a00878a90212a964100d91a0e00a0672889ab2760120e3284d92296ba2ad99a035b880122d451813611d010246a29057da2ca300414950321f7012cc708cbac248a32f1900877a9020304625e50429f5942eda09077a880ac2ed909077a880b42ad909077a880042ad909077a8802315604dc811a155300415250321f7019d02205362ad4022af909478b080a3af3600878a902b3a93600878a9021200654a8e232370194224a1563937922efa09478b0800104a33a0d44ab655a541100d41a0e14806522ce23234552571100d41a0e532961100f41a501024642ac57d22c1010692a857de2c028c29120da5d2e922eda9a035b8800088a71a0965ab210206aa2456ddea001c499a035d5a8a2a37980834b1c6011025519693cf1b566b899c34b080ade6b899c34b080bd66b899c34b0800566b899c34b08033840856f2434ab010c262ad574d311208054a96644ef01102a315793cf112080942f453ced011025329793cf10110292a97834ef102069110dbd1ea032962184f522500399621851522920304625250429f7038462519242a37ac2eb999c34b080bc2ab999c34b080b42ab999c34b080808c0ba25572cad8184093af4434ab84aeba99c34b0801010491a0da5d6e042ab999c34b080,
  0x742d5600879a90244aeda9a035b880302f26d1e35962800984abae79a5701208055e93644ef01102952eb834ef81880756766246b202ca9b2af89c6943eeda9a435c0808d15661e60239231a5d582ee0349a5856ed909077a880301027d1b3895771215460093b3a0615d1250091a31c6156174008f9298601942b1191a4d2e356ce8004d9214415a8a400cd941c45469611012419cc5469711012419cc0584a311d2442ac15248800cbbb984142d5700c99b14464d561101441a0e01aae991834c6ca04d96218545220e055962184f5225054e971100d41a0e00a06a91cbba66c44aefa09478b08003a93600878a90285eab999c34b08048dd582ee0349a5202ae9a9833c6c82026c8aac33be8800984a99d34dd7001102952eb6bcf198d96726a034165a0237791433b64875617310124094c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19600 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 1, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19601 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 4, 1, 0, 1, 1, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19602 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 4, 1, 0, 1, 1, 0, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19603 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 4, 1, 0, 1, 1, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19604 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 4, 1, 0, 1, 1, 0, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19605 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 1, 0, 3, 1, 0] 8 254 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19606 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 1, 0, 3, 1, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19607 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 3, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19608 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19609 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 1, 0, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19610 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 1, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19611 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 1, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19612 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19613 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19614 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (80, 0x131fd906237806237906237706237a06237b06237c06237d131fda062372062374062375062371062373062376131fdb0623701215c41130cd1131b510aef20f08810ead2c0e8f020d897405233405232a0623d605232905232b0523250623d40c8fb4052324032b3b0b0c2f0234f10a112d0234f2032b3c0234f00523330523350623d90523260523280623da0623db05232709871305232d0623d80623d705232c0001ea0623d5088ea00523230001e90001e80724470724490724480623d10523200523220623d20623d30523210234ec04a6920234ee032b3d0234ef0234ed0001e50001e40001e6010c900001e7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19615 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x19a0c018ad25171f1a171f1b161f4c151f0e151f0f161f4d161f4e151f10171f11171f12140184161f4b151f0d140183)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19616 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x32b7383d2d123d2cf03d2cf632b14e32b14d32b15a3c5f6f2dd2c026e76726e7853b5df13adf812dd2af3966952dd2dd2dd2e12dd2d138da7238df810a112b1d6b3f1d6df51d6d5137dda81d6df41d6d501d6b391d6dee36e75035cc9934130132a7703412f13412ee3412ef3412f03412ed33870d32a7d632a7d532a7da31a727088e9f30a71d2f823d26e7b326e7bc2853292e48522dd29d26e7b725610709871b2dd2ba2dd2ab2c5f6f28533c088ea326e7e02b84ba2a2cd62a2cd5292cda292cdb292cd928530b26e79b27e19526e79a255ea7088e942452442160e82359812252412160e72160e520d9741d6df11d6d4e1d6b3e1d6df21d6d4f1d6b371d6ded1d6b361d6dec1d6d4c1fd3041d6df31e61901d6b381cdea81b8e3b1a84a4),
      (71, 0x57b6f556a79155eff1546cf85369774f2d915246bf51468b50e3ab50e3ac50e3ad50e3ae1fe79650e8c61bac654f4c984e95ff4d503a2dd2bf2de76642710d3b5d1a3adf482dd2ad4271064c0c532dd2e02dd2cd38d54c4b8f5142711042710c4af36d49d5d8426ddf479a7248e4c1479d4d479d48479d4c479d4f479d4a09871a2dd2b9464a812c5fcd28533d088ea245e6234403be2853114369f327e19440ef31255ea4088e934354fe4354fa4354f74354d942710f42710940f1f640f1f341623140f1f740f1f540f3c93f55f91cd7cb3e84b7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19617 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 3 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (6, 0x5146ba59ca7d50e3af50e8c75814e536e743)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19618 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19619 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (82, 0x6ec5357bd4387bd4126dc54e6c630a66e7451324ca6c630760e8226b35876c63097a6f8d5fab0579ed2d78e6dd57c00e77c38576be2f6b358675bc6274c34673bada7297227196d77196d57196d96ec53613250a7049aa704fe170506a65b2d16f4bad6ec5346c630866e7496dc54d6acffa6ac6e41325076c630660e8276b35a96ac9db69d1525fadf869cdcf6816443412f93412f73412f832a7dc13250c31a73732aa6232aa6131a73931a73813250964c56067673764c53813250b61631e61632166e75765b2d260e81764c53763542862464313250861632060e8285fadf95c33d05eafd55daf005c33d15c300d5b06e75a8c0b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19620 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19621 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (36, 0x8751d58751e28751c4873a818539ae32b15d26e8a47eeda68660a37eeda38551c106261c02365884b6545c241d83a2c75c241e1122db820cbf820cbe820cc6820ca9820cbd820cb0820cb3810bce810bcc55e67f80e96a7f3cfa7eeda57f30cc7eeda27d42a27d42a17c41d3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19622 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (60, 0x9e515b9dad358ae8ca88262a36e6bb9c615136e6ba9dad2e9c615236e6b99bec9559a5f99acd349ace969ab1ec998afa36e6bf906fee906fe498ec4097aa1796694f922b709550b442713b90755c3f6a8f9450b09363cc8e0e28924c54910998906fcb906fcd8f4b988e0b2332b73d3d2c8732b1612dd2068d10651d6a288aeda51d6a27088e5e2357ad8c5e771d6a241d6a251d6a1f1d6b741d6a261d6b6a8aee4f8b597a8aed8e89028a88236a8823b5882369)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19623 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19624 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 5 23 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (40, 0x7eee867eee83a839688aec218aee4e7eee829dad27a766ef022c6079ed166c680ca6e207292c841d6c1ba5b8b261681c6167fda4259ba394ec9e511b7f31b4a2e6d37d437f7eee847f31b37eee857d42a8a1dfe8906fcc36e6bd7f31b17f31b2a1dfeaa072ea36e6bc9f43289f43299f43277d432f7d4334)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19625 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19626 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19627 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19628 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19629 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19630 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19631 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19632 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19633 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19634 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19635 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19636 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19637 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19638 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 4 10 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19639 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 1, 0, 0, 0, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0490
