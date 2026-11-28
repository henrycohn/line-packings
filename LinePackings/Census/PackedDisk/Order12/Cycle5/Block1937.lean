module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1937

private def images : List Nat := [
  0x9a6d1600877d1427d080546c2332694b88064ec612a91ab80435e0c50912136d5800cb4cdc4758043560c50912b38806266612a915504803092819d60188c1490eb2a9112004856ca619d30104655e8e8224d038043560c50912231d60285581912b4e29600877d1428da69600835d5c67d84802892819959400435e8c5090fbca0672ea2011895444803094919d720209732c33ce8a20189742c71aeb2b3a69600878d142010ce149556a2178540435e4c5090f9b2a9700835de06838d20309440956a454264ec6011c962480a46e612a4fa46ef500876c902b468f500876c90264480b266233aab53c80a46e23326993d02b36a034165a3d02936e0341658a48065e8612a4f64ed1500877d1027540435e0c50912a3c80546c233269bbd02936a034165bbe91909474b080b3a0692ea0121a50104a359d2821b5a2142646c6011d383a46a2ee0121a5aba0692ee0121a57dc4802892819947d04802892819968b08055e861224f54655110176a0ce8380435e4c50914936abb1a034b880ab8806266612ad1b0206acda243cab956ef4004d3c5440104a35a0c921f51029245da682caf74080626a612ad353080952c61220f9214265e86011d1a308055e461220f9410255e860118f95c480289071994a484802890719967560692ee0121a5a3c041490a61a176448055e861224fa3c4802892819965444803094919d67248064ec612a91544041510c71a5780ad5700cb4cd84754806266612ad1202965184c7c910a284803092819d67400435e4c509140114263a8644af110254311c85c2cc0114293286442ef018482518e82a5763880b266612a9110292430868594f010ce1514c82257010465518e822570188c1410ea2a57038806266612a91010c274d8a442d500984748c855a15028041490c71a1540804856ca619d32004655e4c7221553c041491461a16726d3600878d142b0184acd3072c675484803095819d6708c0a4eea23229808c0756ca2326953e5711015820cc43e573080bac08c8be8ab1e6023123a4aef500834c586a4acf500834c58674c0435e145090d7d2f1500834cd867d2d1500834cd867d04802896819937d048028978199353e9120813b30c84361530813b388aa4848028967199175669600878d9424365711811a288e8380435e545090d43d5411813b3090754d00309240956a484802897719917ca8ab1e20231235444803096919d5544041511671a4d5444803097919d5a9608936e0129e7038d0111579228c901b779a8359628040d21114fa22cc43a15118179288c0544a33e4cb2225a81b779a4359628a3c041491661a0babacc98d2022a27,
  0x120c0836aa23ad33380264ed041154010c274eca442ad3384082eac22257010c26468a43ad37d44802896819928544802896719925480414114619d61208053e50332975088093ee833291408c0836aa23ad344257118157a88c3010274ec4542ad3018474ec25522982e93b19c34b080a8a08b366033965058d0111557a24cab6d3809055b8c034dd6600898d142708c0a5a2a2313334dd64004dac14453e5720811a30c87300435a1450912a298474ec201a098928cb2660339630404802894719927c848028968199465257218117a848a4dd66288981802758d00309240954bbe15911476a0400280414112619d45104093eec322158584802894719929404802896719947a8041491461a167300435616509129280414114619d6758806266612a9101048656d2819cb65880a262612a4f0088a34dd4b322954880a3ee233229202d46262a93ce3011c664ec2442ab1025432dc8b41a5aa671600877d942ab8d003092409564b080a46e612a4f726b3600878d9428b080b266233aab9b080726a2342eb740d203094409568a902a3ee0349a54b080b466612a8f4b88064ea612ad17a880a46e2332698a88064ec233aa901154138d69220da290293ee0341a592880a3ee2332291008c4468eb2a6703080a262612a4f0288093ea233229028806468233a697a880956c61220d7c90255e86011918a880a3ee61224d7d102546c601193]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77480 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (14, 0xb40010ac00b0940070940050875c507d48906e26b05e13f04f58a03610402e10402e1050199ba0099ba)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77481 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x1f75cf1476ea0ecb8a124a65124a5811f6eb1e7808124a4e0ecb831d57f71d57f80ecb851c928d1b92a81a48a31a48a21a48a41a48a51999c81899e11899e3189a4a1719c8161a4a1619e31619e115f5cf1057f71476eb0eca6513128d124b8a124b85124b8311f6ea1057f80ff8080eca4e0eca580d12a80c48a30c48a50c48a40c48a2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77482 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77483 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77484 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (19, 0xeca6f236cb2236cb40eca63244c9f244ca6236cb3236cb50eca56223be80eca5f21966f209d65209d61219692209d89219694209d8b209d85)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77485 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77486 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 6, 3, 0, 5, 3, 0, 4, 1] 7 95 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (1, 0x259956)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77487 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77488 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 6, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77489 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77490 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 6, 3, 0, 5, 3, 0, 4, 1] 5 21 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77491 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77492 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 6, 3, 0, 5, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77493 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x355a5938cbbf374971363c0f34d2a8355a5834d2b633409732c54731f5bb30ca612f915e2ec6b82dbbe72c46ae2b83a92a4ae729914428832d2798df269250)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77494 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x391d77391d73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77495 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (16, 0x3c3ffe3c40003c40024026a340269a3d19ff3ac01a3f9a1e3d19c73ac01c3e8b073d19e03c40243c661e3bccc73ac02b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77496 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (83, 0x3d1a1a64c76e3bd6a40ecb896308bf62093658d35158d3526162ee4d708c0ecaa06013825ea82d5ea82c5f98ed5e99c75f98ea5e99c55e99c45dc9575c0cfb5b4b455b4b515b4b8f5a165e5998f05119bb5119c45119d65119de4d70c44e5a9d4d70c50eca99534a95534a98534a96534a9758d34a564546574a8c56454755565255562e55568a0eca5c53267c53267f53267d54367453267e4112b85119c55218f05119df508aff4f76e130ca954e5a994d77fe4ccbbb47da990eca960eca984b52a84b52a94af62130ca674952b648c09747da584552a846890245529c4552b6448779430f370eca6c0eca6a0eca68430f784212674112b9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77497 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77498 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x6d407e6d404b6d40846c73716c73740ecbb66a4ff96a4ff86bf0f76bf0fa0ecbb56a53a869c54967f25168587c67f25066da94655489655493655eea655ef4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77499 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x73f6e40ff8000ecb887245d47245d26858be1250326858c26858e971e4f76858ea71e4f60ecb7d701a8b6ef09a6f61f66ef09b0eca5b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77500 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77501 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (21, 0x30ca695b4bbf47da597dd1297dccc67c4a187b3d947a4a09783bfa79ca04783bfc76997530d04075bc07774d947403ac76996c30ca7f75bc0530ca707403a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77502 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (76, 0x3c400c3c400d3c401075a7a175caeb75a79d75cae79cc5d69ed3b09a126689bc0f9d19159cc5e39b97899a12569a12759a12653f9a6a3f9a677e1a6f99cac399c9713ac0193f9a20355a8297117d9846b897115e94c766964c6a95cb7f9264de91725895ca9f8c195e8b401a8fc00094c94c7dd9958c16f18b3d3e8ecc45935c1f90da959264dd91725790da918c195d8b40198fc00d8eca6c8dda5b8c16ee8b3d3a8a27b78a4afc88124a89bbfc8739a18711468812ad8711448683632b84048500d084032d8388ac820efe818ceb80114d7f47767c4b8e7e1a1e7c4a167c4a787e1a20)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77503 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77504 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77505 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (7, 0xa31246a212b3a1999ba1999aa19999a04a7f9f9275)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77506 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77507 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 7, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (49, 0xaa198ea212b2aa18eaa198edaa195eaa195db676e0a04a95b676e10eca95b5f5c3b4d2a8b375c34952a8b246aeb1f58fb0f5bb0eca610eca70a212651f75d1aff5c3ae4a8cad76210eca690eca67a21266ac758fab00d0a1995eaa18eda19961aa18f9aa1961a1998fa1998ea1998d9f92b2a04a699f9266a975c3a04a67a8f621a7ca8ca04a709f9265a6758fa580d0a4f5d1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77508 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 7, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0xeca6eaff5bb1476ee0eca62)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77509 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] 4 10 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (11, 0xaa198fa1995daa198dbb75bba04a62baf6eeb9f58fa04a61b875bba04a6eb7c6ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77510 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77511 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 0, 6, 3, 0, 5, 3, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (25, 0xbe1248a31245bd924cbd924ac38df8c4bbecc38df7c23be70eca6bbe1201be1237be1247c10df72a3c052a279dbd92adc10dfac01250bf18d7be1202be1200be1238bc196cbd9256bc18df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77512 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 6, 3, 0, 5, 3, 0, 4, 1] 9 110 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77513 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 3, 0, 5, 3, 0, 4, 1] 5 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77514 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 6, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77515 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 5, 6, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77516 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 5, 6, 3, 0, 5, 3, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77517 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 5, 6, 3, 0, 5, 3, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77518 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 5, 6, 3, 0, 5, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g77519 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 6, 3, 0, 5, 3, 0, 4, 1] 4 8 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1937
