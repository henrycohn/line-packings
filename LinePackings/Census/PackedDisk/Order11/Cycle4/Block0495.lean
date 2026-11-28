module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0495

private def images : List Nat := [
  0x4d823288e82293aa591010ef50a8f9090402e06600048aa4f48ced98d2e6560401962921d00197561240245557a46769aad448027c544012917b2671a56023271754e34aeb21180b8118e4d22a01102638d2ac04604dc45312a7d04820250331235c255718046100aab20e38d32201559b9871a612a3c48201703308054e2ca9c697314e01102848d400892820d55b5e202a54321e56c28a889040364670808ac8d06956e7412ca80879a85572593010f1508404424e334aba808650a74435f1409f2a00cd5c09233514009f1511027caa0335702514f12080940cca49402204c71a040526a730e34c080a315071c6991014629d338d3001202331527a28204a08719a55d404708d4541a893a8061133544e381972a804d7a08ea81844cd5138c40a4906834ab7101454dcc38d3000a44538d14b28024dd51196d82080a4e2c51c6970806a4948695f1531c02205091a8e00a069d5a55a554889040364674a8a01102638d0796344364201960928044098e341934d22021dea1008c12a06a3d12100d28510b2b5eeaa593010f15084025152444ef6808a30a6e43615a4d2c880877a8420110aaca277b4127890402e066090d848065d5c40118ea08d35c10201ab0449656bc526c10032eae21a4d450027c5443009574a091ada243c06a2a502308a8b28204dc64416e919b400905008ce828954b260238d050aad449546008813a069008a309d0436555322241014919c075669230678a804aa986145e89080e81912595b402a32a184d2a1c074e15119656a0068090c249eaa080e81a48595b47512c980878a84024c4a71a8d441944ca2021dea1080e5124861e3500a4a438913b28053004409d0348028111463cea90249644043bd42341a89004fa288024dcc11aab820d45c260135e820a4d854065a5c400a544114f3c595701844cd5138d547890404a0663a006113554ce3a380c2266a89c60701844cd5138c0a7890404a06608143320e4957212a2c98089ab8c2436150197371275030898a9e71d2606113153ce300244539871a60024d54309ed44040a91c8544ec90055339448a592102a46410f3aa4243d5401233618ce5c2a01364820091650469adc834172a804d7a08015512229e78b1c09c2a232cad4018e11944849149d00c2262a79c6004552309a5438029c2a4434ef5001174c46595a850293891871a5d404a2f228e34b014608ca23a08900128bc8a38d2c,
  0x19b5101f222911122860364474166854406c88a43cc0241d2aa46b680486127451df133a6205604521ac202344cd4f38c48a18128118e5caaf120805c0cc12244051467322aa44044098e34a6403e898a9a718a552010a33991052223288c72242acc807a0cc54455990104198a7be55120805c0cc8aa802204c71a4f55048202503300234112aacad7a04a3029223a0d01155641c71a640229cc854e34c9025180fa12126c0807313554ce362a624100fa1a12340406d08a43e927890402e066090f950066ae0462a2241014919ce010c2ac1126ae80218537220d5829174c46595a802a93891871a5c0a4a2f228e34b015945e451c69601d3510c265110532602204e81a803494271111654527a9002468c338809b135544e3032623288e822806122facce34ae6ea9a0403502501849c5d538d2b500823524e821b4128c07a090936869080f4118a89840429f464e25a9a4203d0462a2e854d2201a8128061560e9b4ab4a80411ab27410da9a0014dc85119034802ab90a230c01309572a33480c284aae695693004c24e8a7c52c010c2ab91282eb34b22021dea100c27427569569351cc9081151110754049198a120c01309072a7548a48854066adc491a0205104629f033840ac88a4344604a08a396d2ccce102b02290da094604904741ac754d02024812a42418158118e580c2ac9d069569a2a42410107198051233a3d233b6b27890402e0664080ab12e54ce3a2a202204c71a542022c4cd4f38dc0240d3a890d5d404409f23416da808814e0672da07d271228e34b28241011519cc9c1c9654043cd42308144364a8bca030ab09b9a55a5d599a040350252804409f43424dac2624100b7199034880ab84a6254022054919d06c95401102638d090904051467322a950482020e332153080d911487a47583972200cd201d3aa98919e2403275545233bc8074d94524678900c8ce8a48cef201ca6526919e2403153a45233bd239b99581006590145464f48ced9d00612dc8834b4988c08b88a62480ac66c7a467510148cd4f48ced9d446045c45312402a33a3d233b40454e2ca9c6972a6c01102740d40118aa18517a24a8d048201b233a80245527a4676a8049b29148cef]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19800 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19801 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0x35b78c9adbbc4d0e8e66650191901900c80c3cc8c4026461fe3129fd8e5edc07add9e3d6ed5309bc28f5bb68bc43c43d6ed02eb5500f5bb5c7addac3f4cce292f119497894b6b44c5935f92b3b931516c30a4bc5250516727b5d09341c6c962f3a4806030e9a310e8c9943636e247773422a0569152f547464d0171c86218d210f5ba4c8099803d6e991fb1008f5ba6074645e397b731bb71484453786a0e3632032317c26e03d60986213800f584207ac1383d610c3a5fb42f84df0d8db98b12ed856b05e29581a1225bd09c0840487e120f583607ac1d03d60dc44927a2027690f12fd0785c1c3a66281b1b720c944785c721c1eb03c15431509ada204cecb022392a111ca107ac1183d6090180a300b0e210481c201d30940e9850074c1f03a60e814a47c061b9a01028c),
      (96, 0x14ac1c0a560d54e52a229582014ac0f8a560754a8054a330881d18c88e8c61518d01a9936011d190f8e8c5f918d01e8c680e4c9b001adb8f4d6dc729f7c734fc6a228615e8d70c329a4e0c4d270926938e8fa63449c5b404fc6a1271aa48eeec089a4e214c9b011d1ee38b71dbe6b6e6935b72a25e41ccdce65c6d6fe935b72100c3728d6dcfa6b6e73343a139ad48492a06d6925f89492fc52497e4d24bf246b6e3535b718231dead18ef5c8c77af48391fa3cc37d18ef601114da463bd6a29333510b97e865f7f42264d2080ba47464cc3a319923b7481adba3c8eee66804c8723b5f11fcf9347463743a31ff1d19349f4c404f496207978a420265e9ddcf5c7464623a317c3a3dc69d1f0f0e71e1e5b8ee035b7661adbaece120326e732036b7f09adba902229c4030de2),
      (95, 0x1adbb00d70c646b6f1e35c321300c8f4cc9fa6bf364071aa1e37d50187463723a312070a985b7d1d20d6dcba6b861f35c31637d3dc5b85b68d24e345f9b0636cd051b31cd6d98d436bc6701adb978d70c406b6e846a4192b493880d6a42ed031ad673ea7331deb1946f1ac95f3063463a315e28d8517046b6ec135c3199adbc7cd70c86c032303327e72fcd9055add52ad6ea656b753ab5b9115add5066501f5ea8348e8c7f976a572bd3aa55da95d2b5bc18d6dc92ad6f045c9d42ab5bc156ea6fead6ed956b7672b5bb515adda4ad6ed835b7252b5bb455adcd8ad6ed35518712ccf2a162dd10b435fa59ae01ac5ba1d5e390aad6e9b56b7492b5ba5d5add2aad6e9a56b748ab5ba515adc7cad6e965520f10a560a052b04aa9458354a2c20a5611052b082295839)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19802 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19803 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19804 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 3, 1, 0, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (95, 0x4a933c650a61726523c93291dc911d86089cc8e9467f901b614894266406d8d2036c58f2964470eab638755efa2df10d8bdbc68ea9634756b1a3ab48d1d6e390d13dc866d9180bec8b0cd5c5432a2242f1310134f8809cec3c33961861b2e4332b858aef3a518f9d28c82fa2def721a15b90cc6dc866708c67e174a320390ccb5c8667c8c67e374a31fc25e9d212f4dd098a4c8340414113996089ca8e9467a8026fbc013796009c0f022d9a2eb550ba5190d18edb28c776f463b6bc01377e009bb7004de38026f04013771fe25328c77707e302da197a19f8c0b4865e877d16f83e00b988edd1647772d23b5e38b12805c868a2e434237219b73d8e951e84434e434487916cbbc5dc9c809974e4342d721a1d390cc75de1412ed1976758e3aba51909ce1c14e4331f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19805 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 3, 1, 0, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19806 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19807 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (45, 0x1543083a133b9509194e78b66b522db9a7b3f14b978207466f43a3323a03e79a31e9e50ccf37517cf13cbc4fd3d9f8074672b4d679b4333cd5296e787468805d5b352e9d8dd24b6e68e4e21453083a133f14e4cdea62bc11393323a133f0501f3c67cf13f3933959e1d8dced6e7a726881362710972f5f4d61468f2de93332b8c98af5f4b97c5a5857192c2bc7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19808 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 7, 4, 2, 0, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (79, 0x4c578f2ac554f952679ca933d5f5391262bae9407a30c89bbc644ddeb226ef391377bba187de4d7217226eef772669c89bbe5f54d831e73af7f4a63bea7285b2146ed90a396b47a0ba22a96363657151bd9888d44bea7274c57752c701fd7f4a6498aefae1a35e30ae7e1744550989f2ed6116870478a37d535fc09ce15fd298afa9c9f407d03a03e825ed1552e88ab3407d05a03e83231e062f08bdd3c3d03bc22f7ddcb28ae868af7262ffb81e98cd89c442e31116e1790b01f07d91189ad0fd656c8518b5a3e056d0dead0fd67668a113cb767d91189662bd4f6380f9b01f084c57bb6bf0f235d60c5ada1bccb0ae2eb08b41562aa5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19809 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 7, 4, 2, 0, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (96, 0xa7a339d619b929e8c5d3c5c8cb82e5170c9cc69ecfaf4f67c3d742cad6d08e87466f35866e3601957d3d9f429ed03bc180ee1d19cf53d1bfb7ea876c032aedfa984d3d9dfb7aa5cbbb8ad5d916ea53d19bb68a833518da7cfc5256e6350e9ecf074f6791db4652d3d19ca9e8d13b4541a463c4fd01f47918f1408c78a343313a21989d50cc4e5b22df20b8e2f9e5e9e76118e67978a03cbbd653d9f569ed045ae85961d1a2c8e8ce529e8e0dac3b5b2eada1974ecaf54709da93799d3a61253d1b034a5241a3291a1d19a4a31a2433ef4ed9f8a4e4d2731681a5cf3f14905d6a9fa7a32f2498a0124c5139d7827463c53241c8ef2e252c8c78a243313b2080bc07468c41d3265cd994211ddcc900990a3a344a3d258e1e5e2848099603a33963a3e50e662a8f2e2548320329),
      (15, 0x53d9ea580656195175bca8bae53d9d4b2232dd91196f46342ae4465b7645bab911970a7b3c2d3d9dbb6d1949ac51ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19810 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 7, 4, 2, 0, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19811 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 4, 2, 0, 3, 1, 0, 0, 2, 1] 4 10 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (15, 0x71d9d838e8c535430e6aa1879f1d9d22a861a15430d4aa1868dc98d2ea861adc82dbbe3b3d2710cc2aa861555430ae)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19812 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 4, 2, 0, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19813 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 3, 1, 0, 0, 2, 1] 9 382 w = true :=
  ⟨unpackIndexed images 55 4 16 25 [
      (48, 0xeab3d68e8cc0fd0a855d56757673d2422121ffc8a7b1d5678deebf65f559e57cea687d54687eab3b1f5518b3c8a7b7d56758463c529dd839d107ab1e360e1f092ac0e8cc53bc7d7bd567e7eebf5af55a0abb683d3d546e1eab3d70e8cc08eecdb43a3310eab3adf60b6ebacc451d5682c6019bc7551c63aacf5e3a32fbe9aa9a74d549fa6aa57d04339e785d9f3c2ef39825dfca0f50)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19814 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 1, 0, 0, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19815 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19816 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 2, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19817 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 3, 1, 0, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19818 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19819 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 1, 0, 0, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19820 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 3, 1, 0, 0, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19821 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 2, 3, 1, 0, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19822 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 2, 3, 1, 0, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19823 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19824 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 1, 0, 0, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19825 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19826 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19827 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19828 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19829 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 3, 1, 0, 0, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19830 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 3, 1, 0, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19831 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19832 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19833 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19834 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19835 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19836 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 3, 3, 1, 0, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19837 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 3, 3, 1, 0, 0, 2, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19838 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 3, 1, 0, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g19839 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 0, 3, 3, 1, 0, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0495
