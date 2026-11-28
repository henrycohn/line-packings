module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1770

private def images : List Nat := [
  0x14806821557119644a97789478b08075a154900d9184a83a574900da184a756174900d9184a70184542a71a6f22014ca090fbca0640a16a808f9298640952b8091a31c62024aa090dbc1c640a50b808fa298620152b890dac1c6010cca0913b3a0a008c881193b3a8a0288ca08d3b3a080094890091a31c60088aa19d3b3208008ceb1151a324800910a808f929862018e9aac78d102659d3490158184a12912b80cdac1c4819d2b8089ab1420188eb0951a3248120046524b71a160104682acf9228c73215490179184a20152b88d1a31c871a16a804d9214401142439879dab050912b80cdac1c401142432c78d26e100c8911cbac2cc100d0b11899ba8a101068114fbca8c0104a930d5821d6101446190fbd25001a0ea804d9214400a08900cbab9840090a900cdac1c40088891991a2ace128047510d81a5612006851537119671ad0a80899b142612d4880cb9b90285804648cf5091440a12b80cbab9840104aa38cd922160384693091a2156ab60b1de440190f0388c99857a29103020eb09056ca8a10148911878d2ce010c2431cbac276019d0a80899b14200910a80cb9b984001c6811834ce8a01048a31cb91a16b31d3490158184a0104672a8d8225610110b11477ca8c0088aa19c99b2d0031d3490158184a000047284d81912732d0a80879a902952d0689077a880010467514d82256011d0b09479b288452d2789478b0800118eb09478d2480328e980878a90220194b88cb9ba0802292789478b0800008c9984fa2910201ccb08cbac248010468314f92296200c2431cbac2760018e980878a90200248789478b08065a8e980878a90220048a31cb91a162004672a8d82256000468114f9228c03a154900d9184a0104892995819d60104673157822540024f69e20229232004892995819d61208035a157a9b301102349556c1f7010466495472216b3254880877a902a3257880877a902ac257689077a880b4255689077a88003254880877a902200c2451935ba37bca15780876a90295a15780876a90212080349578b1f512080342577a9b5a4ad0599c34b08050880322d38b1f4010c2429959ba3600944419919daae010c242ad38b1f4a3e5769e202292303e5569e20229231200454a14619d61010451a0dbcaae0184023a156a1733384025a156a173bbe5569e2022923b4293599c34b08003846830979215405846730958215234802441d451196010c2431d55c276942d5599c34b0800110232a576c1f400944622913bef28be9769e602292300984519d34d6f004293599c34b080010c2432d35ba340104672a576a21433840242576a17584ad5599c34b080,
  0x34112b804fa2984bae4d2d602019c91024832a857de2c102d0322456d5ea0110251a0dbcaae7020615a655d52c5010235a857ca2c1028a222477ddb00480462854719100020613a655d52c34002459d25119471880142b34b17775804640d450912802ce21a435d5a8010c24598b9ba348024613aa55dd2c50880359899ba3400984519c99dab000a06411cbada6c010c2452cb8b1f250880352c98b1f20114ca090fbca0610206722456de8a0124aa090dbc1c612250b808fa298699ed17a6a02316348eab6cec023a2798ea95c6c0231e714112b808fa29861200454a17619d40184024a8f6a17000e695c680231e730102542456d2ee908c025a095b9b4408c02524b6c1f6019d0911834d6ca00a48811477d2cc808c025aa95b9b2a2ad2891834b8c062ad4991c34c0c001840249117a9b500206709056ca8a128046491571a168184025a4f6a175011ccb08cbac24810104542476d2ee009c6811899da8aa3256880877a9021200454a15619d600888932c78aa8e1010682a857cacc10144622477d2f0808c024ae95b9b4008c8911cbac2cc018402424f6a175349d0b8089ab14212156a00919b1c612154b80919b1c63384024a976a17014948a0091b31c650184752e33c64815910a808f9298633a50b804da214433a16a804d9214412a48a00cdbc1c458eb34b6e0341e512212a00cbbb98412212b80cbab98412912a00cdbc1c458ed34b6a0341e5202f462a433be0865004728568191235a0ea804d9214415208900cbbb9841510a900cdbc1c414910b80cbab9840488aa08d1b31c881880159d34b175341d6a80899b14260880359cb4c27401ace811834ce8a95004628567191064dd5490178184a7018455a671a6b0128c0249156c1f7050467309682152b8e557a62033165148068215671194a8e698aee0339a598ed14aea0339a5028c2411d7ac26c48eb38aee0339a514880321578b1f489ed34be80129a548ed38aea0339a501e914be40129a500e914ae60339a500e917a6603316588e977a6603316503846811579228c2028a64ae33be0803004728558191200e698aea0339a594297689077a880a22d2789478b0803200254a15611d6922d469a035b8800388ca9851b29120588c9984fa2910b018453a671a6b075404640d650912922d569a035b88074196a80879a902120c024a155b9b7128c0222576c1f434040249177a9b5b3994980878a90212080351538b1f792297789478b08065804728558191244ad4789478b08003994980878a9020120613aad5dd33202cc72a833c64863a96980878a902120c0242b35b9b7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70800 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70801 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70802 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70803 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70804 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70805 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70806 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70807 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70808 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70809 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70810 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70811 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70812 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70813 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70814 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70815 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70816 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70817 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70818 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70819 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70820 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70821 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70822 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70823 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70824 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70825 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70826 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x93c4a093c2f1a4098093c43093c44093c2b093c45093c2c15246a0f245e0f245d0f245c0f245f0f24600d8ed306350e06351206351606351419342306351006350f180a8306350d178d421401fc138c1716062706350c0635110635150635131524690f245b0f245a06350b1401f91401fb1401fa1401f8138bc8120c1211018c0e3baa0f3ba910245e0e3ba70f3ba80e3ba60e3ba80e3ba40e3ba90e3ba50d8ed20d8ed00c8d85003f6a0bbc46003f69003f6b01350e003f5e003f5f003f6c003f60003f68003f5d063f6c063f67003f62063f6b063f66003f630a0ed20a2d03063f69063f65003f61093be50894a90719f6063f6805b78004032c04032b030d85029f62013c46003f64003f65003f66012ae4003f5a003f5b003f67003f5c),
      (28, 0x1b08620f24611c0ef408893e1b06cb101f9418165d093c46093c47093c2d093c48093c2e093c4e093c4f093c32093c51093c52093c34093c50093c33093c53093c35093c4b093c4c093c30093c4d093c31093c49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70827 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (26, 0x2a8ad92b1b3d2a96aa290022280c5827073a2706c226873e25862e240d85240d86240d84230d7f230d7e228e06228e07218e03228e08228e09218e04228e0a218e0520009d1f07281e059d1d059c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70828 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (41, 0x3f11493f114b3f114a3f11483f11473f11433f11463f11443e917d3d8aeb348d543bdf273bd9e53c5f9f3bdf283bd9e93a50573a505c3900ae2b1da32b1ca135d99534b1f6349d9a38c94c37845c3603b435d12934ce9c334dbf320002318031300c452f1149280d01280d572f39a22e97a42c84512d833b2c8452)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70829 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (67, 0x51145851191264922763cae863caeb63cae75116c4511358511af762da826164055119716164023898e160ca625f64f15e198f45c9e645c9ee5e27ab56df205dd0575c75c15b54cc5a83b459013d58048d2d83d22b0d3c578a972d82cf4800cb56df2856eef95559e9555f285476f353f5c152721451763b5063b14f91434e779c4d4ae84cd4cc4cd3dd4be4e64a4d8f43996f42bc064905704805594703a64611434639a045c9c944978843990e42cae842a79e4183a64183a7348d532b1dbb349d99408030280d5c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70830 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (44, 0x79274475949c78930c77bbf174123876127775927774120273f5bb6bca617246ae71bbe74f91444d4ae770832d67915e6fc6b84183a96e08ae6d80d96a76ee6c4f466bca626bca6e6bca606bca6d6a3bec6a3be74f91464d4aeb6953eb6955416953ea68538f49040467917d67ba8454460166be9854460065da8265da864183ac490370)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70831 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 4 6 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x6492507898df)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70832 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70833 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70834 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x135167ad61985dbce94f1fc7f5bcb7edabc7edabf93720792519f9251a2914ae590c80b85db468f64788f647b85dcd685db4785db498f64767ad60785db4a85dc028e715a8e709285de4985dc0385dc058a6e1b7ad60b85dc067ed9937ed9947edaf87edafa8d113b8d113c890eb1890eb38c90828cb13c85dba78bdc028bc3e085dd6885dba885dba98a6bbc7ad61185dbaa7edf247ed9db7edf257ed9dd7edf9d7ad0cc890e9d87d3b68828a687d3b785da5d86e79485da5e824cab86e79285da5f8400a98400aa378402378405834f4a824cc3810c3c810c3d23072823072c808e08101f97013c4b013c510bc1fe7f44767bdb597f43a1012ae9012aef7f44757dd99e7ce22a7f43a07bdb5b7ed9a37dd9a17dd99f7ce22b7bdb5c7ad0d0),
      (96, 0xa0e4779f4d04a9d37ca24f420d8ec20d8ec0a88d7fa706c20bbf6c0bbc48a65abc0135149b0862a54b70a0e55ea0e55d4d4adda54a40a0e479a4457e9f4e679b0864a0e478a4457da24f6d9b08638c90818cb13b8bdb46a33dc5a24f069b08619f4ff78828a59f507a9f4aed9b0865a136d4a0e3f2a0e47a9f4c9b9e847c9703a59d03599883f79c00729703b6808e06101f96013c4e0bc1ff9abd5a012aec9b08609abd5965da2865da299914789883f3970246810ed2810ed9810ed3810eda810ec2810ec396908196907e96908996908696908296907f96908a969087969080969088103ba910245d55534195d3e287d37c87d39587d37d87d396810ecc0d8ec70d8ed90d8ed70c8d860bbf690bbf6b0bbc4785ddbe85dbcc7f5bcc013512),
      (69, 0xbbf68bfd19fa23423bfd1a0becaddbecade8f647abd66489f310abd6657bc6794a0edd8a23424a0eb1cbb1e5cba1d6db963a06a63968bda5da0eddaa2327aa0eb1ea0edd9a0eb1d9f27a3b6e76ab86764a0eddb9f2d95a0eb1fb71342acc5409f2755b6d2c4b6d2be9f2d53013c49abcba2012ae76bc9e1abcba76bc9e5b5cae5a5293ab41a16b41a14b3636da5293c9ace6aa5293b9ab10ea52939b21232b19230b0f0faaf76f1ae7374aac807ad4ff8ad46e2acc549abcbb56bc9d0abcbb6aac809103ba810245c555340a0e55c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70835 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (31, 0xb852bec65a5a9f0f79c65a5bc5bc21c4bc10acc54cb852b7b707789f0f38c34098abcbc0a210db6bca18af49feaf4a00b852a9990904c2bd3cc2bd3aabcbc1c13d94c0933ac09339af53b1af53b3acc54babcbc66bca0faf46f4af46f5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70836 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x65da7f9abd6165da81df030fde822cbfd1a4becae2becae3ba1708bd6621dd6f34ba1b096a63836a6408ba1993cbe9efca766dc86445cf2d9b6bc9e26bc9e76bc9efb21271ca497ddcb69adbefd3da4e0ed994b96bc9d1d8a6c06bc9d2d22ad9d3cfb75554f3d7f5d60d8ebe94f1c3a65abdd6f7124d4ae2d5050d9884c1d483b9cd8c5e65da319abd5b42c9bbc70269810ee6810ee5810ee0810ed4810ebe810ebd969083969084969085d3cfb895d4f495d4f30d8ed485dbcd9371c47f5bcd7edabd9371c39251a4c9b04b7edabed22adb85db4885dc04d1d1267edaf9d00d30cbd4f2ca4fc57ed9dc8400ac378412cf0f7f37840cce0733cd8c5fcc8c08cbd4357ce22d7f43a2ca4ffe7dd9a042cff1c9aa147dd9a2c8543620005cc7026b),
      (41, 0xe83befe7ccafe6126e6bca19af49ffaf4a02e59276e19710af53b5af53b26bca10d8a6c26bca11d22ad8e46cb5e46cb4cf4ca66bca566bca636bca6fe2b04be2b04ae2b04ce2b04ee2b04d6a3bf0b19271e3eecbe2b6a06bca7ae2b6a16bca7ce19b30e1999c6bca7e0d8ebda65abe4d4ae349040b9883f6e08d5f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70837 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70838 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g70839 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 3, 0, 1, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0xf2e55d4d4adef16474f164708a71598a73948c8fe58bdb1fa33e02b6e78ba136d3ecc9819884c2f583589883f8cd8d4a808dbc013c3d0bc1fa9abd5c65d83865d839f40388810ee8810ed0810ed7810ec096907c96907996907d96907a96907bd3cfcdf3bba795d34195d34087d2e287d2e3810ec70d8eda0c8d840bbf5e0bbf5f0bbc2dee561985dbcb9371fc7f5bcee94b70f2e55e9251a0e9293a85db44f16473f0de6bee561585db4585dc008e70f5f0de6dee561785dc017ed9927edaf78d1139ef094b8c8fe68bdb788bdbee8bc3c0ee561b85dba6ed5bf87ed9daed43ca85da5ceccfc9eb54df8400a73783fece0737cd8d4b810c3aea05c3808dbe013c3a013c400bc1f97f44787bdb587ce1fd7f43a3e94beae94b337ce1fee92a45),
      (45, 0xbbf5dbfd1a2e94a40f16472bd66298a7158fdf557bb1dabed5a698bda10fcf711ed5a19fbe42db6e763eb69e6fa995ab6d2c3f94a68013c38abcba1e949d3f8480bb41a15f8480af8480d9ab10fb21230ed5b29f7bde9ad49c6f63bf8e94afbe927b6d3cfccf3bba65553e2f2e55cf16471a9d3770d8ec3a88d7e0bbf600bbc2ea65abf94f207)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1770
