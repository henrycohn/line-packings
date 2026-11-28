module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1876

private def images : List Nat := [
  0x75ab03100d9204a1200454ed0732a73580492e8c741230088c748d54de0b0088e820d55de4da454293ee0321a5aae06936e0121e501048b45526d1e701050bbaa69356964e2a11016a20ce100cd7d91459633100cf8a9166967501191b09533be8801194518568bd12100938d90aa9ded20195808ce5de4820190908ce5de882018e808d55de486126a055d6408d0010507558695d69a21b1b004f3cd441010a240d4b31d3201903284ebc9142018e32856ac112800954dd6e99c6d64eca1100fa20d0646ca11014920ce6100eaa66685d63050ce22050bb15354ed41100f6a0d092ef43100f8a04c54692110176a0ce82eb2310177a04c75933600878d14260a77700954ae06756f03100d9204a75533600878d942349b44004f8d94464eae310178204a6100aa4ec243e27300517de88995ab71010ba6a693563008d572890ba59324d8e0595581848254107258695d63b02a9991cb19e2c2380ab4d8245227018566408aa4dc95004f8d6c8696670285283086a5dc90309232850bd10f856f23100d7a04a74eb0310176a04a81af5708099b08a341c405e4c509145327613891a2006008d2229944c1d79a8f570989bc08000890920ce5de8d231d58080bbc8c810113511913d6ce83af23100da204a9b131b00877d14263933b00878d142ab933600878d94274135600879d9421010da40cf2ae5700895820ce5de4d942f43100d7a04a819779004d7d10471ab6608138a888419b79004f8d144919b74004f8d144919b44004f8d944409f7900cd5d604231d00595591848509f3b00914d58650a35600934ddc610111a114f3cecc732b0310179204a3024fa284d2c51600895748cc4de0b81af3708154b08a23010726a695d6323012825c6a5d6323010aa5c695d63201d3609553c6c820191b09533be8883ab2310176a04a0104ab4d887d2272598e0515381848802adb88cb2be48802ed908cb2be88809b5b00cb4cdc4909b7800cb4d5c440a96518119b08e20196518517d1122300eaa66685d63201cc518538d91440a54518178b08e20194518567c9102300aa46c2449e72380a64ec24522701a0e220559b15691a978080b4b88ca0916518119b08e341c092ee41228d0118a159d4920d010094540ccb490f2398a05616408d2232ca04dd4408d001a0e220569b15410094438cab4a0d71190059559184881a55708174b08ab1a13708154b08a01a0415e4e6291401202655c642ad30184485e4a63aa9b21f3500513d584800963284eac90d009443510c7425710092830c8a59cb3005283088a59cb100d243090bd14f100c853892a599171010aa58695d63010107258695563,
  0xb3131a00877c9420118a15a147a0d2b18117ae88995a312a92410176c0cea4d82546e0321e5011d0328576c91410092540d4bbd0dad9c682e60121a510092438d4bb60b10093b21553c5ed121b7800cbacdc4011d7808d55b648acdc682ee0121a5610169a6aa7c4e310091b51133bdab011d5808cb6de4810091b21533be8d1008fb49113b68b01196518517d11201195708d35de08011c692e02452ed10094938c8b360b01186855c244aeb9aad41100f6a0d08aa92110176a0ce1100e64eb0bad2774a06a2ee0121a5ac1c692ee0121a52326a055d6408d00118e32855bc112abaf03100d9204aacd31600877d942ac2f23100d7a04a9bab0310176a04a1100c546ceaa66764d31b00877d14202855640933ddc92080854d947da277008615992a21519918a055d6408d09a982a46e0321e55ca06a36e0121e502854240d2b31c91100c5450eb52676008615e909214f03094140d69290f0389632853ac10d3080a43e4cb52253004485e4a63aa9b41c692ea0121a50185072892ad989acd82546c0321e511017acdd06ad2730816a350a9c5e53005453892bc58911017ac58e5a667008cd9590b2be91100d5728974cd9183935600879d94220057a40cf6ae49011d3b09893c68a9d98254680321e510097748d54ae0d10097820d55b64f121b5800cb9d9c403aa9991833c6ca03933600878d1420080d7cd1459627121f7900cd5d60400911a114f3cecc04d8254680321e5308149350a8dde5038934d57689c6d110159c58ebad27ada6a1100f6a0d070086856e2449ab451b1b004f3cd4410092a590682daf55a741100f6a0d0011c23560c5225755232110176a0ce85572310177a04c100909510675d6d610168a66aa3ce37100c9a6aab44e39deb03100d7a04a03889ab2cb19e718da6e310156a04a11815bb60e9a565110159bd4cba62780088b48c253e8d149b7800cb4d5c413275700895de06046c9991871aeae12a35600934ddc601195808ce5de48008d653888a4593100cab49046468f12ad44100f6c8d012296518119b08e12ad2410146c0ce342f3708154b08a100909590672e8d011903284ebc914011ca15a0ca20d2521f3b00513d5842326e059558184801a4e22050ab156011c61599092154008138b50aa9de585eb23100d7a04a75a70310156a04a11015b3d4c4ce277008682ea244aed60082a46c642a4f0389032855bc90d23990059559184860086b468243a6b3081282dc8a5da530810aadc895da56008674ec2442ab118109350eb5565308089360ab51e50488e32854b410d2299670813ac0c8419f7500519d184419f4500519d9840184a64093ad9c9,
  0x101559bd0cb9e2553048a46c0349e572676600878d14243e75500513dd84201d69a5868556320154b4582449e764eea1100fa20d010113a914f89eec64d35700835de06656ca110117a0d2a284893ee0341a54467660947ab8806100ebcea23416992050ab6e033965008cea919285d2a64e8a110177a0d06468a11017920cebc97571a034b080a2236609479b8805584893e80341a50088ea9a0a626f24b977912036d0c0b3ab0310136a04a50ad5600919a5c6a32ce310138204a54448a3ec0349a52440cb2a8233a69732d0310159204a2440aa32c61224f05cd283082451cb80af5700cb4cd840104aa398644ad10118a15a0ea20d2a3db7909055c0c001a0e22052ab1560088c748c855a150004a64086451d39d9c682ea0121a51101574d90bad2775a0692ea0121a56009032856ac90f110156454eba66773133b00878d142008cd45a8b2be5120814445526d9e71181593d105dda56009032855bc90f3081653d0c9d2259d182546e0321e5308164364a8d1e5118158364e4dd6511813836ee4d565008d043095bc94f01856728909d189008d043096ac94f009062595283995859c692ea0121a5]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75040 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x5192f026cf9e125e1d08a73f0453a60076272046cda00b6eb8613d2c1e52d80ed60f0bbc1285bdc4016b5be00051d04ef3080b6ea02af0f407f0f900b6ed01bc7e80720fe02dc030161f0805b760000a3c1464bb09b3e80497870229cfa114e9701d8a1811b3b802d636104d270794b983b58241dac0a0ed60e06bb84031db3016b5b4000500047c1202bc96c13bbc602dbaa047c1281fc3f402d63c06f1fb0286a7011cf3402cac0039087016e0300b0f9002d638000502)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75041 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75042 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (14, 0x4182a81f375e1060cf87582383ea30a1e63570eb04f072f494364eca1cbda90ced7786d2b1835958c19dafe)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75043 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x15ba360a9b5708ef0cc46f88522fa360d35e0056e8cc44f7fd21fc098add1a054dab643f81118fb7c10b553885bf0642df8520a80f905424c82a03c34d79b202f391017afc7ebf143e62861faff08f989a05d698c3f5f871f31418f513fc58ddde2fe2211637788add31c5d6c8e2c6e2a15ba588b1b8b056e9663ced6215ba570add2bc54dc263be2841c87e98ea3f1c721fb038d23c1c69130e348ec6fb5d03571aa1b6df48d5c69454d43c36dbe11ab8d48d5c2e469aefe2b73dc19faff0cbdce056e7bc2a6a1d197b9b8c7da44618e1630d017186809067b2705fc43c19ec9e15ba230bad9045aa5142b74231635f18add09454d6cc29604714b02d8a143fc4fbd8026ee7a12e40e0936c1449b60623e0a211f04c88f8284447b4c223d99111ed2885068042832421419e),
      (9, 0x4a5be7252df21296f9469af6e2b746a24bc3c91de13490f0fa2c6d73)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75044 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (44, 0x2f2f439797b8c54dc922a6a222efc1b0a9b06454d6e02a6b682b36de1734fbcb6bfb6566f142b37579338460b5bbf059c6032c75ca163ae7497a6d2566ead2c76319550a74aeea685665f22aa1531534328a6d9e6526f5b2937d694db3d0a4deb22a753d28798914798eca1e6384ff52b26fa6393fd43c9ce8f24df4cd266a509337c10978ce04bcfac)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75045 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (32, 0x32b1741911e94c891a86448ca2b2f491597c04acada656590633fab5937d2bccfead44e746f26fa5d189c5a8cfeadc6063382ffaa2999c8f4c89efc644fa832b2629911e44c891846377b426fa5998dded49ce8ea4df4bd3138b5987d5d4c0c6725ff54c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75046 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0x776db32d6f219d99494ebef7274f86839b2c99c9ae74e2eef470eb6637fa129bbaf8cdacd0c6d66823637c89afdd90d5eda469f39e3474009a7b8bcd3e2d668e339)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75047 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (83, 0x1958b9ccac9905b514a333920999c8f8cac9885e586d3cb8da9534334a4deaa7ad3604271790d35e4507edc682f7ff40fc03203df5c618e4430d03420287610143ac7cc0703e60371f301a8d35e4889f00c7df84c3efc32203df60ff8dd67fd005216a9b10b7da494b6344a5b181a6bde9f7e194fcefca7df84d3f3bdd1f7e198f7dae634d786227c0110fe08487f04031f6ff216a9990b7d98829476414a3a1a6bcf9015f907eb4fa3e61f01fad3b8f987b8f9720c3a8fd21d47e88e348b871a45a7ad2533d692a0db6f706ae3447bed533d69291e5c640f5a4a27971913cb8c90c31c2861a02278b65112e4100936b3047c11023e087111ea9088f5444282d4214168)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75048 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75049 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x2ab4e1152eafca8c5ac53df552986a0d4af07ca4417851f854a8b932143809aa0eb684fe1b6278f95d3ae39a9cf7544c7778a6d8efd34ed9a999dcf4c7780a5dc3c12df03a95e66149f8d7251754527f01092057748ea4ba477be1218cd290cfa42db01a239d5351eec68874f9b45eb0b89720291220f48e755742ae00a1579251bc6da89107f440704a33b7610d78a4855c0345eb0b22916c5121fbc874fc742adf6a1577e9148b64890fe34406dfa1d3f290d7882855bef)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75050 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (30, 0x16feaa4b662e85ab90c2d17bd959a1eaa0eb704a3bcba63b8b167eec4b2c0b94c771b2c5c5b160ea98af633d577aa7ab343fd57c0b6abe09a5668c1aaf827557c136acd18555f04f2af81c159a26eabe07355f038ab66a8d59a272abe074)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75051 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (50, 0x7eadb2b7f551667915b2db72596db96cb6dca6521318fd5d347eae88ca4278652126a9f0f554f87a2a7c3cf64e0e1b27071990719cc838d8641c6b31ef9c58c87a2c64393623bebb15801d88efb2c0edbc5d7b89b06ea418371b0c0edcb61baa8b03b66985e5f4c1b8d76076d99cd43d57eedc6a3f24b5dbc032f940d17a086ebc857d50e042aedc36d48811cbad0eb5cc299ae106e5708386b841b5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75052 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 7, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (90, 0x1c09b5ce8717573b1a53a1c5b56fea88e4546e722f65b8136bdc09b5ae870ac74385339d8b8dcec59ce66f887337c4b9584c9cac4deabf03a722f6038d9a0557e0a8e2e8157171abb3951719cbd6cce545d672f5bb871ce5c09c54dfd4af6fef8837b19e9bd9f6add35256e9a95374d491ba6a52dc4c3b6e261d16d7128b6b8925b5c446c27adb4fbb0db7efe0daf7cc6cfac03613d69a7dd84d7f0ec6bf870359d59d17a19ed5f6d042a267351da59a0e704d3f5506839c9a150f7d9a55d4cd2af06933acb478be10a899ed1e2f7669e26341cebd9a78a48543e1436100a2f43399ca7b0cfc4a0672a2c33951699cbd68ce5eb542a1dfb34ab499a55acce53d76729ecb3f12859ca8b2cd3c30672a2db34f0d10a8782cd41fc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75053 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75054 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (85, 0x95e65f49f747c05dd0127ea9b005469802f62c0151aa00bd8cdc4ec32daf2e861de3df5dd5efbf08a7d77533713378b6b9d6f2f0107d7756bcbbffdf5dd4aff479c202b739015b0db89b4adc4d642daebebf9c221faf0ce185b914eb8f7273dcbdf5de28fbf0877df844041674df8c748fbf0897d777d0518b81f2cd6af7255a7c29a9be14d51ee4aaeed6c037b3948bc503bddacb56eca5362d6f2a3b32351e5e51af2f2912dae703cbca11ea76ac5ade317a6c832b39618b6b9ccace6345672d596b78bd59cb98ace5935672d33cd4da5dad802f2effe789c993b59699d94a385ade307664613c3b1d9decb0cee1e0a76b31a3b29494b5bc18ecc8ca5672f3badd601d47480e96f0e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75055 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 9 110 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (49, 0xb7f53c857709c4d4d9a26a6cf126d608936b1445843222c21a4147e71fabab2a5d5fe15dc9308f1ac88772043cd8f21e6c8f0f363a879b22c1d0c8e1caaf70e557e62b0b0b15858e0e86e306c31283618a437075a0e863b0cf6c185f96ec2bd4f612e62507436c83614dc1b0a760b83a307430c84785dc23c2f185e17ec2f0c083a1b241b0a5a0d852f05c1ce818fcd4123826063f17028e04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75056 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 3, 0, 3, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75057 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75058 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75059 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75060 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75061 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x11872458bbbdb459758e2b2297148551)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75062 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75063 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75064 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75065 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75066 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75067 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x119e7d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75068 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x11a1e62)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75069 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0x11b73ce)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75070 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (5, 0x11dd3d98ff78d47861523ba79f1ccbe9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75071 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (10, 0x24ee15925e3bf936b54497a37e4bd17124c28a91fc0ec8b4d5243edb920c5ea)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75072 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75073 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (18, 0x250c8152f75109771d24b7854250c5bf2de1b996f0dc4a192ca5836792864b395d66a4a1930a50c9872a344a94b8444a18b8250c9732864bc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75074 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75075 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0xcce153327242333925cc7dede61e49730f0a9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75076 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 3, 0, 3, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75077 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 3, 0, 3, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (6, 0x270efe137f1e89b2b434d7e0f668c5f133cbec)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75078 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 3, 0, 3, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g75079 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 3, 2, 0, 3, 0, 3, 0, 4, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1876
