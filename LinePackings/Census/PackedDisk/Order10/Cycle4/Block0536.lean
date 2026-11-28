module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0536

private def images : List Nat := [
  0x2022f548676a1029c0062adcc40a50018ab7319100a4a71905301af121658cc0274cd06256500a2e018a962804940483b5cb33a70008ad4284a940062b5c912270018ab73151908806a0ce1010f549a589dd3818806a04a009d32316989c4a920806c0ce00a0e5124961c04819429b50f6380292a064140a740464cda572c069c1824154c00a507190581a68008af530068104a4b99383a46201a81298e508808a0d20404a231e899c02230ce8a66b03002829c64166c8bc0419d480104a9b20879e6e8b00419d489c58e1a4065964c8bc0419d4863a71010675224e8b00419d48001ec0106752006209d09290d2018a30a2f44880928c27b51040a4a3022c23880740464ae4d008c442a6e6444a920807b4d0231c09aa0612040848885b5e7011c650a7043440628c874e2550a4c3022e22406711029b1519a5d01ac0669606039b351123101483499179440448d053da5025d01ac0669502928043c58e2018a120ef941029c0043bd4c2024a120ed83880940483b5cb010ce64d1058c80548483be0d12250018ab7304a920062b60e0114c11933740c0139922a20b74a06201a812840321522be0c008cc2292e94450920c07a88c54a02201a833848928043c58e50912010f163804719426c1129ac6c838e9200061120e9a989600933386b82002428043c58e3426e1012c22804928464c58e00a08010ef53002219489ba0d2014c119337404803a136196512808941c669402219109b1cb1200a849c461c04129cc922272018e1193382c0412992821e7231c092a0612004619429b9101008a3222c93cc0240485ba4d011c262a06448403208a6c24f10088341ea9340a808806a0ce00046239a882dc464c061ae08101d02217369c0c910c27a9100398430a2a44848928c08b08e819d2008ad429c69c0022b50a7180c9414448dcc01a705090540a50018ad72c02838062ad890184483a4a624041198e9220b700d32311058d4c908807a0d07180c84d4448c40520d0649e51011033952694003388c44163101065126e645847024a818482018650a6e44002312089314f0090471a4a6448c5026e408d02018a309f244006711028b15200184309ea44004130ce8aa69,
  0xc3408e449638026d33c6b2a00f00a0a6190500a0a010ef4b00411a127a1ab0088e342695b440520cf9c4ad50a4c010f14b848530043cdd03024f1216d2c551009f2619051024a3222f2b440920cd8bcab0094433a2c4cc049b8464adb00124c119315b8049c0483b56e01992129317959300a2a7190500993339315959101a6e509051010f336712ac0264cce545250118a30a2f449337406b019a5008d0239ab4ce33628ef009058c98e1a406594023120a9312f01152120ef6c011910c26a90e14268010ef53050920043bd4c1490a010f1639c684c041a58a9a470638ab30002530043c52e04d84309ea440d09a0022bd4c0118e119335c0403214f9b4b1008ce231704ccd09b8041a58a8b002929c64140284c8e6ad270188c1292e9c404928c28bd0d0118a30a7143d2e8486b019a5838065c98241402610d09b92b9b98a3c4024140c118907a24b001512310f38d938bc0419d4874e2c01067522517b00419d4834a0e0106962804940483bdab0124e119315b5c603271511232014c74d1138d93508807a0d02015164d0f38c023408e6c969009cc5121349c04119d0921ab601532391138c02238d09b12b03142201e83400c01a2e5090501046741a892c02238d04ae6d201cc548678a004819426bd1201a041292e648809b94c19e282022c548677a14f00a7061905011c650a6d4414f00a5061905301af121658c802510ce8a5930126c1192b741429b0043a5d0010d074d0d58c806455219de8]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21440 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 4, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21441 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21442 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 1, 1, 0, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21443 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 1, 1, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21444 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 1, 0, 0, 1, 1, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21445 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 1, 0, 0, 1, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21446 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 1, 0, 0, 1, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21447 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 1, 1, 0, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21448 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 1, 1, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21449 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 1, 1, 0, 4, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21450 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 1, 0, 4, 4, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21451 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 1, 0, 4, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21452 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 1, 1, 0, 4, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21453 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 1, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21454 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 0, 1, 1, 0, 4, 4, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21455 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 1, 0, 4, 4, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21456 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 1, 1, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21457 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 1, 1, 0, 4, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21458 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 1, 0, 4, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21459 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 1, 0, 4, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21460 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21461 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21462 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21463 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (12, 0x91390116dec1ed17030bed059398060af80c57c021d6503160e0468b80588a805d65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21464 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21465 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (66, 0x5a81a0b4ebc169d7a5da7acb655396caaa2c90fc57a54caa6010b502716a050524d94a329c13cf4226a0f04d713096dbd126f0824b456340898631fd11a3fe22d71e2f445808d30072b7021d4ae41431c7c86a8f330c1d686202c50050c9786d94714326639baf036ca20dc03d1433201b65206810e8a1932190b8c318e5036ca28a198f168fee2864c05a40a0bc85b16902a2b667850c9a09a9011262aa1cad94471bb081e1c0c414c1e6084391cb86d9460c25741882c82c1f20532cc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21466 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 4 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21467 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (51, 0x59225522eb7a45d8548a2cc9146291c8cb23422f45040a8a08ad1001314935843305e843914c4a4198948431290262520104291208523404748808f08fe13c1f16783933f67ba708f30359d82df1a0a0475153ce4d001c5e4737b6f26f6e1cdb1ee8c63dd1a0444318f98642e51aaec10e56ea1cada8d324707239b33ad0e1c8e147998719733532e46c625208c206217f10f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21468 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21469 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (62, 0x168dfcac91295922829aa62d64ea2ac9d4b2a981eb00610a2b15abe1b028ac645194415b5ea13500b26b7cea779f9354c0925a2118c53e4683688d4a588db600233faaa51387c42c0f32f61d65ca02c4a55111c29de654d4e689a9cc132fd429447051bb8c997eac6802e8c6262190966318a2d32fd5282ddd4fcad69a9ce53539b88ddb51047709c7679391afa6a7364967c69a9cc8471b7081de00e40561c80a039017a65fa94b2ba0968b352823aa4b3e1)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21470 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 2 1 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x5e108cc421518842ab0d0ab6024dcbc211d7c490af08445d252ebc210578421af08425d252cba4a55709362db09f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21471 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (95, 0x1cacfa3cc6107235767daf11da471d0d4546a0dd80359a2d28685a50dbe9c6c10310c1cacf440bfb07235685cb30c91dfa22b9cc457338cc6390d5cd5f371045a5df312913148c9624ce98b49b588ae71115cca22b9bc4573187b3770d5cd2172ed4247a6838477059015f33a940a7f4665bf4f99d41d8fbfc01f2a7f3212fc762df4e743e67517bccc64d9a65ef30abd557a7961f0e86a2ce2e20b969e672d70cf021b5de814bb26c74056feea3e11d0d43b969e472d3cae7a30dcb5c2b88d9c703be4d59c9dbd20a37621619071e318d14642dc36ec7a6cbf82d6b8cc5a44eb567291691702d22e53914bb4e9681265de1cad0040cce87235b0e46a8d099399f6b933ed71665bf6cbb49192cb331f3d8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21472 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 2, 0, 4, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21473 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 1, 0, 0, 2, 0, 4, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x51b35b2a660946ccb0c5ff41a008a317fc46424a8c849718c008997fd69571ea6a74411c4932888d039000871ff70e3ff81c801d32ffa526c9ba3dce144a37a4b20d24b3e7a1e7bf4021628042cd0085a9f24e93e49ca7c939cf07c89e0f933c1f1dd0ed9ba1db49ab22e286646672b44eaa6b38b64f2f7e16755e41c4f7a9c1a06ef402dde8053bd00c9ab2302866726e680202b814121f0e876add0ed64d5919143337338aaa617274c2e4c97bc9b2cb06036cc00a193c51ddd81b65f654cbe8a199a1906e4320dd836cc08d0190143276321658642cd0c602c0db2fc2866c050cd70a19990e55c423894a511298722850e44ec1c89f83914706d97f143330ccba4a4f62a332de265da652591fa45a20c832fa),
      (61, 0x562b3cabceccea6bb904e794c2c17abcecae877a0e2dea4eaa889d57e0714005de806bb26c44056fcea3d31d0ef135ae34985ccd30b10a61623552ae76ace58dbb215bb0098c836e18c08a32160db7643365fc56b5c6a1cab1a5100d8722360e445ad097f599744512d73665ba8cbb496a569131f3dd18bf52317e9862fdb266024a65a3d509a1e9968fd3ac6b74330ee86621d0cc0cceafa99c5574cb4669968e4bde4e985154997fcd353a3a6a740)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21474 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 4, 1, 0, 1, 0, 0, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x74330ce86602f94c3d768cebd2ad29aa5c5354b912592c18c010340108630058c8496bcdc6423855839001871ff90e3fe722d00a8042550084bbb11ff762402e83603a1db238b696716d8e75536ceabc9b91f2cef51d9dea3ba0239e4047775f116dd0ed8ba1d9c985c9b30b93eb4f523a1db8985ca362151ee0064ba1db7743b72e87682de17a9c5db7985ca16d0dbad6f70cc2c1cb5a3e768a5eed14be1b604c1906ea318130680c68c604f190b3367bb7839576872ae534c8521c8a283913d872269b2e7a5620aadde809bbd014b0d6b080ae12be6a23a1daa743b3530b92ebb465d691d204530849bb4492c970c837418c0603406306301a0c85980dddc01cabb0873ad88e15f0e45121c89ea2d0c948b440),
      (8, 0xac568282745a6160b0c5fb918bf897ca632f94c6dfa6c5)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21475 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 1, 0, 0, 2, 0, 4, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21476 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 1, 0, 1, 0, 0, 2, 0, 4, 4, 1] 8 255 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0x98588a1ca055354bc071ffed059292557f73f35967e6b3cfcd6a1c8a0999748b32de3743b6130b94e6160fba1db6cedc919db064af4a8872ae09455a61c8a033765349561288ae7d1996061aba23e6e248b4b92ef51e5011db3e6e2238bb92716ee222b9ec3df2286ae86f9b88e2d2dc3bd015405700f9b88732ba9925903ccae9f969c17289214456f0c232030d5bd308c806118fe77a8f18463ff08c7ee118fc88addf8464161ab79e11904c9a4b391135b2271de3c023c61258f99e1df33c5c09fc9665ba78a9dd1d8fbe4c2c447ccf0af99e19f33c540a0f9665ba4f584cdd935f4c2c417ccf09899e850cdd7611929c23250866561996f0e1d91ac2324f30b07b08c9361192ec2325a866eb705317604426),
      (21, 0x72ac4d251c81c88c999743d4adc9743bcd30b99e616243a1deacedcbd9db0cdd0ef3ceaa8b9d57e21cab0e51417872230665d0da3a221d0ef0cc2e65)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21477 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 1, 0, 0, 2, 0, 4, 4, 1] 6 14 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (21, 0x7222aa25ade1c88a2896b6872274d5cae6321608642c08c85957ccf13aca259f33c46b2873c23255ab95c0641b68c836c1906e3a9cae35395be9f152)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21478 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 2, 0, 4, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21479 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 0, 2, 1, 0, 0, 2, 0, 4, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0536
