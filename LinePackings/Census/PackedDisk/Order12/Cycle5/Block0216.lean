module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0216

private def images : List Nat := [
  0x1225020154bbced9ac69ad9a0341e5100d02214d7d2761008a3220f6d6769a471ad960339a5819d200897a292c41a1200897a316e80916018959b1ea9a471bd560339a5019d0008959292c02471acd60339a502c69acda0341e500910018959b1ea300502398b4cef4100c82298f8d2766100e55a833c64810088341cd5d6760100c552433be08000462398b4ce34100903398b4cef41225020155bbced10112229878daae008ce512898ddb220196129077cab0038c2612d14cd750388281acd5d53314248301d6aacad1490a30215bb4af859c091aad2ac6910154322056de6e41a5400891b316e848c0b3aa91acad80a5601889ab1ea0088e41a4b6de3401a120088fa292c2280eb32833c64890a9001889bb1ea50054231c74cef010112341c55d6cc000d0239834ce8a00894331c95cef0010ce129138d9b44d4735dda0341e59dc714d560339a5010cc129117d2f204ce98d1e0129a5acce98d9e0129a512900a32f33c4af011c262ad13cd35201ca30a176d5332018a309d7acd31019c440a176d5730090a30213ab4af00184309d55cd312014e119176ca349d4714dd60339a500142201934c4ef100c442a517ddb500888341cd5d676008864424b6ddf401882a3aed5cd310104e532893c6f22018271ad55cd31509882020fbd4f350ac8201cdaccf12018e40a8bbc4f30104c33a095d6f210106512517ddb52018650a977c5330100a732671a6b00008271a8d5cd313009050acd7cd35100ca712d14cdb5008c4822cf6d5730090471ad15cdb5000c26128f4c57312140a4aed2bcf171010532c33ce880184483ac95d5b2008c442a517ddb501882742cd5d53320154309cdbcd31040c093aa91acad0008a30a0f6d5332300e55a833c6482300a75a671a6b00100e532833c6482018e1190bbca343004443a135d5b70184c4120fbd5730100a309cdacd310288c40a55bbcf1118082298f8d2760184c412517dd75118102214d7d2763004e4424b2b6f450082652cf3c533008c4732d14cd75100ca822af2b6765101630a0f6d5330008262a8f3c533100c8742ad2ae760104642a517ddb500004309cd5cd310188263ad55cd31301c2612d14cd7500886522136d5f70104c42a513beb60104a33a134d5b72014c40a55bbcf10104a331d14ceb601142a32f34c4ef3008e50a976c5333004e512934c5b701182a2aef3c533008c4722d56cd711008861a935c5f70008261a935c52f0114263ad54ccf112980a22ef2c4f30184443a135d5b72018a30a0fbd533019c440a516dd7520142a32f34c4ef20182a2aef3c533008c4a32ef4c5730104a71ad14cdb50000040a0b2b4ef,
  0x1056339898d24a01056441477ca8c0024040a0b2b4ef3225010154bbcad50a8c010d3bc1e883a4620196aa46b2020e53053b2286201d653051a2246201cc55851a2246201965504f92206a5d4040a4d2bcf15b469bd5e034a252281063ac33ce8801046742cb4d66c2280e65a833c648302121214fbd18410112341cbad9840089633a0b6d64850a54010d1b39a8010d0759834ce8aa5942201934c4ef854c0b3a691acad010ce65a834c64a01152120d7aba2c6ac69bd5e034a250119611913ac1ea7009585ccb6c9028008e95ccb6d10205a84309935c52fa100c959433be080100e651433c64801152309d7ac52c0118e11915bca2aaac69bcda0341e5008ce231538da88008d6231517d24800914229919d9c65100ca5a433be08008ce512938dda8b100c552433be084ac73bd5a0341e54ac73ad9a0341e51228a010d3bb9b0011d63404d9228a12a8c010d3bc1e81314801897ac26e15608301d69acad81ace01053a29a82380ab32671a6b02400a732a71a6f203046241cb4d6760188c129117d2f233ad0008959292c20156732034d6463424800897ab16e75606201969a46b20154659c34ce06a594040a4d2bcf100954231c99da06b3a753400d40944040c440a4f6dd75b01d3231478d102058c26128f4c5730508271acd5cd31855c091aed2ac69a5a2f434523008a70215231479d9020088e3424b6de8840a12010d7a316e2018a120d7ac26e20152120d7aba2c40a4a010d7ab9b040a54010d1b316e40a8a010d3bb9b020154120cdbc26e342ce10112ab4ab0115611913ab9b012a88018979ba2c0114c11915bc1f2100c8558919b2ae008cc229117d2f2008d62290f6cab0142c8301d49acad6100ea59433c6481224a010d7ab9b050916010d3ab9b05090c010d5bc1f2032c4309d55cd311224a30216ab4af9c4e9bd1e0129a59c4e9bd5e0129a550096120cf6cab083ac6201949a46b0184483a495ddb471010659433ce88024719d160339a50090a010d3ab9b002a82201934c4ef33a1200897a292c1221601893a31ea1225001895b31ea75a06201949a46b008ce231498d2f234a0e10114bb4ab028901190d7d2761291201897aba2c800d2758834b28a55a82201934c4ef15a08301d49acad14248010d7ab16e50acc010c9ac1f271a1601053a29a850a96010c99b9b0b0154120c56c26e0408a30a4f6dd35b2a7143c543008cbc24b72487ab0402380a65a671a6b0532c2201d54ccf1801d6348456a28a0088e3410b6caf403a06201949a46bb514040a4d2bcf12014c11915bc1f22280ca5a433be0871ad0008959292c40a5001895b31ea12a88201969c4ef,
  0x12c262a8f3c533bb46f5d52024267001c2229913cd35b2814231c34ce06bac6d4d66023a2702814231c34ce06b3814340456a24a83816348456a28a03814340456a24a]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8640 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8641 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8642 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8643 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8644 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (1, 0xf889)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8645 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8646 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (3, 0xa16f4032d0a018ac3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8647 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8648 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8649 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8650 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (27, 0x5d17c8253b5e129dbc0a0cc685b17d42b23fe14199909e01404a3574233318119998080cc603f18141c8bea0d998d0608ff82c4800140aa40940280306ae823c90c0c3b5e07c5f2030ede0151814083330039999)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8651 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8652 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8653 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8654 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 30 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (22, 0x4f24d026061b12804807f2f9c491a7c20bc010fe59808f4e3844151e218df9105e0187f2d383d12241d538d0e27a286e08d437075a1a0de50c8b4384a354032158a180001)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8655 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8656 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (64, 0x1f5cd190d17ac25390a129ca81e09048bd4f84253b3c129da421327785b17d87824724146bd15a6bc1018a4c7ebfcc3e914a09468404a3560569b0e3de4ee1e3ade8ef1c9c778e562d8406080cb18e3a6006fd22a0d99891b09a58d64c1c75078e3483611c81b584065bc71a7d437e40206ccc78d863846b247034855919e0128cf00b80c1abc325d62047922818cab46395e4306403030ed8018cb0c0c3b7a05472802a3030ad36dc5e96982e17a316c2038b00cd8569b882acd931566e18a40f28519b8e064f2f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8657 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 15 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x1065b007332e04197501cccd918efa48a333a44999e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8658 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (41, 0x2f53e0094d9c84a6cf884c88416c5f41e09271051af8acb9fc128c592ab7e9150da64a69c243bc6fe080cb70e34f8c6fc8020d998e1b0c700d648dca509fe33c02c2685881342c80a3d9e44e3d3128390593f00ac9c61cc4d16f31832561345c30988bb64b841125004092738d890746004197401cccd0f7331c8e005e470026)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8659 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8660 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (34, 0xd618ba6ad001306a2b1a53fbcb89c0669539e343afb96ba7b8cf9f906654e22d6a781936fc0cb1fd06254313261e11837ac4c4a9805ad4bf31aaeb16b53b4c4a9dc5f304030f65997cc108c1a7a85f2a102f6a1d976099cb89c5e5b3a322d6a699643d48b009bc578785)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8661 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 126 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (46, 0x1062caa8315fb414fc420c5985062c3284966e418af420a7e15025cfa7b2e6f4028579fc2f1ce392a67b2e733f33bc1c73ed8fb18287d8a7538e5581ecb9c4f65ce87c53f83d97391ea992cee668a7aaacb3d55651eaab30f3d0e27828623b99a39da07d0ed03ea76818a3a81579d40948e809927302553934919c071f4e34e22701ca23793f99b803ecda093c6c0b0c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8662 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8663 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (63, 0x276f0953b78529c0db931aae898d57552cb6f6965bf24d87f5a6bac5d329f969429374a149c260f0953078529841f84be251a55515d2abd609643c44a25f4a512cc92abd5e942a4449c6dca4a3524d61a928fcbe947e5991837abcb89aee6355d448edc623ea91120d62e67cfcb332a7223ea4dd1f52708e3e94446ae89936ded11abaa64dbf232c7f5983515d1a894664c3c4306f5818d5748c6aba06355d331aaeba23574918f0448b7822446ae9a23575d159aee895b8c446aea21f53910d0a0685be94)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8664 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 62 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (92, 0x5dc42daee2171770d90b90a235d07a02e23d69721284831495418a1dae2b5b16f12bab6afc25aa6dea16f88d3b7eaeac2d023d93e72d0ee8d6877429dbf584d86f5a6c37b13b7844b3862631aae6297b34d6314d4ac2d075929efac62aad2cb786a5ef434a2603ab06b752896deac2cfb4d72abac37e3d5e1a8a942a80560d6a2b829995b1b6e658e2b56168baaf4168f66262aacf4d3f860b2ab3c14f6626caacf415567b62ab3d54c6ab96a9dddf3d9899aaac9e5556844a9c49b5375891936de8f6626ea8094e53e9c929bb740cb1fdc64dbf1306f351930f0cc6ab9a6355ca52f66a291786cf66268a3eb153d9b8ea8b72d112b816895bf93d9b8f284e65512b760895b813d989aa8008e13f07a69f82e044a1f4a250f30f66e389e025c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8665 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8666 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (52, 0x4ed569276ab59973f16bf56105fab0532b787193d9dc9b314363e73eb23ac6d8f9d2e9429124a1489b1af6dd8bc97660d3d8306a2c1837ad0b89e46bf5608627b662f5433986ebec67cfc7332a703092031838b62c0467e5eab0d1936ddd7aac2c64dbed32c7ef18351691a894064c3bf306f5aafd58397eac24bf560c5fab04af558317cee0ebe77085eab072f55825159b0a895b875eab02af36b690d0a0085be95)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8667 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (58, 0x13b78609dbc344e07022fd58457eac16965baa4b2e0326c421d91d63cc8eb1c4a149da50a4f1307876983c414ee0fe2591341a4e78ac9f3cd4b21f22512fb128966ac8e5604a1523b4636fd251a9c60d3d9306a2c9713b51a0e1fa60d3d74836ea19f3f28cca9c2cfcd0760e2d930119fcc9ba4064db79326efd1936fbccb1fc660d45b46a2509930f057eac1ebf56135fab06b3b760918f0468c782546aef1a31e091159afa895b8966b92db31c7ed0d0a0485be96)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8668 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8669 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 4 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (4, 0x6ad4b9b53349d8d7a68d3e7d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8670 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (96, 0x5607743881cdd579f9a928d4b6bada21ec41f0fca5c4906473306f35afd5855aeb68a7b10796bad2e19f3f24cca9bed75c00326dbc1ec41f55012967e52e353787a9963f98c9b7dc60de6d3261e02fd585d7eac36d75c016badd31ec41e9acb324895bf850889cb596bddacb3b47b107b3a01ff2250f29c2014e9db5046d053c32e915d3b6a0a9daacf700fb0afd5861aeb780da0a1e6d054c3794cd9bf5a14c9ecec64f7a42512d59b413aade53356472adb74de09b84f30db99f76d0589b5d6c74f61fc07e52d4537879b6543bd7eac28d75b1e3d87eeb5d683ccf9f866654de6badf635d6dd8f61fc2d8093b3f296aa9bc3d0cb1fc264dbec306f361930ef97eac2cbf561a6badf6b5d6ddcf61fbcd6598b44adf59c03409acb5d2d659c33d87ef9d00ff112877a6e007b),
      (40, 0x6d04952af2615d0295ada08e273b07d3682bb13b7ebcac0ed065ddd3a76fd7d3b785ae68d845fab0cb5d6f2d581d8eac0ed76f29a0b7e3b692cb79ca5f1fc4a25b82b03b01bca680c8e55e6ea8d0250a4e9307874983c404ee0fca5911e1cbb6b0e4e1fd4b21d1a512fa9289666e4e1fe4a1522ab030e9a31b7ce305c3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8671 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8672 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (59, 0x170f705db8af6edc5672e191b970f731f7a63efbd3016ba1ef3f1c245d5a3e2d744ce6ba1efbd1ce4de8e7048316b97df3d23c4f6b9f5e4f2f473857898f3a76fd693b7eb69dbc2b6ba23ab5d0e81f2c454f8599e789eacbdd68a1ec93c2f64a184a149cbd6f650b87c00f473727568f7970ca84b87c28f4738c7a39bcb5d0ef9e1bcd8ead1f079a25035d0efde1bd6af0d45a418b7bbc9be91e27a56f0d7d8779ea3bba9c0ddb8a8cec53b075a561bac9d7dd5a694e945d6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8673 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8674 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8675 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8676 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 4 14 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (7, 0x3fc4ce5fd2676ff07697ec004bf60021fd0ed6fd8007)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8677 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8678 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 5 31 w = true :=
  ⟨unpackIndexed images 60 5 15 25 [
      (21, 0x4d0b182685899342c7e114e0908caa8845381c16fa56114e0502c73f25003e12801ec9400fd07f37153efcd41a116a0b7bd104c3bd81c19c40b1cfa03a173008371)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g8679 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 1, 0] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0216
