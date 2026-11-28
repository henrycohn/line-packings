module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0708

private def images : List Nat := [
  0x1340a15010ef532a02424812d867008e11a7453229012461468a439a4040489d58a79c4881015938cc5808a9d4c27b51034275680457a142442b2301ea2300454aa613da88008a954c26c10e4080454a913bda0232931192b7420810093ab14f3808aa44464cd8e0114fa205361a0243eb32017033004652681456670910acc805b8cc01152a2051619d501152309ed442a022a461360874c04654464add0328801524e441a6510028d1c8936001224c23a8a3c404550464cd8e341020564c229e09b8c25d488834557180b9a08c88a8e30173411911518604648229e2618048d10a93c4c200d2a39714828c22a7143ce33204024a8c545f301154309ed4428022a223266c74404550c26c90e138c024e8a645262004862a12a3c08119d2832ab288803324a752295008c988c9aba10a49027a8c023044019ca642934d004548c26c10ea89109180f5119333a911012c2281451191999c91d004548c27b510310024514e849a6408048498aa3c0811a126d565788803394cacd3169a15988097114d122543022a238403328a24e297d50201212629e799a15680457a1548b0804cc4672e5461009888ce5c8d06d4404b88a018486c24f2aea23008e942a95b5d548d70915a6048cf6d4404c08a8d1c4026623356023291129277ca06955a0115e85466e20135119ab11006621559c5e23008ca3a514ac440198854e91788c02320ea4d2b3004aa308f8a66600952612af4c50254a86045847180264dc48a5750008a9184d821d0336b31012e22aae300938a9891b804550c28c90d100cca2091929f533a711012c22844019ca6553389802451847c5534cd8404686129e2019d151269650c01224c255ea888c02320e9a6ab819d59880961142019d3512a96460e300959a9891c669201f43094d3004a9b8914b2a254ab1010e963a3461009988ce58048848c07a88c019d3888096114001152309ed440460114e65233488803310a9c68f100cca20917aa42019944127153e08100959314f3980244184ac94f100cea28909b12c20048a2a1279d8022a86145e894048950c07a88c11804621d19d5719b0804d44672e0810092a314f3810201212629e71008a938d0a31223008aa32127a4c01224c23e8a8c68a201f23090d12255780878a982200cc42a3493c403328823e4a8004674c885d60d6008aa184f92214928807c0c2434460114e64a914824a201f03090d]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28320 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28321 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28322 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28323 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28324 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (94, 0x62c26543958521ca122319621357b513355062c0a4f83f1463ecb463a034b2ac6062c031c602e463d2e4c39794b2acd223189493f1b1c6598435c6a213e8b435c69463ecc2139e3435c84213e8a435c83463d31443d75435c8b213604435c89435c8a2a2ad11a2d2a1a2d292a2ad32a2ad21a2d2b2a2adc4155270f15403f83f63d64db2e0ef83a58203a581d3a581f3903ae3603843402973316491802733012462e0b0a2c10452a2f18292818265932252f1722318e2231832136031f59681c5b111a300f0310ff1802c1170cd4150ad4132c10062c14112e12112e11112e1b112e19112e1a112e180f153d0c0f820a0a68090eb105278c05279205279605278b062c1e05279005279405279105279505278a0310fd010280)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28325 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (96, 0x6398c4b349422411d7069f56e166e2e0af42e0931691c803401b86d1a4111224911224711224811224611226f06223311226e11226d0f153c6a15810a0a590a08e506292211220c691c7e5e018f67550906221f63824a5c492d2123b065544a06221c1c602c5c49234c37ce65544d3d64b76382475c492c3a5e3f3a5e3e1c602d3a64ee06220606208f4155340f153b618e033d64da2e099e3a58224c57e73a582139020f3401e32e092c3401b6112d9f062223112d9e112d9d0f153a0a08e206220c5e018e43649821249a4364975c492f2123a9445b522124991c60345c4924443b47445b565b58bb5b58ba5c492e5b58b15b58b05b58af5b58ae58489758487d2c0c543901fa112da6212498112da5112da40f1537560c1e112922390206),
      (86, 0x629d20639f4874aec22416a934a6e903e7b0629d60639f30629bd8e51070639e7874aeb4b351c2241631c66706942958a1f691129c61129c5584a1f8e51188d5293435e0d8d5039435e0c845a2e8a20211129d61129d51a2d2c2a2add1a2d28882aee874ade874add845a35845a3b1a301022416d22416629257882598e252f150629d91129cd1129d91129dd1129cc1129d81129dc0639f81129cb512deb06293a7b7b118053e106399b4b27460629387069587e537c4b392f4b27482230867d53fa7069de6755190622317b7b5978542e0623bf65545a06222f70695a7353984c37cf65545c3d64b87b7b6678542d76690476690370695b7464f306291f735392)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28326 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28327 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28328 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (79, 0xb43a1e874aceb42c51b423c4b42237b420cfb30bd4b01f929f239c9821f798207ba01f78ba2549ba254aba254bb30bd78d5285874ad1224c19b43a1db9421ab42c50b423c38d253db422368d2534b63c41224174b420ce8d252ea71b7db30bd30629dd0639fcb01f918d25392123a721233f212324212375af37f39c379921349d9c3795ad2c3321357aab1b27a80b2da71b7f062c36a43832a21ac82123a621233e2123232123749f239e9f239d9821f69821f598207a982079a01f77a01f762139379c37cd21349c9f39229a31229c37cc9a312398295b98295a942755942c229428fa972835942c3b942900)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28329 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 5 3 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (3, 0xbd0b7fbd0b81bd0b8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28330 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28331 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (31, 0x9820c3c90ba4a01f8cd420b2c90ba7d21f84c621ad9821f898207ca01f799f23049f2359d11b77cf2037cf2055cd2062cf27f4cd28f4cd28fdcb26bbc90baec62820c62821c31a98bf0aa7c41b0ac31a9cc31a9ec11a89bf0ac1bf0ac4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28332 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 4, 2, 0, 4, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28333 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 4, 2, 0, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28334 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 6, 6, 4, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (32, 0xdf13a4df155edc12efd709b5d70991d70979d7096bdc12eed709acd70984d70961dc12f0d709a8d70980d80f50d80e64d70f2dd70eb0d80e21d70d88d70d06d80e65d80e22db25e0db16e0d70dacd70d96d70d1ad80f51d70f86d70f46d70ec7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28335 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 5, 6, 6, 6, 4, 2, 0, 4, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (38, 0xe51b47f03a1bef4af9f02c41e10ba5e10bb3e51b4fea3982e51b48ea397eef4aedea2910ea23b9ea2227ea20b7e10ba6e81f83e51b46ea3986ef4adfea2917ea23bdea222bea20c1e10ba3e81f89ed239aea21f0ea2074e81f72e10bbce51b50e636fae51b49e22711e22710e22717e10baa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28336 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 6, 6, 6, 4, 2, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28337 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 6, 6, 6, 4, 2, 0, 4, 2, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28338 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 6, 6, 6, 4, 2, 0, 4, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28339 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 6, 4, 2, 0, 4, 2, 1] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28340 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 6, 4, 2, 0, 4, 2, 1] 7 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28341 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 4, 2, 0, 4, 2, 1] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28342 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 4, 2, 1] 7 14 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (8, 0xfd1348fb0ce8f90b90f90b8cf60b76f60a7af41348f20ce8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28343 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28344 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28345 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28346 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28347 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28348 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28349 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28350 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28351 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 5 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28352 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28353 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28354 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28355 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28356 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 7 95 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28357 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 4 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28358 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 0, 1, 4, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g28359 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 4, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0708
