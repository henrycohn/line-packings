module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order10

/-! # Disk census for 10 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order10.Cycle4.Block0309

private def images : List Nat := [
  0x467113162800122043bd4c010467293164880119ca4c5920184c891f252002219c86ce0a100c8811f253040222065cdcc3080e991316284603a646c10a100c8938ab83004132483bd500104a919316380002d830112774d7160c0449c40219ca84989200466223272c023110c9c14f028824327033844029868c90f008c453a1262404508d09390d00046729904140c208ca9c10f9b97160c0449c08111468c98e0397160c0449c02019c45c589008cc23a4a8a4c203a045cd8901002519f043406111888c94f0104a41a32638ce58810611128214e988ad300045184e6a2120114613208748cc9880e51110122060394464c487900a8199212204029c6648ef8c94d009053004c23a695c0c01308e8a5736008613a085cc727c589019657090604944645c658810611127c4f2534024166f3c14d00905610134c5633bcc01308e9a93044dae888ab300c01308e8a9335322020a6e32040328888b1f20118251a70439c66081051112999820394444152622022bcc0531c8908b1302024180e51193819c202184549e24100a819924414e988ad3014022050699f271a040310254e024100a7199201050339ab4cd238cdcb019a51ae717240461d106ba622acc01be5162406595527a2022b4c050092640677a090532404b8c288d3372c06696677c14d0090579e3253402414077c14d0090578e5162406595e7945890116348e3263c0451c40442462adcc929e8808ad30040522462b60e01190719724080463a465c1029180813e2a2b552600828b8c8008ce81133629235c9d10118788d3263c0451e277cd890116301df16240458c04609467c910100d2820ad7a88a8b2404b8c253228908af30040249483bdb0821ae988ab3010a7c2622b4c0029e8808ad30080729828c9062019071972408809b9865c1022018e9197040800239865c10201050339724b18a700829c0c80298020a2e32080609469c10e102067113362880889466c90e20182519f244002411468c98e0214e808ad30000209466c10e8214e908ad301448b2404b8c2019c460a3252002911464c58e629c8908b130004138cc5c133009ca220ec94004708ca6c11292988808af3000a622022bcc0,
  0x40c2411f25309362a207a046231ca98228118c2049cc2ae2903886809b2428c20224e2b60b040ce990696280814a043bd4c02050990ef53044049483be0d0204a910f16384402a483be0d12a002224e336705b8cc100899416e330402240e311828c948019c01320a2240c22a207a0460118613a4882c0c700868a8480416e3304022404709469410d1220023a4c32cd07004c928891410032a6e23048500cc9c08e011423426e436706b8cb10089710126186b82180228537a2270284461933740c0141c85cda5610128986b7208202a4c3be2911010438ed9ac023308e8aa69008cc24dea8a4403214f64a256100e9986b8200e208ca6c91130810438ad9ac46041c82b64a11808828af9300c209467c9100100e6186b8204603a682b60a3080e830ab9a4023114e8c9890100c8986b720041410a3be4c010ce830699a80e600868a8480180c2386b820c0709049c14c101067123262848038d02b64a3380c2406b9218492a207a0460114243270338c0241c26c90a100ca4123263804608ca9c10f008c4621f25400462a207a046000c2411f0531c4641205c8c21220032a6e230061114e4cd9010208910ef531849b9205c0c2010464317074dc6030901ae4800944619337400e3004c8a88912808348af83002028883b20f20142432703388063a625c0c8010c2431f254402229867c91001882539b244142020cc2c64e509003327023806141045c9cc40a0032a6e23080608ca9c10f011cc988f1520c01114e4cd90100c4621f2540801190c5c1d30104c3292e944c0809047c94c101446193374040411468c98e008866217374000111464c58e2004c3292e944041290c3c64e2004a430f1938041220a3be4c]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12360 : ∃ w, groupOk (mkPar 10 4) tab10 300 [5, 2, 0, 1, 4, 2, 0, 1] 7 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12361 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 0, 1, 4, 2, 0, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12362 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 4, 2, 0, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12363 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 1, 4, 2, 0, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12364 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 4, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12365 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12366 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12367 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (48, 0x1856d42f8fb45ad1d0ada3114e5fa25b4384d23a896d0d11e848121f00243e10487c1103410112ccc225a0844b3c08968c112cb422597878af30d47881c6914355c40487d0090fa6121f3c3250c85b17b0a65f8110b942216c0483a5090752110bb42216e0442e00885a6120e9022174039c660693be0a975c10e8601936f0140e80571800503980337f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12368 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12369 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] 5 23 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (43, 0x265824b947716c7e31b00a236014068ceb02110e2b3396583234acce5152a1129c7ce3f751ca2d1813ac7726d2b64a88288e40911c81124d2764721108947b10b41d1e96b03d2d746872b8f4b541e96ac408f0c7e8968eab271d56503d0bf87a17c8ea3231c208c3600f46c01d8d803c1a33a834674068cee0cb306)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12370 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (44, 0x3a09b236017c6c02f18d7233b2ab0635c7cc6b9118d72031ae42743928e871f1d0e5539c104700158d8ce21b19cd3800c87000d0d8ce31b806436339e6360f8c6c1e9a935526d2b43439647a5a78f4b5131af64635ec4c6bd81a48e8331c2c3d0bd4751910d80491b008e360120c6bad9956f731aeb461caa4bc00817802a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12371 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12372 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12373 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (16, 0x3dba54782564d8ce11e09583dbacc78251cf6eb29edd383dba6e782518fc3d99edd673ea5367b74d8f6e9a9e0945)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12374 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x200b1f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12375 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 1, 0, 0, 0, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12376 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 1, 0, 0, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (40, 0x4ca3348527f4e001d25802f4a9e568527f0d8ce3a4ea4c4293c493a95ca71f524ea5f49d4c293a98d0a4f39f87c53f0f647e1f1918125241126483a88852dc104e6a22293a3f0f6c7e1edd1cd030f4b321e9676408f0118124a302484600cc8a02351103822206e434baa85279904e69a09cd2)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12377 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 3, 1, 0, 0, 0, 0, 5, 2, 0, 1] 6 63 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (61, 0x2ad7fe428da67001012c0182a57b3428da46c67213536d9c00543633866c6730e00259c00624b00649600cd52bf49b19c5530e526c6725480319b19ce4fb0be851ba53ec4d14e3ef49d4c093a989275322146ee3f0f90a31b00fc3e4a803f1481cd49f5f350a38727d7cf4faf9c7e1ee4fc3dd27576e1e96683d2cf4811df9f83a01e85b23d0b98d20762220714440de8697590a376a220754440e49a7e2934fc60f4b591e96bc9a7e2c7a17fa69f8d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12378 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 3, 1, 0, 0, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12379 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 1, 0, 0, 0, 0, 5, 2, 0, 1] 3 4 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x1c00464b0062953b454c67c2b5759)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12380 : ∃ w, groupOk (mkPar 10 4) tab10 300 [3, 1, 0, 0, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12381 : ∃ w, groupOk (mkPar 10 4) tab10 300 [4, 1, 0, 0, 0, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (20, 0x5e0a90b625c5741cfae14631b007eb85181680752d89985a01c0b325e5605b72c0b4e5816c2b02d21605a6ac0b4757160cae29855c5462b8a53)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12382 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 5, 2, 0, 1] 5 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12383 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12384 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12385 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (28, 0x71ae74e35cf1c6b9db809aa6f92e6dd0291b45e93106ea6c5642d7252daa4c8b4f2a465e56cc41e1da25eab3d736601490c41d319a5a9b2f2b465e56ac8c5b18e27a3107a761660ac013b97e5b5afc308)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12386 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 1 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (1, 0x397090)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12387 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 0, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 4 15 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (5, 0x3b89cf7681aaea14a9d05fb39c9d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12388 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (4, 0x7b01aaf52fd9e64e7bc09d0)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12389 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12390 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12391 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12392 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 1, 2, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 3 7 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (8, 0x80960d010a920215ebfb1d17d0548fdc745f45833e02bd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12393 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 1, 2, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12394 : ∃ w, groupOk (mkPar 10 4) tab10 300 [1, 2, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12395 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 2, 2, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (65, 0x5647c0aeb4115a2682b23e1414fbeabad1a1e30f6a8dbbd51b78829f85056e12a45ee546bada7d6d54d2f429453d064a6fa4666747cc382998a4f5d0ca2c8eb424db27ae9acf5d32a0b53d3f30f27ae9bce9a9b9cad713752966b97fc482d899c0e90bbc12619284b8be28e97a72e2f825c5f34b6a5195b57528a87e4cd244965d7915a1d208fb63c9ba474bd78e97b51aa94232d1dc589c08a353f122cce231e243ea1d8296890d2fca164dd4274728305cb062cf20a17840cb49)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12396 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 2, 2, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (6, 0x2b23e8594947b13acd60cbf6b21d2d7f29e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12397 : ∃ w, groupOk (mkPar 10 4) tab10 300 [2, 2, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12398 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 0, 3, 2, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 5 31 w = true :=
  ⟨unpackIndexed images 50 4 14 23 [
      (96, 0xe3b85fc479f388f3d70a451b50cabc479ef88f3cf0a450ba90bb6d208aea41f5da8fdb8574bbfa91aea42d5ce947e00bdd6a195b7f522db4802de51e3ba6d7774dafee9b5edc92d3b7253b687136cd459d81c399b22fb5f4a766596ccb26db94b426d2d865a4f48c9930fadbb035775fea1beec4ce3787babb4f97b69342bc08ad77c967344e456832fecfe8cf899c96d29fa67294fb3e8cd9b22f70eb9f66596bcb26eb94b42ad2d86da4f49c99311738317237dbe3d86cc6d7798ba80ee77b05ce0d6b50db5899c7f0eb9ee16ef1b9c12b750feeda1eb5bf2e9b3e589820107022b65fc513b50eff7c967af6bfade6ab7bb5249750fdee7067dcd2d6b854276fcb5edf973db43c3b50db76a1d0ed29fad9f2ba),
      (2, 0x385227f11e7d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g12399 : ∃ w, groupOk (mkPar 10 4) tab10 300 [0, 3, 2, 0, 0, 0, 1, 0, 0, 5, 2, 0, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order10.Cycle4.Block0309
