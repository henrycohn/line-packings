module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0806

private def images : List Nat := [
  0x243eaa202703326a201f48998918910aa8809b8cc0115282054619c243a640197165004649023456ea008a920467c594049448d5e869c7201148119f16500e30a349a1ab281c61329344165030c28d26872ca62005162912a3c4e30170a11934bd440469333123aa8807ca26624725100fac4cc48e4a201f48998918004620467c573028807ca2662475121c40197164a002290233e8c9c804520467c59571a152004b6a25133aa40096d44a024388032e6ca08803514c72671a99d3408116115212204019ab75142440803366ea18024518493d5130048730948aa62449e0228f1a31ec20234999691808a818486cdd4331d3100898aa8284960338a9ab00e65446824ab930cea90025c112930807d2265a462019904128f54a4c201f58996918910a98046bd52030807ca265a46230095731519a4c0121cc24a8a8ce291ba8c3a880308047410aa49aa61011a4cce48e067550204d8452804620468cdd50008a408cf8b262200d04299493c40331c82524a83004538c2a49109c68e1a5860114230093731548a4c01228c2424a7880664104a494f]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32240 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 5, 3, 1, 0, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32241 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (75, 0x1082c7c41612401ca27c7282f06be1495d51436b05c609e20b030c1a97292b9e306a5ae86a41c9563882c01306a9edccd6041604183553306aa060d548c1aa8b515c1644da6b8b5d4c1ac818359152574ac029890855f2e3051444b8e88974d60dc09835a4306b4aac7741312e6a92b9c4c4b9860d68d112e21835af444b86903bdcc1ad818359c444b84843b10f01231e02443a2b8e20b0b491ce21b2c1110582460d448c1a88962f4b1057e65185cc91f389239d42236e03c0100607c38a0a6706503a20b070415f70734c10a1f6e142e6019410800ac4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32242 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] 7 127 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (48, 0x841639302978414e8c527c38a72e3242d81e0d7cc527c51053ae20e7dde0d5f0829d58a72da20a705494d5a939db7434bd082c6c414de0829c08a4f851cf214a21134539701073d4446d3488d760829c72884c420e7b488d9b8829c58e79092c2c1e293e3c527c410539f1d284841cf9490bc8223684f06afde0d5e8829d81053991cf20e29cb7c5396c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32243 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] 3 2 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (73, 0x1418cd283188606010c0c00981803303004606000c0c159818283030526060c0c0c1698182f3030546060b8c0c16581378a81a594835b2906b5d40d30a81a5f4835c6a0697520d70a41adf5834d0a0e1dd20ded2838634837b0a0e28520df22838794837c4a0e193515c2642ed8606158c0c299818553030a8c02974c0c332216c53030c660619530b67a616cc3030c8985b2cc0c312216c13030da885b01204ce98186e3030b8885afd0875b1e0100302fcc605f8cc0bf29817e4a81a665071ba906fb941c5ca201fa282384a0e3f4e0077)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32244 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32245 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] 8 255 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (17, 0x4527c88a72e59c3527386a1c527c6783581942bfc414ee45396ec4194388327ef057ee00d3aba51ff782c2ee94805b1ac8)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32246 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 3, 1, 0, 0, 4, 5, 2, 1] 6 15 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (1, 0xc0b8b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32247 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 3, 1, 0, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32248 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 5, 5, 3, 1, 0, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (23, 0x1a4295f605752216bed21594885af6a04b86c0ae9a819f55033eea0679ec0a3da81afd5035ef485b7e90aaca81b1750366348530ec0aee444b83a42b5758d38e90b86)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32249 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 5, 5, 3, 1, 0, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32250 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 5, 3, 1, 0, 0, 4, 5, 2, 1] 5 15 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (22, 0x3a097c6f09b4de1321d04baf784dd6f0996e825c1c83fab784d5ef0983e01f01c039b778796700e13de1d5fc03cf78072cef0f6ae01dc1c03d7f787c26f0e70)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32251 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 1, 0, 0, 4, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32252 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 4, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32253 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32254 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32255 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 1, 0, 0, 1, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32256 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 1, 0, 0, 1, 0, 4, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32257 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32258 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32259 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32260 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32261 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32262 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32263 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 0, 1, 0, 4, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32264 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32265 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32266 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32267 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32268 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32269 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32270 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32271 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32272 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32273 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 0, 1, 0, 4, 5, 2, 1] 5 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32274 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 4, 5, 2, 1] 4 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32275 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32276 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 1, 0, 1, 0, 1, 0, 4, 5, 2, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32277 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 0, 4, 5, 2, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32278 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 0, 4, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g32279 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 1, 0, 1, 0, 4, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0806
