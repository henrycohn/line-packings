module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0904

private def images : List Nat := [
  0x14e8a200d07312f01192ac46959a4022a8f88d2c34804651f11a56612880332359a5f40114f8cc696194023233a8d2e354699c1cc011477c6b2610081196f011548cc69619e02329198d2b33e71a3080408cb011549c5e33b5128d102011cc51e8f510024424d3d63240804731470008c7c6634acc2200cc9d5317a80233a33a956d408c022a937c52c04e2f610081196251006646697d04a200cc9d53178046652332adc87c2b25100c3090261804545e99d45361804551f148046646752adc87cab15100c309000114f8cc69618516180454a8f48880332354be4a1566c30090429f10114facc6961a6022a1578d2c33c0454ab11a5861562c3008e42a406d6703088a43cd2ac1020398451ab3510027410d3564a2004e821b320048855a77aa4a20048a41af38a7461006441cb3564a2004c722028d1440190e64de022a1590d2c330697c692011478808a7d6434b0cc1a62ea480451c519288033a8c48a345100674d89]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36160 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (10, 0x5863c0b0c721211b81c4ab838956050c20001518082a2410544000a9a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36161 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 5, 5, 5, 2, 1] 4 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36162 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36163 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 5, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36164 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36165 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36166 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 5, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36167 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 5, 0, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (38, 0xb903a1720c12e416e5c87c0b91159722272e522e5ca440c96209527173895be712bb4e257c9527103447345c8ef4b91dc9739862e72fc64e86cb9cc1152711266df4406d1880da4101b4720369e406d2480da80c0bb31817783c7dc878fc48f1f83181746302e98605d28c0baa)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36168 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 5, 0, 0, 5, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36169 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 0, 5, 5, 5, 5, 2, 1] 7 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36170 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 5, 5, 5, 2, 1] 6 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36171 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36172 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 5, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36173 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36174 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36175 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 5, 5, 5, 2, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36176 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36177 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 4, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36178 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 4, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36179 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 4, 0, 5, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36180 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 5, 5, 5, 5, 2, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36181 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 5, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36182 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (7, 0x8c28b918515a30a163e1274842a28f85ba9f0a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36183 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36184 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36185 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (6, 0x138504250fc84e24129c3e29284e72509bf)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36186 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 3, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (14, 0x1e05dd3a129e6e3ff6dc7fe54053eb90b226e3f30d42f6598942310bcf5e41d4b40369585e5280a79)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36187 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 3, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (40, 0xc61bb38c36d7186ac6116dcbc179b744f1ee89c1cc3abcba278d6c7a42c8de8d625daaa2761544edea89b6d3177ea04dcd30e99661d334b30979661352cc2625984ccb30a79c20172cc28661d324b30a262179d20e9196806cad00d18e0227103e29885e2430ce5821fa8f80995585e62b0bcd)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36188 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36189 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36190 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (24, 0x421b3e84360d086802513a24a2738944d3b307e5660fd5cc1fa7983f53307efa10da0421b08843405086cf210d824219fe8436050867f6516d8ca4bb48425d5086cea10964)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36191 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 5, 0, 5, 5, 5, 5, 2, 1] 5 2 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (2, 0x10847c2108f6)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36192 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 5, 0, 5, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 23 [
      (1, 0x1f0a7d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36193 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36194 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 5, 0, 5, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36195 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 3, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36196 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36197 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 9 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36198 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g36199 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 4, 0, 5, 0, 5, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0904
