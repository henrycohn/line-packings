module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0384

private def images : List Nat := [
  0x11804b56095b9b25008c9d85571a08008ceadc8d8224a9deae0112a644e30008c9d44b71a088d2ef2026233169bcaaf2022233169008cc9d8957220a7caf4202061216dacad0201e233169056f01196c74d25012ce11a746452b122ef2029033173902f01196c7552598acc01ab072ca9b8a8c01a7072ca900a8c01a7072ca9a0acc01a7072ca9012f130ab2439ab202d0122b253ced012ae11aea64533012ef40aac3426b12ace01274644e9101f75122665269a9af01024c2292f3540295c8f8a92c69af21028e2293134c0285c957a92c15c807558b4ccf114c06a5c898b1eab9a4a00ab0434af14c04b54c95b9b099a8a00af0434af01aad1024e22931a9ad01024c2292f98a3630288229af882f430a64439ab58a75302c8231f198aab302c8231f1582b330ae4441ed00a6b30288231f1982f130aa4439ab88af430248229af50a71202c8339b5012b330aea441ed1228c012f253cf10127130aca439b5012b0122ea93ced012f011aac74d2b202b0122ea93ced1208075d8baccf1b45f4202461216dada6e0112a644e398184b452f38d75b0184a452f38d7300184a452f38d73045f4202461216d7d6f220222331698d933202a2339ab7caf42022233169010c295e0f6ad3504533202a2339ab8cdf6202861216d010c285dcdaad33b42b2201e23316933802858959292c12080659559c4ef0110295e8b6bcf10110285e555b4ef93ef420222331697180295c958a92c908c075e154acad128048dcd3ab9a88a6f320286129af12004a5cd19b16eade6e0112a644e3018029548f8a92c000c29360f2ad351200495cd58b16e00888bbd4d3c67403eb220222331693400295c8fa292c4c6b3202e2339abbc2ae0112a64ce314006bd4899b1ea12804b4cc9ab9b04c676202a2339ab50880755974ccf1010c285dcd5d533008807558b4ccf1abef22022233169010c2755975cd318bef4202623316901046add0d7ca2abd66e0112a644e301048bd4cb9ba2c00806acc898b1ea02671202a2339ab00804a4cc95b9b09a6f1202a2339ab01048bd4cd5c26e01046b550b6c1f20566e0112a644e30013120262339ab010469dd156c1ea8ceef202a23316920048bccd55ba2c010469d50dbc1ea01046b4d0bab9b01208065153bc4ef011028564bbb4efabed2202061216d1200495cd1a316e7c6f4202461216d10104a3e476dd7003eb2202061216d010468dd13a39aa856f2201e23316953ef30105561a08011523099043ab612254301ca232d0551f70105361a0882040bcaa453ced011523099043ad4332d4101ca2221312212301ca232d5122162014e332929a9f70105561a08,
  0x9808cbd04b71a0815a6b30288231f18d1f6202461216d8808cadc4b71a4831002a5d8f8a933a09126dc0b819c47d2f22022233169b008c9d44b71a084da71202a2339ab11006b4d498b1f43080495e0f6a175acece0112a644e3]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15360 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15361 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 8, 6, 3, 0, 4, 1, 0, 1, 0] 6 46 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (2, 0x9a71009a72)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15362 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 8, 6, 3, 0, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15363 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 8, 6, 3, 0, 4, 1, 0, 1, 0] 9 511 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (18, 0x99a74030615029232099a73030616081230079560069a7605121103061904122703061402923001133a01133901140e01130c01133b)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15364 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 6, 3, 0, 4, 1, 0, 1, 0] 10 94 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15365 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 3, 0, 4, 1, 0, 1, 0] 9 46 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15366 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 4, 1, 0, 1, 0] 7 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15367 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 1, 0, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15368 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15369 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15370 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (96, 0x38c39634ca0b37c5901c46b936e37836e42736e37936e4283587a734cb8c2aaa2e34ca712b2a9c34ca733381a119839d19839e320334230ab0230ab3230ab1230aaf230ab231866e308c002f005a294b432ea46e2d4bb72949f02cd1442cd1452b32b02838912838692aa8f62950032838c0270baa26030e2506fd24064f230c1a228ef322ad1d1a89172014951c517d1c517c1c51281c512721cb5021cb4f1c49851c498420092a1f02481e03d31e03c31d82381c4fcd1c505a1c4fcc1c50591b0ee81b2d171a94871983ab1983aa18002e178738160d4b160d4e160d49160d4c160d47160d4a160d4d160d48150737148d891091af1385bf120c1f120bd1118c371091b01091b10e985f0e98600f86710e985e0d0c0e0c80c50b859e0a059d),
      (23, 0x3e9e6d2717a63d0c6e3cb9903c91303b8cfb3a0709294bf9294bfa39baba294b0f294b1039a1122acb20294b4439bab734ca122949f22949f338c41b38c41a38c41f34ca0a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15371 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (90, 0x3e9e7b2ea14e433d042ea14d34c98a34c98b4330d22507011091f00e98ae40167f4d376c3b9c9c4c98cc2946e74bc9864bc9874bc9574607024bc988294b1134ca132949f42b32ae4ac81a49c74e2aa86134ca0d34ca0c1c45f736e4a336e40036e4a42aaa5a34ca722b2a9b34ca7419839f488372230ab4230c1c0e92c70e92c50e92c6419a93419a94419a954199501091f10e98b00e98b20e98b10e98ab0e98ad0e98ac0e98af47812e46062d2946e62cd1482cd149454b4544070a2cd14a2ea47a2d4bb82949f12cd1462cd1472b32af294e88294cb22aa8a82950042950814310774203c82506fe230c1b0e92d90e92da0e92db419aa0419aa1419aa2419aa3419aa4419953400abd3f059e)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15372 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15373 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15374 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15375 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15376 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 4 13 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (4, 0x4f8b25501afb4f97114e0c47)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15377 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15378 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (52, 0x4f8e295320eb5317116b864e6a9afb69d0b16875d2653bbb653bb96711f4653bad66a11b653bb3653bb7653bb5649e696337a062271561bba361bba260a7ce5fbbe45fbbe25e032a5d11ef528c095a8e245a8df25c86405a8df05a8da15a8e205a8e195a8de15b05cb5a8def580de3598dec598ded598deb580e29580e1b580e2257809e56064e5585a95450b25450b1530e29530b25528c46510636)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15379 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 3, 4, 1, 0, 1, 0] 4 3 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (23, 0x748636730c46730c096a8c476e0dda6e0ddb6e0ddc728e2d6e0dc86e0dc96e0dca6e0dcb728e2c6e0dc2710e2b710e2a700db76e0dc1700dbb6f009e6e0dcc6d064e6c0bc4)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15380 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 3, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15381 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 4, 1, 0, 1, 0] 3 5 w = true :=
  ⟨unpackIndexed images 60 5 15 24 [
      (33, 0x8ba7158a8dc288b79a88b7908998d188b79187a1e384a7e5863d93863d0d85070884a7dd834b428228f57ecbd47eaa2d8124687ecb1f80cb417fb13e7ea8a77ea8607d892a7cc9857cc9847b82487a0aae7906fc7885be7791e57791e676059c758de3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15382 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15383 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15384 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 4, 4, 1, 0, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15385 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15386 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15387 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 4, 1, 0, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15388 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15389 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15390 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 1, 4, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15391 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 1, 4, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15392 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 4, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15393 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 4, 1, 0, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15394 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 4, 1, 0, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15395 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15396 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15397 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15398 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g15399 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 0, 0, 0, 5, 4, 1, 0, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0384
