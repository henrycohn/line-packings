module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0579

private def images : List Nat := [
  0x2434c09414475048698128288eab1d3550043c502339620560c222547b66a3c40448e2f6d547980891c94f854043b502ac16c999c34901092d95338692028c8aa4021de812a4f01102a30d0551e02205361a1553c0440a4c341958aa4021de812a91120806c8ce809040494e3328600a2c74d444d6155b26670d2401df1a29b200905028957c2633b50d34040921c4552aa7808814d86835f49a8f101123018555ba6d2a63493d50010ed40a557aa0021da8100c2ac1d32ad2c819c20490c22a8e33040ac14444a866081372888836928a8ef0112333a0ca00899a8438a68c7c80451e02418147288c999d3650044c542929e2410158198a93c48202b033206688124388aa299101102ab8d2a29e02205361a03a3e6c4c4065964a780881518680e2fab1330196599962055cc22210120c0ab94464dc6588158308893e8d9a8f101123699620560e2224f010c2a32085cd80218547410b9d5ed9a8f10112303db351e202246a93e15010ed409948aa4021de8108064128e829b3049ea800876a040232a282166748488500a238cc91002432af928f1121f50289033251710154cccd58e292024fa894d3a04024aaf544ed8b080a266672c60122843322a9b902012927aa2768910901c651195341b50204e22a40122443322aa38cf6d4081408a9004aa10cc8a66e408048ca8a3bda40090a651e78cc045484c3410ea4944041f5121a7]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23160 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 6, 7, 7, 5, 2, 0, 3, 2, 0, 2, 1] 5 31 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (90, 0x227e81c68b9152de30221da1c68bb0955121c68d61c68d502204c0121470121490121480121940121960121950121910121901121de1b54771b54761b54b11b54b01121b41121e01657e41658081657e31658070221c81658c0095502165a4b165a4a02202a0221cc012709012708012702012701165a5c165a5b11214c0127050127041127f21b54621b54611b548c1b548b16582311273d1127f51657e01658041657df165803122def182dc5122dec0228131658be15334312322312335f1127930127810127830127820127890127880227d50e712a0d2dbf0221d70a7a9e09551b063af70536a2022047011f9b011f9a0227e5011fc9011fcb011fca012000012002012001011ffd011ffc)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23161 : ∃ w, groupOk (mkPar 11 4) tab11 300 [6, 7, 7, 5, 2, 0, 3, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23162 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 7, 5, 2, 0, 3, 2, 0, 2, 1] 7 63 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (12, 0x1e2e410121512229fc2525662229ef222a3d2126ae0127aa1e2e3e011fa31e2e3a011fd3)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23163 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 2, 0, 3, 2, 0, 2, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23164 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 3, 2, 0, 2, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23165 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 3, 2, 0, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23166 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23167 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 1, 3, 2, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23168 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 3, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23169 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 3, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23170 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 1, 3, 2, 0, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23171 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 3, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23172 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 0, 0, 1, 3, 2, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23173 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 3, 2, 0, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23174 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 3, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23175 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23176 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23177 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23178 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23179 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 0, 1, 3, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23180 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 1, 3, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23181 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 1, 0, 1, 0, 1, 3, 2, 0, 2, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23182 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 0, 1, 3, 2, 0, 2, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23183 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 1, 3, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23184 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 3, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23185 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 2, 0, 1, 3, 2, 0, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23186 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 3, 2, 0, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23187 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 2, 0, 1, 3, 2, 0, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23188 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 3, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23189 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 2, 0, 1, 3, 2, 0, 2, 1] 8 255 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23190 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 3, 2, 0, 2, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23191 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 3, 2, 0, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23192 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23193 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23194 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 4, 0, 0, 0, 0, 0, 4, 2, 0, 2, 1] 3 7 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (64, 0x5665b85321ea432f29432f66432f9a4e2ed15516d64a699b5321e9432f28432f65432f994e2ed62a0e7c2a0e804a699a3d22002a0e714730285059b34c2fb1432f27432f984e2ed24a69994c2fae432f26432f972a0e792a0e7a2a0e824a69982a0e6d494f3d473025322332440999432f5d4009fc3223313a173e3e16af3824c93d21f83824ca3824c83824c73a173a3824c53824c63824c4361ef7341f373223363024c12e022d2c0a422a1a472a1a4c2c0a382c0a392a1a492808c2260032)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23195 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 4, 0, 0, 0, 0, 0, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23196 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 0, 0, 0, 0, 4, 2, 0, 2, 1] 3 5 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (61, 0x4e2ee06e2799715522323472432f1e432f5c432f8e4e2ed46e275d2a0e816c6bc82a0e7d3234712a0e7247301d4730636b2f56472fcc47306e5821e45821e55821e36822b86822b9661876640a33620a305e62b153294f432f23432f61432f934e2ed05525d8602e325e62b053294e432f22432f60432f924e2ed52a0e7b2a0e7e5e62ad3d29672a0e6f473022473064472fd047306f5c0ff95a0a9258206058206258206158205f58205e2c0a402a1a452a1a4a280a18)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23197 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 0, 0, 0, 0, 4, 2, 0, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23198 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 4, 2, 0, 2, 1] 6 47 w = true :=
  ⟨unpackIndexed images 55 4 16 24 [
      (59, 0x954d05812f874c2ee9812ee7812ee67f2ee8934bfe812f864c2eeb7f2eee90150c820e7f934c0390150b7f30697f2fc27f2fa88e1b388c24cc8c24cb8a24fc880a41821a4b86251a862519842526821a48812f84812f837f30664c2f81432f3376278c432f6d432f9f4e2ee27d2ec94c2f7f432f3276278b432f6c432f9e4e2ee37a0e767a0e737a0e69784f242a0e7047304476278a47306572251372251275218b72250f7225107225112a1a46620a31)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g23199 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 2, 0, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0579
