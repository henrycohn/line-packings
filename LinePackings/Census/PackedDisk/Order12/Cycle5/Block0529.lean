module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block0529

private def images : List Nat := [
  0x12215b10137198a12257a900b819cc01157a2053619d00115792054619d0999d5b081161148355a205e4e22931b8915918115118eb8090998556a16e14d6605e88231f11556604ec8231f105e2614e84439ab030968cd2f38d758be8405e461216da9a0db804f9214485dc0226aa64ce360092b18558216e30054bb08f8a933018526da0f2ad35018546c24f2ad378cec4026a2339ab1180ebca154acad30052bb0957a931a99d3b0811611481100ead98b4ccf1020526da8b2bcf160094b984f921707de440468233169100d69a8898b1f44ce24056c2339ab10096ac0c95b9b280917918145118e70092a98576a170bd5c02266a644e3819d5b081361148019d3a081161148055c02266a644e3100d4ba0917a9b2100d68a8934b1f4ad9c02266a644e300915918115118e100d2aa0977a9b08dde404e8233169055e404642331697da44056061216d7de44056061216d30052bb08fa29318de8403e461216d100d4ba08f929b0100d2b2095829ae1598034eb072ca912206055ca232d361014b262674d635101493ee2441a753ee02205561a1253ee02205461a1240812a36e4544ef552e022053619d0332c204dca22215011461519043a7733282059ca2221312246041ca232d533ac20410c22a5540812a42e453ced122040494e3329754ae022054619d0]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21160 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 8, 7, 3, 0, 5, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21161 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 8, 7, 3, 0, 5, 2, 0, 3, 1, 0] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21162 : ∃ w, groupOk (mkPar 12 5) tab12 300 [8, 7, 3, 0, 5, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21163 : ∃ w, groupOk (mkPar 12 5) tab12 300 [9, 7, 3, 0, 5, 2, 0, 3, 1, 0] 10 1023 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (40, 0x173a942a6a9c5cea78a9aaa069286225b64383160e920c06928e024c805cea60a9aa81a8ac4225b5464a3180931a173a902a6bb854d530b9d4d15355224ec5844b6b87062b0c240c1417f024939049459069290025a3810ba300931f02267a024cf40499b81133c022d5204503c04b5480933c)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21164 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 3, 0, 5, 2, 0, 3, 1, 0] 10 222 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21165 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 5, 2, 0, 3, 1, 0] 8 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21166 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 2, 0, 3, 1, 0] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21167 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 5, 2, 0, 3, 1, 0] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (96, 0x4c0e0e5647c9a4c5a1298b3677b1acb4731968f32721524c0e00c261dd888dea447303e6290c47a6d513941f3727614384c261ed38c362721ab419e5a833dc0f9b932f3ce35c8282ae471538c332d4bcf598852ae7a9530382a607034c0e0c981c115139f2937545182e29c86f13037fa54b1f4548d0912d04f989f252a2d4a97a8913a19227439f2a5b359a4691348922691a3aa5b359d0e6b3a18d66989acd304548d4833d3909084a0cf4d3e62647cc4c4d665d1accb9359d206b3a3cf011c1d83c33b07a6701e8cda2c71ace4a33033c5c2ab4c0335970c182e182a5c305cb860c970c162c00b25246ccac8d91491b429236a4a61849c8ee9298632530c44a6190882d590058b1e1bd63c37b4786f60f0dee),
      (22, 0x20048bbf2d1d7e1de6fa1e8dec336bc27ce767744ecee8dd5083b91e66711b6ede38a9bc715b78dee6c0b94c479e59de8027214b677a02d71f71ae3eda72149)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21168 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 5, 2, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21169 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 5, 2, 0, 3, 1, 0] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21170 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 5, 2, 0, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21171 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 5, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21172 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 5, 2, 0, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21173 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 4, 5, 2, 0, 3, 1, 0] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21174 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 4, 5, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21175 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 4, 5, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21176 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 5, 2, 0, 3, 1, 0] 3 4 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21177 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 0, 0, 0, 5, 5, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21178 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 0, 0, 0, 5, 5, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21179 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 5, 5, 2, 0, 3, 1, 0] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21180 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 5, 5, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21181 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 5, 5, 2, 0, 3, 1, 0] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21182 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 5, 2, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21183 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 1, 0, 5, 5, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21184 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 1, 0, 0, 1, 0, 5, 5, 2, 0, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21185 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 0, 5, 5, 2, 0, 3, 1, 0] 6 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21186 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 5, 5, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21187 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 0, 5, 5, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21188 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 5, 5, 2, 0, 3, 1, 0] 5 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21189 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 5, 5, 2, 0, 3, 1, 0] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21190 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 5, 5, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21191 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 0, 5, 5, 2, 0, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21192 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 0, 5, 5, 2, 0, 3, 1, 0] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21193 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 0, 5, 5, 2, 0, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21194 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 2, 0, 5, 5, 2, 0, 3, 1, 0] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21195 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 4, 2, 0, 5, 5, 2, 0, 3, 1, 0] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21196 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 4, 2, 0, 5, 5, 2, 0, 3, 1, 0] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21197 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 4, 2, 0, 5, 5, 2, 0, 3, 1, 0] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21198 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 2, 0, 5, 5, 2, 0, 3, 1, 0] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g21199 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 2, 0, 5, 5, 2, 0, 3, 1, 0] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block0529
