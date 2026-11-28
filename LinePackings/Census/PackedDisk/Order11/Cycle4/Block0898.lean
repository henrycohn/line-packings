module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0898

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35920 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 9, 7, 5, 0, 5, 5, 5, 2, 1] 6 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (8, 0x128e408d053250ad10128e408d053250b76abc04542434b0d08bb0128e408d053250a1d1220a200d473240a6d1220a200d473240a4c1220a200d473240a4e0128e408d053250a7a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35921 : ∃ w, groupOk (mkPar 11 4) tab11 300 [9, 7, 5, 0, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35922 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 5, 0, 5, 5, 5, 2, 1] 10 510 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35923 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 5, 5, 5, 2, 1] 8 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35924 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 5, 5, 2, 1] 6 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35925 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x2024c30915829c0a142024c30915829c0a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35926 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 0, 4, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (2, 0x1220a200d4931e0a141220a200d4931e0a15)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35927 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35928 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35929 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35930 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35931 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35932 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35933 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 4, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨unpackHints 4 16 72 [
      (3, 0x7c804552271a590a8b2028e30912829a0ce6122b05101371980ce7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35934 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 4, 5, 5, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35935 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35936 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35937 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35938 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 4, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (12, 0x7b0698d26032ca256c150803324b4be00a78150803324b4c5e0f3080a4a200cea3120a241440664aa54bd408e380a4a200cea3120a361218601153ac1f0a78740edac94201121f42740edac94201121f41740edac94201121f3b1224c30094829f0a5a00a0a200ce93120031)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35939 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] 4 14 w = true :=
  ⟨unpackHints 4 16 72 [
      (39, 0x85404549e71a590a36782746184a820a1f42782746184a820a1f41802ae408cc9acb169a802ae408cc9acb169980a4a200cea3120a2180a4a200cea3120a2080a4a200cea3120a2280a4a200cea3120a2380a4a200cea3120a311c92f85184019608c780a4a200cea3120a356c0efac9420112234850a4c200d0a3921a3480a4a200cea3120a3485404549e71a590a3585404549e71a590a345540464a271a5d1a341224c30094829f08e385404549e71a590a31102b17208c928e08c71440664aa54bd40a5a782746184a820a1f3b04c04541e71a5900311440664aa54bd40a5490a8c200ce8ad2168b04c04541e71a59002f1218601153abe30f308cc697d1860115169a8cc697d1860115169985404549e71a590a2485404549e71a590a2185404549e71a590a2385404549e71a590a2285404549e71a590a2000a0a200ce9312002b94004651e71a57168b1224c30094829f0a5400a0a200ce9312002f)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35940 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35941 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 0, 0, 4, 5, 5, 5, 2, 1] 6 63 w = true :=
  ⟨unpackHints 4 16 72 [
      (25, 0x1220a200d4931e0a2e1220a200d4931e0a161220a200d4931e0a2b0128e408d093170a180128e408d093170a2d1220a200d4931e0a6bac004549e71a590a1fac004549e71a590a190128e408d093170a711220a200d4931e0a501220a200d4931e0a6e1220a200d4931e0a760128e408d093170a6f0128e408d093170a511220a200d4931e0a727c804552271a590a9a7d40454a271a590a887d40454a271a590a897c804552271a590a8c012af8205261970c20122af51013819812ac122af51013819812ae012b072052619708dc122b05101371980c72122b05101371980c78)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35942 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 0, 0, 4, 5, 5, 5, 2, 1] 6 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35943 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 4, 5, 5, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35944 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35945 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35946 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 4, 5, 5, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35947 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35948 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 4, 5, 5, 5, 2, 1] 3 4 w = true :=
  ⟨unpackHints 4 16 72 [
      (1, 0x7c804552271a5908f9)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35949 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 0, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35950 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 0, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35951 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 4, 5, 5, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35952 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 2, 0, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35953 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 2, 0, 0, 4, 5, 5, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35954 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 2, 0, 0, 4, 5, 5, 5, 2, 1] 3 5 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35955 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 4, 5, 5, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35956 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 3, 0, 0, 4, 5, 5, 5, 2, 1] 4 15 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35957 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 3, 3, 0, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35958 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 3, 0, 0, 4, 5, 5, 5, 2, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g35959 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 4, 3, 0, 0, 4, 5, 5, 5, 2, 1] 5 31 w = true :=
  ⟨unpackHints 4 16 72 [
      (46, 0x1228c30090929f09a193c04552271a590d071228c30090929f0eec1228c30090929f0efc7c404552671a59139e7c404552671a5913507c404652671a5717767c404652671a5726dd7c404552671a5913a07c404552671a591353101f59208662a21541101f59208662a2153f69ab2408107114527f1548033a6d5a623f6799a8a2004e821b3a2299a8a2004e821b3a2099a8a2004e821b3a2199a8a2004e821b3a1f99a8a2004e821b3a250448a955e919da0d4699a8a2004e821b3a2454404652671a5d422999a8a2004e821b3a2304446652692add0b0f99a8a2004e821b23c503c0454a271a59007d03c0454a271a59006603c0464a271a57010214c803328b4c5e0f9104446652692add0af904446752692adb0ca2148c022a8d7c530d5503c0464a271a57024760aae200c894161f1a60aae200c894161f1ba0a6c200c883961b38a0a6c200c883961b39a0a6c200c883961b3aa0a6c200c883961b3ba0a6c200c883961b4460aae200c894161f1da0a6c200c883961b4303c0454a271a59001d14c803328b4c5e09be04446652692add0a41148c02328a7c5316c3)], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0898
