module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order11

/-! # Disk census for 11 lines and a 4-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order11.Cycle4.Block0773

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30920 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 4, 0, 7, 8, 5, 3, 0, 5, 2, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30921 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 0, 7, 8, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30922 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 7, 8, 5, 3, 0, 5, 2, 1] 8 255 w = true :=
  ⟨unpackHints 4 16 72 [
      (27, 0x80912718145119231a999d42004d82152a0880912718145119236a9008a718556a202068999d42004d82152a09a008c408d19add16a59008a61855821c1f6a151c86ce00228e08dd32040ac24c229e215232040ac24c229e216e80912718145119356332040ab64e22a24b3331002ac54e449b289d32040ac24c229e27ab9008a408d1a31d0b5a999d42004d821525d3038c25ce84441a1b05038c25ce84441a1b06130c08d248229f0abe138c09aea8232319dc130c08d248229f08f3130c07524822a30bf5130c08d248229f08fe8090e200d3a3140a9912cc08cea8231f16b912cc08cea8231f16ad038c25ce84441a1b04)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30923 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 8, 5, 3, 0, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30924 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 8, 5, 3, 0, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30925 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 0, 7, 8, 8, 5, 3, 0, 5, 2, 1] 4 15 w = true :=
  ⟨unpackHints 4 16 72 [
      (41, 0x1152718556a2020bd8a8807d646121b226801152408d1a31d0aa80115261855821c1f8b01150408d5931d0a4c33a752004d82152a0d1221271814511923a001152718556a2021ec01152718556a20207033a752004d82152a0c0115261855821c1f7512212718145119230533a752004d821529fa12212718145119235a33a752004d82152a99342752004d7a152e5401195408d35ba11b0c12212718145119392433a7440811611437de01152718556a202951828807d642331208bb408047ca8c544e2daa408047ca8c544e2df2408047ca8c544e336733a752004d82152a5201152408d1a31d0ac3928807d606121b278701152718556a2020b3121d4200d193140b76121d4200d193140ad1928807d606121b1f9901193408cbaba11a828a8807d646121b20eb01152408d1a31d0b7101152408d1a31d0aae01194408d19add16a70115261855821c1f85121d4200d193140a7a01150408d5931d0a6d01150408d5931d0a4e121d4200d193140a1d)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30926 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 0, 7, 8, 8, 5, 3, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30927 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 7, 8, 8, 5, 3, 0, 5, 2, 1] 6 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30928 : ∃ w, groupOk (mkPar 11 4) tab11 300 [7, 8, 8, 5, 3, 0, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30929 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 8, 5, 3, 0, 5, 2, 1] 8 127 w = true :=
  ⟨unpackHints 4 16 72 [
      (33, 0x115282054619d095c121f551013819812ff0115282054619d09a50115282054619d097d121f551013819812f4122145101371980e76122145101371980e340119582053599d25fa0119582053599d1707928807c282331208bc0115282054619d0d900115282054619d0d1201194820527197179d200487d190928f26b3122145101371980fa20115282054619d0f3a0115282054619d0ec0122145101371980d490115282054619d0967121f5510138198132d121f55101381981312121f551013819813310115282054619d09b70115282054619d0993121f551013819812e4121f551013819812fd0115282054619d09aa0115282054619d09820115282054619d09b80115282054619d0994121f551013819812e1121f551013819812f20115282054619d0da7)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30930 : ∃ w, groupOk (mkPar 11 4) tab11 300 [8, 5, 3, 0, 5, 2, 1] 9 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30931 : ∃ w, groupOk (mkPar 11 4) tab11 300 [5, 3, 0, 5, 2, 1] 9 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30932 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 0, 5, 2, 1] 6 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30933 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 5, 2, 1] 4 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30934 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 2, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30935 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 2, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30936 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30937 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30938 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30939 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30940 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30941 : ∃ w, groupOk (mkPar 11 4) tab11 300 [3, 2, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30942 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30943 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30944 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 0, 1, 0, 0, 0, 3, 5, 2, 1] 3 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30945 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 0, 1, 0, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30946 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 0, 3, 5, 2, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30947 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 1, 1, 0, 0, 0, 3, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30948 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 0, 0, 0, 3, 5, 2, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30949 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 2, 0, 1, 1, 1, 0, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30950 : ∃ w, groupOk (mkPar 11 4) tab11 300 [4, 2, 0, 1, 1, 1, 0, 0, 0, 3, 5, 2, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30951 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 1, 1, 1, 0, 0, 0, 3, 5, 2, 1] 5 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30952 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 1, 1, 0, 0, 0, 3, 5, 2, 1] 3 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30953 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 1, 0, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30954 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 1, 1, 0, 0, 0, 3, 5, 2, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30955 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 1, 0, 0, 0, 3, 5, 2, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30956 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 0, 3, 5, 2, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30957 : ∃ w, groupOk (mkPar 11 4) tab11 300 [0, 1, 0, 0, 1, 2, 0, 0, 0, 3, 5, 2, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30958 : ∃ w, groupOk (mkPar 11 4) tab11 300 [1, 0, 0, 1, 2, 0, 0, 0, 3, 5, 2, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g30959 : ∃ w, groupOk (mkPar 11 4) tab11 300 [2, 0, 0, 1, 2, 0, 0, 0, 3, 5, 2, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order11.Cycle4.Block0773
