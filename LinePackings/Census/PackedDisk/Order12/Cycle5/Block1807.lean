module

public import LinePackings.Census.PackedDisk.Hints
public import LinePackings.Census.PackedDisk.Tables.Order12

/-! # Disk census for 12 lines and a 5-cycle

-/

@[expose] public section

namespace LinePackings.Census.PackedDisk.Order12.Cycle5.Block1807

private def images : List Nat := [
  0xbd5c024d2c89c6bb4e24026a673563ace24026e67356310092b9a0d42eae5100245a2d79e7501196a88cb74248a204025e2a99ded9204025dea89db512257a80cb83984a288015de8934f1b20402522a99ded510024323679e7501a179894e232886100255a7489d2e3008ea89178364a01a169894e2328801196a38ca12213b308014e2aa3ce9b454403e82449a7a594403e42441a7b4d4404682435e75100245a3479e6ca594404642435e7200ceb09516524801193b38ca122153008cb09157424a1008aa19d2442cc20048a32d154dc6b2040251ea89db2a204025dea89db22004891994546cea2040249ea89db701a15b094e2324820048a19965466ea494205e24624ef1008aa1a12436eea490205de4544ed31002431567c6753100243154b3e33118048224bbb5f48d94403e82449a795a8813d4023227b514403e42441a79d5c4026e6835636594404682449e711006729969a63411006729934c6d49d94404682435e7308045410fa36575008ca88d7742487da881454023267008cca91177424a9510205de4544ed320402424aa3db7308045410fa3656118047220bab6f211804641c9aaef21100672993b46881100662156a3e503080454911a3db75008cb08d5742487d14205e64624f1018486c2455deaea0912b80cb839840288cb090fa4a061100662156a45f2008ccb11157424a1360605ea474d2b046cc24d2eaac6704ecc2262aa3ce33350205e8454e2f3490205e84545ed32880152e8935f112dc6056c4646691558604ec453e2912dc604ec46522914d86046c4551e914dc4056e6835698808ab090f6d2467284025a6c49e34728402526c49e3788914b8093531c66204025a2a99df4620402522a99df78808ab090fa3646]

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72280 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72281 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (50, 0x8eda291db1e0c6cf8476d1c8ed9003bebd23b698476c9001b099066291f92fe18d9fc833240fc982077d7c08d1b809a308036321c789e38f0f86896a0ca4aa19492434557865ddb898dca1720f22e3f74545948b907e171fc42a2cb85c8458b8fef15168426381c4c6de88863c131c182637104432f076f6d0edfd218da042b6ee046dd6077d7e08d1cc09a32003633)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72282 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 4 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72283 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72284 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72285 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (42, 0xa8dff151bfc2a37c854715900dab151c553e2c5a62db68a8dfd18b7352a38ca62dab4a8e32151bf92a37f06345dcc5b899e268a31a25a77a1e4e55a9151c63369c966cc388a25e71a0766250c9062dca4a8e2998b6a62a38a4546f8cc68bb18b7123286806344b0bb8811642d82a38a2512f3498614128646)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72286 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 4 15 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (80, 0x565f9abecb6d39018a725ac4770be8edee51dc42aea9984c4b668ee3511dc1e23b8a54770aa8edf111dbdaa3d1b8477194909a551e8d71de87b3956b88ee1e11e8d91a0764430cae8ee3411dc1ba3b8a24770948edec51e8daa3b8c532868e8f46b16f9e09642de4770e48f46c4986132186544e4b568ee17964be523b88456532caa58611dc67a3b8364771428ee1251dbd823d1b4477188650d091e8d5a95baf2c85e08ee1c511b03130c22430ca6a2909939017a625b14771a68ee0ed2db0aa3b853476f8696b0791e8db23b8c8484d1c8f46b4ef43c1cab4c4770ec88d2c0d03b0a18656)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72287 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 0, 6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72288 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 5 22 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72289 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72290 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (76, 0x9f6e4b3edc8685b38cfb72f9f6e633edcba7db984fb7279f6e493edc8271a2c4c1adf9835bd34612660d714b98a1947dd2fed525b4ad249b7b5936f88c496ce4299f47ee73673006f18fce3740c3125fe8aa6770f926623189c3e4d8624bb302fb8a05f70b398027d771afaee31892fec29ddd853bb7065ef60cbddc197ba83300b06600e0cc0140b4d07f68f2da568df52183ea42f7d485cf51af1e31e3bbc5f074253ad14dc5ccde0381dea6e3706da569da8dfc351bf96a37f4d14ae193197b3980564c660c98cc589300301922603246c064ad80c96301928)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72291 : ∃ w, groupOk (mkPar 12 5) tab12 300 [7, 6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72292 : ∃ w, groupOk (mkPar 12 5) tab12 300 [6, 4, 1, 0, 1, 0, 2, 0, 4, 1] 8 30 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72293 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 1, 0, 1, 0, 2, 0, 4, 1] 7 14 w = true :=
  ⟨unpackIndexed images 60 5 15 23 [
      (5, 0x54cfcda99f994d34c6927a751246a)], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72294 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 1, 0, 2, 0, 4, 1] 5 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72295 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72296 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72297 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72298 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72299 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 6 63 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72300 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 3 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72301 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72302 : ∃ w, groupOk (mkPar 12 5) tab12 300 [2, 1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72303 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 4 11 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72304 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72305 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 1, 1, 0, 2, 0, 4, 1] 2 1 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72306 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 3, 1, 0, 0, 1, 1, 0, 2, 0, 4, 1] 5 31 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72307 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 0, 1, 1, 0, 2, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72308 : ∃ w, groupOk (mkPar 12 5) tab12 300 [1, 0, 0, 1, 1, 0, 2, 0, 4, 1] 4 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72309 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 1, 0, 2, 0, 4, 1] 2 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72310 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 1, 0, 1, 1, 0, 2, 0, 4, 1] 2 3 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72311 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 1, 0, 1, 1, 0, 2, 0, 4, 1] 3 6 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72312 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72313 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] 4 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72314 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 0, 4, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] 3 7 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72315 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 0, 4, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72316 : ∃ w, groupOk (mkPar 12 5) tab12 300 [0, 4, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] 1 0 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72317 : ∃ w, groupOk (mkPar 12 5) tab12 300 [4, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] 2 2 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72318 : ∃ w, groupOk (mkPar 12 5) tab12 300 [5, 3, 1, 0, 1, 1, 0, 2, 0, 4, 1] 7 127 w = true :=
  ⟨[SENT], by decide +kernel⟩

set_option maxRecDepth 32000 in
set_option maxHeartbeats 1600000 in
theorem g72319 : ∃ w, groupOk (mkPar 12 5) tab12 300 [3, 1, 0, 1, 1, 0, 2, 0, 4, 1] 6 14 w = true :=
  ⟨[SENT], by decide +kernel⟩

end LinePackings.Census.PackedDisk.Order12.Cycle5.Block1807
