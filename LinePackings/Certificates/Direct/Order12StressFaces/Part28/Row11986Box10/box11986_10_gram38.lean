module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11986Box10.Bounds

/-! # Gram checks for row 11986 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box11986_10_gram38_run : box11986_10_gram16_right.bind (run row11986Orientation.signs 0 0x0) = box11986_10_gram16_right :=
  run_from_zero row11986Orientation.signs 0 box11986_10_gram16_right

private def box11986_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram16_right 0 0 0 10 (171562489054459) false).map Grid.toRows)
private def box11986_10_gram38_left : Option (Grid 12) := box11986_10_gram38_leftRows.map Grid.ofRows
private theorem box11986_10_gram38_left_eq : splitChild? row11986Orientation.signs box11986_10_gram16_right 0 0 0 10 (171562489054459) false = box11986_10_gram38_left := by decide +kernel

private def box11986_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram16_right 0 0 0 10 (171562489054459) true).map Grid.toRows)
private def box11986_10_gram38_right : Option (Grid 12) := box11986_10_gram38_rightRows.map Grid.ofRows
private theorem box11986_10_gram38_right_eq : splitChild? row11986Orientation.signs box11986_10_gram16_right 0 0 0 10 (171562489054459) true = box11986_10_gram38_right := by decide +kernel

private theorem box11986_10_gram39_run : box11986_10_gram38_left.bind (run row11986Orientation.signs 0 0x0) = box11986_10_gram38_left :=
  run_from_zero row11986Orientation.signs 0 box11986_10_gram38_left

private def box11986_10_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram38_left 0 0 0 5 (137957681552585) false).map Grid.toRows)
private def box11986_10_gram39_left : Option (Grid 12) := box11986_10_gram39_leftRows.map Grid.ofRows
private theorem box11986_10_gram39_left_eq : splitChild? row11986Orientation.signs box11986_10_gram38_left 0 0 0 5 (137957681552585) false = box11986_10_gram39_left := by decide +kernel

private def box11986_10_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram38_left 0 0 0 5 (137957681552585) true).map Grid.toRows)
private def box11986_10_gram39_right : Option (Grid 12) := box11986_10_gram39_rightRows.map Grid.ofRows
private theorem box11986_10_gram39_right_eq : splitChild? row11986Orientation.signs box11986_10_gram38_left 0 0 0 5 (137957681552585) true = box11986_10_gram39_right := by decide +kernel

private def box11986_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram39_left.bind (run row11986Orientation.signs 18 0x40a5403154a0431040a5403154a0431040a5403154a043104031431040a554a04031a150))).map Grid.toRows)
private def box11986_10_gram40_run0 : Option (Grid 12) := box11986_10_gram40_run0Rows.map Grid.ofRows
private theorem box11986_10_gram40_run0_eq : (box11986_10_gram39_left.bind (run row11986Orientation.signs 18 0x40a5403154a0431040a5403154a0431040a5403154a043104031431040a554a04031a150)) = box11986_10_gram40_run0 := by decide +kernel

private theorem box11986_10_gram40_run : box11986_10_gram39_left.bind (run row11986Orientation.signs 18 0x40a5403154a0431040a5403154a0431040a5403154a043104031431040a554a04031a150) = box11986_10_gram40_run0 :=
  box11986_10_gram40_run0_eq

private def box11986_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram40_run0 0 0 0 10 (153417894524302) false).map Grid.toRows)
private def box11986_10_gram40_left : Option (Grid 12) := box11986_10_gram40_leftRows.map Grid.ofRows
private theorem box11986_10_gram40_left_eq : splitChild? row11986Orientation.signs box11986_10_gram40_run0 0 0 0 10 (153417894524302) false = box11986_10_gram40_left := by decide +kernel

private def box11986_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram40_run0 0 0 0 10 (153417894524302) true).map Grid.toRows)
private def box11986_10_gram40_right : Option (Grid 12) := box11986_10_gram40_rightRows.map Grid.ofRows
private theorem box11986_10_gram40_right_eq : splitChild? row11986Orientation.signs box11986_10_gram40_run0 0 0 0 10 (153417894524302) true = box11986_10_gram40_right := by decide +kernel

private def box11986_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram40_left.bind (run row11986Orientation.signs 14 0x40a5403154a043104031431040a5403154a0431040a5904154a0a310))).map Grid.toRows)
private def box11986_10_gram41_run0 : Option (Grid 12) := box11986_10_gram41_run0Rows.map Grid.ofRows
private theorem box11986_10_gram41_run0_eq : (box11986_10_gram40_left.bind (run row11986Orientation.signs 14 0x40a5403154a043104031431040a5403154a0431040a5904154a0a310)) = box11986_10_gram41_run0 := by decide +kernel

private theorem box11986_10_gram41_run : box11986_10_gram40_left.bind (run row11986Orientation.signs 14 0x40a5403154a043104031431040a5403154a0431040a5904154a0a310) = box11986_10_gram41_run0 :=
  box11986_10_gram41_run0_eq

private def box11986_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram41_run0 0 0 0 5 (120692963312988) false).map Grid.toRows)
private def box11986_10_gram41_left : Option (Grid 12) := box11986_10_gram41_leftRows.map Grid.ofRows
private theorem box11986_10_gram41_left_eq : splitChild? row11986Orientation.signs box11986_10_gram41_run0 0 0 0 5 (120692963312988) false = box11986_10_gram41_left := by decide +kernel

private def box11986_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram41_run0 0 0 0 5 (120692963312988) true).map Grid.toRows)
private def box11986_10_gram41_right : Option (Grid 12) := box11986_10_gram41_rightRows.map Grid.ofRows
private theorem box11986_10_gram41_right_eq : splitChild? row11986Orientation.signs box11986_10_gram41_run0 0 0 0 5 (120692963312988) true = box11986_10_gram41_right := by decide +kernel

private def box11986_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram41_left.bind (run row11986Orientation.signs 9 0x504154a051a0513040a55183817081308053))).map Grid.toRows)
private def box11986_10_gram42_run0 : Option (Grid 12) := box11986_10_gram42_run0Rows.map Grid.ofRows
private theorem box11986_10_gram42_run0_eq : (box11986_10_gram41_left.bind (run row11986Orientation.signs 9 0x504154a051a0513040a55183817081308053)) = box11986_10_gram42_run0 := by decide +kernel

private theorem box11986_10_gram42_run : box11986_10_gram41_left.bind (run row11986Orientation.signs 9 0x504154a051a0513040a55183817081308053) = box11986_10_gram42_run0 :=
  box11986_10_gram42_run0_eq

def box11986_10_gram42 : Tree 12 := .close 9 0x504154a051a0513040a55183817081308053
private theorem box11986_10_gram42_checked : box11986_10_gram42.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram42_run (by decide +kernel)

private def box11986_10_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram41_right.bind (run row11986Orientation.signs 32 0x84baa15454a040a554a0407174ba40a554a0b47040a57453407154a0431074ba4071b47074bab47074ba74534031b48074104310b0a840a5a875a3757483a75384539071403154a0a7808170431082a542a540a5705391729271403154a021a0a25051304310))).map Grid.toRows)
private def box11986_10_gram43_run0 : Option (Grid 12) := box11986_10_gram43_run0Rows.map Grid.ofRows
private theorem box11986_10_gram43_run0_eq : (box11986_10_gram41_right.bind (run row11986Orientation.signs 32 0x84baa15454a040a554a0407174ba40a554a0b47040a57453407154a0431074ba4071b47074bab47074ba74534031b48074104310b0a840a5a875a3757483a75384539071403154a0a7808170431082a542a540a5705391729271403154a021a0a25051304310)) = box11986_10_gram43_run0 := by decide +kernel

private def box11986_10_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram43_run0.bind (run row11986Orientation.signs 19 0x84baa15454a040a554a0407174ba40a554a0b47040a57453407154a0431074ba4071b47074ba))).map Grid.toRows)
private def box11986_10_gram43_run32 : Option (Grid 12) := box11986_10_gram43_run32Rows.map Grid.ofRows
private theorem box11986_10_gram43_run32_eq : (box11986_10_gram43_run0.bind (run row11986Orientation.signs 19 0x84baa15454a040a554a0407174ba40a554a0b47040a57453407154a0431074ba4071b47074ba)) = box11986_10_gram43_run32 := by decide +kernel

private theorem box11986_10_gram43_run : box11986_10_gram41_right.bind (run row11986Orientation.signs 51 0x84baa15454a040a554a0407174ba40a554a0b47040a57453407154a0431074ba4071b47074bab47074ba74534031b48074104310b0a840a5a875a3757483a75384539071403154a0a7808170431082a542a540a5705391729271403154a021a0a25051304310) = box11986_10_gram43_run32 :=
  run_from_eq row11986Orientation.signs 32 19 0x84baa15454a040a554a0407174ba40a554a0b47040a57453407154a0431074ba4071b47074bab47074ba74534031b48074104310b0a840a5a875a3757483a75384539071403154a0a7808170431082a542a540a5705391729271403154a021a0a25051304310 box11986_10_gram43_run0_eq (box11986_10_gram43_run32_eq)

private def box11986_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram43_run32 0 0 0 10 (144345597259223) false).map Grid.toRows)
private def box11986_10_gram43_left : Option (Grid 12) := box11986_10_gram43_leftRows.map Grid.ofRows
private theorem box11986_10_gram43_left_eq : splitChild? row11986Orientation.signs box11986_10_gram43_run32 0 0 0 10 (144345597259223) false = box11986_10_gram43_left := by decide +kernel

private def box11986_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram43_run32 0 0 0 10 (144345597259223) true).map Grid.toRows)
private def box11986_10_gram43_right : Option (Grid 12) := box11986_10_gram43_rightRows.map Grid.ofRows
private theorem box11986_10_gram43_right_eq : splitChild? row11986Orientation.signs box11986_10_gram43_run32 0 0 0 10 (144345597259223) true = box11986_10_gram43_right := by decide +kernel

private def box11986_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram43_left.bind (run row11986Orientation.signs 32 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a84297b29640a57285a8754375b1a491745174a1547183a753745381539172907292719071407154a082a051a021a0b970b470a310431074bab0a840a57285a87591745174a154a75374539172907292719071407154a082a051a021a0a310431074ba82a540a57285a87591a4a154a753917254a082a051a021a0a250a130a310))).map Grid.toRows)
private def box11986_10_gram44_run0 : Option (Grid 12) := box11986_10_gram44_run0Rows.map Grid.ofRows
private theorem box11986_10_gram44_run0_eq : (box11986_10_gram43_left.bind (run row11986Orientation.signs 32 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a84297b29640a57285a8754375b1a491745174a1547183a753745381539172907292719071407154a082a051a021a0b970b470a310431074bab0a840a57285a87591745174a154a75374539172907292719071407154a082a051a021a0a310431074ba82a540a57285a87591a4a154a753917254a082a051a021a0a250a130a310)) = box11986_10_gram44_run0 := by decide +kernel

private def box11986_10_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram44_run0.bind (run row11986Orientation.signs 32 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a84297b29640a57285a8754375b1a491745174a1547183a753745381539172907292719071407154a082a051a021a0b970b470a310431074bab0a840a57285a875))).map Grid.toRows)
private def box11986_10_gram44_run32 : Option (Grid 12) := box11986_10_gram44_run32Rows.map Grid.ofRows
private theorem box11986_10_gram44_run32_eq : (box11986_10_gram44_run0.bind (run row11986Orientation.signs 32 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a84297b29640a57285a8754375b1a491745174a1547183a753745381539172907292719071407154a082a051a021a0b970b470a310431074bab0a840a57285a875)) = box11986_10_gram44_run32 := by decide +kernel

private def box11986_10_gram44_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram44_run32.bind (run row11986Orientation.signs 30 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a8))).map Grid.toRows)
private def box11986_10_gram44_run64 : Option (Grid 12) := box11986_10_gram44_run64Rows.map Grid.ofRows
private theorem box11986_10_gram44_run64_eq : (box11986_10_gram44_run32.bind (run row11986Orientation.signs 30 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a8)) = box11986_10_gram44_run64 := by decide +kernel

private theorem box11986_10_gram44_run : box11986_10_gram43_left.bind (run row11986Orientation.signs 94 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a84297b29640a57285a8754375b1a491745174a1547183a753745381539172907292719071407154a082a051a021a0b970b470a310431074bab0a840a57285a87591745174a154a75374539172907292719071407154a082a051a021a0a310431074ba82a540a57285a87591a4a154a753917254a082a051a021a0a250a130a310) = box11986_10_gram44_run64 :=
  run_from_eq row11986Orientation.signs 32 62 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a84297b29640a57285a8754375b1a491745174a1547183a753745381539172907292719071407154a082a051a021a0b970b470a310431074bab0a840a57285a87591745174a154a75374539172907292719071407154a082a051a021a0a310431074ba82a540a57285a87591a4a154a753917254a082a051a021a0a250a130a310 box11986_10_gram44_run0_eq (run_from_eq row11986Orientation.signs 32 30 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a84297b29640a57285a8754375b1a491745174a1547183a753745381539172907292719071407154a082a051a021a0b970b470a310431074bab0a840a57285a875 box11986_10_gram44_run32_eq (box11986_10_gram44_run64_eq))

def box11986_10_gram44 : Tree 12 := .close 94 0x745272b1742154a042a021a0a24042b7b29640a57285b1a4a154718374538153b172b962b2719271407154a082a051a021a0b970b470431074bab0a84297b29640a57285a8754375b1a491745174a1547183a753745381539172907292719071407154a082a051a021a0b970b470a310431074bab0a840a57285a87591745174a154a75374539172907292719071407154a082a051a021a0a310431074ba82a540a57285a87591a4a154a753917254a082a051a021a0a250a130a310
private theorem box11986_10_gram44_checked : box11986_10_gram44.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram44_run (by decide +kernel)

private def box11986_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram43_right.bind (run row11986Orientation.signs 32 0x542042b74297b29672a540a554a3a7537453b962b27192714071704121a0b970a310431074bab0a8b29640a57285a875b1a490849174b074a1547183a75384537453815391729072407154a082a051a021a0b970b870b470a340a140431084ba74bab0a890a882a540a57285a87590849274a7538453745354a082a042a0a250a130a3104310))).map Grid.toRows)
private def box11986_10_gram45_run0 : Option (Grid 12) := box11986_10_gram45_run0Rows.map Grid.ofRows
private theorem box11986_10_gram45_run0_eq : (box11986_10_gram43_right.bind (run row11986Orientation.signs 32 0x542042b74297b29672a540a554a3a7537453b962b27192714071704121a0b970a310431074bab0a8b29640a57285a875b1a490849174b074a1547183a75384537453815391729072407154a082a051a021a0b970b870b470a340a140431084ba74bab0a890a882a540a57285a87590849274a7538453745354a082a042a0a250a130a3104310)) = box11986_10_gram45_run0 := by decide +kernel

private def box11986_10_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram45_run0.bind (run row11986Orientation.signs 32 0x542042b74297b29672a540a554a3a7537453b962b27192714071704121a0b970a310431074bab0a8b29640a57285a875b1a490849174b074a1547183a7538453745381539172))).map Grid.toRows)
private def box11986_10_gram45_run32 : Option (Grid 12) := box11986_10_gram45_run32Rows.map Grid.ofRows
private theorem box11986_10_gram45_run32_eq : (box11986_10_gram45_run0.bind (run row11986Orientation.signs 32 0x542042b74297b29672a540a554a3a7537453b962b27192714071704121a0b970a310431074bab0a8b29640a57285a875b1a490849174b074a1547183a7538453745381539172)) = box11986_10_gram45_run32 := by decide +kernel

private def box11986_10_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram45_run32.bind (run row11986Orientation.signs 3 0x542042b74297))).map Grid.toRows)
private def box11986_10_gram45_run64 : Option (Grid 12) := box11986_10_gram45_run64Rows.map Grid.ofRows
private theorem box11986_10_gram45_run64_eq : (box11986_10_gram45_run32.bind (run row11986Orientation.signs 3 0x542042b74297)) = box11986_10_gram45_run64 := by decide +kernel

private theorem box11986_10_gram45_run : box11986_10_gram43_right.bind (run row11986Orientation.signs 67 0x542042b74297b29672a540a554a3a7537453b962b27192714071704121a0b970a310431074bab0a8b29640a57285a875b1a490849174b074a1547183a75384537453815391729072407154a082a051a021a0b970b870b470a340a140431084ba74bab0a890a882a540a57285a87590849274a7538453745354a082a042a0a250a130a3104310) = box11986_10_gram45_run64 :=
  run_from_eq row11986Orientation.signs 32 35 0x542042b74297b29672a540a554a3a7537453b962b27192714071704121a0b970a310431074bab0a8b29640a57285a875b1a490849174b074a1547183a75384537453815391729072407154a082a051a021a0b970b870b470a340a140431084ba74bab0a890a882a540a57285a87590849274a7538453745354a082a042a0a250a130a3104310 box11986_10_gram45_run0_eq (run_from_eq row11986Orientation.signs 32 3 0x542042b74297b29672a540a554a3a7537453b962b27192714071704121a0b970a310431074bab0a8b29640a57285a875b1a490849174b074a1547183a7538453745381539172 box11986_10_gram45_run32_eq (box11986_10_gram45_run64_eq))

def box11986_10_gram45 : Tree 12 := .close 67 0x542042b74297b29672a540a554a3a7537453b962b27192714071704121a0b970a310431074bab0a8b29640a57285a875b1a490849174b074a1547183a75384537453815391729072407154a082a051a021a0b970b870b470a340a140431084ba74bab0a890a882a540a57285a87590849274a7538453745354a082a042a0a250a130a3104310
private theorem box11986_10_gram45_checked : box11986_10_gram45.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram45_run (by decide +kernel)

def box11986_10_gram43 : Tree 12 := .split 51 0x84baa15454a040a554a0407174ba40a554a0b47040a57453407154a0431074ba4071b47074bab47074ba74534031b48074104310b0a840a5a875a3757483a75384539071403154a0a7808170431082a542a540a5705391729271403154a021a0a25051304310 0 10 (144345597259223) box11986_10_gram44 box11986_10_gram45
private theorem box11986_10_gram43_checked : box11986_10_gram43.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram43_run box11986_10_gram43_left_eq box11986_10_gram43_right_eq box11986_10_gram44_checked box11986_10_gram45_checked

def box11986_10_gram41 : Tree 12 := .split 14 0x40a5403154a043104031431040a5403154a0431040a5904154a0a310 0 5 (120692963312988) box11986_10_gram42 box11986_10_gram43
private theorem box11986_10_gram41_checked : box11986_10_gram41.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram41_run box11986_10_gram41_left_eq box11986_10_gram41_right_eq box11986_10_gram42_checked box11986_10_gram43_checked

private def box11986_10_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram40_right.bind (run row11986Orientation.signs 32 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a75381534071704151a0a310431074ba40a5a375a15454a3a783403151a0b4808140a310431040a5a15454a38453745381439043403151a0a310431040a5a15454a3403151a0a310431084ba40a5a15454a3403151a0b480a310431040a5a15454a3845340317410431040a554a37483845340314310b0a840a59041403154a051a0a250a3104310))).map Grid.toRows)
private def box11986_10_gram46_run0 : Option (Grid 12) := box11986_10_gram46_run0Rows.map Grid.ofRows
private theorem box11986_10_gram46_run0_eq : (box11986_10_gram40_right.bind (run row11986Orientation.signs 32 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a75381534071704151a0a310431074ba40a5a375a15454a3a783403151a0b4808140a310431040a5a15454a38453745381439043403151a0a310431040a5a15454a3403151a0a310431084ba40a5a15454a3403151a0b480a310431040a5a15454a3845340317410431040a554a37483845340314310b0a840a59041403154a051a0a250a3104310)) = box11986_10_gram46_run0 := by decide +kernel

private def box11986_10_gram46_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram46_run0.bind (run row11986Orientation.signs 32 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a75381534071704151a0a310431074ba40a5a375a15454a3a783403151a0b4808140a310431040a5a15454a38453745381439043403151a0a310431040a5a15454a3403151a0a310))).map Grid.toRows)
private def box11986_10_gram46_run32 : Option (Grid 12) := box11986_10_gram46_run32Rows.map Grid.ofRows
private theorem box11986_10_gram46_run32_eq : (box11986_10_gram46_run0.bind (run row11986Orientation.signs 32 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a75381534071704151a0a310431074ba40a5a375a15454a3a783403151a0b4808140a310431040a5a15454a38453745381439043403151a0a310431040a5a15454a3403151a0a310)) = box11986_10_gram46_run32 := by decide +kernel

private def box11986_10_gram46_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram46_run32.bind (run row11986Orientation.signs 32 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a753815340717041))).map Grid.toRows)
private def box11986_10_gram46_run64 : Option (Grid 12) := box11986_10_gram46_run64Rows.map Grid.ofRows
private theorem box11986_10_gram46_run64_eq : (box11986_10_gram46_run32.bind (run row11986Orientation.signs 32 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a753815340717041)) = box11986_10_gram46_run64 := by decide +kernel

private def box11986_10_gram46_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram46_run64.bind (run row11986Orientation.signs 32 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a490849174))).map Grid.toRows)
private def box11986_10_gram46_run96 : Option (Grid 12) := box11986_10_gram46_run96Rows.map Grid.ofRows
private theorem box11986_10_gram46_run96_eq : (box11986_10_gram46_run64.bind (run row11986Orientation.signs 32 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a490849174)) = box11986_10_gram46_run96 := by decide +kernel

private def box11986_10_gram46_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram46_run96.bind (run row11986Orientation.signs 15 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574))).map Grid.toRows)
private def box11986_10_gram46_run128 : Option (Grid 12) := box11986_10_gram46_run128Rows.map Grid.ofRows
private theorem box11986_10_gram46_run128_eq : (box11986_10_gram46_run96.bind (run row11986Orientation.signs 15 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574)) = box11986_10_gram46_run128 := by decide +kernel

private theorem box11986_10_gram46_run : box11986_10_gram40_right.bind (run row11986Orientation.signs 143 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a75381534071704151a0a310431074ba40a5a375a15454a3a783403151a0b4808140a310431040a5a15454a38453745381439043403151a0a310431040a5a15454a3403151a0a310431084ba40a5a15454a3403151a0b480a310431040a5a15454a3845340317410431040a554a37483845340314310b0a840a59041403154a051a0a250a3104310) = box11986_10_gram46_run128 :=
  run_from_eq row11986Orientation.signs 32 111 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a75381534071704151a0a310431074ba40a5a375a15454a3a783403151a0b4808140a310431040a5a15454a38453745381439043403151a0a310431040a5a15454a3403151a0a310431084ba40a5a15454a3403151a0b480a310431040a5a15454a3845340317410431040a554a37483845340314310b0a840a59041403154a051a0a250a3104310 box11986_10_gram46_run0_eq (run_from_eq row11986Orientation.signs 32 79 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a75381534071704151a0a310431074ba40a5a375a15454a3a783403151a0b4808140a310431040a5a15454a38453745381439043403151a0a310431040a5a15454a3403151a0a310 box11986_10_gram46_run32_eq (run_from_eq row11986Orientation.signs 32 47 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a753815340717041 box11986_10_gram46_run64_eq (run_from_eq row11986Orientation.signs 32 15 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a490849174 box11986_10_gram46_run96_eq (box11986_10_gram46_run128_eq))))

def box11986_10_gram46 : Tree 12 := .close 143 0x504242714071704174b021a050bab0a842b7b29640a5a875a7b450a4b574b074a154718354737453815380437043b571927140717041b970b870b470b1702170a1405140b1204310421084ba74bab0a8b5a740a5a875b1a450a4908491745174b0749074a15454a37183a7538453745381538043907292714071704151a021a0a310431084ba74bab0a840a5a875a375a15454a37183a75381534071704151a0a310431074ba40a5a375a15454a3a783403151a0b4808140a310431040a5a15454a38453745381439043403151a0a310431040a5a15454a3403151a0a310431084ba40a5a15454a3403151a0b480a310431040a5a15454a3845340317410431040a554a37483845340314310b0a840a59041403154a051a0a250a3104310
private theorem box11986_10_gram46_checked : box11986_10_gram46.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram40_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram46_run (by decide +kernel)

def box11986_10_gram40 : Tree 12 := .split 18 0x40a5403154a0431040a5403154a0431040a5403154a043104031431040a554a04031a150 0 10 (153417894524302) box11986_10_gram41 box11986_10_gram46
private theorem box11986_10_gram40_checked : box11986_10_gram40.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram39_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram40_run box11986_10_gram40_left_eq box11986_10_gram40_right_eq box11986_10_gram41_checked box11986_10_gram46_checked

private def box11986_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram39_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_10_gram47_run0 : Option (Grid 12) := box11986_10_gram47_run0Rows.map Grid.ofRows
private theorem box11986_10_gram47_run0_eq : (box11986_10_gram39_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_10_gram47_run0 := by decide +kernel

private theorem box11986_10_gram47_run : box11986_10_gram39_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_10_gram47_run0 :=
  box11986_10_gram47_run0_eq

def box11986_10_gram47 : Tree 12 := .close 1 0x5130
private theorem box11986_10_gram47_checked : box11986_10_gram47.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram39_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram47_run (by decide +kernel)

def box11986_10_gram39 : Tree 12 := .split 0 0x0 0 5 (137957681552585) box11986_10_gram40 box11986_10_gram47
private theorem box11986_10_gram39_checked : box11986_10_gram39.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram38_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram39_run box11986_10_gram39_left_eq box11986_10_gram39_right_eq box11986_10_gram40_checked box11986_10_gram47_checked

private def box11986_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram38_right.bind (run row11986Orientation.signs 5 0x403143104031b0a840a5))).map Grid.toRows)
private def box11986_10_gram48_run0 : Option (Grid 12) := box11986_10_gram48_run0Rows.map Grid.ofRows
private theorem box11986_10_gram48_run0_eq : (box11986_10_gram38_right.bind (run row11986Orientation.signs 5 0x403143104031b0a840a5)) = box11986_10_gram48_run0 := by decide +kernel

private theorem box11986_10_gram48_run : box11986_10_gram38_right.bind (run row11986Orientation.signs 5 0x403143104031b0a840a5) = box11986_10_gram48_run0 :=
  box11986_10_gram48_run0_eq

private def box11986_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram48_run0 0 0 0 5 (137957681552585) false).map Grid.toRows)
private def box11986_10_gram48_left : Option (Grid 12) := box11986_10_gram48_leftRows.map Grid.ofRows
private theorem box11986_10_gram48_left_eq : splitChild? row11986Orientation.signs box11986_10_gram48_run0 0 0 0 5 (137957681552585) false = box11986_10_gram48_left := by decide +kernel

private def box11986_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram48_run0 0 0 0 5 (137957681552585) true).map Grid.toRows)
private def box11986_10_gram48_right : Option (Grid 12) := box11986_10_gram48_rightRows.map Grid.ofRows
private theorem box11986_10_gram48_right_eq : splitChild? row11986Orientation.signs box11986_10_gram48_run0 0 0 0 5 (137957681552585) true = box11986_10_gram48_right := by decide +kernel

private def box11986_10_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram48_left.bind (run row11986Orientation.signs 32 0x84ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310))).map Grid.toRows)
private def box11986_10_gram49_run0 : Option (Grid 12) := box11986_10_gram49_run0Rows.map Grid.ofRows
private theorem box11986_10_gram49_run0_eq : (box11986_10_gram48_left.bind (run row11986Orientation.signs 32 0x84ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310)) = box11986_10_gram49_run0 := by decide +kernel

private def box11986_10_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram49_run0.bind (run row11986Orientation.signs 30 0x84ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a5))).map Grid.toRows)
private def box11986_10_gram49_run32 : Option (Grid 12) := box11986_10_gram49_run32Rows.map Grid.ofRows
private theorem box11986_10_gram49_run32_eq : (box11986_10_gram49_run0.bind (run row11986Orientation.signs 30 0x84ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a5)) = box11986_10_gram49_run32 := by decide +kernel

private theorem box11986_10_gram49_run : box11986_10_gram48_left.bind (run row11986Orientation.signs 62 0x84ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310) = box11986_10_gram49_run32 :=
  run_from_eq row11986Orientation.signs 32 30 0x84ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310 box11986_10_gram49_run0_eq (box11986_10_gram49_run32_eq)

private def box11986_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram49_run32 0 0 0 10 (189707083584616) false).map Grid.toRows)
private def box11986_10_gram49_left : Option (Grid 12) := box11986_10_gram49_leftRows.map Grid.ofRows
private theorem box11986_10_gram49_left_eq : splitChild? row11986Orientation.signs box11986_10_gram49_run32 0 0 0 10 (189707083584616) false = box11986_10_gram49_left := by decide +kernel

private def box11986_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11986Orientation.signs box11986_10_gram49_run32 0 0 0 10 (189707083584616) true).map Grid.toRows)
private def box11986_10_gram49_right : Option (Grid 12) := box11986_10_gram49_rightRows.map Grid.ofRows
private theorem box11986_10_gram49_right_eq : splitChild? row11986Orientation.signs box11986_10_gram49_run32 0 0 0 10 (189707083584616) true = box11986_10_gram49_right := by decide +kernel

private def box11986_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram49_left.bind (run row11986Orientation.signs 32 0x704174b0b470741074bab0a840a550a4b08454a3a7837083845380434031a310431084ba40a550a4a15454a3403151a0b480a140a310431040a5a15454a3403151a0a3104310b0a840a5a15454a3403154a051a0a3104310))).map Grid.toRows)
private def box11986_10_gram50_run0 : Option (Grid 12) := box11986_10_gram50_run0Rows.map Grid.ofRows
private theorem box11986_10_gram50_run0_eq : (box11986_10_gram49_left.bind (run row11986Orientation.signs 32 0x704174b0b470741074bab0a840a550a4b08454a3a7837083845380434031a310431084ba40a550a4a15454a3403151a0b480a140a310431040a5a15454a3403151a0a3104310b0a840a5a15454a3403154a051a0a3104310)) = box11986_10_gram50_run0 := by decide +kernel

private def box11986_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram50_run0.bind (run row11986Orientation.signs 12 0x704174b0b470741074bab0a840a550a4b08454a3a7837083))).map Grid.toRows)
private def box11986_10_gram50_run32 : Option (Grid 12) := box11986_10_gram50_run32Rows.map Grid.ofRows
private theorem box11986_10_gram50_run32_eq : (box11986_10_gram50_run0.bind (run row11986Orientation.signs 12 0x704174b0b470741074bab0a840a550a4b08454a3a7837083)) = box11986_10_gram50_run32 := by decide +kernel

private theorem box11986_10_gram50_run : box11986_10_gram49_left.bind (run row11986Orientation.signs 44 0x704174b0b470741074bab0a840a550a4b08454a3a7837083845380434031a310431084ba40a550a4a15454a3403151a0b480a140a310431040a5a15454a3403151a0a3104310b0a840a5a15454a3403154a051a0a3104310) = box11986_10_gram50_run32 :=
  run_from_eq row11986Orientation.signs 32 12 0x704174b0b470741074bab0a840a550a4b08454a3a7837083845380434031a310431084ba40a550a4a15454a3403151a0b480a140a310431040a5a15454a3403151a0a3104310b0a840a5a15454a3403154a051a0a3104310 box11986_10_gram50_run0_eq (box11986_10_gram50_run32_eq)

def box11986_10_gram50 : Tree 12 := .close 44 0x704174b0b470741074bab0a840a550a4b08454a3a7837083845380434031a310431084ba40a550a4a15454a3403151a0b480a140a310431040a5a15454a3403151a0a3104310b0a840a5a15454a3403154a051a0a3104310
private theorem box11986_10_gram50_checked : box11986_10_gram50.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box11986_10_gram50_run (by decide +kernel)

private def box11986_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram49_right.bind (run row11986Orientation.signs 23 0xa5405430431040a550a454834031431084ba40a554a34031b480a310431084bab0a840a584534031b480a1504310))).map Grid.toRows)
private def box11986_10_gram51_run0 : Option (Grid 12) := box11986_10_gram51_run0Rows.map Grid.ofRows
private theorem box11986_10_gram51_run0_eq : (box11986_10_gram49_right.bind (run row11986Orientation.signs 23 0xa5405430431040a550a454834031431084ba40a554a34031b480a310431084bab0a840a584534031b480a1504310)) = box11986_10_gram51_run0 := by decide +kernel

private theorem box11986_10_gram51_run : box11986_10_gram49_right.bind (run row11986Orientation.signs 23 0xa5405430431040a550a454834031431084ba40a554a34031b480a310431084bab0a840a584534031b480a1504310) = box11986_10_gram51_run0 :=
  box11986_10_gram51_run0_eq

def box11986_10_gram51 : Tree 12 := .close 23 0xa5405430431040a550a454834031431084ba40a554a34031b480a310431084bab0a840a584534031b480a1504310
private theorem box11986_10_gram51_checked : box11986_10_gram51.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram51_run (by decide +kernel)

def box11986_10_gram49 : Tree 12 := .split 62 0x84ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431084ba54ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba40a584534031b480431054ba84534031b4804310845340314310403143104031431040a54031a1504310 0 10 (189707083584616) box11986_10_gram50 box11986_10_gram51
private theorem box11986_10_gram49_checked : box11986_10_gram49.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box11986_10_gram49_run box11986_10_gram49_left_eq box11986_10_gram49_right_eq box11986_10_gram50_checked box11986_10_gram51_checked

private def box11986_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11986_10_gram48_right.bind (run row11986Orientation.signs 1 0x5130))).map Grid.toRows)
private def box11986_10_gram52_run0 : Option (Grid 12) := box11986_10_gram52_run0Rows.map Grid.ofRows
private theorem box11986_10_gram52_run0_eq : (box11986_10_gram48_right.bind (run row11986Orientation.signs 1 0x5130)) = box11986_10_gram52_run0 := by decide +kernel

private theorem box11986_10_gram52_run : box11986_10_gram48_right.bind (run row11986Orientation.signs 1 0x5130) = box11986_10_gram52_run0 :=
  box11986_10_gram52_run0_eq

def box11986_10_gram52 : Tree 12 := .close 1 0x5130
private theorem box11986_10_gram52_checked : box11986_10_gram52.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box11986_10_gram52_run (by decide +kernel)

def box11986_10_gram48 : Tree 12 := .split 5 0x403143104031b0a840a5 0 5 (137957681552585) box11986_10_gram49 box11986_10_gram52
private theorem box11986_10_gram48_checked : box11986_10_gram48.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram38_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram48_run box11986_10_gram48_left_eq box11986_10_gram48_right_eq box11986_10_gram49_checked box11986_10_gram52_checked

def box11986_10_gram38 : Tree 12 := .split 0 0x0 0 10 (171562489054459) box11986_10_gram39 box11986_10_gram48
theorem box11986_10_gram38_checked : box11986_10_gram38.checkToFrom row11986Orientation.signs (fun _ => false) box11986_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box11986_10_gram38_run box11986_10_gram38_left_eq box11986_10_gram38_right_eq box11986_10_gram39_checked box11986_10_gram48_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
