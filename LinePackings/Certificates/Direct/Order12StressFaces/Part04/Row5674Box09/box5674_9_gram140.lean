module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part04.Row5674Box09.Bounds

/-! # Gram checks for row 5674 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box5674_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram72_right.bind (run row5674Orientation.signs 8 0x329693212130329693212130329691629321))).map Grid.toRows)
private def box5674_9_gram140_run0 : Option (Grid 12) := box5674_9_gram140_run0Rows.map Grid.ofRows
private theorem box5674_9_gram140_run0_eq : (box5674_9_gram72_right.bind (run row5674Orientation.signs 8 0x329693212130329693212130329691629321)) = box5674_9_gram140_run0 := by decide +kernel

private def box5674_9_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram140_run0.bind (run row5674Orientation.signs 1 0x3296))).map Grid.toRows)
private def box5674_9_gram140_run8 : Option (Grid 12) := box5674_9_gram140_run8Rows.map Grid.ofRows
private theorem box5674_9_gram140_run8_eq : (box5674_9_gram140_run0.bind (run row5674Orientation.signs 1 0x3296)) = box5674_9_gram140_run8 := by decide +kernel

private theorem box5674_9_gram140_run : box5674_9_gram72_right.bind (run row5674Orientation.signs 9 0x329693212130329693212130329691629321) = box5674_9_gram140_run8 :=
  run_from_eq row5674Orientation.signs 8 1 0x329693212130329693212130329691629321 box5674_9_gram140_run0_eq (box5674_9_gram140_run8_eq)

private def box5674_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram140_run8 0 0 7 9 (-69358615698396) false).map Grid.toRows)
private def box5674_9_gram140_left : Option (Grid 12) := box5674_9_gram140_leftRows.map Grid.ofRows
private theorem box5674_9_gram140_left_eq : splitChild? row5674Orientation.signs box5674_9_gram140_run8 0 0 7 9 (-69358615698396) false = box5674_9_gram140_left := by decide +kernel

private def box5674_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram140_run8 0 0 7 9 (-69358615698396) true).map Grid.toRows)
private def box5674_9_gram140_right : Option (Grid 12) := box5674_9_gram140_rightRows.map Grid.ofRows
private theorem box5674_9_gram140_right_eq : splitChild? row5674Orientation.signs box5674_9_gram140_run8 0 0 7 9 (-69358615698396) true = box5674_9_gram140_right := by decide +kernel

private def box5674_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram140_left.bind (run row5674Orientation.signs 8 0x3296b293932121303210329693629321213032103296916293212130321032969321213032103296932121303210))).map Grid.toRows)
private def box5674_9_gram141_run0 : Option (Grid 12) := box5674_9_gram141_run0Rows.map Grid.ofRows
private theorem box5674_9_gram141_run0_eq : (box5674_9_gram140_left.bind (run row5674Orientation.signs 8 0x3296b293932121303210329693629321213032103296916293212130321032969321213032103296932121303210)) = box5674_9_gram141_run0 := by decide +kernel

private def box5674_9_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram141_run0.bind (run row5674Orientation.signs 8 0x3296b2939321213032103296936293212130321032969162932121303210))).map Grid.toRows)
private def box5674_9_gram141_run8 : Option (Grid 12) := box5674_9_gram141_run8Rows.map Grid.ofRows
private theorem box5674_9_gram141_run8_eq : (box5674_9_gram141_run0.bind (run row5674Orientation.signs 8 0x3296b2939321213032103296936293212130321032969162932121303210)) = box5674_9_gram141_run8 := by decide +kernel

private def box5674_9_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram141_run8.bind (run row5674Orientation.signs 7 0x3296b29393212130321032969362))).map Grid.toRows)
private def box5674_9_gram141_run16 : Option (Grid 12) := box5674_9_gram141_run16Rows.map Grid.ofRows
private theorem box5674_9_gram141_run16_eq : (box5674_9_gram141_run8.bind (run row5674Orientation.signs 7 0x3296b29393212130321032969362)) = box5674_9_gram141_run16 := by decide +kernel

private theorem box5674_9_gram141_run : box5674_9_gram140_left.bind (run row5674Orientation.signs 23 0x3296b293932121303210329693629321213032103296916293212130321032969321213032103296932121303210) = box5674_9_gram141_run16 :=
  run_from_eq row5674Orientation.signs 8 15 0x3296b293932121303210329693629321213032103296916293212130321032969321213032103296932121303210 box5674_9_gram141_run0_eq (run_from_eq row5674Orientation.signs 8 7 0x3296b2939321213032103296936293212130321032969162932121303210 box5674_9_gram141_run8_eq (box5674_9_gram141_run16_eq))

private def box5674_9_gram141_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram141_run16 0 0 3 9 (-97250515243859) false).map Grid.toRows)
private def box5674_9_gram141_left : Option (Grid 12) := box5674_9_gram141_leftRows.map Grid.ofRows
private theorem box5674_9_gram141_left_eq : splitChild? row5674Orientation.signs box5674_9_gram141_run16 0 0 3 9 (-97250515243859) false = box5674_9_gram141_left := by decide +kernel

private def box5674_9_gram141_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram141_run16 0 0 3 9 (-97250515243859) true).map Grid.toRows)
private def box5674_9_gram141_right : Option (Grid 12) := box5674_9_gram141_rightRows.map Grid.ofRows
private theorem box5674_9_gram141_right_eq : splitChild? row5674Orientation.signs box5674_9_gram141_run16 0 0 3 9 (-97250515243859) true = box5674_9_gram141_right := by decide +kernel

private def box5674_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram141_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram142_run0 : Option (Grid 12) := box5674_9_gram142_run0Rows.map Grid.ofRows
private theorem box5674_9_gram142_run0_eq : (box5674_9_gram141_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram142_run0 := by decide +kernel

private theorem box5674_9_gram142_run : box5674_9_gram141_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram142_run0 :=
  box5674_9_gram142_run0_eq

def box5674_9_gram142 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram142_checked : box5674_9_gram142.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram141_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram142_run (by decide +kernel)

private def box5674_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram141_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261213053203210a39795b653963296b2939263936291625062b932603221303210))).map Grid.toRows)
private def box5674_9_gram143_run0 : Option (Grid 12) := box5674_9_gram143_run0Rows.map Grid.ofRows
private theorem box5674_9_gram143_run0_eq : (box5674_9_gram141_right.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261213053203210a39795b653963296b2939263936291625062b932603221303210)) = box5674_9_gram143_run0 := by decide +kernel

private def box5674_9_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram143_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261213053203210a39795b653963296b293))).map Grid.toRows)
private def box5674_9_gram143_run8 : Option (Grid 12) := box5674_9_gram143_run8Rows.map Grid.ofRows
private theorem box5674_9_gram143_run8_eq : (box5674_9_gram143_run0.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261213053203210a39795b653963296b293)) = box5674_9_gram143_run8 := by decide +kernel

private def box5674_9_gram143_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram143_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261))).map Grid.toRows)
private def box5674_9_gram143_run16 : Option (Grid 12) := box5674_9_gram143_run16Rows.map Grid.ofRows
private theorem box5674_9_gram143_run16_eq : (box5674_9_gram143_run8.bind (run row5674Orientation.signs 8 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261)) = box5674_9_gram143_run16 := by decide +kernel

private def box5674_9_gram143_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram143_run16.bind (run row5674Orientation.signs 5 0x72a5a29595b3a2b3ba93))).map Grid.toRows)
private def box5674_9_gram143_run24 : Option (Grid 12) := box5674_9_gram143_run24Rows.map Grid.ofRows
private theorem box5674_9_gram143_run24_eq : (box5674_9_gram143_run16.bind (run row5674Orientation.signs 5 0x72a5a29595b3a2b3ba93)) = box5674_9_gram143_run24 := by decide +kernel

private theorem box5674_9_gram143_run : box5674_9_gram141_right.bind (run row5674Orientation.signs 29 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261213053203210a39795b653963296b2939263936291625062b932603221303210) = box5674_9_gram143_run24 :=
  run_from_eq row5674Orientation.signs 8 21 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261213053203210a39795b653963296b2939263936291625062b932603221303210 box5674_9_gram143_run0_eq (run_from_eq row5674Orientation.signs 8 13 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261213053203210a39795b653963296b293 box5674_9_gram143_run8_eq (run_from_eq row5674Orientation.signs 8 5 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261 box5674_9_gram143_run16_eq (box5674_9_gram143_run24_eq)))

def box5674_9_gram143 : Tree 12 := .close 29 0x72a5a29595b3a2b3ba937593b2937293926353b29362b9329261213053203210a39795b653963296b2939263936291625062b932603221303210
private theorem box5674_9_gram143_checked : box5674_9_gram143.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram141_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram143_run (by decide +kernel)

def box5674_9_gram141 : Tree 12 := .split 23 0x3296b293932121303210329693629321213032103296916293212130321032969321213032103296932121303210 3 9 (-97250515243859) box5674_9_gram142 box5674_9_gram143
private theorem box5674_9_gram141_checked : box5674_9_gram141.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram140_left = true :=
  Tree.checkToFrom_split_eq box5674_9_gram141_run box5674_9_gram141_left_eq box5674_9_gram141_right_eq box5674_9_gram142_checked box5674_9_gram143_checked

private def box5674_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram140_right.bind (run row5674Orientation.signs 8 0x32967693b2939362932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210))).map Grid.toRows)
private def box5674_9_gram144_run0 : Option (Grid 12) := box5674_9_gram144_run0Rows.map Grid.ofRows
private theorem box5674_9_gram144_run0_eq : (box5674_9_gram140_right.bind (run row5674Orientation.signs 8 0x32967693b2939362932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210)) = box5674_9_gram144_run0 := by decide +kernel

private def box5674_9_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_run0.bind (run row5674Orientation.signs 8 0x32967693b29393629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_9_gram144_run8 : Option (Grid 12) := box5674_9_gram144_run8Rows.map Grid.ofRows
private theorem box5674_9_gram144_run8_eq : (box5674_9_gram144_run0.bind (run row5674Orientation.signs 8 0x32967693b29393629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_9_gram144_run8 := by decide +kernel

private def box5674_9_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_run8.bind (run row5674Orientation.signs 8 0x32967693b293936293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_9_gram144_run16 : Option (Grid 12) := box5674_9_gram144_run16Rows.map Grid.ofRows
private theorem box5674_9_gram144_run16_eq : (box5674_9_gram144_run8.bind (run row5674Orientation.signs 8 0x32967693b293936293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296916293212130)) = box5674_9_gram144_run16 := by decide +kernel

private def box5674_9_gram144_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_run16.bind (run row5674Orientation.signs 8 0x32967693b2939362932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296))).map Grid.toRows)
private def box5674_9_gram144_run24 : Option (Grid 12) := box5674_9_gram144_run24Rows.map Grid.ofRows
private theorem box5674_9_gram144_run24_eq : (box5674_9_gram144_run16.bind (run row5674Orientation.signs 8 0x32967693b2939362932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296)) = box5674_9_gram144_run24 := by decide +kernel

private def box5674_9_gram144_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_run24.bind (run row5674Orientation.signs 8 0x32967693b29393629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162))).map Grid.toRows)
private def box5674_9_gram144_run32 : Option (Grid 12) := box5674_9_gram144_run32Rows.map Grid.ofRows
private theorem box5674_9_gram144_run32_eq : (box5674_9_gram144_run24.bind (run row5674Orientation.signs 8 0x32967693b29393629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162)) = box5674_9_gram144_run32 := by decide +kernel

private def box5674_9_gram144_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_run32.bind (run row5674Orientation.signs 8 0x32967693b293936293212130321032969162932121303210329691629321213032103296916293212130))).map Grid.toRows)
private def box5674_9_gram144_run40 : Option (Grid 12) := box5674_9_gram144_run40Rows.map Grid.ofRows
private theorem box5674_9_gram144_run40_eq : (box5674_9_gram144_run32.bind (run row5674Orientation.signs 8 0x32967693b293936293212130321032969162932121303210329691629321213032103296916293212130)) = box5674_9_gram144_run40 := by decide +kernel

private def box5674_9_gram144_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_run40.bind (run row5674Orientation.signs 8 0x32967693b2939362932121303210329691629321213032103296))).map Grid.toRows)
private def box5674_9_gram144_run48 : Option (Grid 12) := box5674_9_gram144_run48Rows.map Grid.ofRows
private theorem box5674_9_gram144_run48_eq : (box5674_9_gram144_run40.bind (run row5674Orientation.signs 8 0x32967693b2939362932121303210329691629321213032103296)) = box5674_9_gram144_run48 := by decide +kernel

private def box5674_9_gram144_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_run48.bind (run row5674Orientation.signs 5 0x32967693b29393629321))).map Grid.toRows)
private def box5674_9_gram144_run56 : Option (Grid 12) := box5674_9_gram144_run56Rows.map Grid.ofRows
private theorem box5674_9_gram144_run56_eq : (box5674_9_gram144_run48.bind (run row5674Orientation.signs 5 0x32967693b29393629321)) = box5674_9_gram144_run56 := by decide +kernel

private theorem box5674_9_gram144_run : box5674_9_gram140_right.bind (run row5674Orientation.signs 61 0x32967693b2939362932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210) = box5674_9_gram144_run56 :=
  run_from_eq row5674Orientation.signs 8 53 0x32967693b2939362932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 box5674_9_gram144_run0_eq (run_from_eq row5674Orientation.signs 8 45 0x32967693b29393629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329693212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_9_gram144_run8_eq (run_from_eq row5674Orientation.signs 8 37 0x32967693b293936293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296932121303210329691629321213032103296916293212130 box5674_9_gram144_run16_eq (run_from_eq row5674Orientation.signs 8 29 0x32967693b2939362932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296 box5674_9_gram144_run24_eq (run_from_eq row5674Orientation.signs 8 21 0x32967693b29393629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162 box5674_9_gram144_run32_eq (run_from_eq row5674Orientation.signs 8 13 0x32967693b293936293212130321032969162932121303210329691629321213032103296916293212130 box5674_9_gram144_run40_eq (run_from_eq row5674Orientation.signs 8 5 0x32967693b2939362932121303210329691629321213032103296 box5674_9_gram144_run48_eq (box5674_9_gram144_run56_eq)))))))

private def box5674_9_gram144_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram144_run56 0 0 3 9 (-97250515243859) false).map Grid.toRows)
private def box5674_9_gram144_left : Option (Grid 12) := box5674_9_gram144_leftRows.map Grid.ofRows
private theorem box5674_9_gram144_left_eq : splitChild? row5674Orientation.signs box5674_9_gram144_run56 0 0 3 9 (-97250515243859) false = box5674_9_gram144_left := by decide +kernel

private def box5674_9_gram144_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row5674Orientation.signs box5674_9_gram144_run56 0 0 3 9 (-97250515243859) true).map Grid.toRows)
private def box5674_9_gram144_right : Option (Grid 12) := box5674_9_gram144_rightRows.map Grid.ofRows
private theorem box5674_9_gram144_right_eq : splitChild? row5674Orientation.signs box5674_9_gram144_run56 0 0 3 9 (-97250515243859) true = box5674_9_gram144_right := by decide +kernel

private def box5674_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_left.bind (run row5674Orientation.signs 1 0x9031))).map Grid.toRows)
private def box5674_9_gram145_run0 : Option (Grid 12) := box5674_9_gram145_run0Rows.map Grid.ofRows
private theorem box5674_9_gram145_run0_eq : (box5674_9_gram144_left.bind (run row5674Orientation.signs 1 0x9031)) = box5674_9_gram145_run0 := by decide +kernel

private theorem box5674_9_gram145_run : box5674_9_gram144_left.bind (run row5674Orientation.signs 1 0x9031) = box5674_9_gram145_run0 :=
  box5674_9_gram145_run0_eq

def box5674_9_gram145 : Tree 12 := .close 1 0x9031
private theorem box5674_9_gram145_checked : box5674_9_gram145.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram144_left = true :=
  Tree.checkToFrom_close_eq box5674_9_gram145_run (by decide +kernel)

private def box5674_9_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram144_right.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032926121305320321095b653963296b29391739263716393625062b93221303210))).map Grid.toRows)
private def box5674_9_gram146_run0 : Option (Grid 12) := box5674_9_gram146_run0Rows.map Grid.ofRows
private theorem box5674_9_gram146_run0_eq : (box5674_9_gram144_right.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032926121305320321095b653963296b29391739263716393625062b93221303210)) = box5674_9_gram146_run0 := by decide +kernel

private def box5674_9_gram146_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram146_run0.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032926121305320321095b653963296b293))).map Grid.toRows)
private def box5674_9_gram146_run8 : Option (Grid 12) := box5674_9_gram146_run8Rows.map Grid.ofRows
private theorem box5674_9_gram146_run8_eq : (box5674_9_gram146_run0.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032926121305320321095b653963296b293)) = box5674_9_gram146_run8 := by decide +kernel

private def box5674_9_gram146_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram146_run8.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032))).map Grid.toRows)
private def box5674_9_gram146_run16 : Option (Grid 12) := box5674_9_gram146_run16Rows.map Grid.ofRows
private theorem box5674_9_gram146_run16_eq : (box5674_9_gram146_run8.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032)) = box5674_9_gram146_run16 := by decide +kernel

private def box5674_9_gram146_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram146_run16.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593))).map Grid.toRows)
private def box5674_9_gram146_run24 : Option (Grid 12) := box5674_9_gram146_run24Rows.map Grid.ofRows
private theorem box5674_9_gram146_run24_eq : (box5674_9_gram146_run16.bind (run row5674Orientation.signs 8 0x605260325032532165b02130512032105397509795b351b37593)) = box5674_9_gram146_run24 := by decide +kernel

private def box5674_9_gram146_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box5674_9_gram146_run24.bind (run row5674Orientation.signs 5 0x605260325032532165b0))).map Grid.toRows)
private def box5674_9_gram146_run32 : Option (Grid 12) := box5674_9_gram146_run32Rows.map Grid.ofRows
private theorem box5674_9_gram146_run32_eq : (box5674_9_gram146_run24.bind (run row5674Orientation.signs 5 0x605260325032532165b0)) = box5674_9_gram146_run32 := by decide +kernel

private theorem box5674_9_gram146_run : box5674_9_gram144_right.bind (run row5674Orientation.signs 37 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032926121305320321095b653963296b29391739263716393625062b93221303210) = box5674_9_gram146_run32 :=
  run_from_eq row5674Orientation.signs 8 29 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032926121305320321095b653963296b29391739263716393625062b93221303210 box5674_9_gram146_run0_eq (run_from_eq row5674Orientation.signs 8 21 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032926121305320321095b653963296b293 box5674_9_gram146_run8_eq (run_from_eq row5674Orientation.signs 8 13 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032 box5674_9_gram146_run16_eq (run_from_eq row5674Orientation.signs 8 5 0x605260325032532165b02130512032105397509795b351b37593 box5674_9_gram146_run24_eq (box5674_9_gram146_run32_eq))))

def box5674_9_gram146 : Tree 12 := .close 37 0x605260325032532165b02130512032105397509795b351b37593906353b29362b162b062b93261326032926121305320321095b653963296b29391739263716393625062b93221303210
private theorem box5674_9_gram146_checked : box5674_9_gram146.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram144_right = true :=
  Tree.checkToFrom_close_eq box5674_9_gram146_run (by decide +kernel)

def box5674_9_gram144 : Tree 12 := .split 61 0x32967693b2939362932121303210329691629321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969321213032103296916293212130321032969162932121303210329691629321213032103296916293212130321032969162932121303210 3 9 (-97250515243859) box5674_9_gram145 box5674_9_gram146
private theorem box5674_9_gram144_checked : box5674_9_gram144.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram140_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram144_run box5674_9_gram144_left_eq box5674_9_gram144_right_eq box5674_9_gram145_checked box5674_9_gram146_checked

def box5674_9_gram140 : Tree 12 := .split 9 0x329693212130329693212130329691629321 7 9 (-69358615698396) box5674_9_gram141 box5674_9_gram144
theorem box5674_9_gram140_checked : box5674_9_gram140.checkToFrom row5674Orientation.signs (fun _ => false) box5674_9_gram72_right = true :=
  Tree.checkToFrom_split_eq box5674_9_gram140_run box5674_9_gram140_left_eq box5674_9_gram140_right_eq box5674_9_gram141_checked box5674_9_gram144_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
