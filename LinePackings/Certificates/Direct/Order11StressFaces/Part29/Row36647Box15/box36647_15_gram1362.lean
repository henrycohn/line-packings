module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box36647_15_gram1362_run : box36647_15_gram1084_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1084_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1084_right

private def box36647_15_gram1362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1084_right 0 0 5 6 (102866451440838) false).map Grid.toRows)
private def box36647_15_gram1362_left : Option (Grid 11) := box36647_15_gram1362_leftRows.map Grid.ofRows
private theorem box36647_15_gram1362_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1084_right 0 0 5 6 (102866451440838) false = box36647_15_gram1362_left := by decide +kernel

private def box36647_15_gram1362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1084_right 0 0 5 6 (102866451440838) true).map Grid.toRows)
private def box36647_15_gram1362_right : Option (Grid 11) := box36647_15_gram1362_rightRows.map Grid.ofRows
private theorem box36647_15_gram1362_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1084_right 0 0 5 6 (102866451440838) true = box36647_15_gram1362_right := by decide +kernel

private def box36647_15_gram1363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1362_left.bind (run row36647Orientation.signs 2 0x61a5a265))).map Grid.toRows)
private def box36647_15_gram1363_run0 : Option (Grid 11) := box36647_15_gram1363_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1363_run0_eq : (box36647_15_gram1362_left.bind (run row36647Orientation.signs 2 0x61a5a265)) = box36647_15_gram1363_run0 := by decide +kernel

private theorem box36647_15_gram1363_run : box36647_15_gram1362_left.bind (run row36647Orientation.signs 2 0x61a5a265) = box36647_15_gram1363_run0 :=
  box36647_15_gram1363_run0_eq

private def box36647_15_gram1363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1363_run0 0 0 4 5 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1363_left : Option (Grid 11) := box36647_15_gram1363_leftRows.map Grid.ofRows
private theorem box36647_15_gram1363_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1363_run0 0 0 4 5 (151981013213558) false = box36647_15_gram1363_left := by decide +kernel

private def box36647_15_gram1363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1363_run0 0 0 4 5 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1363_right : Option (Grid 11) := box36647_15_gram1363_rightRows.map Grid.ofRows
private theorem box36647_15_gram1363_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1363_run0 0 0 4 5 (151981013213558) true = box36647_15_gram1363_right := by decide +kernel

private def box36647_15_gram1364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1363_left.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_15_gram1364_run0 : Option (Grid 11) := box36647_15_gram1364_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1364_run0_eq : (box36647_15_gram1363_left.bind (run row36647Orientation.signs 1 0x9154)) = box36647_15_gram1364_run0 := by decide +kernel

private theorem box36647_15_gram1364_run : box36647_15_gram1363_left.bind (run row36647Orientation.signs 1 0x9154) = box36647_15_gram1364_run0 :=
  box36647_15_gram1364_run0_eq

private def box36647_15_gram1364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1364_run0 0 0 4 6 (-53751889668118) false).map Grid.toRows)
private def box36647_15_gram1364_left : Option (Grid 11) := box36647_15_gram1364_leftRows.map Grid.ofRows
private theorem box36647_15_gram1364_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1364_run0 0 0 4 6 (-53751889668118) false = box36647_15_gram1364_left := by decide +kernel

private def box36647_15_gram1364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1364_run0 0 0 4 6 (-53751889668118) true).map Grid.toRows)
private def box36647_15_gram1364_right : Option (Grid 11) := box36647_15_gram1364_rightRows.map Grid.ofRows
private theorem box36647_15_gram1364_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1364_run0 0 0 4 6 (-53751889668118) true = box36647_15_gram1364_right := by decide +kernel

private def box36647_15_gram1365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1364_left.bind (run row36647Orientation.signs 2 0x42a66194))).map Grid.toRows)
private def box36647_15_gram1365_run0 : Option (Grid 11) := box36647_15_gram1365_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1365_run0_eq : (box36647_15_gram1364_left.bind (run row36647Orientation.signs 2 0x42a66194)) = box36647_15_gram1365_run0 := by decide +kernel

private theorem box36647_15_gram1365_run : box36647_15_gram1364_left.bind (run row36647Orientation.signs 2 0x42a66194) = box36647_15_gram1365_run0 :=
  box36647_15_gram1365_run0_eq

private def box36647_15_gram1365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1365_run0 0 0 5 6 (53751889668118) false).map Grid.toRows)
private def box36647_15_gram1365_left : Option (Grid 11) := box36647_15_gram1365_leftRows.map Grid.ofRows
private theorem box36647_15_gram1365_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1365_run0 0 0 5 6 (53751889668118) false = box36647_15_gram1365_left := by decide +kernel

private def box36647_15_gram1365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1365_run0 0 0 5 6 (53751889668118) true).map Grid.toRows)
private def box36647_15_gram1365_right : Option (Grid 11) := box36647_15_gram1365_rightRows.map Grid.ofRows
private theorem box36647_15_gram1365_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1365_run0 0 0 5 6 (53751889668118) true = box36647_15_gram1365_right := by decide +kernel

private def box36647_15_gram1366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1365_left.bind (run row36647Orientation.signs 2 0x654161a5))).map Grid.toRows)
private def box36647_15_gram1366_run0 : Option (Grid 11) := box36647_15_gram1366_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1366_run0_eq : (box36647_15_gram1365_left.bind (run row36647Orientation.signs 2 0x654161a5)) = box36647_15_gram1366_run0 := by decide +kernel

private theorem box36647_15_gram1366_run : box36647_15_gram1365_left.bind (run row36647Orientation.signs 2 0x654161a5) = box36647_15_gram1366_run0 :=
  box36647_15_gram1366_run0_eq

def box36647_15_gram1366 : Tree 11 := .close 2 0x654161a5
private theorem box36647_15_gram1366_checked : box36647_15_gram1366.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1365_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1366_run (by decide +kernel)

private def box36647_15_gram1367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1365_right.bind (run row36647Orientation.signs 1 0x21a6))).map Grid.toRows)
private def box36647_15_gram1367_run0 : Option (Grid 11) := box36647_15_gram1367_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1367_run0_eq : (box36647_15_gram1365_right.bind (run row36647Orientation.signs 1 0x21a6)) = box36647_15_gram1367_run0 := by decide +kernel

private theorem box36647_15_gram1367_run : box36647_15_gram1365_right.bind (run row36647Orientation.signs 1 0x21a6) = box36647_15_gram1367_run0 :=
  box36647_15_gram1367_run0_eq

private def box36647_15_gram1367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1367_run0 0 0 4 5 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1367_left : Option (Grid 11) := box36647_15_gram1367_leftRows.map Grid.ofRows
private theorem box36647_15_gram1367_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1367_run0 0 0 4 5 (127423732327198) false = box36647_15_gram1367_left := by decide +kernel

private def box36647_15_gram1367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1367_run0 0 0 4 5 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1367_right : Option (Grid 11) := box36647_15_gram1367_rightRows.map Grid.ofRows
private theorem box36647_15_gram1367_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1367_run0 0 0 4 5 (127423732327198) true = box36647_15_gram1367_right := by decide +kernel

private def box36647_15_gram1368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1367_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251))).map Grid.toRows)
private def box36647_15_gram1368_run0 : Option (Grid 11) := box36647_15_gram1368_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1368_run0_eq : (box36647_15_gram1367_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251)) = box36647_15_gram1368_run0 := by decide +kernel

private theorem box36647_15_gram1368_run : box36647_15_gram1367_left.bind (run row36647Orientation.signs 7 0x425121a642656194915465424251) = box36647_15_gram1368_run0 :=
  box36647_15_gram1368_run0_eq

def box36647_15_gram1368 : Tree 11 := .close 7 0x425121a642656194915465424251
private theorem box36647_15_gram1368_checked : box36647_15_gram1368.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1367_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1368_run (by decide +kernel)

private def box36647_15_gram1369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1367_right.bind (run row36647Orientation.signs 6 0x425142a621a661949154a451))).map Grid.toRows)
private def box36647_15_gram1369_run0 : Option (Grid 11) := box36647_15_gram1369_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1369_run0_eq : (box36647_15_gram1367_right.bind (run row36647Orientation.signs 6 0x425142a621a661949154a451)) = box36647_15_gram1369_run0 := by decide +kernel

private theorem box36647_15_gram1369_run : box36647_15_gram1367_right.bind (run row36647Orientation.signs 6 0x425142a621a661949154a451) = box36647_15_gram1369_run0 :=
  box36647_15_gram1369_run0_eq

def box36647_15_gram1369 : Tree 11 := .close 6 0x425142a621a661949154a451
private theorem box36647_15_gram1369_checked : box36647_15_gram1369.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1367_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1369_run (by decide +kernel)

def box36647_15_gram1367 : Tree 11 := .split 1 0x21a6 4 5 (127423732327198) box36647_15_gram1368 box36647_15_gram1369
private theorem box36647_15_gram1367_checked : box36647_15_gram1367.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1365_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1367_run box36647_15_gram1367_left_eq box36647_15_gram1367_right_eq box36647_15_gram1368_checked box36647_15_gram1369_checked

def box36647_15_gram1365 : Tree 11 := .split 2 0x42a66194 5 6 (53751889668118) box36647_15_gram1366 box36647_15_gram1367
private theorem box36647_15_gram1365_checked : box36647_15_gram1365.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1364_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1365_run box36647_15_gram1365_left_eq box36647_15_gram1365_right_eq box36647_15_gram1366_checked box36647_15_gram1367_checked

private def box36647_15_gram1370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1364_right.bind (run row36647Orientation.signs 7 0x654264514251654142a621a66194))).map Grid.toRows)
private def box36647_15_gram1370_run0 : Option (Grid 11) := box36647_15_gram1370_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1370_run0_eq : (box36647_15_gram1364_right.bind (run row36647Orientation.signs 7 0x654264514251654142a621a66194)) = box36647_15_gram1370_run0 := by decide +kernel

private theorem box36647_15_gram1370_run : box36647_15_gram1364_right.bind (run row36647Orientation.signs 7 0x654264514251654142a621a66194) = box36647_15_gram1370_run0 :=
  box36647_15_gram1370_run0_eq

def box36647_15_gram1370 : Tree 11 := .close 7 0x654264514251654142a621a66194
private theorem box36647_15_gram1370_checked : box36647_15_gram1370.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1364_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1370_run (by decide +kernel)

def box36647_15_gram1364 : Tree 11 := .split 1 0x9154 4 6 (-53751889668118) box36647_15_gram1365 box36647_15_gram1370
private theorem box36647_15_gram1364_checked : box36647_15_gram1364.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1363_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1364_run box36647_15_gram1364_left_eq box36647_15_gram1364_right_eq box36647_15_gram1365_checked box36647_15_gram1370_checked

private def box36647_15_gram1371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1363_right.bind (run row36647Orientation.signs 8 0x425121505041405150414051504140515041a4514051))).map Grid.toRows)
private def box36647_15_gram1371_run0 : Option (Grid 11) := box36647_15_gram1371_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1371_run0_eq : (box36647_15_gram1363_right.bind (run row36647Orientation.signs 8 0x425121505041405150414051504140515041a4514051)) = box36647_15_gram1371_run0 := by decide +kernel

private def box36647_15_gram1371_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1371_run0.bind (run row36647Orientation.signs 3 0x425121505041))).map Grid.toRows)
private def box36647_15_gram1371_run8 : Option (Grid 11) := box36647_15_gram1371_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1371_run8_eq : (box36647_15_gram1371_run0.bind (run row36647Orientation.signs 3 0x425121505041)) = box36647_15_gram1371_run8 := by decide +kernel

private theorem box36647_15_gram1371_run : box36647_15_gram1363_right.bind (run row36647Orientation.signs 11 0x425121505041405150414051504140515041a4514051) = box36647_15_gram1371_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425121505041405150414051504140515041a4514051 box36647_15_gram1371_run0_eq (box36647_15_gram1371_run8_eq)

private def box36647_15_gram1371_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1371_run8 0 0 4 6 (-53751889668118) false).map Grid.toRows)
private def box36647_15_gram1371_left : Option (Grid 11) := box36647_15_gram1371_leftRows.map Grid.ofRows
private theorem box36647_15_gram1371_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1371_run8 0 0 4 6 (-53751889668118) false = box36647_15_gram1371_left := by decide +kernel

private def box36647_15_gram1371_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1371_run8 0 0 4 6 (-53751889668118) true).map Grid.toRows)
private def box36647_15_gram1371_right : Option (Grid 11) := box36647_15_gram1371_rightRows.map Grid.ofRows
private theorem box36647_15_gram1371_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1371_run8 0 0 4 6 (-53751889668118) true = box36647_15_gram1371_right := by decide +kernel

private theorem box36647_15_gram1372_run : box36647_15_gram1371_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1371_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1371_left

private def box36647_15_gram1372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1371_left 0 0 5 6 (53751889668118) false).map Grid.toRows)
private def box36647_15_gram1372_left : Option (Grid 11) := box36647_15_gram1372_leftRows.map Grid.ofRows
private theorem box36647_15_gram1372_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1371_left 0 0 5 6 (53751889668118) false = box36647_15_gram1372_left := by decide +kernel

private def box36647_15_gram1372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1371_left 0 0 5 6 (53751889668118) true).map Grid.toRows)
private def box36647_15_gram1372_right : Option (Grid 11) := box36647_15_gram1372_rightRows.map Grid.ofRows
private theorem box36647_15_gram1372_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1371_left 0 0 5 6 (53751889668118) true = box36647_15_gram1372_right := by decide +kernel

private def box36647_15_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1372_left.bind (run row36647Orientation.signs 8 0x42512150216561a4504240a142a6a46565a2a06261a5a2656052))).map Grid.toRows)
private def box36647_15_gram1373_run0 : Option (Grid 11) := box36647_15_gram1373_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1373_run0_eq : (box36647_15_gram1372_left.bind (run row36647Orientation.signs 8 0x42512150216561a4504240a142a6a46565a2a06261a5a2656052)) = box36647_15_gram1373_run0 := by decide +kernel

private def box36647_15_gram1373_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1373_run0.bind (run row36647Orientation.signs 5 0x42512150216561a45042))).map Grid.toRows)
private def box36647_15_gram1373_run8 : Option (Grid 11) := box36647_15_gram1373_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1373_run8_eq : (box36647_15_gram1373_run0.bind (run row36647Orientation.signs 5 0x42512150216561a45042)) = box36647_15_gram1373_run8 := by decide +kernel

private theorem box36647_15_gram1373_run : box36647_15_gram1372_left.bind (run row36647Orientation.signs 13 0x42512150216561a4504240a142a6a46565a2a06261a5a2656052) = box36647_15_gram1373_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x42512150216561a4504240a142a6a46565a2a06261a5a2656052 box36647_15_gram1373_run0_eq (box36647_15_gram1373_run8_eq)

def box36647_15_gram1373 : Tree 11 := .close 13 0x42512150216561a4504240a142a6a46565a2a06261a5a2656052
private theorem box36647_15_gram1373_checked : box36647_15_gram1373.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1372_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1373_run (by decide +kernel)

private def box36647_15_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1372_right.bind (run row36647Orientation.signs 1 0x6152))).map Grid.toRows)
private def box36647_15_gram1374_run0 : Option (Grid 11) := box36647_15_gram1374_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1374_run0_eq : (box36647_15_gram1372_right.bind (run row36647Orientation.signs 1 0x6152)) = box36647_15_gram1374_run0 := by decide +kernel

private theorem box36647_15_gram1374_run : box36647_15_gram1372_right.bind (run row36647Orientation.signs 1 0x6152) = box36647_15_gram1374_run0 :=
  box36647_15_gram1374_run0_eq

private def box36647_15_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1374_run0 0 0 4 5 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1374_left : Option (Grid 11) := box36647_15_gram1374_leftRows.map Grid.ofRows
private theorem box36647_15_gram1374_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1374_run0 0 0 4 5 (176538294099918) false = box36647_15_gram1374_left := by decide +kernel

private def box36647_15_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1374_run0 0 0 4 5 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1374_right : Option (Grid 11) := box36647_15_gram1374_rightRows.map Grid.ofRows
private theorem box36647_15_gram1374_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1374_run0 0 0 4 5 (176538294099918) true = box36647_15_gram1374_right := by decide +kernel

private def box36647_15_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1374_left.bind (run row36647Orientation.signs 5 0x425142a621a661949154))).map Grid.toRows)
private def box36647_15_gram1375_run0 : Option (Grid 11) := box36647_15_gram1375_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1375_run0_eq : (box36647_15_gram1374_left.bind (run row36647Orientation.signs 5 0x425142a621a661949154)) = box36647_15_gram1375_run0 := by decide +kernel

private theorem box36647_15_gram1375_run : box36647_15_gram1374_left.bind (run row36647Orientation.signs 5 0x425142a621a661949154) = box36647_15_gram1375_run0 :=
  box36647_15_gram1375_run0_eq

def box36647_15_gram1375 : Tree 11 := .close 5 0x425142a621a661949154
private theorem box36647_15_gram1375_checked : box36647_15_gram1375.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1374_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1375_run (by decide +kernel)

private def box36647_15_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1374_right.bind (run row36647Orientation.signs 8 0x61a4a164615264a121a661949154a4519541))).map Grid.toRows)
private def box36647_15_gram1376_run0 : Option (Grid 11) := box36647_15_gram1376_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1376_run0_eq : (box36647_15_gram1374_right.bind (run row36647Orientation.signs 8 0x61a4a164615264a121a661949154a4519541)) = box36647_15_gram1376_run0 := by decide +kernel

private def box36647_15_gram1376_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1376_run0.bind (run row36647Orientation.signs 1 0x61a4))).map Grid.toRows)
private def box36647_15_gram1376_run8 : Option (Grid 11) := box36647_15_gram1376_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1376_run8_eq : (box36647_15_gram1376_run0.bind (run row36647Orientation.signs 1 0x61a4)) = box36647_15_gram1376_run8 := by decide +kernel

private theorem box36647_15_gram1376_run : box36647_15_gram1374_right.bind (run row36647Orientation.signs 9 0x61a4a164615264a121a661949154a4519541) = box36647_15_gram1376_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x61a4a164615264a121a661949154a4519541 box36647_15_gram1376_run0_eq (box36647_15_gram1376_run8_eq)

def box36647_15_gram1376 : Tree 11 := .close 9 0x61a4a164615264a121a661949154a4519541
private theorem box36647_15_gram1376_checked : box36647_15_gram1376.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1374_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1376_run (by decide +kernel)

def box36647_15_gram1374 : Tree 11 := .split 1 0x6152 4 5 (176538294099918) box36647_15_gram1375 box36647_15_gram1376
private theorem box36647_15_gram1374_checked : box36647_15_gram1374.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1372_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1374_run box36647_15_gram1374_left_eq box36647_15_gram1374_right_eq box36647_15_gram1375_checked box36647_15_gram1376_checked

def box36647_15_gram1372 : Tree 11 := .split 0 0x0 5 6 (53751889668118) box36647_15_gram1373 box36647_15_gram1374
private theorem box36647_15_gram1372_checked : box36647_15_gram1372.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1371_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1372_run box36647_15_gram1372_left_eq box36647_15_gram1372_right_eq box36647_15_gram1373_checked box36647_15_gram1374_checked

private def box36647_15_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1371_right.bind (run row36647Orientation.signs 8 0x645265424251215065a4a462504242a6))).map Grid.toRows)
private def box36647_15_gram1377_run0 : Option (Grid 11) := box36647_15_gram1377_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1377_run0_eq : (box36647_15_gram1371_right.bind (run row36647Orientation.signs 8 0x645265424251215065a4a462504242a6)) = box36647_15_gram1377_run0 := by decide +kernel

private theorem box36647_15_gram1377_run : box36647_15_gram1371_right.bind (run row36647Orientation.signs 8 0x645265424251215065a4a462504242a6) = box36647_15_gram1377_run0 :=
  box36647_15_gram1377_run0_eq

def box36647_15_gram1377 : Tree 11 := .close 8 0x645265424251215065a4a462504242a6
private theorem box36647_15_gram1377_checked : box36647_15_gram1377.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1371_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1377_run (by decide +kernel)

def box36647_15_gram1371 : Tree 11 := .split 11 0x425121505041405150414051504140515041a4514051 4 6 (-53751889668118) box36647_15_gram1372 box36647_15_gram1377
private theorem box36647_15_gram1371_checked : box36647_15_gram1371.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1363_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1371_run box36647_15_gram1371_left_eq box36647_15_gram1371_right_eq box36647_15_gram1372_checked box36647_15_gram1377_checked

def box36647_15_gram1363 : Tree 11 := .split 2 0x61a5a265 4 5 (151981013213558) box36647_15_gram1364 box36647_15_gram1371
private theorem box36647_15_gram1363_checked : box36647_15_gram1363.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1362_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1363_run box36647_15_gram1363_left_eq box36647_15_gram1363_right_eq box36647_15_gram1364_checked box36647_15_gram1371_checked

private theorem box36647_15_gram1378_run : box36647_15_gram1362_right.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1362_right :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1362_right

private def box36647_15_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1362_right 0 0 4 5 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1378_left : Option (Grid 11) := box36647_15_gram1378_leftRows.map Grid.ofRows
private theorem box36647_15_gram1378_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1362_right 0 0 4 5 (151981013213558) false = box36647_15_gram1378_left := by decide +kernel

private def box36647_15_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1362_right 0 0 4 5 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1378_right : Option (Grid 11) := box36647_15_gram1378_rightRows.map Grid.ofRows
private theorem box36647_15_gram1378_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1362_right 0 0 4 5 (151981013213558) true = box36647_15_gram1378_right := by decide +kernel

private def box36647_15_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1378_left.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1379_run0 : Option (Grid 11) := box36647_15_gram1379_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1379_run0_eq : (box36647_15_gram1378_left.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1379_run0 := by decide +kernel

private theorem box36647_15_gram1379_run : box36647_15_gram1378_left.bind (run row36647Orientation.signs 1 0x4251) = box36647_15_gram1379_run0 :=
  box36647_15_gram1379_run0_eq

private def box36647_15_gram1379_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1379_run0 0 0 4 6 (-53751889668118) false).map Grid.toRows)
private def box36647_15_gram1379_left : Option (Grid 11) := box36647_15_gram1379_leftRows.map Grid.ofRows
private theorem box36647_15_gram1379_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1379_run0 0 0 4 6 (-53751889668118) false = box36647_15_gram1379_left := by decide +kernel

private def box36647_15_gram1379_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1379_run0 0 0 4 6 (-53751889668118) true).map Grid.toRows)
private def box36647_15_gram1379_right : Option (Grid 11) := box36647_15_gram1379_rightRows.map Grid.ofRows
private theorem box36647_15_gram1379_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1379_run0 0 0 4 6 (-53751889668118) true = box36647_15_gram1379_right := by decide +kernel

private theorem box36647_15_gram1380_run : box36647_15_gram1379_left.bind (run row36647Orientation.signs 0 0x0) = box36647_15_gram1379_left :=
  run_from_zero row36647Orientation.signs 0 box36647_15_gram1379_left

private def box36647_15_gram1380_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1379_left 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1380_left : Option (Grid 11) := box36647_15_gram1380_leftRows.map Grid.ofRows
private theorem box36647_15_gram1380_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1379_left 0 0 5 6 (151981013213558) false = box36647_15_gram1380_left := by decide +kernel

private def box36647_15_gram1380_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1379_left 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1380_right : Option (Grid 11) := box36647_15_gram1380_rightRows.map Grid.ofRows
private theorem box36647_15_gram1380_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1379_left 0 0 5 6 (151981013213558) true = box36647_15_gram1380_right := by decide +kernel

private def box36647_15_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1380_left.bind (run row36647Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36647_15_gram1381_run0 : Option (Grid 11) := box36647_15_gram1381_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1381_run0_eq : (box36647_15_gram1380_left.bind (run row36647Orientation.signs 1 0xa265)) = box36647_15_gram1381_run0 := by decide +kernel

private theorem box36647_15_gram1381_run : box36647_15_gram1380_left.bind (run row36647Orientation.signs 1 0xa265) = box36647_15_gram1381_run0 :=
  box36647_15_gram1381_run0_eq

private def box36647_15_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1381_run0 0 0 4 5 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1381_left : Option (Grid 11) := box36647_15_gram1381_leftRows.map Grid.ofRows
private theorem box36647_15_gram1381_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1381_run0 0 0 4 5 (127423732327198) false = box36647_15_gram1381_left := by decide +kernel

private def box36647_15_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1381_run0 0 0 4 5 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1381_right : Option (Grid 11) := box36647_15_gram1381_rightRows.map Grid.ofRows
private theorem box36647_15_gram1381_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1381_run0 0 0 4 5 (127423732327198) true = box36647_15_gram1381_right := by decide +kernel

private def box36647_15_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1381_left.bind (run row36647Orientation.signs 1 0x42a6))).map Grid.toRows)
private def box36647_15_gram1382_run0 : Option (Grid 11) := box36647_15_gram1382_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1382_run0_eq : (box36647_15_gram1381_left.bind (run row36647Orientation.signs 1 0x42a6)) = box36647_15_gram1382_run0 := by decide +kernel

private theorem box36647_15_gram1382_run : box36647_15_gram1381_left.bind (run row36647Orientation.signs 1 0x42a6) = box36647_15_gram1382_run0 :=
  box36647_15_gram1382_run0_eq

private def box36647_15_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1382_run0 0 0 5 6 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1382_left : Option (Grid 11) := box36647_15_gram1382_leftRows.map Grid.ofRows
private theorem box36647_15_gram1382_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1382_run0 0 0 5 6 (127423732327198) false = box36647_15_gram1382_left := by decide +kernel

private def box36647_15_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1382_run0 0 0 5 6 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1382_right : Option (Grid 11) := box36647_15_gram1382_rightRows.map Grid.ofRows
private theorem box36647_15_gram1382_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1382_run0 0 0 5 6 (127423732327198) true = box36647_15_gram1382_right := by decide +kernel

private def box36647_15_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1382_left.bind (run row36647Orientation.signs 7 0x425121a6a2654265619491546152))).map Grid.toRows)
private def box36647_15_gram1383_run0 : Option (Grid 11) := box36647_15_gram1383_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1383_run0_eq : (box36647_15_gram1382_left.bind (run row36647Orientation.signs 7 0x425121a6a2654265619491546152)) = box36647_15_gram1383_run0 := by decide +kernel

private theorem box36647_15_gram1383_run : box36647_15_gram1382_left.bind (run row36647Orientation.signs 7 0x425121a6a2654265619491546152) = box36647_15_gram1383_run0 :=
  box36647_15_gram1383_run0_eq

def box36647_15_gram1383 : Tree 11 := .close 7 0x425121a6a2654265619491546152
private theorem box36647_15_gram1383_checked : box36647_15_gram1383.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1382_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1383_run (by decide +kernel)

private def box36647_15_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1382_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265))).map Grid.toRows)
private def box36647_15_gram1384_run0 : Option (Grid 11) := box36647_15_gram1384_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1384_run0_eq : (box36647_15_gram1382_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265)) = box36647_15_gram1384_run0 := by decide +kernel

private theorem box36647_15_gram1384_run : box36647_15_gram1382_right.bind (run row36647Orientation.signs 4 0x425121a5a2654265) = box36647_15_gram1384_run0 :=
  box36647_15_gram1384_run0_eq

def box36647_15_gram1384 : Tree 11 := .close 4 0x425121a5a2654265
private theorem box36647_15_gram1384_checked : box36647_15_gram1384.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1382_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1384_run (by decide +kernel)

def box36647_15_gram1382 : Tree 11 := .split 1 0x42a6 5 6 (127423732327198) box36647_15_gram1383 box36647_15_gram1384
private theorem box36647_15_gram1382_checked : box36647_15_gram1382.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1381_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1382_run box36647_15_gram1382_left_eq box36647_15_gram1382_right_eq box36647_15_gram1383_checked box36647_15_gram1384_checked

private def box36647_15_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1381_right.bind (run row36647Orientation.signs 8 0x425142a6a26521a4a26464526542425121a6619491546152215042a69564a4515041))).map Grid.toRows)
private def box36647_15_gram1385_run0 : Option (Grid 11) := box36647_15_gram1385_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1385_run0_eq : (box36647_15_gram1381_right.bind (run row36647Orientation.signs 8 0x425142a6a26521a4a26464526542425121a6619491546152215042a69564a4515041)) = box36647_15_gram1385_run0 := by decide +kernel

private def box36647_15_gram1385_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1385_run0.bind (run row36647Orientation.signs 8 0x425142a6a26521a4a26464526542425121a6))).map Grid.toRows)
private def box36647_15_gram1385_run8 : Option (Grid 11) := box36647_15_gram1385_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1385_run8_eq : (box36647_15_gram1385_run0.bind (run row36647Orientation.signs 8 0x425142a6a26521a4a26464526542425121a6)) = box36647_15_gram1385_run8 := by decide +kernel

private def box36647_15_gram1385_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1385_run8.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1385_run16 : Option (Grid 11) := box36647_15_gram1385_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1385_run16_eq : (box36647_15_gram1385_run8.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1385_run16 := by decide +kernel

private theorem box36647_15_gram1385_run : box36647_15_gram1381_right.bind (run row36647Orientation.signs 17 0x425142a6a26521a4a26464526542425121a6619491546152215042a69564a4515041) = box36647_15_gram1385_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x425142a6a26521a4a26464526542425121a6619491546152215042a69564a4515041 box36647_15_gram1385_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x425142a6a26521a4a26464526542425121a6 box36647_15_gram1385_run8_eq (box36647_15_gram1385_run16_eq))

def box36647_15_gram1385 : Tree 11 := .close 17 0x425142a6a26521a4a26464526542425121a6619491546152215042a69564a4515041
private theorem box36647_15_gram1385_checked : box36647_15_gram1385.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1381_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1385_run (by decide +kernel)

def box36647_15_gram1381 : Tree 11 := .split 1 0xa265 4 5 (127423732327198) box36647_15_gram1382 box36647_15_gram1385
private theorem box36647_15_gram1381_checked : box36647_15_gram1381.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1380_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1381_run box36647_15_gram1381_left_eq box36647_15_gram1381_right_eq box36647_15_gram1382_checked box36647_15_gram1385_checked

private def box36647_15_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1380_right.bind (run row36647Orientation.signs 8 0x215050626052506260525062605295a642969276a265506276526052))).map Grid.toRows)
private def box36647_15_gram1386_run0 : Option (Grid 11) := box36647_15_gram1386_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1386_run0_eq : (box36647_15_gram1380_right.bind (run row36647Orientation.signs 8 0x215050626052506260525062605295a642969276a265506276526052)) = box36647_15_gram1386_run0 := by decide +kernel

private def box36647_15_gram1386_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1386_run0.bind (run row36647Orientation.signs 6 0x215050626052506260525062))).map Grid.toRows)
private def box36647_15_gram1386_run8 : Option (Grid 11) := box36647_15_gram1386_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1386_run8_eq : (box36647_15_gram1386_run0.bind (run row36647Orientation.signs 6 0x215050626052506260525062)) = box36647_15_gram1386_run8 := by decide +kernel

private theorem box36647_15_gram1386_run : box36647_15_gram1380_right.bind (run row36647Orientation.signs 14 0x215050626052506260525062605295a642969276a265506276526052) = box36647_15_gram1386_run8 :=
  run_from_eq row36647Orientation.signs 8 6 0x215050626052506260525062605295a642969276a265506276526052 box36647_15_gram1386_run0_eq (box36647_15_gram1386_run8_eq)

private def box36647_15_gram1386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1386_run8 0 0 4 5 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1386_left : Option (Grid 11) := box36647_15_gram1386_leftRows.map Grid.ofRows
private theorem box36647_15_gram1386_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1386_run8 0 0 4 5 (127423732327198) false = box36647_15_gram1386_left := by decide +kernel

private def box36647_15_gram1386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1386_run8 0 0 4 5 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1386_right : Option (Grid 11) := box36647_15_gram1386_rightRows.map Grid.ofRows
private theorem box36647_15_gram1386_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1386_run8 0 0 4 5 (127423732327198) true = box36647_15_gram1386_right := by decide +kernel

private def box36647_15_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1386_left.bind (run row36647Orientation.signs 5 0x42977462429774624251))).map Grid.toRows)
private def box36647_15_gram1387_run0 : Option (Grid 11) := box36647_15_gram1387_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1387_run0_eq : (box36647_15_gram1386_left.bind (run row36647Orientation.signs 5 0x42977462429774624251)) = box36647_15_gram1387_run0 := by decide +kernel

private theorem box36647_15_gram1387_run : box36647_15_gram1386_left.bind (run row36647Orientation.signs 5 0x42977462429774624251) = box36647_15_gram1387_run0 :=
  box36647_15_gram1387_run0_eq

private def box36647_15_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1387_run0 0 0 4 6 (-78309170554478) false).map Grid.toRows)
private def box36647_15_gram1387_left : Option (Grid 11) := box36647_15_gram1387_leftRows.map Grid.ofRows
private theorem box36647_15_gram1387_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1387_run0 0 0 4 6 (-78309170554478) false = box36647_15_gram1387_left := by decide +kernel

private def box36647_15_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1387_run0 0 0 4 6 (-78309170554478) true).map Grid.toRows)
private def box36647_15_gram1387_right : Option (Grid 11) := box36647_15_gram1387_rightRows.map Grid.ofRows
private theorem box36647_15_gram1387_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1387_run0 0 0 4 6 (-78309170554478) true = box36647_15_gram1387_right := by decide +kernel

private def box36647_15_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1387_left.bind (run row36647Orientation.signs 4 0x7642427676947462))).map Grid.toRows)
private def box36647_15_gram1388_run0 : Option (Grid 11) := box36647_15_gram1388_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1388_run0_eq : (box36647_15_gram1387_left.bind (run row36647Orientation.signs 4 0x7642427676947462)) = box36647_15_gram1388_run0 := by decide +kernel

private theorem box36647_15_gram1388_run : box36647_15_gram1387_left.bind (run row36647Orientation.signs 4 0x7642427676947462) = box36647_15_gram1388_run0 :=
  box36647_15_gram1388_run0_eq

def box36647_15_gram1388 : Tree 11 := .close 4 0x7642427676947462
private theorem box36647_15_gram1388_checked : box36647_15_gram1388.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1387_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1388_run (by decide +kernel)

private def box36647_15_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1387_right.bind (run row36647Orientation.signs 4 0x4276769474627642))).map Grid.toRows)
private def box36647_15_gram1389_run0 : Option (Grid 11) := box36647_15_gram1389_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1389_run0_eq : (box36647_15_gram1387_right.bind (run row36647Orientation.signs 4 0x4276769474627642)) = box36647_15_gram1389_run0 := by decide +kernel

private theorem box36647_15_gram1389_run : box36647_15_gram1387_right.bind (run row36647Orientation.signs 4 0x4276769474627642) = box36647_15_gram1389_run0 :=
  box36647_15_gram1389_run0_eq

def box36647_15_gram1389 : Tree 11 := .close 4 0x4276769474627642
private theorem box36647_15_gram1389_checked : box36647_15_gram1389.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1387_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1389_run (by decide +kernel)

def box36647_15_gram1387 : Tree 11 := .split 5 0x42977462429774624251 4 6 (-78309170554478) box36647_15_gram1388 box36647_15_gram1389
private theorem box36647_15_gram1387_checked : box36647_15_gram1387.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1386_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1387_run box36647_15_gram1387_left_eq box36647_15_gram1387_right_eq box36647_15_gram1388_checked box36647_15_gram1389_checked

private def box36647_15_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1386_right.bind (run row36647Orientation.signs 8 0x76424251427621a4a26464727462a4524251429621a5a26492a142a5a964a264a2549154a4514251))).map Grid.toRows)
private def box36647_15_gram1390_run0 : Option (Grid 11) := box36647_15_gram1390_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1390_run0_eq : (box36647_15_gram1386_right.bind (run row36647Orientation.signs 8 0x76424251427621a4a26464727462a4524251429621a5a26492a142a5a964a264a2549154a4514251)) = box36647_15_gram1390_run0 := by decide +kernel

private def box36647_15_gram1390_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1390_run0.bind (run row36647Orientation.signs 8 0x76424251427621a4a26464727462a4524251429621a5a264))).map Grid.toRows)
private def box36647_15_gram1390_run8 : Option (Grid 11) := box36647_15_gram1390_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1390_run8_eq : (box36647_15_gram1390_run0.bind (run row36647Orientation.signs 8 0x76424251427621a4a26464727462a4524251429621a5a264)) = box36647_15_gram1390_run8 := by decide +kernel

private def box36647_15_gram1390_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1390_run8.bind (run row36647Orientation.signs 4 0x76424251427621a4))).map Grid.toRows)
private def box36647_15_gram1390_run16 : Option (Grid 11) := box36647_15_gram1390_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1390_run16_eq : (box36647_15_gram1390_run8.bind (run row36647Orientation.signs 4 0x76424251427621a4)) = box36647_15_gram1390_run16 := by decide +kernel

private theorem box36647_15_gram1390_run : box36647_15_gram1386_right.bind (run row36647Orientation.signs 20 0x76424251427621a4a26464727462a4524251429621a5a26492a142a5a964a264a2549154a4514251) = box36647_15_gram1390_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x76424251427621a4a26464727462a4524251429621a5a26492a142a5a964a264a2549154a4514251 box36647_15_gram1390_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x76424251427621a4a26464727462a4524251429621a5a264 box36647_15_gram1390_run8_eq (box36647_15_gram1390_run16_eq))

def box36647_15_gram1390 : Tree 11 := .close 20 0x76424251427621a4a26464727462a4524251429621a5a26492a142a5a964a264a2549154a4514251
private theorem box36647_15_gram1390_checked : box36647_15_gram1390.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1386_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1390_run (by decide +kernel)

def box36647_15_gram1386 : Tree 11 := .split 14 0x215050626052506260525062605295a642969276a265506276526052 4 5 (127423732327198) box36647_15_gram1387 box36647_15_gram1390
private theorem box36647_15_gram1386_checked : box36647_15_gram1386.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1380_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1386_run box36647_15_gram1386_left_eq box36647_15_gram1386_right_eq box36647_15_gram1387_checked box36647_15_gram1390_checked

def box36647_15_gram1380 : Tree 11 := .split 0 0x0 5 6 (151981013213558) box36647_15_gram1381 box36647_15_gram1386
private theorem box36647_15_gram1380_checked : box36647_15_gram1380.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1379_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1380_run box36647_15_gram1380_left_eq box36647_15_gram1380_right_eq box36647_15_gram1381_checked box36647_15_gram1386_checked

private def box36647_15_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1379_right.bind (run row36647Orientation.signs 1 0x9564))).map Grid.toRows)
private def box36647_15_gram1391_run0 : Option (Grid 11) := box36647_15_gram1391_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1391_run0_eq : (box36647_15_gram1379_right.bind (run row36647Orientation.signs 1 0x9564)) = box36647_15_gram1391_run0 := by decide +kernel

private theorem box36647_15_gram1391_run : box36647_15_gram1379_right.bind (run row36647Orientation.signs 1 0x9564) = box36647_15_gram1391_run0 :=
  box36647_15_gram1391_run0_eq

private def box36647_15_gram1391_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1391_run0 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1391_left : Option (Grid 11) := box36647_15_gram1391_leftRows.map Grid.ofRows
private theorem box36647_15_gram1391_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1391_run0 0 0 5 6 (151981013213558) false = box36647_15_gram1391_left := by decide +kernel

private def box36647_15_gram1391_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1391_run0 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1391_right : Option (Grid 11) := box36647_15_gram1391_rightRows.map Grid.ofRows
private theorem box36647_15_gram1391_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1391_run0 0 0 5 6 (151981013213558) true = box36647_15_gram1391_right := by decide +kernel

private def box36647_15_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1391_left.bind (run row36647Orientation.signs 8 0x425121a621a5a2654265619491546152654242a6a265))).map Grid.toRows)
private def box36647_15_gram1392_run0 : Option (Grid 11) := box36647_15_gram1392_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1392_run0_eq : (box36647_15_gram1391_left.bind (run row36647Orientation.signs 8 0x425121a621a5a2654265619491546152654242a6a265)) = box36647_15_gram1392_run0 := by decide +kernel

private def box36647_15_gram1392_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1392_run0.bind (run row36647Orientation.signs 3 0x425121a621a5))).map Grid.toRows)
private def box36647_15_gram1392_run8 : Option (Grid 11) := box36647_15_gram1392_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1392_run8_eq : (box36647_15_gram1392_run0.bind (run row36647Orientation.signs 3 0x425121a621a5)) = box36647_15_gram1392_run8 := by decide +kernel

private theorem box36647_15_gram1392_run : box36647_15_gram1391_left.bind (run row36647Orientation.signs 11 0x425121a621a5a2654265619491546152654242a6a265) = box36647_15_gram1392_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x425121a621a5a2654265619491546152654242a6a265 box36647_15_gram1392_run0_eq (box36647_15_gram1392_run8_eq)

def box36647_15_gram1392 : Tree 11 := .close 11 0x425121a621a5a2654265619491546152654242a6a265
private theorem box36647_15_gram1392_checked : box36647_15_gram1392.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1391_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1392_run (by decide +kernel)

private def box36647_15_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1391_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652))).map Grid.toRows)
private def box36647_15_gram1393_run0 : Option (Grid 11) := box36647_15_gram1393_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1393_run0_eq : (box36647_15_gram1391_right.bind (run row36647Orientation.signs 8 0x429692764276746276424251429621a5a2657652)) = box36647_15_gram1393_run0 := by decide +kernel

private def box36647_15_gram1393_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1393_run0.bind (run row36647Orientation.signs 2 0x42969276))).map Grid.toRows)
private def box36647_15_gram1393_run8 : Option (Grid 11) := box36647_15_gram1393_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1393_run8_eq : (box36647_15_gram1393_run0.bind (run row36647Orientation.signs 2 0x42969276)) = box36647_15_gram1393_run8 := by decide +kernel

private theorem box36647_15_gram1393_run : box36647_15_gram1391_right.bind (run row36647Orientation.signs 10 0x429692764276746276424251429621a5a2657652) = box36647_15_gram1393_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x429692764276746276424251429621a5a2657652 box36647_15_gram1393_run0_eq (box36647_15_gram1393_run8_eq)

def box36647_15_gram1393 : Tree 11 := .close 10 0x429692764276746276424251429621a5a2657652
private theorem box36647_15_gram1393_checked : box36647_15_gram1393.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1391_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1393_run (by decide +kernel)

def box36647_15_gram1391 : Tree 11 := .split 1 0x9564 5 6 (151981013213558) box36647_15_gram1392 box36647_15_gram1393
private theorem box36647_15_gram1391_checked : box36647_15_gram1391.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1379_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1391_run box36647_15_gram1391_left_eq box36647_15_gram1391_right_eq box36647_15_gram1392_checked box36647_15_gram1393_checked

def box36647_15_gram1379 : Tree 11 := .split 1 0x4251 4 6 (-53751889668118) box36647_15_gram1380 box36647_15_gram1391
private theorem box36647_15_gram1379_checked : box36647_15_gram1379.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1378_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1379_run box36647_15_gram1379_left_eq box36647_15_gram1379_right_eq box36647_15_gram1380_checked box36647_15_gram1391_checked

private def box36647_15_gram1394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1378_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051))).map Grid.toRows)
private def box36647_15_gram1394_run0 : Option (Grid 11) := box36647_15_gram1394_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1394_run0_eq : (box36647_15_gram1378_right.bind (run row36647Orientation.signs 8 0x4251215050414051504140515041a4514051)) = box36647_15_gram1394_run0 := by decide +kernel

private def box36647_15_gram1394_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1394_run0.bind (run row36647Orientation.signs 1 0x4251))).map Grid.toRows)
private def box36647_15_gram1394_run8 : Option (Grid 11) := box36647_15_gram1394_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1394_run8_eq : (box36647_15_gram1394_run0.bind (run row36647Orientation.signs 1 0x4251)) = box36647_15_gram1394_run8 := by decide +kernel

private theorem box36647_15_gram1394_run : box36647_15_gram1378_right.bind (run row36647Orientation.signs 9 0x4251215050414051504140515041a4514051) = box36647_15_gram1394_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x4251215050414051504140515041a4514051 box36647_15_gram1394_run0_eq (box36647_15_gram1394_run8_eq)

private def box36647_15_gram1394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1394_run8 0 0 4 6 (-53751889668118) false).map Grid.toRows)
private def box36647_15_gram1394_left : Option (Grid 11) := box36647_15_gram1394_leftRows.map Grid.ofRows
private theorem box36647_15_gram1394_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1394_run8 0 0 4 6 (-53751889668118) false = box36647_15_gram1394_left := by decide +kernel

private def box36647_15_gram1394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1394_run8 0 0 4 6 (-53751889668118) true).map Grid.toRows)
private def box36647_15_gram1394_right : Option (Grid 11) := box36647_15_gram1394_rightRows.map Grid.ofRows
private theorem box36647_15_gram1394_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1394_run8 0 0 4 6 (-53751889668118) true = box36647_15_gram1394_right := by decide +kernel

private def box36647_15_gram1395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1394_left.bind (run row36647Orientation.signs 3 0x9154a9649564))).map Grid.toRows)
private def box36647_15_gram1395_run0 : Option (Grid 11) := box36647_15_gram1395_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1395_run0_eq : (box36647_15_gram1394_left.bind (run row36647Orientation.signs 3 0x9154a9649564)) = box36647_15_gram1395_run0 := by decide +kernel

private theorem box36647_15_gram1395_run : box36647_15_gram1394_left.bind (run row36647Orientation.signs 3 0x9154a9649564) = box36647_15_gram1395_run0 :=
  box36647_15_gram1395_run0_eq

private def box36647_15_gram1395_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1395_run0 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1395_left : Option (Grid 11) := box36647_15_gram1395_leftRows.map Grid.ofRows
private theorem box36647_15_gram1395_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1395_run0 0 0 5 6 (151981013213558) false = box36647_15_gram1395_left := by decide +kernel

private def box36647_15_gram1395_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1395_run0 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1395_right : Option (Grid 11) := box36647_15_gram1395_rightRows.map Grid.ofRows
private theorem box36647_15_gram1395_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1395_run0 0 0 5 6 (151981013213558) true = box36647_15_gram1395_right := by decide +kernel

private def box36647_15_gram1396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1395_left.bind (run row36647Orientation.signs 3 0x42a6a2656152))).map Grid.toRows)
private def box36647_15_gram1396_run0 : Option (Grid 11) := box36647_15_gram1396_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1396_run0_eq : (box36647_15_gram1395_left.bind (run row36647Orientation.signs 3 0x42a6a2656152)) = box36647_15_gram1396_run0 := by decide +kernel

private theorem box36647_15_gram1396_run : box36647_15_gram1395_left.bind (run row36647Orientation.signs 3 0x42a6a2656152) = box36647_15_gram1396_run0 :=
  box36647_15_gram1396_run0_eq

private def box36647_15_gram1396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1396_run0 0 0 4 5 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1396_left : Option (Grid 11) := box36647_15_gram1396_leftRows.map Grid.ofRows
private theorem box36647_15_gram1396_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1396_run0 0 0 4 5 (176538294099918) false = box36647_15_gram1396_left := by decide +kernel

private def box36647_15_gram1396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1396_run0 0 0 4 5 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1396_right : Option (Grid 11) := box36647_15_gram1396_rightRows.map Grid.ofRows
private theorem box36647_15_gram1396_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1396_run0 0 0 4 5 (176538294099918) true = box36647_15_gram1396_right := by decide +kernel

private def box36647_15_gram1397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1396_left.bind (run row36647Orientation.signs 8 0x61a4a164a4626152425121a991a4a96191a461949154))).map Grid.toRows)
private def box36647_15_gram1397_run0 : Option (Grid 11) := box36647_15_gram1397_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1397_run0_eq : (box36647_15_gram1396_left.bind (run row36647Orientation.signs 8 0x61a4a164a4626152425121a991a4a96191a461949154)) = box36647_15_gram1397_run0 := by decide +kernel

private def box36647_15_gram1397_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1397_run0.bind (run row36647Orientation.signs 3 0x61a4a164a462))).map Grid.toRows)
private def box36647_15_gram1397_run8 : Option (Grid 11) := box36647_15_gram1397_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1397_run8_eq : (box36647_15_gram1397_run0.bind (run row36647Orientation.signs 3 0x61a4a164a462)) = box36647_15_gram1397_run8 := by decide +kernel

private theorem box36647_15_gram1397_run : box36647_15_gram1396_left.bind (run row36647Orientation.signs 11 0x61a4a164a4626152425121a991a4a96191a461949154) = box36647_15_gram1397_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x61a4a164a4626152425121a991a4a96191a461949154 box36647_15_gram1397_run0_eq (box36647_15_gram1397_run8_eq)

def box36647_15_gram1397 : Tree 11 := .close 11 0x61a4a164a4626152425121a991a4a96191a461949154
private theorem box36647_15_gram1397_checked : box36647_15_gram1397.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1396_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1397_run (by decide +kernel)

private def box36647_15_gram1398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1396_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541))).map Grid.toRows)
private def box36647_15_gram1398_run0 : Option (Grid 11) := box36647_15_gram1398_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1398_run0_eq : (box36647_15_gram1396_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541)) = box36647_15_gram1398_run0 := by decide +kernel

private theorem box36647_15_gram1398_run : box36647_15_gram1396_right.bind (run row36647Orientation.signs 8 0xa164615221a661a461949154a4519541) = box36647_15_gram1398_run0 :=
  box36647_15_gram1398_run0_eq

def box36647_15_gram1398 : Tree 11 := .close 8 0xa164615221a661a461949154a4519541
private theorem box36647_15_gram1398_checked : box36647_15_gram1398.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1396_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1398_run (by decide +kernel)

def box36647_15_gram1396 : Tree 11 := .split 3 0x42a6a2656152 4 5 (176538294099918) box36647_15_gram1397 box36647_15_gram1398
private theorem box36647_15_gram1396_checked : box36647_15_gram1396.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1395_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1396_run box36647_15_gram1396_left_eq box36647_15_gram1396_right_eq box36647_15_gram1397_checked box36647_15_gram1398_checked

private def box36647_15_gram1399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1395_right.bind (run row36647Orientation.signs 5 0x427642a57465a2657652))).map Grid.toRows)
private def box36647_15_gram1399_run0 : Option (Grid 11) := box36647_15_gram1399_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1399_run0_eq : (box36647_15_gram1395_right.bind (run row36647Orientation.signs 5 0x427642a57465a2657652)) = box36647_15_gram1399_run0 := by decide +kernel

private theorem box36647_15_gram1399_run : box36647_15_gram1395_right.bind (run row36647Orientation.signs 5 0x427642a57465a2657652) = box36647_15_gram1399_run0 :=
  box36647_15_gram1399_run0_eq

private def box36647_15_gram1399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1399_run0 0 0 4 5 (176538294099918) false).map Grid.toRows)
private def box36647_15_gram1399_left : Option (Grid 11) := box36647_15_gram1399_leftRows.map Grid.ofRows
private theorem box36647_15_gram1399_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1399_run0 0 0 4 5 (176538294099918) false = box36647_15_gram1399_left := by decide +kernel

private def box36647_15_gram1399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1399_run0 0 0 4 5 (176538294099918) true).map Grid.toRows)
private def box36647_15_gram1399_right : Option (Grid 11) := box36647_15_gram1399_rightRows.map Grid.ofRows
private theorem box36647_15_gram1399_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1399_run0 0 0 4 5 (176538294099918) true = box36647_15_gram1399_right := by decide +kernel

private def box36647_15_gram1400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1399_left.bind (run row36647Orientation.signs 8 0x432132402130312042a532a431a421a4a264a25443727462a452a342425121a4a264a2544251))).map Grid.toRows)
private def box36647_15_gram1400_run0 : Option (Grid 11) := box36647_15_gram1400_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1400_run0_eq : (box36647_15_gram1399_left.bind (run row36647Orientation.signs 8 0x432132402130312042a532a431a421a4a264a25443727462a452a342425121a4a264a2544251)) = box36647_15_gram1400_run0 := by decide +kernel

private def box36647_15_gram1400_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1400_run0.bind (run row36647Orientation.signs 8 0x432132402130312042a532a431a421a4a264a2544372))).map Grid.toRows)
private def box36647_15_gram1400_run8 : Option (Grid 11) := box36647_15_gram1400_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1400_run8_eq : (box36647_15_gram1400_run0.bind (run row36647Orientation.signs 8 0x432132402130312042a532a431a421a4a264a2544372)) = box36647_15_gram1400_run8 := by decide +kernel

private def box36647_15_gram1400_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1400_run8.bind (run row36647Orientation.signs 3 0x432132402130))).map Grid.toRows)
private def box36647_15_gram1400_run16 : Option (Grid 11) := box36647_15_gram1400_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1400_run16_eq : (box36647_15_gram1400_run8.bind (run row36647Orientation.signs 3 0x432132402130)) = box36647_15_gram1400_run16 := by decide +kernel

private theorem box36647_15_gram1400_run : box36647_15_gram1399_left.bind (run row36647Orientation.signs 19 0x432132402130312042a532a431a421a4a264a25443727462a452a342425121a4a264a2544251) = box36647_15_gram1400_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x432132402130312042a532a431a421a4a264a25443727462a452a342425121a4a264a2544251 box36647_15_gram1400_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x432132402130312042a532a431a421a4a264a2544372 box36647_15_gram1400_run8_eq (box36647_15_gram1400_run16_eq))

def box36647_15_gram1400 : Tree 11 := .close 19 0x432132402130312042a532a431a421a4a264a25443727462a452a342425121a4a264a2544251
private theorem box36647_15_gram1400_checked : box36647_15_gram1400.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1399_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1400_run (by decide +kernel)

private def box36647_15_gram1401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1399_right.bind (run row36647Orientation.signs 7 0xa14242a14251a24142a521a4a451))).map Grid.toRows)
private def box36647_15_gram1401_run0 : Option (Grid 11) := box36647_15_gram1401_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1401_run0_eq : (box36647_15_gram1399_right.bind (run row36647Orientation.signs 7 0xa14242a14251a24142a521a4a451)) = box36647_15_gram1401_run0 := by decide +kernel

private theorem box36647_15_gram1401_run : box36647_15_gram1399_right.bind (run row36647Orientation.signs 7 0xa14242a14251a24142a521a4a451) = box36647_15_gram1401_run0 :=
  box36647_15_gram1401_run0_eq

def box36647_15_gram1401 : Tree 11 := .close 7 0xa14242a14251a24142a521a4a451
private theorem box36647_15_gram1401_checked : box36647_15_gram1401.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1399_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1401_run (by decide +kernel)

def box36647_15_gram1399 : Tree 11 := .split 5 0x427642a57465a2657652 4 5 (176538294099918) box36647_15_gram1400 box36647_15_gram1401
private theorem box36647_15_gram1399_checked : box36647_15_gram1399.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1395_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1399_run box36647_15_gram1399_left_eq box36647_15_gram1399_right_eq box36647_15_gram1400_checked box36647_15_gram1401_checked

def box36647_15_gram1395 : Tree 11 := .split 3 0x9154a9649564 5 6 (151981013213558) box36647_15_gram1396 box36647_15_gram1399
private theorem box36647_15_gram1395_checked : box36647_15_gram1395.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1394_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1395_run box36647_15_gram1395_left_eq box36647_15_gram1395_right_eq box36647_15_gram1396_checked box36647_15_gram1399_checked

private def box36647_15_gram1402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1394_right.bind (run row36647Orientation.signs 5 0x61949154954191549564))).map Grid.toRows)
private def box36647_15_gram1402_run0 : Option (Grid 11) := box36647_15_gram1402_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1402_run0_eq : (box36647_15_gram1394_right.bind (run row36647Orientation.signs 5 0x61949154954191549564)) = box36647_15_gram1402_run0 := by decide +kernel

private theorem box36647_15_gram1402_run : box36647_15_gram1394_right.bind (run row36647Orientation.signs 5 0x61949154954191549564) = box36647_15_gram1402_run0 :=
  box36647_15_gram1402_run0_eq

private def box36647_15_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1402_run0 0 0 5 6 (151981013213558) false).map Grid.toRows)
private def box36647_15_gram1402_left : Option (Grid 11) := box36647_15_gram1402_leftRows.map Grid.ofRows
private theorem box36647_15_gram1402_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1402_run0 0 0 5 6 (151981013213558) false = box36647_15_gram1402_left := by decide +kernel

private def box36647_15_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1402_run0 0 0 5 6 (151981013213558) true).map Grid.toRows)
private def box36647_15_gram1402_right : Option (Grid 11) := box36647_15_gram1402_rightRows.map Grid.ofRows
private theorem box36647_15_gram1402_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1402_run0 0 0 5 6 (151981013213558) true = box36647_15_gram1402_right := by decide +kernel

private def box36647_15_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1402_left.bind (run row36647Orientation.signs 8 0xa4626452654254a1a4614251215042a661a464525042a46142a6a2656152))).map Grid.toRows)
private def box36647_15_gram1403_run0 : Option (Grid 11) := box36647_15_gram1403_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1403_run0_eq : (box36647_15_gram1402_left.bind (run row36647Orientation.signs 8 0xa4626452654254a1a4614251215042a661a464525042a46142a6a2656152)) = box36647_15_gram1403_run0 := by decide +kernel

private def box36647_15_gram1403_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1403_run0.bind (run row36647Orientation.signs 7 0xa4626452654254a1a46142512150))).map Grid.toRows)
private def box36647_15_gram1403_run8 : Option (Grid 11) := box36647_15_gram1403_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1403_run8_eq : (box36647_15_gram1403_run0.bind (run row36647Orientation.signs 7 0xa4626452654254a1a46142512150)) = box36647_15_gram1403_run8 := by decide +kernel

private theorem box36647_15_gram1403_run : box36647_15_gram1402_left.bind (run row36647Orientation.signs 15 0xa4626452654254a1a4614251215042a661a464525042a46142a6a2656152) = box36647_15_gram1403_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa4626452654254a1a4614251215042a661a464525042a46142a6a2656152 box36647_15_gram1403_run0_eq (box36647_15_gram1403_run8_eq)

def box36647_15_gram1403 : Tree 11 := .close 15 0xa4626452654254a1a4614251215042a661a464525042a46142a6a2656152
private theorem box36647_15_gram1403_checked : box36647_15_gram1403.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1402_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1403_run (by decide +kernel)

private def box36647_15_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1402_right.bind (run row36647Orientation.signs 8 0xa241427621a464727462a4524251427642a521a5a264749642a5a2657652))).map Grid.toRows)
private def box36647_15_gram1404_run0 : Option (Grid 11) := box36647_15_gram1404_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1404_run0_eq : (box36647_15_gram1402_right.bind (run row36647Orientation.signs 8 0xa241427621a464727462a4524251427642a521a5a264749642a5a2657652)) = box36647_15_gram1404_run0 := by decide +kernel

private def box36647_15_gram1404_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1404_run0.bind (run row36647Orientation.signs 7 0xa241427621a464727462a4524251))).map Grid.toRows)
private def box36647_15_gram1404_run8 : Option (Grid 11) := box36647_15_gram1404_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1404_run8_eq : (box36647_15_gram1404_run0.bind (run row36647Orientation.signs 7 0xa241427621a464727462a4524251)) = box36647_15_gram1404_run8 := by decide +kernel

private theorem box36647_15_gram1404_run : box36647_15_gram1402_right.bind (run row36647Orientation.signs 15 0xa241427621a464727462a4524251427642a521a5a264749642a5a2657652) = box36647_15_gram1404_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0xa241427621a464727462a4524251427642a521a5a264749642a5a2657652 box36647_15_gram1404_run0_eq (box36647_15_gram1404_run8_eq)

def box36647_15_gram1404 : Tree 11 := .close 15 0xa241427621a464727462a4524251427642a521a5a264749642a5a2657652
private theorem box36647_15_gram1404_checked : box36647_15_gram1404.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1402_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1404_run (by decide +kernel)

def box36647_15_gram1402 : Tree 11 := .split 5 0x61949154954191549564 5 6 (151981013213558) box36647_15_gram1403 box36647_15_gram1404
private theorem box36647_15_gram1402_checked : box36647_15_gram1402.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1394_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1402_run box36647_15_gram1402_left_eq box36647_15_gram1402_right_eq box36647_15_gram1403_checked box36647_15_gram1404_checked

def box36647_15_gram1394 : Tree 11 := .split 9 0x4251215050414051504140515041a4514051 4 6 (-53751889668118) box36647_15_gram1395 box36647_15_gram1402
private theorem box36647_15_gram1394_checked : box36647_15_gram1394.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1378_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1394_run box36647_15_gram1394_left_eq box36647_15_gram1394_right_eq box36647_15_gram1395_checked box36647_15_gram1402_checked

def box36647_15_gram1378 : Tree 11 := .split 0 0x0 4 5 (151981013213558) box36647_15_gram1379 box36647_15_gram1394
private theorem box36647_15_gram1378_checked : box36647_15_gram1378.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1362_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1378_run box36647_15_gram1378_left_eq box36647_15_gram1378_right_eq box36647_15_gram1379_checked box36647_15_gram1394_checked

def box36647_15_gram1362 : Tree 11 := .split 0 0x0 5 6 (102866451440838) box36647_15_gram1363 box36647_15_gram1378
theorem box36647_15_gram1362_checked : box36647_15_gram1362.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1084_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1362_run box36647_15_gram1362_left_eq box36647_15_gram1362_right_eq box36647_15_gram1363_checked box36647_15_gram1378_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
