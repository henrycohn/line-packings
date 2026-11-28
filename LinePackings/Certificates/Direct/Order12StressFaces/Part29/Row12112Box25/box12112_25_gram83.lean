module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box25.Bounds

/-! # Gram checks for row 12112 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_25_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram82_left.bind (run row12112Orientation.signs 3 0x213072838632))).map Grid.toRows)
private def box12112_25_gram83_run0 : Option (Grid 12) := box12112_25_gram83_run0Rows.map Grid.ofRows
private theorem box12112_25_gram83_run0_eq : (box12112_25_gram82_left.bind (run row12112Orientation.signs 3 0x213072838632)) = box12112_25_gram83_run0 := by decide +kernel

private theorem box12112_25_gram83_run : box12112_25_gram82_left.bind (run row12112Orientation.signs 3 0x213072838632) = box12112_25_gram83_run0 :=
  box12112_25_gram83_run0_eq

private def box12112_25_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram83_run0 0 0 3 6 (-51155392891709) false).map Grid.toRows)
private def box12112_25_gram83_left : Option (Grid 12) := box12112_25_gram83_leftRows.map Grid.ofRows
private theorem box12112_25_gram83_left_eq : splitChild? row12112Orientation.signs box12112_25_gram83_run0 0 0 3 6 (-51155392891709) false = box12112_25_gram83_left := by decide +kernel

private def box12112_25_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram83_run0 0 0 3 6 (-51155392891709) true).map Grid.toRows)
private def box12112_25_gram83_right : Option (Grid 12) := box12112_25_gram83_rightRows.map Grid.ofRows
private theorem box12112_25_gram83_right_eq : splitChild? row12112Orientation.signs box12112_25_gram83_run0 0 0 3 6 (-51155392891709) true = box12112_25_gram83_right := by decide +kernel

private def box12112_25_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram83_left.bind (run row12112Orientation.signs 29 0x32969263936292712130321021639172713221303210726321632130639861973287917261729362613072982197927692857683867372638632))).map Grid.toRows)
private def box12112_25_gram84_run0 : Option (Grid 12) := box12112_25_gram84_run0Rows.map Grid.ofRows
private theorem box12112_25_gram84_run0_eq : (box12112_25_gram83_left.bind (run row12112Orientation.signs 29 0x32969263936292712130321021639172713221303210726321632130639861973287917261729362613072982197927692857683867372638632)) = box12112_25_gram84_run0 := by decide +kernel

private theorem box12112_25_gram84_run : box12112_25_gram83_left.bind (run row12112Orientation.signs 29 0x32969263936292712130321021639172713221303210726321632130639861973287917261729362613072982197927692857683867372638632) = box12112_25_gram84_run0 :=
  box12112_25_gram84_run0_eq

def box12112_25_gram84 : Tree 12 := .close 29 0x32969263936292712130321021639172713221303210726321632130639861973287917261729362613072982197927692857683867372638632
private theorem box12112_25_gram84_checked : box12112_25_gram84.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram83_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram84_run (by decide +kernel)

private def box12112_25_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram83_right.bind (run row12112Orientation.signs 4 0x6172768372636130))).map Grid.toRows)
private def box12112_25_gram85_run0 : Option (Grid 12) := box12112_25_gram85_run0Rows.map Grid.ofRows
private theorem box12112_25_gram85_run0_eq : (box12112_25_gram83_right.bind (run row12112Orientation.signs 4 0x6172768372636130)) = box12112_25_gram85_run0 := by decide +kernel

private theorem box12112_25_gram85_run : box12112_25_gram83_right.bind (run row12112Orientation.signs 4 0x6172768372636130) = box12112_25_gram85_run0 :=
  box12112_25_gram85_run0_eq

private def box12112_25_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram85_run0 0 0 2 3 (48621715325979) false).map Grid.toRows)
private def box12112_25_gram85_left : Option (Grid 12) := box12112_25_gram85_leftRows.map Grid.ofRows
private theorem box12112_25_gram85_left_eq : splitChild? row12112Orientation.signs box12112_25_gram85_run0 0 0 2 3 (48621715325979) false = box12112_25_gram85_left := by decide +kernel

private def box12112_25_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram85_run0 0 0 2 3 (48621715325979) true).map Grid.toRows)
private def box12112_25_gram85_right : Option (Grid 12) := box12112_25_gram85_rightRows.map Grid.ofRows
private theorem box12112_25_gram85_right_eq : splitChild? row12112Orientation.signs box12112_25_gram85_run0 0 0 2 3 (48621715325979) true = box12112_25_gram85_right := by decide +kernel

private def box12112_25_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram85_left.bind (run row12112Orientation.signs 3 0x728365322130))).map Grid.toRows)
private def box12112_25_gram86_run0 : Option (Grid 12) := box12112_25_gram86_run0Rows.map Grid.ofRows
private theorem box12112_25_gram86_run0_eq : (box12112_25_gram85_left.bind (run row12112Orientation.signs 3 0x728365322130)) = box12112_25_gram86_run0 := by decide +kernel

private theorem box12112_25_gram86_run : box12112_25_gram85_left.bind (run row12112Orientation.signs 3 0x728365322130) = box12112_25_gram86_run0 :=
  box12112_25_gram86_run0_eq

private def box12112_25_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram86_run0 0 0 2 8 (-177453264581515) false).map Grid.toRows)
private def box12112_25_gram86_left : Option (Grid 12) := box12112_25_gram86_leftRows.map Grid.ofRows
private theorem box12112_25_gram86_left_eq : splitChild? row12112Orientation.signs box12112_25_gram86_run0 0 0 2 8 (-177453264581515) false = box12112_25_gram86_left := by decide +kernel

private def box12112_25_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram86_run0 0 0 2 8 (-177453264581515) true).map Grid.toRows)
private def box12112_25_gram86_right : Option (Grid 12) := box12112_25_gram86_rightRows.map Grid.ofRows
private theorem box12112_25_gram86_right_eq : splitChild? row12112Orientation.signs box12112_25_gram86_run0 0 0 2 8 (-177453264581515) true = box12112_25_gram86_right := by decide +kernel

private def box12112_25_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram86_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram87_run0 : Option (Grid 12) := box12112_25_gram87_run0Rows.map Grid.ofRows
private theorem box12112_25_gram87_run0_eq : (box12112_25_gram86_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram87_run0 := by decide +kernel

private theorem box12112_25_gram87_run : box12112_25_gram86_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram87_run0 :=
  box12112_25_gram87_run0_eq

def box12112_25_gram87 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram87_checked : box12112_25_gram87.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram86_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram87_run (by decide +kernel)

private def box12112_25_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram86_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285))).map Grid.toRows)
private def box12112_25_gram88_run0 : Option (Grid 12) := box12112_25_gram88_run0Rows.map Grid.ofRows
private theorem box12112_25_gram88_run0_eq : (box12112_25_gram86_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285)) = box12112_25_gram88_run0 := by decide +kernel

private theorem box12112_25_gram88_run : box12112_25_gram86_right.bind (run row12112Orientation.signs 7 0x90319365958291729286a2859285) = box12112_25_gram88_run0 :=
  box12112_25_gram88_run0_eq

private def box12112_25_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram88_run0 0 0 3 6 (-39348759127148) false).map Grid.toRows)
private def box12112_25_gram88_left : Option (Grid 12) := box12112_25_gram88_leftRows.map Grid.ofRows
private theorem box12112_25_gram88_left_eq : splitChild? row12112Orientation.signs box12112_25_gram88_run0 0 0 3 6 (-39348759127148) false = box12112_25_gram88_left := by decide +kernel

private def box12112_25_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram88_run0 0 0 3 6 (-39348759127148) true).map Grid.toRows)
private def box12112_25_gram88_right : Option (Grid 12) := box12112_25_gram88_rightRows.map Grid.ofRows
private theorem box12112_25_gram88_right_eq : splitChild? row12112Orientation.signs box12112_25_gram88_run0 0 0 3 6 (-39348759127148) true = box12112_25_gram88_right := by decide +kernel

private def box12112_25_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram88_left.bind (run row12112Orientation.signs 7 0xa194917292867683867372638632))).map Grid.toRows)
private def box12112_25_gram89_run0 : Option (Grid 12) := box12112_25_gram89_run0Rows.map Grid.ofRows
private theorem box12112_25_gram89_run0_eq : (box12112_25_gram88_left.bind (run row12112Orientation.signs 7 0xa194917292867683867372638632)) = box12112_25_gram89_run0 := by decide +kernel

private theorem box12112_25_gram89_run : box12112_25_gram88_left.bind (run row12112Orientation.signs 7 0xa194917292867683867372638632) = box12112_25_gram89_run0 :=
  box12112_25_gram89_run0_eq

private def box12112_25_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram89_run0 0 0 2 3 (37878349838528) false).map Grid.toRows)
private def box12112_25_gram89_left : Option (Grid 12) := box12112_25_gram89_leftRows.map Grid.ofRows
private theorem box12112_25_gram89_left_eq : splitChild? row12112Orientation.signs box12112_25_gram89_run0 0 0 2 3 (37878349838528) false = box12112_25_gram89_left := by decide +kernel

private def box12112_25_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram89_run0 0 0 2 3 (37878349838528) true).map Grid.toRows)
private def box12112_25_gram89_right : Option (Grid 12) := box12112_25_gram89_rightRows.map Grid.ofRows
private theorem box12112_25_gram89_right_eq : splitChild? row12112Orientation.signs box12112_25_gram89_run0 0 0 2 3 (37878349838528) true = box12112_25_gram89_right := by decide +kernel

private def box12112_25_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram89_left.bind (run row12112Orientation.signs 32 0xa653a643a3724372a342a63264714271436174ba6498b48374834263a253a721a32184902163a253a1324081a3418490648042804398a3b761979076936521639582b372a17271328491708140819271907197614361a72161978196b37692769176b26371632163b372b86276327032849143919761619791767283b26381636532813271326132803260322130))).map Grid.toRows)
private def box12112_25_gram90_run0 : Option (Grid 12) := box12112_25_gram90_run0Rows.map Grid.ofRows
private theorem box12112_25_gram90_run0_eq : (box12112_25_gram89_left.bind (run row12112Orientation.signs 32 0xa653a643a3724372a342a63264714271436174ba6498b48374834263a253a721a32184902163a253a1324081a3418490648042804398a3b761979076936521639582b372a17271328491708140819271907197614361a72161978196b37692769176b26371632163b372b86276327032849143919761619791767283b26381636532813271326132803260322130)) = box12112_25_gram90_run0 := by decide +kernel

private def box12112_25_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram90_run0.bind (run row12112Orientation.signs 32 0xa653a643a3724372a342a63264714271436174ba6498b48374834263a253a721a32184902163a253a1324081a3418490648042804398a3b761979076936521639582b372a1727132849170814081))).map Grid.toRows)
private def box12112_25_gram90_run32 : Option (Grid 12) := box12112_25_gram90_run32Rows.map Grid.ofRows
private theorem box12112_25_gram90_run32_eq : (box12112_25_gram90_run0.bind (run row12112Orientation.signs 32 0xa653a643a3724372a342a63264714271436174ba6498b48374834263a253a721a32184902163a253a1324081a3418490648042804398a3b761979076936521639582b372a1727132849170814081)) = box12112_25_gram90_run32 := by decide +kernel

private def box12112_25_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram90_run32.bind (run row12112Orientation.signs 7 0xa653a643a3724372a342a6326471))).map Grid.toRows)
private def box12112_25_gram90_run64 : Option (Grid 12) := box12112_25_gram90_run64Rows.map Grid.ofRows
private theorem box12112_25_gram90_run64_eq : (box12112_25_gram90_run32.bind (run row12112Orientation.signs 7 0xa653a643a3724372a342a6326471)) = box12112_25_gram90_run64 := by decide +kernel

private theorem box12112_25_gram90_run : box12112_25_gram89_left.bind (run row12112Orientation.signs 71 0xa653a643a3724372a342a63264714271436174ba6498b48374834263a253a721a32184902163a253a1324081a3418490648042804398a3b761979076936521639582b372a17271328491708140819271907197614361a72161978196b37692769176b26371632163b372b86276327032849143919761619791767283b26381636532813271326132803260322130) = box12112_25_gram90_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0xa653a643a3724372a342a63264714271436174ba6498b48374834263a253a721a32184902163a253a1324081a3418490648042804398a3b761979076936521639582b372a17271328491708140819271907197614361a72161978196b37692769176b26371632163b372b86276327032849143919761619791767283b26381636532813271326132803260322130 box12112_25_gram90_run0_eq (run_from_eq row12112Orientation.signs 32 7 0xa653a643a3724372a342a63264714271436174ba6498b48374834263a253a721a32184902163a253a1324081a3418490648042804398a3b761979076936521639582b372a1727132849170814081 box12112_25_gram90_run32_eq (box12112_25_gram90_run64_eq))

def box12112_25_gram90 : Tree 12 := .close 71 0xa653a643a3724372a342a63264714271436174ba6498b48374834263a253a721a32184902163a253a1324081a3418490648042804398a3b761979076936521639582b372a17271328491708140819271907197614361a72161978196b37692769176b26371632163b372b86276327032849143919761619791767283b26381636532813271326132803260322130
private theorem box12112_25_gram90_checked : box12112_25_gram90.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram89_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram90_run (by decide +kernel)

private def box12112_25_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram89_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram91_run0 : Option (Grid 12) := box12112_25_gram91_run0Rows.map Grid.ofRows
private theorem box12112_25_gram91_run0_eq : (box12112_25_gram89_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram91_run0 := by decide +kernel

private theorem box12112_25_gram91_run : box12112_25_gram89_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram91_run0 :=
  box12112_25_gram91_run0_eq

def box12112_25_gram91 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram91_checked : box12112_25_gram91.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram89_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram91_run (by decide +kernel)

def box12112_25_gram89 : Tree 12 := .split 7 0xa194917292867683867372638632 2 3 (37878349838528) box12112_25_gram90 box12112_25_gram91
private theorem box12112_25_gram89_checked : box12112_25_gram89.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram88_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram89_run box12112_25_gram89_left_eq box12112_25_gram89_right_eq box12112_25_gram90_checked box12112_25_gram91_checked

private def box12112_25_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram88_right.bind (run row12112Orientation.signs 1 0x8673))).map Grid.toRows)
private def box12112_25_gram92_run0 : Option (Grid 12) := box12112_25_gram92_run0Rows.map Grid.ofRows
private theorem box12112_25_gram92_run0_eq : (box12112_25_gram88_right.bind (run row12112Orientation.signs 1 0x8673)) = box12112_25_gram92_run0 := by decide +kernel

private theorem box12112_25_gram92_run : box12112_25_gram88_right.bind (run row12112Orientation.signs 1 0x8673) = box12112_25_gram92_run0 :=
  box12112_25_gram92_run0_eq

private def box12112_25_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram92_run0 0 0 2 3 (37878349838528) false).map Grid.toRows)
private def box12112_25_gram92_left : Option (Grid 12) := box12112_25_gram92_leftRows.map Grid.ofRows
private theorem box12112_25_gram92_left_eq : splitChild? row12112Orientation.signs box12112_25_gram92_run0 0 0 2 3 (37878349838528) false = box12112_25_gram92_left := by decide +kernel

private def box12112_25_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram92_run0 0 0 2 3 (37878349838528) true).map Grid.toRows)
private def box12112_25_gram92_right : Option (Grid 12) := box12112_25_gram92_rightRows.map Grid.ofRows
private theorem box12112_25_gram92_right_eq : splitChild? row12112Orientation.signs box12112_25_gram92_run0 0 0 2 3 (37878349838528) true = box12112_25_gram92_right := by decide +kernel

private def box12112_25_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram92_left.bind (run row12112Orientation.signs 27 0x4031b372849143919071819691767163216370326197b376b276a1948163763261979176728375639172506265327132613260322130))).map Grid.toRows)
private def box12112_25_gram93_run0 : Option (Grid 12) := box12112_25_gram93_run0Rows.map Grid.ofRows
private theorem box12112_25_gram93_run0_eq : (box12112_25_gram92_left.bind (run row12112Orientation.signs 27 0x4031b372849143919071819691767163216370326197b376b276a1948163763261979176728375639172506265327132613260322130)) = box12112_25_gram93_run0 := by decide +kernel

private theorem box12112_25_gram93_run : box12112_25_gram92_left.bind (run row12112Orientation.signs 27 0x4031b372849143919071819691767163216370326197b376b276a1948163763261979176728375639172506265327132613260322130) = box12112_25_gram93_run0 :=
  box12112_25_gram93_run0_eq

private def box12112_25_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram93_run0 0 0 2 8 (-169399664885373) false).map Grid.toRows)
private def box12112_25_gram93_left : Option (Grid 12) := box12112_25_gram93_leftRows.map Grid.ofRows
private theorem box12112_25_gram93_left_eq : splitChild? row12112Orientation.signs box12112_25_gram93_run0 0 0 2 8 (-169399664885373) false = box12112_25_gram93_left := by decide +kernel

private def box12112_25_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram93_run0 0 0 2 8 (-169399664885373) true).map Grid.toRows)
private def box12112_25_gram93_right : Option (Grid 12) := box12112_25_gram93_rightRows.map Grid.ofRows
private theorem box12112_25_gram93_right_eq : splitChild? row12112Orientation.signs box12112_25_gram93_run0 0 0 2 8 (-169399664885373) true = box12112_25_gram93_right := by decide +kernel

private def box12112_25_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram93_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_25_gram94_run0 : Option (Grid 12) := box12112_25_gram94_run0Rows.map Grid.ofRows
private theorem box12112_25_gram94_run0_eq : (box12112_25_gram93_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_25_gram94_run0 := by decide +kernel

private theorem box12112_25_gram94_run : box12112_25_gram93_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_25_gram94_run0 :=
  box12112_25_gram94_run0_eq

def box12112_25_gram94 : Tree 12 := .close 1 0x8120
private theorem box12112_25_gram94_checked : box12112_25_gram94.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram93_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram94_run (by decide +kernel)

private def box12112_25_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram93_right.bind (run row12112Orientation.signs 32 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a984978342632163a2539582a172713264814081927190714361a3416031a721432184904398a3b76197429681969176a2857285a87593659065978321639582a17275327132703264814081927190716031a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032))).map Grid.toRows)
private def box12112_25_gram95_run0 : Option (Grid 12) := box12112_25_gram95_run0Rows.map Grid.ofRows
private theorem box12112_25_gram95_run0_eq : (box12112_25_gram93_right.bind (run row12112Orientation.signs 32 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a984978342632163a2539582a172713264814081927190714361a3416031a721432184904398a3b76197429681969176a2857285a87593659065978321639582a17275327132703264814081927190716031a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032)) = box12112_25_gram95_run0 := by decide +kernel

private def box12112_25_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram95_run0.bind (run row12112Orientation.signs 32 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a984978342632163a2539582a172713264814081927190714361a3416031a721432184904398a3b76197429681969176a2857285a87593659065978321639582a17275327132))).map Grid.toRows)
private def box12112_25_gram95_run32 : Option (Grid 12) := box12112_25_gram95_run32Rows.map Grid.ofRows
private theorem box12112_25_gram95_run32_eq : (box12112_25_gram95_run0.bind (run row12112Orientation.signs 32 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a984978342632163a2539582a172713264814081927190714361a3416031a721432184904398a3b76197429681969176a2857285a87593659065978321639582a17275327132)) = box12112_25_gram95_run32 := by decide +kernel

private def box12112_25_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram95_run32.bind (run row12112Orientation.signs 32 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a98497834263))).map Grid.toRows)
private def box12112_25_gram95_run64 : Option (Grid 12) := box12112_25_gram95_run64Rows.map Grid.ofRows
private theorem box12112_25_gram95_run64_eq : (box12112_25_gram95_run32.bind (run row12112Orientation.signs 32 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a98497834263)) = box12112_25_gram95_run64 := by decide +kernel

private def box12112_25_gram95_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram95_run64.bind (run row12112Orientation.signs 32 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196))).map Grid.toRows)
private def box12112_25_gram95_run96 : Option (Grid 12) := box12112_25_gram95_run96Rows.map Grid.ofRows
private theorem box12112_25_gram95_run96_eq : (box12112_25_gram95_run64.bind (run row12112Orientation.signs 32 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196)) = box12112_25_gram95_run96 := by decide +kernel

private def box12112_25_gram95_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram95_run96.bind (run row12112Orientation.signs 28 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321))).map Grid.toRows)
private def box12112_25_gram95_run128 : Option (Grid 12) := box12112_25_gram95_run128Rows.map Grid.ofRows
private theorem box12112_25_gram95_run128_eq : (box12112_25_gram95_run96.bind (run row12112Orientation.signs 28 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321)) = box12112_25_gram95_run128 := by decide +kernel

private theorem box12112_25_gram95_run : box12112_25_gram93_right.bind (run row12112Orientation.signs 156 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a984978342632163a2539582a172713264814081927190714361a3416031a721432184904398a3b76197429681969176a2857285a87593659065978321639582a17275327132703264814081927190716031a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032) = box12112_25_gram95_run128 :=
  run_from_eq row12112Orientation.signs 32 124 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a984978342632163a2539582a172713264814081927190714361a3416031a721432184904398a3b76197429681969176a2857285a87593659065978321639582a17275327132703264814081927190716031a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032 box12112_25_gram95_run0_eq (run_from_eq row12112Orientation.signs 32 92 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a984978342632163a2539582a172713264814081927190714361a3416031a721432184904398a3b76197429681969176a2857285a87593659065978321639582a17275327132 box12112_25_gram95_run32_eq (run_from_eq row12112Orientation.signs 32 60 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a98497834263 box12112_25_gram95_run64_eq (run_from_eq row12112Orientation.signs 32 28 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196 box12112_25_gram95_run96_eq (box12112_25_gram95_run128_eq))))

def box12112_25_gram95 : Tree 12 := .close 156 0xa432a27143214296927672a49274a16464a342a39783748342632163a653a25374a243a2a372a742a342a6327432643271324271a3214321849074ba4398619793659065a194a964978342632163a653a2539582a172a632b4326432713240819271427190716031a721a321432174ba4398a3b761978196917672859365a194a984978342632163a2539582a1727532b43264328132713270329271a3414231a7214321849043986197917693659065a194a984978342632163a2539582a172713264814081927190714361a3416031a721432184904398a3b76197429681969176a2857285a87593659065978321639582a17275327132703264814081927190716031a721849061979176a2857285a875936590659582a172753265327132703240819271a7219286a285728575825382508281328032
private theorem box12112_25_gram95_checked : box12112_25_gram95.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram93_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram95_run (by decide +kernel)

def box12112_25_gram93 : Tree 12 := .split 27 0x4031b372849143919071819691767163216370326197b376b276a1948163763261979176728375639172506265327132613260322130 2 8 (-169399664885373) box12112_25_gram94 box12112_25_gram95
private theorem box12112_25_gram93_checked : box12112_25_gram93.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram92_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram93_run box12112_25_gram93_left_eq box12112_25_gram93_right_eq box12112_25_gram94_checked box12112_25_gram95_checked

private def box12112_25_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram92_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram96_run0 : Option (Grid 12) := box12112_25_gram96_run0Rows.map Grid.ofRows
private theorem box12112_25_gram96_run0_eq : (box12112_25_gram92_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram96_run0 := by decide +kernel

private theorem box12112_25_gram96_run : box12112_25_gram92_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram96_run0 :=
  box12112_25_gram96_run0_eq

def box12112_25_gram96 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram96_checked : box12112_25_gram96.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram92_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram96_run (by decide +kernel)

def box12112_25_gram92 : Tree 12 := .split 1 0x8673 2 3 (37878349838528) box12112_25_gram93 box12112_25_gram96
private theorem box12112_25_gram92_checked : box12112_25_gram92.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram88_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram92_run box12112_25_gram92_left_eq box12112_25_gram92_right_eq box12112_25_gram93_checked box12112_25_gram96_checked

def box12112_25_gram88 : Tree 12 := .split 7 0x90319365958291729286a2859285 3 6 (-39348759127148) box12112_25_gram89 box12112_25_gram92
private theorem box12112_25_gram88_checked : box12112_25_gram88.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram86_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram88_run box12112_25_gram88_left_eq box12112_25_gram88_right_eq box12112_25_gram89_checked box12112_25_gram92_checked

def box12112_25_gram86 : Tree 12 := .split 3 0x728365322130 2 8 (-177453264581515) box12112_25_gram87 box12112_25_gram88
private theorem box12112_25_gram86_checked : box12112_25_gram86.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram85_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram86_run box12112_25_gram86_left_eq box12112_25_gram86_right_eq box12112_25_gram87_checked box12112_25_gram88_checked

private def box12112_25_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram85_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_25_gram97_run0 : Option (Grid 12) := box12112_25_gram97_run0Rows.map Grid.ofRows
private theorem box12112_25_gram97_run0_eq : (box12112_25_gram85_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_25_gram97_run0 := by decide +kernel

private theorem box12112_25_gram97_run : box12112_25_gram85_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_25_gram97_run0 :=
  box12112_25_gram97_run0_eq

def box12112_25_gram97 : Tree 12 := .close 1 0x8032
private theorem box12112_25_gram97_checked : box12112_25_gram97.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram85_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram97_run (by decide +kernel)

def box12112_25_gram85 : Tree 12 := .split 4 0x6172768372636130 2 3 (48621715325979) box12112_25_gram86 box12112_25_gram97
private theorem box12112_25_gram85_checked : box12112_25_gram85.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram83_right = true :=
  Tree.checkToFrom_split_eq box12112_25_gram85_run box12112_25_gram85_left_eq box12112_25_gram85_right_eq box12112_25_gram86_checked box12112_25_gram97_checked

def box12112_25_gram83 : Tree 12 := .split 3 0x213072838632 3 6 (-51155392891709) box12112_25_gram84 box12112_25_gram85
theorem box12112_25_gram83_checked : box12112_25_gram83.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram82_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram83_run box12112_25_gram83_left_eq box12112_25_gram83_right_eq box12112_25_gram84_checked box12112_25_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
