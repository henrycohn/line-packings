module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29424Box05.Bounds

/-! # Gram checks for row 29424 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box29424_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram0_left.bind (run row29424Orientation.signs 1 0x8720))).map Grid.toRows)
private def box29424_5_gram1_run0 : Option (Grid 12) := box29424_5_gram1_run0Rows.map Grid.ofRows
private theorem box29424_5_gram1_run0_eq : (box29424_5_gram0_left.bind (run row29424Orientation.signs 1 0x8720)) = box29424_5_gram1_run0 := by decide +kernel

private theorem box29424_5_gram1_run : box29424_5_gram0_left.bind (run row29424Orientation.signs 1 0x8720) = box29424_5_gram1_run0 :=
  box29424_5_gram1_run0_eq

private def box29424_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram1_run0 0 0 2 4 (-101950244670196) false).map Grid.toRows)
private def box29424_5_gram1_left : Option (Grid 12) := box29424_5_gram1_leftRows.map Grid.ofRows
private theorem box29424_5_gram1_left_eq : splitChild? row29424Orientation.signs box29424_5_gram1_run0 0 0 2 4 (-101950244670196) false = box29424_5_gram1_left := by decide +kernel

private def box29424_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram1_run0 0 0 2 4 (-101950244670196) true).map Grid.toRows)
private def box29424_5_gram1_right : Option (Grid 12) := box29424_5_gram1_rightRows.map Grid.ofRows
private theorem box29424_5_gram1_right_eq : splitChild? row29424Orientation.signs box29424_5_gram1_run0 0 0 2 4 (-101950244670196) true = box29424_5_gram1_right := by decide +kernel

private def box29424_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram1_left.bind (run row29424Orientation.signs 11 0x86218470874081408472806242316021812021748420))).map Grid.toRows)
private def box29424_5_gram2_run0 : Option (Grid 12) := box29424_5_gram2_run0Rows.map Grid.ofRows
private theorem box29424_5_gram2_run0_eq : (box29424_5_gram1_left.bind (run row29424Orientation.signs 11 0x86218470874081408472806242316021812021748420)) = box29424_5_gram2_run0 := by decide +kernel

private theorem box29424_5_gram2_run : box29424_5_gram1_left.bind (run row29424Orientation.signs 11 0x86218470874081408472806242316021812021748420) = box29424_5_gram2_run0 :=
  box29424_5_gram2_run0_eq

private def box29424_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram2_run0 0 0 2 4 (-139791729588393) false).map Grid.toRows)
private def box29424_5_gram2_left : Option (Grid 12) := box29424_5_gram2_leftRows.map Grid.ofRows
private theorem box29424_5_gram2_left_eq : splitChild? row29424Orientation.signs box29424_5_gram2_run0 0 0 2 4 (-139791729588393) false = box29424_5_gram2_left := by decide +kernel

private def box29424_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram2_run0 0 0 2 4 (-139791729588393) true).map Grid.toRows)
private def box29424_5_gram2_right : Option (Grid 12) := box29424_5_gram2_rightRows.map Grid.ofRows
private theorem box29424_5_gram2_right_eq : splitChild? row29424Orientation.signs box29424_5_gram2_run0 0 0 2 4 (-139791729588393) true = box29424_5_gram2_right := by decide +kernel

private def box29424_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram2_left.bind (run row29424Orientation.signs 1 0x4120))).map Grid.toRows)
private def box29424_5_gram3_run0 : Option (Grid 12) := box29424_5_gram3_run0Rows.map Grid.ofRows
private theorem box29424_5_gram3_run0_eq : (box29424_5_gram2_left.bind (run row29424Orientation.signs 1 0x4120)) = box29424_5_gram3_run0 := by decide +kernel

private theorem box29424_5_gram3_run : box29424_5_gram2_left.bind (run row29424Orientation.signs 1 0x4120) = box29424_5_gram3_run0 :=
  box29424_5_gram3_run0_eq

def box29424_5_gram3 : Tree 12 := .close 1 0x4120
private theorem box29424_5_gram3_checked : box29424_5_gram3.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram3_run (by decide +kernel)

private def box29424_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram2_right.bind (run row29424Orientation.signs 32 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084706280425471a0517541a47084707140a187a087a186a68460848764867270625061a051a4707140a087a186a684608461748764a68276828672706250617680a4707140a287a0876084617487648672706286216021764081407140218460846174a0828672706281428042862176408140a287608486728472874276428042))).map Grid.toRows)
private def box29424_5_gram4_run0 : Option (Grid 12) := box29424_5_gram4_run0Rows.map Grid.ofRows
private theorem box29424_5_gram4_run0_eq : (box29424_5_gram2_right.bind (run row29424Orientation.signs 32 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084706280425471a0517541a47084707140a187a087a186a68460848764867270625061a051a4707140a087a186a684608461748764a68276828672706250617680a4707140a287a0876084617487648672706286216021764081407140218460846174a0828672706281428042862176408140a287608486728472874276428042)) = box29424_5_gram4_run0 := by decide +kernel

private def box29424_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram4_run0.bind (run row29424Orientation.signs 32 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084706280425471a0517541a47084707140a187a087a186a68460848764867270625061a051a4707140a087a186a684608461748764a68276828672706250617680))).map Grid.toRows)
private def box29424_5_gram4_run32 : Option (Grid 12) := box29424_5_gram4_run32Rows.map Grid.ofRows
private theorem box29424_5_gram4_run32_eq : (box29424_5_gram4_run0.bind (run row29424Orientation.signs 32 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084706280425471a0517541a47084707140a187a087a186a68460848764867270625061a051a4707140a087a186a684608461748764a68276828672706250617680)) = box29424_5_gram4_run32 := by decide +kernel

private def box29424_5_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram4_run32.bind (run row29424Orientation.signs 32 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084))).map Grid.toRows)
private def box29424_5_gram4_run64 : Option (Grid 12) := box29424_5_gram4_run64Rows.map Grid.ofRows
private theorem box29424_5_gram4_run64_eq : (box29424_5_gram4_run32.bind (run row29424Orientation.signs 32 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084)) = box29424_5_gram4_run64 := by decide +kernel

private def box29424_5_gram4_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram4_run64.bind (run row29424Orientation.signs 29 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374))).map Grid.toRows)
private def box29424_5_gram4_run96 : Option (Grid 12) := box29424_5_gram4_run96Rows.map Grid.ofRows
private theorem box29424_5_gram4_run96_eq : (box29424_5_gram4_run64.bind (run row29424Orientation.signs 29 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374)) = box29424_5_gram4_run96 := by decide +kernel

private theorem box29424_5_gram4_run : box29424_5_gram2_right.bind (run row29424Orientation.signs 125 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084706280425471a0517541a47084707140a187a087a186a68460848764867270625061a051a4707140a087a186a684608461748764a68276828672706250617680a4707140a287a0876084617487648672706286216021764081407140218460846174a0828672706281428042862176408140a287608486728472874276428042) = box29424_5_gram4_run96 :=
  run_from_eq row29424Orientation.signs 32 93 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084706280425471a0517541a47084707140a187a087a186a68460848764867270625061a051a4707140a087a186a684608461748764a68276828672706250617680a4707140a287a0876084617487648672706286216021764081407140218460846174a0828672706281428042862176408140a287608486728472874276428042 box29424_5_gram4_run0_eq (run_from_eq row29424Orientation.signs 32 61 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084706280425471a0517541a47084707140a187a087a186a68460848764867270625061a051a4707140a087a186a684608461748764a68276828672706250617680 box29424_5_gram4_run32_eq (run_from_eq row29424Orientation.signs 32 29 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084 box29424_5_gram4_run64_eq (box29424_5_gram4_run96_eq)))

def box29424_5_gram4 : Tree 12 := .close 125 0x807487647054768270828672847276428042428184705470814075a884a787a581a5a48585a475a3a470847085407540a340541050a4a084a374706280425471a0517541a4708470714075a885a7a18750a4a0846084217487647682706280425471a05175418621a47084708540734081407140a18750a46084706280425471a0517541a47084707140a187a087a186a68460848764867270625061a051a4707140a087a186a684608461748764a68276828672706250617680a4707140a287a0876084617487648672706286216021764081407140218460846174a0828672706281428042862176408140a287608486728472874276428042
private theorem box29424_5_gram4_checked : box29424_5_gram4.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram4_run (by decide +kernel)

def box29424_5_gram2 : Tree 12 := .split 11 0x86218470874081408472806242316021812021748420 2 4 (-139791729588393) box29424_5_gram3 box29424_5_gram4
private theorem box29424_5_gram2_checked : box29424_5_gram2.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram2_run box29424_5_gram2_left_eq box29424_5_gram2_right_eq box29424_5_gram3_checked box29424_5_gram4_checked

private def box29424_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram1_right.bind (run row29424Orientation.signs 6 0x706260312170617460747642))).map Grid.toRows)
private def box29424_5_gram5_run0 : Option (Grid 12) := box29424_5_gram5_run0Rows.map Grid.ofRows
private theorem box29424_5_gram5_run0_eq : (box29424_5_gram1_right.bind (run row29424Orientation.signs 6 0x706260312170617460747642)) = box29424_5_gram5_run0 := by decide +kernel

private theorem box29424_5_gram5_run : box29424_5_gram1_right.bind (run row29424Orientation.signs 6 0x706260312170617460747642) = box29424_5_gram5_run0 :=
  box29424_5_gram5_run0_eq

private def box29424_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram5_run0 0 0 2 4 (-60466899453941) false).map Grid.toRows)
private def box29424_5_gram5_left : Option (Grid 12) := box29424_5_gram5_leftRows.map Grid.ofRows
private theorem box29424_5_gram5_left_eq : splitChild? row29424Orientation.signs box29424_5_gram5_run0 0 0 2 4 (-60466899453941) false = box29424_5_gram5_left := by decide +kernel

private def box29424_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29424Orientation.signs box29424_5_gram5_run0 0 0 2 4 (-60466899453941) true).map Grid.toRows)
private def box29424_5_gram5_right : Option (Grid 12) := box29424_5_gram5_rightRows.map Grid.ofRows
private theorem box29424_5_gram5_right_eq : splitChild? row29424Orientation.signs box29424_5_gram5_run0 0 0 2 4 (-60466899453941) true = box29424_5_gram5_right := by decide +kernel

private def box29424_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram5_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140))).map Grid.toRows)
private def box29424_5_gram6_run0 : Option (Grid 12) := box29424_5_gram6_run0Rows.map Grid.ofRows
private theorem box29424_5_gram6_run0_eq : (box29424_5_gram5_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140)) = box29424_5_gram6_run0 := by decide +kernel

private theorem box29424_5_gram6_run : box29424_5_gram5_left.bind (run row29424Orientation.signs 6 0x312032403241214021747140) = box29424_5_gram6_run0 :=
  box29424_5_gram6_run0_eq

def box29424_5_gram6 : Tree 12 := .close 6 0x312032403241214021747140
private theorem box29424_5_gram6_checked : box29424_5_gram6.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box29424_5_gram6_run (by decide +kernel)

private def box29424_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29424_5_gram5_right.bind (run row29424Orientation.signs 4 0x4321324021403210))).map Grid.toRows)
private def box29424_5_gram7_run0 : Option (Grid 12) := box29424_5_gram7_run0Rows.map Grid.ofRows
private theorem box29424_5_gram7_run0_eq : (box29424_5_gram5_right.bind (run row29424Orientation.signs 4 0x4321324021403210)) = box29424_5_gram7_run0 := by decide +kernel

private theorem box29424_5_gram7_run : box29424_5_gram5_right.bind (run row29424Orientation.signs 4 0x4321324021403210) = box29424_5_gram7_run0 :=
  box29424_5_gram7_run0_eq

def box29424_5_gram7 : Tree 12 := .close 4 0x4321324021403210
private theorem box29424_5_gram7_checked : box29424_5_gram7.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box29424_5_gram7_run (by decide +kernel)

def box29424_5_gram5 : Tree 12 := .split 6 0x706260312170617460747642 2 4 (-60466899453941) box29424_5_gram6 box29424_5_gram7
private theorem box29424_5_gram5_checked : box29424_5_gram5.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box29424_5_gram5_run box29424_5_gram5_left_eq box29424_5_gram5_right_eq box29424_5_gram6_checked box29424_5_gram7_checked

def box29424_5_gram1 : Tree 12 := .split 1 0x8720 2 4 (-101950244670196) box29424_5_gram2 box29424_5_gram5
theorem box29424_5_gram1_checked : box29424_5_gram1.checkToFrom row29424Orientation.signs (fun _ => false) box29424_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box29424_5_gram1_run box29424_5_gram1_left_eq box29424_5_gram1_right_eq box29424_5_gram2_checked box29424_5_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
