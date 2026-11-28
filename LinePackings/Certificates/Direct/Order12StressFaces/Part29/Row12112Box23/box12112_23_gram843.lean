module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box23.Bounds

/-! # Gram checks for row 12112 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_23_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram842_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_23_gram843_run0 : Option (Grid 12) := box12112_23_gram843_run0Rows.map Grid.ofRows
private theorem box12112_23_gram843_run0_eq : (box12112_23_gram842_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_23_gram843_run0 := by decide +kernel

private theorem box12112_23_gram843_run : box12112_23_gram842_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_23_gram843_run0 :=
  box12112_23_gram843_run0_eq

private def box12112_23_gram843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram843_run0 0 0 3 6 (42514645235178) false).map Grid.toRows)
private def box12112_23_gram843_left : Option (Grid 12) := box12112_23_gram843_leftRows.map Grid.ofRows
private theorem box12112_23_gram843_left_eq : splitChild? row12112Orientation.signs box12112_23_gram843_run0 0 0 3 6 (42514645235178) false = box12112_23_gram843_left := by decide +kernel

private def box12112_23_gram843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_23_gram843_run0 0 0 3 6 (42514645235178) true).map Grid.toRows)
private def box12112_23_gram843_right : Option (Grid 12) := box12112_23_gram843_rightRows.map Grid.ofRows
private theorem box12112_23_gram843_right_eq : splitChild? row12112Orientation.signs box12112_23_gram843_run0 0 0 3 6 (42514645235178) true = box12112_23_gram843_right := by decide +kernel

private def box12112_23_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram843_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382863286b3b387b873b832b263b372b173b263b372728372637683b2635162865265326132))).map Grid.toRows)
private def box12112_23_gram844_run0 : Option (Grid 12) := box12112_23_gram844_run0Rows.map Grid.ofRows
private theorem box12112_23_gram844_run0_eq : (box12112_23_gram843_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382863286b3b387b873b832b263b372b173b263b372728372637683b2635162865265326132)) = box12112_23_gram844_run0 := by decide +kernel

private def box12112_23_gram844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram844_run0.bind (run row12112Orientation.signs 4 0x51bab1a5b563a152))).map Grid.toRows)
private def box12112_23_gram844_run32 : Option (Grid 12) := box12112_23_gram844_run32Rows.map Grid.ofRows
private theorem box12112_23_gram844_run32_eq : (box12112_23_gram844_run0.bind (run row12112Orientation.signs 4 0x51bab1a5b563a152)) = box12112_23_gram844_run32 := by decide +kernel

private theorem box12112_23_gram844_run : box12112_23_gram843_left.bind (run row12112Orientation.signs 36 0x51bab1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382863286b3b387b873b832b263b372b173b263b372728372637683b2635162865265326132) = box12112_23_gram844_run32 :=
  run_from_eq row12112Orientation.signs 32 4 0x51bab1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382863286b3b387b873b832b263b372b173b263b372728372637683b2635162865265326132 box12112_23_gram844_run0_eq (box12112_23_gram844_run32_eq)

def box12112_23_gram844 : Tree 12 := .close 36 0x51bab1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382863286b3b387b873b832b263b372b173b263b372728372637683b2635162865265326132
private theorem box12112_23_gram844_checked : box12112_23_gram844.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram843_left = true :=
  Tree.checkToFrom_close_eq box12112_23_gram844_run (by decide +kernel)

private def box12112_23_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_23_gram843_right.bind (run row12112Orientation.signs 5 0x86328263638286526532))).map Grid.toRows)
private def box12112_23_gram845_run0 : Option (Grid 12) := box12112_23_gram845_run0Rows.map Grid.ofRows
private theorem box12112_23_gram845_run0_eq : (box12112_23_gram843_right.bind (run row12112Orientation.signs 5 0x86328263638286526532)) = box12112_23_gram845_run0 := by decide +kernel

private theorem box12112_23_gram845_run : box12112_23_gram843_right.bind (run row12112Orientation.signs 5 0x86328263638286526532) = box12112_23_gram845_run0 :=
  box12112_23_gram845_run0_eq

def box12112_23_gram845 : Tree 12 := .close 5 0x86328263638286526532
private theorem box12112_23_gram845_checked : box12112_23_gram845.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram843_right = true :=
  Tree.checkToFrom_close_eq box12112_23_gram845_run (by decide +kernel)

def box12112_23_gram843 : Tree 12 := .split 1 0x2130 3 6 (42514645235178) box12112_23_gram844 box12112_23_gram845
theorem box12112_23_gram843_checked : box12112_23_gram843.checkToFrom row12112Orientation.signs (fun _ => false) box12112_23_gram842_left = true :=
  Tree.checkToFrom_split_eq box12112_23_gram843_run box12112_23_gram843_left_eq box12112_23_gram843_right_eq box12112_23_gram844_checked box12112_23_gram845_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
