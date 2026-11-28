module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box24.Bounds

/-! # Gram checks for row 12112 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_24_gram883_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram882_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_24_gram883_run0 : Option (Grid 12) := box12112_24_gram883_run0Rows.map Grid.ofRows
private theorem box12112_24_gram883_run0_eq : (box12112_24_gram882_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_24_gram883_run0 := by decide +kernel

private theorem box12112_24_gram883_run : box12112_24_gram882_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_24_gram883_run0 :=
  box12112_24_gram883_run0_eq

private def box12112_24_gram883_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram883_run0 0 0 3 6 (42905690736319) false).map Grid.toRows)
private def box12112_24_gram883_left : Option (Grid 12) := box12112_24_gram883_leftRows.map Grid.ofRows
private theorem box12112_24_gram883_left_eq : splitChild? row12112Orientation.signs box12112_24_gram883_run0 0 0 3 6 (42905690736319) false = box12112_24_gram883_left := by decide +kernel

private def box12112_24_gram883_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_24_gram883_run0 0 0 3 6 (42905690736319) true).map Grid.toRows)
private def box12112_24_gram883_right : Option (Grid 12) := box12112_24_gram883_rightRows.map Grid.ofRows
private theorem box12112_24_gram883_right_eq : splitChild? row12112Orientation.signs box12112_24_gram883_run0 0 0 3 6 (42905690736319) true = box12112_24_gram883_right := by decide +kernel

private def box12112_24_gram884_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram883_left.bind (run row12112Orientation.signs 32 0x51baa1b5b1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382b8328632b38782b3b873b263b832b387b87351b2b832b563b263b372b172b173b263b372728372637683b263865265326132))).map Grid.toRows)
private def box12112_24_gram884_run0 : Option (Grid 12) := box12112_24_gram884_run0Rows.map Grid.ofRows
private theorem box12112_24_gram884_run0_eq : (box12112_24_gram883_left.bind (run row12112Orientation.signs 32 0x51baa1b5b1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382b8328632b38782b3b873b263b832b387b87351b2b832b563b263b372b172b173b263b372728372637683b263865265326132)) = box12112_24_gram884_run0 := by decide +kernel

private def box12112_24_gram884_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram884_run0.bind (run row12112Orientation.signs 12 0x51baa1b5b1a5b563a1526532b13251322130a2b8b3875386))).map Grid.toRows)
private def box12112_24_gram884_run32 : Option (Grid 12) := box12112_24_gram884_run32Rows.map Grid.ofRows
private theorem box12112_24_gram884_run32_eq : (box12112_24_gram884_run0.bind (run row12112Orientation.signs 12 0x51baa1b5b1a5b563a1526532b13251322130a2b8b3875386)) = box12112_24_gram884_run32 := by decide +kernel

private theorem box12112_24_gram884_run : box12112_24_gram883_left.bind (run row12112Orientation.signs 44 0x51baa1b5b1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382b8328632b38782b3b873b263b832b387b87351b2b832b563b263b372b172b173b263b372728372637683b263865265326132) = box12112_24_gram884_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x51baa1b5b1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382b8328632b38782b3b873b263b832b387b87351b2b832b563b263b372b172b173b263b372728372637683b263865265326132 box12112_24_gram884_run0_eq (box12112_24_gram884_run32_eq)

def box12112_24_gram884 : Tree 12 := .close 44 0x51baa1b5b1a5b563a1526532b13251322130a2b8b38753863286a8b5b873b563b26351636382b8328632b38782b3b873b263b832b387b87351b2b832b563b263b372b172b173b263b372728372637683b263865265326132
private theorem box12112_24_gram884_checked : box12112_24_gram884.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram883_left = true :=
  Tree.checkToFrom_close_eq box12112_24_gram884_run (by decide +kernel)

private def box12112_24_gram885_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_24_gram883_right.bind (run row12112Orientation.signs 7 0x8652863265328263638286526532))).map Grid.toRows)
private def box12112_24_gram885_run0 : Option (Grid 12) := box12112_24_gram885_run0Rows.map Grid.ofRows
private theorem box12112_24_gram885_run0_eq : (box12112_24_gram883_right.bind (run row12112Orientation.signs 7 0x8652863265328263638286526532)) = box12112_24_gram885_run0 := by decide +kernel

private theorem box12112_24_gram885_run : box12112_24_gram883_right.bind (run row12112Orientation.signs 7 0x8652863265328263638286526532) = box12112_24_gram885_run0 :=
  box12112_24_gram885_run0_eq

def box12112_24_gram885 : Tree 12 := .close 7 0x8652863265328263638286526532
private theorem box12112_24_gram885_checked : box12112_24_gram885.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram883_right = true :=
  Tree.checkToFrom_close_eq box12112_24_gram885_run (by decide +kernel)

def box12112_24_gram883 : Tree 12 := .split 1 0x2130 3 6 (42905690736319) box12112_24_gram884 box12112_24_gram885
theorem box12112_24_gram883_checked : box12112_24_gram883.checkToFrom row12112Orientation.signs (fun _ => false) box12112_24_gram882_left = true :=
  Tree.checkToFrom_split_eq box12112_24_gram883_run box12112_24_gram883_left_eq box12112_24_gram883_right_eq box12112_24_gram884_checked box12112_24_gram885_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
