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
private def box12112_25_gram905_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram904_left.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_25_gram905_run0 : Option (Grid 12) := box12112_25_gram905_run0Rows.map Grid.ofRows
private theorem box12112_25_gram905_run0_eq : (box12112_25_gram904_left.bind (run row12112Orientation.signs 1 0x2130)) = box12112_25_gram905_run0 := by decide +kernel

private theorem box12112_25_gram905_run : box12112_25_gram904_left.bind (run row12112Orientation.signs 1 0x2130) = box12112_25_gram905_run0 :=
  box12112_25_gram905_run0_eq

private def box12112_25_gram905_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram905_run0 0 0 3 6 (43297677224781) false).map Grid.toRows)
private def box12112_25_gram905_left : Option (Grid 12) := box12112_25_gram905_leftRows.map Grid.ofRows
private theorem box12112_25_gram905_left_eq : splitChild? row12112Orientation.signs box12112_25_gram905_run0 0 0 3 6 (43297677224781) false = box12112_25_gram905_left := by decide +kernel

private def box12112_25_gram905_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_25_gram905_run0 0 0 3 6 (43297677224781) true).map Grid.toRows)
private def box12112_25_gram905_right : Option (Grid 12) := box12112_25_gram905_rightRows.map Grid.ofRows
private theorem box12112_25_gram905_right_eq : splitChild? row12112Orientation.signs box12112_25_gram905_run0 0 0 3 6 (43297677224781) true = box12112_25_gram905_right := by decide +kernel

private def box12112_25_gram906_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram905_left.bind (run row12112Orientation.signs 32 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b13281326132513242512130a6b8b3875496958653863286a8b542a5b873b563b263826381636382a152b832a632653251322130a2b8b38753863286a8b5b873b563b263b8328632b38786b382b3b873b263b832b387b873b263516351b2b832b387b873b563b263b372b172b832b173b263b372728372637683b263865265326132))).map Grid.toRows)
private def box12112_25_gram906_run0 : Option (Grid 12) := box12112_25_gram906_run0Rows.map Grid.ofRows
private theorem box12112_25_gram906_run0_eq : (box12112_25_gram905_left.bind (run row12112Orientation.signs 32 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b13281326132513242512130a6b8b3875496958653863286a8b542a5b873b563b263826381636382a152b832a632653251322130a2b8b38753863286a8b5b873b563b263b8328632b38786b382b3b873b263b832b387b873b263516351b2b832b387b873b563b263b372b172b832b173b263b372728372637683b263865265326132)) = box12112_25_gram906_run0 := by decide +kernel

private def box12112_25_gram906_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram906_run0.bind (run row12112Orientation.signs 32 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b13281326132513242512130a6b8b3875496958653863286a8b542a5b873b563b263826381636382a152b832a632653251322130a2b8b38753863286a8b5b873b563))).map Grid.toRows)
private def box12112_25_gram906_run32 : Option (Grid 12) := box12112_25_gram906_run32Rows.map Grid.ofRows
private theorem box12112_25_gram906_run32_eq : (box12112_25_gram906_run0.bind (run row12112Orientation.signs 32 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b13281326132513242512130a6b8b3875496958653863286a8b542a5b873b563b263826381636382a152b832a632653251322130a2b8b38753863286a8b5b873b563)) = box12112_25_gram906_run32 := by decide +kernel

private def box12112_25_gram906_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram906_run32.bind (run row12112Orientation.signs 14 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b132))).map Grid.toRows)
private def box12112_25_gram906_run64 : Option (Grid 12) := box12112_25_gram906_run64Rows.map Grid.ofRows
private theorem box12112_25_gram906_run64_eq : (box12112_25_gram906_run32.bind (run row12112Orientation.signs 14 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b132)) = box12112_25_gram906_run64 := by decide +kernel

private theorem box12112_25_gram906_run : box12112_25_gram905_left.bind (run row12112Orientation.signs 78 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b13281326132513242512130a6b8b3875496958653863286a8b542a5b873b563b263826381636382a152b832a632653251322130a2b8b38753863286a8b5b873b563b263b8328632b38786b382b3b873b263b832b387b873b263516351b2b832b387b873b563b263b372b172b832b173b263b372728372637683b263865265326132) = box12112_25_gram906_run64 :=
  run_from_eq row12112Orientation.signs 32 46 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b13281326132513242512130a6b8b3875496958653863286a8b542a5b873b563b263826381636382a152b832a632653251322130a2b8b38753863286a8b5b873b563b263b8328632b38786b382b3b873b263b832b387b873b263516351b2b832b387b873b563b263b372b172b832b173b263b372728372637683b263865265326132 box12112_25_gram906_run0_eq (run_from_eq row12112Orientation.signs 32 14 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b13281326132513242512130a6b8b3875496958653863286a8b542a5b873b563b263826381636382a152b832a632653251322130a2b8b38753863286a8b5b873b563 box12112_25_gram906_run32_eq (box12112_25_gram906_run64_eq))

def box12112_25_gram906 : Tree 12 := .close 78 0x52415431423151ba5386a186a8b5b1a5b873b56343b286326532b13281326132513242512130a6b8b3875496958653863286a8b542a5b873b563b263826381636382a152b832a632653251322130a2b8b38753863286a8b5b873b563b263b8328632b38786b382b3b873b263b832b387b873b263516351b2b832b387b873b563b263b372b172b832b173b263b372728372637683b263865265326132
private theorem box12112_25_gram906_checked : box12112_25_gram906.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram905_left = true :=
  Tree.checkToFrom_close_eq box12112_25_gram906_run (by decide +kernel)

private def box12112_25_gram907_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_25_gram905_right.bind (run row12112Orientation.signs 9 0x865286326532826363828263638286526532))).map Grid.toRows)
private def box12112_25_gram907_run0 : Option (Grid 12) := box12112_25_gram907_run0Rows.map Grid.ofRows
private theorem box12112_25_gram907_run0_eq : (box12112_25_gram905_right.bind (run row12112Orientation.signs 9 0x865286326532826363828263638286526532)) = box12112_25_gram907_run0 := by decide +kernel

private theorem box12112_25_gram907_run : box12112_25_gram905_right.bind (run row12112Orientation.signs 9 0x865286326532826363828263638286526532) = box12112_25_gram907_run0 :=
  box12112_25_gram907_run0_eq

def box12112_25_gram907 : Tree 12 := .close 9 0x865286326532826363828263638286526532
private theorem box12112_25_gram907_checked : box12112_25_gram907.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram905_right = true :=
  Tree.checkToFrom_close_eq box12112_25_gram907_run (by decide +kernel)

def box12112_25_gram905 : Tree 12 := .split 1 0x2130 3 6 (43297677224781) box12112_25_gram906 box12112_25_gram907
theorem box12112_25_gram905_checked : box12112_25_gram905.checkToFrom row12112Orientation.signs (fun _ => false) box12112_25_gram904_left = true :=
  Tree.checkToFrom_split_eq box12112_25_gram905_run box12112_25_gram905_left_eq box12112_25_gram905_right_eq box12112_25_gram906_checked box12112_25_gram907_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
