module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box11.Bounds

/-! # Gram checks for row 27923 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_11_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_11_gram3_left.bind (run row27923Orientation.signs 26 0x9152b39871b4b783b9739273925395b8b39885b792b7b475b973547197b8b783b9739573857395b873b8b39885b7b783b973b753))).map Grid.toRows)
private def box27923_11_gram4_run0 : Option (Grid 12) := box27923_11_gram4_run0Rows.map Grid.ofRows
private theorem box27923_11_gram4_run0_eq : (box27923_11_gram3_left.bind (run row27923Orientation.signs 26 0x9152b39871b4b783b9739273925395b8b39885b792b7b475b973547197b8b783b9739573857395b873b8b39885b7b783b973b753)) = box27923_11_gram4_run0 := by decide +kernel

private theorem box27923_11_gram4_run : box27923_11_gram3_left.bind (run row27923Orientation.signs 26 0x9152b39871b4b783b9739273925395b8b39885b792b7b475b973547197b8b783b9739573857395b873b8b39885b7b783b973b753) = box27923_11_gram4_run0 :=
  box27923_11_gram4_run0_eq

private def box27923_11_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_11_gram4_run0 0 0 1 7 (-74586431705437) false).map Grid.toRows)
private def box27923_11_gram4_left : Option (Grid 12) := box27923_11_gram4_leftRows.map Grid.ofRows
private theorem box27923_11_gram4_left_eq : splitChild? row27923Orientation.signs box27923_11_gram4_run0 0 0 1 7 (-74586431705437) false = box27923_11_gram4_left := by decide +kernel

private def box27923_11_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_11_gram4_run0 0 0 1 7 (-74586431705437) true).map Grid.toRows)
private def box27923_11_gram4_right : Option (Grid 12) := box27923_11_gram4_rightRows.map Grid.ofRows
private theorem box27923_11_gram4_right_eq : splitChild? row27923Orientation.signs box27923_11_gram4_run0 0 0 1 7 (-74586431705437) true = box27923_11_gram4_right := by decide +kernel

private def box27923_11_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_11_gram4_left.bind (run row27923Orientation.signs 32 0x3051503150212130321053b7b78332b150b1b7312130b2103210b398b198b17521b38193b783b973b27332b1b031321091b8b39821b5b175b783b973b273b1739173))).map Grid.toRows)
private def box27923_11_gram5_run0 : Option (Grid 12) := box27923_11_gram5_run0Rows.map Grid.ofRows
private theorem box27923_11_gram5_run0_eq : (box27923_11_gram4_left.bind (run row27923Orientation.signs 32 0x3051503150212130321053b7b78332b150b1b7312130b2103210b398b198b17521b38193b783b973b27332b1b031321091b8b39821b5b175b783b973b273b1739173)) = box27923_11_gram5_run0 := by decide +kernel

private def box27923_11_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_11_gram5_run0.bind (run row27923Orientation.signs 1 0x3051))).map Grid.toRows)
private def box27923_11_gram5_run32 : Option (Grid 12) := box27923_11_gram5_run32Rows.map Grid.ofRows
private theorem box27923_11_gram5_run32_eq : (box27923_11_gram5_run0.bind (run row27923Orientation.signs 1 0x3051)) = box27923_11_gram5_run32 := by decide +kernel

private theorem box27923_11_gram5_run : box27923_11_gram4_left.bind (run row27923Orientation.signs 33 0x3051503150212130321053b7b78332b150b1b7312130b2103210b398b198b17521b38193b783b973b27332b1b031321091b8b39821b5b175b783b973b273b1739173) = box27923_11_gram5_run32 :=
  run_from_eq row27923Orientation.signs 32 1 0x3051503150212130321053b7b78332b150b1b7312130b2103210b398b198b17521b38193b783b973b27332b1b031321091b8b39821b5b175b783b973b273b1739173 box27923_11_gram5_run0_eq (box27923_11_gram5_run32_eq)

def box27923_11_gram5 : Tree 12 := .close 33 0x3051503150212130321053b7b78332b150b1b7312130b2103210b398b198b17521b38193b783b973b27332b1b031321091b8b39821b5b175b783b973b273b1739173
private theorem box27923_11_gram5_checked : box27923_11_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_gram4_left = true :=
  Tree.checkToFrom_close_eq box27923_11_gram5_run (by decide +kernel)

private def box27923_11_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_11_gram4_right.bind (run row27923Orientation.signs 5 0xb731b17571b4b173b471))).map Grid.toRows)
private def box27923_11_gram6_run0 : Option (Grid 12) := box27923_11_gram6_run0Rows.map Grid.ofRows
private theorem box27923_11_gram6_run0_eq : (box27923_11_gram4_right.bind (run row27923Orientation.signs 5 0xb731b17571b4b173b471)) = box27923_11_gram6_run0 := by decide +kernel

private theorem box27923_11_gram6_run : box27923_11_gram4_right.bind (run row27923Orientation.signs 5 0xb731b17571b4b173b471) = box27923_11_gram6_run0 :=
  box27923_11_gram6_run0_eq

def box27923_11_gram6 : Tree 12 := .close 5 0xb731b17571b4b173b471
private theorem box27923_11_gram6_checked : box27923_11_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_gram4_right = true :=
  Tree.checkToFrom_close_eq box27923_11_gram6_run (by decide +kernel)

def box27923_11_gram4 : Tree 12 := .split 26 0x9152b39871b4b783b9739273925395b8b39885b792b7b475b973547197b8b783b9739573857395b873b8b39885b7b783b973b753 1 7 (-74586431705437) box27923_11_gram5 box27923_11_gram6
theorem box27923_11_gram4_checked : box27923_11_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_11_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_11_gram4_run box27923_11_gram4_left_eq box27923_11_gram4_right_eq box27923_11_gram5_checked box27923_11_gram6_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
