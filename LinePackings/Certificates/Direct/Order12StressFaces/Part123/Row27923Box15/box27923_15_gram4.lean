module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box15.Bounds

/-! # Gram checks for row 27923 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram3_left.bind (run row27923Orientation.signs 9 0x97b873b8b39871b4b475b9735471b783b753))).map Grid.toRows)
private def box27923_15_gram4_run0 : Option (Grid 12) := box27923_15_gram4_run0Rows.map Grid.ofRows
private theorem box27923_15_gram4_run0_eq : (box27923_15_gram3_left.bind (run row27923Orientation.signs 9 0x97b873b8b39871b4b475b9735471b783b753)) = box27923_15_gram4_run0 := by decide +kernel

private theorem box27923_15_gram4_run : box27923_15_gram3_left.bind (run row27923Orientation.signs 9 0x97b873b8b39871b4b475b9735471b783b753) = box27923_15_gram4_run0 :=
  box27923_15_gram4_run0_eq

private def box27923_15_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram4_run0 0 0 1 7 (-73085218859865) false).map Grid.toRows)
private def box27923_15_gram4_left : Option (Grid 12) := box27923_15_gram4_leftRows.map Grid.ofRows
private theorem box27923_15_gram4_left_eq : splitChild? row27923Orientation.signs box27923_15_gram4_run0 0 0 1 7 (-73085218859865) false = box27923_15_gram4_left := by decide +kernel

private def box27923_15_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram4_run0 0 0 1 7 (-73085218859865) true).map Grid.toRows)
private def box27923_15_gram4_right : Option (Grid 12) := box27923_15_gram4_rightRows.map Grid.ofRows
private theorem box27923_15_gram4_right_eq : splitChild? row27923Orientation.signs box27923_15_gram4_run0 0 0 1 7 (-73085218859865) true = box27923_15_gram4_right := by decide +kernel

private def box27923_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram4_left.bind (run row27923Orientation.signs 10 0xb175b783b398b973b398b783b97373b8b398b973))).map Grid.toRows)
private def box27923_15_gram5_run0 : Option (Grid 12) := box27923_15_gram5_run0Rows.map Grid.ofRows
private theorem box27923_15_gram5_run0_eq : (box27923_15_gram4_left.bind (run row27923Orientation.signs 10 0xb175b783b398b973b398b783b97373b8b398b973)) = box27923_15_gram5_run0 := by decide +kernel

private theorem box27923_15_gram5_run : box27923_15_gram4_left.bind (run row27923Orientation.signs 10 0xb175b783b398b973b398b783b97373b8b398b973) = box27923_15_gram5_run0 :=
  box27923_15_gram5_run0_eq

private def box27923_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram5_run0 0 0 1 7 (-92709384733118) false).map Grid.toRows)
private def box27923_15_gram5_left : Option (Grid 12) := box27923_15_gram5_leftRows.map Grid.ofRows
private theorem box27923_15_gram5_left_eq : splitChild? row27923Orientation.signs box27923_15_gram5_run0 0 0 1 7 (-92709384733118) false = box27923_15_gram5_left := by decide +kernel

private def box27923_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_15_gram5_run0 0 0 1 7 (-92709384733118) true).map Grid.toRows)
private def box27923_15_gram5_right : Option (Grid 12) := box27923_15_gram5_rightRows.map Grid.ofRows
private theorem box27923_15_gram5_right_eq : splitChild? row27923Orientation.signs box27923_15_gram5_run0 0 0 1 7 (-92709384733118) true = box27923_15_gram5_right := by decide +kernel

private def box27923_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram5_left.bind (run row27923Orientation.signs 32 0xb2313210b287b17582b3b783b15232b1b271b731b231b3212130321073b8b398b287b17521b3b783b973b753b15232b15371b231b321321073b8b398b28721b5b175b973b75353718271))).map Grid.toRows)
private def box27923_15_gram6_run0 : Option (Grid 12) := box27923_15_gram6_run0Rows.map Grid.ofRows
private theorem box27923_15_gram6_run0_eq : (box27923_15_gram5_left.bind (run row27923Orientation.signs 32 0xb2313210b287b17582b3b783b15232b1b271b731b231b3212130321073b8b398b287b17521b3b783b973b753b15232b15371b231b321321073b8b398b28721b5b175b973b75353718271)) = box27923_15_gram6_run0 := by decide +kernel

private def box27923_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram6_run0.bind (run row27923Orientation.signs 5 0xb2313210b287b17582b3))).map Grid.toRows)
private def box27923_15_gram6_run32 : Option (Grid 12) := box27923_15_gram6_run32Rows.map Grid.ofRows
private theorem box27923_15_gram6_run32_eq : (box27923_15_gram6_run0.bind (run row27923Orientation.signs 5 0xb2313210b287b17582b3)) = box27923_15_gram6_run32 := by decide +kernel

private theorem box27923_15_gram6_run : box27923_15_gram5_left.bind (run row27923Orientation.signs 37 0xb2313210b287b17582b3b783b15232b1b271b731b231b3212130321073b8b398b287b17521b3b783b973b753b15232b15371b231b321321073b8b398b28721b5b175b973b75353718271) = box27923_15_gram6_run32 :=
  run_from_eq row27923Orientation.signs 32 5 0xb2313210b287b17582b3b783b15232b1b271b731b231b3212130321073b8b398b287b17521b3b783b973b753b15232b15371b231b321321073b8b398b28721b5b175b973b75353718271 box27923_15_gram6_run0_eq (box27923_15_gram6_run32_eq)

def box27923_15_gram6 : Tree 12 := .close 37 0xb2313210b287b17582b3b783b15232b1b271b731b231b3212130321073b8b398b287b17521b3b783b973b753b15232b15371b231b321321073b8b398b28721b5b175b973b75353718271
private theorem box27923_15_gram6_checked : box27923_15_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box27923_15_gram6_run (by decide +kernel)

private def box27923_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram5_right.bind (run row27923Orientation.signs 6 0x73b8b73173b8b173b7535371))).map Grid.toRows)
private def box27923_15_gram7_run0 : Option (Grid 12) := box27923_15_gram7_run0Rows.map Grid.ofRows
private theorem box27923_15_gram7_run0_eq : (box27923_15_gram5_right.bind (run row27923Orientation.signs 6 0x73b8b73173b8b173b7535371)) = box27923_15_gram7_run0 := by decide +kernel

private theorem box27923_15_gram7_run : box27923_15_gram5_right.bind (run row27923Orientation.signs 6 0x73b8b73173b8b173b7535371) = box27923_15_gram7_run0 :=
  box27923_15_gram7_run0_eq

def box27923_15_gram7 : Tree 12 := .close 6 0x73b8b73173b8b173b7535371
private theorem box27923_15_gram7_checked : box27923_15_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram5_right = true :=
  Tree.checkToFrom_close_eq box27923_15_gram7_run (by decide +kernel)

def box27923_15_gram5 : Tree 12 := .split 10 0xb175b783b398b973b398b783b97373b8b398b973 1 7 (-92709384733118) box27923_15_gram6 box27923_15_gram7
private theorem box27923_15_gram5_checked : box27923_15_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram4_left = true :=
  Tree.checkToFrom_split_eq box27923_15_gram5_run box27923_15_gram5_left_eq box27923_15_gram5_right_eq box27923_15_gram6_checked box27923_15_gram7_checked

private def box27923_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_15_gram4_right.bind (run row27923Orientation.signs 3 0x547171545471))).map Grid.toRows)
private def box27923_15_gram8_run0 : Option (Grid 12) := box27923_15_gram8_run0Rows.map Grid.ofRows
private theorem box27923_15_gram8_run0_eq : (box27923_15_gram4_right.bind (run row27923Orientation.signs 3 0x547171545471)) = box27923_15_gram8_run0 := by decide +kernel

private theorem box27923_15_gram8_run : box27923_15_gram4_right.bind (run row27923Orientation.signs 3 0x547171545471) = box27923_15_gram8_run0 :=
  box27923_15_gram8_run0_eq

def box27923_15_gram8 : Tree 12 := .close 3 0x547171545471
private theorem box27923_15_gram8_checked : box27923_15_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram4_right = true :=
  Tree.checkToFrom_close_eq box27923_15_gram8_run (by decide +kernel)

def box27923_15_gram4 : Tree 12 := .split 9 0x97b873b8b39871b4b475b9735471b783b753 1 7 (-73085218859865) box27923_15_gram5 box27923_15_gram8
theorem box27923_15_gram4_checked : box27923_15_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_15_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_15_gram4_run box27923_15_gram4_left_eq box27923_15_gram4_right_eq box27923_15_gram5_checked box27923_15_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
