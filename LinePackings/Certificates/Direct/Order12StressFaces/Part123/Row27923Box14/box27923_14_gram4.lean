module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27923Box14.Bounds

/-! # Gram checks for row 27923 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27923_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram3_left.bind (run row27923Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27923_14_gram4_run0 : Option (Grid 12) := box27923_14_gram4_run0Rows.map Grid.ofRows
private theorem box27923_14_gram4_run0_eq : (box27923_14_gram3_left.bind (run row27923Orientation.signs 1 0xb753)) = box27923_14_gram4_run0 := by decide +kernel

private theorem box27923_14_gram4_run : box27923_14_gram3_left.bind (run row27923Orientation.signs 1 0xb753) = box27923_14_gram4_run0 :=
  box27923_14_gram4_run0_eq

private def box27923_14_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram4_run0 0 0 1 7 (-73829708764666) false).map Grid.toRows)
private def box27923_14_gram4_left : Option (Grid 12) := box27923_14_gram4_leftRows.map Grid.ofRows
private theorem box27923_14_gram4_left_eq : splitChild? row27923Orientation.signs box27923_14_gram4_run0 0 0 1 7 (-73829708764666) false = box27923_14_gram4_left := by decide +kernel

private def box27923_14_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram4_run0 0 0 1 7 (-73829708764666) true).map Grid.toRows)
private def box27923_14_gram4_right : Option (Grid 12) := box27923_14_gram4_rightRows.map Grid.ofRows
private theorem box27923_14_gram4_right_eq : splitChild? row27923Orientation.signs box27923_14_gram4_run0 0 0 1 7 (-73829708764666) true = box27923_14_gram4_right := by decide +kernel

private def box27923_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram4_left.bind (run row27923Orientation.signs 32 0x32b121303210b27332b121303210b27332b121303210b27332b12130b175b783b27332b121303210b398b973b27332b1b39821b5b175b783b973b273321097b873b8b39821b5b175b783b973))).map Grid.toRows)
private def box27923_14_gram5_run0 : Option (Grid 12) := box27923_14_gram5_run0Rows.map Grid.ofRows
private theorem box27923_14_gram5_run0_eq : (box27923_14_gram4_left.bind (run row27923Orientation.signs 32 0x32b121303210b27332b121303210b27332b121303210b27332b12130b175b783b27332b121303210b398b973b27332b1b39821b5b175b783b973b273321097b873b8b39821b5b175b783b973)) = box27923_14_gram5_run0 := by decide +kernel

private def box27923_14_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram5_run0.bind (run row27923Orientation.signs 6 0x32b121303210b27332b12130))).map Grid.toRows)
private def box27923_14_gram5_run32 : Option (Grid 12) := box27923_14_gram5_run32Rows.map Grid.ofRows
private theorem box27923_14_gram5_run32_eq : (box27923_14_gram5_run0.bind (run row27923Orientation.signs 6 0x32b121303210b27332b12130)) = box27923_14_gram5_run32 := by decide +kernel

private theorem box27923_14_gram5_run : box27923_14_gram4_left.bind (run row27923Orientation.signs 38 0x32b121303210b27332b121303210b27332b121303210b27332b12130b175b783b27332b121303210b398b973b27332b1b39821b5b175b783b973b273321097b873b8b39821b5b175b783b973) = box27923_14_gram5_run32 :=
  run_from_eq row27923Orientation.signs 32 6 0x32b121303210b27332b121303210b27332b121303210b27332b12130b175b783b27332b121303210b398b973b27332b1b39821b5b175b783b973b273321097b873b8b39821b5b175b783b973 box27923_14_gram5_run0_eq (box27923_14_gram5_run32_eq)

private def box27923_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram5_run32 0 0 1 7 (-93211423815898) false).map Grid.toRows)
private def box27923_14_gram5_left : Option (Grid 12) := box27923_14_gram5_leftRows.map Grid.ofRows
private theorem box27923_14_gram5_left_eq : splitChild? row27923Orientation.signs box27923_14_gram5_run32 0 0 1 7 (-93211423815898) false = box27923_14_gram5_left := by decide +kernel

private def box27923_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27923Orientation.signs box27923_14_gram5_run32 0 0 1 7 (-93211423815898) true).map Grid.toRows)
private def box27923_14_gram5_right : Option (Grid 12) := box27923_14_gram5_rightRows.map Grid.ofRows
private theorem box27923_14_gram5_right_eq : splitChild? row27923Orientation.signs box27923_14_gram5_run32 0 0 1 7 (-93211423815898) true = box27923_14_gram5_right := by decide +kernel

private def box27923_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram5_left.bind (run row27923Orientation.signs 19 0xb73171b5b175b783b152b231b3212130321073b8b287b175b75332b15371b271827121303210))).map Grid.toRows)
private def box27923_14_gram6_run0 : Option (Grid 12) := box27923_14_gram6_run0Rows.map Grid.ofRows
private theorem box27923_14_gram6_run0_eq : (box27923_14_gram5_left.bind (run row27923Orientation.signs 19 0xb73171b5b175b783b152b231b3212130321073b8b287b175b75332b15371b271827121303210)) = box27923_14_gram6_run0 := by decide +kernel

private theorem box27923_14_gram6_run : box27923_14_gram5_left.bind (run row27923Orientation.signs 19 0xb73171b5b175b783b152b231b3212130321073b8b287b175b75332b15371b271827121303210) = box27923_14_gram6_run0 :=
  box27923_14_gram6_run0_eq

def box27923_14_gram6 : Tree 12 := .close 19 0xb73171b5b175b783b152b231b3212130321073b8b287b175b75332b15371b271827121303210
private theorem box27923_14_gram6_checked : box27923_14_gram6.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box27923_14_gram6_run (by decide +kernel)

private def box27923_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram5_right.bind (run row27923Orientation.signs 5 0xb731b175b783b173b371))).map Grid.toRows)
private def box27923_14_gram7_run0 : Option (Grid 12) := box27923_14_gram7_run0Rows.map Grid.ofRows
private theorem box27923_14_gram7_run0_eq : (box27923_14_gram5_right.bind (run row27923Orientation.signs 5 0xb731b175b783b173b371)) = box27923_14_gram7_run0 := by decide +kernel

private theorem box27923_14_gram7_run : box27923_14_gram5_right.bind (run row27923Orientation.signs 5 0xb731b175b783b173b371) = box27923_14_gram7_run0 :=
  box27923_14_gram7_run0_eq

def box27923_14_gram7 : Tree 12 := .close 5 0xb731b175b783b173b371
private theorem box27923_14_gram7_checked : box27923_14_gram7.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram5_right = true :=
  Tree.checkToFrom_close_eq box27923_14_gram7_run (by decide +kernel)

def box27923_14_gram5 : Tree 12 := .split 38 0x32b121303210b27332b121303210b27332b121303210b27332b12130b175b783b27332b121303210b398b973b27332b1b39821b5b175b783b973b273321097b873b8b39821b5b175b783b973 1 7 (-93211423815898) box27923_14_gram6 box27923_14_gram7
private theorem box27923_14_gram5_checked : box27923_14_gram5.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram4_left = true :=
  Tree.checkToFrom_split_eq box27923_14_gram5_run box27923_14_gram5_left_eq box27923_14_gram5_right_eq box27923_14_gram6_checked box27923_14_gram7_checked

private def box27923_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27923_14_gram4_right.bind (run row27923Orientation.signs 10 0xb731b1757154b783b7535471537173b871545471))).map Grid.toRows)
private def box27923_14_gram8_run0 : Option (Grid 12) := box27923_14_gram8_run0Rows.map Grid.ofRows
private theorem box27923_14_gram8_run0_eq : (box27923_14_gram4_right.bind (run row27923Orientation.signs 10 0xb731b1757154b783b7535471537173b871545471)) = box27923_14_gram8_run0 := by decide +kernel

private theorem box27923_14_gram8_run : box27923_14_gram4_right.bind (run row27923Orientation.signs 10 0xb731b1757154b783b7535471537173b871545471) = box27923_14_gram8_run0 :=
  box27923_14_gram8_run0_eq

def box27923_14_gram8 : Tree 12 := .close 10 0xb731b1757154b783b7535471537173b871545471
private theorem box27923_14_gram8_checked : box27923_14_gram8.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram4_right = true :=
  Tree.checkToFrom_close_eq box27923_14_gram8_run (by decide +kernel)

def box27923_14_gram4 : Tree 12 := .split 1 0xb753 1 7 (-73829708764666) box27923_14_gram5 box27923_14_gram8
theorem box27923_14_gram4_checked : box27923_14_gram4.checkToFrom row27923Orientation.signs (fun _ => false) box27923_14_gram3_left = true :=
  Tree.checkToFrom_split_eq box27923_14_gram4_run box27923_14_gram4_left_eq box27923_14_gram4_right_eq box27923_14_gram5_checked box27923_14_gram8_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
