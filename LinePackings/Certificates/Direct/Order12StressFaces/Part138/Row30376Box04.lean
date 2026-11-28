module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30376Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 30376 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box30376_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row30376Pattern row30376Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box30376_4_start : Option (Grid 12) := box30376_4_startRows.map Grid.ofRows
private theorem box30376_4_start_eq : (some (angleStart row30376Pattern row30376Cuts (206004498580110, 206373934487043))) = box30376_4_start := by decide +kernel

private def box30376_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_4_start.bind (run row30376Orientation.signs 12 0x3286a2766583638772867063536263a872a832a895b7a083))).map Grid.toRows)
private def box30376_4_gram0_run0 : Option (Grid 12) := box30376_4_gram0_run0Rows.map Grid.ofRows
private theorem box30376_4_gram0_run0_eq : (box30376_4_start.bind (run row30376Orientation.signs 12 0x3286a2766583638772867063536263a872a832a895b7a083)) = box30376_4_gram0_run0 := by decide +kernel

private theorem box30376_4_gram0_run : box30376_4_start.bind (run row30376Orientation.signs 12 0x3286a2766583638772867063536263a872a832a895b7a083) = box30376_4_gram0_run0 :=
  box30376_4_gram0_run0_eq

private def box30376_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_4_gram0_run0 0 0 5 6 (88187183242530) false).map Grid.toRows)
private def box30376_4_gram0_left : Option (Grid 12) := box30376_4_gram0_leftRows.map Grid.ofRows
private theorem box30376_4_gram0_left_eq : splitChild? row30376Orientation.signs box30376_4_gram0_run0 0 0 5 6 (88187183242530) false = box30376_4_gram0_left := by decide +kernel

private def box30376_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_4_gram0_run0 0 0 5 6 (88187183242530) true).map Grid.toRows)
private def box30376_4_gram0_right : Option (Grid 12) := box30376_4_gram0_rightRows.map Grid.ofRows
private theorem box30376_4_gram0_right_eq : splitChild? row30376Orientation.signs box30376_4_gram0_run0 0 0 5 6 (88187183242530) true = box30376_4_gram0_right := by decide +kernel

private def box30376_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_4_gram0_left.bind (run row30376Orientation.signs 32 0xb652653232a05386b265a0b465b3a263ba53b362b05265324051504132a040bab4975497a0b49753b0524051504140ba95b7b4975497a0b4a0639753b0a26082405140ba95b7b4975497a0638063ba5397536082b05295b7b375507375a8a586a563b3625386b265))).map Grid.toRows)
private def box30376_4_gram1_run0 : Option (Grid 12) := box30376_4_gram1_run0Rows.map Grid.ofRows
private theorem box30376_4_gram1_run0_eq : (box30376_4_gram0_left.bind (run row30376Orientation.signs 32 0xb652653232a05386b265a0b465b3a263ba53b362b05265324051504132a040bab4975497a0b49753b0524051504140ba95b7b4975497a0b4a0639753b0a26082405140ba95b7b4975497a0638063ba5397536082b05295b7b375507375a8a586a563b3625386b265)) = box30376_4_gram1_run0 := by decide +kernel

private def box30376_4_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_4_gram1_run0.bind (run row30376Orientation.signs 20 0xb652653232a05386b265a0b465b3a263ba53b362b05265324051504132a040bab4975497a0b49753))).map Grid.toRows)
private def box30376_4_gram1_run32 : Option (Grid 12) := box30376_4_gram1_run32Rows.map Grid.ofRows
private theorem box30376_4_gram1_run32_eq : (box30376_4_gram1_run0.bind (run row30376Orientation.signs 20 0xb652653232a05386b265a0b465b3a263ba53b362b05265324051504132a040bab4975497a0b49753)) = box30376_4_gram1_run32 := by decide +kernel

private theorem box30376_4_gram1_run : box30376_4_gram0_left.bind (run row30376Orientation.signs 52 0xb652653232a05386b265a0b465b3a263ba53b362b05265324051504132a040bab4975497a0b49753b0524051504140ba95b7b4975497a0b4a0639753b0a26082405140ba95b7b4975497a0638063ba5397536082b05295b7b375507375a8a586a563b3625386b265) = box30376_4_gram1_run32 :=
  run_from_eq row30376Orientation.signs 32 20 0xb652653232a05386b265a0b465b3a263ba53b362b05265324051504132a040bab4975497a0b49753b0524051504140ba95b7b4975497a0b4a0639753b0a26082405140ba95b7b4975497a0638063ba5397536082b05295b7b375507375a8a586a563b3625386b265 box30376_4_gram1_run0_eq (box30376_4_gram1_run32_eq)

def box30376_4_gram1 : Tree 12 := .close 52 0xb652653232a05386b265a0b465b3a263ba53b362b05265324051504132a040bab4975497a0b49753b0524051504140ba95b7b4975497a0b4a0639753b0a26082405140ba95b7b4975497a0638063ba5397536082b05295b7b375507375a8a586a563b3625386b265
private theorem box30376_4_gram1_checked : box30376_4_gram1.checkToFrom row30376Orientation.signs (fun _ => false) box30376_4_gram0_left = true :=
  Tree.checkToFrom_close_eq box30376_4_gram1_run (by decide +kernel)

private def box30376_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_4_gram0_right.bind (run row30376Orientation.signs 13 0x2150506260823165806360826152806360826583806321535362))).map Grid.toRows)
private def box30376_4_gram2_run0 : Option (Grid 12) := box30376_4_gram2_run0Rows.map Grid.ofRows
private theorem box30376_4_gram2_run0_eq : (box30376_4_gram0_right.bind (run row30376Orientation.signs 13 0x2150506260823165806360826152806360826583806321535362)) = box30376_4_gram2_run0 := by decide +kernel

private theorem box30376_4_gram2_run : box30376_4_gram0_right.bind (run row30376Orientation.signs 13 0x2150506260823165806360826152806360826583806321535362) = box30376_4_gram2_run0 :=
  box30376_4_gram2_run0_eq

private def box30376_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_4_gram2_run0 0 0 5 6 (119889349271788) false).map Grid.toRows)
private def box30376_4_gram2_left : Option (Grid 12) := box30376_4_gram2_leftRows.map Grid.ofRows
private theorem box30376_4_gram2_left_eq : splitChild? row30376Orientation.signs box30376_4_gram2_run0 0 0 5 6 (119889349271788) false = box30376_4_gram2_left := by decide +kernel

private def box30376_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30376Orientation.signs box30376_4_gram2_run0 0 0 5 6 (119889349271788) true).map Grid.toRows)
private def box30376_4_gram2_right : Option (Grid 12) := box30376_4_gram2_rightRows.map Grid.ofRows
private theorem box30376_4_gram2_right_eq : splitChild? row30376Orientation.signs box30376_4_gram2_run0 0 0 5 6 (119889349271788) true = box30376_4_gram2_right := by decide +kernel

private def box30376_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_4_gram2_left.bind (run row30376Orientation.signs 32 0xa3424251215043b9549742a5b47550625471712071b995b742b7549791a470a32150a120712075a895b7b497a586a276b3755073a563a063a95397536082b36295b742a7a5867586538672863286b2658265))).map Grid.toRows)
private def box30376_4_gram3_run0 : Option (Grid 12) := box30376_4_gram3_run0Rows.map Grid.ofRows
private theorem box30376_4_gram3_run0_eq : (box30376_4_gram2_left.bind (run row30376Orientation.signs 32 0xa3424251215043b9549742a5b47550625471712071b995b742b7549791a470a32150a120712075a895b7b497a586a276b3755073a563a063a95397536082b36295b742a7a5867586538672863286b2658265)) = box30376_4_gram3_run0 := by decide +kernel

private def box30376_4_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_4_gram3_run0.bind (run row30376Orientation.signs 9 0xa3424251215043b9549742a5b47550625471))).map Grid.toRows)
private def box30376_4_gram3_run32 : Option (Grid 12) := box30376_4_gram3_run32Rows.map Grid.ofRows
private theorem box30376_4_gram3_run32_eq : (box30376_4_gram3_run0.bind (run row30376Orientation.signs 9 0xa3424251215043b9549742a5b47550625471)) = box30376_4_gram3_run32 := by decide +kernel

private theorem box30376_4_gram3_run : box30376_4_gram2_left.bind (run row30376Orientation.signs 41 0xa3424251215043b9549742a5b47550625471712071b995b742b7549791a470a32150a120712075a895b7b497a586a276b3755073a563a063a95397536082b36295b742a7a5867586538672863286b2658265) = box30376_4_gram3_run32 :=
  run_from_eq row30376Orientation.signs 32 9 0xa3424251215043b9549742a5b47550625471712071b995b742b7549791a470a32150a120712075a895b7b497a586a276b3755073a563a063a95397536082b36295b742a7a5867586538672863286b2658265 box30376_4_gram3_run0_eq (box30376_4_gram3_run32_eq)

def box30376_4_gram3 : Tree 12 := .close 41 0xa3424251215043b9549742a5b47550625471712071b995b742b7549791a470a32150a120712075a895b7b497a586a276b3755073a563a063a95397536082b36295b742a7a5867586538672863286b2658265
private theorem box30376_4_gram3_checked : box30376_4_gram3.checkToFrom row30376Orientation.signs (fun _ => false) box30376_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box30376_4_gram3_run (by decide +kernel)

private def box30376_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_4_gram2_right.bind (run row30376Orientation.signs 32 0x319696b5318591758165716591a4a19495746583a163716361536152a93254715361923095b792b791b75497538671863186218692b56185b26581657165658390838163716398536153756253626152))).map Grid.toRows)
private def box30376_4_gram4_run0 : Option (Grid 12) := box30376_4_gram4_run0Rows.map Grid.ofRows
private theorem box30376_4_gram4_run0_eq : (box30376_4_gram2_right.bind (run row30376Orientation.signs 32 0x319696b5318591758165716591a4a19495746583a163716361536152a93254715361923095b792b791b75497538671863186218692b56185b26581657165658390838163716398536153756253626152)) = box30376_4_gram4_run0 := by decide +kernel

private def box30376_4_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30376_4_gram4_run0.bind (run row30376Orientation.signs 8 0x319696b5318591758165716591a4a194))).map Grid.toRows)
private def box30376_4_gram4_run32 : Option (Grid 12) := box30376_4_gram4_run32Rows.map Grid.ofRows
private theorem box30376_4_gram4_run32_eq : (box30376_4_gram4_run0.bind (run row30376Orientation.signs 8 0x319696b5318591758165716591a4a194)) = box30376_4_gram4_run32 := by decide +kernel

private theorem box30376_4_gram4_run : box30376_4_gram2_right.bind (run row30376Orientation.signs 40 0x319696b5318591758165716591a4a19495746583a163716361536152a93254715361923095b792b791b75497538671863186218692b56185b26581657165658390838163716398536153756253626152) = box30376_4_gram4_run32 :=
  run_from_eq row30376Orientation.signs 32 8 0x319696b5318591758165716591a4a19495746583a163716361536152a93254715361923095b792b791b75497538671863186218692b56185b26581657165658390838163716398536153756253626152 box30376_4_gram4_run0_eq (box30376_4_gram4_run32_eq)

def box30376_4_gram4 : Tree 12 := .close 40 0x319696b5318591758165716591a4a19495746583a163716361536152a93254715361923095b792b791b75497538671863186218692b56185b26581657165658390838163716398536153756253626152
private theorem box30376_4_gram4_checked : box30376_4_gram4.checkToFrom row30376Orientation.signs (fun _ => false) box30376_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box30376_4_gram4_run (by decide +kernel)

def box30376_4_gram2 : Tree 12 := .split 13 0x2150506260823165806360826152806360826583806321535362 5 6 (119889349271788) box30376_4_gram3 box30376_4_gram4
private theorem box30376_4_gram2_checked : box30376_4_gram2.checkToFrom row30376Orientation.signs (fun _ => false) box30376_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box30376_4_gram2_run box30376_4_gram2_left_eq box30376_4_gram2_right_eq box30376_4_gram3_checked box30376_4_gram4_checked

def box30376_4_gram0 : Tree 12 := .split 12 0x3286a2766583638772867063536263a872a832a895b7a083 5 6 (88187183242530) box30376_4_gram1 box30376_4_gram2
private theorem box30376_4_gram0_checked : box30376_4_gram0.checkToFrom row30376Orientation.signs (fun _ => false) box30376_4_start = true :=
  Tree.checkToFrom_split_eq box30376_4_gram0_run box30376_4_gram0_left_eq box30376_4_gram0_right_eq box30376_4_gram1_checked box30376_4_gram2_checked

def box30376_4 : CoherenceTree 12 := .box box30376_4_gram0

theorem box30376_4_checked : box30376_4.withAngles row30376Pattern row30376Orientation.signs row30376Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row30376Pattern) (s := row30376Orientation.signs) (cuts := row30376Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box30376_4_gram0)
    box30376_4_start_eq box30376_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
