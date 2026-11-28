module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12157Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12157 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12157_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12157Pattern row12157Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box12157_6_start : Option (Grid 12) := box12157_6_startRows.map Grid.ofRows
private theorem box12157_6_start_eq : (some (angleStart row12157Pattern row12157Cuts (206004498580110, 206373934487043))) = box12157_6_start := by decide +kernel

private def box12157_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_start.bind (run row12157Orientation.signs 17 0x506221303210b6a9a9b67296a37521303210b6a9a9b697b621303210b69797b6b296))).map Grid.toRows)
private def box12157_6_gram0_run0 : Option (Grid 12) := box12157_6_gram0_run0Rows.map Grid.ofRows
private theorem box12157_6_gram0_run0_eq : (box12157_6_start.bind (run row12157Orientation.signs 17 0x506221303210b6a9a9b67296a37521303210b6a9a9b697b621303210b69797b6b296)) = box12157_6_gram0_run0 := by decide +kernel

private theorem box12157_6_gram0_run : box12157_6_start.bind (run row12157Orientation.signs 17 0x506221303210b6a9a9b67296a37521303210b6a9a9b697b621303210b69797b6b296) = box12157_6_gram0_run0 :=
  box12157_6_gram0_run0_eq

private def box12157_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_6_gram0_run0 0 0 5 11 (-124105862713947) false).map Grid.toRows)
private def box12157_6_gram0_left : Option (Grid 12) := box12157_6_gram0_leftRows.map Grid.ofRows
private theorem box12157_6_gram0_left_eq : splitChild? row12157Orientation.signs box12157_6_gram0_run0 0 0 5 11 (-124105862713947) false = box12157_6_gram0_left := by decide +kernel

private def box12157_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_6_gram0_run0 0 0 5 11 (-124105862713947) true).map Grid.toRows)
private def box12157_6_gram0_right : Option (Grid 12) := box12157_6_gram0_rightRows.map Grid.ofRows
private theorem box12157_6_gram0_right_eq : splitChild? row12157Orientation.signs box12157_6_gram0_run0 0 0 5 11 (-124105862713947) true = box12157_6_gram0_right := by decide +kernel

private def box12157_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram0_left.bind (run row12157Orientation.signs 1 0xb375))).map Grid.toRows)
private def box12157_6_gram1_run0 : Option (Grid 12) := box12157_6_gram1_run0Rows.map Grid.ofRows
private theorem box12157_6_gram1_run0_eq : (box12157_6_gram0_left.bind (run row12157Orientation.signs 1 0xb375)) = box12157_6_gram1_run0 := by decide +kernel

private theorem box12157_6_gram1_run : box12157_6_gram0_left.bind (run row12157Orientation.signs 1 0xb375) = box12157_6_gram1_run0 :=
  box12157_6_gram1_run0_eq

private def box12157_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_6_gram1_run0 0 0 5 11 (-165239898600495) false).map Grid.toRows)
private def box12157_6_gram1_left : Option (Grid 12) := box12157_6_gram1_leftRows.map Grid.ofRows
private theorem box12157_6_gram1_left_eq : splitChild? row12157Orientation.signs box12157_6_gram1_run0 0 0 5 11 (-165239898600495) false = box12157_6_gram1_left := by decide +kernel

private def box12157_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_6_gram1_run0 0 0 5 11 (-165239898600495) true).map Grid.toRows)
private def box12157_6_gram1_right : Option (Grid 12) := box12157_6_gram1_rightRows.map Grid.ofRows
private theorem box12157_6_gram1_right_eq : splitChild? row12157Orientation.signs box12157_6_gram1_run0 0 0 5 11 (-165239898600495) true = box12157_6_gram1_right := by decide +kernel

private def box12157_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram1_left.bind (run row12157Orientation.signs 32 0x90655093908350626052603293219021213032b85098b2939083938293625062635260329021321091b2635221303210b18381732130321032b887a5b2a5a285b265b173213032b895b6a8b5b6a5b375b265))).map Grid.toRows)
private def box12157_6_gram2_run0 : Option (Grid 12) := box12157_6_gram2_run0Rows.map Grid.ofRows
private theorem box12157_6_gram2_run0_eq : (box12157_6_gram1_left.bind (run row12157Orientation.signs 32 0x90655093908350626052603293219021213032b85098b2939083938293625062635260329021321091b2635221303210b18381732130321032b887a5b2a5a285b265b173213032b895b6a8b5b6a5b375b265)) = box12157_6_gram2_run0 := by decide +kernel

private def box12157_6_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram2_run0.bind (run row12157Orientation.signs 9 0x906550939083506260526032932190212130))).map Grid.toRows)
private def box12157_6_gram2_run32 : Option (Grid 12) := box12157_6_gram2_run32Rows.map Grid.ofRows
private theorem box12157_6_gram2_run32_eq : (box12157_6_gram2_run0.bind (run row12157Orientation.signs 9 0x906550939083506260526032932190212130)) = box12157_6_gram2_run32 := by decide +kernel

private theorem box12157_6_gram2_run : box12157_6_gram1_left.bind (run row12157Orientation.signs 41 0x90655093908350626052603293219021213032b85098b2939083938293625062635260329021321091b2635221303210b18381732130321032b887a5b2a5a285b265b173213032b895b6a8b5b6a5b375b265) = box12157_6_gram2_run32 :=
  run_from_eq row12157Orientation.signs 32 9 0x90655093908350626052603293219021213032b85098b2939083938293625062635260329021321091b2635221303210b18381732130321032b887a5b2a5a285b265b173213032b895b6a8b5b6a5b375b265 box12157_6_gram2_run0_eq (box12157_6_gram2_run32_eq)

def box12157_6_gram2 : Tree 12 := .close 41 0x90655093908350626052603293219021213032b85098b2939083938293625062635260329021321091b2635221303210b18381732130321032b887a5b2a5a285b265b173213032b895b6a8b5b6a5b375b265
private theorem box12157_6_gram2_checked : box12157_6_gram2.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box12157_6_gram2_run (by decide +kernel)

private def box12157_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram1_right.bind (run row12157Orientation.signs 3 0xa3b853b8a8b5))).map Grid.toRows)
private def box12157_6_gram3_run0 : Option (Grid 12) := box12157_6_gram3_run0Rows.map Grid.ofRows
private theorem box12157_6_gram3_run0_eq : (box12157_6_gram1_right.bind (run row12157Orientation.signs 3 0xa3b853b8a8b5)) = box12157_6_gram3_run0 := by decide +kernel

private theorem box12157_6_gram3_run : box12157_6_gram1_right.bind (run row12157Orientation.signs 3 0xa3b853b8a8b5) = box12157_6_gram3_run0 :=
  box12157_6_gram3_run0_eq

private def box12157_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_6_gram3_run0 0 0 6 11 (59975782287058) false).map Grid.toRows)
private def box12157_6_gram3_left : Option (Grid 12) := box12157_6_gram3_leftRows.map Grid.ofRows
private theorem box12157_6_gram3_left_eq : splitChild? row12157Orientation.signs box12157_6_gram3_run0 0 0 6 11 (59975782287058) false = box12157_6_gram3_left := by decide +kernel

private def box12157_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_6_gram3_run0 0 0 6 11 (59975782287058) true).map Grid.toRows)
private def box12157_6_gram3_right : Option (Grid 12) := box12157_6_gram3_rightRows.map Grid.ofRows
private theorem box12157_6_gram3_right_eq : splitChild? row12157Orientation.signs box12157_6_gram3_run0 0 0 6 11 (59975782287058) true = box12157_6_gram3_right := by decide +kernel

private def box12157_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6))).map Grid.toRows)
private def box12157_6_gram4_run0 : Option (Grid 12) := box12157_6_gram4_run0Rows.map Grid.ofRows
private theorem box12157_6_gram4_run0_eq : (box12157_6_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6)) = box12157_6_gram4_run0 := by decide +kernel

private theorem box12157_6_gram4_run : box12157_6_gram3_left.bind (run row12157Orientation.signs 4 0xb4a964a9a9b695b6) = box12157_6_gram4_run0 :=
  box12157_6_gram4_run0_eq

private def box12157_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_6_gram4_run0 0 0 5 11 (-144672880657221) false).map Grid.toRows)
private def box12157_6_gram4_left : Option (Grid 12) := box12157_6_gram4_leftRows.map Grid.ofRows
private theorem box12157_6_gram4_left_eq : splitChild? row12157Orientation.signs box12157_6_gram4_run0 0 0 5 11 (-144672880657221) false = box12157_6_gram4_left := by decide +kernel

private def box12157_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12157Orientation.signs box12157_6_gram4_run0 0 0 5 11 (-144672880657221) true).map Grid.toRows)
private def box12157_6_gram4_right : Option (Grid 12) := box12157_6_gram4_rightRows.map Grid.ofRows
private theorem box12157_6_gram4_right_eq : splitChild? row12157Orientation.signs box12157_6_gram4_run0 0 0 5 11 (-144672880657221) true = box12157_6_gram4_right := by decide +kernel

private def box12157_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram4_left.bind (run row12157Orientation.signs 32 0x80929082806260329041403186304310321040b6b4a6907682653265b083b0737063865391826082b362635297216380863021303210b2a53265a26391b260826352638021303210a365b1837083817386536082635260522130321087a586a563a5b2a5a2855083b1732130a3b853b832b8a8b586b5b375b265))).map Grid.toRows)
private def box12157_6_gram5_run0 : Option (Grid 12) := box12157_6_gram5_run0Rows.map Grid.ofRows
private theorem box12157_6_gram5_run0_eq : (box12157_6_gram4_left.bind (run row12157Orientation.signs 32 0x80929082806260329041403186304310321040b6b4a6907682653265b083b0737063865391826082b362635297216380863021303210b2a53265a26391b260826352638021303210a365b1837083817386536082635260522130321087a586a563a5b2a5a2855083b1732130a3b853b832b8a8b586b5b375b265)) = box12157_6_gram5_run0 := by decide +kernel

private def box12157_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram5_run0.bind (run row12157Orientation.signs 29 0x80929082806260329041403186304310321040b6b4a6907682653265b083b0737063865391826082b362635297216380863021303210b2a53265))).map Grid.toRows)
private def box12157_6_gram5_run32 : Option (Grid 12) := box12157_6_gram5_run32Rows.map Grid.ofRows
private theorem box12157_6_gram5_run32_eq : (box12157_6_gram5_run0.bind (run row12157Orientation.signs 29 0x80929082806260329041403186304310321040b6b4a6907682653265b083b0737063865391826082b362635297216380863021303210b2a53265)) = box12157_6_gram5_run32 := by decide +kernel

private theorem box12157_6_gram5_run : box12157_6_gram4_left.bind (run row12157Orientation.signs 61 0x80929082806260329041403186304310321040b6b4a6907682653265b083b0737063865391826082b362635297216380863021303210b2a53265a26391b260826352638021303210a365b1837083817386536082635260522130321087a586a563a5b2a5a2855083b1732130a3b853b832b8a8b586b5b375b265) = box12157_6_gram5_run32 :=
  run_from_eq row12157Orientation.signs 32 29 0x80929082806260329041403186304310321040b6b4a6907682653265b083b0737063865391826082b362635297216380863021303210b2a53265a26391b260826352638021303210a365b1837083817386536082635260522130321087a586a563a5b2a5a2855083b1732130a3b853b832b8a8b586b5b375b265 box12157_6_gram5_run0_eq (box12157_6_gram5_run32_eq)

def box12157_6_gram5 : Tree 12 := .close 61 0x80929082806260329041403186304310321040b6b4a6907682653265b083b0737063865391826082b362635297216380863021303210b2a53265a26391b260826352638021303210a365b1837083817386536082635260522130321087a586a563a5b2a5a2855083b1732130a3b853b832b8a8b586b5b375b265
private theorem box12157_6_gram5_checked : box12157_6_gram5.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box12157_6_gram5_run (by decide +kernel)

private def box12157_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram4_right.bind (run row12157Orientation.signs 31 0x321021b932b892b5b293b183b1738173b3929382917293626352321053b887a5b3929365635221303210a7b997212130329893b5b295936595baa8b5b265))).map Grid.toRows)
private def box12157_6_gram6_run0 : Option (Grid 12) := box12157_6_gram6_run0Rows.map Grid.ofRows
private theorem box12157_6_gram6_run0_eq : (box12157_6_gram4_right.bind (run row12157Orientation.signs 31 0x321021b932b892b5b293b183b1738173b3929382917293626352321053b887a5b3929365635221303210a7b997212130329893b5b295936595baa8b5b265)) = box12157_6_gram6_run0 := by decide +kernel

private theorem box12157_6_gram6_run : box12157_6_gram4_right.bind (run row12157Orientation.signs 31 0x321021b932b892b5b293b183b1738173b3929382917293626352321053b887a5b3929365635221303210a7b997212130329893b5b295936595baa8b5b265) = box12157_6_gram6_run0 :=
  box12157_6_gram6_run0_eq

def box12157_6_gram6 : Tree 12 := .close 31 0x321021b932b892b5b293b183b1738173b3929382917293626352321053b887a5b3929365635221303210a7b997212130329893b5b295936595baa8b5b265
private theorem box12157_6_gram6_checked : box12157_6_gram6.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box12157_6_gram6_run (by decide +kernel)

def box12157_6_gram4 : Tree 12 := .split 4 0xb4a964a9a9b695b6 5 11 (-144672880657221) box12157_6_gram5 box12157_6_gram6
private theorem box12157_6_gram4_checked : box12157_6_gram4.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_gram3_left = true :=
  Tree.checkToFrom_split_eq box12157_6_gram4_run box12157_6_gram4_left_eq box12157_6_gram4_right_eq box12157_6_gram5_checked box12157_6_gram6_checked

private def box12157_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram3_right.bind (run row12157Orientation.signs 17 0xb2a5a265b293a29393b2b3929382936263523210a6b92197a9b697b6b9a6b296b276))).map Grid.toRows)
private def box12157_6_gram7_run0 : Option (Grid 12) := box12157_6_gram7_run0Rows.map Grid.ofRows
private theorem box12157_6_gram7_run0_eq : (box12157_6_gram3_right.bind (run row12157Orientation.signs 17 0xb2a5a265b293a29393b2b3929382936263523210a6b92197a9b697b6b9a6b296b276)) = box12157_6_gram7_run0 := by decide +kernel

private theorem box12157_6_gram7_run : box12157_6_gram3_right.bind (run row12157Orientation.signs 17 0xb2a5a265b293a29393b2b3929382936263523210a6b92197a9b697b6b9a6b296b276) = box12157_6_gram7_run0 :=
  box12157_6_gram7_run0_eq

def box12157_6_gram7 : Tree 12 := .close 17 0xb2a5a265b293a29393b2b3929382936263523210a6b92197a9b697b6b9a6b296b276
private theorem box12157_6_gram7_checked : box12157_6_gram7.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box12157_6_gram7_run (by decide +kernel)

def box12157_6_gram3 : Tree 12 := .split 3 0xa3b853b8a8b5 6 11 (59975782287058) box12157_6_gram4 box12157_6_gram7
private theorem box12157_6_gram3_checked : box12157_6_gram3.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box12157_6_gram3_run box12157_6_gram3_left_eq box12157_6_gram3_right_eq box12157_6_gram4_checked box12157_6_gram7_checked

def box12157_6_gram1 : Tree 12 := .split 1 0xb375 5 11 (-165239898600495) box12157_6_gram2 box12157_6_gram3
private theorem box12157_6_gram1_checked : box12157_6_gram1.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box12157_6_gram1_run box12157_6_gram1_left_eq box12157_6_gram1_right_eq box12157_6_gram2_checked box12157_6_gram3_checked

private def box12157_6_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12157_6_gram0_right.bind (run row12157Orientation.signs 12 0x219393829362635293212130321091722130329893b595ba))).map Grid.toRows)
private def box12157_6_gram8_run0 : Option (Grid 12) := box12157_6_gram8_run0Rows.map Grid.ofRows
private theorem box12157_6_gram8_run0_eq : (box12157_6_gram0_right.bind (run row12157Orientation.signs 12 0x219393829362635293212130321091722130329893b595ba)) = box12157_6_gram8_run0 := by decide +kernel

private theorem box12157_6_gram8_run : box12157_6_gram0_right.bind (run row12157Orientation.signs 12 0x219393829362635293212130321091722130329893b595ba) = box12157_6_gram8_run0 :=
  box12157_6_gram8_run0_eq

def box12157_6_gram8 : Tree 12 := .close 12 0x219393829362635293212130321091722130329893b595ba
private theorem box12157_6_gram8_checked : box12157_6_gram8.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_gram0_right = true :=
  Tree.checkToFrom_close_eq box12157_6_gram8_run (by decide +kernel)

def box12157_6_gram0 : Tree 12 := .split 17 0x506221303210b6a9a9b67296a37521303210b6a9a9b697b621303210b69797b6b296 5 11 (-124105862713947) box12157_6_gram1 box12157_6_gram8
private theorem box12157_6_gram0_checked : box12157_6_gram0.checkToFrom row12157Orientation.signs (fun _ => false) box12157_6_start = true :=
  Tree.checkToFrom_split_eq box12157_6_gram0_run box12157_6_gram0_left_eq box12157_6_gram0_right_eq box12157_6_gram1_checked box12157_6_gram8_checked

def box12157_6 : CoherenceTree 12 := .box box12157_6_gram0

theorem box12157_6_checked : box12157_6.withAngles row12157Pattern row12157Orientation.signs row12157Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12157Pattern) (s := row12157Orientation.signs) (cuts := row12157Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box12157_6_gram0)
    box12157_6_start_eq box12157_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
