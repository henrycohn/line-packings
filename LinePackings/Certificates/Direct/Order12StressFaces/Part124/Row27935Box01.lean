module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27935 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27935_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27935Pattern row27935Cuts (205265626766245, 206743370393976)))).map Grid.toRows)
private def box27935_1_start : Option (Grid 12) := box27935_1_startRows.map Grid.ofRows
private theorem box27935_1_start_eq : (some (angleStart row27935Pattern row27935Cuts (205265626766245, 206743370393976))) = box27935_1_start := by decide +kernel

private def box27935_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_1_start.bind (run row27935Orientation.signs 6 0x739875b373b992b7a184b093))).map Grid.toRows)
private def box27935_1_gram0_run0 : Option (Grid 12) := box27935_1_gram0_run0Rows.map Grid.ofRows
private theorem box27935_1_gram0_run0_eq : (box27935_1_start.bind (run row27935Orientation.signs 6 0x739875b373b992b7a184b093)) = box27935_1_gram0_run0 := by decide +kernel

private theorem box27935_1_gram0_run : box27935_1_start.bind (run row27935Orientation.signs 6 0x739875b373b992b7a184b093) = box27935_1_gram0_run0 :=
  box27935_1_gram0_run0_eq

private def box27935_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_1_gram0_run0 0 0 1 7 (-109007871877079) false).map Grid.toRows)
private def box27935_1_gram0_left : Option (Grid 12) := box27935_1_gram0_leftRows.map Grid.ofRows
private theorem box27935_1_gram0_left_eq : splitChild? row27935Orientation.signs box27935_1_gram0_run0 0 0 1 7 (-109007871877079) false = box27935_1_gram0_left := by decide +kernel

private def box27935_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_1_gram0_run0 0 0 1 7 (-109007871877079) true).map Grid.toRows)
private def box27935_1_gram0_right : Option (Grid 12) := box27935_1_gram0_rightRows.map Grid.ofRows
private theorem box27935_1_gram0_right_eq : splitChild? row27935Orientation.signs box27935_1_gram0_run0 0 0 1 7 (-109007871877079) true = box27935_1_gram0_right := by decide +kernel

private def box27935_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_1_gram0_left.bind (run row27935Orientation.signs 9 0x927332102190917575b39573927332102197))).map Grid.toRows)
private def box27935_1_gram1_run0 : Option (Grid 12) := box27935_1_gram1_run0Rows.map Grid.ofRows
private theorem box27935_1_gram1_run0_eq : (box27935_1_gram0_left.bind (run row27935Orientation.signs 9 0x927332102190917575b39573927332102197)) = box27935_1_gram1_run0 := by decide +kernel

private theorem box27935_1_gram1_run : box27935_1_gram0_left.bind (run row27935Orientation.signs 9 0x927332102190917575b39573927332102197) = box27935_1_gram1_run0 :=
  box27935_1_gram1_run0_eq

private def box27935_1_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_1_gram1_run0 0 0 1 7 (-135155934728364) false).map Grid.toRows)
private def box27935_1_gram1_left : Option (Grid 12) := box27935_1_gram1_leftRows.map Grid.ofRows
private theorem box27935_1_gram1_left_eq : splitChild? row27935Orientation.signs box27935_1_gram1_run0 0 0 1 7 (-135155934728364) false = box27935_1_gram1_left := by decide +kernel

private def box27935_1_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_1_gram1_run0 0 0 1 7 (-135155934728364) true).map Grid.toRows)
private def box27935_1_gram1_right : Option (Grid 12) := box27935_1_gram1_rightRows.map Grid.ofRows
private theorem box27935_1_gram1_right_eq : splitChild? row27935Orientation.signs box27935_1_gram1_run0 0 0 1 7 (-135155934728364) true = box27935_1_gram1_right := by decide +kernel

private def box27935_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_1_gram1_left.bind (run row27935Orientation.signs 1 0x7531))).map Grid.toRows)
private def box27935_1_gram2_run0 : Option (Grid 12) := box27935_1_gram2_run0Rows.map Grid.ofRows
private theorem box27935_1_gram2_run0_eq : (box27935_1_gram1_left.bind (run row27935Orientation.signs 1 0x7531)) = box27935_1_gram2_run0 := by decide +kernel

private theorem box27935_1_gram2_run : box27935_1_gram1_left.bind (run row27935Orientation.signs 1 0x7531) = box27935_1_gram2_run0 :=
  box27935_1_gram2_run0_eq

def box27935_1_gram2 : Tree 12 := .close 1 0x7531
private theorem box27935_1_gram2_checked : box27935_1_gram2.checkToFrom row27935Orientation.signs (fun _ => false) box27935_1_gram1_left = true :=
  Tree.checkToFrom_close_eq box27935_1_gram2_run (by decide +kernel)

private def box27935_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_1_gram1_right.bind (run row27935Orientation.signs 19 0x32b5327575b352a6a58485b3a291547153712190847585b375b3527391739073547153717031))).map Grid.toRows)
private def box27935_1_gram3_run0 : Option (Grid 12) := box27935_1_gram3_run0Rows.map Grid.ofRows
private theorem box27935_1_gram3_run0_eq : (box27935_1_gram1_right.bind (run row27935Orientation.signs 19 0x32b5327575b352a6a58485b3a291547153712190847585b375b3527391739073547153717031)) = box27935_1_gram3_run0 := by decide +kernel

private theorem box27935_1_gram3_run : box27935_1_gram1_right.bind (run row27935Orientation.signs 19 0x32b5327575b352a6a58485b3a291547153712190847585b375b3527391739073547153717031) = box27935_1_gram3_run0 :=
  box27935_1_gram3_run0_eq

def box27935_1_gram3 : Tree 12 := .close 19 0x32b5327575b352a6a58485b3a291547153712190847585b375b3527391739073547153717031
private theorem box27935_1_gram3_checked : box27935_1_gram3.checkToFrom row27935Orientation.signs (fun _ => false) box27935_1_gram1_right = true :=
  Tree.checkToFrom_close_eq box27935_1_gram3_run (by decide +kernel)

def box27935_1_gram1 : Tree 12 := .split 9 0x927332102190917575b39573927332102197 1 7 (-135155934728364) box27935_1_gram2 box27935_1_gram3
private theorem box27935_1_gram1_checked : box27935_1_gram1.checkToFrom row27935Orientation.signs (fun _ => false) box27935_1_gram0_left = true :=
  Tree.checkToFrom_split_eq box27935_1_gram1_run box27935_1_gram1_left_eq box27935_1_gram1_right_eq box27935_1_gram2_checked box27935_1_gram3_checked

private def box27935_1_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_1_gram0_right.bind (run row27935Orientation.signs 14 0x927332b071988197b273b073709132b09173b0739073709171989173))).map Grid.toRows)
private def box27935_1_gram4_run0 : Option (Grid 12) := box27935_1_gram4_run0Rows.map Grid.ofRows
private theorem box27935_1_gram4_run0_eq : (box27935_1_gram0_right.bind (run row27935Orientation.signs 14 0x927332b071988197b273b073709132b09173b0739073709171989173)) = box27935_1_gram4_run0 := by decide +kernel

private theorem box27935_1_gram4_run : box27935_1_gram0_right.bind (run row27935Orientation.signs 14 0x927332b071988197b273b073709132b09173b0739073709171989173) = box27935_1_gram4_run0 :=
  box27935_1_gram4_run0_eq

private def box27935_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_1_gram4_run0 0 0 1 7 (-86333355150007) false).map Grid.toRows)
private def box27935_1_gram4_left : Option (Grid 12) := box27935_1_gram4_leftRows.map Grid.ofRows
private theorem box27935_1_gram4_left_eq : splitChild? row27935Orientation.signs box27935_1_gram4_run0 0 0 1 7 (-86333355150007) false = box27935_1_gram4_left := by decide +kernel

private def box27935_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_1_gram4_run0 0 0 1 7 (-86333355150007) true).map Grid.toRows)
private def box27935_1_gram4_right : Option (Grid 12) := box27935_1_gram4_rightRows.map Grid.ofRows
private theorem box27935_1_gram4_right_eq : splitChild? row27935Orientation.signs box27935_1_gram4_run0 0 0 1 7 (-86333355150007) true = box27935_1_gram4_right := by decide +kernel

private def box27935_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_1_gram4_left.bind (run row27935Orientation.signs 13 0x735232b052a6a58475b3b2735273b073a2915471537170312190))).map Grid.toRows)
private def box27935_1_gram5_run0 : Option (Grid 12) := box27935_1_gram5_run0Rows.map Grid.ofRows
private theorem box27935_1_gram5_run0_eq : (box27935_1_gram4_left.bind (run row27935Orientation.signs 13 0x735232b052a6a58475b3b2735273b073a2915471537170312190)) = box27935_1_gram5_run0 := by decide +kernel

private theorem box27935_1_gram5_run : box27935_1_gram4_left.bind (run row27935Orientation.signs 13 0x735232b052a6a58475b3b2735273b073a2915471537170312190) = box27935_1_gram5_run0 :=
  box27935_1_gram5_run0_eq

def box27935_1_gram5 : Tree 12 := .close 13 0x735232b052a6a58475b3b2735273b073a2915471537170312190
private theorem box27935_1_gram5_checked : box27935_1_gram5.checkToFrom row27935Orientation.signs (fun _ => false) box27935_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box27935_1_gram5_run (by decide +kernel)

private def box27935_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_1_gram4_right.bind (run row27935Orientation.signs 32 0x7152753252a6a265a584a57475b352732173a291847154715371927132b021907198819752a6a584a17475b3b273927391732173b0739073a791a291547153719271327170312190))).map Grid.toRows)
private def box27935_1_gram6_run0 : Option (Grid 12) := box27935_1_gram6_run0Rows.map Grid.ofRows
private theorem box27935_1_gram6_run0_eq : (box27935_1_gram4_right.bind (run row27935Orientation.signs 32 0x7152753252a6a265a584a57475b352732173a291847154715371927132b021907198819752a6a584a17475b3b273927391732173b0739073a791a291547153719271327170312190)) = box27935_1_gram6_run0 := by decide +kernel

private def box27935_1_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_1_gram6_run0.bind (run row27935Orientation.signs 4 0x7152753252a6a265))).map Grid.toRows)
private def box27935_1_gram6_run32 : Option (Grid 12) := box27935_1_gram6_run32Rows.map Grid.ofRows
private theorem box27935_1_gram6_run32_eq : (box27935_1_gram6_run0.bind (run row27935Orientation.signs 4 0x7152753252a6a265)) = box27935_1_gram6_run32 := by decide +kernel

private theorem box27935_1_gram6_run : box27935_1_gram4_right.bind (run row27935Orientation.signs 36 0x7152753252a6a265a584a57475b352732173a291847154715371927132b021907198819752a6a584a17475b3b273927391732173b0739073a791a291547153719271327170312190) = box27935_1_gram6_run32 :=
  run_from_eq row27935Orientation.signs 32 4 0x7152753252a6a265a584a57475b352732173a291847154715371927132b021907198819752a6a584a17475b3b273927391732173b0739073a791a291547153719271327170312190 box27935_1_gram6_run0_eq (box27935_1_gram6_run32_eq)

def box27935_1_gram6 : Tree 12 := .close 36 0x7152753252a6a265a584a57475b352732173a291847154715371927132b021907198819752a6a584a17475b3b273927391732173b0739073a791a291547153719271327170312190
private theorem box27935_1_gram6_checked : box27935_1_gram6.checkToFrom row27935Orientation.signs (fun _ => false) box27935_1_gram4_right = true :=
  Tree.checkToFrom_close_eq box27935_1_gram6_run (by decide +kernel)

def box27935_1_gram4 : Tree 12 := .split 14 0x927332b071988197b273b073709132b09173b0739073709171989173 1 7 (-86333355150007) box27935_1_gram5 box27935_1_gram6
private theorem box27935_1_gram4_checked : box27935_1_gram4.checkToFrom row27935Orientation.signs (fun _ => false) box27935_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box27935_1_gram4_run box27935_1_gram4_left_eq box27935_1_gram4_right_eq box27935_1_gram5_checked box27935_1_gram6_checked

def box27935_1_gram0 : Tree 12 := .split 6 0x739875b373b992b7a184b093 1 7 (-109007871877079) box27935_1_gram1 box27935_1_gram4
private theorem box27935_1_gram0_checked : box27935_1_gram0.checkToFrom row27935Orientation.signs (fun _ => false) box27935_1_start = true :=
  Tree.checkToFrom_split_eq box27935_1_gram0_run box27935_1_gram0_left_eq box27935_1_gram0_right_eq box27935_1_gram1_checked box27935_1_gram4_checked

def box27935_1 : CoherenceTree 12 := .box box27935_1_gram0

theorem box27935_1_checked : box27935_1.withAngles row27935Pattern row27935Orientation.signs row27935Cuts
    (fun _ _ => false) (205265626766245, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27935Pattern) (s := row27935Orientation.signs) (cuts := row27935Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206743370393976)) (t := box27935_1_gram0)
    box27935_1_start_eq box27935_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
