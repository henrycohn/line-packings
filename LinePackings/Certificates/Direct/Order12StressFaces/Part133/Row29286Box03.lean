module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part133.Row29286Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 29286 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box29286_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row29286Pattern row29286Cuts (207851678114774, 208221114021707)))).map Grid.toRows)
private def box29286_3_start : Option (Grid 12) := box29286_3_startRows.map Grid.ofRows
private theorem box29286_3_start_eq : (some (angleStart row29286Pattern row29286Cuts (207851678114774, 208221114021707))) = box29286_3_start := by decide +kernel

private def box29286_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_start.bind (run row29286Orientation.signs 32 0xb3a9a586ba9352638163a853a15332818031b3a9b3a8a5866185ba938163a853b3a9b3a8a5866185719491a3ba938163a853719021303210b3a9a586a18632856185ba93b08352638163a85321303210b3a9b3a8a58632856185a58352638163a853))).map Grid.toRows)
private def box29286_3_gram0_run0 : Option (Grid 12) := box29286_3_gram0_run0Rows.map Grid.ofRows
private theorem box29286_3_gram0_run0_eq : (box29286_3_start.bind (run row29286Orientation.signs 32 0xb3a9a586ba9352638163a853a15332818031b3a9b3a8a5866185ba938163a853b3a9b3a8a5866185719491a3ba938163a853719021303210b3a9a586a18632856185ba93b08352638163a85321303210b3a9b3a8a58632856185a58352638163a853)) = box29286_3_gram0_run0 := by decide +kernel

private def box29286_3_gram0_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_gram0_run0.bind (run row29286Orientation.signs 17 0xb3a9a586ba9352638163a853a15332818031b3a9b3a8a5866185ba938163a853b3a9))).map Grid.toRows)
private def box29286_3_gram0_run32 : Option (Grid 12) := box29286_3_gram0_run32Rows.map Grid.ofRows
private theorem box29286_3_gram0_run32_eq : (box29286_3_gram0_run0.bind (run row29286Orientation.signs 17 0xb3a9a586ba9352638163a853a15332818031b3a9b3a8a5866185ba938163a853b3a9)) = box29286_3_gram0_run32 := by decide +kernel

private theorem box29286_3_gram0_run : box29286_3_start.bind (run row29286Orientation.signs 49 0xb3a9a586ba9352638163a853a15332818031b3a9b3a8a5866185ba938163a853b3a9b3a8a5866185719491a3ba938163a853719021303210b3a9a586a18632856185ba93b08352638163a85321303210b3a9b3a8a58632856185a58352638163a853) = box29286_3_gram0_run32 :=
  run_from_eq row29286Orientation.signs 32 17 0xb3a9a586ba9352638163a853a15332818031b3a9b3a8a5866185ba938163a853b3a9b3a8a5866185719491a3ba938163a853719021303210b3a9a586a18632856185ba93b08352638163a85321303210b3a9b3a8a58632856185a58352638163a853 box29286_3_gram0_run0_eq (box29286_3_gram0_run32_eq)

private def box29286_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_3_gram0_run32 0 0 1 11 (100179699527621) false).map Grid.toRows)
private def box29286_3_gram0_left : Option (Grid 12) := box29286_3_gram0_leftRows.map Grid.ofRows
private theorem box29286_3_gram0_left_eq : splitChild? row29286Orientation.signs box29286_3_gram0_run32 0 0 1 11 (100179699527621) false = box29286_3_gram0_left := by decide +kernel

private def box29286_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_3_gram0_run32 0 0 1 11 (100179699527621) true).map Grid.toRows)
private def box29286_3_gram0_right : Option (Grid 12) := box29286_3_gram0_rightRows.map Grid.ofRows
private theorem box29286_3_gram0_right_eq : splitChild? row29286Orientation.signs box29286_3_gram0_run32 0 0 1 11 (100179699527621) true = box29286_3_gram0_right := by decide +kernel

private def box29286_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_gram0_left.bind (run row29286Orientation.signs 24 0xb2813210b1a3b79021303210b3a9328121303210ba93328121303210b3a9b0a8ba933281213032103281b25121303210))).map Grid.toRows)
private def box29286_3_gram1_run0 : Option (Grid 12) := box29286_3_gram1_run0Rows.map Grid.ofRows
private theorem box29286_3_gram1_run0_eq : (box29286_3_gram0_left.bind (run row29286Orientation.signs 24 0xb2813210b1a3b79021303210b3a9328121303210ba93328121303210b3a9b0a8ba933281213032103281b25121303210)) = box29286_3_gram1_run0 := by decide +kernel

private theorem box29286_3_gram1_run : box29286_3_gram0_left.bind (run row29286Orientation.signs 24 0xb2813210b1a3b79021303210b3a9328121303210ba93328121303210b3a9b0a8ba933281213032103281b25121303210) = box29286_3_gram1_run0 :=
  box29286_3_gram1_run0_eq

private def box29286_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_3_gram1_run0 0 0 3 11 (-92420103810287) false).map Grid.toRows)
private def box29286_3_gram1_left : Option (Grid 12) := box29286_3_gram1_leftRows.map Grid.ofRows
private theorem box29286_3_gram1_left_eq : splitChild? row29286Orientation.signs box29286_3_gram1_run0 0 0 3 11 (-92420103810287) false = box29286_3_gram1_left := by decide +kernel

private def box29286_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_3_gram1_run0 0 0 3 11 (-92420103810287) true).map Grid.toRows)
private def box29286_3_gram1_right : Option (Grid 12) := box29286_3_gram1_rightRows.map Grid.ofRows
private theorem box29286_3_gram1_right_eq : splitChild? row29286Orientation.signs box29286_3_gram1_run0 0 0 3 11 (-92420103810287) true = box29286_3_gram1_right := by decide +kernel

private def box29286_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_gram1_left.bind (run row29286Orientation.signs 15 0x971071baa1b591a3ba93908398b1b740b3a9b1a8b0a8a1b5b1a5b0a3ba93))).map Grid.toRows)
private def box29286_3_gram2_run0 : Option (Grid 12) := box29286_3_gram2_run0Rows.map Grid.ofRows
private theorem box29286_3_gram2_run0_eq : (box29286_3_gram1_left.bind (run row29286Orientation.signs 15 0x971071baa1b591a3ba93908398b1b740b3a9b1a8b0a8a1b5b1a5b0a3ba93)) = box29286_3_gram2_run0 := by decide +kernel

private theorem box29286_3_gram2_run : box29286_3_gram1_left.bind (run row29286Orientation.signs 15 0x971071baa1b591a3ba93908398b1b740b3a9b1a8b0a8a1b5b1a5b0a3ba93) = box29286_3_gram2_run0 :=
  box29286_3_gram2_run0_eq

def box29286_3_gram2 : Tree 12 := .close 15 0x971071baa1b591a3ba93908398b1b740b3a9b1a8b0a8a1b5b1a5b0a3ba93
private theorem box29286_3_gram2_checked : box29286_3_gram2.checkToFrom row29286Orientation.signs (fun _ => false) box29286_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box29286_3_gram2_run (by decide +kernel)

private def box29286_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_gram1_right.bind (run row29286Orientation.signs 16 0x219771b4b1a391a3719292b1b7a1b2819281ba31213032b8a1b598b3b1a3ba93))).map Grid.toRows)
private def box29286_3_gram3_run0 : Option (Grid 12) := box29286_3_gram3_run0Rows.map Grid.ofRows
private theorem box29286_3_gram3_run0_eq : (box29286_3_gram1_right.bind (run row29286Orientation.signs 16 0x219771b4b1a391a3719292b1b7a1b2819281ba31213032b8a1b598b3b1a3ba93)) = box29286_3_gram3_run0 := by decide +kernel

private theorem box29286_3_gram3_run : box29286_3_gram1_right.bind (run row29286Orientation.signs 16 0x219771b4b1a391a3719292b1b7a1b2819281ba31213032b8a1b598b3b1a3ba93) = box29286_3_gram3_run0 :=
  box29286_3_gram3_run0_eq

def box29286_3_gram3 : Tree 12 := .close 16 0x219771b4b1a391a3719292b1b7a1b2819281ba31213032b8a1b598b3b1a3ba93
private theorem box29286_3_gram3_checked : box29286_3_gram3.checkToFrom row29286Orientation.signs (fun _ => false) box29286_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box29286_3_gram3_run (by decide +kernel)

def box29286_3_gram1 : Tree 12 := .split 24 0xb2813210b1a3b79021303210b3a9328121303210ba93328121303210b3a9b0a8ba933281213032103281b25121303210 3 11 (-92420103810287) box29286_3_gram2 box29286_3_gram3
private theorem box29286_3_gram1_checked : box29286_3_gram1.checkToFrom row29286Orientation.signs (fun _ => false) box29286_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box29286_3_gram1_run box29286_3_gram1_left_eq box29286_3_gram1_right_eq box29286_3_gram2_checked box29286_3_gram3_checked

private def box29286_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_gram0_right.bind (run row29286Orientation.signs 32 0x947097407091409121303210719491a332817190a470947021303210a1b5ba934091328121303210b3a991a3ba93328121303210b3a9a1b5ba93328121303210))).map Grid.toRows)
private def box29286_3_gram4_run0 : Option (Grid 12) := box29286_3_gram4_run0Rows.map Grid.ofRows
private theorem box29286_3_gram4_run0_eq : (box29286_3_gram0_right.bind (run row29286Orientation.signs 32 0x947097407091409121303210719491a332817190a470947021303210a1b5ba934091328121303210b3a991a3ba93328121303210b3a9a1b5ba93328121303210)) = box29286_3_gram4_run0 := by decide +kernel

private theorem box29286_3_gram4_run : box29286_3_gram0_right.bind (run row29286Orientation.signs 32 0x947097407091409121303210719491a332817190a470947021303210a1b5ba934091328121303210b3a991a3ba93328121303210b3a9a1b5ba93328121303210) = box29286_3_gram4_run0 :=
  box29286_3_gram4_run0_eq

private def box29286_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_3_gram4_run0 0 0 3 11 (-92420103810287) false).map Grid.toRows)
private def box29286_3_gram4_left : Option (Grid 12) := box29286_3_gram4_leftRows.map Grid.ofRows
private theorem box29286_3_gram4_left_eq : splitChild? row29286Orientation.signs box29286_3_gram4_run0 0 0 3 11 (-92420103810287) false = box29286_3_gram4_left := by decide +kernel

private def box29286_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row29286Orientation.signs box29286_3_gram4_run0 0 0 3 11 (-92420103810287) true).map Grid.toRows)
private def box29286_3_gram4_right : Option (Grid 12) := box29286_3_gram4_rightRows.map Grid.ofRows
private theorem box29286_3_gram4_right_eq : splitChild? row29286Orientation.signs box29286_3_gram4_run0 0 0 3 11 (-92420103810287) true = box29286_3_gram4_right := by decide +kernel

private def box29286_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_gram4_left.bind (run row29286Orientation.signs 10 0xb0a7b0a4b0a3ba93b741a031b3a9a1b5b1a3ba93))).map Grid.toRows)
private def box29286_3_gram5_run0 : Option (Grid 12) := box29286_3_gram5_run0Rows.map Grid.ofRows
private theorem box29286_3_gram5_run0_eq : (box29286_3_gram4_left.bind (run row29286Orientation.signs 10 0xb0a7b0a4b0a3ba93b741a031b3a9a1b5b1a3ba93)) = box29286_3_gram5_run0 := by decide +kernel

private theorem box29286_3_gram5_run : box29286_3_gram4_left.bind (run row29286Orientation.signs 10 0xb0a7b0a4b0a3ba93b741a031b3a9a1b5b1a3ba93) = box29286_3_gram5_run0 :=
  box29286_3_gram5_run0_eq

def box29286_3_gram5 : Tree 12 := .close 10 0xb0a7b0a4b0a3ba93b741a031b3a9a1b5b1a3ba93
private theorem box29286_3_gram5_checked : box29286_3_gram5.checkToFrom row29286Orientation.signs (fun _ => false) box29286_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box29286_3_gram5_run (by decide +kernel)

private def box29286_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_gram4_right.bind (run row29286Orientation.signs 32 0x40b9b0a8b09740979074a893709290728032928132819271a0319470b7409740213032102197a1b598b3b1a3ba938163709140919281328171902190b3a8b0a8a5866185719491a3a8939281b74185baa1b598b3b1a3ba93))).map Grid.toRows)
private def box29286_3_gram6_run0 : Option (Grid 12) := box29286_3_gram6_run0Rows.map Grid.ofRows
private theorem box29286_3_gram6_run0_eq : (box29286_3_gram4_right.bind (run row29286Orientation.signs 32 0x40b9b0a8b09740979074a893709290728032928132819271a0319470b7409740213032102197a1b598b3b1a3ba938163709140919281328171902190b3a8b0a8a5866185719491a3a8939281b74185baa1b598b3b1a3ba93)) = box29286_3_gram6_run0 := by decide +kernel

private def box29286_3_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box29286_3_gram6_run0.bind (run row29286Orientation.signs 12 0x40b9b0a8b09740979074a893709290728032928132819271))).map Grid.toRows)
private def box29286_3_gram6_run32 : Option (Grid 12) := box29286_3_gram6_run32Rows.map Grid.ofRows
private theorem box29286_3_gram6_run32_eq : (box29286_3_gram6_run0.bind (run row29286Orientation.signs 12 0x40b9b0a8b09740979074a893709290728032928132819271)) = box29286_3_gram6_run32 := by decide +kernel

private theorem box29286_3_gram6_run : box29286_3_gram4_right.bind (run row29286Orientation.signs 44 0x40b9b0a8b09740979074a893709290728032928132819271a0319470b7409740213032102197a1b598b3b1a3ba938163709140919281328171902190b3a8b0a8a5866185719491a3a8939281b74185baa1b598b3b1a3ba93) = box29286_3_gram6_run32 :=
  run_from_eq row29286Orientation.signs 32 12 0x40b9b0a8b09740979074a893709290728032928132819271a0319470b7409740213032102197a1b598b3b1a3ba938163709140919281328171902190b3a8b0a8a5866185719491a3a8939281b74185baa1b598b3b1a3ba93 box29286_3_gram6_run0_eq (box29286_3_gram6_run32_eq)

def box29286_3_gram6 : Tree 12 := .close 44 0x40b9b0a8b09740979074a893709290728032928132819271a0319470b7409740213032102197a1b598b3b1a3ba938163709140919281328171902190b3a8b0a8a5866185719491a3a8939281b74185baa1b598b3b1a3ba93
private theorem box29286_3_gram6_checked : box29286_3_gram6.checkToFrom row29286Orientation.signs (fun _ => false) box29286_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box29286_3_gram6_run (by decide +kernel)

def box29286_3_gram4 : Tree 12 := .split 32 0x947097407091409121303210719491a332817190a470947021303210a1b5ba934091328121303210b3a991a3ba93328121303210b3a9a1b5ba93328121303210 3 11 (-92420103810287) box29286_3_gram5 box29286_3_gram6
private theorem box29286_3_gram4_checked : box29286_3_gram4.checkToFrom row29286Orientation.signs (fun _ => false) box29286_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box29286_3_gram4_run box29286_3_gram4_left_eq box29286_3_gram4_right_eq box29286_3_gram5_checked box29286_3_gram6_checked

def box29286_3_gram0 : Tree 12 := .split 49 0xb3a9a586ba9352638163a853a15332818031b3a9b3a8a5866185ba938163a853b3a9b3a8a5866185719491a3ba938163a853719021303210b3a9a586a18632856185ba93b08352638163a85321303210b3a9b3a8a58632856185a58352638163a853 1 11 (100179699527621) box29286_3_gram1 box29286_3_gram4
private theorem box29286_3_gram0_checked : box29286_3_gram0.checkToFrom row29286Orientation.signs (fun _ => false) box29286_3_start = true :=
  Tree.checkToFrom_split_eq box29286_3_gram0_run box29286_3_gram0_left_eq box29286_3_gram0_right_eq box29286_3_gram1_checked box29286_3_gram4_checked

def box29286_3 : CoherenceTree 12 := .box box29286_3_gram0

theorem box29286_3_checked : box29286_3.withAngles row29286Pattern row29286Orientation.signs row29286Cuts
    (fun _ _ => false) (207851678114774, 208221114021707) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row29286Pattern) (s := row29286Orientation.signs) (cuts := row29286Cuts)
    (finish := (fun _ _ => false)) (b := (207851678114774, 208221114021707)) (t := box29286_3_gram0)
    box29286_3_start_eq box29286_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
