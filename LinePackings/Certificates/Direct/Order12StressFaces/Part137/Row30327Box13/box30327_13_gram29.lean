module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box13.Bounds

/-! # Gram checks for row 30327 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_13_gram29_run : box30327_13_gram28_left.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram28_left :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram28_left

private def box30327_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram28_left 0 0 0 8 (163640562402261) false).map Grid.toRows)
private def box30327_13_gram29_left : Option (Grid 12) := box30327_13_gram29_leftRows.map Grid.ofRows
private theorem box30327_13_gram29_left_eq : splitChild? row30327Orientation.signs box30327_13_gram28_left 0 0 0 8 (163640562402261) false = box30327_13_gram29_left := by decide +kernel

private def box30327_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram28_left 0 0 0 8 (163640562402261) true).map Grid.toRows)
private def box30327_13_gram29_right : Option (Grid 12) := box30327_13_gram29_rightRows.map Grid.ofRows
private theorem box30327_13_gram29_right_eq : splitChild? row30327Orientation.signs box30327_13_gram28_left 0 0 0 8 (163640562402261) true = box30327_13_gram29_right := by decide +kernel

private theorem box30327_13_gram30_run : box30327_13_gram29_left.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram29_left :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram29_left

private def box30327_13_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram29_left 0 0 0 5 (140980850685605) false).map Grid.toRows)
private def box30327_13_gram30_left : Option (Grid 12) := box30327_13_gram30_leftRows.map Grid.ofRows
private theorem box30327_13_gram30_left_eq : splitChild? row30327Orientation.signs box30327_13_gram29_left 0 0 0 5 (140980850685605) false = box30327_13_gram30_left := by decide +kernel

private def box30327_13_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram29_left 0 0 0 5 (140980850685605) true).map Grid.toRows)
private def box30327_13_gram30_right : Option (Grid 12) := box30327_13_gram30_rightRows.map Grid.ofRows
private theorem box30327_13_gram30_right_eq : splitChild? row30327Orientation.signs box30327_13_gram29_left 0 0 0 5 (140980850685605) true = box30327_13_gram30_right := by decide +kernel

private def box30327_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram30_left.bind (run row30327Orientation.signs 9 0x805353805310318081508052825082102150))).map Grid.toRows)
private def box30327_13_gram31_run0 : Option (Grid 12) := box30327_13_gram31_run0Rows.map Grid.ofRows
private theorem box30327_13_gram31_run0_eq : (box30327_13_gram30_left.bind (run row30327Orientation.signs 9 0x805353805310318081508052825082102150)) = box30327_13_gram31_run0 := by decide +kernel

private theorem box30327_13_gram31_run : box30327_13_gram30_left.bind (run row30327Orientation.signs 9 0x805353805310318081508052825082102150) = box30327_13_gram31_run0 :=
  box30327_13_gram31_run0_eq

def box30327_13_gram31 : Tree 12 := .close 9 0x805353805310318081508052825082102150
private theorem box30327_13_gram31_checked : box30327_13_gram31.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram30_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram31_run (by decide +kernel)

private def box30327_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram30_right.bind (run row30327Orientation.signs 13 0x31b0b052b285b2a8821054828152821042104051318081502150))).map Grid.toRows)
private def box30327_13_gram32_run0 : Option (Grid 12) := box30327_13_gram32_run0Rows.map Grid.ofRows
private theorem box30327_13_gram32_run0_eq : (box30327_13_gram30_right.bind (run row30327Orientation.signs 13 0x31b0b052b285b2a8821054828152821042104051318081502150)) = box30327_13_gram32_run0 := by decide +kernel

private theorem box30327_13_gram32_run : box30327_13_gram30_right.bind (run row30327Orientation.signs 13 0x31b0b052b285b2a8821054828152821042104051318081502150) = box30327_13_gram32_run0 :=
  box30327_13_gram32_run0_eq

private def box30327_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram32_run0 0 0 0 8 (140980850685605) false).map Grid.toRows)
private def box30327_13_gram32_left : Option (Grid 12) := box30327_13_gram32_leftRows.map Grid.ofRows
private theorem box30327_13_gram32_left_eq : splitChild? row30327Orientation.signs box30327_13_gram32_run0 0 0 0 8 (140980850685605) false = box30327_13_gram32_left := by decide +kernel

private def box30327_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram32_run0 0 0 0 8 (140980850685605) true).map Grid.toRows)
private def box30327_13_gram32_right : Option (Grid 12) := box30327_13_gram32_rightRows.map Grid.ofRows
private theorem box30327_13_gram32_right_eq : splitChild? row30327Orientation.signs box30327_13_gram32_run0 0 0 0 8 (140980850685605) true = box30327_13_gram32_right := by decide +kernel

private def box30327_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram32_left.bind (run row30327Orientation.signs 2 0x80528250))).map Grid.toRows)
private def box30327_13_gram33_run0 : Option (Grid 12) := box30327_13_gram33_run0Rows.map Grid.ofRows
private theorem box30327_13_gram33_run0_eq : (box30327_13_gram32_left.bind (run row30327Orientation.signs 2 0x80528250)) = box30327_13_gram33_run0 := by decide +kernel

private theorem box30327_13_gram33_run : box30327_13_gram32_left.bind (run row30327Orientation.signs 2 0x80528250) = box30327_13_gram33_run0 :=
  box30327_13_gram33_run0_eq

def box30327_13_gram33 : Tree 12 := .close 2 0x80528250
private theorem box30327_13_gram33_checked : box30327_13_gram33.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram33_run (by decide +kernel)

private def box30327_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram32_right.bind (run row30327Orientation.signs 32 0xa07660a47694a08360a2a6b076b074a064a0a4b8649740a67496b485a385769470b3a08364a260a25431a6b076b0b7a074a042a053804380a4b8b3a853a842a640a6b485a485a385438570b3a08364a260a25431a6b053b031b0b7a0b4a042a0a3804380532074a932a842a640a6b085a08570b3a08364a260a2a982b052a052a3b1a2b5b285a185a08282508150))).map Grid.toRows)
private def box30327_13_gram34_run0 : Option (Grid 12) := box30327_13_gram34_run0Rows.map Grid.ofRows
private theorem box30327_13_gram34_run0_eq : (box30327_13_gram32_right.bind (run row30327Orientation.signs 32 0xa07660a47694a08360a2a6b076b074a064a0a4b8649740a67496b485a385769470b3a08364a260a25431a6b076b0b7a074a042a053804380a4b8b3a853a842a640a6b485a485a385438570b3a08364a260a25431a6b053b031b0b7a0b4a042a0a3804380532074a932a842a640a6b085a08570b3a08364a260a2a982b052a052a3b1a2b5b285a185a08282508150)) = box30327_13_gram34_run0 := by decide +kernel

private def box30327_13_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram34_run0.bind (run row30327Orientation.signs 32 0xa07660a47694a08360a2a6b076b074a064a0a4b8649740a67496b485a385769470b3a08364a260a25431a6b076b0b7a074a042a053804380a4b8b3a853a842a640a6b485a485a385438570b3a083))).map Grid.toRows)
private def box30327_13_gram34_run32 : Option (Grid 12) := box30327_13_gram34_run32Rows.map Grid.ofRows
private theorem box30327_13_gram34_run32_eq : (box30327_13_gram34_run0.bind (run row30327Orientation.signs 32 0xa07660a47694a08360a2a6b076b074a064a0a4b8649740a67496b485a385769470b3a08364a260a25431a6b076b0b7a074a042a053804380a4b8b3a853a842a640a6b485a485a385438570b3a083)) = box30327_13_gram34_run32 := by decide +kernel

private def box30327_13_gram34_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram34_run32.bind (run row30327Orientation.signs 7 0xa07660a47694a08360a2a6b076b0))).map Grid.toRows)
private def box30327_13_gram34_run64 : Option (Grid 12) := box30327_13_gram34_run64Rows.map Grid.ofRows
private theorem box30327_13_gram34_run64_eq : (box30327_13_gram34_run32.bind (run row30327Orientation.signs 7 0xa07660a47694a08360a2a6b076b0)) = box30327_13_gram34_run64 := by decide +kernel

private theorem box30327_13_gram34_run : box30327_13_gram32_right.bind (run row30327Orientation.signs 71 0xa07660a47694a08360a2a6b076b074a064a0a4b8649740a67496b485a385769470b3a08364a260a25431a6b076b0b7a074a042a053804380a4b8b3a853a842a640a6b485a485a385438570b3a08364a260a25431a6b053b031b0b7a0b4a042a0a3804380532074a932a842a640a6b085a08570b3a08364a260a2a982b052a052a3b1a2b5b285a185a08282508150) = box30327_13_gram34_run64 :=
  run_from_eq row30327Orientation.signs 32 39 0xa07660a47694a08360a2a6b076b074a064a0a4b8649740a67496b485a385769470b3a08364a260a25431a6b076b0b7a074a042a053804380a4b8b3a853a842a640a6b485a485a385438570b3a08364a260a25431a6b053b031b0b7a0b4a042a0a3804380532074a932a842a640a6b085a08570b3a08364a260a2a982b052a052a3b1a2b5b285a185a08282508150 box30327_13_gram34_run0_eq (run_from_eq row30327Orientation.signs 32 7 0xa07660a47694a08360a2a6b076b074a064a0a4b8649740a67496b485a385769470b3a08364a260a25431a6b076b0b7a074a042a053804380a4b8b3a853a842a640a6b485a485a385438570b3a083 box30327_13_gram34_run32_eq (box30327_13_gram34_run64_eq))

def box30327_13_gram34 : Tree 12 := .close 71 0xa07660a47694a08360a2a6b076b074a064a0a4b8649740a67496b485a385769470b3a08364a260a25431a6b076b0b7a074a042a053804380a4b8b3a853a842a640a6b485a485a385438570b3a08364a260a25431a6b053b031b0b7a0b4a042a0a3804380532074a932a842a640a6b085a08570b3a08364a260a2a982b052a052a3b1a2b5b285a185a08282508150
private theorem box30327_13_gram34_checked : box30327_13_gram34.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram34_run (by decide +kernel)

def box30327_13_gram32 : Tree 12 := .split 13 0x31b0b052b285b2a8821054828152821042104051318081502150 0 8 (140980850685605) box30327_13_gram33 box30327_13_gram34
private theorem box30327_13_gram32_checked : box30327_13_gram32.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram30_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram32_run box30327_13_gram32_left_eq box30327_13_gram32_right_eq box30327_13_gram33_checked box30327_13_gram34_checked

def box30327_13_gram30 : Tree 12 := .split 0 0x0 0 5 (140980850685605) box30327_13_gram31 box30327_13_gram32
private theorem box30327_13_gram30_checked : box30327_13_gram30.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram29_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram30_run box30327_13_gram30_left_eq box30327_13_gram30_right_eq box30327_13_gram31_checked box30327_13_gram32_checked

private def box30327_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram29_right.bind (run row30327Orientation.signs 1 0x54a1))).map Grid.toRows)
private def box30327_13_gram35_run0 : Option (Grid 12) := box30327_13_gram35_run0Rows.map Grid.ofRows
private theorem box30327_13_gram35_run0_eq : (box30327_13_gram29_right.bind (run row30327Orientation.signs 1 0x54a1)) = box30327_13_gram35_run0 := by decide +kernel

private theorem box30327_13_gram35_run : box30327_13_gram29_right.bind (run row30327Orientation.signs 1 0x54a1) = box30327_13_gram35_run0 :=
  box30327_13_gram35_run0_eq

private def box30327_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram35_run0 0 0 0 8 (186300274118917) false).map Grid.toRows)
private def box30327_13_gram35_left : Option (Grid 12) := box30327_13_gram35_leftRows.map Grid.ofRows
private theorem box30327_13_gram35_left_eq : splitChild? row30327Orientation.signs box30327_13_gram35_run0 0 0 0 8 (186300274118917) false = box30327_13_gram35_left := by decide +kernel

private def box30327_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram35_run0 0 0 0 8 (186300274118917) true).map Grid.toRows)
private def box30327_13_gram35_right : Option (Grid 12) := box30327_13_gram35_rightRows.map Grid.ofRows
private theorem box30327_13_gram35_right_eq : splitChild? row30327Orientation.signs box30327_13_gram35_run0 0 0 0 8 (186300274118917) true = box30327_13_gram35_right := by decide +kernel

private theorem box30327_13_gram36_run : box30327_13_gram35_left.bind (run row30327Orientation.signs 0 0x0) = box30327_13_gram35_left :=
  run_from_zero row30327Orientation.signs 0 box30327_13_gram35_left

private def box30327_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram35_left 0 0 0 5 (140980850685605) false).map Grid.toRows)
private def box30327_13_gram36_left : Option (Grid 12) := box30327_13_gram36_leftRows.map Grid.ofRows
private theorem box30327_13_gram36_left_eq : splitChild? row30327Orientation.signs box30327_13_gram35_left 0 0 0 5 (140980850685605) false = box30327_13_gram36_left := by decide +kernel

private def box30327_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram35_left 0 0 0 5 (140980850685605) true).map Grid.toRows)
private def box30327_13_gram36_right : Option (Grid 12) := box30327_13_gram36_rightRows.map Grid.ofRows
private theorem box30327_13_gram36_right_eq : splitChild? row30327Orientation.signs box30327_13_gram35_left 0 0 0 5 (140980850685605) true = box30327_13_gram36_right := by decide +kernel

private def box30327_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram36_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_13_gram37_run0 : Option (Grid 12) := box30327_13_gram37_run0Rows.map Grid.ofRows
private theorem box30327_13_gram37_run0_eq : (box30327_13_gram36_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_13_gram37_run0 := by decide +kernel

private theorem box30327_13_gram37_run : box30327_13_gram36_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_13_gram37_run0 :=
  box30327_13_gram37_run0_eq

private def box30327_13_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram37_run0 0 0 0 8 (174970418260589) false).map Grid.toRows)
private def box30327_13_gram37_left : Option (Grid 12) := box30327_13_gram37_leftRows.map Grid.ofRows
private theorem box30327_13_gram37_left_eq : splitChild? row30327Orientation.signs box30327_13_gram37_run0 0 0 0 8 (174970418260589) false = box30327_13_gram37_left := by decide +kernel

private def box30327_13_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram37_run0 0 0 0 8 (174970418260589) true).map Grid.toRows)
private def box30327_13_gram37_right : Option (Grid 12) := box30327_13_gram37_rightRows.map Grid.ofRows
private theorem box30327_13_gram37_right_eq : splitChild? row30327Orientation.signs box30327_13_gram37_run0 0 0 0 8 (174970418260589) true = box30327_13_gram37_right := by decide +kernel

private def box30327_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram37_left.bind (run row30327Orientation.signs 4 0x8350538053103180))).map Grid.toRows)
private def box30327_13_gram38_run0 : Option (Grid 12) := box30327_13_gram38_run0Rows.map Grid.ofRows
private theorem box30327_13_gram38_run0_eq : (box30327_13_gram37_left.bind (run row30327Orientation.signs 4 0x8350538053103180)) = box30327_13_gram38_run0 := by decide +kernel

private theorem box30327_13_gram38_run : box30327_13_gram37_left.bind (run row30327Orientation.signs 4 0x8350538053103180) = box30327_13_gram38_run0 :=
  box30327_13_gram38_run0_eq

def box30327_13_gram38 : Tree 12 := .close 4 0x8350538053103180
private theorem box30327_13_gram38_checked : box30327_13_gram38.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram37_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram38_run (by decide +kernel)

private def box30327_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram37_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a6b485a285b085a085408570b3b083a0835083405364a260a2a9826052543153808250215031204210b3a853a8a3854385a2853285b085a0835083a3b1b431543153804380825053108210a1854085318081508130))).map Grid.toRows)
private def box30327_13_gram39_run0 : Option (Grid 12) := box30327_13_gram39_run0Rows.map Grid.ofRows
private theorem box30327_13_gram39_run0_eq : (box30327_13_gram37_right.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a6b485a285b085a085408570b3b083a0835083405364a260a2a9826052543153808250215031204210b3a853a8a3854385a2853285b085a0835083a3b1b431543153804380825053108210a1854085318081508130)) = box30327_13_gram39_run0 := by decide +kernel

private def box30327_13_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram39_run0.bind (run row30327Orientation.signs 22 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a6b485a285b085a085408570b3b083a08350834053))).map Grid.toRows)
private def box30327_13_gram39_run32 : Option (Grid 12) := box30327_13_gram39_run32Rows.map Grid.ofRows
private theorem box30327_13_gram39_run32_eq : (box30327_13_gram39_run0.bind (run row30327Orientation.signs 22 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a6b485a285b085a085408570b3b083a08350834053)) = box30327_13_gram39_run32 := by decide +kernel

private theorem box30327_13_gram39_run : box30327_13_gram37_right.bind (run row30327Orientation.signs 54 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a6b485a285b085a085408570b3b083a0835083405364a260a2a9826052543153808250215031204210b3a853a8a3854385a2853285b085a0835083a3b1b431543153804380825053108210a1854085318081508130) = box30327_13_gram39_run32 :=
  run_from_eq row30327Orientation.signs 32 22 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a6b485a285b085a085408570b3b083a0835083405364a260a2a9826052543153808250215031204210b3a853a8a3854385a2853285b085a0835083a3b1b431543153804380825053108210a1854085318081508130 box30327_13_gram39_run0_eq (box30327_13_gram39_run32_eq)

def box30327_13_gram39 : Tree 12 := .close 54 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a6b485a285b085a085408570b3b083a0835083405364a260a2a9826052543153808250215031204210b3a853a8a3854385a2853285b085a0835083a3b1b431543153804380825053108210a1854085318081508130
private theorem box30327_13_gram39_checked : box30327_13_gram39.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram37_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram39_run (by decide +kernel)

def box30327_13_gram37 : Tree 12 := .split 1 0x2150 0 8 (174970418260589) box30327_13_gram38 box30327_13_gram39
private theorem box30327_13_gram37_checked : box30327_13_gram37.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram36_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram37_run box30327_13_gram37_left_eq box30327_13_gram37_right_eq box30327_13_gram38_checked box30327_13_gram39_checked

private def box30327_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram36_right.bind (run row30327Orientation.signs 5 0x43854380541040854051))).map Grid.toRows)
private def box30327_13_gram40_run0 : Option (Grid 12) := box30327_13_gram40_run0Rows.map Grid.ofRows
private theorem box30327_13_gram40_run0_eq : (box30327_13_gram36_right.bind (run row30327Orientation.signs 5 0x43854380541040854051)) = box30327_13_gram40_run0 := by decide +kernel

private theorem box30327_13_gram40_run : box30327_13_gram36_right.bind (run row30327Orientation.signs 5 0x43854380541040854051) = box30327_13_gram40_run0 :=
  box30327_13_gram40_run0_eq

private def box30327_13_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram40_run0 0 0 0 5 (152310706543933) false).map Grid.toRows)
private def box30327_13_gram40_left : Option (Grid 12) := box30327_13_gram40_leftRows.map Grid.ofRows
private theorem box30327_13_gram40_left_eq : splitChild? row30327Orientation.signs box30327_13_gram40_run0 0 0 0 5 (152310706543933) false = box30327_13_gram40_left := by decide +kernel

private def box30327_13_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram40_run0 0 0 0 5 (152310706543933) true).map Grid.toRows)
private def box30327_13_gram40_right : Option (Grid 12) := box30327_13_gram40_rightRows.map Grid.ofRows
private theorem box30327_13_gram40_right_eq : splitChild? row30327Orientation.signs box30327_13_gram40_run0 0 0 0 5 (152310706543933) true = box30327_13_gram40_right := by decide +kernel

private def box30327_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram40_left.bind (run row30327Orientation.signs 32 0xb3a842a6a385b96470b3815364a260a2b052534074a9a4b8b4854385b2858254543131b0b052b4a0b285a0833120b2a8a385a2548254421053a8a3b5b085215053405410))).map Grid.toRows)
private def box30327_13_gram41_run0 : Option (Grid 12) := box30327_13_gram41_run0Rows.map Grid.ofRows
private theorem box30327_13_gram41_run0_eq : (box30327_13_gram40_left.bind (run row30327Orientation.signs 32 0xb3a842a6a385b96470b3815364a260a2b052534074a9a4b8b4854385b2858254543131b0b052b4a0b285a0833120b2a8a385a2548254421053a8a3b5b085215053405410)) = box30327_13_gram41_run0 := by decide +kernel

private def box30327_13_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram41_run0.bind (run row30327Orientation.signs 2 0xb3a842a6))).map Grid.toRows)
private def box30327_13_gram41_run32 : Option (Grid 12) := box30327_13_gram41_run32Rows.map Grid.ofRows
private theorem box30327_13_gram41_run32_eq : (box30327_13_gram41_run0.bind (run row30327Orientation.signs 2 0xb3a842a6)) = box30327_13_gram41_run32 := by decide +kernel

private theorem box30327_13_gram41_run : box30327_13_gram40_left.bind (run row30327Orientation.signs 34 0xb3a842a6a385b96470b3815364a260a2b052534074a9a4b8b4854385b2858254543131b0b052b4a0b285a0833120b2a8a385a2548254421053a8a3b5b085215053405410) = box30327_13_gram41_run32 :=
  run_from_eq row30327Orientation.signs 32 2 0xb3a842a6a385b96470b3815364a260a2b052534074a9a4b8b4854385b2858254543131b0b052b4a0b285a0833120b2a8a385a2548254421053a8a3b5b085215053405410 box30327_13_gram41_run0_eq (box30327_13_gram41_run32_eq)

private def box30327_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram41_run32 0 0 0 8 (174970418260589) false).map Grid.toRows)
private def box30327_13_gram41_left : Option (Grid 12) := box30327_13_gram41_leftRows.map Grid.ofRows
private theorem box30327_13_gram41_left_eq : splitChild? row30327Orientation.signs box30327_13_gram41_run32 0 0 0 8 (174970418260589) false = box30327_13_gram41_left := by decide +kernel

private def box30327_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram41_run32 0 0 0 8 (174970418260589) true).map Grid.toRows)
private def box30327_13_gram41_right : Option (Grid 12) := box30327_13_gram41_rightRows.map Grid.ofRows
private theorem box30327_13_gram41_right_eq : splitChild? row30327Orientation.signs box30327_13_gram41_run32 0 0 0 8 (174970418260589) true = box30327_13_gram41_right := by decide +kernel

private def box30327_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram41_left.bind (run row30327Orientation.signs 17 0x64977496769464a2a6b076b0b7a074a0a4b8a2b5a0b5b485b285b085a08354318250))).map Grid.toRows)
private def box30327_13_gram42_run0 : Option (Grid 12) := box30327_13_gram42_run0Rows.map Grid.ofRows
private theorem box30327_13_gram42_run0_eq : (box30327_13_gram41_left.bind (run row30327Orientation.signs 17 0x64977496769464a2a6b076b0b7a074a0a4b8a2b5a0b5b485b285b085a08354318250)) = box30327_13_gram42_run0 := by decide +kernel

private theorem box30327_13_gram42_run : box30327_13_gram41_left.bind (run row30327Orientation.signs 17 0x64977496769464a2a6b076b0b7a074a0a4b8a2b5a0b5b485b285b085a08354318250) = box30327_13_gram42_run0 :=
  box30327_13_gram42_run0_eq

def box30327_13_gram42 : Tree 12 := .close 17 0x64977496769464a2a6b076b0b7a074a0a4b8a2b5a0b5b485b285b085a08354318250
private theorem box30327_13_gram42_checked : box30327_13_gram42.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram41_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram42_run (by decide +kernel)

private def box30327_13_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram41_right.bind (run row30327Orientation.signs 32 0x74a67496769464a2a6b076b0b7a074a0a4b8649742a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a2a982b052543131b04380534082104210a4b892b6a2b5b4854385b285b085a085408582545431438081508210))).map Grid.toRows)
private def box30327_13_gram43_run0 : Option (Grid 12) := box30327_13_gram43_run0Rows.map Grid.ofRows
private theorem box30327_13_gram43_run0_eq : (box30327_13_gram41_right.bind (run row30327Orientation.signs 32 0x74a67496769464a2a6b076b0b7a074a0a4b8649742a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a2a982b052543131b04380534082104210a4b892b6a2b5b4854385b285b085a085408582545431438081508210)) = box30327_13_gram43_run0 := by decide +kernel

private def box30327_13_gram43_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram43_run0.bind (run row30327Orientation.signs 29 0x74a67496769464a2a6b076b0b7a074a0a4b8649742a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6))).map Grid.toRows)
private def box30327_13_gram43_run32 : Option (Grid 12) := box30327_13_gram43_run32Rows.map Grid.ofRows
private theorem box30327_13_gram43_run32_eq : (box30327_13_gram43_run0.bind (run row30327Orientation.signs 29 0x74a67496769464a2a6b076b0b7a074a0a4b8649742a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6)) = box30327_13_gram43_run32 := by decide +kernel

private theorem box30327_13_gram43_run : box30327_13_gram41_right.bind (run row30327Orientation.signs 61 0x74a67496769464a2a6b076b0b7a074a0a4b8649742a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a2a982b052543131b04380534082104210a4b892b6a2b5b4854385b285b085a085408582545431438081508210) = box30327_13_gram43_run32 :=
  run_from_eq row30327Orientation.signs 32 29 0x74a67496769464a2a6b076b0b7a074a0a4b8649742a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a2a982b052543131b04380534082104210a4b892b6a2b5b4854385b285b085a085408582545431438081508210 box30327_13_gram43_run0_eq (box30327_13_gram43_run32_eq)

def box30327_13_gram43 : Tree 12 := .close 61 0x74a67496769464a2a6b076b0b7a074a0a4b8649742a67496b485769470b364a260a2b052a052543176b031b0b7a074a0534074a9a4b8b3a842a6a2b5b485a3854385b2858254a05470b364a260a2a982b052543131b04380534082104210a4b892b6a2b5b4854385b285b085a085408582545431438081508210
private theorem box30327_13_gram43_checked : box30327_13_gram43.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram41_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram43_run (by decide +kernel)

def box30327_13_gram41 : Tree 12 := .split 34 0xb3a842a6a385b96470b3815364a260a2b052534074a9a4b8b4854385b2858254543131b0b052b4a0b285a0833120b2a8a385a2548254421053a8a3b5b085215053405410 0 8 (174970418260589) box30327_13_gram42 box30327_13_gram43
private theorem box30327_13_gram41_checked : box30327_13_gram41.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram40_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram41_run box30327_13_gram41_left_eq box30327_13_gram41_right_eq box30327_13_gram42_checked box30327_13_gram43_checked

private def box30327_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram40_right.bind (run row30327Orientation.signs 32 0xa462a64264977496769464a2a6b076b074a0a4b864977496b485769470b364a260525431a6b076b031b0b7a074a0534074a9a9b842a6438598b4b96470b365b265a264a260a2b052a052a4b8b3a853a842a6a2b5b485a385b285b2a4a3548254b4a04380534054104210b4854385b085a0854085405121505410))).map Grid.toRows)
private def box30327_13_gram44_run0 : Option (Grid 12) := box30327_13_gram44_run0Rows.map Grid.ofRows
private theorem box30327_13_gram44_run0_eq : (box30327_13_gram40_right.bind (run row30327Orientation.signs 32 0xa462a64264977496769464a2a6b076b074a0a4b864977496b485769470b364a260525431a6b076b031b0b7a074a0534074a9a9b842a6438598b4b96470b365b265a264a260a2b052a052a4b8b3a853a842a6a2b5b485a385b285b2a4a3548254b4a04380534054104210b4854385b085a0854085405121505410)) = box30327_13_gram44_run0 := by decide +kernel

private def box30327_13_gram44_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram44_run0.bind (run row30327Orientation.signs 29 0xa462a64264977496769464a2a6b076b074a0a4b864977496b485769470b364a260525431a6b076b031b0b7a074a0534074a9a9b842a6438598b4))).map Grid.toRows)
private def box30327_13_gram44_run32 : Option (Grid 12) := box30327_13_gram44_run32Rows.map Grid.ofRows
private theorem box30327_13_gram44_run32_eq : (box30327_13_gram44_run0.bind (run row30327Orientation.signs 29 0xa462a64264977496769464a2a6b076b074a0a4b864977496b485769470b364a260525431a6b076b031b0b7a074a0534074a9a9b842a6438598b4)) = box30327_13_gram44_run32 := by decide +kernel

private theorem box30327_13_gram44_run : box30327_13_gram40_right.bind (run row30327Orientation.signs 61 0xa462a64264977496769464a2a6b076b074a0a4b864977496b485769470b364a260525431a6b076b031b0b7a074a0534074a9a9b842a6438598b4b96470b365b265a264a260a2b052a052a4b8b3a853a842a6a2b5b485a385b285b2a4a3548254b4a04380534054104210b4854385b085a0854085405121505410) = box30327_13_gram44_run32 :=
  run_from_eq row30327Orientation.signs 32 29 0xa462a64264977496769464a2a6b076b074a0a4b864977496b485769470b364a260525431a6b076b031b0b7a074a0534074a9a9b842a6438598b4b96470b365b265a264a260a2b052a052a4b8b3a853a842a6a2b5b485a385b285b2a4a3548254b4a04380534054104210b4854385b085a0854085405121505410 box30327_13_gram44_run0_eq (box30327_13_gram44_run32_eq)

def box30327_13_gram44 : Tree 12 := .close 61 0xa462a64264977496769464a2a6b076b074a0a4b864977496b485769470b364a260525431a6b076b031b0b7a074a0534074a9a9b842a6438598b4b96470b365b265a264a260a2b052a052a4b8b3a853a842a6a2b5b485a385b285b2a4a3548254b4a04380534054104210b4854385b085a0854085405121505410
private theorem box30327_13_gram44_checked : box30327_13_gram44.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram40_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram44_run (by decide +kernel)

def box30327_13_gram40 : Tree 12 := .split 5 0x43854380541040854051 0 5 (152310706543933) box30327_13_gram41 box30327_13_gram44
private theorem box30327_13_gram40_checked : box30327_13_gram40.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram36_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram40_run box30327_13_gram40_left_eq box30327_13_gram40_right_eq box30327_13_gram41_checked box30327_13_gram44_checked

def box30327_13_gram36 : Tree 12 := .split 0 0x0 0 5 (140980850685605) box30327_13_gram37 box30327_13_gram40
private theorem box30327_13_gram36_checked : box30327_13_gram36.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram36_run box30327_13_gram36_left_eq box30327_13_gram36_right_eq box30327_13_gram37_checked box30327_13_gram40_checked

private def box30327_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram35_right.bind (run row30327Orientation.signs 3 0xa18540858130))).map Grid.toRows)
private def box30327_13_gram45_run0 : Option (Grid 12) := box30327_13_gram45_run0Rows.map Grid.ofRows
private theorem box30327_13_gram45_run0_eq : (box30327_13_gram35_right.bind (run row30327Orientation.signs 3 0xa18540858130)) = box30327_13_gram45_run0 := by decide +kernel

private theorem box30327_13_gram45_run : box30327_13_gram35_right.bind (run row30327Orientation.signs 3 0xa18540858130) = box30327_13_gram45_run0 :=
  box30327_13_gram45_run0_eq

private def box30327_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram45_run0 0 0 0 5 (140980850685605) false).map Grid.toRows)
private def box30327_13_gram45_left : Option (Grid 12) := box30327_13_gram45_leftRows.map Grid.ofRows
private theorem box30327_13_gram45_left_eq : splitChild? row30327Orientation.signs box30327_13_gram45_run0 0 0 0 5 (140980850685605) false = box30327_13_gram45_left := by decide +kernel

private def box30327_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram45_run0 0 0 0 5 (140980850685605) true).map Grid.toRows)
private def box30327_13_gram45_right : Option (Grid 12) := box30327_13_gram45_rightRows.map Grid.ofRows
private theorem box30327_13_gram45_right_eq : splitChild? row30327Orientation.signs box30327_13_gram45_run0 0 0 0 5 (140980850685605) true = box30327_13_gram45_right := by decide +kernel

private def box30327_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram45_left.bind (run row30327Orientation.signs 3 0x321081502150))).map Grid.toRows)
private def box30327_13_gram46_run0 : Option (Grid 12) := box30327_13_gram46_run0Rows.map Grid.ofRows
private theorem box30327_13_gram46_run0_eq : (box30327_13_gram45_left.bind (run row30327Orientation.signs 3 0x321081502150)) = box30327_13_gram46_run0 := by decide +kernel

private theorem box30327_13_gram46_run : box30327_13_gram45_left.bind (run row30327Orientation.signs 3 0x321081502150) = box30327_13_gram46_run0 :=
  box30327_13_gram46_run0_eq

private def box30327_13_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram46_run0 0 0 0 8 (197630129977245) false).map Grid.toRows)
private def box30327_13_gram46_left : Option (Grid 12) := box30327_13_gram46_leftRows.map Grid.ofRows
private theorem box30327_13_gram46_left_eq : splitChild? row30327Orientation.signs box30327_13_gram46_run0 0 0 0 8 (197630129977245) false = box30327_13_gram46_left := by decide +kernel

private def box30327_13_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram46_run0 0 0 0 8 (197630129977245) true).map Grid.toRows)
private def box30327_13_gram46_right : Option (Grid 12) := box30327_13_gram46_rightRows.map Grid.ofRows
private theorem box30327_13_gram46_right_eq : splitChild? row30327Orientation.signs box30327_13_gram46_run0 0 0 0 8 (197630129977245) true = box30327_13_gram46_right := by decide +kernel

private def box30327_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram46_left.bind (run row30327Orientation.signs 11 0xa38532853251b431531053a8a3b14380318081508210))).map Grid.toRows)
private def box30327_13_gram47_run0 : Option (Grid 12) := box30327_13_gram47_run0Rows.map Grid.ofRows
private theorem box30327_13_gram47_run0_eq : (box30327_13_gram46_left.bind (run row30327Orientation.signs 11 0xa38532853251b431531053a8a3b14380318081508210)) = box30327_13_gram47_run0 := by decide +kernel

private theorem box30327_13_gram47_run : box30327_13_gram46_left.bind (run row30327Orientation.signs 11 0xa38532853251b431531053a8a3b14380318081508210) = box30327_13_gram47_run0 :=
  box30327_13_gram47_run0_eq

private def box30327_13_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram47_run0 0 0 0 5 (129650994827277) false).map Grid.toRows)
private def box30327_13_gram47_left : Option (Grid 12) := box30327_13_gram47_leftRows.map Grid.ofRows
private theorem box30327_13_gram47_left_eq : splitChild? row30327Orientation.signs box30327_13_gram47_run0 0 0 0 5 (129650994827277) false = box30327_13_gram47_left := by decide +kernel

private def box30327_13_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram47_run0 0 0 0 5 (129650994827277) true).map Grid.toRows)
private def box30327_13_gram47_right : Option (Grid 12) := box30327_13_gram47_rightRows.map Grid.ofRows
private theorem box30327_13_gram47_right_eq : splitChild? row30327Orientation.signs box30327_13_gram47_run0 0 0 0 5 (129650994827277) true = box30327_13_gram47_right := by decide +kernel

private def box30327_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram47_left.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a0421074a9a4b8a285b085a085408570b3a083b453b053405360a2a982b052543182303120a2b5b485b385a3854385b285a083b2a15431538031808250325081502150))).map Grid.toRows)
private def box30327_13_gram48_run0 : Option (Grid 12) := box30327_13_gram48_run0Rows.map Grid.ofRows
private theorem box30327_13_gram48_run0_eq : (box30327_13_gram47_left.bind (run row30327Orientation.signs 32 0x769464a2a6b076b0b7a074a0421074a9a4b8a285b085a085408570b3a083b453b053405360a2a982b052543182303120a2b5b485b385a3854385b285a083b2a15431538031808250325081502150)) = box30327_13_gram48_run0 := by decide +kernel

private def box30327_13_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram48_run0.bind (run row30327Orientation.signs 7 0x769464a2a6b076b0b7a074a04210))).map Grid.toRows)
private def box30327_13_gram48_run32 : Option (Grid 12) := box30327_13_gram48_run32Rows.map Grid.ofRows
private theorem box30327_13_gram48_run32_eq : (box30327_13_gram48_run0.bind (run row30327Orientation.signs 7 0x769464a2a6b076b0b7a074a04210)) = box30327_13_gram48_run32 := by decide +kernel

private theorem box30327_13_gram48_run : box30327_13_gram47_left.bind (run row30327Orientation.signs 39 0x769464a2a6b076b0b7a074a0421074a9a4b8a285b085a085408570b3a083b453b053405360a2a982b052543182303120a2b5b485b385a3854385b285a083b2a15431538031808250325081502150) = box30327_13_gram48_run32 :=
  run_from_eq row30327Orientation.signs 32 7 0x769464a2a6b076b0b7a074a0421074a9a4b8a285b085a085408570b3a083b453b053405360a2a982b052543182303120a2b5b485b385a3854385b285a083b2a15431538031808250325081502150 box30327_13_gram48_run0_eq (box30327_13_gram48_run32_eq)

def box30327_13_gram48 : Tree 12 := .close 39 0x769464a2a6b076b0b7a074a0421074a9a4b8a285b085a085408570b3a083b453b053405360a2a982b052543182303120a2b5b485b385a3854385b285a083b2a15431538031808250325081502150
private theorem box30327_13_gram48_checked : box30327_13_gram48.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram47_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram48_run (by decide +kernel)

private def box30327_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram47_right.bind (run row30327Orientation.signs 32 0x64977496769464a276b0b7a074a0a05470b3a08360a2b052543174a9a4b8b3a8a2b5b485a3854385b2855431438082305320312042103210a0854085a982b2a14051325021505320))).map Grid.toRows)
private def box30327_13_gram49_run0 : Option (Grid 12) := box30327_13_gram49_run0Rows.map Grid.ofRows
private theorem box30327_13_gram49_run0_eq : (box30327_13_gram47_right.bind (run row30327Orientation.signs 32 0x64977496769464a276b0b7a074a0a05470b3a08360a2b052543174a9a4b8b3a8a2b5b485a3854385b2855431438082305320312042103210a0854085a982b2a14051325021505320)) = box30327_13_gram49_run0 := by decide +kernel

private def box30327_13_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram49_run0.bind (run row30327Orientation.signs 4 0x64977496769464a2))).map Grid.toRows)
private def box30327_13_gram49_run32 : Option (Grid 12) := box30327_13_gram49_run32Rows.map Grid.ofRows
private theorem box30327_13_gram49_run32_eq : (box30327_13_gram49_run0.bind (run row30327Orientation.signs 4 0x64977496769464a2)) = box30327_13_gram49_run32 := by decide +kernel

private theorem box30327_13_gram49_run : box30327_13_gram47_right.bind (run row30327Orientation.signs 36 0x64977496769464a276b0b7a074a0a05470b3a08360a2b052543174a9a4b8b3a8a2b5b485a3854385b2855431438082305320312042103210a0854085a982b2a14051325021505320) = box30327_13_gram49_run32 :=
  run_from_eq row30327Orientation.signs 32 4 0x64977496769464a276b0b7a074a0a05470b3a08360a2b052543174a9a4b8b3a8a2b5b485a3854385b2855431438082305320312042103210a0854085a982b2a14051325021505320 box30327_13_gram49_run0_eq (box30327_13_gram49_run32_eq)

def box30327_13_gram49 : Tree 12 := .close 36 0x64977496769464a276b0b7a074a0a05470b3a08360a2b052543174a9a4b8b3a8a2b5b485a3854385b2855431438082305320312042103210a0854085a982b2a14051325021505320
private theorem box30327_13_gram49_checked : box30327_13_gram49.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram47_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram49_run (by decide +kernel)

def box30327_13_gram47 : Tree 12 := .split 11 0xa38532853251b431531053a8a3b14380318081508210 0 5 (129650994827277) box30327_13_gram48 box30327_13_gram49
private theorem box30327_13_gram47_checked : box30327_13_gram47.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram46_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram47_run box30327_13_gram47_left_eq box30327_13_gram47_right_eq box30327_13_gram48_checked box30327_13_gram49_checked

private def box30327_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram46_right.bind (run row30327Orientation.signs 32 0x74a9a4b8b48570b35431b7a0438570b3a0836052543165a2a982b0525310b3a8a2b5a3854385b28582307230532031205431325032b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130))).map Grid.toRows)
private def box30327_13_gram50_run0 : Option (Grid 12) := box30327_13_gram50_run0Rows.map Grid.ofRows
private theorem box30327_13_gram50_run0_eq : (box30327_13_gram46_right.bind (run row30327Orientation.signs 32 0x74a9a4b8b48570b35431b7a0438570b3a0836052543165a2a982b0525310b3a8a2b5a3854385b28582307230532031205431325032b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130)) = box30327_13_gram50_run0 := by decide +kernel

private def box30327_13_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram50_run0.bind (run row30327Orientation.signs 10 0x74a9a4b8b48570b35431b7a0438570b3a0836052))).map Grid.toRows)
private def box30327_13_gram50_run32 : Option (Grid 12) := box30327_13_gram50_run32Rows.map Grid.ofRows
private theorem box30327_13_gram50_run32_eq : (box30327_13_gram50_run0.bind (run row30327Orientation.signs 10 0x74a9a4b8b48570b35431b7a0438570b3a0836052)) = box30327_13_gram50_run32 := by decide +kernel

private theorem box30327_13_gram50_run : box30327_13_gram46_right.bind (run row30327Orientation.signs 42 0x74a9a4b8b48570b35431b7a0438570b3a0836052543165a2a982b0525310b3a8a2b5a3854385b28582307230532031205431325032b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130) = box30327_13_gram50_run32 :=
  run_from_eq row30327Orientation.signs 32 10 0x74a9a4b8b48570b35431b7a0438570b3a0836052543165a2a982b0525310b3a8a2b5a3854385b28582307230532031205431325032b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130 box30327_13_gram50_run0_eq (box30327_13_gram50_run32_eq)

private def box30327_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram50_run32 0 0 0 5 (129650994827277) false).map Grid.toRows)
private def box30327_13_gram50_left : Option (Grid 12) := box30327_13_gram50_leftRows.map Grid.ofRows
private theorem box30327_13_gram50_left_eq : splitChild? row30327Orientation.signs box30327_13_gram50_run32 0 0 0 5 (129650994827277) false = box30327_13_gram50_left := by decide +kernel

private def box30327_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_13_gram50_run32 0 0 0 5 (129650994827277) true).map Grid.toRows)
private def box30327_13_gram50_right : Option (Grid 12) := box30327_13_gram50_rightRows.map Grid.ofRows
private theorem box30327_13_gram50_right_eq : splitChild? row30327Orientation.signs box30327_13_gram50_run32 0 0 0 5 (129650994827277) true = box30327_13_gram50_right := by decide +kernel

private def box30327_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram50_left.bind (run row30327Orientation.signs 32 0x6497749674a5769475b374b364a2543176b0b7a05310421074a9a4b8b3a8a2b5b485a3854385b285a97470b3a0835431b7a08230532031203210b3a8a3854385b08574a0325021505310))).map Grid.toRows)
private def box30327_13_gram51_run0 : Option (Grid 12) := box30327_13_gram51_run0Rows.map Grid.ofRows
private theorem box30327_13_gram51_run0_eq : (box30327_13_gram50_left.bind (run row30327Orientation.signs 32 0x6497749674a5769475b374b364a2543176b0b7a05310421074a9a4b8b3a8a2b5b485a3854385b285a97470b3a0835431b7a08230532031203210b3a8a3854385b08574a0325021505310)) = box30327_13_gram51_run0 := by decide +kernel

private def box30327_13_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram51_run0.bind (run row30327Orientation.signs 5 0x6497749674a5769475b3))).map Grid.toRows)
private def box30327_13_gram51_run32 : Option (Grid 12) := box30327_13_gram51_run32Rows.map Grid.ofRows
private theorem box30327_13_gram51_run32_eq : (box30327_13_gram51_run0.bind (run row30327Orientation.signs 5 0x6497749674a5769475b3)) = box30327_13_gram51_run32 := by decide +kernel

private theorem box30327_13_gram51_run : box30327_13_gram50_left.bind (run row30327Orientation.signs 37 0x6497749674a5769475b374b364a2543176b0b7a05310421074a9a4b8b3a8a2b5b485a3854385b285a97470b3a0835431b7a08230532031203210b3a8a3854385b08574a0325021505310) = box30327_13_gram51_run32 :=
  run_from_eq row30327Orientation.signs 32 5 0x6497749674a5769475b374b364a2543176b0b7a05310421074a9a4b8b3a8a2b5b485a3854385b285a97470b3a0835431b7a08230532031203210b3a8a3854385b08574a0325021505310 box30327_13_gram51_run0_eq (box30327_13_gram51_run32_eq)

def box30327_13_gram51 : Tree 12 := .close 37 0x6497749674a5769475b374b364a2543176b0b7a05310421074a9a4b8b3a8a2b5b485a3854385b285a97470b3a0835431b7a08230532031203210b3a8a3854385b08574a0325021505310
private theorem box30327_13_gram51_checked : box30327_13_gram51.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram50_left = true :=
  Tree.checkToFrom_close_eq box30327_13_gram51_run (by decide +kernel)

private def box30327_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram50_right.bind (run row30327Orientation.signs 32 0x429772b67496b2769276b2857694825464a25431a6b076b0b7a074a072a04380532031204210321074a9a2b5b285b085a0854085a084a974b0526052405174a0825032502150))).map Grid.toRows)
private def box30327_13_gram52_run0 : Option (Grid 12) := box30327_13_gram52_run0Rows.map Grid.ofRows
private theorem box30327_13_gram52_run0_eq : (box30327_13_gram50_right.bind (run row30327Orientation.signs 32 0x429772b67496b2769276b2857694825464a25431a6b076b0b7a074a072a04380532031204210321074a9a2b5b285b085a0854085a084a974b0526052405174a0825032502150)) = box30327_13_gram52_run0 := by decide +kernel

private def box30327_13_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram52_run0.bind (run row30327Orientation.signs 3 0x429772b67496))).map Grid.toRows)
private def box30327_13_gram52_run32 : Option (Grid 12) := box30327_13_gram52_run32Rows.map Grid.ofRows
private theorem box30327_13_gram52_run32_eq : (box30327_13_gram52_run0.bind (run row30327Orientation.signs 3 0x429772b67496)) = box30327_13_gram52_run32 := by decide +kernel

private theorem box30327_13_gram52_run : box30327_13_gram50_right.bind (run row30327Orientation.signs 35 0x429772b67496b2769276b2857694825464a25431a6b076b0b7a074a072a04380532031204210321074a9a2b5b285b085a0854085a084a974b0526052405174a0825032502150) = box30327_13_gram52_run32 :=
  run_from_eq row30327Orientation.signs 32 3 0x429772b67496b2769276b2857694825464a25431a6b076b0b7a074a072a04380532031204210321074a9a2b5b285b085a0854085a084a974b0526052405174a0825032502150 box30327_13_gram52_run0_eq (box30327_13_gram52_run32_eq)

def box30327_13_gram52 : Tree 12 := .close 35 0x429772b67496b2769276b2857694825464a25431a6b076b0b7a074a072a04380532031204210321074a9a2b5b285b085a0854085a084a974b0526052405174a0825032502150
private theorem box30327_13_gram52_checked : box30327_13_gram52.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram52_run (by decide +kernel)

def box30327_13_gram50 : Tree 12 := .split 42 0x74a9a4b8b48570b35431b7a0438570b3a0836052543165a2a982b0525310b3a8a2b5a3854385b28582307230532031205431325032b5b285b2a143805310821053a8a185b0854085a3b1b4314380318081508130 0 5 (129650994827277) box30327_13_gram51 box30327_13_gram52
private theorem box30327_13_gram50_checked : box30327_13_gram50.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram46_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram50_run box30327_13_gram50_left_eq box30327_13_gram50_right_eq box30327_13_gram51_checked box30327_13_gram52_checked

def box30327_13_gram46 : Tree 12 := .split 3 0x321081502150 0 8 (197630129977245) box30327_13_gram47 box30327_13_gram50
private theorem box30327_13_gram46_checked : box30327_13_gram46.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram45_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram46_run box30327_13_gram46_left_eq box30327_13_gram46_right_eq box30327_13_gram47_checked box30327_13_gram50_checked

private def box30327_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram45_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a0421074a9a4b8a2b5b485b285a084825421505410a4b8b4854285a08570b3b0436052a942504165b04380b430541082104210b4854385b08540856052b2a14051815021505410))).map Grid.toRows)
private def box30327_13_gram53_run0 : Option (Grid 12) := box30327_13_gram53_run0Rows.map Grid.ofRows
private theorem box30327_13_gram53_run0_eq : (box30327_13_gram45_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a0421074a9a4b8a2b5b485b285a084825421505410a4b8b4854285a08570b3b0436052a942504165b04380b430541082104210b4854385b08540856052b2a14051815021505410)) = box30327_13_gram53_run0 := by decide +kernel

private def box30327_13_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_13_gram53_run0.bind (run row30327Orientation.signs 9 0x64977496769464a276a074a0421074a9a4b8))).map Grid.toRows)
private def box30327_13_gram53_run32 : Option (Grid 12) := box30327_13_gram53_run32Rows.map Grid.ofRows
private theorem box30327_13_gram53_run32_eq : (box30327_13_gram53_run0.bind (run row30327Orientation.signs 9 0x64977496769464a276a074a0421074a9a4b8)) = box30327_13_gram53_run32 := by decide +kernel

private theorem box30327_13_gram53_run : box30327_13_gram45_right.bind (run row30327Orientation.signs 41 0x64977496769464a276a074a0421074a9a4b8a2b5b485b285a084825421505410a4b8b4854285a08570b3b0436052a942504165b04380b430541082104210b4854385b08540856052b2a14051815021505410) = box30327_13_gram53_run32 :=
  run_from_eq row30327Orientation.signs 32 9 0x64977496769464a276a074a0421074a9a4b8a2b5b485b285a084825421505410a4b8b4854285a08570b3b0436052a942504165b04380b430541082104210b4854385b08540856052b2a14051815021505410 box30327_13_gram53_run0_eq (box30327_13_gram53_run32_eq)

def box30327_13_gram53 : Tree 12 := .close 41 0x64977496769464a276a074a0421074a9a4b8a2b5b485b285a084825421505410a4b8b4854285a08570b3b0436052a942504165b04380b430541082104210b4854385b08540856052b2a14051815021505410
private theorem box30327_13_gram53_checked : box30327_13_gram53.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box30327_13_gram53_run (by decide +kernel)

def box30327_13_gram45 : Tree 12 := .split 3 0xa18540858130 0 5 (140980850685605) box30327_13_gram46 box30327_13_gram53
private theorem box30327_13_gram45_checked : box30327_13_gram45.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram45_run box30327_13_gram45_left_eq box30327_13_gram45_right_eq box30327_13_gram46_checked box30327_13_gram53_checked

def box30327_13_gram35 : Tree 12 := .split 1 0x54a1 0 8 (186300274118917) box30327_13_gram36 box30327_13_gram45
private theorem box30327_13_gram35_checked : box30327_13_gram35.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box30327_13_gram35_run box30327_13_gram35_left_eq box30327_13_gram35_right_eq box30327_13_gram36_checked box30327_13_gram45_checked

def box30327_13_gram29 : Tree 12 := .split 0 0x0 0 8 (163640562402261) box30327_13_gram30 box30327_13_gram35
theorem box30327_13_gram29_checked : box30327_13_gram29.checkToFrom row30327Orientation.signs (fun _ => false) box30327_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box30327_13_gram29_run box30327_13_gram29_left_eq box30327_13_gram29_right_eq box30327_13_gram30_checked box30327_13_gram35_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
