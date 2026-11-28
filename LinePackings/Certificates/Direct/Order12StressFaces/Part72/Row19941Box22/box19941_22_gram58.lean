module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box22.Bounds

/-! # Gram checks for row 19941 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_22_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram57_left.bind (run row19941Orientation.signs 3 0xb652b052b251))).map Grid.toRows)
private def box19941_22_gram58_run0 : Option (Grid 12) := box19941_22_gram58_run0Rows.map Grid.ofRows
private theorem box19941_22_gram58_run0_eq : (box19941_22_gram57_left.bind (run row19941Orientation.signs 3 0xb652b052b251)) = box19941_22_gram58_run0 := by decide +kernel

private theorem box19941_22_gram58_run : box19941_22_gram57_left.bind (run row19941Orientation.signs 3 0xb652b052b251) = box19941_22_gram58_run0 :=
  box19941_22_gram58_run0_eq

private def box19941_22_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram58_run0 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram58_left : Option (Grid 12) := box19941_22_gram58_leftRows.map Grid.ofRows
private theorem box19941_22_gram58_left_eq : splitChild? row19941Orientation.signs box19941_22_gram58_run0 0 0 4 11 (48313523612990) false = box19941_22_gram58_left := by decide +kernel

private def box19941_22_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram58_run0 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram58_right : Option (Grid 12) := box19941_22_gram58_rightRows.map Grid.ofRows
private theorem box19941_22_gram58_right_eq : splitChild? row19941Orientation.signs box19941_22_gram58_run0 0 0 4 11 (48313523612990) true = box19941_22_gram58_right := by decide +kernel

private def box19941_22_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram58_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_22_gram59_run0 : Option (Grid 12) := box19941_22_gram59_run0Rows.map Grid.ofRows
private theorem box19941_22_gram59_run0_eq : (box19941_22_gram58_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_22_gram59_run0 := by decide +kernel

private theorem box19941_22_gram59_run : box19941_22_gram58_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_22_gram59_run0 :=
  box19941_22_gram59_run0_eq

private def box19941_22_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram59_run0 0 0 3 11 (-128174959840616) false).map Grid.toRows)
private def box19941_22_gram59_left : Option (Grid 12) := box19941_22_gram59_leftRows.map Grid.ofRows
private theorem box19941_22_gram59_left_eq : splitChild? row19941Orientation.signs box19941_22_gram59_run0 0 0 3 11 (-128174959840616) false = box19941_22_gram59_left := by decide +kernel

private def box19941_22_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram59_run0 0 0 3 11 (-128174959840616) true).map Grid.toRows)
private def box19941_22_gram59_right : Option (Grid 12) := box19941_22_gram59_rightRows.map Grid.ofRows
private theorem box19941_22_gram59_right_eq : splitChild? row19941Orientation.signs box19941_22_gram59_run0 0 0 3 11 (-128174959840616) true = box19941_22_gram59_right := by decide +kernel

private def box19941_22_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram59_left.bind (run row19941Orientation.signs 10 0x425343b1431040b1b031b0737083817393b887b3))).map Grid.toRows)
private def box19941_22_gram60_run0 : Option (Grid 12) := box19941_22_gram60_run0Rows.map Grid.ofRows
private theorem box19941_22_gram60_run0_eq : (box19941_22_gram59_left.bind (run row19941Orientation.signs 10 0x425343b1431040b1b031b0737083817393b887b3)) = box19941_22_gram60_run0 := by decide +kernel

private theorem box19941_22_gram60_run : box19941_22_gram59_left.bind (run row19941Orientation.signs 10 0x425343b1431040b1b031b0737083817393b887b3) = box19941_22_gram60_run0 :=
  box19941_22_gram60_run0_eq

private def box19941_22_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram60_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram60_left : Option (Grid 12) := box19941_22_gram60_leftRows.map Grid.ofRows
private theorem box19941_22_gram60_left_eq : splitChild? row19941Orientation.signs box19941_22_gram60_run0 0 0 1 11 (36904747009044) false = box19941_22_gram60_left := by decide +kernel

private def box19941_22_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram60_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram60_right : Option (Grid 12) := box19941_22_gram60_rightRows.map Grid.ofRows
private theorem box19941_22_gram60_right_eq : splitChild? row19941Orientation.signs box19941_22_gram60_run0 0 0 1 11 (36904747009044) true = box19941_22_gram60_right := by decide +kernel

private def box19941_22_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram60_left.bind (run row19941Orientation.signs 13 0xb6716571803161b081b3425354b143b142b140b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram61_run0 : Option (Grid 12) := box19941_22_gram61_run0Rows.map Grid.ofRows
private theorem box19941_22_gram61_run0_eq : (box19941_22_gram60_left.bind (run row19941Orientation.signs 13 0xb6716571803161b081b3425354b143b142b140b1b671b731b031)) = box19941_22_gram61_run0 := by decide +kernel

private theorem box19941_22_gram61_run : box19941_22_gram60_left.bind (run row19941Orientation.signs 13 0xb6716571803161b081b3425354b143b142b140b1b671b731b031) = box19941_22_gram61_run0 :=
  box19941_22_gram61_run0_eq

private def box19941_22_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram61_run0 0 0 4 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram61_left : Option (Grid 12) := box19941_22_gram61_leftRows.map Grid.ofRows
private theorem box19941_22_gram61_left_eq : splitChild? row19941Orientation.signs box19941_22_gram61_run0 0 0 4 11 (36904747009044) false = box19941_22_gram61_left := by decide +kernel

private def box19941_22_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram61_run0 0 0 4 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram61_right : Option (Grid 12) := box19941_22_gram61_rightRows.map Grid.ofRows
private theorem box19941_22_gram61_right_eq : splitChild? row19941Orientation.signs box19941_22_gram61_run0 0 0 4 11 (36904747009044) true = box19941_22_gram61_right := by decide +kernel

private def box19941_22_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram61_left.bind (run row19941Orientation.signs 27 0x9043906260526532503193b86094b94392439043906260525341903164b054ba93b8a5b450b4918484b3b943924354b143b142b140b1))).map Grid.toRows)
private def box19941_22_gram62_run0 : Option (Grid 12) := box19941_22_gram62_run0Rows.map Grid.ofRows
private theorem box19941_22_gram62_run0_eq : (box19941_22_gram61_left.bind (run row19941Orientation.signs 27 0x9043906260526532503193b86094b94392439043906260525341903164b054ba93b8a5b450b4918484b3b943924354b143b142b140b1)) = box19941_22_gram62_run0 := by decide +kernel

private theorem box19941_22_gram62_run : box19941_22_gram61_left.bind (run row19941Orientation.signs 27 0x9043906260526532503193b86094b94392439043906260525341903164b054ba93b8a5b450b4918484b3b943924354b143b142b140b1) = box19941_22_gram62_run0 :=
  box19941_22_gram62_run0_eq

def box19941_22_gram62 : Tree 12 := .close 27 0x9043906260526532503193b86094b94392439043906260525341903164b054ba93b8a5b450b4918484b3b943924354b143b142b140b1
private theorem box19941_22_gram62_checked : box19941_22_gram62.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram61_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram62_run (by decide +kernel)

private def box19941_22_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram61_right.bind (run row19941Orientation.signs 21 0x80944093906293b86094b943924390439062903164b093b8b9439243605293b850b4918484b3b94343b1))).map Grid.toRows)
private def box19941_22_gram63_run0 : Option (Grid 12) := box19941_22_gram63_run0Rows.map Grid.ofRows
private theorem box19941_22_gram63_run0_eq : (box19941_22_gram61_right.bind (run row19941Orientation.signs 21 0x80944093906293b86094b943924390439062903164b093b8b9439243605293b850b4918484b3b94343b1)) = box19941_22_gram63_run0 := by decide +kernel

private theorem box19941_22_gram63_run : box19941_22_gram61_right.bind (run row19941Orientation.signs 21 0x80944093906293b86094b943924390439062903164b093b8b9439243605293b850b4918484b3b94343b1) = box19941_22_gram63_run0 :=
  box19941_22_gram63_run0_eq

def box19941_22_gram63 : Tree 12 := .close 21 0x80944093906293b86094b943924390439062903164b093b8b9439243605293b850b4918484b3b94343b1
private theorem box19941_22_gram63_checked : box19941_22_gram63.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram61_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram63_run (by decide +kernel)

def box19941_22_gram61 : Tree 12 := .split 13 0xb6716571803161b081b3425354b143b142b140b1b671b731b031 4 11 (36904747009044) box19941_22_gram62 box19941_22_gram63
private theorem box19941_22_gram61_checked : box19941_22_gram61.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram60_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram61_run box19941_22_gram61_left_eq box19941_22_gram61_right_eq box19941_22_gram62_checked box19941_22_gram63_checked

private def box19941_22_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram60_right.bind (run row19941Orientation.signs 32 0x65306310531061b460b4506260b1b65161b0b68061b4869460526532635164b061b0b6808694b65260526532b671635184b064b061b06052653250b1b6716571803161b050b481b354b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram64_run0 : Option (Grid 12) := box19941_22_gram64_run0Rows.map Grid.ofRows
private theorem box19941_22_gram64_run0_eq : (box19941_22_gram60_right.bind (run row19941Orientation.signs 32 0x65306310531061b460b4506260b1b65161b0b68061b4869460526532635164b061b0b6808694b65260526532b671635184b064b061b06052653250b1b6716571803161b050b481b354b140b1b671b251b731b031)) = box19941_22_gram64_run0 := by decide +kernel

private def box19941_22_gram64_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram64_run0.bind (run row19941Orientation.signs 10 0x65306310531061b460b4506260b1b65161b0b680))).map Grid.toRows)
private def box19941_22_gram64_run32 : Option (Grid 12) := box19941_22_gram64_run32Rows.map Grid.ofRows
private theorem box19941_22_gram64_run32_eq : (box19941_22_gram64_run0.bind (run row19941Orientation.signs 10 0x65306310531061b460b4506260b1b65161b0b680)) = box19941_22_gram64_run32 := by decide +kernel

private theorem box19941_22_gram64_run : box19941_22_gram60_right.bind (run row19941Orientation.signs 42 0x65306310531061b460b4506260b1b65161b0b68061b4869460526532635164b061b0b6808694b65260526532b671635184b064b061b06052653250b1b6716571803161b050b481b354b140b1b671b251b731b031) = box19941_22_gram64_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x65306310531061b460b4506260b1b65161b0b68061b4869460526532635164b061b0b6808694b65260526532b671635184b064b061b06052653250b1b6716571803161b050b481b354b140b1b671b251b731b031 box19941_22_gram64_run0_eq (box19941_22_gram64_run32_eq)

def box19941_22_gram64 : Tree 12 := .close 42 0x65306310531061b460b4506260b1b65161b0b68061b4869460526532635164b061b0b6808694b65260526532b671635184b064b061b06052653250b1b6716571803161b050b481b354b140b1b671b251b731b031
private theorem box19941_22_gram64_checked : box19941_22_gram64.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram60_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram64_run (by decide +kernel)

def box19941_22_gram60 : Tree 12 := .split 10 0x425343b1431040b1b031b0737083817393b887b3 1 11 (36904747009044) box19941_22_gram61 box19941_22_gram64
private theorem box19941_22_gram60_checked : box19941_22_gram60.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram59_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram60_run box19941_22_gram60_left_eq box19941_22_gram60_right_eq box19941_22_gram61_checked box19941_22_gram64_checked

private def box19941_22_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram59_right.bind (run row19941Orientation.signs 2 0x81b0b031))).map Grid.toRows)
private def box19941_22_gram65_run0 : Option (Grid 12) := box19941_22_gram65_run0Rows.map Grid.ofRows
private theorem box19941_22_gram65_run0_eq : (box19941_22_gram59_right.bind (run row19941Orientation.signs 2 0x81b0b031)) = box19941_22_gram65_run0 := by decide +kernel

private theorem box19941_22_gram65_run : box19941_22_gram59_right.bind (run row19941Orientation.signs 2 0x81b0b031) = box19941_22_gram65_run0 :=
  box19941_22_gram65_run0_eq

private def box19941_22_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram65_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram65_left : Option (Grid 12) := box19941_22_gram65_leftRows.map Grid.ofRows
private theorem box19941_22_gram65_left_eq : splitChild? row19941Orientation.signs box19941_22_gram65_run0 0 0 1 11 (36904747009044) false = box19941_22_gram65_left := by decide +kernel

private def box19941_22_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram65_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram65_right : Option (Grid 12) := box19941_22_gram65_rightRows.map Grid.ofRows
private theorem box19941_22_gram65_right_eq : splitChild? row19941Orientation.signs box19941_22_gram65_run0 0 0 1 11 (36904747009044) true = box19941_22_gram65_right := by decide +kernel

private def box19941_22_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram65_left.bind (run row19941Orientation.signs 7 0x605250b481b354b140b1b731b031))).map Grid.toRows)
private def box19941_22_gram66_run0 : Option (Grid 12) := box19941_22_gram66_run0Rows.map Grid.ofRows
private theorem box19941_22_gram66_run0_eq : (box19941_22_gram65_left.bind (run row19941Orientation.signs 7 0x605250b481b354b140b1b731b031)) = box19941_22_gram66_run0 := by decide +kernel

private theorem box19941_22_gram66_run : box19941_22_gram65_left.bind (run row19941Orientation.signs 7 0x605250b481b354b140b1b731b031) = box19941_22_gram66_run0 :=
  box19941_22_gram66_run0_eq

private def box19941_22_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram66_run0 0 0 4 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram66_left : Option (Grid 12) := box19941_22_gram66_leftRows.map Grid.ofRows
private theorem box19941_22_gram66_left_eq : splitChild? row19941Orientation.signs box19941_22_gram66_run0 0 0 4 11 (36904747009044) false = box19941_22_gram66_left := by decide +kernel

private def box19941_22_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram66_run0 0 0 4 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram66_right : Option (Grid 12) := box19941_22_gram66_rightRows.map Grid.ofRows
private theorem box19941_22_gram66_right_eq : splitChild? row19941Orientation.signs box19941_22_gram66_run0 0 0 4 11 (36904747009044) true = box19941_22_gram66_right := by decide +kernel

private def box19941_22_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram66_left.bind (run row19941Orientation.signs 29 0x20966094925390439062605265326032503164b06320321093b82153b943954392435341903154ba95b893b8918484b34253b94343b140b1b671))).map Grid.toRows)
private def box19941_22_gram67_run0 : Option (Grid 12) := box19941_22_gram67_run0Rows.map Grid.ofRows
private theorem box19941_22_gram67_run0_eq : (box19941_22_gram66_left.bind (run row19941Orientation.signs 29 0x20966094925390439062605265326032503164b06320321093b82153b943954392435341903154ba95b893b8918484b34253b94343b140b1b671)) = box19941_22_gram67_run0 := by decide +kernel

private theorem box19941_22_gram67_run : box19941_22_gram66_left.bind (run row19941Orientation.signs 29 0x20966094925390439062605265326032503164b06320321093b82153b943954392435341903154ba95b893b8918484b34253b94343b140b1b671) = box19941_22_gram67_run0 :=
  box19941_22_gram67_run0_eq

def box19941_22_gram67 : Tree 12 := .close 29 0x20966094925390439062605265326032503164b06320321093b82153b943954392435341903154ba95b893b8918484b34253b94343b140b1b671
private theorem box19941_22_gram67_checked : box19941_22_gram67.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram66_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram67_run (by decide +kernel)

private def box19941_22_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram66_right.bind (run row19941Orientation.signs 27 0x9043906293b86094b943924390439062903164b093b8b94392436052653263b1534161b050b49384918484b34253b65243b1b671b210))).map Grid.toRows)
private def box19941_22_gram68_run0 : Option (Grid 12) := box19941_22_gram68_run0Rows.map Grid.ofRows
private theorem box19941_22_gram68_run0_eq : (box19941_22_gram66_right.bind (run row19941Orientation.signs 27 0x9043906293b86094b943924390439062903164b093b8b94392436052653263b1534161b050b49384918484b34253b65243b1b671b210)) = box19941_22_gram68_run0 := by decide +kernel

private theorem box19941_22_gram68_run : box19941_22_gram66_right.bind (run row19941Orientation.signs 27 0x9043906293b86094b943924390439062903164b093b8b94392436052653263b1534161b050b49384918484b34253b65243b1b671b210) = box19941_22_gram68_run0 :=
  box19941_22_gram68_run0_eq

def box19941_22_gram68 : Tree 12 := .close 27 0x9043906293b86094b943924390439062903164b093b8b94392436052653263b1534161b050b49384918484b34253b65243b1b671b210
private theorem box19941_22_gram68_checked : box19941_22_gram68.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram66_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram68_run (by decide +kernel)

def box19941_22_gram66 : Tree 12 := .split 7 0x605250b481b354b140b1b731b031 4 11 (36904747009044) box19941_22_gram67 box19941_22_gram68
private theorem box19941_22_gram66_checked : box19941_22_gram66.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram65_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram66_run box19941_22_gram66_left_eq box19941_22_gram66_right_eq box19941_22_gram67_checked box19941_22_gram68_checked

private def box19941_22_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram65_right.bind (run row19941Orientation.signs 25 0x64988496869486b084b064b0b640b6526052653250b1b671803164b061b06520b21050b481b354b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_22_gram69_run0 : Option (Grid 12) := box19941_22_gram69_run0Rows.map Grid.ofRows
private theorem box19941_22_gram69_run0_eq : (box19941_22_gram65_right.bind (run row19941Orientation.signs 25 0x64988496869486b084b064b0b640b6526052653250b1b671803164b061b06520b21050b481b354b140b1b671b051b731b031)) = box19941_22_gram69_run0 := by decide +kernel

private theorem box19941_22_gram69_run : box19941_22_gram65_right.bind (run row19941Orientation.signs 25 0x64988496869486b084b064b0b640b6526052653250b1b671803164b061b06520b21050b481b354b140b1b671b051b731b031) = box19941_22_gram69_run0 :=
  box19941_22_gram69_run0_eq

def box19941_22_gram69 : Tree 12 := .close 25 0x64988496869486b084b064b0b640b6526052653250b1b671803164b061b06520b21050b481b354b140b1b671b051b731b031
private theorem box19941_22_gram69_checked : box19941_22_gram69.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram65_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram69_run (by decide +kernel)

def box19941_22_gram65 : Tree 12 := .split 2 0x81b0b031 1 11 (36904747009044) box19941_22_gram66 box19941_22_gram69
private theorem box19941_22_gram65_checked : box19941_22_gram65.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram59_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram65_run box19941_22_gram65_left_eq box19941_22_gram65_right_eq box19941_22_gram66_checked box19941_22_gram69_checked

def box19941_22_gram59 : Tree 12 := .split 1 0x54b1 3 11 (-128174959840616) box19941_22_gram60 box19941_22_gram65
private theorem box19941_22_gram59_checked : box19941_22_gram59.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram58_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram59_run box19941_22_gram59_left_eq box19941_22_gram59_right_eq box19941_22_gram60_checked box19941_22_gram65_checked

private def box19941_22_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram58_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_22_gram70_run0 : Option (Grid 12) := box19941_22_gram70_run0Rows.map Grid.ofRows
private theorem box19941_22_gram70_run0_eq : (box19941_22_gram58_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_22_gram70_run0 := by decide +kernel

private theorem box19941_22_gram70_run : box19941_22_gram58_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_22_gram70_run0 :=
  box19941_22_gram70_run0_eq

private def box19941_22_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram70_run0 0 0 3 11 (-128174959840616) false).map Grid.toRows)
private def box19941_22_gram70_left : Option (Grid 12) := box19941_22_gram70_leftRows.map Grid.ofRows
private theorem box19941_22_gram70_left_eq : splitChild? row19941Orientation.signs box19941_22_gram70_run0 0 0 3 11 (-128174959840616) false = box19941_22_gram70_left := by decide +kernel

private def box19941_22_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram70_run0 0 0 3 11 (-128174959840616) true).map Grid.toRows)
private def box19941_22_gram70_right : Option (Grid 12) := box19941_22_gram70_rightRows.map Grid.ofRows
private theorem box19941_22_gram70_right_eq : splitChild? row19941Orientation.signs box19941_22_gram70_run0 0 0 3 11 (-128174959840616) true = box19941_22_gram70_right := by decide +kernel

private def box19941_22_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram70_left.bind (run row19941Orientation.signs 7 0xb031b0737083817393b887b3b731))).map Grid.toRows)
private def box19941_22_gram71_run0 : Option (Grid 12) := box19941_22_gram71_run0Rows.map Grid.ofRows
private theorem box19941_22_gram71_run0_eq : (box19941_22_gram70_left.bind (run row19941Orientation.signs 7 0xb031b0737083817393b887b3b731)) = box19941_22_gram71_run0 := by decide +kernel

private theorem box19941_22_gram71_run : box19941_22_gram70_left.bind (run row19941Orientation.signs 7 0xb031b0737083817393b887b3b731) = box19941_22_gram71_run0 :=
  box19941_22_gram71_run0_eq

private def box19941_22_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram71_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram71_left : Option (Grid 12) := box19941_22_gram71_leftRows.map Grid.ofRows
private theorem box19941_22_gram71_left_eq : splitChild? row19941Orientation.signs box19941_22_gram71_run0 0 0 4 11 (59722300216936) false = box19941_22_gram71_left := by decide +kernel

private def box19941_22_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram71_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram71_right : Option (Grid 12) := box19941_22_gram71_rightRows.map Grid.ofRows
private theorem box19941_22_gram71_right_eq : splitChild? row19941Orientation.signs box19941_22_gram71_run0 0 0 4 11 (59722300216936) true = box19941_22_gram71_right := by decide +kernel

private def box19941_22_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram71_left.bind (run row19941Orientation.signs 2 0x43b040b1))).map Grid.toRows)
private def box19941_22_gram72_run0 : Option (Grid 12) := box19941_22_gram72_run0Rows.map Grid.ofRows
private theorem box19941_22_gram72_run0_eq : (box19941_22_gram71_left.bind (run row19941Orientation.signs 2 0x43b040b1)) = box19941_22_gram72_run0 := by decide +kernel

private theorem box19941_22_gram72_run : box19941_22_gram71_left.bind (run row19941Orientation.signs 2 0x43b040b1) = box19941_22_gram72_run0 :=
  box19941_22_gram72_run0_eq

private def box19941_22_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram72_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram72_left : Option (Grid 12) := box19941_22_gram72_leftRows.map Grid.ofRows
private theorem box19941_22_gram72_left_eq : splitChild? row19941Orientation.signs box19941_22_gram72_run0 0 0 1 11 (36904747009044) false = box19941_22_gram72_left := by decide +kernel

private def box19941_22_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram72_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram72_right : Option (Grid 12) := box19941_22_gram72_rightRows.map Grid.ofRows
private theorem box19941_22_gram72_right_eq : splitChild? row19941Orientation.signs box19941_22_gram72_run0 0 0 1 11 (36904747009044) true = box19941_22_gram72_right := by decide +kernel

private def box19941_22_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram72_left.bind (run row19941Orientation.signs 32 0xb38484b38490439093b89062b94060949084908392439062603264b0324093b84253b943924342b1b671b25161b0213093b8b943324093b8b94342b19384b25184b06052803150b484b381b3425354b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram73_run0 : Option (Grid 12) := box19941_22_gram73_run0Rows.map Grid.ofRows
private theorem box19941_22_gram73_run0_eq : (box19941_22_gram72_left.bind (run row19941Orientation.signs 32 0xb38484b38490439093b89062b94060949084908392439062603264b0324093b84253b943924342b1b671b25161b0213093b8b943324093b8b94342b19384b25184b06052803150b484b381b3425354b143b140b1b671b731b031)) = box19941_22_gram73_run0 := by decide +kernel

private def box19941_22_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram73_run0.bind (run row19941Orientation.signs 13 0xb38484b38490439093b89062b940609490849083924390626032))).map Grid.toRows)
private def box19941_22_gram73_run32 : Option (Grid 12) := box19941_22_gram73_run32Rows.map Grid.ofRows
private theorem box19941_22_gram73_run32_eq : (box19941_22_gram73_run0.bind (run row19941Orientation.signs 13 0xb38484b38490439093b89062b940609490849083924390626032)) = box19941_22_gram73_run32 := by decide +kernel

private theorem box19941_22_gram73_run : box19941_22_gram72_left.bind (run row19941Orientation.signs 45 0xb38484b38490439093b89062b94060949084908392439062603264b0324093b84253b943924342b1b671b25161b0213093b8b943324093b8b94342b19384b25184b06052803150b484b381b3425354b143b140b1b671b731b031) = box19941_22_gram73_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0xb38484b38490439093b89062b94060949084908392439062603264b0324093b84253b943924342b1b671b25161b0213093b8b943324093b8b94342b19384b25184b06052803150b484b381b3425354b143b140b1b671b731b031 box19941_22_gram73_run0_eq (box19941_22_gram73_run32_eq)

def box19941_22_gram73 : Tree 12 := .close 45 0xb38484b38490439093b89062b94060949084908392439062603264b0324093b84253b943924342b1b671b25161b0213093b8b943324093b8b94342b19384b25184b06052803150b484b381b3425354b143b140b1b671b731b031
private theorem box19941_22_gram73_checked : box19941_22_gram73.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram72_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram73_run (by decide +kernel)

private def box19941_22_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram72_right.bind (run row19941Orientation.signs 32 0xb96363b161b0b980b680b64093b860b4869490626052653260b16351b94164b061b0b680b940321061b4869492439062b6526052653260b1b6716351b251904184b064b061b02130321061b4918484b34253215392436052653250b1b6715341803184b064b061b0652071ba50b481b3425354b143b140b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram74_run0 : Option (Grid 12) := box19941_22_gram74_run0Rows.map Grid.ofRows
private theorem box19941_22_gram74_run0_eq : (box19941_22_gram72_right.bind (run row19941Orientation.signs 32 0xb96363b161b0b980b680b64093b860b4869490626052653260b16351b94164b061b0b680b940321061b4869492439062b6526052653260b1b6716351b251904184b064b061b02130321061b4918484b34253215392436052653250b1b6715341803184b064b061b0652071ba50b481b3425354b143b140b1b671b731b031)) = box19941_22_gram74_run0 := by decide +kernel

private def box19941_22_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram74_run0.bind (run row19941Orientation.signs 31 0xb96363b161b0b980b680b64093b860b4869490626052653260b16351b94164b061b0b680b940321061b4869492439062b6526052653260b1b6716351b251))).map Grid.toRows)
private def box19941_22_gram74_run32 : Option (Grid 12) := box19941_22_gram74_run32Rows.map Grid.ofRows
private theorem box19941_22_gram74_run32_eq : (box19941_22_gram74_run0.bind (run row19941Orientation.signs 31 0xb96363b161b0b980b680b64093b860b4869490626052653260b16351b94164b061b0b680b940321061b4869492439062b6526052653260b1b6716351b251)) = box19941_22_gram74_run32 := by decide +kernel

private theorem box19941_22_gram74_run : box19941_22_gram72_right.bind (run row19941Orientation.signs 63 0xb96363b161b0b980b680b64093b860b4869490626052653260b16351b94164b061b0b680b940321061b4869492439062b6526052653260b1b6716351b251904184b064b061b02130321061b4918484b34253215392436052653250b1b6715341803184b064b061b0652071ba50b481b3425354b143b140b1b671b731b031) = box19941_22_gram74_run32 :=
  run_from_eq row19941Orientation.signs 32 31 0xb96363b161b0b980b680b64093b860b4869490626052653260b16351b94164b061b0b680b940321061b4869492439062b6526052653260b1b6716351b251904184b064b061b02130321061b4918484b34253215392436052653250b1b6715341803184b064b061b0652071ba50b481b3425354b143b140b1b671b731b031 box19941_22_gram74_run0_eq (box19941_22_gram74_run32_eq)

def box19941_22_gram74 : Tree 12 := .close 63 0xb96363b161b0b980b680b64093b860b4869490626052653260b16351b94164b061b0b680b940321061b4869492439062b6526052653260b1b6716351b251904184b064b061b02130321061b4918484b34253215392436052653250b1b6715341803184b064b061b0652071ba50b481b3425354b143b140b1b671b731b031
private theorem box19941_22_gram74_checked : box19941_22_gram74.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram72_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram74_run (by decide +kernel)

def box19941_22_gram72 : Tree 12 := .split 2 0x43b040b1 1 11 (36904747009044) box19941_22_gram73 box19941_22_gram74
private theorem box19941_22_gram72_checked : box19941_22_gram72.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram71_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram72_run box19941_22_gram72_left_eq box19941_22_gram72_right_eq box19941_22_gram73_checked box19941_22_gram74_checked

private def box19941_22_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram71_right.bind (run row19941Orientation.signs 16 0xb6748173b073b671657143b787b371b374b170b1b7a1b7a474ba71baa1b474b1))).map Grid.toRows)
private def box19941_22_gram75_run0 : Option (Grid 12) := box19941_22_gram75_run0Rows.map Grid.ofRows
private theorem box19941_22_gram75_run0_eq : (box19941_22_gram71_right.bind (run row19941Orientation.signs 16 0xb6748173b073b671657143b787b371b374b170b1b7a1b7a474ba71baa1b474b1)) = box19941_22_gram75_run0 := by decide +kernel

private theorem box19941_22_gram75_run : box19941_22_gram71_right.bind (run row19941Orientation.signs 16 0xb6748173b073b671657143b787b371b374b170b1b7a1b7a474ba71baa1b474b1) = box19941_22_gram75_run0 :=
  box19941_22_gram75_run0_eq

private def box19941_22_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram75_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram75_left : Option (Grid 12) := box19941_22_gram75_leftRows.map Grid.ofRows
private theorem box19941_22_gram75_left_eq : splitChild? row19941Orientation.signs box19941_22_gram75_run0 0 0 1 11 (36904747009044) false = box19941_22_gram75_left := by decide +kernel

private def box19941_22_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram75_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram75_right : Option (Grid 12) := box19941_22_gram75_rightRows.map Grid.ofRows
private theorem box19941_22_gram75_right_eq : splitChild? row19941Orientation.signs box19941_22_gram75_run0 0 0 1 11 (36904747009044) true = box19941_22_gram75_right := by decide +kernel

private def box19941_22_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram75_left.bind (run row19941Orientation.signs 32 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b061b03240213075ba6375617550b442536052653242b160b140b1b7a1b67161b0b2403240213075ba6375617550b4b67471b3b07342532153605265326032a5b174b163b140b1b7a1b6718541803164b061b0324075ba74baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b03161b0))).map Grid.toRows)
private def box19941_22_gram76_run0 : Option (Grid 12) := box19941_22_gram76_run0Rows.map Grid.ofRows
private theorem box19941_22_gram76_run0_eq : (box19941_22_gram75_left.bind (run row19941Orientation.signs 32 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b061b03240213075ba6375617550b442536052653242b160b140b1b7a1b67161b0b2403240213075ba6375617550b4b67471b3b07342532153605265326032a5b174b163b140b1b7a1b6718541803164b061b0324075ba74baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b03161b0)) = box19941_22_gram76_run0 := by decide +kernel

private def box19941_22_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram76_run0.bind (run row19941Orientation.signs 32 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b061b03240213075ba6375617550b442536052653242b160b140b1b7a1b67161b0b2403240213075ba6375617550b4b67471b3b07342532153605265326032a5b1))).map Grid.toRows)
private def box19941_22_gram76_run32 : Option (Grid 12) := box19941_22_gram76_run32Rows.map Grid.ofRows
private theorem box19941_22_gram76_run32_eq : (box19941_22_gram76_run0.bind (run row19941Orientation.signs 32 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b061b03240213075ba6375617550b442536052653242b160b140b1b7a1b67161b0b2403240213075ba6375617550b4b67471b3b07342532153605265326032a5b1)) = box19941_22_gram76_run32 := by decide +kernel

private def box19941_22_gram76_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram76_run32.bind (run row19941Orientation.signs 32 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b0))).map Grid.toRows)
private def box19941_22_gram76_run64 : Option (Grid 12) := box19941_22_gram76_run64Rows.map Grid.ofRows
private theorem box19941_22_gram76_run64_eq : (box19941_22_gram76_run32.bind (run row19941Orientation.signs 32 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b0)) = box19941_22_gram76_run64 := by decide +kernel

private def box19941_22_gram76_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram76_run64.bind (run row19941Orientation.signs 17 0x643242b143606340b2403240213064988496427686756375869487b3725321536043))).map Grid.toRows)
private def box19941_22_gram76_run96 : Option (Grid 12) := box19941_22_gram76_run96Rows.map Grid.ofRows
private theorem box19941_22_gram76_run96_eq : (box19941_22_gram76_run64.bind (run row19941Orientation.signs 17 0x643242b143606340b2403240213064988496427686756375869487b3725321536043)) = box19941_22_gram76_run96 := by decide +kernel

private theorem box19941_22_gram76_run : box19941_22_gram75_left.bind (run row19941Orientation.signs 113 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b061b03240213075ba6375617550b442536052653242b160b140b1b7a1b67161b0b2403240213075ba6375617550b4b67471b3b07342532153605265326032a5b174b163b140b1b7a1b6718541803164b061b0324075ba74baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b03161b0) = box19941_22_gram76_run96 :=
  run_from_eq row19941Orientation.signs 32 81 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b061b03240213075ba6375617550b442536052653242b160b140b1b7a1b67161b0b2403240213075ba6375617550b4b67471b3b07342532153605265326032a5b174b163b140b1b7a1b6718541803164b061b0324075ba74baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b03161b0 box19941_22_gram76_run0_eq (run_from_eq row19941Orientation.signs 32 49 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b061b03240213075ba6375617550b442536052653242b160b140b1b7a1b67161b0b2403240213075ba6375617550b4b67471b3b07342532153605265326032a5b1 box19941_22_gram76_run32_eq (run_from_eq row19941Orientation.signs 32 17 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b0 box19941_22_gram76_run64_eq (box19941_22_gram76_run96_eq)))

def box19941_22_gram76 : Tree 12 := .close 113 0x643242b143606340b2403240213064988496427686756375869487b372532153604353626052653274b172b142b140b1b7a1753184b064b032402130b21064988675637550b4869487b371b3b0734253215353626052653242b160b1b67184b064b061b03240213075ba6375617550b442536052653242b160b140b1b7a1b67161b0b2403240213075ba6375617550b4b67471b3b07342532153605265326032a5b174b163b140b1b7a1b6718541803164b061b0324075ba74baa1b450b4b7a484b381b371b3b0734253b652a5b174b154b143b142b140b1b671b251b731b03161b0
private theorem box19941_22_gram76_checked : box19941_22_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram75_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram76_run (by decide +kernel)

private def box19941_22_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram75_right.bind (run row19941Orientation.signs 32 0x819791879785976591a49184a974957497b387b381739543653275b174b1b7a1857184715371437184b074ba71ba637575b4a1b495a487b381b36532a5b154b163b143b140b1b7a1b941b731b03161b0))).map Grid.toRows)
private def box19941_22_gram77_run0 : Option (Grid 12) := box19941_22_gram77_run0Rows.map Grid.ofRows
private theorem box19941_22_gram77_run0_eq : (box19941_22_gram75_right.bind (run row19941Orientation.signs 32 0x819791879785976591a49184a974957497b387b381739543653275b174b1b7a1857184715371437184b074ba71ba637575b4a1b495a487b381b36532a5b154b163b143b140b1b7a1b941b731b03161b0)) = box19941_22_gram77_run0 := by decide +kernel

private def box19941_22_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram77_run0.bind (run row19941Orientation.signs 8 0x819791879785976591a49184a9749574))).map Grid.toRows)
private def box19941_22_gram77_run32 : Option (Grid 12) := box19941_22_gram77_run32Rows.map Grid.ofRows
private theorem box19941_22_gram77_run32_eq : (box19941_22_gram77_run0.bind (run row19941Orientation.signs 8 0x819791879785976591a49184a9749574)) = box19941_22_gram77_run32 := by decide +kernel

private theorem box19941_22_gram77_run : box19941_22_gram75_right.bind (run row19941Orientation.signs 40 0x819791879785976591a49184a974957497b387b381739543653275b174b1b7a1857184715371437184b074ba71ba637575b4a1b495a487b381b36532a5b154b163b143b140b1b7a1b941b731b03161b0) = box19941_22_gram77_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x819791879785976591a49184a974957497b387b381739543653275b174b1b7a1857184715371437184b074ba71ba637575b4a1b495a487b381b36532a5b154b163b143b140b1b7a1b941b731b03161b0 box19941_22_gram77_run0_eq (box19941_22_gram77_run32_eq)

def box19941_22_gram77 : Tree 12 := .close 40 0x819791879785976591a49184a974957497b387b381739543653275b174b1b7a1857184715371437184b074ba71ba637575b4a1b495a487b381b36532a5b154b163b143b140b1b7a1b941b731b03161b0
private theorem box19941_22_gram77_checked : box19941_22_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram75_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram77_run (by decide +kernel)

def box19941_22_gram75 : Tree 12 := .split 16 0xb6748173b073b671657143b787b371b374b170b1b7a1b7a474ba71baa1b474b1 1 11 (36904747009044) box19941_22_gram76 box19941_22_gram77
private theorem box19941_22_gram75_checked : box19941_22_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram71_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram75_run box19941_22_gram75_left_eq box19941_22_gram75_right_eq box19941_22_gram76_checked box19941_22_gram77_checked

def box19941_22_gram71 : Tree 12 := .split 7 0xb031b0737083817393b887b3b731 4 11 (59722300216936) box19941_22_gram72 box19941_22_gram75
private theorem box19941_22_gram71_checked : box19941_22_gram71.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram70_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram71_run box19941_22_gram71_left_eq box19941_22_gram71_right_eq box19941_22_gram72_checked box19941_22_gram75_checked

private def box19941_22_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram70_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031))).map Grid.toRows)
private def box19941_22_gram78_run0 : Option (Grid 12) := box19941_22_gram78_run0Rows.map Grid.ofRows
private theorem box19941_22_gram78_run0_eq : (box19941_22_gram70_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031)) = box19941_22_gram78_run0 := by decide +kernel

private theorem box19941_22_gram78_run : box19941_22_gram70_right.bind (run row19941Orientation.signs 4 0x81b043baa3b1b031) = box19941_22_gram78_run0 :=
  box19941_22_gram78_run0_eq

private def box19941_22_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram78_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram78_left : Option (Grid 12) := box19941_22_gram78_leftRows.map Grid.ofRows
private theorem box19941_22_gram78_left_eq : splitChild? row19941Orientation.signs box19941_22_gram78_run0 0 0 4 11 (59722300216936) false = box19941_22_gram78_left := by decide +kernel

private def box19941_22_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram78_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram78_right : Option (Grid 12) := box19941_22_gram78_rightRows.map Grid.ofRows
private theorem box19941_22_gram78_right_eq : splitChild? row19941Orientation.signs box19941_22_gram78_run0 0 0 4 11 (59722300216936) true = box19941_22_gram78_right := by decide +kernel

private theorem box19941_22_gram79_run : box19941_22_gram78_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram78_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram78_left

private def box19941_22_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram78_left 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram79_left : Option (Grid 12) := box19941_22_gram79_leftRows.map Grid.ofRows
private theorem box19941_22_gram79_left_eq : splitChild? row19941Orientation.signs box19941_22_gram78_left 0 0 1 11 (36904747009044) false = box19941_22_gram79_left := by decide +kernel

private def box19941_22_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram78_left 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram79_right : Option (Grid 12) := box19941_22_gram79_rightRows.map Grid.ofRows
private theorem box19941_22_gram79_right_eq : splitChild? row19941Orientation.signs box19941_22_gram78_left 0 0 1 11 (36904747009044) true = box19941_22_gram79_right := by decide +kernel

private def box19941_22_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram79_left.bind (run row19941Orientation.signs 32 0x8130809440939062934093b86094b943924390439062603264b093b890834253b943924393b8b94360526532b6716571534161b03240632050b4938484b381b34253b652605254b143b142b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram80_run0 : Option (Grid 12) := box19941_22_gram80_run0Rows.map Grid.ofRows
private theorem box19941_22_gram80_run0_eq : (box19941_22_gram79_left.bind (run row19941Orientation.signs 32 0x8130809440939062934093b86094b943924390439062603264b093b890834253b943924393b8b94360526532b6716571534161b03240632050b4938484b381b34253b652605254b143b142b150b140b1b671b251b731b031)) = box19941_22_gram80_run0 := by decide +kernel

private def box19941_22_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram80_run0.bind (run row19941Orientation.signs 12 0x8130809440939062934093b86094b9439243904390626032))).map Grid.toRows)
private def box19941_22_gram80_run32 : Option (Grid 12) := box19941_22_gram80_run32Rows.map Grid.ofRows
private theorem box19941_22_gram80_run32_eq : (box19941_22_gram80_run0.bind (run row19941Orientation.signs 12 0x8130809440939062934093b86094b9439243904390626032)) = box19941_22_gram80_run32 := by decide +kernel

private theorem box19941_22_gram80_run : box19941_22_gram79_left.bind (run row19941Orientation.signs 44 0x8130809440939062934093b86094b943924390439062603264b093b890834253b943924393b8b94360526532b6716571534161b03240632050b4938484b381b34253b652605254b143b142b150b140b1b671b251b731b031) = box19941_22_gram80_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x8130809440939062934093b86094b943924390439062603264b093b890834253b943924393b8b94360526532b6716571534161b03240632050b4938484b381b34253b652605254b143b142b150b140b1b671b251b731b031 box19941_22_gram80_run0_eq (box19941_22_gram80_run32_eq)

def box19941_22_gram80 : Tree 12 := .close 44 0x8130809440939062934093b86094b943924390439062603264b093b890834253b943924393b8b94360526532b6716571534161b03240632050b4938484b381b34253b652605254b143b142b150b140b1b671b251b731b031
private theorem box19941_22_gram80_checked : box19941_22_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram79_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram80_run (by decide +kernel)

private def box19941_22_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram79_right.bind (run row19941Orientation.signs 32 0x409660949084645390626052653263b1903184b061b0b64093b8918484b3b9439243b6526052653250b1b6714351803164b061b06520b21050b4938484b381b3425354b143b140b1b671b051b731b031))).map Grid.toRows)
private def box19941_22_gram81_run0 : Option (Grid 12) := box19941_22_gram81_run0Rows.map Grid.ofRows
private theorem box19941_22_gram81_run0_eq : (box19941_22_gram79_right.bind (run row19941Orientation.signs 32 0x409660949084645390626052653263b1903184b061b0b64093b8918484b3b9439243b6526052653250b1b6714351803164b061b06520b21050b4938484b381b3425354b143b140b1b671b051b731b031)) = box19941_22_gram81_run0 := by decide +kernel

private def box19941_22_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram81_run0.bind (run row19941Orientation.signs 8 0x409660949084645390626052653263b1))).map Grid.toRows)
private def box19941_22_gram81_run32 : Option (Grid 12) := box19941_22_gram81_run32Rows.map Grid.ofRows
private theorem box19941_22_gram81_run32_eq : (box19941_22_gram81_run0.bind (run row19941Orientation.signs 8 0x409660949084645390626052653263b1)) = box19941_22_gram81_run32 := by decide +kernel

private theorem box19941_22_gram81_run : box19941_22_gram79_right.bind (run row19941Orientation.signs 40 0x409660949084645390626052653263b1903184b061b0b64093b8918484b3b9439243b6526052653250b1b6714351803164b061b06520b21050b4938484b381b3425354b143b140b1b671b051b731b031) = box19941_22_gram81_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x409660949084645390626052653263b1903184b061b0b64093b8918484b3b9439243b6526052653250b1b6714351803164b061b06520b21050b4938484b381b3425354b143b140b1b671b051b731b031 box19941_22_gram81_run0_eq (box19941_22_gram81_run32_eq)

def box19941_22_gram81 : Tree 12 := .close 40 0x409660949084645390626052653263b1903184b061b0b64093b8918484b3b9439243b6526052653250b1b6714351803164b061b06520b21050b4938484b381b3425354b143b140b1b671b051b731b031
private theorem box19941_22_gram81_checked : box19941_22_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram79_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram81_run (by decide +kernel)

def box19941_22_gram79 : Tree 12 := .split 0 0x0 1 11 (36904747009044) box19941_22_gram80 box19941_22_gram81
private theorem box19941_22_gram79_checked : box19941_22_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram78_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram79_run box19941_22_gram79_left_eq box19941_22_gram79_right_eq box19941_22_gram80_checked box19941_22_gram81_checked

private theorem box19941_22_gram82_run : box19941_22_gram78_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram78_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram78_right

private def box19941_22_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram78_right 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram82_left : Option (Grid 12) := box19941_22_gram82_leftRows.map Grid.ofRows
private theorem box19941_22_gram82_left_eq : splitChild? row19941Orientation.signs box19941_22_gram78_right 0 0 1 11 (36904747009044) false = box19941_22_gram82_left := by decide +kernel

private def box19941_22_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram78_right 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram82_right : Option (Grid 12) := box19941_22_gram82_rightRows.map Grid.ofRows
private theorem box19941_22_gram82_right_eq : splitChild? row19941Orientation.signs box19941_22_gram78_right 0 0 1 11 (36904747009044) true = box19941_22_gram82_right := by decide +kernel

private def box19941_22_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram82_left.bind (run row19941Orientation.signs 32 0x90629276609497b3b943924390439062643093b89276609497b3b943924390439062603272b142b1b7a164b032402130632093b890834253b943924393b871b3b94393b8b943605265326032b7a1b671657161b032406320a1b450b4938484b34253b652605254b143b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram83_run0 : Option (Grid 12) := box19941_22_gram83_run0Rows.map Grid.ofRows
private theorem box19941_22_gram83_run0_eq : (box19941_22_gram82_left.bind (run row19941Orientation.signs 32 0x90629276609497b3b943924390439062643093b89276609497b3b943924390439062603272b142b1b7a164b032402130632093b890834253b943924393b871b3b94393b8b943605265326032b7a1b671657161b032406320a1b450b4938484b34253b652605254b143b150b140b1b671b251b731b031)) = box19941_22_gram83_run0 := by decide +kernel

private def box19941_22_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram83_run0.bind (run row19941Orientation.signs 27 0x90629276609497b3b943924390439062643093b89276609497b3b943924390439062603272b142b1b7a164b032402130632093b89083))).map Grid.toRows)
private def box19941_22_gram83_run32 : Option (Grid 12) := box19941_22_gram83_run32Rows.map Grid.ofRows
private theorem box19941_22_gram83_run32_eq : (box19941_22_gram83_run0.bind (run row19941Orientation.signs 27 0x90629276609497b3b943924390439062643093b89276609497b3b943924390439062603272b142b1b7a164b032402130632093b89083)) = box19941_22_gram83_run32 := by decide +kernel

private theorem box19941_22_gram83_run : box19941_22_gram82_left.bind (run row19941Orientation.signs 59 0x90629276609497b3b943924390439062643093b89276609497b3b943924390439062603272b142b1b7a164b032402130632093b890834253b943924393b871b3b94393b8b943605265326032b7a1b671657161b032406320a1b450b4938484b34253b652605254b143b150b140b1b671b251b731b031) = box19941_22_gram83_run32 :=
  run_from_eq row19941Orientation.signs 32 27 0x90629276609497b3b943924390439062643093b89276609497b3b943924390439062603272b142b1b7a164b032402130632093b890834253b943924393b871b3b94393b8b943605265326032b7a1b671657161b032406320a1b450b4938484b34253b652605254b143b150b140b1b671b251b731b031 box19941_22_gram83_run0_eq (box19941_22_gram83_run32_eq)

def box19941_22_gram83 : Tree 12 := .close 59 0x90629276609497b3b943924390439062643093b89276609497b3b943924390439062603272b142b1b7a164b032402130632093b890834253b943924393b871b3b94393b8b943605265326032b7a1b671657161b032406320a1b450b4938484b34253b652605254b143b150b140b1b671b251b731b031
private theorem box19941_22_gram83_checked : box19941_22_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram82_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram83_run (by decide +kernel)

private def box19941_22_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram82_right.bind (run row19941Orientation.signs 32 0x4098907697859765975395436052653275b16351903161b0321075ba9384918487b384b371b3b07321536052a5b185b170b1b7a1b671435195415341803161b0a1b450b481b354b143b140b1b671b051b731))).map Grid.toRows)
private def box19941_22_gram84_run0 : Option (Grid 12) := box19941_22_gram84_run0Rows.map Grid.ofRows
private theorem box19941_22_gram84_run0_eq : (box19941_22_gram82_right.bind (run row19941Orientation.signs 32 0x4098907697859765975395436052653275b16351903161b0321075ba9384918487b384b371b3b07321536052a5b185b170b1b7a1b671435195415341803161b0a1b450b481b354b143b140b1b671b051b731)) = box19941_22_gram84_run0 := by decide +kernel

private def box19941_22_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram84_run0.bind (run row19941Orientation.signs 9 0x4098907697859765975395436052653275b1))).map Grid.toRows)
private def box19941_22_gram84_run32 : Option (Grid 12) := box19941_22_gram84_run32Rows.map Grid.ofRows
private theorem box19941_22_gram84_run32_eq : (box19941_22_gram84_run0.bind (run row19941Orientation.signs 9 0x4098907697859765975395436052653275b1)) = box19941_22_gram84_run32 := by decide +kernel

private theorem box19941_22_gram84_run : box19941_22_gram82_right.bind (run row19941Orientation.signs 41 0x4098907697859765975395436052653275b16351903161b0321075ba9384918487b384b371b3b07321536052a5b185b170b1b7a1b671435195415341803161b0a1b450b481b354b143b140b1b671b051b731) = box19941_22_gram84_run32 :=
  run_from_eq row19941Orientation.signs 32 9 0x4098907697859765975395436052653275b16351903161b0321075ba9384918487b384b371b3b07321536052a5b185b170b1b7a1b671435195415341803161b0a1b450b481b354b143b140b1b671b051b731 box19941_22_gram84_run0_eq (box19941_22_gram84_run32_eq)

def box19941_22_gram84 : Tree 12 := .close 41 0x4098907697859765975395436052653275b16351903161b0321075ba9384918487b384b371b3b07321536052a5b185b170b1b7a1b671435195415341803161b0a1b450b481b354b143b140b1b671b051b731
private theorem box19941_22_gram84_checked : box19941_22_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram84_run (by decide +kernel)

def box19941_22_gram82 : Tree 12 := .split 0 0x0 1 11 (36904747009044) box19941_22_gram83 box19941_22_gram84
private theorem box19941_22_gram82_checked : box19941_22_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram78_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram82_run box19941_22_gram82_left_eq box19941_22_gram82_right_eq box19941_22_gram83_checked box19941_22_gram84_checked

def box19941_22_gram78 : Tree 12 := .split 4 0x81b043baa3b1b031 4 11 (59722300216936) box19941_22_gram79 box19941_22_gram82
private theorem box19941_22_gram78_checked : box19941_22_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram70_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram78_run box19941_22_gram78_left_eq box19941_22_gram78_right_eq box19941_22_gram79_checked box19941_22_gram82_checked

def box19941_22_gram70 : Tree 12 := .split 1 0xa1b4 3 11 (-128174959840616) box19941_22_gram71 box19941_22_gram78
private theorem box19941_22_gram70_checked : box19941_22_gram70.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram58_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram70_run box19941_22_gram70_left_eq box19941_22_gram70_right_eq box19941_22_gram71_checked box19941_22_gram78_checked

def box19941_22_gram58 : Tree 12 := .split 3 0xb652b052b251 4 11 (48313523612990) box19941_22_gram59 box19941_22_gram70
theorem box19941_22_gram58_checked : box19941_22_gram58.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram57_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram58_run box19941_22_gram58_left_eq box19941_22_gram58_right_eq box19941_22_gram59_checked box19941_22_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
