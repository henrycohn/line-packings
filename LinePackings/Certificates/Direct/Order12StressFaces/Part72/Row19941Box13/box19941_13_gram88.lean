module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box13.Bounds

/-! # Gram checks for row 19941 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_13_gram88_run : box19941_13_gram16_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram16_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram16_right

private def box19941_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram16_right 0 0 1 11 (43826215105809) false).map Grid.toRows)
private def box19941_13_gram88_left : Option (Grid 12) := box19941_13_gram88_leftRows.map Grid.ofRows
private theorem box19941_13_gram88_left_eq : splitChild? row19941Orientation.signs box19941_13_gram16_right 0 0 1 11 (43826215105809) false = box19941_13_gram88_left := by decide +kernel

private def box19941_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram16_right 0 0 1 11 (43826215105809) true).map Grid.toRows)
private def box19941_13_gram88_right : Option (Grid 12) := box19941_13_gram88_rightRows.map Grid.ofRows
private theorem box19941_13_gram88_right_eq : splitChild? row19941Orientation.signs box19941_13_gram16_right 0 0 1 11 (43826215105809) true = box19941_13_gram88_right := by decide +kernel

private def box19941_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram88_left.bind (run row19941Orientation.signs 4 0xa1b4b652b251b731))).map Grid.toRows)
private def box19941_13_gram89_run0 : Option (Grid 12) := box19941_13_gram89_run0Rows.map Grid.ofRows
private theorem box19941_13_gram89_run0_eq : (box19941_13_gram88_left.bind (run row19941Orientation.signs 4 0xa1b4b652b251b731)) = box19941_13_gram89_run0 := by decide +kernel

private theorem box19941_13_gram89_run : box19941_13_gram88_left.bind (run row19941Orientation.signs 4 0xa1b4b652b251b731) = box19941_13_gram89_run0 :=
  box19941_13_gram89_run0_eq

private def box19941_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram89_run0 0 0 3 11 (-136710626180801) false).map Grid.toRows)
private def box19941_13_gram89_left : Option (Grid 12) := box19941_13_gram89_leftRows.map Grid.ofRows
private theorem box19941_13_gram89_left_eq : splitChild? row19941Orientation.signs box19941_13_gram89_run0 0 0 3 11 (-136710626180801) false = box19941_13_gram89_left := by decide +kernel

private def box19941_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram89_run0 0 0 3 11 (-136710626180801) true).map Grid.toRows)
private def box19941_13_gram89_right : Option (Grid 12) := box19941_13_gram89_rightRows.map Grid.ofRows
private theorem box19941_13_gram89_right_eq : splitChild? row19941Orientation.signs box19941_13_gram89_run0 0 0 3 11 (-136710626180801) true = box19941_13_gram89_right := by decide +kernel

private def box19941_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram89_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731))).map Grid.toRows)
private def box19941_13_gram90_run0 : Option (Grid 12) := box19941_13_gram90_run0Rows.map Grid.ofRows
private theorem box19941_13_gram90_run0_eq : (box19941_13_gram89_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731)) = box19941_13_gram90_run0 := by decide +kernel

private theorem box19941_13_gram90_run : box19941_13_gram89_left.bind (run row19941Orientation.signs 6 0xa7b1b7a1b74174ba71bab731) = box19941_13_gram90_run0 :=
  box19941_13_gram90_run0_eq

def box19941_13_gram90 : Tree 12 := .close 6 0xa7b1b7a1b74174ba71bab731
private theorem box19941_13_gram90_checked : box19941_13_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram90_run (by decide +kernel)

private theorem box19941_13_gram91_run : box19941_13_gram89_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram89_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram89_right

private def box19941_13_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram89_right 0 0 4 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram91_left : Option (Grid 12) := box19941_13_gram91_leftRows.map Grid.ofRows
private theorem box19941_13_gram91_left_eq : splitChild? row19941Orientation.signs box19941_13_gram89_right 0 0 4 11 (90268420643304) false = box19941_13_gram91_left := by decide +kernel

private def box19941_13_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram89_right 0 0 4 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram91_right : Option (Grid 12) := box19941_13_gram91_rightRows.map Grid.ofRows
private theorem box19941_13_gram91_right_eq : splitChild? row19941Orientation.signs box19941_13_gram89_right 0 0 4 11 (90268420643304) true = box19941_13_gram91_right := by decide +kernel

private def box19941_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram91_left.bind (run row19941Orientation.signs 6 0xb07343b7a5b174b1b7a1a1b4))).map Grid.toRows)
private def box19941_13_gram92_run0 : Option (Grid 12) := box19941_13_gram92_run0Rows.map Grid.ofRows
private theorem box19941_13_gram92_run0_eq : (box19941_13_gram91_left.bind (run row19941Orientation.signs 6 0xb07343b7a5b174b1b7a1a1b4)) = box19941_13_gram92_run0 := by decide +kernel

private theorem box19941_13_gram92_run : box19941_13_gram91_left.bind (run row19941Orientation.signs 6 0xb07343b7a5b174b1b7a1a1b4) = box19941_13_gram92_run0 :=
  box19941_13_gram92_run0_eq

private def box19941_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram92_run0 0 0 3 11 (-125100074796427) false).map Grid.toRows)
private def box19941_13_gram92_left : Option (Grid 12) := box19941_13_gram92_leftRows.map Grid.ofRows
private theorem box19941_13_gram92_left_eq : splitChild? row19941Orientation.signs box19941_13_gram92_run0 0 0 3 11 (-125100074796427) false = box19941_13_gram92_left := by decide +kernel

private def box19941_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram92_run0 0 0 3 11 (-125100074796427) true).map Grid.toRows)
private def box19941_13_gram92_right : Option (Grid 12) := box19941_13_gram92_rightRows.map Grid.ofRows
private theorem box19941_13_gram92_right_eq : splitChild? row19941Orientation.signs box19941_13_gram92_run0 0 0 3 11 (-125100074796427) true = box19941_13_gram92_right := by decide +kernel

private def box19941_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram92_left.bind (run row19941Orientation.signs 32 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b17360526532a5b174b143b160b140b1b7a1b6715071b731b03175ba74ba85b7a1b7b67563756175a1b487b371b3b173b07361526532a5b1b7a1b731703175baa1b76375a1b471b3b1736532a5b1b7a1b731a1b76375a1b471b3b1736532b7a1b671b73175baa1b76375a1b471b3b1736532b7a1a571657175baa1b771b370b1b731))).map Grid.toRows)
private def box19941_13_gram93_run0 : Option (Grid 12) := box19941_13_gram93_run0Rows.map Grid.ofRows
private theorem box19941_13_gram93_run0_eq : (box19941_13_gram92_left.bind (run row19941Orientation.signs 32 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b17360526532a5b174b143b160b140b1b7a1b6715071b731b03175ba74ba85b7a1b7b67563756175a1b487b371b3b173b07361526532a5b1b7a1b731703175baa1b76375a1b471b3b1736532a5b1b7a1b731a1b76375a1b471b3b1736532b7a1b671b73175baa1b76375a1b471b3b1736532b7a1a571657175baa1b771b370b1b731)) = box19941_13_gram93_run0 := by decide +kernel

private def box19941_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram93_run0.bind (run row19941Orientation.signs 32 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b17360526532a5b174b143b160b140b1b7a1b6715071b731b03175ba74ba85b7a1b7b67563756175a1b487b371b3b173b07361526532a5b1b7a1b731703175baa1b7))).map Grid.toRows)
private def box19941_13_gram93_run32 : Option (Grid 12) := box19941_13_gram93_run32Rows.map Grid.ofRows
private theorem box19941_13_gram93_run32_eq : (box19941_13_gram93_run0.bind (run row19941Orientation.signs 32 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b17360526532a5b174b143b160b140b1b7a1b6715071b731b03175ba74ba85b7a1b7b67563756175a1b487b371b3b173b07361526532a5b1b7a1b731703175baa1b7)) = box19941_13_gram93_run32 := by decide +kernel

private def box19941_13_gram93_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram93_run32.bind (run row19941Orientation.signs 32 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b173))).map Grid.toRows)
private def box19941_13_gram93_run64 : Option (Grid 12) := box19941_13_gram93_run64Rows.map Grid.ofRows
private theorem box19941_13_gram93_run64_eq : (box19941_13_gram93_run32.bind (run row19941Orientation.signs 32 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b173)) = box19941_13_gram93_run64 := by decide +kernel

private def box19941_13_gram93_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram93_run64.bind (run row19941Orientation.signs 32 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496))).map Grid.toRows)
private def box19941_13_gram93_run96 : Option (Grid 12) := box19941_13_gram93_run96Rows.map Grid.ofRows
private theorem box19941_13_gram93_run96_eq : (box19941_13_gram93_run64.bind (run row19941Orientation.signs 32 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496)) = box19941_13_gram93_run96 := by decide +kernel

private def box19941_13_gram93_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram93_run96.bind (run row19941Orientation.signs 1 0x6432))).map Grid.toRows)
private def box19941_13_gram93_run128 : Option (Grid 12) := box19941_13_gram93_run128Rows.map Grid.ofRows
private theorem box19941_13_gram93_run128_eq : (box19941_13_gram93_run96.bind (run row19941Orientation.signs 1 0x6432)) = box19941_13_gram93_run128 := by decide +kernel

private theorem box19941_13_gram93_run : box19941_13_gram92_left.bind (run row19941Orientation.signs 129 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b17360526532a5b174b143b160b140b1b7a1b6715071b731b03175ba74ba85b7a1b7b67563756175a1b487b371b3b173b07361526532a5b1b7a1b731703175baa1b76375a1b471b3b1736532a5b1b7a1b731a1b76375a1b471b3b1736532b7a1b671b73175baa1b76375a1b471b3b1736532b7a1a571657175baa1b771b370b1b731) = box19941_13_gram93_run128 :=
  run_from_eq row19941Orientation.signs 32 97 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b17360526532a5b174b143b160b140b1b7a1b6715071b731b03175ba74ba85b7a1b7b67563756175a1b487b371b3b173b07361526532a5b1b7a1b731703175baa1b76375a1b471b3b1736532a5b1b7a1b731a1b76375a1b471b3b1736532b7a1b671b73175baa1b76375a1b471b3b1736532b7a1a571657175baa1b771b370b1b731 box19941_13_gram93_run0_eq (run_from_eq row19941Orientation.signs 32 65 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b17360526532a5b174b143b160b140b1b7a1b6715071b731b03175ba74ba85b7a1b7b67563756175a1b487b371b3b173b07361526532a5b1b7a1b731703175baa1b7 box19941_13_gram93_run32_eq (run_from_eq row19941Orientation.signs 32 33 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b173 box19941_13_gram93_run64_eq (run_from_eq row19941Orientation.signs 32 1 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496 box19941_13_gram93_run96_eq (box19941_13_gram93_run128_eq))))

def box19941_13_gram93 : Tree 12 := .close 129 0x643242b143606340b24032402130649884b7849642768675869487b360526532643274b143b172b142b1b7a15071b731b240324075ba74ba649885b784b7a1b78496427686756375a1b4869487b371b3b17360436532a5b174b172b142b140b1b7a1b731b0316430b21075ba74ba649885b784b7a1b786756375a1b487b371b3b17360526532a5b174b143b160b140b1b7a1b6715071b731b03175ba74ba85b7a1b7b67563756175a1b487b371b3b173b07361526532a5b1b7a1b731703175baa1b76375a1b471b3b1736532a5b1b7a1b731a1b76375a1b471b3b1736532b7a1b671b73175baa1b76375a1b471b3b1736532b7a1a571657175baa1b771b370b1b731
private theorem box19941_13_gram93_checked : box19941_13_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram93_run (by decide +kernel)

private def box19941_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram92_right.bind (run row19941Orientation.signs 9 0xb253b210b073b0527031b21071b370b1b031))).map Grid.toRows)
private def box19941_13_gram94_run0 : Option (Grid 12) := box19941_13_gram94_run0Rows.map Grid.ofRows
private theorem box19941_13_gram94_run0_eq : (box19941_13_gram92_right.bind (run row19941Orientation.signs 9 0xb253b210b073b0527031b21071b370b1b031)) = box19941_13_gram94_run0 := by decide +kernel

private theorem box19941_13_gram94_run : box19941_13_gram92_right.bind (run row19941Orientation.signs 9 0xb253b210b073b0527031b21071b370b1b031) = box19941_13_gram94_run0 :=
  box19941_13_gram94_run0_eq

private def box19941_13_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram94_run0 0 0 1 11 (32215663721435) false).map Grid.toRows)
private def box19941_13_gram94_left : Option (Grid 12) := box19941_13_gram94_leftRows.map Grid.ofRows
private theorem box19941_13_gram94_left_eq : splitChild? row19941Orientation.signs box19941_13_gram94_run0 0 0 1 11 (32215663721435) false = box19941_13_gram94_left := by decide +kernel

private def box19941_13_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram94_run0 0 0 1 11 (32215663721435) true).map Grid.toRows)
private def box19941_13_gram94_right : Option (Grid 12) := box19941_13_gram94_rightRows.map Grid.ofRows
private theorem box19941_13_gram94_right_eq : splitChild? row19941Orientation.signs box19941_13_gram94_run0 0 0 1 11 (32215663721435) true = box19941_13_gram94_right := by decide +kernel

private def box19941_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram94_left.bind (run row19941Orientation.signs 11 0x52b3b25353623210215353626532321021b0b052b031))).map Grid.toRows)
private def box19941_13_gram95_run0 : Option (Grid 12) := box19941_13_gram95_run0Rows.map Grid.ofRows
private theorem box19941_13_gram95_run0_eq : (box19941_13_gram94_left.bind (run row19941Orientation.signs 11 0x52b3b25353623210215353626532321021b0b052b031)) = box19941_13_gram95_run0 := by decide +kernel

private theorem box19941_13_gram95_run : box19941_13_gram94_left.bind (run row19941Orientation.signs 11 0x52b3b25353623210215353626532321021b0b052b031) = box19941_13_gram95_run0 :=
  box19941_13_gram95_run0_eq

def box19941_13_gram95 : Tree 12 := .close 11 0x52b3b25353623210215353626532321021b0b052b031
private theorem box19941_13_gram95_checked : box19941_13_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram94_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram95_run (by decide +kernel)

private def box19941_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram94_right.bind (run row19941Orientation.signs 7 0x10b550b4b07354b140b1b051b731))).map Grid.toRows)
private def box19941_13_gram96_run0 : Option (Grid 12) := box19941_13_gram96_run0Rows.map Grid.ofRows
private theorem box19941_13_gram96_run0_eq : (box19941_13_gram94_right.bind (run row19941Orientation.signs 7 0x10b550b4b07354b140b1b051b731)) = box19941_13_gram96_run0 := by decide +kernel

private theorem box19941_13_gram96_run : box19941_13_gram94_right.bind (run row19941Orientation.signs 7 0x10b550b4b07354b140b1b051b731) = box19941_13_gram96_run0 :=
  box19941_13_gram96_run0_eq

def box19941_13_gram96 : Tree 12 := .close 7 0x10b550b4b07354b140b1b051b731
private theorem box19941_13_gram96_checked : box19941_13_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram94_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram96_run (by decide +kernel)

def box19941_13_gram94 : Tree 12 := .split 9 0xb253b210b073b0527031b21071b370b1b031 1 11 (32215663721435) box19941_13_gram95 box19941_13_gram96
private theorem box19941_13_gram94_checked : box19941_13_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram94_run box19941_13_gram94_left_eq box19941_13_gram94_right_eq box19941_13_gram95_checked box19941_13_gram96_checked

def box19941_13_gram92 : Tree 12 := .split 6 0xb07343b7a5b174b1b7a1a1b4 3 11 (-125100074796427) box19941_13_gram93 box19941_13_gram94
private theorem box19941_13_gram92_checked : box19941_13_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram91_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram92_run box19941_13_gram92_left_eq box19941_13_gram92_right_eq box19941_13_gram93_checked box19941_13_gram94_checked

private def box19941_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram91_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b0526532b2106375b073b0526532b7a16571703143b775b470b475b371b3b07374b1b7a174baa1b454b1))).map Grid.toRows)
private def box19941_13_gram97_run0 : Option (Grid 12) := box19941_13_gram97_run0Rows.map Grid.ofRows
private theorem box19941_13_gram97_run0_eq : (box19941_13_gram91_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b0526532b2106375b073b0526532b7a16571703143b775b470b475b371b3b07374b1b7a174baa1b454b1)) = box19941_13_gram97_run0 := by decide +kernel

private theorem box19941_13_gram97_run : box19941_13_gram91_right.bind (run row19941Orientation.signs 32 0x6375b0526532b2106375b073b052653270b1b2106375b0526532b2106375b073b0526532b7a16571703143b775b470b475b371b3b07374b1b7a174baa1b454b1) = box19941_13_gram97_run0 :=
  box19941_13_gram97_run0_eq

private def box19941_13_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram97_run0 0 0 3 11 (-125100074796427) false).map Grid.toRows)
private def box19941_13_gram97_left : Option (Grid 12) := box19941_13_gram97_leftRows.map Grid.ofRows
private theorem box19941_13_gram97_left_eq : splitChild? row19941Orientation.signs box19941_13_gram97_run0 0 0 3 11 (-125100074796427) false = box19941_13_gram97_left := by decide +kernel

private def box19941_13_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram97_run0 0 0 3 11 (-125100074796427) true).map Grid.toRows)
private def box19941_13_gram97_right : Option (Grid 12) := box19941_13_gram97_rightRows.map Grid.ofRows
private theorem box19941_13_gram97_right_eq : splitChild? row19941Orientation.signs box19941_13_gram97_run0 0 0 3 11 (-125100074796427) true = box19941_13_gram97_right := by decide +kernel

private def box19941_13_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram97_left.bind (run row19941Orientation.signs 5 0xa74174baa1b771b3b731))).map Grid.toRows)
private def box19941_13_gram98_run0 : Option (Grid 12) := box19941_13_gram98_run0Rows.map Grid.ofRows
private theorem box19941_13_gram98_run0_eq : (box19941_13_gram97_left.bind (run row19941Orientation.signs 5 0xa74174baa1b771b3b731)) = box19941_13_gram98_run0 := by decide +kernel

private theorem box19941_13_gram98_run : box19941_13_gram97_left.bind (run row19941Orientation.signs 5 0xa74174baa1b771b3b731) = box19941_13_gram98_run0 :=
  box19941_13_gram98_run0_eq

def box19941_13_gram98 : Tree 12 := .close 5 0xa74174baa1b771b3b731
private theorem box19941_13_gram98_checked : box19941_13_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram97_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram98_run (by decide +kernel)

private def box19941_13_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram97_right.bind (run row19941Orientation.signs 32 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052653274b170b121b06430321064988675637575b4869487b3b073b253215350b2b0526052653270b140b1b7a1502121b06430321085b7637571b3b073b2532153b05260526532603270b1b7a1504121b03210637575b487b371b3b073b253b052653274b140b1b7a1703121b0b210637575b484b354b371b3b073653243b170b1))).map Grid.toRows)
private def box19941_13_gram99_run0 : Option (Grid 12) := box19941_13_gram99_run0Rows.map Grid.ofRows
private theorem box19941_13_gram99_run0_eq : (box19941_13_gram97_right.bind (run row19941Orientation.signs 32 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052653274b170b121b06430321064988675637575b4869487b3b073b253215350b2b0526052653270b140b1b7a1502121b06430321085b7637571b3b073b2532153b05260526532603270b1b7a1504121b03210637575b487b371b3b073b253b052653274b140b1b7a1703121b0b210637575b484b354b371b3b073653243b170b1)) = box19941_13_gram99_run0 := by decide +kernel

private def box19941_13_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram99_run0.bind (run row19941Orientation.signs 32 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052653274b170b121b06430321064988675637575b4869487b3b073b253215350b2b0526052653270b140b1b7a1502121b06430321085b7637571b3b073b2532153))).map Grid.toRows)
private def box19941_13_gram99_run32 : Option (Grid 12) := box19941_13_gram99_run32Rows.map Grid.ofRows
private theorem box19941_13_gram99_run32_eq : (box19941_13_gram99_run0.bind (run row19941Orientation.signs 32 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052653274b170b121b06430321064988675637575b4869487b3b073b253215350b2b0526052653270b140b1b7a1502121b06430321085b7637571b3b073b2532153)) = box19941_13_gram99_run32 := by decide +kernel

private def box19941_13_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram99_run32.bind (run row19941Orientation.signs 32 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052))).map Grid.toRows)
private def box19941_13_gram99_run64 : Option (Grid 12) := box19941_13_gram99_run64Rows.map Grid.ofRows
private theorem box19941_13_gram99_run64_eq : (box19941_13_gram99_run32.bind (run row19941Orientation.signs 32 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052)) = box19941_13_gram99_run64 := by decide +kernel

private def box19941_13_gram99_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram99_run64.bind (run row19941Orientation.signs 32 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675))).map Grid.toRows)
private def box19941_13_gram99_run96 : Option (Grid 12) := box19941_13_gram99_run96Rows.map Grid.ofRows
private theorem box19941_13_gram99_run96_eq : (box19941_13_gram99_run64.bind (run row19941Orientation.signs 32 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675)) = box19941_13_gram99_run96 := by decide +kernel

private def box19941_13_gram99_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram99_run96.bind (run row19941Orientation.signs 8 0x643043b8649884966385867575b48694))).map Grid.toRows)
private def box19941_13_gram99_run128 : Option (Grid 12) := box19941_13_gram99_run128Rows.map Grid.ofRows
private theorem box19941_13_gram99_run128_eq : (box19941_13_gram99_run96.bind (run row19941Orientation.signs 8 0x643043b8649884966385867575b48694)) = box19941_13_gram99_run128 := by decide +kernel

private theorem box19941_13_gram99_run : box19941_13_gram97_right.bind (run row19941Orientation.signs 136 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052653274b170b121b06430321064988675637575b4869487b3b073b253215350b2b0526052653270b140b1b7a1502121b06430321085b7637571b3b073b2532153b05260526532603270b1b7a1504121b03210637575b487b371b3b073b253b052653274b140b1b7a1703121b0b210637575b484b354b371b3b073653243b170b1) = box19941_13_gram99_run128 :=
  run_from_eq row19941Orientation.signs 32 104 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052653274b170b121b06430321064988675637575b4869487b3b073b253215350b2b0526052653270b140b1b7a1502121b06430321085b7637571b3b073b2532153b05260526532603270b1b7a1504121b03210637575b487b371b3b073b253b052653274b140b1b7a1703121b0b210637575b484b354b371b3b073653243b170b1 box19941_13_gram99_run0_eq (run_from_eq row19941Orientation.signs 32 72 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052653274b170b121b06430321064988675637575b4869487b3b073b253215350b2b0526052653270b140b1b7a1502121b06430321085b7637571b3b073b2532153 box19941_13_gram99_run32_eq (run_from_eq row19941Orientation.signs 32 40 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052 box19941_13_gram99_run64_eq (run_from_eq row19941Orientation.signs 32 8 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675 box19941_13_gram99_run96_eq (box19941_13_gram99_run128_eq))))

def box19941_13_gram99 : Tree 12 := .close 136 0x643043b8649884966385867575b4869484b354b3b45353626052653240517531503164303210649885b784968675637575b4869454b3215350b2536260526532753121b064303210649885b784968675637575b4869454b3b073b253215350b25362b0526052653270b140b1753121b064303210649885b78675637575b4869454b3b073b253215350b25362b0526052653274b170b121b06430321064988675637575b4869487b3b073b253215350b2b0526052653270b140b1b7a1502121b06430321085b7637571b3b073b2532153b05260526532603270b1b7a1504121b03210637575b487b371b3b073b253b052653274b140b1b7a1703121b0b210637575b484b354b371b3b073653243b170b1
private theorem box19941_13_gram99_checked : box19941_13_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram97_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram99_run (by decide +kernel)

def box19941_13_gram97 : Tree 12 := .split 32 0x6375b0526532b2106375b073b052653270b1b2106375b0526532b2106375b073b0526532b7a16571703143b775b470b475b371b3b07374b1b7a174baa1b454b1 3 11 (-125100074796427) box19941_13_gram98 box19941_13_gram99
private theorem box19941_13_gram97_checked : box19941_13_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram91_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram97_run box19941_13_gram97_left_eq box19941_13_gram97_right_eq box19941_13_gram98_checked box19941_13_gram99_checked

def box19941_13_gram91 : Tree 12 := .split 0 0x0 4 11 (90268420643304) box19941_13_gram92 box19941_13_gram97
private theorem box19941_13_gram91_checked : box19941_13_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram89_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram91_run box19941_13_gram91_left_eq box19941_13_gram91_right_eq box19941_13_gram92_checked box19941_13_gram97_checked

def box19941_13_gram89 : Tree 12 := .split 4 0xa1b4b652b251b731 3 11 (-136710626180801) box19941_13_gram90 box19941_13_gram91
private theorem box19941_13_gram89_checked : box19941_13_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_13_gram89_run box19941_13_gram89_left_eq box19941_13_gram89_right_eq box19941_13_gram90_checked box19941_13_gram91_checked

private def box19941_13_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram88_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731))).map Grid.toRows)
private def box19941_13_gram100_run0 : Option (Grid 12) := box19941_13_gram100_run0Rows.map Grid.ofRows
private theorem box19941_13_gram100_run0_eq : (box19941_13_gram88_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731)) = box19941_13_gram100_run0 := by decide +kernel

private theorem box19941_13_gram100_run : box19941_13_gram88_right.bind (run row19941Orientation.signs 3 0x74baa1b4b731) = box19941_13_gram100_run0 :=
  box19941_13_gram100_run0_eq

private def box19941_13_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram100_run0 0 0 3 11 (-136710626180801) false).map Grid.toRows)
private def box19941_13_gram100_left : Option (Grid 12) := box19941_13_gram100_leftRows.map Grid.ofRows
private theorem box19941_13_gram100_left_eq : splitChild? row19941Orientation.signs box19941_13_gram100_run0 0 0 3 11 (-136710626180801) false = box19941_13_gram100_left := by decide +kernel

private def box19941_13_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram100_run0 0 0 3 11 (-136710626180801) true).map Grid.toRows)
private def box19941_13_gram100_right : Option (Grid 12) := box19941_13_gram100_rightRows.map Grid.ofRows
private theorem box19941_13_gram100_right_eq : splitChild? row19941Orientation.signs box19941_13_gram100_run0 0 0 3 11 (-136710626180801) true = box19941_13_gram100_right := by decide +kernel

private def box19941_13_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram100_left.bind (run row19941Orientation.signs 10 0xb1a4a17474b1b471b74174ba71bab7a474b1b731))).map Grid.toRows)
private def box19941_13_gram101_run0 : Option (Grid 12) := box19941_13_gram101_run0Rows.map Grid.ofRows
private theorem box19941_13_gram101_run0_eq : (box19941_13_gram100_left.bind (run row19941Orientation.signs 10 0xb1a4a17474b1b471b74174ba71bab7a474b1b731)) = box19941_13_gram101_run0 := by decide +kernel

private theorem box19941_13_gram101_run : box19941_13_gram100_left.bind (run row19941Orientation.signs 10 0xb1a4a17474b1b471b74174ba71bab7a474b1b731) = box19941_13_gram101_run0 :=
  box19941_13_gram101_run0_eq

def box19941_13_gram101 : Tree 12 := .close 10 0xb1a4a17474b1b471b74174ba71bab7a474b1b731
private theorem box19941_13_gram101_checked : box19941_13_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram100_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram101_run (by decide +kernel)

private theorem box19941_13_gram102_run : box19941_13_gram100_right.bind (run row19941Orientation.signs 0 0x0) = box19941_13_gram100_right :=
  run_from_zero row19941Orientation.signs 0 box19941_13_gram100_right

private def box19941_13_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram100_right 0 0 4 11 (90268420643304) false).map Grid.toRows)
private def box19941_13_gram102_left : Option (Grid 12) := box19941_13_gram102_leftRows.map Grid.ofRows
private theorem box19941_13_gram102_left_eq : splitChild? row19941Orientation.signs box19941_13_gram100_right 0 0 4 11 (90268420643304) false = box19941_13_gram102_left := by decide +kernel

private def box19941_13_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_13_gram100_right 0 0 4 11 (90268420643304) true).map Grid.toRows)
private def box19941_13_gram102_right : Option (Grid 12) := box19941_13_gram102_rightRows.map Grid.ofRows
private theorem box19941_13_gram102_right_eq : splitChild? row19941Orientation.signs box19941_13_gram100_right 0 0 4 11 (90268420643304) true = box19941_13_gram102_right := by decide +kernel

private def box19941_13_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram102_left.bind (run row19941Orientation.signs 10 0x71b575b471b475a474b1b7a1a1b4b7a474b154b1))).map Grid.toRows)
private def box19941_13_gram103_run0 : Option (Grid 12) := box19941_13_gram103_run0Rows.map Grid.ofRows
private theorem box19941_13_gram103_run0_eq : (box19941_13_gram102_left.bind (run row19941Orientation.signs 10 0x71b575b471b475a474b1b7a1a1b4b7a474b154b1)) = box19941_13_gram103_run0 := by decide +kernel

private theorem box19941_13_gram103_run : box19941_13_gram102_left.bind (run row19941Orientation.signs 10 0x71b575b471b475a474b1b7a1a1b4b7a474b154b1) = box19941_13_gram103_run0 :=
  box19941_13_gram103_run0_eq

def box19941_13_gram103 : Tree 12 := .close 10 0x71b575b471b475a474b1b7a1a1b4b7a474b154b1
private theorem box19941_13_gram103_checked : box19941_13_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram102_left = true :=
  Tree.checkToFrom_close_eq box19941_13_gram103_run (by decide +kernel)

private def box19941_13_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_13_gram102_right.bind (run row19941Orientation.signs 8 0xb741b73174ba71bab1a7a1b4b7a474b1))).map Grid.toRows)
private def box19941_13_gram104_run0 : Option (Grid 12) := box19941_13_gram104_run0Rows.map Grid.ofRows
private theorem box19941_13_gram104_run0_eq : (box19941_13_gram102_right.bind (run row19941Orientation.signs 8 0xb741b73174ba71bab1a7a1b4b7a474b1)) = box19941_13_gram104_run0 := by decide +kernel

private theorem box19941_13_gram104_run : box19941_13_gram102_right.bind (run row19941Orientation.signs 8 0xb741b73174ba71bab1a7a1b4b7a474b1) = box19941_13_gram104_run0 :=
  box19941_13_gram104_run0_eq

def box19941_13_gram104 : Tree 12 := .close 8 0xb741b73174ba71bab1a7a1b4b7a474b1
private theorem box19941_13_gram104_checked : box19941_13_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_13_gram104_run (by decide +kernel)

def box19941_13_gram102 : Tree 12 := .split 0 0x0 4 11 (90268420643304) box19941_13_gram103 box19941_13_gram104
private theorem box19941_13_gram102_checked : box19941_13_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram100_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram102_run box19941_13_gram102_left_eq box19941_13_gram102_right_eq box19941_13_gram103_checked box19941_13_gram104_checked

def box19941_13_gram100 : Tree 12 := .split 3 0x74baa1b4b731 3 11 (-136710626180801) box19941_13_gram101 box19941_13_gram102
private theorem box19941_13_gram100_checked : box19941_13_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram100_run box19941_13_gram100_left_eq box19941_13_gram100_right_eq box19941_13_gram101_checked box19941_13_gram102_checked

def box19941_13_gram88 : Tree 12 := .split 0 0x0 1 11 (43826215105809) box19941_13_gram89 box19941_13_gram100
theorem box19941_13_gram88_checked : box19941_13_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box19941_13_gram88_run box19941_13_gram88_left_eq box19941_13_gram88_right_eq box19941_13_gram89_checked box19941_13_gram100_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
