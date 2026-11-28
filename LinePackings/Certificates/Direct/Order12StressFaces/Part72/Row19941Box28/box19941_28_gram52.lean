module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box28.Bounds

/-! # Gram checks for row 19941 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_28_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram36_right.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731))).map Grid.toRows)
private def box19941_28_gram52_run0 : Option (Grid 12) := box19941_28_gram52_run0Rows.map Grid.ofRows
private theorem box19941_28_gram52_run0_eq : (box19941_28_gram36_right.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731)) = box19941_28_gram52_run0 := by decide +kernel

private theorem box19941_28_gram52_run : box19941_28_gram36_right.bind (run row19941Orientation.signs 7 0x4351b65254b1b671b251b051b731) = box19941_28_gram52_run0 :=
  box19941_28_gram52_run0_eq

private def box19941_28_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram52_run0 0 0 3 11 (-130234429369521) false).map Grid.toRows)
private def box19941_28_gram52_left : Option (Grid 12) := box19941_28_gram52_leftRows.map Grid.ofRows
private theorem box19941_28_gram52_left_eq : splitChild? row19941Orientation.signs box19941_28_gram52_run0 0 0 3 11 (-130234429369521) false = box19941_28_gram52_left := by decide +kernel

private def box19941_28_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram52_run0 0 0 3 11 (-130234429369521) true).map Grid.toRows)
private def box19941_28_gram52_right : Option (Grid 12) := box19941_28_gram52_rightRows.map Grid.ofRows
private theorem box19941_28_gram52_right_eq : splitChild? row19941Orientation.signs box19941_28_gram52_run0 0 0 3 11 (-130234429369521) true = box19941_28_gram52_right := by decide +kernel

private def box19941_28_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram52_left.bind (run row19941Orientation.signs 14 0xb671657181b061b040b1b031b073708193b863b887b381b3b671b731))).map Grid.toRows)
private def box19941_28_gram53_run0 : Option (Grid 12) := box19941_28_gram53_run0Rows.map Grid.ofRows
private theorem box19941_28_gram53_run0_eq : (box19941_28_gram52_left.bind (run row19941Orientation.signs 14 0xb671657181b061b040b1b031b073708193b863b887b381b3b671b731)) = box19941_28_gram53_run0 := by decide +kernel

private theorem box19941_28_gram53_run : box19941_28_gram52_left.bind (run row19941Orientation.signs 14 0xb671657181b061b040b1b031b073708193b863b887b381b3b671b731) = box19941_28_gram53_run0 :=
  box19941_28_gram53_run0_eq

private def box19941_28_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram53_run0 0 0 4 11 (62597051295646) false).map Grid.toRows)
private def box19941_28_gram53_left : Option (Grid 12) := box19941_28_gram53_leftRows.map Grid.ofRows
private theorem box19941_28_gram53_left_eq : splitChild? row19941Orientation.signs box19941_28_gram53_run0 0 0 4 11 (62597051295646) false = box19941_28_gram53_left := by decide +kernel

private def box19941_28_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_28_gram53_run0 0 0 4 11 (62597051295646) true).map Grid.toRows)
private def box19941_28_gram53_right : Option (Grid 12) := box19941_28_gram53_rightRows.map Grid.ofRows
private theorem box19941_28_gram53_right_eq : splitChild? row19941Orientation.signs box19941_28_gram53_run0 0 0 4 11 (62597051295646) true = box19941_28_gram53_right := by decide +kernel

private def box19941_28_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram53_left.bind (run row19941Orientation.signs 32 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b5215392439062b94093b8b2659243906260b1b67161b0b94093b892439062b940321042b5b26561b4215392439062b6526052653260b1b6716351b25161b02130321042b561b42153924360526532b6716351b251904164b061b02130321091842153605250b1b671534184b071ba42b5a1b450b484b3653254b143b140b143b061b0))).map Grid.toRows)
private def box19941_28_gram54_run0 : Option (Grid 12) := box19941_28_gram54_run0Rows.map Grid.ofRows
private theorem box19941_28_gram54_run0_eq : (box19941_28_gram53_left.bind (run row19941Orientation.signs 32 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b5215392439062b94093b8b2659243906260b1b67161b0b94093b892439062b940321042b5b26561b4215392439062b6526052653260b1b6716351b25161b02130321042b561b42153924360526532b6716351b251904164b061b02130321091842153605250b1b671534184b071ba42b5a1b450b484b3653254b143b140b143b061b0)) = box19941_28_gram54_run0 := by decide +kernel

private def box19941_28_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram54_run0.bind (run row19941Orientation.signs 32 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b5215392439062b94093b8b2659243906260b1b67161b0b94093b892439062b940321042b5b26561b4215392439062b6526052653260b1b6716351b25161b021303210))).map Grid.toRows)
private def box19941_28_gram54_run32 : Option (Grid 12) := box19941_28_gram54_run32Rows.map Grid.ofRows
private theorem box19941_28_gram54_run32_eq : (box19941_28_gram54_run0.bind (run row19941Orientation.signs 32 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b5215392439062b94093b8b2659243906260b1b67161b0b94093b892439062b940321042b5b26561b4215392439062b6526052653260b1b6716351b25161b021303210)) = box19941_28_gram54_run32 := by decide +kernel

private def box19941_28_gram54_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram54_run32.bind (run row19941Orientation.signs 21 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b52153))).map Grid.toRows)
private def box19941_28_gram54_run64 : Option (Grid 12) := box19941_28_gram54_run64Rows.map Grid.ofRows
private theorem box19941_28_gram54_run64_eq : (box19941_28_gram54_run32.bind (run row19941Orientation.signs 21 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b52153)) = box19941_28_gram54_run64 := by decide +kernel

private theorem box19941_28_gram54_run : box19941_28_gram53_left.bind (run row19941Orientation.signs 85 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b5215392439062b94093b8b2659243906260b1b67161b0b94093b892439062b940321042b5b26561b4215392439062b6526052653260b1b6716351b25161b02130321042b561b42153924360526532b6716351b251904164b061b02130321091842153605250b1b671534184b071ba42b5a1b450b484b3653254b143b140b143b061b0) = box19941_28_gram54_run64 :=
  run_from_eq row19941Orientation.signs 32 53 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b5215392439062b94093b8b2659243906260b1b67161b0b94093b892439062b940321042b5b26561b4215392439062b6526052653260b1b6716351b25161b02130321042b561b42153924360526532b6716351b251904164b061b02130321091842153605250b1b671534184b071ba42b5a1b450b484b3653254b143b140b143b061b0 box19941_28_gram54_run0_eq (run_from_eq row19941Orientation.signs 32 21 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b5215392439062b94093b8b2659243906260b1b67161b0b94093b892439062b940321042b5b26561b4215392439062b6526052653260b1b6716351b25161b021303210 box19941_28_gram54_run32_eq (box19941_28_gram54_run64_eq))

def box19941_28_gram54 : Tree 12 := .close 85 0xb094b084b983804390628490934093b890b8908392439062b940321093b892439062b94093b842b5215392439062b94093b8b2659243906260b1b67161b0b94093b892439062b940321042b5b26561b4215392439062b6526052653260b1b6716351b25161b02130321042b561b42153924360526532b6716351b251904164b061b02130321091842153605250b1b671534184b071ba42b5a1b450b484b3653254b143b140b143b061b0
private theorem box19941_28_gram54_checked : box19941_28_gram54.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram53_left = true :=
  Tree.checkToFrom_close_eq box19941_28_gram54_run (by decide +kernel)

private def box19941_28_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram53_right.bind (run row19941Orientation.signs 9 0xa47174baa17474b1b7a1b73174ba71baa1b4))).map Grid.toRows)
private def box19941_28_gram55_run0 : Option (Grid 12) := box19941_28_gram55_run0Rows.map Grid.ofRows
private theorem box19941_28_gram55_run0_eq : (box19941_28_gram53_right.bind (run row19941Orientation.signs 9 0xa47174baa17474b1b7a1b73174ba71baa1b4)) = box19941_28_gram55_run0 := by decide +kernel

private theorem box19941_28_gram55_run : box19941_28_gram53_right.bind (run row19941Orientation.signs 9 0xa47174baa17474b1b7a1b73174ba71baa1b4) = box19941_28_gram55_run0 :=
  box19941_28_gram55_run0_eq

def box19941_28_gram55 : Tree 12 := .close 9 0xa47174baa17474b1b7a1b73174ba71baa1b4
private theorem box19941_28_gram55_checked : box19941_28_gram55.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram53_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram55_run (by decide +kernel)

def box19941_28_gram53 : Tree 12 := .split 14 0xb671657181b061b040b1b031b073708193b863b887b381b3b671b731 4 11 (62597051295646) box19941_28_gram54 box19941_28_gram55
private theorem box19941_28_gram53_checked : box19941_28_gram53.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram52_left = true :=
  Tree.checkToFrom_split_eq box19941_28_gram53_run box19941_28_gram53_left_eq box19941_28_gram53_right_eq box19941_28_gram54_checked box19941_28_gram55_checked

private def box19941_28_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram52_right.bind (run row19941Orientation.signs 32 0xb480846086406498849686946052653263b186b064b061b0b680b6408694b6526052653260b16351b63164b061b0b2103210615321536052653260b16351b63161b02130321061532153b652605265326032b671635184b061b02130b2103210215360526532b67163515341803161b084b381b3605243b150b1b671657143b081b061b050b440b1b031))).map Grid.toRows)
private def box19941_28_gram56_run0 : Option (Grid 12) := box19941_28_gram56_run0Rows.map Grid.ofRows
private theorem box19941_28_gram56_run0_eq : (box19941_28_gram52_right.bind (run row19941Orientation.signs 32 0xb480846086406498849686946052653263b186b064b061b0b680b6408694b6526052653260b16351b63164b061b0b2103210615321536052653260b16351b63161b02130321061532153b652605265326032b671635184b061b02130b2103210215360526532b67163515341803161b084b381b3605243b150b1b671657143b081b061b050b440b1b031)) = box19941_28_gram56_run0 := by decide +kernel

private def box19941_28_gram56_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram56_run0.bind (run row19941Orientation.signs 32 0xb480846086406498849686946052653263b186b064b061b0b680b6408694b6526052653260b16351b63164b061b0b2103210615321536052653260b16351b63161b02130321061532153))).map Grid.toRows)
private def box19941_28_gram56_run32 : Option (Grid 12) := box19941_28_gram56_run32Rows.map Grid.ofRows
private theorem box19941_28_gram56_run32_eq : (box19941_28_gram56_run0.bind (run row19941Orientation.signs 32 0xb480846086406498849686946052653263b186b064b061b0b680b6408694b6526052653260b16351b63164b061b0b2103210615321536052653260b16351b63161b02130321061532153)) = box19941_28_gram56_run32 := by decide +kernel

private def box19941_28_gram56_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_28_gram56_run32.bind (run row19941Orientation.signs 5 0xb4808460864064988496))).map Grid.toRows)
private def box19941_28_gram56_run64 : Option (Grid 12) := box19941_28_gram56_run64Rows.map Grid.ofRows
private theorem box19941_28_gram56_run64_eq : (box19941_28_gram56_run32.bind (run row19941Orientation.signs 5 0xb4808460864064988496)) = box19941_28_gram56_run64 := by decide +kernel

private theorem box19941_28_gram56_run : box19941_28_gram52_right.bind (run row19941Orientation.signs 69 0xb480846086406498849686946052653263b186b064b061b0b680b6408694b6526052653260b16351b63164b061b0b2103210615321536052653260b16351b63161b02130321061532153b652605265326032b671635184b061b02130b2103210215360526532b67163515341803161b084b381b3605243b150b1b671657143b081b061b050b440b1b031) = box19941_28_gram56_run64 :=
  run_from_eq row19941Orientation.signs 32 37 0xb480846086406498849686946052653263b186b064b061b0b680b6408694b6526052653260b16351b63164b061b0b2103210615321536052653260b16351b63161b02130321061532153b652605265326032b671635184b061b02130b2103210215360526532b67163515341803161b084b381b3605243b150b1b671657143b081b061b050b440b1b031 box19941_28_gram56_run0_eq (run_from_eq row19941Orientation.signs 32 5 0xb480846086406498849686946052653263b186b064b061b0b680b6408694b6526052653260b16351b63164b061b0b2103210615321536052653260b16351b63161b02130321061532153 box19941_28_gram56_run32_eq (box19941_28_gram56_run64_eq))

def box19941_28_gram56 : Tree 12 := .close 69 0xb480846086406498849686946052653263b186b064b061b0b680b6408694b6526052653260b16351b63164b061b0b2103210615321536052653260b16351b63161b02130321061532153b652605265326032b671635184b061b02130b2103210215360526532b67163515341803161b084b381b3605243b150b1b671657143b081b061b050b440b1b031
private theorem box19941_28_gram56_checked : box19941_28_gram56.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram52_right = true :=
  Tree.checkToFrom_close_eq box19941_28_gram56_run (by decide +kernel)

def box19941_28_gram52 : Tree 12 := .split 7 0x4351b65254b1b671b251b051b731 3 11 (-130234429369521) box19941_28_gram53 box19941_28_gram56
theorem box19941_28_gram52_checked : box19941_28_gram52.checkToFrom row19941Orientation.signs (fun _ => false) box19941_28_gram36_right = true :=
  Tree.checkToFrom_split_eq box19941_28_gram52_run box19941_28_gram52_left_eq box19941_28_gram52_right_eq box19941_28_gram53_checked box19941_28_gram56_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
