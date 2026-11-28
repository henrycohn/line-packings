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
private theorem box19941_22_gram86_run : box19941_22_gram85_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram85_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram85_left

private def box19941_22_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram85_left 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram86_left : Option (Grid 12) := box19941_22_gram86_leftRows.map Grid.ofRows
private theorem box19941_22_gram86_left_eq : splitChild? row19941Orientation.signs box19941_22_gram85_left 0 0 1 11 (59722300216936) false = box19941_22_gram86_left := by decide +kernel

private def box19941_22_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram85_left 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram86_right : Option (Grid 12) := box19941_22_gram86_rightRows.map Grid.ofRows
private theorem box19941_22_gram86_right_eq : splitChild? row19941Orientation.signs box19941_22_gram85_left 0 0 1 11 (59722300216936) true = box19941_22_gram86_right := by decide +kernel

private def box19941_22_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram86_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731))).map Grid.toRows)
private def box19941_22_gram87_run0 : Option (Grid 12) := box19941_22_gram87_run0Rows.map Grid.ofRows
private theorem box19941_22_gram87_run0_eq : (box19941_22_gram86_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731)) = box19941_22_gram87_run0 := by decide +kernel

private theorem box19941_22_gram87_run : box19941_22_gram86_left.bind (run row19941Orientation.signs 5 0xb65254b1b251b051b731) = box19941_22_gram87_run0 :=
  box19941_22_gram87_run0_eq

private def box19941_22_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram87_run0 0 0 3 11 (-128174959840616) false).map Grid.toRows)
private def box19941_22_gram87_left : Option (Grid 12) := box19941_22_gram87_leftRows.map Grid.ofRows
private theorem box19941_22_gram87_left_eq : splitChild? row19941Orientation.signs box19941_22_gram87_run0 0 0 3 11 (-128174959840616) false = box19941_22_gram87_left := by decide +kernel

private def box19941_22_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram87_run0 0 0 3 11 (-128174959840616) true).map Grid.toRows)
private def box19941_22_gram87_right : Option (Grid 12) := box19941_22_gram87_rightRows.map Grid.ofRows
private theorem box19941_22_gram87_right_eq : splitChild? row19941Orientation.signs box19941_22_gram87_run0 0 0 3 11 (-128174959840616) true = box19941_22_gram87_right := by decide +kernel

private def box19941_22_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram87_left.bind (run row19941Orientation.signs 21 0x6052653250b140b16320b073605270b150b165716120b073605270b150b17183b073708187b381b3b731))).map Grid.toRows)
private def box19941_22_gram88_run0 : Option (Grid 12) := box19941_22_gram88_run0Rows.map Grid.ofRows
private theorem box19941_22_gram88_run0_eq : (box19941_22_gram87_left.bind (run row19941Orientation.signs 21 0x6052653250b140b16320b073605270b150b165716120b073605270b150b17183b073708187b381b3b731)) = box19941_22_gram88_run0 := by decide +kernel

private theorem box19941_22_gram88_run : box19941_22_gram87_left.bind (run row19941Orientation.signs 21 0x6052653250b140b16320b073605270b150b165716120b073605270b150b17183b073708187b381b3b731) = box19941_22_gram88_run0 :=
  box19941_22_gram88_run0_eq

private def box19941_22_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram88_run0 0 0 4 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram88_left : Option (Grid 12) := box19941_22_gram88_leftRows.map Grid.ofRows
private theorem box19941_22_gram88_left_eq : splitChild? row19941Orientation.signs box19941_22_gram88_run0 0 0 4 11 (36904747009044) false = box19941_22_gram88_left := by decide +kernel

private def box19941_22_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram88_run0 0 0 4 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram88_right : Option (Grid 12) := box19941_22_gram88_rightRows.map Grid.ofRows
private theorem box19941_22_gram88_right_eq : splitChild? row19941Orientation.signs box19941_22_gram88_run0 0 0 4 11 (36904747009044) true = box19941_22_gram88_right := by decide +kernel

private def box19941_22_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram88_left.bind (run row19941Orientation.signs 8 0x612061b460b4b671612060b464b1b671))).map Grid.toRows)
private def box19941_22_gram89_run0 : Option (Grid 12) := box19941_22_gram89_run0Rows.map Grid.ofRows
private theorem box19941_22_gram89_run0_eq : (box19941_22_gram88_left.bind (run row19941Orientation.signs 8 0x612061b460b4b671612060b464b1b671)) = box19941_22_gram89_run0 := by decide +kernel

private theorem box19941_22_gram89_run : box19941_22_gram88_left.bind (run row19941Orientation.signs 8 0x612061b460b4b671612060b464b1b671) = box19941_22_gram89_run0 :=
  box19941_22_gram89_run0_eq

private def box19941_22_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram89_run0 0 0 1 11 (54017911914963) false).map Grid.toRows)
private def box19941_22_gram89_left : Option (Grid 12) := box19941_22_gram89_leftRows.map Grid.ofRows
private theorem box19941_22_gram89_left_eq : splitChild? row19941Orientation.signs box19941_22_gram89_run0 0 0 1 11 (54017911914963) false = box19941_22_gram89_left := by decide +kernel

private def box19941_22_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram89_run0 0 0 1 11 (54017911914963) true).map Grid.toRows)
private def box19941_22_gram89_right : Option (Grid 12) := box19941_22_gram89_rightRows.map Grid.ofRows
private theorem box19941_22_gram89_right_eq : splitChild? row19941Orientation.signs box19941_22_gram89_run0 0 0 1 11 (54017911914963) true = box19941_22_gram89_right := by decide +kernel

private def box19941_22_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram89_left.bind (run row19941Orientation.signs 21 0x6520651061b460b450b4b064b65460526532b671635164b061b0b652605254b150b140b1b251b051b031))).map Grid.toRows)
private def box19941_22_gram90_run0 : Option (Grid 12) := box19941_22_gram90_run0Rows.map Grid.ofRows
private theorem box19941_22_gram90_run0_eq : (box19941_22_gram89_left.bind (run row19941Orientation.signs 21 0x6520651061b460b450b4b064b65460526532b671635164b061b0b652605254b150b140b1b251b051b031)) = box19941_22_gram90_run0 := by decide +kernel

private theorem box19941_22_gram90_run : box19941_22_gram89_left.bind (run row19941Orientation.signs 21 0x6520651061b460b450b4b064b65460526532b671635164b061b0b652605254b150b140b1b251b051b031) = box19941_22_gram90_run0 :=
  box19941_22_gram90_run0_eq

def box19941_22_gram90 : Tree 12 := .close 21 0x6520651061b460b450b4b064b65460526532b671635164b061b0b652605254b150b140b1b251b051b031
private theorem box19941_22_gram90_checked : box19941_22_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram89_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram90_run (by decide +kernel)

private def box19941_22_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram89_right.bind (run row19941Orientation.signs 32 0x6540652060b4b0545062b6526052b25164b0b68021306520321060b48694b054215350626052b671534184b064b061b06520431060b4b652605264b154b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_22_gram91_run0 : Option (Grid 12) := box19941_22_gram91_run0Rows.map Grid.ofRows
private theorem box19941_22_gram91_run0_eq : (box19941_22_gram89_right.bind (run row19941Orientation.signs 32 0x6540652060b4b0545062b6526052b25164b0b68021306520321060b48694b054215350626052b671534184b064b061b06520431060b4b652605264b154b150b140b1b671b251b051b731b031)) = box19941_22_gram91_run0 := by decide +kernel

private def box19941_22_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram91_run0.bind (run row19941Orientation.signs 6 0x6540652060b4b0545062b652))).map Grid.toRows)
private def box19941_22_gram91_run32 : Option (Grid 12) := box19941_22_gram91_run32Rows.map Grid.ofRows
private theorem box19941_22_gram91_run32_eq : (box19941_22_gram91_run0.bind (run row19941Orientation.signs 6 0x6540652060b4b0545062b652)) = box19941_22_gram91_run32 := by decide +kernel

private theorem box19941_22_gram91_run : box19941_22_gram89_right.bind (run row19941Orientation.signs 38 0x6540652060b4b0545062b6526052b25164b0b68021306520321060b48694b054215350626052b671534184b064b061b06520431060b4b652605264b154b150b140b1b671b251b051b731b031) = box19941_22_gram91_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x6540652060b4b0545062b6526052b25164b0b68021306520321060b48694b054215350626052b671534184b064b061b06520431060b4b652605264b154b150b140b1b671b251b051b731b031 box19941_22_gram91_run0_eq (box19941_22_gram91_run32_eq)

def box19941_22_gram91 : Tree 12 := .close 38 0x6540652060b4b0545062b6526052b25164b0b68021306520321060b48694b054215350626052b671534184b064b061b06520431060b4b652605264b154b150b140b1b671b251b051b731b031
private theorem box19941_22_gram91_checked : box19941_22_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram89_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram91_run (by decide +kernel)

def box19941_22_gram89 : Tree 12 := .split 8 0x612061b460b4b671612060b464b1b671 1 11 (54017911914963) box19941_22_gram90 box19941_22_gram91
private theorem box19941_22_gram89_checked : box19941_22_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram88_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram89_run box19941_22_gram89_left_eq box19941_22_gram89_right_eq box19941_22_gram90_checked box19941_22_gram91_checked

private theorem box19941_22_gram92_run : box19941_22_gram88_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram88_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram88_right

private def box19941_22_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram88_right 0 0 1 11 (54017911914963) false).map Grid.toRows)
private def box19941_22_gram92_left : Option (Grid 12) := box19941_22_gram92_leftRows.map Grid.ofRows
private theorem box19941_22_gram92_left_eq : splitChild? row19941Orientation.signs box19941_22_gram88_right 0 0 1 11 (54017911914963) false = box19941_22_gram92_left := by decide +kernel

private def box19941_22_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram88_right 0 0 1 11 (54017911914963) true).map Grid.toRows)
private def box19941_22_gram92_right : Option (Grid 12) := box19941_22_gram92_rightRows.map Grid.ofRows
private theorem box19941_22_gram92_right_eq : splitChild? row19941Orientation.signs box19941_22_gram88_right 0 0 1 11 (54017911914963) true = box19941_22_gram92_right := by decide +kernel

private def box19941_22_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram92_left.bind (run row19941Orientation.signs 16 0xb680b640869460526532635184b064b061b0b652605250b140b1b671b251b031))).map Grid.toRows)
private def box19941_22_gram93_run0 : Option (Grid 12) := box19941_22_gram93_run0Rows.map Grid.ofRows
private theorem box19941_22_gram93_run0_eq : (box19941_22_gram92_left.bind (run row19941Orientation.signs 16 0xb680b640869460526532635184b064b061b0b652605250b140b1b671b251b031)) = box19941_22_gram93_run0 := by decide +kernel

private theorem box19941_22_gram93_run : box19941_22_gram92_left.bind (run row19941Orientation.signs 16 0xb680b640869460526532635184b064b061b0b652605250b140b1b671b251b031) = box19941_22_gram93_run0 :=
  box19941_22_gram93_run0_eq

def box19941_22_gram93 : Tree 12 := .close 16 0xb680b640869460526532635184b064b061b0b652605250b140b1b671b251b031
private theorem box19941_22_gram93_checked : box19941_22_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram93_run (by decide +kernel)

private def box19941_22_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram92_right.bind (run row19941Orientation.signs 32 0xb65161b0b6406540b63060b4b054506260526532635161b0b680321060b48694215360526532b6716351534184b064b061b04310b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_22_gram94_run0 : Option (Grid 12) := box19941_22_gram94_run0Rows.map Grid.ofRows
private theorem box19941_22_gram94_run0_eq : (box19941_22_gram92_right.bind (run row19941Orientation.signs 32 0xb65161b0b6406540b63060b4b054506260526532635161b0b680321060b48694215360526532b6716351534184b064b061b04310b652605254b150b140b1b671b251b051b731b031)) = box19941_22_gram94_run0 := by decide +kernel

private def box19941_22_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram94_run0.bind (run row19941Orientation.signs 4 0xb65161b0b6406540))).map Grid.toRows)
private def box19941_22_gram94_run32 : Option (Grid 12) := box19941_22_gram94_run32Rows.map Grid.ofRows
private theorem box19941_22_gram94_run32_eq : (box19941_22_gram94_run0.bind (run row19941Orientation.signs 4 0xb65161b0b6406540)) = box19941_22_gram94_run32 := by decide +kernel

private theorem box19941_22_gram94_run : box19941_22_gram92_right.bind (run row19941Orientation.signs 36 0xb65161b0b6406540b63060b4b054506260526532635161b0b680321060b48694215360526532b6716351534184b064b061b04310b652605254b150b140b1b671b251b051b731b031) = box19941_22_gram94_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0xb65161b0b6406540b63060b4b054506260526532635161b0b680321060b48694215360526532b6716351534184b064b061b04310b652605254b150b140b1b671b251b051b731b031 box19941_22_gram94_run0_eq (box19941_22_gram94_run32_eq)

def box19941_22_gram94 : Tree 12 := .close 36 0xb65161b0b6406540b63060b4b054506260526532635161b0b680321060b48694215360526532b6716351534184b064b061b04310b652605254b150b140b1b671b251b051b731b031
private theorem box19941_22_gram94_checked : box19941_22_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram94_run (by decide +kernel)

def box19941_22_gram92 : Tree 12 := .split 0 0x0 1 11 (54017911914963) box19941_22_gram93 box19941_22_gram94
private theorem box19941_22_gram92_checked : box19941_22_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram88_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram92_run box19941_22_gram92_left_eq box19941_22_gram92_right_eq box19941_22_gram93_checked box19941_22_gram94_checked

def box19941_22_gram88 : Tree 12 := .split 21 0x6052653250b140b16320b073605270b150b165716120b073605270b150b17183b073708187b381b3b731 4 11 (36904747009044) box19941_22_gram89 box19941_22_gram92
private theorem box19941_22_gram88_checked : box19941_22_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram87_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram88_run box19941_22_gram88_left_eq box19941_22_gram88_right_eq box19941_22_gram89_checked box19941_22_gram92_checked

private def box19941_22_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram87_right.bind (run row19941Orientation.signs 24 0xb680b6408694b65260526532b671635184b064b061b0b2106052653250b140b1b6715341b031652050b4b04343b143ba))).map Grid.toRows)
private def box19941_22_gram95_run0 : Option (Grid 12) := box19941_22_gram95_run0Rows.map Grid.ofRows
private theorem box19941_22_gram95_run0_eq : (box19941_22_gram87_right.bind (run row19941Orientation.signs 24 0xb680b6408694b65260526532b671635184b064b061b0b2106052653250b140b1b6715341b031652050b4b04343b143ba)) = box19941_22_gram95_run0 := by decide +kernel

private theorem box19941_22_gram95_run : box19941_22_gram87_right.bind (run row19941Orientation.signs 24 0xb680b6408694b65260526532b671635184b064b061b0b2106052653250b140b1b6715341b031652050b4b04343b143ba) = box19941_22_gram95_run0 :=
  box19941_22_gram95_run0_eq

def box19941_22_gram95 : Tree 12 := .close 24 0xb680b6408694b65260526532b671635184b064b061b0b2106052653250b140b1b6715341b031652050b4b04343b143ba
private theorem box19941_22_gram95_checked : box19941_22_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram95_run (by decide +kernel)

def box19941_22_gram87 : Tree 12 := .split 5 0xb65254b1b251b051b731 3 11 (-128174959840616) box19941_22_gram88 box19941_22_gram95
private theorem box19941_22_gram87_checked : box19941_22_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram86_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram87_run box19941_22_gram87_left_eq box19941_22_gram87_right_eq box19941_22_gram88_checked box19941_22_gram95_checked

private def box19941_22_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram86_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731))).map Grid.toRows)
private def box19941_22_gram96_run0 : Option (Grid 12) := box19941_22_gram96_run0Rows.map Grid.ofRows
private theorem box19941_22_gram96_run0_eq : (box19941_22_gram86_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731)) = box19941_22_gram96_run0 := by decide +kernel

private theorem box19941_22_gram96_run : box19941_22_gram86_right.bind (run row19941Orientation.signs 4 0xb652b251b051b731) = box19941_22_gram96_run0 :=
  box19941_22_gram96_run0_eq

private def box19941_22_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram96_run0 0 0 3 11 (-128174959840616) false).map Grid.toRows)
private def box19941_22_gram96_left : Option (Grid 12) := box19941_22_gram96_leftRows.map Grid.ofRows
private theorem box19941_22_gram96_left_eq : splitChild? row19941Orientation.signs box19941_22_gram96_run0 0 0 3 11 (-128174959840616) false = box19941_22_gram96_left := by decide +kernel

private def box19941_22_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram96_run0 0 0 3 11 (-128174959840616) true).map Grid.toRows)
private def box19941_22_gram96_right : Option (Grid 12) := box19941_22_gram96_rightRows.map Grid.ofRows
private theorem box19941_22_gram96_right_eq : splitChild? row19941Orientation.signs box19941_22_gram96_run0 0 0 3 11 (-128174959840616) true = box19941_22_gram96_right := by decide +kernel

private def box19941_22_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram96_left.bind (run row19941Orientation.signs 20 0x6052653250b16571612061b460b471838173b07364b17081403143ba63b887b381b343b1b671b731))).map Grid.toRows)
private def box19941_22_gram97_run0 : Option (Grid 12) := box19941_22_gram97_run0Rows.map Grid.ofRows
private theorem box19941_22_gram97_run0_eq : (box19941_22_gram96_left.bind (run row19941Orientation.signs 20 0x6052653250b16571612061b460b471838173b07364b17081403143ba63b887b381b343b1b671b731)) = box19941_22_gram97_run0 := by decide +kernel

private theorem box19941_22_gram97_run : box19941_22_gram96_left.bind (run row19941Orientation.signs 20 0x6052653250b16571612061b460b471838173b07364b17081403143ba63b887b381b343b1b671b731) = box19941_22_gram97_run0 :=
  box19941_22_gram97_run0_eq

private def box19941_22_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram97_run0 0 0 4 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram97_left : Option (Grid 12) := box19941_22_gram97_leftRows.map Grid.ofRows
private theorem box19941_22_gram97_left_eq : splitChild? row19941Orientation.signs box19941_22_gram97_run0 0 0 4 11 (36904747009044) false = box19941_22_gram97_left := by decide +kernel

private def box19941_22_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram97_run0 0 0 4 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram97_right : Option (Grid 12) := box19941_22_gram97_rightRows.map Grid.ofRows
private theorem box19941_22_gram97_right_eq : splitChild? row19941Orientation.signs box19941_22_gram97_run0 0 0 4 11 (36904747009044) true = box19941_22_gram97_right := by decide +kernel

private def box19941_22_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram97_left.bind (run row19941Orientation.signs 32 0xb6a7213060b42153b671a67164b061203210b6a761b460b42153a67164b0213061203210b6a760b42153b671a6715341403164b06120321043bab6a760b4a8b3a671a3414031612043baa2b5a5b4a1b460b454b143b164b0))).map Grid.toRows)
private def box19941_22_gram98_run0 : Option (Grid 12) := box19941_22_gram98_run0Rows.map Grid.ofRows
private theorem box19941_22_gram98_run0_eq : (box19941_22_gram97_left.bind (run row19941Orientation.signs 32 0xb6a7213060b42153b671a67164b061203210b6a761b460b42153a67164b0213061203210b6a760b42153b671a6715341403164b06120321043bab6a760b4a8b3a671a3414031612043baa2b5a5b4a1b460b454b143b164b0)) = box19941_22_gram98_run0 := by decide +kernel

private def box19941_22_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram98_run0.bind (run row19941Orientation.signs 12 0xb6a7213060b42153b671a67164b061203210b6a761b460b4))).map Grid.toRows)
private def box19941_22_gram98_run32 : Option (Grid 12) := box19941_22_gram98_run32Rows.map Grid.ofRows
private theorem box19941_22_gram98_run32_eq : (box19941_22_gram98_run0.bind (run row19941Orientation.signs 12 0xb6a7213060b42153b671a67164b061203210b6a761b460b4)) = box19941_22_gram98_run32 := by decide +kernel

private theorem box19941_22_gram98_run : box19941_22_gram97_left.bind (run row19941Orientation.signs 44 0xb6a7213060b42153b671a67164b061203210b6a761b460b42153a67164b0213061203210b6a760b42153b671a6715341403164b06120321043bab6a760b4a8b3a671a3414031612043baa2b5a5b4a1b460b454b143b164b0) = box19941_22_gram98_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0xb6a7213060b42153b671a67164b061203210b6a761b460b42153a67164b0213061203210b6a760b42153b671a6715341403164b06120321043bab6a760b4a8b3a671a3414031612043baa2b5a5b4a1b460b454b143b164b0 box19941_22_gram98_run0_eq (box19941_22_gram98_run32_eq)

private def box19941_22_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram98_run32 0 0 1 11 (65426688518909) false).map Grid.toRows)
private def box19941_22_gram98_left : Option (Grid 12) := box19941_22_gram98_leftRows.map Grid.ofRows
private theorem box19941_22_gram98_left_eq : splitChild? row19941Orientation.signs box19941_22_gram98_run32 0 0 1 11 (65426688518909) false = box19941_22_gram98_left := by decide +kernel

private def box19941_22_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram98_run32 0 0 1 11 (65426688518909) true).map Grid.toRows)
private def box19941_22_gram98_right : Option (Grid 12) := box19941_22_gram98_rightRows.map Grid.ofRows
private theorem box19941_22_gram98_right_eq : splitChild? row19941Orientation.signs box19941_22_gram98_run32 0 0 1 11 (65426688518909) true = box19941_22_gram98_right := by decide +kernel

private def box19941_22_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram98_left.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a051534184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a341534164b0213061203210a5b4a1b460b4b0732153b652605264b154b143b150b140b1b671b251b731b031213061203210))).map Grid.toRows)
private def box19941_22_gram99_run0 : Option (Grid 12) := box19941_22_gram99_run0Rows.map Grid.ofRows
private theorem box19941_22_gram99_run0_eq : (box19941_22_gram98_left.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a051534184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a341534164b0213061203210a5b4a1b460b4b0732153b652605264b154b143b150b140b1b671b251b731b031213061203210)) = box19941_22_gram99_run0 := by decide +kernel

private def box19941_22_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram99_run0.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a051534184b064b021306120321043ba60b4a8b380a321535062b652))).map Grid.toRows)
private def box19941_22_gram99_run32 : Option (Grid 12) := box19941_22_gram99_run32Rows.map Grid.ofRows
private theorem box19941_22_gram99_run32_eq : (box19941_22_gram99_run0.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a051534184b064b021306120321043ba60b4a8b380a321535062b652)) = box19941_22_gram99_run32 := by decide +kernel

private def box19941_22_gram99_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram99_run32.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652))).map Grid.toRows)
private def box19941_22_gram99_run64 : Option (Grid 12) := box19941_22_gram99_run64Rows.map Grid.ofRows
private theorem box19941_22_gram99_run64_eq : (box19941_22_gram99_run32.bind (run row19941Orientation.signs 32 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652)) = box19941_22_gram99_run64 := by decide +kernel

private def box19941_22_gram99_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram99_run64.bind (run row19941Orientation.signs 15 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652))).map Grid.toRows)
private def box19941_22_gram99_run96 : Option (Grid 12) := box19941_22_gram99_run96Rows.map Grid.ofRows
private theorem box19941_22_gram99_run96_eq : (box19941_22_gram99_run64.bind (run row19941Orientation.signs 15 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652)) = box19941_22_gram99_run96 := by decide +kernel

private theorem box19941_22_gram99_run : box19941_22_gram98_left.bind (run row19941Orientation.signs 111 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a051534184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a341534164b0213061203210a5b4a1b460b4b0732153b652605264b154b143b150b140b1b671b251b731b031213061203210) = box19941_22_gram99_run96 :=
  run_from_eq row19941Orientation.signs 32 79 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a051534184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a341534164b0213061203210a5b4a1b460b4b0732153b652605264b154b143b150b140b1b671b251b731b031213061203210 box19941_22_gram99_run0_eq (run_from_eq row19941Orientation.signs 32 47 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a051534184b064b021306120321043ba60b4a8b380a321535062b652 box19941_22_gram99_run32_eq (run_from_eq row19941Orientation.signs 32 15 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652 box19941_22_gram99_run64_eq (box19941_22_gram99_run96_eq)))

def box19941_22_gram99 : Tree 12 := .close 111 0x4098809480a39062923184b02130321093b860b49184a0b380a32153b652a0b1b251b05184b064b0b680b94021303210869480a3215390625062a0b1b051903184b064b0b68021303210928660b48694918482a380a3a25321535062b652a0b1b251b05184b064b0b6802130321060b4869480a321535062b652a0b1b671b251b051a051534184b064b021306120321043ba60b4a8b380a321535062b6526052a0b150b140b1b671b251a051a341534164b0213061203210a5b4a1b460b4b0732153b652605264b154b143b150b140b1b671b251b731b031213061203210
private theorem box19941_22_gram99_checked : box19941_22_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram98_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram99_run (by decide +kernel)

private def box19941_22_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram98_right.bind (run row19941Orientation.signs 32 0x809480a39062a051923184b02130321060b493849184a8b3a1b380a32153605250b1b671a051a341403184b064b021306120321043bab6a7a1b481b3a0b380a3b0732153a043a3b153b143b1a0b150b140b1b731b031))).map Grid.toRows)
private def box19941_22_gram100_run0 : Option (Grid 12) := box19941_22_gram100_run0Rows.map Grid.ofRows
private theorem box19941_22_gram100_run0_eq : (box19941_22_gram98_right.bind (run row19941Orientation.signs 32 0x809480a39062a051923184b02130321060b493849184a8b3a1b380a32153605250b1b671a051a341403184b064b021306120321043bab6a7a1b481b3a0b380a3b0732153a043a3b153b143b1a0b150b140b1b731b031)) = box19941_22_gram100_run0 := by decide +kernel

private def box19941_22_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram100_run0.bind (run row19941Orientation.signs 11 0x809480a39062a051923184b02130321060b493849184))).map Grid.toRows)
private def box19941_22_gram100_run32 : Option (Grid 12) := box19941_22_gram100_run32Rows.map Grid.ofRows
private theorem box19941_22_gram100_run32_eq : (box19941_22_gram100_run0.bind (run row19941Orientation.signs 11 0x809480a39062a051923184b02130321060b493849184)) = box19941_22_gram100_run32 := by decide +kernel

private theorem box19941_22_gram100_run : box19941_22_gram98_right.bind (run row19941Orientation.signs 43 0x809480a39062a051923184b02130321060b493849184a8b3a1b380a32153605250b1b671a051a341403184b064b021306120321043bab6a7a1b481b3a0b380a3b0732153a043a3b153b143b1a0b150b140b1b731b031) = box19941_22_gram100_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x809480a39062a051923184b02130321060b493849184a8b3a1b380a32153605250b1b671a051a341403184b064b021306120321043bab6a7a1b481b3a0b380a3b0732153a043a3b153b143b1a0b150b140b1b731b031 box19941_22_gram100_run0_eq (box19941_22_gram100_run32_eq)

def box19941_22_gram100 : Tree 12 := .close 43 0x809480a39062a051923184b02130321060b493849184a8b3a1b380a32153605250b1b671a051a341403184b064b021306120321043bab6a7a1b481b3a0b380a3b0732153a043a3b153b143b1a0b150b140b1b731b031
private theorem box19941_22_gram100_checked : box19941_22_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram98_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram100_run (by decide +kernel)

def box19941_22_gram98 : Tree 12 := .split 44 0xb6a7213060b42153b671a67164b061203210b6a761b460b42153a67164b0213061203210b6a760b42153b671a6715341403164b06120321043bab6a760b4a8b3a671a3414031612043baa2b5a5b4a1b460b454b143b164b0 1 11 (65426688518909) box19941_22_gram99 box19941_22_gram100
private theorem box19941_22_gram98_checked : box19941_22_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram97_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram98_run box19941_22_gram98_left_eq box19941_22_gram98_right_eq box19941_22_gram99_checked box19941_22_gram100_checked

private def box19941_22_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram97_right.bind (run row19941Orientation.signs 2 0xa051a1b4))).map Grid.toRows)
private def box19941_22_gram101_run0 : Option (Grid 12) := box19941_22_gram101_run0Rows.map Grid.ofRows
private theorem box19941_22_gram101_run0_eq : (box19941_22_gram97_right.bind (run row19941Orientation.signs 2 0xa051a1b4)) = box19941_22_gram101_run0 := by decide +kernel

private theorem box19941_22_gram101_run : box19941_22_gram97_right.bind (run row19941Orientation.signs 2 0xa051a1b4) = box19941_22_gram101_run0 :=
  box19941_22_gram101_run0_eq

private def box19941_22_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram101_run0 0 0 1 11 (65426688518909) false).map Grid.toRows)
private def box19941_22_gram101_left : Option (Grid 12) := box19941_22_gram101_leftRows.map Grid.ofRows
private theorem box19941_22_gram101_left_eq : splitChild? row19941Orientation.signs box19941_22_gram101_run0 0 0 1 11 (65426688518909) false = box19941_22_gram101_left := by decide +kernel

private def box19941_22_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram101_run0 0 0 1 11 (65426688518909) true).map Grid.toRows)
private def box19941_22_gram101_right : Option (Grid 12) := box19941_22_gram101_rightRows.map Grid.ofRows
private theorem box19941_22_gram101_right_eq : splitChild? row19941Orientation.signs box19941_22_gram101_run0 0 0 1 11 (65426688518909) true = box19941_22_gram101_right := by decide +kernel

private def box19941_22_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram101_left.bind (run row19941Orientation.signs 31 0x869464b1b05161b4506260b4b67184b06120b6a760b4653240b1b671a63063206120a0b460b4b073b652605254b1a3b1a0b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_22_gram102_run0 : Option (Grid 12) := box19941_22_gram102_run0Rows.map Grid.ofRows
private theorem box19941_22_gram102_run0_eq : (box19941_22_gram101_left.bind (run row19941Orientation.signs 31 0x869464b1b05161b4506260b4b67184b06120b6a760b4653240b1b671a63063206120a0b460b4b073b652605254b1a3b1a0b150b140b1b671b251b731b031)) = box19941_22_gram102_run0 := by decide +kernel

private theorem box19941_22_gram102_run : box19941_22_gram101_left.bind (run row19941Orientation.signs 31 0x869464b1b05161b4506260b4b67184b06120b6a760b4653240b1b671a63063206120a0b460b4b073b652605254b1a3b1a0b150b140b1b671b251b731b031) = box19941_22_gram102_run0 :=
  box19941_22_gram102_run0_eq

private def box19941_22_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram102_run0 0 0 3 11 (-133879348142589) false).map Grid.toRows)
private def box19941_22_gram102_left : Option (Grid 12) := box19941_22_gram102_leftRows.map Grid.ofRows
private theorem box19941_22_gram102_left_eq : splitChild? row19941Orientation.signs box19941_22_gram102_run0 0 0 3 11 (-133879348142589) false = box19941_22_gram102_left := by decide +kernel

private def box19941_22_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram102_run0 0 0 3 11 (-133879348142589) true).map Grid.toRows)
private def box19941_22_gram102_right : Option (Grid 12) := box19941_22_gram102_rightRows.map Grid.ofRows
private theorem box19941_22_gram102_right_eq : splitChild? row19941Orientation.signs box19941_22_gram102_run0 0 0 3 11 (-133879348142589) true = box19941_22_gram102_right := by decide +kernel

private def box19941_22_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram102_left.bind (run row19941Orientation.signs 32 0x9084906292b1b25184b08490b980b26560b491849084817380739062605250b140b1b6719231903184b064b0b94021306120321093b8b6a760b4918487b381b380b370b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram103_run0 : Option (Grid 12) := box19941_22_gram103_run0Rows.map Grid.ofRows
private theorem box19941_22_gram103_run0_eq : (box19941_22_gram102_left.bind (run row19941Orientation.signs 32 0x9084906292b1b25184b08490b980b26560b491849084817380739062605250b140b1b6719231903184b064b0b94021306120321093b8b6a760b4918487b381b380b370b3b073215353b1b671b731b031)) = box19941_22_gram103_run0 := by decide +kernel

private def box19941_22_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram103_run0.bind (run row19941Orientation.signs 8 0x9084906292b1b25184b08490b980b265))).map Grid.toRows)
private def box19941_22_gram103_run32 : Option (Grid 12) := box19941_22_gram103_run32Rows.map Grid.ofRows
private theorem box19941_22_gram103_run32_eq : (box19941_22_gram103_run0.bind (run row19941Orientation.signs 8 0x9084906292b1b25184b08490b980b265)) = box19941_22_gram103_run32 := by decide +kernel

private theorem box19941_22_gram103_run : box19941_22_gram102_left.bind (run row19941Orientation.signs 40 0x9084906292b1b25184b08490b980b26560b491849084817380739062605250b140b1b6719231903184b064b0b94021306120321093b8b6a760b4918487b381b380b370b3b073215353b1b671b731b031) = box19941_22_gram103_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x9084906292b1b25184b08490b980b26560b491849084817380739062605250b140b1b6719231903184b064b0b94021306120321093b8b6a760b4918487b381b380b370b3b073215353b1b671b731b031 box19941_22_gram103_run0_eq (box19941_22_gram103_run32_eq)

def box19941_22_gram103 : Tree 12 := .close 40 0x9084906292b1b25184b08490b980b26560b491849084817380739062605250b140b1b6719231903184b064b0b94021306120321093b8b6a760b4918487b381b380b370b3b073215353b1b671b731b031
private theorem box19941_22_gram103_checked : box19941_22_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram102_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram103_run (by decide +kernel)

private def box19941_22_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram102_right.bind (run row19941Orientation.signs 13 0xb064b0545062605264b0b680652060b480b3605250b140b1b031))).map Grid.toRows)
private def box19941_22_gram104_run0 : Option (Grid 12) := box19941_22_gram104_run0Rows.map Grid.ofRows
private theorem box19941_22_gram104_run0_eq : (box19941_22_gram102_right.bind (run row19941Orientation.signs 13 0xb064b0545062605264b0b680652060b480b3605250b140b1b031)) = box19941_22_gram104_run0 := by decide +kernel

private theorem box19941_22_gram104_run : box19941_22_gram102_right.bind (run row19941Orientation.signs 13 0xb064b0545062605264b0b680652060b480b3605250b140b1b031) = box19941_22_gram104_run0 :=
  box19941_22_gram104_run0_eq

def box19941_22_gram104 : Tree 12 := .close 13 0xb064b0545062605264b0b680652060b480b3605250b140b1b031
private theorem box19941_22_gram104_checked : box19941_22_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram104_run (by decide +kernel)

def box19941_22_gram102 : Tree 12 := .split 31 0x869464b1b05161b4506260b4b67184b06120b6a760b4653240b1b671a63063206120a0b460b4b073b652605254b1a3b1a0b150b140b1b671b251b731b031 3 11 (-133879348142589) box19941_22_gram103 box19941_22_gram104
private theorem box19941_22_gram102_checked : box19941_22_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram101_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram102_run box19941_22_gram102_left_eq box19941_22_gram102_right_eq box19941_22_gram103_checked box19941_22_gram104_checked

private def box19941_22_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram101_right.bind (run row19941Orientation.signs 32 0x8094906292719761726161802130321061b48694918480a321539781a05184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a630a5b4a1b4a0b460b4a8b387b381b3b07364b154b1a3b153b143b1a0b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_22_gram105_run0 : Option (Grid 12) := box19941_22_gram105_run0Rows.map Grid.ofRows
private theorem box19941_22_gram105_run0_eq : (box19941_22_gram101_right.bind (run row19941Orientation.signs 32 0x8094906292719761726161802130321061b48694918480a321539781a05184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a630a5b4a1b4a0b460b4a8b387b381b3b07364b154b1a3b153b143b1a0b150b140b1b671b731b031)) = box19941_22_gram105_run0 := by decide +kernel

private def box19941_22_gram105_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram105_run0.bind (run row19941Orientation.signs 19 0x8094906292719761726161802130321061b48694918480a321539781a05184b064b0b680b6a7))).map Grid.toRows)
private def box19941_22_gram105_run32 : Option (Grid 12) := box19941_22_gram105_run32Rows.map Grid.ofRows
private theorem box19941_22_gram105_run32_eq : (box19941_22_gram105_run0.bind (run row19941Orientation.signs 19 0x8094906292719761726161802130321061b48694918480a321539781a05184b064b0b680b6a7)) = box19941_22_gram105_run32 := by decide +kernel

private theorem box19941_22_gram105_run : box19941_22_gram101_right.bind (run row19941Orientation.signs 51 0x8094906292719761726161802130321061b48694918480a321539781a05184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a630a5b4a1b4a0b460b4a8b387b381b3b07364b154b1a3b153b143b1a0b150b140b1b671b731b031) = box19941_22_gram105_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0x8094906292719761726161802130321061b48694918480a321539781a05184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a630a5b4a1b4a0b460b4a8b387b381b3b07364b154b1a3b153b143b1a0b150b140b1b671b731b031 box19941_22_gram105_run0_eq (box19941_22_gram105_run32_eq)

def box19941_22_gram105 : Tree 12 := .close 51 0x8094906292719761726161802130321061b48694918480a321539781a05184b064b0b680b6a786949184a8b380a37183605250b140b1a051a34184b064b0a630a5b4a1b4a0b460b4a8b387b381b3b07364b154b1a3b153b143b1a0b150b140b1b671b731b031
private theorem box19941_22_gram105_checked : box19941_22_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram105_run (by decide +kernel)

def box19941_22_gram101 : Tree 12 := .split 2 0xa051a1b4 1 11 (65426688518909) box19941_22_gram102 box19941_22_gram105
private theorem box19941_22_gram101_checked : box19941_22_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram97_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram101_run box19941_22_gram101_left_eq box19941_22_gram101_right_eq box19941_22_gram102_checked box19941_22_gram105_checked

def box19941_22_gram97 : Tree 12 := .split 20 0x6052653250b16571612061b460b471838173b07364b17081403143ba63b887b381b343b1b671b731 4 11 (36904747009044) box19941_22_gram98 box19941_22_gram101
private theorem box19941_22_gram97_checked : box19941_22_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram96_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram97_run box19941_22_gram97_left_eq box19941_22_gram97_right_eq box19941_22_gram98_checked box19941_22_gram101_checked

private def box19941_22_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram96_right.bind (run row19941Orientation.signs 32 0xb21021b5b26565b161b0b640b63060526351b05164b061b0b680652061b4506260b4869460526532635164b061b0b68086946052653284b064b0632080b36052653250b140b1b671b031652063206120b073605270b150b1b073708187b381b3))).map Grid.toRows)
private def box19941_22_gram106_run0 : Option (Grid 12) := box19941_22_gram106_run0Rows.map Grid.ofRows
private theorem box19941_22_gram106_run0_eq : (box19941_22_gram96_right.bind (run row19941Orientation.signs 32 0xb21021b5b26565b161b0b640b63060526351b05164b061b0b680652061b4506260b4869460526532635164b061b0b68086946052653284b064b0632080b36052653250b140b1b671b031652063206120b073605270b150b1b073708187b381b3)) = box19941_22_gram106_run0 := by decide +kernel

private def box19941_22_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram106_run0.bind (run row19941Orientation.signs 16 0xb21021b5b26565b161b0b640b63060526351b05164b061b0b680652061b45062))).map Grid.toRows)
private def box19941_22_gram106_run32 : Option (Grid 12) := box19941_22_gram106_run32Rows.map Grid.ofRows
private theorem box19941_22_gram106_run32_eq : (box19941_22_gram106_run0.bind (run row19941Orientation.signs 16 0xb21021b5b26565b161b0b640b63060526351b05164b061b0b680652061b45062)) = box19941_22_gram106_run32 := by decide +kernel

private theorem box19941_22_gram106_run : box19941_22_gram96_right.bind (run row19941Orientation.signs 48 0xb21021b5b26565b161b0b640b63060526351b05164b061b0b680652061b4506260b4869460526532635164b061b0b68086946052653284b064b0632080b36052653250b140b1b671b031652063206120b073605270b150b1b073708187b381b3) = box19941_22_gram106_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0xb21021b5b26565b161b0b640b63060526351b05164b061b0b680652061b4506260b4869460526532635164b061b0b68086946052653284b064b0632080b36052653250b140b1b671b031652063206120b073605270b150b1b073708187b381b3 box19941_22_gram106_run0_eq (box19941_22_gram106_run32_eq)

def box19941_22_gram106 : Tree 12 := .close 48 0xb21021b5b26565b161b0b640b63060526351b05164b061b0b680652061b4506260b4869460526532635164b061b0b68086946052653284b064b0632080b36052653250b140b1b671b031652063206120b073605270b150b1b073708187b381b3
private theorem box19941_22_gram106_checked : box19941_22_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram96_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram106_run (by decide +kernel)

def box19941_22_gram96 : Tree 12 := .split 4 0xb652b251b051b731 3 11 (-128174959840616) box19941_22_gram97 box19941_22_gram106
private theorem box19941_22_gram96_checked : box19941_22_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram86_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram96_run box19941_22_gram96_left_eq box19941_22_gram96_right_eq box19941_22_gram97_checked box19941_22_gram106_checked

def box19941_22_gram86 : Tree 12 := .split 0 0x0 1 11 (59722300216936) box19941_22_gram87 box19941_22_gram96
theorem box19941_22_gram86_checked : box19941_22_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram85_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram86_run box19941_22_gram86_left_eq box19941_22_gram86_right_eq box19941_22_gram87_checked box19941_22_gram96_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
