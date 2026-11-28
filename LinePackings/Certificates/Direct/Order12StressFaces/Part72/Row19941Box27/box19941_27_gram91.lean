module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box27.Bounds

/-! # Gram checks for row 19941 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_27_gram91_run : box19941_27_gram57_right.bind (run row19941Orientation.signs 0 0x0) = box19941_27_gram57_right :=
  run_from_zero row19941Orientation.signs 0 box19941_27_gram57_right

private def box19941_27_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram57_right 0 0 1 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram91_left : Option (Grid 12) := box19941_27_gram91_leftRows.map Grid.ofRows
private theorem box19941_27_gram91_left_eq : splitChild? row19941Orientation.signs box19941_27_gram57_right 0 0 1 11 (62116941193960) false = box19941_27_gram91_left := by decide +kernel

private def box19941_27_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram57_right 0 0 1 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram91_right : Option (Grid 12) := box19941_27_gram91_rightRows.map Grid.ofRows
private theorem box19941_27_gram91_right_eq : splitChild? row19941Orientation.signs box19941_27_gram57_right 0 0 1 11 (62116941193960) true = box19941_27_gram91_right := by decide +kernel

private def box19941_27_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram91_left.bind (run row19941Orientation.signs 6 0xa1b4b65254b1b251b051b731))).map Grid.toRows)
private def box19941_27_gram92_run0 : Option (Grid 12) := box19941_27_gram92_run0Rows.map Grid.ofRows
private theorem box19941_27_gram92_run0_eq : (box19941_27_gram91_left.bind (run row19941Orientation.signs 6 0xa1b4b65254b1b251b051b731)) = box19941_27_gram92_run0 := by decide +kernel

private theorem box19941_27_gram92_run : box19941_27_gram91_left.bind (run row19941Orientation.signs 6 0xa1b4b65254b1b251b051b731) = box19941_27_gram92_run0 :=
  box19941_27_gram92_run0_eq

private def box19941_27_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram92_run0 0 0 3 11 (-129890654105475) false).map Grid.toRows)
private def box19941_27_gram92_left : Option (Grid 12) := box19941_27_gram92_leftRows.map Grid.ofRows
private theorem box19941_27_gram92_left_eq : splitChild? row19941Orientation.signs box19941_27_gram92_run0 0 0 3 11 (-129890654105475) false = box19941_27_gram92_left := by decide +kernel

private def box19941_27_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram92_run0 0 0 3 11 (-129890654105475) true).map Grid.toRows)
private def box19941_27_gram92_right : Option (Grid 12) := box19941_27_gram92_rightRows.map Grid.ofRows
private theorem box19941_27_gram92_right_eq : splitChild? row19941Orientation.signs box19941_27_gram92_run0 0 0 3 11 (-129890654105475) true = box19941_27_gram92_right := by decide +kernel

private def box19941_27_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram92_left.bind (run row19941Orientation.signs 11 0x653263b8b0737081b671657171ba93b887b381b3b731))).map Grid.toRows)
private def box19941_27_gram93_run0 : Option (Grid 12) := box19941_27_gram93_run0Rows.map Grid.ofRows
private theorem box19941_27_gram93_run0_eq : (box19941_27_gram92_left.bind (run row19941Orientation.signs 11 0x653263b8b0737081b671657171ba93b887b381b3b731)) = box19941_27_gram93_run0 := by decide +kernel

private theorem box19941_27_gram93_run : box19941_27_gram92_left.bind (run row19941Orientation.signs 11 0x653263b8b0737081b671657171ba93b887b381b3b731) = box19941_27_gram93_run0 :=
  box19941_27_gram93_run0_eq

private def box19941_27_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram93_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram93_left : Option (Grid 12) := box19941_27_gram93_leftRows.map Grid.ofRows
private theorem box19941_27_gram93_left_eq : splitChild? row19941Orientation.signs box19941_27_gram93_run0 0 0 4 11 (62116941193960) false = box19941_27_gram93_left := by decide +kernel

private def box19941_27_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram93_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram93_right : Option (Grid 12) := box19941_27_gram93_rightRows.map Grid.ofRows
private theorem box19941_27_gram93_right_eq : splitChild? row19941Orientation.signs box19941_27_gram93_run0 0 0 4 11 (62116941193960) true = box19941_27_gram93_right := by decide +kernel

private def box19941_27_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram93_left.bind (run row19941Orientation.signs 2 0x71baa1b4))).map Grid.toRows)
private def box19941_27_gram94_run0 : Option (Grid 12) := box19941_27_gram94_run0Rows.map Grid.ofRows
private theorem box19941_27_gram94_run0_eq : (box19941_27_gram93_left.bind (run row19941Orientation.signs 2 0x71baa1b4)) = box19941_27_gram94_run0 := by decide +kernel

private theorem box19941_27_gram94_run : box19941_27_gram93_left.bind (run row19941Orientation.signs 2 0x71baa1b4) = box19941_27_gram94_run0 :=
  box19941_27_gram94_run0_eq

private def box19941_27_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram94_run0 0 0 1 11 (56469131784667) false).map Grid.toRows)
private def box19941_27_gram94_left : Option (Grid 12) := box19941_27_gram94_leftRows.map Grid.ofRows
private theorem box19941_27_gram94_left_eq : splitChild? row19941Orientation.signs box19941_27_gram94_run0 0 0 1 11 (56469131784667) false = box19941_27_gram94_left := by decide +kernel

private def box19941_27_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram94_run0 0 0 1 11 (56469131784667) true).map Grid.toRows)
private def box19941_27_gram94_right : Option (Grid 12) := box19941_27_gram94_rightRows.map Grid.ofRows
private theorem box19941_27_gram94_right_eq : splitChild? row19941Orientation.signs box19941_27_gram94_run0 0 0 1 11 (56469131784667) true = box19941_27_gram94_right := by decide +kernel

private def box19941_27_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram94_left.bind (run row19941Orientation.signs 32 0x8094804390626052653240b1b051923184b091b08490b980635093402130321093b821b5b265609490849062506240b1b051b680b94021303210907660b48694908497642153924350626052653264b1b6715341904161b06370321042b5b26561b460b4918421536052653274b143b1b67163515341703184b064b061b0431074ba71baa1b4b652605254b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_27_gram95_run0 : Option (Grid 12) := box19941_27_gram95_run0Rows.map Grid.ofRows
private theorem box19941_27_gram95_run0_eq : (box19941_27_gram94_left.bind (run row19941Orientation.signs 32 0x8094804390626052653240b1b051923184b091b08490b980635093402130321093b821b5b265609490849062506240b1b051b680b94021303210907660b48694908497642153924350626052653264b1b6715341904161b06370321042b5b26561b460b4918421536052653274b143b1b67163515341703184b064b061b0431074ba71baa1b4b652605254b150b140b1b671b251b731b031)) = box19941_27_gram95_run0 := by decide +kernel

private def box19941_27_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram95_run0.bind (run row19941Orientation.signs 32 0x8094804390626052653240b1b051923184b091b08490b980635093402130321093b821b5b265609490849062506240b1b051b680b94021303210907660b48694908497642153924350626052653264b1b6715341904161b0))).map Grid.toRows)
private def box19941_27_gram95_run32 : Option (Grid 12) := box19941_27_gram95_run32Rows.map Grid.ofRows
private theorem box19941_27_gram95_run32_eq : (box19941_27_gram95_run0.bind (run row19941Orientation.signs 32 0x8094804390626052653240b1b051923184b091b08490b980635093402130321093b821b5b265609490849062506240b1b051b680b94021303210907660b48694908497642153924350626052653264b1b6715341904161b0)) = box19941_27_gram95_run32 := by decide +kernel

private def box19941_27_gram95_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram95_run32.bind (run row19941Orientation.signs 12 0x8094804390626052653240b1b051923184b091b08490b980))).map Grid.toRows)
private def box19941_27_gram95_run64 : Option (Grid 12) := box19941_27_gram95_run64Rows.map Grid.ofRows
private theorem box19941_27_gram95_run64_eq : (box19941_27_gram95_run32.bind (run row19941Orientation.signs 12 0x8094804390626052653240b1b051923184b091b08490b980)) = box19941_27_gram95_run64 := by decide +kernel

private theorem box19941_27_gram95_run : box19941_27_gram94_left.bind (run row19941Orientation.signs 76 0x8094804390626052653240b1b051923184b091b08490b980635093402130321093b821b5b265609490849062506240b1b051b680b94021303210907660b48694908497642153924350626052653264b1b6715341904161b06370321042b5b26561b460b4918421536052653274b143b1b67163515341703184b064b061b0431074ba71baa1b4b652605254b150b140b1b671b251b731b031) = box19941_27_gram95_run64 :=
  run_from_eq row19941Orientation.signs 32 44 0x8094804390626052653240b1b051923184b091b08490b980635093402130321093b821b5b265609490849062506240b1b051b680b94021303210907660b48694908497642153924350626052653264b1b6715341904161b06370321042b5b26561b460b4918421536052653274b143b1b67163515341703184b064b061b0431074ba71baa1b4b652605254b150b140b1b671b251b731b031 box19941_27_gram95_run0_eq (run_from_eq row19941Orientation.signs 32 12 0x8094804390626052653240b1b051923184b091b08490b980635093402130321093b821b5b265609490849062506240b1b051b680b94021303210907660b48694908497642153924350626052653264b1b6715341904161b0 box19941_27_gram95_run32_eq (box19941_27_gram95_run64_eq))

def box19941_27_gram95 : Tree 12 := .close 76 0x8094804390626052653240b1b051923184b091b08490b980635093402130321093b821b5b265609490849062506240b1b051b680b94021303210907660b48694908497642153924350626052653264b1b6715341904161b06370321042b5b26561b460b4918421536052653274b143b1b67163515341703184b064b061b0431074ba71baa1b4b652605254b150b140b1b671b251b731b031
private theorem box19941_27_gram95_checked : box19941_27_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram94_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram95_run (by decide +kernel)

private def box19941_27_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram94_right.bind (run row19941Orientation.signs 18 0x2153a051703164b021306120321071ba60b42153605254b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_27_gram96_run0 : Option (Grid 12) := box19941_27_gram96_run0Rows.map Grid.ofRows
private theorem box19941_27_gram96_run0_eq : (box19941_27_gram94_right.bind (run row19941Orientation.signs 18 0x2153a051703164b021306120321071ba60b42153605254b153b150b140b1b671b731b031)) = box19941_27_gram96_run0 := by decide +kernel

private theorem box19941_27_gram96_run : box19941_27_gram94_right.bind (run row19941Orientation.signs 18 0x2153a051703164b021306120321071ba60b42153605254b153b150b140b1b671b731b031) = box19941_27_gram96_run0 :=
  box19941_27_gram96_run0_eq

private def box19941_27_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram96_run0 0 0 3 11 (-135538463514768) false).map Grid.toRows)
private def box19941_27_gram96_left : Option (Grid 12) := box19941_27_gram96_leftRows.map Grid.ofRows
private theorem box19941_27_gram96_left_eq : splitChild? row19941Orientation.signs box19941_27_gram96_run0 0 0 3 11 (-135538463514768) false = box19941_27_gram96_left := by decide +kernel

private def box19941_27_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram96_run0 0 0 3 11 (-135538463514768) true).map Grid.toRows)
private def box19941_27_gram96_right : Option (Grid 12) := box19941_27_gram96_rightRows.map Grid.ofRows
private theorem box19941_27_gram96_right_eq : splitChild? row19941Orientation.signs box19941_27_gram96_run0 0 0 3 11 (-135538463514768) true = box19941_27_gram96_right := by decide +kernel

private def box19941_27_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram96_left.bind (run row19941Orientation.signs 29 0x8094906292b1b26560b49184b97481738073605250b140b1b671b25184b021306120321074ba60b487b381b380b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_27_gram97_run0 : Option (Grid 12) := box19941_27_gram97_run0Rows.map Grid.ofRows
private theorem box19941_27_gram97_run0_eq : (box19941_27_gram96_left.bind (run row19941Orientation.signs 29 0x8094906292b1b26560b49184b97481738073605250b140b1b671b25184b021306120321074ba60b487b381b380b3b073215353b1b671b731b031)) = box19941_27_gram97_run0 := by decide +kernel

private theorem box19941_27_gram97_run : box19941_27_gram96_left.bind (run row19941Orientation.signs 29 0x8094906292b1b26560b49184b97481738073605250b140b1b671b25184b021306120321074ba60b487b381b380b3b073215353b1b671b731b031) = box19941_27_gram97_run0 :=
  box19941_27_gram97_run0_eq

def box19941_27_gram97 : Tree 12 := .close 29 0x8094906292b1b26560b49184b97481738073605250b140b1b671b25184b021306120321074ba60b487b381b380b3b073215353b1b671b731b031
private theorem box19941_27_gram97_checked : box19941_27_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram97_run (by decide +kernel)

private def box19941_27_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram96_right.bind (run row19941Orientation.signs 29 0xb640b63060b4b05450626052653264b1b6a1b67163b061b063a0637061b4a0b460b4b65260526532a3b150b140b1b671b251b031637021303210))).map Grid.toRows)
private def box19941_27_gram98_run0 : Option (Grid 12) := box19941_27_gram98_run0Rows.map Grid.ofRows
private theorem box19941_27_gram98_run0_eq : (box19941_27_gram96_right.bind (run row19941Orientation.signs 29 0xb640b63060b4b05450626052653264b1b6a1b67163b061b063a0637061b4a0b460b4b65260526532a3b150b140b1b671b251b031637021303210)) = box19941_27_gram98_run0 := by decide +kernel

private theorem box19941_27_gram98_run : box19941_27_gram96_right.bind (run row19941Orientation.signs 29 0xb640b63060b4b05450626052653264b1b6a1b67163b061b063a0637061b4a0b460b4b65260526532a3b150b140b1b671b251b031637021303210) = box19941_27_gram98_run0 :=
  box19941_27_gram98_run0_eq

def box19941_27_gram98 : Tree 12 := .close 29 0xb640b63060b4b05450626052653264b1b6a1b67163b061b063a0637061b4a0b460b4b65260526532a3b150b140b1b671b251b031637021303210
private theorem box19941_27_gram98_checked : box19941_27_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram96_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram98_run (by decide +kernel)

def box19941_27_gram96 : Tree 12 := .split 18 0x2153a051703164b021306120321071ba60b42153605254b153b150b140b1b671b731b031 3 11 (-135538463514768) box19941_27_gram97 box19941_27_gram98
private theorem box19941_27_gram96_checked : box19941_27_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram94_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram96_run box19941_27_gram96_left_eq box19941_27_gram96_right_eq box19941_27_gram97_checked box19941_27_gram98_checked

def box19941_27_gram94 : Tree 12 := .split 2 0x71baa1b4 1 11 (56469131784667) box19941_27_gram95 box19941_27_gram96
private theorem box19941_27_gram94_checked : box19941_27_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram93_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram94_run box19941_27_gram94_left_eq box19941_27_gram94_right_eq box19941_27_gram95_checked box19941_27_gram96_checked

private def box19941_27_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram93_right.bind (run row19941Orientation.signs 6 0xb1a7b74174ba71baa1b474b1))).map Grid.toRows)
private def box19941_27_gram99_run0 : Option (Grid 12) := box19941_27_gram99_run0Rows.map Grid.ofRows
private theorem box19941_27_gram99_run0_eq : (box19941_27_gram93_right.bind (run row19941Orientation.signs 6 0xb1a7b74174ba71baa1b474b1)) = box19941_27_gram99_run0 := by decide +kernel

private theorem box19941_27_gram99_run : box19941_27_gram93_right.bind (run row19941Orientation.signs 6 0xb1a7b74174ba71baa1b474b1) = box19941_27_gram99_run0 :=
  box19941_27_gram99_run0_eq

def box19941_27_gram99 : Tree 12 := .close 6 0xb1a7b74174ba71baa1b474b1
private theorem box19941_27_gram99_checked : box19941_27_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram93_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram99_run (by decide +kernel)

def box19941_27_gram93 : Tree 12 := .split 11 0x653263b8b0737081b671657171ba93b887b381b3b731 4 11 (62116941193960) box19941_27_gram94 box19941_27_gram99
private theorem box19941_27_gram93_checked : box19941_27_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram92_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram93_run box19941_27_gram93_left_eq box19941_27_gram93_right_eq box19941_27_gram94_checked box19941_27_gram99_checked

private def box19941_27_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram92_right.bind (run row19941Orientation.signs 32 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694b6526052653264b160b16351b25161b0b680213061b460b4869460526532635164b061b0b680321086942153b652605265326351b25184b064b061b0213032102153b652605265326032b6716351b2515341803161b02130321081b321536052653243b1b67143b081b0632061205310605250b140b1b031b073708187b381b3))).map Grid.toRows)
private def box19941_27_gram100_run0 : Option (Grid 12) := box19941_27_gram100_run0Rows.map Grid.ofRows
private theorem box19941_27_gram100_run0_eq : (box19941_27_gram92_right.bind (run row19941Orientation.signs 32 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694b6526052653264b160b16351b25161b0b680213061b460b4869460526532635164b061b0b680321086942153b652605265326351b25184b064b061b0213032102153b652605265326032b6716351b2515341803161b02130321081b321536052653243b1b67143b081b0632061205310605250b140b1b031b073708187b381b3)) = box19941_27_gram100_run0 := by decide +kernel

private def box19941_27_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram100_run0.bind (run row19941Orientation.signs 32 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694b6526052653264b160b16351b25161b0b680213061b460b4869460526532635164b061b0b680321086942153b652605265326351b25184b064b061b021303210))).map Grid.toRows)
private def box19941_27_gram100_run32 : Option (Grid 12) := box19941_27_gram100_run32Rows.map Grid.ofRows
private theorem box19941_27_gram100_run32_eq : (box19941_27_gram100_run0.bind (run row19941Orientation.signs 32 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694b6526052653264b160b16351b25161b0b680213061b460b4869460526532635164b061b0b680321086942153b652605265326351b25184b064b061b021303210)) = box19941_27_gram100_run32 := by decide +kernel

private def box19941_27_gram100_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram100_run32.bind (run row19941Orientation.signs 27 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694))).map Grid.toRows)
private def box19941_27_gram100_run64 : Option (Grid 12) := box19941_27_gram100_run64Rows.map Grid.ofRows
private theorem box19941_27_gram100_run64_eq : (box19941_27_gram100_run32.bind (run row19941Orientation.signs 27 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694)) = box19941_27_gram100_run64 := by decide +kernel

private theorem box19941_27_gram100_run : box19941_27_gram92_right.bind (run row19941Orientation.signs 91 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694b6526052653264b160b16351b25161b0b680213061b460b4869460526532635164b061b0b680321086942153b652605265326351b25184b064b061b0213032102153b652605265326032b6716351b2515341803161b02130321081b321536052653243b1b67143b081b0632061205310605250b140b1b031b073708187b381b3) = box19941_27_gram100_run64 :=
  run_from_eq row19941Orientation.signs 32 59 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694b6526052653264b160b16351b25161b0b680213061b460b4869460526532635164b061b0b680321086942153b652605265326351b25184b064b061b0213032102153b652605265326032b6716351b2515341803161b02130321081b321536052653243b1b67143b081b0632061205310605250b140b1b031b073708187b381b3 box19941_27_gram100_run0_eq (run_from_eq row19941Orientation.signs 32 27 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694b6526052653264b160b16351b25161b0b680213061b460b4869460526532635164b061b0b680321086942153b652605265326351b25184b064b061b021303210 box19941_27_gram100_run32_eq (box19941_27_gram100_run64_eq))

def box19941_27_gram100 : Tree 12 := .close 91 0xb640b6306052653260b140b1b6a1b05161b0b68063505310321061b48694215350626052653264b160b1b6a1635161b0b68061b48694b6526052653264b160b16351b25161b0b680213061b460b4869460526532635164b061b0b680321086942153b652605265326351b25184b064b061b0213032102153b652605265326032b6716351b2515341803161b02130321081b321536052653243b1b67143b081b0632061205310605250b140b1b031b073708187b381b3
private theorem box19941_27_gram100_checked : box19941_27_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram100_run (by decide +kernel)

def box19941_27_gram92 : Tree 12 := .split 6 0xa1b4b65254b1b251b051b731 3 11 (-129890654105475) box19941_27_gram93 box19941_27_gram100
private theorem box19941_27_gram92_checked : box19941_27_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram91_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram92_run box19941_27_gram92_left_eq box19941_27_gram92_right_eq box19941_27_gram93_checked box19941_27_gram100_checked

private def box19941_27_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram91_right.bind (run row19941Orientation.signs 7 0x708174baa1b487b381b3b731b031))).map Grid.toRows)
private def box19941_27_gram101_run0 : Option (Grid 12) := box19941_27_gram101_run0Rows.map Grid.ofRows
private theorem box19941_27_gram101_run0_eq : (box19941_27_gram91_right.bind (run row19941Orientation.signs 7 0x708174baa1b487b381b3b731b031)) = box19941_27_gram101_run0 := by decide +kernel

private theorem box19941_27_gram101_run : box19941_27_gram91_right.bind (run row19941Orientation.signs 7 0x708174baa1b487b381b3b731b031) = box19941_27_gram101_run0 :=
  box19941_27_gram101_run0_eq

private def box19941_27_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram101_run0 0 0 3 11 (-129890654105475) false).map Grid.toRows)
private def box19941_27_gram101_left : Option (Grid 12) := box19941_27_gram101_leftRows.map Grid.ofRows
private theorem box19941_27_gram101_left_eq : splitChild? row19941Orientation.signs box19941_27_gram101_run0 0 0 3 11 (-129890654105475) false = box19941_27_gram101_left := by decide +kernel

private def box19941_27_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram101_run0 0 0 3 11 (-129890654105475) true).map Grid.toRows)
private def box19941_27_gram101_right : Option (Grid 12) := box19941_27_gram101_rightRows.map Grid.ofRows
private theorem box19941_27_gram101_right_eq : splitChild? row19941Orientation.signs box19941_27_gram101_run0 0 0 3 11 (-129890654105475) true = box19941_27_gram101_right := by decide +kernel

private def box19941_27_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram101_left.bind (run row19941Orientation.signs 22 0xb6526052653250b1b251321063b88173b07370312130321071ba70b487b381b3b073215353b1b671b731b031))).map Grid.toRows)
private def box19941_27_gram102_run0 : Option (Grid 12) := box19941_27_gram102_run0Rows.map Grid.ofRows
private theorem box19941_27_gram102_run0_eq : (box19941_27_gram101_left.bind (run row19941Orientation.signs 22 0xb6526052653250b1b251321063b88173b07370312130321071ba70b487b381b3b073215353b1b671b731b031)) = box19941_27_gram102_run0 := by decide +kernel

private theorem box19941_27_gram102_run : box19941_27_gram101_left.bind (run row19941Orientation.signs 22 0xb6526052653250b1b251321063b88173b07370312130321071ba70b487b381b3b073215353b1b671b731b031) = box19941_27_gram102_run0 :=
  box19941_27_gram102_run0_eq

private def box19941_27_gram102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram102_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram102_left : Option (Grid 12) := box19941_27_gram102_leftRows.map Grid.ofRows
private theorem box19941_27_gram102_left_eq : splitChild? row19941Orientation.signs box19941_27_gram102_run0 0 0 4 11 (62116941193960) false = box19941_27_gram102_left := by decide +kernel

private def box19941_27_gram102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram102_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram102_right : Option (Grid 12) := box19941_27_gram102_rightRows.map Grid.ofRows
private theorem box19941_27_gram102_right_eq : splitChild? row19941Orientation.signs box19941_27_gram102_run0 0 0 4 11 (62116941193960) true = box19941_27_gram102_right := by decide +kernel

private def box19941_27_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram102_left.bind (run row19941Orientation.signs 32 0x9062b265653292b1b6716370b94061209076b26560b49084b67190416120b6a760b491846532a6b164b19781b67184b06370612060b4918480732153b671703171baa1b461b440b184b064b0))).map Grid.toRows)
private def box19941_27_gram103_run0 : Option (Grid 12) := box19941_27_gram103_run0Rows.map Grid.ofRows
private theorem box19941_27_gram103_run0_eq : (box19941_27_gram102_left.bind (run row19941Orientation.signs 32 0x9062b265653292b1b6716370b94061209076b26560b49084b67190416120b6a760b491846532a6b164b19781b67184b06370612060b4918480732153b671703171baa1b461b440b184b064b0)) = box19941_27_gram103_run0 := by decide +kernel

private def box19941_27_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram103_run0.bind (run row19941Orientation.signs 6 0x9062b265653292b1b6716370))).map Grid.toRows)
private def box19941_27_gram103_run32 : Option (Grid 12) := box19941_27_gram103_run32Rows.map Grid.ofRows
private theorem box19941_27_gram103_run32_eq : (box19941_27_gram103_run0.bind (run row19941Orientation.signs 6 0x9062b265653292b1b6716370)) = box19941_27_gram103_run32 := by decide +kernel

private theorem box19941_27_gram103_run : box19941_27_gram102_left.bind (run row19941Orientation.signs 38 0x9062b265653292b1b6716370b94061209076b26560b49084b67190416120b6a760b491846532a6b164b19781b67184b06370612060b4918480732153b671703171baa1b461b440b184b064b0) = box19941_27_gram103_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x9062b265653292b1b6716370b94061209076b26560b49084b67190416120b6a760b491846532a6b164b19781b67184b06370612060b4918480732153b671703171baa1b461b440b184b064b0 box19941_27_gram103_run0_eq (box19941_27_gram103_run32_eq)

private def box19941_27_gram103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram103_run32 0 0 1 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram103_left : Option (Grid 12) := box19941_27_gram103_leftRows.map Grid.ofRows
private theorem box19941_27_gram103_left_eq : splitChild? row19941Orientation.signs box19941_27_gram103_run32 0 0 1 11 (67764750603253) false = box19941_27_gram103_left := by decide +kernel

private def box19941_27_gram103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram103_run32 0 0 1 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram103_right : Option (Grid 12) := box19941_27_gram103_rightRows.map Grid.ofRows
private theorem box19941_27_gram103_right_eq : splitChild? row19941Orientation.signs box19941_27_gram103_run32 0 0 1 11 (67764750603253) true = box19941_27_gram103_right := by decide +kernel

private def box19941_27_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram103_left.bind (run row19941Orientation.signs 32 0xb84184908130809480739062605292b150b140b1b251703184b0b980b9402130321071bab265a1b460b487b3b07321539062605253b192b150b140b1b671b251b731b031b940))).map Grid.toRows)
private def box19941_27_gram104_run0 : Option (Grid 12) := box19941_27_gram104_run0Rows.map Grid.ofRows
private theorem box19941_27_gram104_run0_eq : (box19941_27_gram103_left.bind (run row19941Orientation.signs 32 0xb84184908130809480739062605292b150b140b1b251703184b0b980b9402130321071bab265a1b460b487b3b07321539062605253b192b150b140b1b671b251b731b031b940)) = box19941_27_gram104_run0 := by decide +kernel

private def box19941_27_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram104_run0.bind (run row19941Orientation.signs 3 0xb84184908130))).map Grid.toRows)
private def box19941_27_gram104_run32 : Option (Grid 12) := box19941_27_gram104_run32Rows.map Grid.ofRows
private theorem box19941_27_gram104_run32_eq : (box19941_27_gram104_run0.bind (run row19941Orientation.signs 3 0xb84184908130)) = box19941_27_gram104_run32 := by decide +kernel

private theorem box19941_27_gram104_run : box19941_27_gram103_left.bind (run row19941Orientation.signs 35 0xb84184908130809480739062605292b150b140b1b251703184b0b980b9402130321071bab265a1b460b487b3b07321539062605253b192b150b140b1b671b251b731b031b940) = box19941_27_gram104_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb84184908130809480739062605292b150b140b1b251703184b0b980b9402130321071bab265a1b460b487b3b07321539062605253b192b150b140b1b671b251b731b031b940 box19941_27_gram104_run0_eq (box19941_27_gram104_run32_eq)

def box19941_27_gram104 : Tree 12 := .close 35 0xb84184908130809480739062605292b150b140b1b251703184b0b980b9402130321071bab265a1b460b487b3b07321539062605253b192b150b140b1b671b251b731b031b940
private theorem box19941_27_gram104_checked : box19941_27_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram103_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram104_run (by decide +kernel)

private def box19941_27_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram103_right.bind (run row19941Orientation.signs 17 0x809480739062605292b150b140b1b981b940b26560b4918487b381b3b671b731b031))).map Grid.toRows)
private def box19941_27_gram105_run0 : Option (Grid 12) := box19941_27_gram105_run0Rows.map Grid.ofRows
private theorem box19941_27_gram105_run0_eq : (box19941_27_gram103_right.bind (run row19941Orientation.signs 17 0x809480739062605292b150b140b1b981b940b26560b4918487b381b3b671b731b031)) = box19941_27_gram105_run0 := by decide +kernel

private theorem box19941_27_gram105_run : box19941_27_gram103_right.bind (run row19941Orientation.signs 17 0x809480739062605292b150b140b1b981b940b26560b4918487b381b3b671b731b031) = box19941_27_gram105_run0 :=
  box19941_27_gram105_run0_eq

def box19941_27_gram105 : Tree 12 := .close 17 0x809480739062605292b150b140b1b981b940b26560b4918487b381b3b671b731b031
private theorem box19941_27_gram105_checked : box19941_27_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram103_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram105_run (by decide +kernel)

def box19941_27_gram103 : Tree 12 := .split 38 0x9062b265653292b1b6716370b94061209076b26560b49084b67190416120b6a760b491846532a6b164b19781b67184b06370612060b4918480732153b671703171baa1b461b440b184b064b0 1 11 (67764750603253) box19941_27_gram104 box19941_27_gram105
private theorem box19941_27_gram103_checked : box19941_27_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram102_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram103_run box19941_27_gram103_left_eq box19941_27_gram103_right_eq box19941_27_gram104_checked box19941_27_gram105_checked

private def box19941_27_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram102_right.bind (run row19941Orientation.signs 32 0xb6a1b691a671b98061a79076976575b461b495a49084a974a67495749174a964b07380736052653274b164b190b150b1b671b7417541904184b06370617074bab6a797b461b460b49184b97487b3b0738073a6b164b1b7a1b671b741703184b0612074ba71baa5b4a1b461b460b464b154b140b1b6716120))).map Grid.toRows)
private def box19941_27_gram106_run0 : Option (Grid 12) := box19941_27_gram106_run0Rows.map Grid.ofRows
private theorem box19941_27_gram106_run0_eq : (box19941_27_gram102_right.bind (run row19941Orientation.signs 32 0xb6a1b691a671b98061a79076976575b461b495a49084a974a67495749174a964b07380736052653274b164b190b150b1b671b7417541904184b06370617074bab6a797b461b460b49184b97487b3b0738073a6b164b1b7a1b671b741703184b0612074ba71baa5b4a1b461b460b464b154b140b1b6716120)) = box19941_27_gram106_run0 := by decide +kernel

private def box19941_27_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram106_run0.bind (run row19941Orientation.signs 28 0xb6a1b691a671b98061a79076976575b461b495a49084a974a67495749174a964b07380736052653274b164b190b150b1b671b74175419041))).map Grid.toRows)
private def box19941_27_gram106_run32 : Option (Grid 12) := box19941_27_gram106_run32Rows.map Grid.ofRows
private theorem box19941_27_gram106_run32_eq : (box19941_27_gram106_run0.bind (run row19941Orientation.signs 28 0xb6a1b691a671b98061a79076976575b461b495a49084a974a67495749174a964b07380736052653274b164b190b150b1b671b74175419041)) = box19941_27_gram106_run32 := by decide +kernel

private theorem box19941_27_gram106_run : box19941_27_gram102_right.bind (run row19941Orientation.signs 60 0xb6a1b691a671b98061a79076976575b461b495a49084a974a67495749174a964b07380736052653274b164b190b150b1b671b7417541904184b06370617074bab6a797b461b460b49184b97487b3b0738073a6b164b1b7a1b671b741703184b0612074ba71baa5b4a1b461b460b464b154b140b1b6716120) = box19941_27_gram106_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0xb6a1b691a671b98061a79076976575b461b495a49084a974a67495749174a964b07380736052653274b164b190b150b1b671b7417541904184b06370617074bab6a797b461b460b49184b97487b3b0738073a6b164b1b7a1b671b741703184b0612074ba71baa5b4a1b461b460b464b154b140b1b6716120 box19941_27_gram106_run0_eq (box19941_27_gram106_run32_eq)

def box19941_27_gram106 : Tree 12 := .close 60 0xb6a1b691a671b98061a79076976575b461b495a49084a974a67495749174a964b07380736052653274b164b190b150b1b671b7417541904184b06370617074bab6a797b461b460b49184b97487b3b0738073a6b164b1b7a1b671b741703184b0612074ba71baa5b4a1b461b460b464b154b140b1b6716120
private theorem box19941_27_gram106_checked : box19941_27_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram102_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram106_run (by decide +kernel)

def box19941_27_gram102 : Tree 12 := .split 22 0xb6526052653250b1b251321063b88173b07370312130321071ba70b487b381b3b073215353b1b671b731b031 4 11 (62116941193960) box19941_27_gram103 box19941_27_gram106
private theorem box19941_27_gram102_checked : box19941_27_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram101_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram102_run box19941_27_gram102_left_eq box19941_27_gram102_right_eq box19941_27_gram103_checked box19941_27_gram106_checked

private def box19941_27_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram101_right.bind (run row19941Orientation.signs 8 0x65716120605250b1b073708187b381b3))).map Grid.toRows)
private def box19941_27_gram107_run0 : Option (Grid 12) := box19941_27_gram107_run0Rows.map Grid.ofRows
private theorem box19941_27_gram107_run0_eq : (box19941_27_gram101_right.bind (run row19941Orientation.signs 8 0x65716120605250b1b073708187b381b3)) = box19941_27_gram107_run0 := by decide +kernel

private theorem box19941_27_gram107_run : box19941_27_gram101_right.bind (run row19941Orientation.signs 8 0x65716120605250b1b073708187b381b3) = box19941_27_gram107_run0 :=
  box19941_27_gram107_run0_eq

private def box19941_27_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram107_run0 0 0 4 11 (62116941193960) false).map Grid.toRows)
private def box19941_27_gram107_left : Option (Grid 12) := box19941_27_gram107_leftRows.map Grid.ofRows
private theorem box19941_27_gram107_left_eq : splitChild? row19941Orientation.signs box19941_27_gram107_run0 0 0 4 11 (62116941193960) false = box19941_27_gram107_left := by decide +kernel

private def box19941_27_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram107_run0 0 0 4 11 (62116941193960) true).map Grid.toRows)
private def box19941_27_gram107_right : Option (Grid 12) := box19941_27_gram107_rightRows.map Grid.ofRows
private theorem box19941_27_gram107_right_eq : splitChild? row19941Orientation.signs box19941_27_gram107_run0 0 0 4 11 (62116941193960) true = box19941_27_gram107_right := by decide +kernel

private def box19941_27_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram107_left.bind (run row19941Orientation.signs 6 0x653263207031708171baa1b4))).map Grid.toRows)
private def box19941_27_gram108_run0 : Option (Grid 12) := box19941_27_gram108_run0Rows.map Grid.ofRows
private theorem box19941_27_gram108_run0_eq : (box19941_27_gram107_left.bind (run row19941Orientation.signs 6 0x653263207031708171baa1b4)) = box19941_27_gram108_run0 := by decide +kernel

private theorem box19941_27_gram108_run : box19941_27_gram107_left.bind (run row19941Orientation.signs 6 0x653263207031708171baa1b4) = box19941_27_gram108_run0 :=
  box19941_27_gram108_run0_eq

private def box19941_27_gram108_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram108_run0 0 0 1 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram108_left : Option (Grid 12) := box19941_27_gram108_leftRows.map Grid.ofRows
private theorem box19941_27_gram108_left_eq : splitChild? row19941Orientation.signs box19941_27_gram108_run0 0 0 1 11 (67764750603253) false = box19941_27_gram108_left := by decide +kernel

private def box19941_27_gram108_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram108_run0 0 0 1 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram108_right : Option (Grid 12) := box19941_27_gram108_rightRows.map Grid.ofRows
private theorem box19941_27_gram108_right_eq : splitChild? row19941Orientation.signs box19941_27_gram108_run0 0 0 1 11 (67764750603253) true = box19941_27_gram108_right := by decide +kernel

private def box19941_27_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram108_left.bind (run row19941Orientation.signs 21 0x5062654060b460526532b671635164b061b071baa1b4b652605254b150b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_27_gram109_run0 : Option (Grid 12) := box19941_27_gram109_run0Rows.map Grid.ofRows
private theorem box19941_27_gram109_run0_eq : (box19941_27_gram108_left.bind (run row19941Orientation.signs 21 0x5062654060b460526532b671635164b061b071baa1b4b652605254b150b140b1b671b251b051b731b031)) = box19941_27_gram109_run0 := by decide +kernel

private theorem box19941_27_gram109_run : box19941_27_gram108_left.bind (run row19941Orientation.signs 21 0x5062654060b460526532b671635164b061b071baa1b4b652605254b150b140b1b671b251b051b731b031) = box19941_27_gram109_run0 :=
  box19941_27_gram109_run0_eq

def box19941_27_gram109 : Tree 12 := .close 21 0x5062654060b460526532b671635164b061b071baa1b4b652605254b150b140b1b671b251b051b731b031
private theorem box19941_27_gram109_checked : box19941_27_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram108_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram109_run (by decide +kernel)

private def box19941_27_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram108_right.bind (run row19941Orientation.signs 31 0x869464b1b6a761b4b671a630612060b46532b671a05184b064b06320612060b481736052a5b1a3b150b140b1b67171baa1b4b073b65254b1b251b051b731))).map Grid.toRows)
private def box19941_27_gram110_run0 : Option (Grid 12) := box19941_27_gram110_run0Rows.map Grid.ofRows
private theorem box19941_27_gram110_run0_eq : (box19941_27_gram108_right.bind (run row19941Orientation.signs 31 0x869464b1b6a761b4b671a630612060b46532b671a05184b064b06320612060b481736052a5b1a3b150b140b1b67171baa1b4b073b65254b1b251b051b731)) = box19941_27_gram110_run0 := by decide +kernel

private theorem box19941_27_gram110_run : box19941_27_gram108_right.bind (run row19941Orientation.signs 31 0x869464b1b6a761b4b671a630612060b46532b671a05184b064b06320612060b481736052a5b1a3b150b140b1b67171baa1b4b073b65254b1b251b051b731) = box19941_27_gram110_run0 :=
  box19941_27_gram110_run0_eq

private def box19941_27_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram110_run0 0 0 3 11 (-124242844696182) false).map Grid.toRows)
private def box19941_27_gram110_left : Option (Grid 12) := box19941_27_gram110_leftRows.map Grid.ofRows
private theorem box19941_27_gram110_left_eq : splitChild? row19941Orientation.signs box19941_27_gram110_run0 0 0 3 11 (-124242844696182) false = box19941_27_gram110_left := by decide +kernel

private def box19941_27_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram110_run0 0 0 3 11 (-124242844696182) true).map Grid.toRows)
private def box19941_27_gram110_right : Option (Grid 12) := box19941_27_gram110_rightRows.map Grid.ofRows
private theorem box19941_27_gram110_right_eq : splitChild? row19941Orientation.signs box19941_27_gram110_run0 0 0 3 11 (-124242844696182) true = box19941_27_gram110_right := by decide +kernel

private def box19941_27_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram110_left.bind (run row19941Orientation.signs 32 0xb8418490813080949084906292b184b0b980b9409076b26560b4918481738073605250b140b19781b6719041703184b0612071ba60b4918487b381b380b3b073b671b731b031))).map Grid.toRows)
private def box19941_27_gram111_run0 : Option (Grid 12) := box19941_27_gram111_run0Rows.map Grid.ofRows
private theorem box19941_27_gram111_run0_eq : (box19941_27_gram110_left.bind (run row19941Orientation.signs 32 0xb8418490813080949084906292b184b0b980b9409076b26560b4918481738073605250b140b19781b6719041703184b0612071ba60b4918487b381b380b3b073b671b731b031)) = box19941_27_gram111_run0 := by decide +kernel

private def box19941_27_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram111_run0.bind (run row19941Orientation.signs 3 0xb84184908130))).map Grid.toRows)
private def box19941_27_gram111_run32 : Option (Grid 12) := box19941_27_gram111_run32Rows.map Grid.ofRows
private theorem box19941_27_gram111_run32_eq : (box19941_27_gram111_run0.bind (run row19941Orientation.signs 3 0xb84184908130)) = box19941_27_gram111_run32 := by decide +kernel

private theorem box19941_27_gram111_run : box19941_27_gram110_left.bind (run row19941Orientation.signs 35 0xb8418490813080949084906292b184b0b980b9409076b26560b4918481738073605250b140b19781b6719041703184b0612071ba60b4918487b381b380b3b073b671b731b031) = box19941_27_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 3 0xb8418490813080949084906292b184b0b980b9409076b26560b4918481738073605250b140b19781b6719041703184b0612071ba60b4918487b381b380b3b073b671b731b031 box19941_27_gram111_run0_eq (box19941_27_gram111_run32_eq)

def box19941_27_gram111 : Tree 12 := .close 35 0xb8418490813080949084906292b184b0b980b9409076b26560b4918481738073605250b140b19781b6719041703184b0612071ba60b4918487b381b380b3b073b671b731b031
private theorem box19941_27_gram111_checked : box19941_27_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram111_run (by decide +kernel)

private def box19941_27_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram110_right.bind (run row19941Orientation.signs 22 0xb064b654b0545062605264b1b6a1b67161b0b6a0b680a63065206320a0b460b480b36052a3b150b140b1b031))).map Grid.toRows)
private def box19941_27_gram112_run0 : Option (Grid 12) := box19941_27_gram112_run0Rows.map Grid.ofRows
private theorem box19941_27_gram112_run0_eq : (box19941_27_gram110_right.bind (run row19941Orientation.signs 22 0xb064b654b0545062605264b1b6a1b67161b0b6a0b680a63065206320a0b460b480b36052a3b150b140b1b031)) = box19941_27_gram112_run0 := by decide +kernel

private theorem box19941_27_gram112_run : box19941_27_gram110_right.bind (run row19941Orientation.signs 22 0xb064b654b0545062605264b1b6a1b67161b0b6a0b680a63065206320a0b460b480b36052a3b150b140b1b031) = box19941_27_gram112_run0 :=
  box19941_27_gram112_run0_eq

def box19941_27_gram112 : Tree 12 := .close 22 0xb064b654b0545062605264b1b6a1b67161b0b6a0b680a63065206320a0b460b480b36052a3b150b140b1b031
private theorem box19941_27_gram112_checked : box19941_27_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram110_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram112_run (by decide +kernel)

def box19941_27_gram110 : Tree 12 := .split 31 0x869464b1b6a761b4b671a630612060b46532b671a05184b064b06320612060b481736052a5b1a3b150b140b1b67171baa1b4b073b65254b1b251b051b731 3 11 (-124242844696182) box19941_27_gram111 box19941_27_gram112
private theorem box19941_27_gram110_checked : box19941_27_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram108_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram110_run box19941_27_gram110_left_eq box19941_27_gram110_right_eq box19941_27_gram111_checked box19941_27_gram112_checked

def box19941_27_gram108 : Tree 12 := .split 6 0x653263207031708171baa1b4 1 11 (67764750603253) box19941_27_gram109 box19941_27_gram110
private theorem box19941_27_gram108_checked : box19941_27_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram107_left = true :=
  Tree.checkToFrom_split_eq box19941_27_gram108_run box19941_27_gram108_left_eq box19941_27_gram108_right_eq box19941_27_gram109_checked box19941_27_gram110_checked

private def box19941_27_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram107_right.bind (run row19941Orientation.signs 16 0xa67161526532637061756052653250b16370b073703175ba71baa5b4a1b454b1))).map Grid.toRows)
private def box19941_27_gram113_run0 : Option (Grid 12) := box19941_27_gram113_run0Rows.map Grid.ofRows
private theorem box19941_27_gram113_run0_eq : (box19941_27_gram107_right.bind (run row19941Orientation.signs 16 0xa67161526532637061756052653250b16370b073703175ba71baa5b4a1b454b1)) = box19941_27_gram113_run0 := by decide +kernel

private theorem box19941_27_gram113_run : box19941_27_gram107_right.bind (run row19941Orientation.signs 16 0xa67161526532637061756052653250b16370b073703175ba71baa5b4a1b454b1) = box19941_27_gram113_run0 :=
  box19941_27_gram113_run0_eq

private def box19941_27_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram113_run0 0 0 1 11 (67764750603253) false).map Grid.toRows)
private def box19941_27_gram113_left : Option (Grid 12) := box19941_27_gram113_leftRows.map Grid.ofRows
private theorem box19941_27_gram113_left_eq : splitChild? row19941Orientation.signs box19941_27_gram113_run0 0 0 1 11 (67764750603253) false = box19941_27_gram113_left := by decide +kernel

private def box19941_27_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_27_gram113_run0 0 0 1 11 (67764750603253) true).map Grid.toRows)
private def box19941_27_gram113_right : Option (Grid 12) := box19941_27_gram113_rightRows.map Grid.ofRows
private theorem box19941_27_gram113_right_eq : splitChild? row19941Orientation.signs box19941_27_gram113_run0 0 0 1 11 (67764750603253) true = box19941_27_gram113_right := by decide +kernel

private def box19941_27_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram113_left.bind (run row19941Orientation.signs 22 0xb640b63060b460526532b6a1b67164b061b0637071baa1b460b4b652605250b140b1b671b251b051b731b031))).map Grid.toRows)
private def box19941_27_gram114_run0 : Option (Grid 12) := box19941_27_gram114_run0Rows.map Grid.ofRows
private theorem box19941_27_gram114_run0_eq : (box19941_27_gram113_left.bind (run row19941Orientation.signs 22 0xb640b63060b460526532b6a1b67164b061b0637071baa1b460b4b652605250b140b1b671b251b051b731b031)) = box19941_27_gram114_run0 := by decide +kernel

private theorem box19941_27_gram114_run : box19941_27_gram113_left.bind (run row19941Orientation.signs 22 0xb640b63060b460526532b6a1b67164b061b0637071baa1b460b4b652605250b140b1b671b251b051b731b031) = box19941_27_gram114_run0 :=
  box19941_27_gram114_run0_eq

def box19941_27_gram114 : Tree 12 := .close 22 0xb640b63060b460526532b6a1b67164b061b0637071baa1b460b4b652605250b140b1b671b251b051b731b031
private theorem box19941_27_gram114_checked : box19941_27_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram113_left = true :=
  Tree.checkToFrom_close_eq box19941_27_gram114_run (by decide +kernel)

private def box19941_27_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram113_right.bind (run row19941Orientation.signs 32 0x605265b1b6a1a67161b460b4b6546152653264b140b1b6a1b05163702130321021b5b26561b460b4b65450626152653264b1b6a16071637061702130321021b5b26561b460b4b654653264b1b6a1637061b460b4a653b671615260526532a3b150b140b1703164b0637071baa1b460b4b073b652605254b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_27_gram115_run0 : Option (Grid 12) := box19941_27_gram115_run0Rows.map Grid.ofRows
private theorem box19941_27_gram115_run0_eq : (box19941_27_gram113_right.bind (run row19941Orientation.signs 32 0x605265b1b6a1a67161b460b4b6546152653264b140b1b6a1b05163702130321021b5b26561b460b4b65450626152653264b1b6a16071637061702130321021b5b26561b460b4b654653264b1b6a1637061b460b4a653b671615260526532a3b150b140b1703164b0637071baa1b460b4b073b652605254b150b140b1b671b251b051b731)) = box19941_27_gram115_run0 := by decide +kernel

private def box19941_27_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram115_run0.bind (run row19941Orientation.signs 32 0x605265b1b6a1a67161b460b4b6546152653264b140b1b6a1b05163702130321021b5b26561b460b4b65450626152653264b1b6a16071637061702130321021b5b26561b4))).map Grid.toRows)
private def box19941_27_gram115_run32 : Option (Grid 12) := box19941_27_gram115_run32Rows.map Grid.ofRows
private theorem box19941_27_gram115_run32_eq : (box19941_27_gram115_run0.bind (run row19941Orientation.signs 32 0x605265b1b6a1a67161b460b4b6546152653264b140b1b6a1b05163702130321021b5b26561b460b4b65450626152653264b1b6a16071637061702130321021b5b26561b4)) = box19941_27_gram115_run32 := by decide +kernel

private def box19941_27_gram115_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_27_gram115_run32.bind (run row19941Orientation.signs 2 0x605265b1))).map Grid.toRows)
private def box19941_27_gram115_run64 : Option (Grid 12) := box19941_27_gram115_run64Rows.map Grid.ofRows
private theorem box19941_27_gram115_run64_eq : (box19941_27_gram115_run32.bind (run row19941Orientation.signs 2 0x605265b1)) = box19941_27_gram115_run64 := by decide +kernel

private theorem box19941_27_gram115_run : box19941_27_gram113_right.bind (run row19941Orientation.signs 66 0x605265b1b6a1a67161b460b4b6546152653264b140b1b6a1b05163702130321021b5b26561b460b4b65450626152653264b1b6a16071637061702130321021b5b26561b460b4b654653264b1b6a1637061b460b4a653b671615260526532a3b150b140b1703164b0637071baa1b460b4b073b652605254b150b140b1b671b251b051b731) = box19941_27_gram115_run64 :=
  run_from_eq row19941Orientation.signs 32 34 0x605265b1b6a1a67161b460b4b6546152653264b140b1b6a1b05163702130321021b5b26561b460b4b65450626152653264b1b6a16071637061702130321021b5b26561b460b4b654653264b1b6a1637061b460b4a653b671615260526532a3b150b140b1703164b0637071baa1b460b4b073b652605254b150b140b1b671b251b051b731 box19941_27_gram115_run0_eq (run_from_eq row19941Orientation.signs 32 2 0x605265b1b6a1a67161b460b4b6546152653264b140b1b6a1b05163702130321021b5b26561b460b4b65450626152653264b1b6a16071637061702130321021b5b26561b4 box19941_27_gram115_run32_eq (box19941_27_gram115_run64_eq))

def box19941_27_gram115 : Tree 12 := .close 66 0x605265b1b6a1a67161b460b4b6546152653264b140b1b6a1b05163702130321021b5b26561b460b4b65450626152653264b1b6a16071637061702130321021b5b26561b460b4b654653264b1b6a1637061b460b4a653b671615260526532a3b150b140b1703164b0637071baa1b460b4b073b652605254b150b140b1b671b251b051b731
private theorem box19941_27_gram115_checked : box19941_27_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram113_right = true :=
  Tree.checkToFrom_close_eq box19941_27_gram115_run (by decide +kernel)

def box19941_27_gram113 : Tree 12 := .split 16 0xa67161526532637061756052653250b16370b073703175ba71baa5b4a1b454b1 1 11 (67764750603253) box19941_27_gram114 box19941_27_gram115
private theorem box19941_27_gram113_checked : box19941_27_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram107_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram113_run box19941_27_gram113_left_eq box19941_27_gram113_right_eq box19941_27_gram114_checked box19941_27_gram115_checked

def box19941_27_gram107 : Tree 12 := .split 8 0x65716120605250b1b073708187b381b3 4 11 (62116941193960) box19941_27_gram108 box19941_27_gram113
private theorem box19941_27_gram107_checked : box19941_27_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram101_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram107_run box19941_27_gram107_left_eq box19941_27_gram107_right_eq box19941_27_gram108_checked box19941_27_gram113_checked

def box19941_27_gram101 : Tree 12 := .split 7 0x708174baa1b487b381b3b731b031 3 11 (-129890654105475) box19941_27_gram102 box19941_27_gram107
private theorem box19941_27_gram101_checked : box19941_27_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram91_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram101_run box19941_27_gram101_left_eq box19941_27_gram101_right_eq box19941_27_gram102_checked box19941_27_gram107_checked

def box19941_27_gram91 : Tree 12 := .split 0 0x0 1 11 (62116941193960) box19941_27_gram92 box19941_27_gram101
theorem box19941_27_gram91_checked : box19941_27_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_27_gram57_right = true :=
  Tree.checkToFrom_split_eq box19941_27_gram91_run box19941_27_gram91_left_eq box19941_27_gram91_right_eq box19941_27_gram92_checked box19941_27_gram101_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
