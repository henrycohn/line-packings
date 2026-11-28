module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box25.Bounds

/-! # Gram checks for row 19941 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_25_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram74_left.bind (run row19941Orientation.signs 9 0xb073708171838173615393b887b381b3b731))).map Grid.toRows)
private def box19941_25_gram75_run0 : Option (Grid 12) := box19941_25_gram75_run0Rows.map Grid.ofRows
private theorem box19941_25_gram75_run0_eq : (box19941_25_gram74_left.bind (run row19941Orientation.signs 9 0xb073708171838173615393b887b381b3b731)) = box19941_25_gram75_run0 := by decide +kernel

private theorem box19941_25_gram75_run : box19941_25_gram74_left.bind (run row19941Orientation.signs 9 0xb073708171838173615393b887b381b3b731) = box19941_25_gram75_run0 :=
  box19941_25_gram75_run0_eq

private def box19941_25_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram75_run0 0 0 1 11 (61157902896870) false).map Grid.toRows)
private def box19941_25_gram75_left : Option (Grid 12) := box19941_25_gram75_leftRows.map Grid.ofRows
private theorem box19941_25_gram75_left_eq : splitChild? row19941Orientation.signs box19941_25_gram75_run0 0 0 1 11 (61157902896870) false = box19941_25_gram75_left := by decide +kernel

private def box19941_25_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram75_run0 0 0 1 11 (61157902896870) true).map Grid.toRows)
private def box19941_25_gram75_right : Option (Grid 12) := box19941_25_gram75_rightRows.map Grid.ofRows
private theorem box19941_25_gram75_right_eq : splitChild? row19941Orientation.signs box19941_25_gram75_run0 0 0 1 11 (61157902896870) true = box19941_25_gram75_right := by decide +kernel

private def box19941_25_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram75_left.bind (run row19941Orientation.signs 9 0x6532657163206120b652605250b1b251b031))).map Grid.toRows)
private def box19941_25_gram76_run0 : Option (Grid 12) := box19941_25_gram76_run0Rows.map Grid.ofRows
private theorem box19941_25_gram76_run0_eq : (box19941_25_gram75_left.bind (run row19941Orientation.signs 9 0x6532657163206120b652605250b1b251b031)) = box19941_25_gram76_run0 := by decide +kernel

private theorem box19941_25_gram76_run : box19941_25_gram75_left.bind (run row19941Orientation.signs 9 0x6532657163206120b652605250b1b251b031) = box19941_25_gram76_run0 :=
  box19941_25_gram76_run0_eq

private def box19941_25_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram76_run0 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram76_left : Option (Grid 12) := box19941_25_gram76_leftRows.map Grid.ofRows
private theorem box19941_25_gram76_left_eq : splitChild? row19941Orientation.signs box19941_25_gram76_run0 0 0 4 11 (38475957199675) false = box19941_25_gram76_left := by decide +kernel

private def box19941_25_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram76_run0 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram76_right : Option (Grid 12) := box19941_25_gram76_rightRows.map Grid.ofRows
private theorem box19941_25_gram76_right_eq : splitChild? row19941Orientation.signs box19941_25_gram76_run0 0 0 4 11 (38475957199675) true = box19941_25_gram76_right := by decide +kernel

private def box19941_25_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram76_left.bind (run row19941Orientation.signs 7 0x95a4b67175ba43baa9b4a5b454b1))).map Grid.toRows)
private def box19941_25_gram77_run0 : Option (Grid 12) := box19941_25_gram77_run0Rows.map Grid.ofRows
private theorem box19941_25_gram77_run0_eq : (box19941_25_gram76_left.bind (run row19941Orientation.signs 7 0x95a4b67175ba43baa9b4a5b454b1)) = box19941_25_gram77_run0 := by decide +kernel

private theorem box19941_25_gram77_run : box19941_25_gram76_left.bind (run row19941Orientation.signs 7 0x95a4b67175ba43baa9b4a5b454b1) = box19941_25_gram77_run0 :=
  box19941_25_gram77_run0_eq

private def box19941_25_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram77_run0 0 0 3 11 (-134874226412756) false).map Grid.toRows)
private def box19941_25_gram77_left : Option (Grid 12) := box19941_25_gram77_leftRows.map Grid.ofRows
private theorem box19941_25_gram77_left_eq : splitChild? row19941Orientation.signs box19941_25_gram77_run0 0 0 3 11 (-134874226412756) false = box19941_25_gram77_left := by decide +kernel

private def box19941_25_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram77_run0 0 0 3 11 (-134874226412756) true).map Grid.toRows)
private def box19941_25_gram77_right : Option (Grid 12) := box19941_25_gram77_rightRows.map Grid.ofRows
private theorem box19941_25_gram77_right_eq : splitChild? row19941Orientation.signs box19941_25_gram77_run0 0 0 3 11 (-134874226412756) true = box19941_25_gram77_right := by decide +kernel

private def box19941_25_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram77_left.bind (run row19941Orientation.signs 17 0x6120904164b060b4918484b08173605250b140b187b381b3b07370b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram78_run0 : Option (Grid 12) := box19941_25_gram78_run0Rows.map Grid.ofRows
private theorem box19941_25_gram78_run0_eq : (box19941_25_gram77_left.bind (run row19941Orientation.signs 17 0x6120904164b060b4918484b08173605250b140b187b381b3b07370b1b671b731b031)) = box19941_25_gram78_run0 := by decide +kernel

private theorem box19941_25_gram78_run : box19941_25_gram77_left.bind (run row19941Orientation.signs 17 0x6120904164b060b4918484b08173605250b140b187b381b3b07370b1b671b731b031) = box19941_25_gram78_run0 :=
  box19941_25_gram78_run0_eq

private def box19941_25_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram78_run0 0 0 1 11 (55487416472571) false).map Grid.toRows)
private def box19941_25_gram78_left : Option (Grid 12) := box19941_25_gram78_leftRows.map Grid.ofRows
private theorem box19941_25_gram78_left_eq : splitChild? row19941Orientation.signs box19941_25_gram78_run0 0 0 1 11 (55487416472571) false = box19941_25_gram78_left := by decide +kernel

private def box19941_25_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram78_run0 0 0 1 11 (55487416472571) true).map Grid.toRows)
private def box19941_25_gram78_right : Option (Grid 12) := box19941_25_gram78_rightRows.map Grid.ofRows
private theorem box19941_25_gram78_right_eq : splitChild? row19941Orientation.signs box19941_25_gram78_run0 0 0 1 11 (55487416472571) true = box19941_25_gram78_right := by decide +kernel

private def box19941_25_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram78_left.bind (run row19941Orientation.signs 31 0x90649062605265326351923164b061b0b6802130321060b4869493849184908484b381b380b32153b6526052653263b153b143b150b140b1b671b251b031))).map Grid.toRows)
private def box19941_25_gram79_run0 : Option (Grid 12) := box19941_25_gram79_run0Rows.map Grid.ofRows
private theorem box19941_25_gram79_run0_eq : (box19941_25_gram78_left.bind (run row19941Orientation.signs 31 0x90649062605265326351923164b061b0b6802130321060b4869493849184908484b381b380b32153b6526052653263b153b143b150b140b1b671b251b031)) = box19941_25_gram79_run0 := by decide +kernel

private theorem box19941_25_gram79_run : box19941_25_gram78_left.bind (run row19941Orientation.signs 31 0x90649062605265326351923164b061b0b6802130321060b4869493849184908484b381b380b32153b6526052653263b153b143b150b140b1b671b251b031) = box19941_25_gram79_run0 :=
  box19941_25_gram79_run0_eq

def box19941_25_gram79 : Tree 12 := .close 31 0x90649062605265326351923164b061b0b6802130321060b4869493849184908484b381b380b32153b6526052653263b153b143b150b140b1b671b251b031
private theorem box19941_25_gram79_checked : box19941_25_gram79.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram78_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram79_run (by decide +kernel)

private def box19941_25_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram78_right.bind (run row19941Orientation.signs 28 0x80949062927197617261612061b460b4918471832153b6529781b671b25184b021306120321087b381b32153605253b150b140b1b731b031))).map Grid.toRows)
private def box19941_25_gram80_run0 : Option (Grid 12) := box19941_25_gram80_run0Rows.map Grid.ofRows
private theorem box19941_25_gram80_run0_eq : (box19941_25_gram78_right.bind (run row19941Orientation.signs 28 0x80949062927197617261612061b460b4918471832153b6529781b671b25184b021306120321087b381b32153605253b150b140b1b731b031)) = box19941_25_gram80_run0 := by decide +kernel

private theorem box19941_25_gram80_run : box19941_25_gram78_right.bind (run row19941Orientation.signs 28 0x80949062927197617261612061b460b4918471832153b6529781b671b25184b021306120321087b381b32153605253b150b140b1b731b031) = box19941_25_gram80_run0 :=
  box19941_25_gram80_run0_eq

def box19941_25_gram80 : Tree 12 := .close 28 0x80949062927197617261612061b460b4918471832153b6529781b671b25184b021306120321087b381b32153605253b150b140b1b731b031
private theorem box19941_25_gram80_checked : box19941_25_gram80.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram78_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram80_run (by decide +kernel)

def box19941_25_gram78 : Tree 12 := .split 17 0x6120904164b060b4918484b08173605250b140b187b381b3b07370b1b671b731b031 1 11 (55487416472571) box19941_25_gram79 box19941_25_gram80
private theorem box19941_25_gram78_checked : box19941_25_gram78.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram77_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram78_run box19941_25_gram78_left_eq box19941_25_gram78_right_eq box19941_25_gram79_checked box19941_25_gram80_checked

private def box19941_25_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram77_right.bind (run row19941Orientation.signs 32 0x809480b390626052b051923121306520321093b860b421535062b680b94021303210907660b486949184908497532153954360526532b67163515341904184b064b081b061b0918484b381b3605243b150b140b1b031))).map Grid.toRows)
private def box19941_25_gram81_run0 : Option (Grid 12) := box19941_25_gram81_run0Rows.map Grid.ofRows
private theorem box19941_25_gram81_run0_eq : (box19941_25_gram77_right.bind (run row19941Orientation.signs 32 0x809480b390626052b051923121306520321093b860b421535062b680b94021303210907660b486949184908497532153954360526532b67163515341904184b064b081b061b0918484b381b3605243b150b140b1b031)) = box19941_25_gram81_run0 := by decide +kernel

private def box19941_25_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram81_run0.bind (run row19941Orientation.signs 11 0x809480b390626052b051923121306520321093b860b4))).map Grid.toRows)
private def box19941_25_gram81_run32 : Option (Grid 12) := box19941_25_gram81_run32Rows.map Grid.ofRows
private theorem box19941_25_gram81_run32_eq : (box19941_25_gram81_run0.bind (run row19941Orientation.signs 11 0x809480b390626052b051923121306520321093b860b4)) = box19941_25_gram81_run32 := by decide +kernel

private theorem box19941_25_gram81_run : box19941_25_gram77_right.bind (run row19941Orientation.signs 43 0x809480b390626052b051923121306520321093b860b421535062b680b94021303210907660b486949184908497532153954360526532b67163515341904184b064b081b061b0918484b381b3605243b150b140b1b031) = box19941_25_gram81_run32 :=
  run_from_eq row19941Orientation.signs 32 11 0x809480b390626052b051923121306520321093b860b421535062b680b94021303210907660b486949184908497532153954360526532b67163515341904184b064b081b061b0918484b381b3605243b150b140b1b031 box19941_25_gram81_run0_eq (box19941_25_gram81_run32_eq)

def box19941_25_gram81 : Tree 12 := .close 43 0x809480b390626052b051923121306520321093b860b421535062b680b94021303210907660b486949184908497532153954360526532b67163515341904184b064b081b061b0918484b381b3605243b150b140b1b031
private theorem box19941_25_gram81_checked : box19941_25_gram81.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram77_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram81_run (by decide +kernel)

def box19941_25_gram77 : Tree 12 := .split 7 0x95a4b67175ba43baa9b4a5b454b1 3 11 (-134874226412756) box19941_25_gram78 box19941_25_gram81
private theorem box19941_25_gram77_checked : box19941_25_gram77.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram76_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram77_run box19941_25_gram77_left_eq box19941_25_gram77_right_eq box19941_25_gram78_checked box19941_25_gram81_checked

private def box19941_25_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram76_right.bind (run row19941Orientation.signs 4 0xb671a051a1b454b1))).map Grid.toRows)
private def box19941_25_gram82_run0 : Option (Grid 12) := box19941_25_gram82_run0Rows.map Grid.ofRows
private theorem box19941_25_gram82_run0_eq : (box19941_25_gram76_right.bind (run row19941Orientation.signs 4 0xb671a051a1b454b1)) = box19941_25_gram82_run0 := by decide +kernel

private theorem box19941_25_gram82_run : box19941_25_gram76_right.bind (run row19941Orientation.signs 4 0xb671a051a1b454b1) = box19941_25_gram82_run0 :=
  box19941_25_gram82_run0_eq

private def box19941_25_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram82_run0 0 0 3 11 (-134874226412756) false).map Grid.toRows)
private def box19941_25_gram82_left : Option (Grid 12) := box19941_25_gram82_leftRows.map Grid.ofRows
private theorem box19941_25_gram82_left_eq : splitChild? row19941Orientation.signs box19941_25_gram82_run0 0 0 3 11 (-134874226412756) false = box19941_25_gram82_left := by decide +kernel

private def box19941_25_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram82_run0 0 0 3 11 (-134874226412756) true).map Grid.toRows)
private def box19941_25_gram82_right : Option (Grid 12) := box19941_25_gram82_rightRows.map Grid.ofRows
private theorem box19941_25_gram82_right_eq : splitChild? row19941Orientation.signs box19941_25_gram82_run0 0 0 3 11 (-134874226412756) true = box19941_25_gram82_right := by decide +kernel

private def box19941_25_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram82_left.bind (run row19941Orientation.signs 15 0x9041918484b071838173605250b140b187b381b3b073a0b170b1b731b031))).map Grid.toRows)
private def box19941_25_gram83_run0 : Option (Grid 12) := box19941_25_gram83_run0Rows.map Grid.ofRows
private theorem box19941_25_gram83_run0_eq : (box19941_25_gram82_left.bind (run row19941Orientation.signs 15 0x9041918484b071838173605250b140b187b381b3b073a0b170b1b731b031)) = box19941_25_gram83_run0 := by decide +kernel

private theorem box19941_25_gram83_run : box19941_25_gram82_left.bind (run row19941Orientation.signs 15 0x9041918484b071838173605250b140b187b381b3b073a0b170b1b731b031) = box19941_25_gram83_run0 :=
  box19941_25_gram83_run0_eq

private def box19941_25_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram83_run0 0 0 4 11 (44146443623974) false).map Grid.toRows)
private def box19941_25_gram83_left : Option (Grid 12) := box19941_25_gram83_leftRows.map Grid.ofRows
private theorem box19941_25_gram83_left_eq : splitChild? row19941Orientation.signs box19941_25_gram83_run0 0 0 4 11 (44146443623974) false = box19941_25_gram83_left := by decide +kernel

private def box19941_25_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram83_run0 0 0 4 11 (44146443623974) true).map Grid.toRows)
private def box19941_25_gram83_right : Option (Grid 12) := box19941_25_gram83_rightRows.map Grid.ofRows
private theorem box19941_25_gram83_right_eq : splitChild? row19941Orientation.signs box19941_25_gram83_run0 0 0 4 11 (44146443623974) true = box19941_25_gram83_right := by decide +kernel

private def box19941_25_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram83_left.bind (run row19941Orientation.signs 26 0x61b460b492a1b6808694918464b184b0612061b460b480a364b1b671612060b4a8b3a253a3b1b671a2b5a9b4a5b4a1b4a0b440b1))).map Grid.toRows)
private def box19941_25_gram84_run0 : Option (Grid 12) := box19941_25_gram84_run0Rows.map Grid.ofRows
private theorem box19941_25_gram84_run0_eq : (box19941_25_gram83_left.bind (run row19941Orientation.signs 26 0x61b460b492a1b6808694918464b184b0612061b460b480a364b1b671612060b4a8b3a253a3b1b671a2b5a9b4a5b4a1b4a0b440b1)) = box19941_25_gram84_run0 := by decide +kernel

private theorem box19941_25_gram84_run : box19941_25_gram83_left.bind (run row19941Orientation.signs 26 0x61b460b492a1b6808694918464b184b0612061b460b480a364b1b671612060b4a8b3a253a3b1b671a2b5a9b4a5b4a1b4a0b440b1) = box19941_25_gram84_run0 :=
  box19941_25_gram84_run0_eq

private def box19941_25_gram84_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram84_run0 0 0 1 11 (55487416472571) false).map Grid.toRows)
private def box19941_25_gram84_left : Option (Grid 12) := box19941_25_gram84_leftRows.map Grid.ofRows
private theorem box19941_25_gram84_left_eq : splitChild? row19941Orientation.signs box19941_25_gram84_run0 0 0 1 11 (55487416472571) false = box19941_25_gram84_left := by decide +kernel

private def box19941_25_gram84_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram84_run0 0 0 1 11 (55487416472571) true).map Grid.toRows)
private def box19941_25_gram84_right : Option (Grid 12) := box19941_25_gram84_rightRows.map Grid.ofRows
private theorem box19941_25_gram84_right_eq : splitChild? row19941Orientation.signs box19941_25_gram84_run0 0 0 1 11 (55487416472571) true = box19941_25_gram84_right := by decide +kernel

private def box19941_25_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram84_left.bind (run row19941Orientation.signs 21 0x60526540642042b5b26560b45062b6526052653254b163b153b160b150b140b1b671b251b731b0316120))).map Grid.toRows)
private def box19941_25_gram85_run0 : Option (Grid 12) := box19941_25_gram85_run0Rows.map Grid.ofRows
private theorem box19941_25_gram85_run0_eq : (box19941_25_gram84_left.bind (run row19941Orientation.signs 21 0x60526540642042b5b26560b45062b6526052653254b163b153b160b150b140b1b671b251b731b0316120)) = box19941_25_gram85_run0 := by decide +kernel

private theorem box19941_25_gram85_run : box19941_25_gram84_left.bind (run row19941Orientation.signs 21 0x60526540642042b5b26560b45062b6526052653254b163b153b160b150b140b1b671b251b731b0316120) = box19941_25_gram85_run0 :=
  box19941_25_gram85_run0_eq

def box19941_25_gram85 : Tree 12 := .close 21 0x60526540642042b5b26560b45062b6526052653254b163b153b160b150b140b1b671b251b731b0316120
private theorem box19941_25_gram85_checked : box19941_25_gram85.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram84_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram85_run (by decide +kernel)

private def box19941_25_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram84_right.bind (run row19941Orientation.signs 20 0x8094906292b1b981b25184b0b980b9409184908481b380a3215390626052a3b153b1a0b150b1b031))).map Grid.toRows)
private def box19941_25_gram86_run0 : Option (Grid 12) := box19941_25_gram86_run0Rows.map Grid.ofRows
private theorem box19941_25_gram86_run0_eq : (box19941_25_gram84_right.bind (run row19941Orientation.signs 20 0x8094906292b1b981b25184b0b980b9409184908481b380a3215390626052a3b153b1a0b150b1b031)) = box19941_25_gram86_run0 := by decide +kernel

private theorem box19941_25_gram86_run : box19941_25_gram84_right.bind (run row19941Orientation.signs 20 0x8094906292b1b981b25184b0b980b9409184908481b380a3215390626052a3b153b1a0b150b1b031) = box19941_25_gram86_run0 :=
  box19941_25_gram86_run0_eq

def box19941_25_gram86 : Tree 12 := .close 20 0x8094906292b1b981b25184b0b980b9409184908481b380a3215390626052a3b153b1a0b150b1b031
private theorem box19941_25_gram86_checked : box19941_25_gram86.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram84_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram86_run (by decide +kernel)

def box19941_25_gram84 : Tree 12 := .split 26 0x61b460b492a1b6808694918464b184b0612061b460b480a364b1b671612060b4a8b3a253a3b1b671a2b5a9b4a5b4a1b4a0b440b1 1 11 (55487416472571) box19941_25_gram85 box19941_25_gram86
private theorem box19941_25_gram84_checked : box19941_25_gram84.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram83_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram84_run box19941_25_gram84_left_eq box19941_25_gram84_right_eq box19941_25_gram85_checked box19941_25_gram86_checked

private def box19941_25_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram83_right.bind (run row19941Orientation.signs 25 0x84b0612061b460b480a392a1b671a940612060b491849084a8b3a253a3b1b67171baa2b5a9b4a5b4a1b4a0b454b140b184b0))).map Grid.toRows)
private def box19941_25_gram87_run0 : Option (Grid 12) := box19941_25_gram87_run0Rows.map Grid.ofRows
private theorem box19941_25_gram87_run0_eq : (box19941_25_gram83_right.bind (run row19941Orientation.signs 25 0x84b0612061b460b480a392a1b671a940612060b491849084a8b3a253a3b1b67171baa2b5a9b4a5b4a1b4a0b454b140b184b0)) = box19941_25_gram87_run0 := by decide +kernel

private theorem box19941_25_gram87_run : box19941_25_gram83_right.bind (run row19941Orientation.signs 25 0x84b0612061b460b480a392a1b671a940612060b491849084a8b3a253a3b1b67171baa2b5a9b4a5b4a1b4a0b454b140b184b0) = box19941_25_gram87_run0 :=
  box19941_25_gram87_run0_eq

private def box19941_25_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram87_run0 0 0 1 11 (55487416472571) false).map Grid.toRows)
private def box19941_25_gram87_left : Option (Grid 12) := box19941_25_gram87_leftRows.map Grid.ofRows
private theorem box19941_25_gram87_left_eq : splitChild? row19941Orientation.signs box19941_25_gram87_run0 0 0 1 11 (55487416472571) false = box19941_25_gram87_left := by decide +kernel

private def box19941_25_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram87_run0 0 0 1 11 (55487416472571) true).map Grid.toRows)
private def box19941_25_gram87_right : Option (Grid 12) := box19941_25_gram87_rightRows.map Grid.ofRows
private theorem box19941_25_gram87_right_eq : splitChild? row19941Orientation.signs box19941_25_gram87_run0 0 0 1 11 (55487416472571) true = box19941_25_gram87_right := by decide +kernel

private def box19941_25_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram87_left.bind (run row19941Orientation.signs 18 0x60526540642042b5b26560b45062b6526052653254b163b160b150b140b1b671b251b031))).map Grid.toRows)
private def box19941_25_gram88_run0 : Option (Grid 12) := box19941_25_gram88_run0Rows.map Grid.ofRows
private theorem box19941_25_gram88_run0_eq : (box19941_25_gram87_left.bind (run row19941Orientation.signs 18 0x60526540642042b5b26560b45062b6526052653254b163b160b150b140b1b671b251b031)) = box19941_25_gram88_run0 := by decide +kernel

private theorem box19941_25_gram88_run : box19941_25_gram87_left.bind (run row19941Orientation.signs 18 0x60526540642042b5b26560b45062b6526052653254b163b160b150b140b1b671b251b031) = box19941_25_gram88_run0 :=
  box19941_25_gram88_run0_eq

def box19941_25_gram88 : Tree 12 := .close 18 0x60526540642042b5b26560b45062b6526052653254b163b160b150b140b1b671b251b031
private theorem box19941_25_gram88_checked : box19941_25_gram88.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram87_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram88_run (by decide +kernel)

private def box19941_25_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram87_right.bind (run row19941Orientation.signs 32 0xb84184908130809480739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b073215390626052653264b163b153b150b140b1b671b731b031))).map Grid.toRows)
private def box19941_25_gram89_run0 : Option (Grid 12) := box19941_25_gram89_run0Rows.map Grid.ofRows
private theorem box19941_25_gram89_run0_eq : (box19941_25_gram87_right.bind (run row19941Orientation.signs 32 0xb84184908130809480739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b073215390626052653264b163b153b150b140b1b671b731b031)) = box19941_25_gram89_run0 := by decide +kernel

private def box19941_25_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram89_run0.bind (run row19941Orientation.signs 5 0xb8418490813080948073))).map Grid.toRows)
private def box19941_25_gram89_run32 : Option (Grid 12) := box19941_25_gram89_run32Rows.map Grid.ofRows
private theorem box19941_25_gram89_run32_eq : (box19941_25_gram89_run0.bind (run row19941Orientation.signs 5 0xb8418490813080948073)) = box19941_25_gram89_run32 := by decide +kernel

private theorem box19941_25_gram89_run : box19941_25_gram87_right.bind (run row19941Orientation.signs 37 0xb84184908130809480739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b073215390626052653264b163b153b150b140b1b671b731b031) = box19941_25_gram89_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0xb84184908130809480739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b073215390626052653264b163b153b150b140b1b671b731b031 box19941_25_gram89_run0_eq (box19941_25_gram89_run32_eq)

def box19941_25_gram89 : Tree 12 := .close 37 0xb84184908130809480739062605292b150b140b1b251703184b0b9402130321071bab26560b49184908487b381b380b3b073215390626052653264b163b153b150b140b1b671b731b031
private theorem box19941_25_gram89_checked : box19941_25_gram89.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram87_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram89_run (by decide +kernel)

def box19941_25_gram87 : Tree 12 := .split 25 0x84b0612061b460b480a392a1b671a940612060b491849084a8b3a253a3b1b67171baa2b5a9b4a5b4a1b4a0b454b140b184b0 1 11 (55487416472571) box19941_25_gram88 box19941_25_gram89
private theorem box19941_25_gram87_checked : box19941_25_gram87.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram83_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram87_run box19941_25_gram87_left_eq box19941_25_gram87_right_eq box19941_25_gram88_checked box19941_25_gram89_checked

def box19941_25_gram83 : Tree 12 := .split 15 0x9041918484b071838173605250b140b187b381b3b073a0b170b1b731b031 4 11 (44146443623974) box19941_25_gram84 box19941_25_gram87
private theorem box19941_25_gram83_checked : box19941_25_gram83.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram82_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram83_run box19941_25_gram83_left_eq box19941_25_gram83_right_eq box19941_25_gram84_checked box19941_25_gram87_checked

private def box19941_25_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram82_right.bind (run row19941Orientation.signs 29 0x6052654060b4b054506260526532635161b0b68060b4869464b0b680869484b36052653243b1635184b064b061b0431080b3605250b140b1b031))).map Grid.toRows)
private def box19941_25_gram90_run0 : Option (Grid 12) := box19941_25_gram90_run0Rows.map Grid.ofRows
private theorem box19941_25_gram90_run0_eq : (box19941_25_gram82_right.bind (run row19941Orientation.signs 29 0x6052654060b4b054506260526532635161b0b68060b4869464b0b680869484b36052653243b1635184b064b061b0431080b3605250b140b1b031)) = box19941_25_gram90_run0 := by decide +kernel

private theorem box19941_25_gram90_run : box19941_25_gram82_right.bind (run row19941Orientation.signs 29 0x6052654060b4b054506260526532635161b0b68060b4869464b0b680869484b36052653243b1635184b064b061b0431080b3605250b140b1b031) = box19941_25_gram90_run0 :=
  box19941_25_gram90_run0_eq

def box19941_25_gram90 : Tree 12 := .close 29 0x6052654060b4b054506260526532635161b0b68060b4869464b0b680869484b36052653243b1635184b064b061b0431080b3605250b140b1b031
private theorem box19941_25_gram90_checked : box19941_25_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram82_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram90_run (by decide +kernel)

def box19941_25_gram82 : Tree 12 := .split 4 0xb671a051a1b454b1 3 11 (-134874226412756) box19941_25_gram83 box19941_25_gram90
private theorem box19941_25_gram82_checked : box19941_25_gram82.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram76_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram82_run box19941_25_gram82_left_eq box19941_25_gram82_right_eq box19941_25_gram83_checked box19941_25_gram90_checked

def box19941_25_gram76 : Tree 12 := .split 9 0x6532657163206120b652605250b1b251b031 4 11 (38475957199675) box19941_25_gram77 box19941_25_gram82
private theorem box19941_25_gram76_checked : box19941_25_gram76.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram75_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram76_run box19941_25_gram76_left_eq box19941_25_gram76_right_eq box19941_25_gram77_checked box19941_25_gram82_checked

private def box19941_25_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram75_right.bind (run row19941Orientation.signs 10 0x718381b3b07365b2b65270b1b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram91_run0 : Option (Grid 12) := box19941_25_gram91_run0Rows.map Grid.ofRows
private theorem box19941_25_gram91_run0_eq : (box19941_25_gram75_right.bind (run row19941Orientation.signs 10 0x718381b3b07365b2b65270b1b671b251b731b031)) = box19941_25_gram91_run0 := by decide +kernel

private theorem box19941_25_gram91_run : box19941_25_gram75_right.bind (run row19941Orientation.signs 10 0x718381b3b07365b2b65270b1b671b251b731b031) = box19941_25_gram91_run0 :=
  box19941_25_gram91_run0_eq

private def box19941_25_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram91_run0 0 0 4 11 (38475957199675) false).map Grid.toRows)
private def box19941_25_gram91_left : Option (Grid 12) := box19941_25_gram91_leftRows.map Grid.ofRows
private theorem box19941_25_gram91_left_eq : splitChild? row19941Orientation.signs box19941_25_gram91_run0 0 0 4 11 (38475957199675) false = box19941_25_gram91_left := by decide +kernel

private def box19941_25_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram91_run0 0 0 4 11 (38475957199675) true).map Grid.toRows)
private def box19941_25_gram91_right : Option (Grid 12) := box19941_25_gram91_rightRows.map Grid.ofRows
private theorem box19941_25_gram91_right_eq : splitChild? row19941Orientation.signs box19941_25_gram91_run0 0 0 4 11 (38475957199675) true = box19941_25_gram91_right := by decide +kernel

private def box19941_25_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram91_left.bind (run row19941Orientation.signs 32 0xb6a760b4a67164b06120b6a760b49781b671a67184b064b0612060b4918480a36052653250b1904184b064b0a0b4918480a3b073a043403184b021306320321043baa8b3b7a387a32153a3415341403143baa3b4a1b4a0b454b143b1))).map Grid.toRows)
private def box19941_25_gram92_run0 : Option (Grid 12) := box19941_25_gram92_run0Rows.map Grid.ofRows
private theorem box19941_25_gram92_run0_eq : (box19941_25_gram91_left.bind (run row19941Orientation.signs 32 0xb6a760b4a67164b06120b6a760b49781b671a67184b064b0612060b4918480a36052653250b1904184b064b0a0b4918480a3b073a043403184b021306320321043baa8b3b7a387a32153a3415341403143baa3b4a1b4a0b454b143b1)) = box19941_25_gram92_run0 := by decide +kernel

private def box19941_25_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram92_run0.bind (run row19941Orientation.signs 14 0xb6a760b4a67164b06120b6a760b49781b671a67184b064b0612060b4))).map Grid.toRows)
private def box19941_25_gram92_run32 : Option (Grid 12) := box19941_25_gram92_run32Rows.map Grid.ofRows
private theorem box19941_25_gram92_run32_eq : (box19941_25_gram92_run0.bind (run row19941Orientation.signs 14 0xb6a760b4a67164b06120b6a760b49781b671a67184b064b0612060b4)) = box19941_25_gram92_run32 := by decide +kernel

private theorem box19941_25_gram92_run : box19941_25_gram91_left.bind (run row19941Orientation.signs 46 0xb6a760b4a67164b06120b6a760b49781b671a67184b064b0612060b4918480a36052653250b1904184b064b0a0b4918480a3b073a043403184b021306320321043baa8b3b7a387a32153a3415341403143baa3b4a1b4a0b454b143b1) = box19941_25_gram92_run32 :=
  run_from_eq row19941Orientation.signs 32 14 0xb6a760b4a67164b06120b6a760b49781b671a67184b064b0612060b4918480a36052653250b1904184b064b0a0b4918480a3b073a043403184b021306320321043baa8b3b7a387a32153a3415341403143baa3b4a1b4a0b454b143b1 box19941_25_gram92_run0_eq (box19941_25_gram92_run32_eq)

private def box19941_25_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram92_run32 0 0 1 11 (66828389321169) false).map Grid.toRows)
private def box19941_25_gram92_left : Option (Grid 12) := box19941_25_gram92_leftRows.map Grid.ofRows
private theorem box19941_25_gram92_left_eq : splitChild? row19941Orientation.signs box19941_25_gram92_run32 0 0 1 11 (66828389321169) false = box19941_25_gram92_left := by decide +kernel

private def box19941_25_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram92_run32 0 0 1 11 (66828389321169) true).map Grid.toRows)
private def box19941_25_gram92_right : Option (Grid 12) := box19941_25_gram92_rightRows.map Grid.ofRows
private theorem box19941_25_gram92_right_eq : splitChild? row19941Orientation.signs box19941_25_gram92_run32 0 0 1 11 (66828389321169) true = box19941_25_gram92_right := by decide +kernel

private def box19941_25_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram92_left.bind (run row19941Orientation.signs 32 0x8094906292b1b9809062b2519231b940213032109076b26560b493849184908480a32153a341534184b064b021306520321080a32153a0435062b652605254b153b143b150b1b671b251b031))).map Grid.toRows)
private def box19941_25_gram93_run0 : Option (Grid 12) := box19941_25_gram93_run0Rows.map Grid.ofRows
private theorem box19941_25_gram93_run0_eq : (box19941_25_gram92_left.bind (run row19941Orientation.signs 32 0x8094906292b1b9809062b2519231b940213032109076b26560b493849184908480a32153a341534184b064b021306520321080a32153a0435062b652605254b153b143b150b1b671b251b031)) = box19941_25_gram93_run0 := by decide +kernel

private def box19941_25_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram93_run0.bind (run row19941Orientation.signs 6 0x8094906292b1b9809062b251))).map Grid.toRows)
private def box19941_25_gram93_run32 : Option (Grid 12) := box19941_25_gram93_run32Rows.map Grid.ofRows
private theorem box19941_25_gram93_run32_eq : (box19941_25_gram93_run0.bind (run row19941Orientation.signs 6 0x8094906292b1b9809062b251)) = box19941_25_gram93_run32 := by decide +kernel

private theorem box19941_25_gram93_run : box19941_25_gram92_left.bind (run row19941Orientation.signs 38 0x8094906292b1b9809062b2519231b940213032109076b26560b493849184908480a32153a341534184b064b021306520321080a32153a0435062b652605254b153b143b150b1b671b251b031) = box19941_25_gram93_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x8094906292b1b9809062b2519231b940213032109076b26560b493849184908480a32153a341534184b064b021306520321080a32153a0435062b652605254b153b143b150b1b671b251b031 box19941_25_gram93_run0_eq (box19941_25_gram93_run32_eq)

def box19941_25_gram93 : Tree 12 := .close 38 0x8094906292b1b9809062b2519231b940213032109076b26560b493849184908480a32153a341534184b064b021306520321080a32153a0435062b652605254b153b143b150b1b671b251b031
private theorem box19941_25_gram93_checked : box19941_25_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram92_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram93_run (by decide +kernel)

private def box19941_25_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram92_right.bind (run row19941Orientation.signs 32 0x908480a39062605292b1b981b251a051a541a3415041403184b0b980b9402130321043ba9076b265a5b4a1b460b491849084a8b3a1b381b3a0b380a3b0732153a0436052653254b1a3b163b153b143b150b140b1b671b341b731b03164b0213061203210))).map Grid.toRows)
private def box19941_25_gram94_run0 : Option (Grid 12) := box19941_25_gram94_run0Rows.map Grid.ofRows
private theorem box19941_25_gram94_run0_eq : (box19941_25_gram92_right.bind (run row19941Orientation.signs 32 0x908480a39062605292b1b981b251a051a541a3415041403184b0b980b9402130321043ba9076b265a5b4a1b460b491849084a8b3a1b381b3a0b380a3b0732153a0436052653254b1a3b163b153b143b150b140b1b671b341b731b03164b0213061203210)) = box19941_25_gram94_run0 := by decide +kernel

private def box19941_25_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram94_run0.bind (run row19941Orientation.signs 18 0x908480a39062605292b1b981b251a051a541a3415041403184b0b980b9402130321043ba))).map Grid.toRows)
private def box19941_25_gram94_run32 : Option (Grid 12) := box19941_25_gram94_run32Rows.map Grid.ofRows
private theorem box19941_25_gram94_run32_eq : (box19941_25_gram94_run0.bind (run row19941Orientation.signs 18 0x908480a39062605292b1b981b251a051a541a3415041403184b0b980b9402130321043ba)) = box19941_25_gram94_run32 := by decide +kernel

private theorem box19941_25_gram94_run : box19941_25_gram92_right.bind (run row19941Orientation.signs 50 0x908480a39062605292b1b981b251a051a541a3415041403184b0b980b9402130321043ba9076b265a5b4a1b460b491849084a8b3a1b381b3a0b380a3b0732153a0436052653254b1a3b163b153b143b150b140b1b671b341b731b03164b0213061203210) = box19941_25_gram94_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0x908480a39062605292b1b981b251a051a541a3415041403184b0b980b9402130321043ba9076b265a5b4a1b460b491849084a8b3a1b381b3a0b380a3b0732153a0436052653254b1a3b163b153b143b150b140b1b671b341b731b03164b0213061203210 box19941_25_gram94_run0_eq (box19941_25_gram94_run32_eq)

def box19941_25_gram94 : Tree 12 := .close 50 0x908480a39062605292b1b981b251a051a541a3415041403184b0b980b9402130321043ba9076b265a5b4a1b460b491849084a8b3a1b381b3a0b380a3b0732153a0436052653254b1a3b163b153b143b150b140b1b671b341b731b03164b0213061203210
private theorem box19941_25_gram94_checked : box19941_25_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram92_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram94_run (by decide +kernel)

def box19941_25_gram92 : Tree 12 := .split 46 0xb6a760b4a67164b06120b6a760b49781b671a67184b064b0612060b4918480a36052653250b1904184b064b0a0b4918480a3b073a043403184b021306320321043baa8b3b7a387a32153a3415341403143baa3b4a1b4a0b454b143b1 1 11 (66828389321169) box19941_25_gram93 box19941_25_gram94
private theorem box19941_25_gram92_checked : box19941_25_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram91_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram92_run box19941_25_gram92_left_eq box19941_25_gram92_right_eq box19941_25_gram93_checked box19941_25_gram94_checked

private def box19941_25_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram91_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_25_gram95_run0 : Option (Grid 12) := box19941_25_gram95_run0Rows.map Grid.ofRows
private theorem box19941_25_gram95_run0_eq : (box19941_25_gram91_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_25_gram95_run0 := by decide +kernel

private theorem box19941_25_gram95_run : box19941_25_gram91_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_25_gram95_run0 :=
  box19941_25_gram95_run0_eq

private def box19941_25_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram95_run0 0 0 1 11 (66828389321169) false).map Grid.toRows)
private def box19941_25_gram95_left : Option (Grid 12) := box19941_25_gram95_leftRows.map Grid.ofRows
private theorem box19941_25_gram95_left_eq : splitChild? row19941Orientation.signs box19941_25_gram95_run0 0 0 1 11 (66828389321169) false = box19941_25_gram95_left := by decide +kernel

private def box19941_25_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram95_run0 0 0 1 11 (66828389321169) true).map Grid.toRows)
private def box19941_25_gram95_right : Option (Grid 12) := box19941_25_gram95_rightRows.map Grid.ofRows
private theorem box19941_25_gram95_right_eq : splitChild? row19941Orientation.signs box19941_25_gram95_run0 0 0 1 11 (66828389321169) true = box19941_25_gram95_right := by decide +kernel

private def box19941_25_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram95_left.bind (run row19941Orientation.signs 32 0x80a321535062b0512130321061b460b42153506264b1b6716120321060b42153b671213061203210b6a7a0519041a63021306320321061b4a0b460b4918421536052a5b164b150b140b1b671a05184b02130652061203210a1b460b4a8b3b0732153b6526052a5b1a3b153b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_25_gram96_run0 : Option (Grid 12) := box19941_25_gram96_run0Rows.map Grid.ofRows
private theorem box19941_25_gram96_run0_eq : (box19941_25_gram95_left.bind (run row19941Orientation.signs 32 0x80a321535062b0512130321061b460b42153506264b1b6716120321060b42153b671213061203210b6a7a0519041a63021306320321061b4a0b460b4918421536052a5b164b150b140b1b671a05184b02130652061203210a1b460b4a8b3b0732153b6526052a5b1a3b153b150b140b1b671b251b731b031)) = box19941_25_gram96_run0 := by decide +kernel

private def box19941_25_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram96_run0.bind (run row19941Orientation.signs 28 0x80a321535062b0512130321061b460b42153506264b1b6716120321060b42153b671213061203210b6a7a0519041a63021306320321061b4))).map Grid.toRows)
private def box19941_25_gram96_run32 : Option (Grid 12) := box19941_25_gram96_run32Rows.map Grid.ofRows
private theorem box19941_25_gram96_run32_eq : (box19941_25_gram96_run0.bind (run row19941Orientation.signs 28 0x80a321535062b0512130321061b460b42153506264b1b6716120321060b42153b671213061203210b6a7a0519041a63021306320321061b4)) = box19941_25_gram96_run32 := by decide +kernel

private theorem box19941_25_gram96_run : box19941_25_gram95_left.bind (run row19941Orientation.signs 60 0x80a321535062b0512130321061b460b42153506264b1b6716120321060b42153b671213061203210b6a7a0519041a63021306320321061b4a0b460b4918421536052a5b164b150b140b1b671a05184b02130652061203210a1b460b4a8b3b0732153b6526052a5b1a3b153b150b140b1b671b251b731b031) = box19941_25_gram96_run32 :=
  run_from_eq row19941Orientation.signs 32 28 0x80a321535062b0512130321061b460b42153506264b1b6716120321060b42153b671213061203210b6a7a0519041a63021306320321061b4a0b460b4918421536052a5b164b150b140b1b671a05184b02130652061203210a1b460b4a8b3b0732153b6526052a5b1a3b153b150b140b1b671b251b731b031 box19941_25_gram96_run0_eq (box19941_25_gram96_run32_eq)

private def box19941_25_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram96_run32 0 0 3 11 (-134874226412756) false).map Grid.toRows)
private def box19941_25_gram96_left : Option (Grid 12) := box19941_25_gram96_leftRows.map Grid.ofRows
private theorem box19941_25_gram96_left_eq : splitChild? row19941Orientation.signs box19941_25_gram96_run32 0 0 3 11 (-134874226412756) false = box19941_25_gram96_left := by decide +kernel

private def box19941_25_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_25_gram96_run32 0 0 3 11 (-134874226412756) true).map Grid.toRows)
private def box19941_25_gram96_right : Option (Grid 12) := box19941_25_gram96_rightRows.map Grid.ofRows
private theorem box19941_25_gram96_right_eq : splitChild? row19941Orientation.signs box19941_25_gram96_run32 0 0 3 11 (-134874226412756) true = box19941_25_gram96_right := by decide +kernel

private def box19941_25_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram96_left.bind (run row19941Orientation.signs 14 0x8094906292b1b981b9409076b2659184908481b380b39781b03184b0))).map Grid.toRows)
private def box19941_25_gram97_run0 : Option (Grid 12) := box19941_25_gram97_run0Rows.map Grid.ofRows
private theorem box19941_25_gram97_run0_eq : (box19941_25_gram96_left.bind (run row19941Orientation.signs 14 0x8094906292b1b981b9409076b2659184908481b380b39781b03184b0)) = box19941_25_gram97_run0 := by decide +kernel

private theorem box19941_25_gram97_run : box19941_25_gram96_left.bind (run row19941Orientation.signs 14 0x8094906292b1b981b9409076b2659184908481b380b39781b03184b0) = box19941_25_gram97_run0 :=
  box19941_25_gram97_run0_eq

def box19941_25_gram97 : Tree 12 := .close 14 0x8094906292b1b981b9409076b2659184908481b380b39781b03184b0
private theorem box19941_25_gram97_checked : box19941_25_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_25_gram97_run (by decide +kernel)

private def box19941_25_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram96_right.bind (run row19941Orientation.signs 32 0x908480a3906292b1a0b1b251b05184b08490b980b9402130321021b5b26560b4918480a39062506292b1a0b1b051a05184b064b0b680b940b6a79076b26560b486949184908470b380a3817350626052653263b150b140b1978184b064b0b680a630213061203210a0b460b486949184a8b387b381b380a3b073215364b1a3b1b671b251b05184b0213061203210))).map Grid.toRows)
private def box19941_25_gram98_run0 : Option (Grid 12) := box19941_25_gram98_run0Rows.map Grid.ofRows
private theorem box19941_25_gram98_run0_eq : (box19941_25_gram96_right.bind (run row19941Orientation.signs 32 0x908480a3906292b1a0b1b251b05184b08490b980b9402130321021b5b26560b4918480a39062506292b1a0b1b051a05184b064b0b680b940b6a79076b26560b486949184908470b380a3817350626052653263b150b140b1978184b064b0b680a630213061203210a0b460b486949184a8b387b381b380a3b073215364b1a3b1b671b251b05184b0213061203210)) = box19941_25_gram98_run0 := by decide +kernel

private def box19941_25_gram98_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram98_run0.bind (run row19941Orientation.signs 32 0x908480a3906292b1a0b1b251b05184b08490b980b9402130321021b5b26560b4918480a39062506292b1a0b1b051a05184b064b0b680b940b6a79076b26560b486949184908470b380a381735062))).map Grid.toRows)
private def box19941_25_gram98_run32 : Option (Grid 12) := box19941_25_gram98_run32Rows.map Grid.ofRows
private theorem box19941_25_gram98_run32_eq : (box19941_25_gram98_run0.bind (run row19941Orientation.signs 32 0x908480a3906292b1a0b1b251b05184b08490b980b9402130321021b5b26560b4918480a39062506292b1a0b1b051a05184b064b0b680b940b6a79076b26560b486949184908470b380a381735062)) = box19941_25_gram98_run32 := by decide +kernel

private def box19941_25_gram98_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram98_run32.bind (run row19941Orientation.signs 7 0x908480a3906292b1a0b1b251b051))).map Grid.toRows)
private def box19941_25_gram98_run64 : Option (Grid 12) := box19941_25_gram98_run64Rows.map Grid.ofRows
private theorem box19941_25_gram98_run64_eq : (box19941_25_gram98_run32.bind (run row19941Orientation.signs 7 0x908480a3906292b1a0b1b251b051)) = box19941_25_gram98_run64 := by decide +kernel

private theorem box19941_25_gram98_run : box19941_25_gram96_right.bind (run row19941Orientation.signs 71 0x908480a3906292b1a0b1b251b05184b08490b980b9402130321021b5b26560b4918480a39062506292b1a0b1b051a05184b064b0b680b940b6a79076b26560b486949184908470b380a3817350626052653263b150b140b1978184b064b0b680a630213061203210a0b460b486949184a8b387b381b380a3b073215364b1a3b1b671b251b05184b0213061203210) = box19941_25_gram98_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x908480a3906292b1a0b1b251b05184b08490b980b9402130321021b5b26560b4918480a39062506292b1a0b1b051a05184b064b0b680b940b6a79076b26560b486949184908470b380a3817350626052653263b150b140b1978184b064b0b680a630213061203210a0b460b486949184a8b387b381b380a3b073215364b1a3b1b671b251b05184b0213061203210 box19941_25_gram98_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x908480a3906292b1a0b1b251b05184b08490b980b9402130321021b5b26560b4918480a39062506292b1a0b1b051a05184b064b0b680b940b6a79076b26560b486949184908470b380a381735062 box19941_25_gram98_run32_eq (box19941_25_gram98_run64_eq))

def box19941_25_gram98 : Tree 12 := .close 71 0x908480a3906292b1a0b1b251b05184b08490b980b9402130321021b5b26560b4918480a39062506292b1a0b1b051a05184b064b0b680b940b6a79076b26560b486949184908470b380a3817350626052653263b150b140b1978184b064b0b680a630213061203210a0b460b486949184a8b387b381b380a3b073215364b1a3b1b671b251b05184b0213061203210
private theorem box19941_25_gram98_checked : box19941_25_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram96_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram98_run (by decide +kernel)

def box19941_25_gram96 : Tree 12 := .split 60 0x80a321535062b0512130321061b460b42153506264b1b6716120321060b42153b671213061203210b6a7a0519041a63021306320321061b4a0b460b4918421536052a5b164b150b140b1b671a05184b02130652061203210a1b460b4a8b3b0732153b6526052a5b1a3b153b150b140b1b671b251b731b031 3 11 (-134874226412756) box19941_25_gram97 box19941_25_gram98
private theorem box19941_25_gram96_checked : box19941_25_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram96_run box19941_25_gram96_left_eq box19941_25_gram96_right_eq box19941_25_gram97_checked box19941_25_gram98_checked

private def box19941_25_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram95_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b0612061b460b4918471838073725321536052653250b140b19781753184b064b02130321087b381b380b370b3b0732153605253b150b140b1b671b341b731b031))).map Grid.toRows)
private def box19941_25_gram99_run0 : Option (Grid 12) := box19941_25_gram99_run0Rows.map Grid.ofRows
private theorem box19941_25_gram99_run0_eq : (box19941_25_gram95_right.bind (run row19941Orientation.signs 32 0x8094906292719761726184b0612061b460b4918471838073725321536052653250b140b19781753184b064b02130321087b381b380b370b3b0732153605253b150b140b1b671b341b731b031)) = box19941_25_gram99_run0 := by decide +kernel

private def box19941_25_gram99_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_25_gram99_run0.bind (run row19941Orientation.signs 6 0x8094906292719761726184b0))).map Grid.toRows)
private def box19941_25_gram99_run32 : Option (Grid 12) := box19941_25_gram99_run32Rows.map Grid.ofRows
private theorem box19941_25_gram99_run32_eq : (box19941_25_gram99_run0.bind (run row19941Orientation.signs 6 0x8094906292719761726184b0)) = box19941_25_gram99_run32 := by decide +kernel

private theorem box19941_25_gram99_run : box19941_25_gram95_right.bind (run row19941Orientation.signs 38 0x8094906292719761726184b0612061b460b4918471838073725321536052653250b140b19781753184b064b02130321087b381b380b370b3b0732153605253b150b140b1b671b341b731b031) = box19941_25_gram99_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x8094906292719761726184b0612061b460b4918471838073725321536052653250b140b19781753184b064b02130321087b381b380b370b3b0732153605253b150b140b1b671b341b731b031 box19941_25_gram99_run0_eq (box19941_25_gram99_run32_eq)

def box19941_25_gram99 : Tree 12 := .close 38 0x8094906292719761726184b0612061b460b4918471838073725321536052653250b140b19781753184b064b02130321087b381b380b370b3b0732153605253b150b140b1b671b341b731b031
private theorem box19941_25_gram99_checked : box19941_25_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram95_right = true :=
  Tree.checkToFrom_close_eq box19941_25_gram99_run (by decide +kernel)

def box19941_25_gram95 : Tree 12 := .split 1 0xa1b4 1 11 (66828389321169) box19941_25_gram96 box19941_25_gram99
private theorem box19941_25_gram95_checked : box19941_25_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram91_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram95_run box19941_25_gram95_left_eq box19941_25_gram95_right_eq box19941_25_gram96_checked box19941_25_gram99_checked

def box19941_25_gram91 : Tree 12 := .split 10 0x718381b3b07365b2b65270b1b671b251b731b031 4 11 (38475957199675) box19941_25_gram92 box19941_25_gram95
private theorem box19941_25_gram91_checked : box19941_25_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram75_right = true :=
  Tree.checkToFrom_split_eq box19941_25_gram91_run box19941_25_gram91_left_eq box19941_25_gram91_right_eq box19941_25_gram92_checked box19941_25_gram95_checked

def box19941_25_gram75 : Tree 12 := .split 9 0xb073708171838173615393b887b381b3b731 1 11 (61157902896870) box19941_25_gram76 box19941_25_gram91
theorem box19941_25_gram75_checked : box19941_25_gram75.checkToFrom row19941Orientation.signs (fun _ => false) box19941_25_gram74_left = true :=
  Tree.checkToFrom_split_eq box19941_25_gram75_run box19941_25_gram75_left_eq box19941_25_gram75_right_eq box19941_25_gram76_checked box19941_25_gram91_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
