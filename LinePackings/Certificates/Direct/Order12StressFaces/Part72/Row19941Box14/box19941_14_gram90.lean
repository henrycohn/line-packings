module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box14.Bounds

/-! # Gram checks for row 19941 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_14_gram90_run : box19941_14_gram89_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram89_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram89_left

private def box19941_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram89_left 0 0 3 11 (-138558942629654) false).map Grid.toRows)
private def box19941_14_gram90_left : Option (Grid 12) := box19941_14_gram90_leftRows.map Grid.ofRows
private theorem box19941_14_gram90_left_eq : splitChild? row19941Orientation.signs box19941_14_gram89_left 0 0 3 11 (-138558942629654) false = box19941_14_gram90_left := by decide +kernel

private def box19941_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram89_left 0 0 3 11 (-138558942629654) true).map Grid.toRows)
private def box19941_14_gram90_right : Option (Grid 12) := box19941_14_gram90_rightRows.map Grid.ofRows
private theorem box19941_14_gram90_right_eq : splitChild? row19941Orientation.signs box19941_14_gram89_left 0 0 3 11 (-138558942629654) true = box19941_14_gram90_right := by decide +kernel

private def box19941_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram90_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram91_run0 : Option (Grid 12) := box19941_14_gram91_run0Rows.map Grid.ofRows
private theorem box19941_14_gram91_run0_eq : (box19941_14_gram90_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram91_run0 := by decide +kernel

private theorem box19941_14_gram91_run : box19941_14_gram90_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram91_run0 :=
  box19941_14_gram91_run0_eq

def box19941_14_gram91 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram91_checked : box19941_14_gram91.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram90_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram91_run (by decide +kernel)

private theorem box19941_14_gram92_run : box19941_14_gram90_right.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram90_right :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram90_right

private def box19941_14_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram90_right 0 0 1 11 (90676120585678) false).map Grid.toRows)
private def box19941_14_gram92_left : Option (Grid 12) := box19941_14_gram92_leftRows.map Grid.ofRows
private theorem box19941_14_gram92_left_eq : splitChild? row19941Orientation.signs box19941_14_gram90_right 0 0 1 11 (90676120585678) false = box19941_14_gram92_left := by decide +kernel

private def box19941_14_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram90_right 0 0 1 11 (90676120585678) true).map Grid.toRows)
private def box19941_14_gram92_right : Option (Grid 12) := box19941_14_gram92_rightRows.map Grid.ofRows
private theorem box19941_14_gram92_right_eq : splitChild? row19941Orientation.signs box19941_14_gram90_right 0 0 1 11 (90676120585678) true = box19941_14_gram92_right := by decide +kernel

private def box19941_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram92_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_14_gram93_run0 : Option (Grid 12) := box19941_14_gram93_run0Rows.map Grid.ofRows
private theorem box19941_14_gram93_run0_eq : (box19941_14_gram92_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_14_gram93_run0 := by decide +kernel

private theorem box19941_14_gram93_run : box19941_14_gram92_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_14_gram93_run0 :=
  box19941_14_gram93_run0_eq

private def box19941_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram93_run0 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram93_left : Option (Grid 12) := box19941_14_gram93_leftRows.map Grid.ofRows
private theorem box19941_14_gram93_left_eq : splitChild? row19941Orientation.signs box19941_14_gram93_run0 0 0 4 11 (44323107843746) false = box19941_14_gram93_left := by decide +kernel

private def box19941_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram93_run0 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram93_right : Option (Grid 12) := box19941_14_gram93_rightRows.map Grid.ofRows
private theorem box19941_14_gram93_right_eq : splitChild? row19941Orientation.signs box19941_14_gram93_run0 0 0 4 11 (44323107843746) true = box19941_14_gram93_right := by decide +kernel

private theorem box19941_14_gram94_run : box19941_14_gram93_left.bind (run row19941Orientation.signs 0 0x0) = box19941_14_gram93_left :=
  run_from_zero row19941Orientation.signs 0 box19941_14_gram93_left

private def box19941_14_gram94_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram93_left 0 0 3 11 (-126205784793150) false).map Grid.toRows)
private def box19941_14_gram94_left : Option (Grid 12) := box19941_14_gram94_leftRows.map Grid.ofRows
private theorem box19941_14_gram94_left_eq : splitChild? row19941Orientation.signs box19941_14_gram93_left 0 0 3 11 (-126205784793150) false = box19941_14_gram94_left := by decide +kernel

private def box19941_14_gram94_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram93_left 0 0 3 11 (-126205784793150) true).map Grid.toRows)
private def box19941_14_gram94_right : Option (Grid 12) := box19941_14_gram94_rightRows.map Grid.ofRows
private theorem box19941_14_gram94_right_eq : splitChild? row19941Orientation.signs box19941_14_gram93_left 0 0 3 11 (-126205784793150) true = box19941_14_gram94_right := by decide +kernel

private def box19941_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram94_left.bind (run row19941Orientation.signs 12 0x65326320605250b1657171838173b073708193b887b381b3))).map Grid.toRows)
private def box19941_14_gram95_run0 : Option (Grid 12) := box19941_14_gram95_run0Rows.map Grid.ofRows
private theorem box19941_14_gram95_run0_eq : (box19941_14_gram94_left.bind (run row19941Orientation.signs 12 0x65326320605250b1657171838173b073708193b887b381b3)) = box19941_14_gram95_run0 := by decide +kernel

private theorem box19941_14_gram95_run : box19941_14_gram94_left.bind (run row19941Orientation.signs 12 0x65326320605250b1657171838173b073708193b887b381b3) = box19941_14_gram95_run0 :=
  box19941_14_gram95_run0_eq

private def box19941_14_gram95_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram95_run0 0 0 1 11 (79087867400195) false).map Grid.toRows)
private def box19941_14_gram95_left : Option (Grid 12) := box19941_14_gram95_leftRows.map Grid.ofRows
private theorem box19941_14_gram95_left_eq : splitChild? row19941Orientation.signs box19941_14_gram95_run0 0 0 1 11 (79087867400195) false = box19941_14_gram95_left := by decide +kernel

private def box19941_14_gram95_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram95_run0 0 0 1 11 (79087867400195) true).map Grid.toRows)
private def box19941_14_gram95_right : Option (Grid 12) := box19941_14_gram95_rightRows.map Grid.ofRows
private theorem box19941_14_gram95_right_eq : splitChild? row19941Orientation.signs box19941_14_gram95_run0 0 0 1 11 (79087867400195) true = box19941_14_gram95_right := by decide +kernel

private def box19941_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram95_left.bind (run row19941Orientation.signs 32 0xb6a7a671b0515062612060b4b65464b0b6a7a671612060b4b65464b0b6a7a671612060b4b6546532b6a7a67164b063206120b6a760b4a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731))).map Grid.toRows)
private def box19941_14_gram96_run0 : Option (Grid 12) := box19941_14_gram96_run0Rows.map Grid.ofRows
private theorem box19941_14_gram96_run0_eq : (box19941_14_gram95_left.bind (run row19941Orientation.signs 32 0xb6a7a671b0515062612060b4b65464b0b6a7a671612060b4b65464b0b6a7a671612060b4b6546532b6a7a67164b063206120b6a760b4a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731)) = box19941_14_gram96_run0 := by decide +kernel

private def box19941_14_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram96_run0.bind (run row19941Orientation.signs 19 0xb6a7a671b0515062612060b4b65464b0b6a7a671612060b4b65464b0b6a7a671612060b4b654))).map Grid.toRows)
private def box19941_14_gram96_run32 : Option (Grid 12) := box19941_14_gram96_run32Rows.map Grid.ofRows
private theorem box19941_14_gram96_run32_eq : (box19941_14_gram96_run0.bind (run row19941Orientation.signs 19 0xb6a7a671b0515062612060b4b65464b0b6a7a671612060b4b65464b0b6a7a671612060b4b654)) = box19941_14_gram96_run32 := by decide +kernel

private theorem box19941_14_gram96_run : box19941_14_gram95_left.bind (run row19941Orientation.signs 51 0xb6a7a671b0515062612060b4b65464b0b6a7a671612060b4b65464b0b6a7a671612060b4b6546532b6a7a67164b063206120b6a760b4a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731) = box19941_14_gram96_run32 :=
  run_from_eq row19941Orientation.signs 32 19 0xb6a7a671b0515062612060b4b65464b0b6a7a671612060b4b65464b0b6a7a671612060b4b6546532b6a7a67164b063206120b6a760b4a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731 box19941_14_gram96_run0_eq (box19941_14_gram96_run32_eq)

private def box19941_14_gram96_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram96_run32 0 0 4 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram96_left : Option (Grid 12) := box19941_14_gram96_leftRows.map Grid.ofRows
private theorem box19941_14_gram96_left_eq : splitChild? row19941Orientation.signs box19941_14_gram96_run32 0 0 4 11 (32734854658263) false = box19941_14_gram96_left := by decide +kernel

private def box19941_14_gram96_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram96_run32 0 0 4 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram96_right : Option (Grid 12) := box19941_14_gram96_rightRows.map Grid.ofRows
private theorem box19941_14_gram96_right_eq : splitChild? row19941Orientation.signs box19941_14_gram96_run32 0 0 4 11 (32734854658263) true = box19941_14_gram96_right := by decide +kernel

private def box19941_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram96_left.bind (run row19941Orientation.signs 32 0x908480a3906292b1b251a051403184b08490b980b9402130321043bab26560b49084b654b054a8b3a0b380a3215390625062a0b1a051a341534192319031403164b043baa5b4a3b4a1b460b49184b65454b143b184b064b0))).map Grid.toRows)
private def box19941_14_gram97_run0 : Option (Grid 12) := box19941_14_gram97_run0Rows.map Grid.ofRows
private theorem box19941_14_gram97_run0_eq : (box19941_14_gram96_left.bind (run row19941Orientation.signs 32 0x908480a3906292b1b251a051403184b08490b980b9402130321043bab26560b49084b654b054a8b3a0b380a3215390625062a0b1a051a341534192319031403164b043baa5b4a3b4a1b460b49184b65454b143b184b064b0)) = box19941_14_gram97_run0 := by decide +kernel

private def box19941_14_gram97_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram97_run0.bind (run row19941Orientation.signs 12 0x908480a3906292b1b251a051403184b08490b980b9402130))).map Grid.toRows)
private def box19941_14_gram97_run32 : Option (Grid 12) := box19941_14_gram97_run32Rows.map Grid.ofRows
private theorem box19941_14_gram97_run32_eq : (box19941_14_gram97_run0.bind (run row19941Orientation.signs 12 0x908480a3906292b1b251a051403184b08490b980b9402130)) = box19941_14_gram97_run32 := by decide +kernel

private theorem box19941_14_gram97_run : box19941_14_gram96_left.bind (run row19941Orientation.signs 44 0x908480a3906292b1b251a051403184b08490b980b9402130321043bab26560b49084b654b054a8b3a0b380a3215390625062a0b1a051a341534192319031403164b043baa5b4a3b4a1b460b49184b65454b143b184b064b0) = box19941_14_gram97_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x908480a3906292b1b251a051403184b08490b980b9402130321043bab26560b49084b654b054a8b3a0b380a3215390625062a0b1a051a341534192319031403164b043baa5b4a3b4a1b460b49184b65454b143b184b064b0 box19941_14_gram97_run0_eq (box19941_14_gram97_run32_eq)

def box19941_14_gram97 : Tree 12 := .close 44 0x908480a3906292b1b251a051403184b08490b980b9402130321043bab26560b49084b654b054a8b3a0b380a3215390625062a0b1a051a341534192319031403164b043baa5b4a3b4a1b460b49184b65454b143b184b064b0
private theorem box19941_14_gram97_checked : box19941_14_gram97.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram96_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram97_run (by decide +kernel)

private def box19941_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram96_right.bind (run row19941Orientation.signs 17 0x809480b3906292b1b980b9409084b054906250629231903160b4918454b140b184b0))).map Grid.toRows)
private def box19941_14_gram98_run0 : Option (Grid 12) := box19941_14_gram98_run0Rows.map Grid.ofRows
private theorem box19941_14_gram98_run0_eq : (box19941_14_gram96_right.bind (run row19941Orientation.signs 17 0x809480b3906292b1b980b9409084b054906250629231903160b4918454b140b184b0)) = box19941_14_gram98_run0 := by decide +kernel

private theorem box19941_14_gram98_run : box19941_14_gram96_right.bind (run row19941Orientation.signs 17 0x809480b3906292b1b980b9409084b054906250629231903160b4918454b140b184b0) = box19941_14_gram98_run0 :=
  box19941_14_gram98_run0_eq

def box19941_14_gram98 : Tree 12 := .close 17 0x809480b3906292b1b980b9409084b054906250629231903160b4918454b140b184b0
private theorem box19941_14_gram98_checked : box19941_14_gram98.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram96_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram98_run (by decide +kernel)

def box19941_14_gram96 : Tree 12 := .split 51 0xb6a7a671b0515062612060b4b65464b0b6a7a671612060b4b65464b0b6a7a671612060b4b6546532b6a7a67164b063206120b6a760b4a8b36052653250b140b1b671a671a34164b063206120a1b460b4b073b652605254b143b150b140b1b671b251b051b731 4 11 (32734854658263) box19941_14_gram97 box19941_14_gram98
private theorem box19941_14_gram96_checked : box19941_14_gram96.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram95_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram96_run box19941_14_gram96_left_eq box19941_14_gram96_right_eq box19941_14_gram97_checked box19941_14_gram98_checked

private def box19941_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram95_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram99_run0 : Option (Grid 12) := box19941_14_gram99_run0Rows.map Grid.ofRows
private theorem box19941_14_gram99_run0_eq : (box19941_14_gram95_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram99_run0 := by decide +kernel

private theorem box19941_14_gram99_run : box19941_14_gram95_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram99_run0 :=
  box19941_14_gram99_run0_eq

def box19941_14_gram99 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram99_checked : box19941_14_gram99.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram95_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram99_run (by decide +kernel)

def box19941_14_gram95 : Tree 12 := .split 12 0x65326320605250b1657171838173b073708193b887b381b3 1 11 (79087867400195) box19941_14_gram96 box19941_14_gram99
private theorem box19941_14_gram95_checked : box19941_14_gram95.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram94_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram95_run box19941_14_gram95_left_eq box19941_14_gram95_right_eq box19941_14_gram96_checked box19941_14_gram99_checked

private def box19941_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram94_right.bind (run row19941Orientation.signs 5 0xb0737081657187b381b3))).map Grid.toRows)
private def box19941_14_gram100_run0 : Option (Grid 12) := box19941_14_gram100_run0Rows.map Grid.ofRows
private theorem box19941_14_gram100_run0_eq : (box19941_14_gram94_right.bind (run row19941Orientation.signs 5 0xb0737081657187b381b3)) = box19941_14_gram100_run0 := by decide +kernel

private theorem box19941_14_gram100_run : box19941_14_gram94_right.bind (run row19941Orientation.signs 5 0xb0737081657187b381b3) = box19941_14_gram100_run0 :=
  box19941_14_gram100_run0_eq

private def box19941_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram100_run0 0 0 1 11 (79087867400195) false).map Grid.toRows)
private def box19941_14_gram100_left : Option (Grid 12) := box19941_14_gram100_leftRows.map Grid.ofRows
private theorem box19941_14_gram100_left_eq : splitChild? row19941Orientation.signs box19941_14_gram100_run0 0 0 1 11 (79087867400195) false = box19941_14_gram100_left := by decide +kernel

private def box19941_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram100_run0 0 0 1 11 (79087867400195) true).map Grid.toRows)
private def box19941_14_gram100_right : Option (Grid 12) := box19941_14_gram100_rightRows.map Grid.ofRows
private theorem box19941_14_gram100_right_eq : splitChild? row19941Orientation.signs box19941_14_gram100_run0 0 0 1 11 (79087867400195) true = box19941_14_gram100_right := by decide +kernel

private def box19941_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram100_left.bind (run row19941Orientation.signs 32 0xb6a760b4b671a67164b06120b6a760b4a67164b06120b6a760b4b671a67164b0612060b4b6716052653250b140b164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b652605254b170b150b1b671b251b051b731))).map Grid.toRows)
private def box19941_14_gram101_run0 : Option (Grid 12) := box19941_14_gram101_run0Rows.map Grid.ofRows
private theorem box19941_14_gram101_run0_eq : (box19941_14_gram100_left.bind (run row19941Orientation.signs 32 0xb6a760b4b671a67164b06120b6a760b4a67164b06120b6a760b4b671a67164b0612060b4b6716052653250b140b164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b652605254b170b150b1b671b251b051b731)) = box19941_14_gram101_run0 := by decide +kernel

private def box19941_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram101_run0.bind (run row19941Orientation.signs 18 0xb6a760b4b671a67164b06120b6a760b4a67164b06120b6a760b4b671a67164b0612060b4))).map Grid.toRows)
private def box19941_14_gram101_run32 : Option (Grid 12) := box19941_14_gram101_run32Rows.map Grid.ofRows
private theorem box19941_14_gram101_run32_eq : (box19941_14_gram101_run0.bind (run row19941Orientation.signs 18 0xb6a760b4b671a67164b06120b6a760b4a67164b06120b6a760b4b671a67164b0612060b4)) = box19941_14_gram101_run32 := by decide +kernel

private theorem box19941_14_gram101_run : box19941_14_gram100_left.bind (run row19941Orientation.signs 50 0xb6a760b4b671a67164b06120b6a760b4a67164b06120b6a760b4b671a67164b0612060b4b6716052653250b140b164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b652605254b170b150b1b671b251b051b731) = box19941_14_gram101_run32 :=
  run_from_eq row19941Orientation.signs 32 18 0xb6a760b4b671a67164b06120b6a760b4a67164b06120b6a760b4b671a67164b0612060b4b6716052653250b140b164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b652605254b170b150b1b671b251b051b731 box19941_14_gram101_run0_eq (box19941_14_gram101_run32_eq)

private def box19941_14_gram101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram101_run32 0 0 4 11 (32734854658263) false).map Grid.toRows)
private def box19941_14_gram101_left : Option (Grid 12) := box19941_14_gram101_leftRows.map Grid.ofRows
private theorem box19941_14_gram101_left_eq : splitChild? row19941Orientation.signs box19941_14_gram101_run32 0 0 4 11 (32734854658263) false = box19941_14_gram101_left := by decide +kernel

private def box19941_14_gram101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram101_run32 0 0 4 11 (32734854658263) true).map Grid.toRows)
private def box19941_14_gram101_right : Option (Grid 12) := box19941_14_gram101_rightRows.map Grid.ofRows
private theorem box19941_14_gram101_right_eq : splitChild? row19941Orientation.signs box19941_14_gram101_run32 0 0 4 11 (32734854658263) true = box19941_14_gram101_right := by decide +kernel

private def box19941_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram101_left.bind (run row19941Orientation.signs 32 0x809480a39062605250b19031403184b09286a0b460b486949184a8b3a0b382a380a3b073a253a34184b064b0b6803210b6a760b48694a8b3b7a32153a0b1b671a6714351a051a3415341403164b0612043bab6a7a2b5a5b4a3b4a1b460b454b1b671a67184b064b06120))).map Grid.toRows)
private def box19941_14_gram102_run0 : Option (Grid 12) := box19941_14_gram102_run0Rows.map Grid.ofRows
private theorem box19941_14_gram102_run0_eq : (box19941_14_gram101_left.bind (run row19941Orientation.signs 32 0x809480a39062605250b19031403184b09286a0b460b486949184a8b3a0b382a380a3b073a253a34184b064b0b6803210b6a760b48694a8b3b7a32153a0b1b671a6714351a051a3415341403164b0612043bab6a7a2b5a5b4a3b4a1b460b454b1b671a67184b064b06120)) = box19941_14_gram102_run0 := by decide +kernel

private def box19941_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram102_run0.bind (run row19941Orientation.signs 21 0x809480a39062605250b19031403184b09286a0b460b486949184a8b3a0b382a380a3b073a253a34184b0))).map Grid.toRows)
private def box19941_14_gram102_run32 : Option (Grid 12) := box19941_14_gram102_run32Rows.map Grid.ofRows
private theorem box19941_14_gram102_run32_eq : (box19941_14_gram102_run0.bind (run row19941Orientation.signs 21 0x809480a39062605250b19031403184b09286a0b460b486949184a8b3a0b382a380a3b073a253a34184b0)) = box19941_14_gram102_run32 := by decide +kernel

private theorem box19941_14_gram102_run : box19941_14_gram101_left.bind (run row19941Orientation.signs 53 0x809480a39062605250b19031403184b09286a0b460b486949184a8b3a0b382a380a3b073a253a34184b064b0b6803210b6a760b48694a8b3b7a32153a0b1b671a6714351a051a3415341403164b0612043bab6a7a2b5a5b4a3b4a1b460b454b1b671a67184b064b06120) = box19941_14_gram102_run32 :=
  run_from_eq row19941Orientation.signs 32 21 0x809480a39062605250b19031403184b09286a0b460b486949184a8b3a0b382a380a3b073a253a34184b064b0b6803210b6a760b48694a8b3b7a32153a0b1b671a6714351a051a3415341403164b0612043bab6a7a2b5a5b4a3b4a1b460b454b1b671a67184b064b06120 box19941_14_gram102_run0_eq (box19941_14_gram102_run32_eq)

def box19941_14_gram102 : Tree 12 := .close 53 0x809480a39062605250b19031403184b09286a0b460b486949184a8b3a0b382a380a3b073a253a34184b064b0b6803210b6a760b48694a8b3b7a32153a0b1b671a6714351a051a3415341403164b0612043bab6a7a2b5a5b4a3b4a1b460b454b1b671a67184b064b06120
private theorem box19941_14_gram102_checked : box19941_14_gram102.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram101_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram102_run (by decide +kernel)

private def box19941_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram101_right.bind (run row19941Orientation.signs 32 0x809480a3a06390626052a8b0a6b084b063b092659065a0b49564b654b05450626532957164b063b0b630b6a760b4b654653264b0b680a630b6a76375a0b48694a653a0519541a34184b064b075baa5b4a1b4918454b140b184b0))).map Grid.toRows)
private def box19941_14_gram103_run0 : Option (Grid 12) := box19941_14_gram103_run0Rows.map Grid.ofRows
private theorem box19941_14_gram103_run0_eq : (box19941_14_gram101_right.bind (run row19941Orientation.signs 32 0x809480a3a06390626052a8b0a6b084b063b092659065a0b49564b654b05450626532957164b063b0b630b6a760b4b654653264b0b680a630b6a76375a0b48694a653a0519541a34184b064b075baa5b4a1b4918454b140b184b0)) = box19941_14_gram103_run0 := by decide +kernel

private def box19941_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram103_run0.bind (run row19941Orientation.signs 13 0x809480a3a06390626052a8b0a6b084b063b092659065a0b49564))).map Grid.toRows)
private def box19941_14_gram103_run32 : Option (Grid 12) := box19941_14_gram103_run32Rows.map Grid.ofRows
private theorem box19941_14_gram103_run32_eq : (box19941_14_gram103_run0.bind (run row19941Orientation.signs 13 0x809480a3a06390626052a8b0a6b084b063b092659065a0b49564)) = box19941_14_gram103_run32 := by decide +kernel

private theorem box19941_14_gram103_run : box19941_14_gram101_right.bind (run row19941Orientation.signs 45 0x809480a3a06390626052a8b0a6b084b063b092659065a0b49564b654b05450626532957164b063b0b630b6a760b4b654653264b0b680a630b6a76375a0b48694a653a0519541a34184b064b075baa5b4a1b4918454b140b184b0) = box19941_14_gram103_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x809480a3a06390626052a8b0a6b084b063b092659065a0b49564b654b05450626532957164b063b0b630b6a760b4b654653264b0b680a630b6a76375a0b48694a653a0519541a34184b064b075baa5b4a1b4918454b140b184b0 box19941_14_gram103_run0_eq (box19941_14_gram103_run32_eq)

def box19941_14_gram103 : Tree 12 := .close 45 0x809480a3a06390626052a8b0a6b084b063b092659065a0b49564b654b05450626532957164b063b0b630b6a760b4b654653264b0b680a630b6a76375a0b48694a653a0519541a34184b064b075baa5b4a1b4918454b140b184b0
private theorem box19941_14_gram103_checked : box19941_14_gram103.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram101_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram103_run (by decide +kernel)

def box19941_14_gram101 : Tree 12 := .split 50 0xb6a760b4b671a67164b06120b6a760b4a67164b06120b6a760b4b671a67164b0612060b4b6716052653250b140b164b0b7306320612060b4b0736052653250b140b1b671435164b0b73063206120a1b4b073b652605254b170b150b1b671b251b051b731 4 11 (32734854658263) box19941_14_gram102 box19941_14_gram103
private theorem box19941_14_gram101_checked : box19941_14_gram101.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram100_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram101_run box19941_14_gram101_left_eq box19941_14_gram101_right_eq box19941_14_gram102_checked box19941_14_gram103_checked

private def box19941_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram100_right.bind (run row19941Orientation.signs 32 0x809480a3a06390629265906595646532954164b063b0b63060b49184b654653284b064b06320b6a7a630a0b460b4a0b360526532a0b1b6a7a8b3a1b3a073b671a671a34140316320612043ba6052653250b143516320a1b470b3b073605254b170b150b1b051b731))).map Grid.toRows)
private def box19941_14_gram104_run0 : Option (Grid 12) := box19941_14_gram104_run0Rows.map Grid.ofRows
private theorem box19941_14_gram104_run0_eq : (box19941_14_gram100_right.bind (run row19941Orientation.signs 32 0x809480a3a06390629265906595646532954164b063b0b63060b49184b654653284b064b06320b6a7a630a0b460b4a0b360526532a0b1b6a7a8b3a1b3a073b671a671a34140316320612043ba6052653250b143516320a1b470b3b073605254b170b150b1b051b731)) = box19941_14_gram104_run0 := by decide +kernel

private def box19941_14_gram104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram104_run0.bind (run row19941Orientation.signs 20 0x809480a3a06390629265906595646532954164b063b0b63060b49184b654653284b064b06320b6a7))).map Grid.toRows)
private def box19941_14_gram104_run32 : Option (Grid 12) := box19941_14_gram104_run32Rows.map Grid.ofRows
private theorem box19941_14_gram104_run32_eq : (box19941_14_gram104_run0.bind (run row19941Orientation.signs 20 0x809480a3a06390629265906595646532954164b063b0b63060b49184b654653284b064b06320b6a7)) = box19941_14_gram104_run32 := by decide +kernel

private theorem box19941_14_gram104_run : box19941_14_gram100_right.bind (run row19941Orientation.signs 52 0x809480a3a06390629265906595646532954164b063b0b63060b49184b654653284b064b06320b6a7a630a0b460b4a0b360526532a0b1b6a7a8b3a1b3a073b671a671a34140316320612043ba6052653250b143516320a1b470b3b073605254b170b150b1b051b731) = box19941_14_gram104_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x809480a3a06390629265906595646532954164b063b0b63060b49184b654653284b064b06320b6a7a630a0b460b4a0b360526532a0b1b6a7a8b3a1b3a073b671a671a34140316320612043ba6052653250b143516320a1b470b3b073605254b170b150b1b051b731 box19941_14_gram104_run0_eq (box19941_14_gram104_run32_eq)

def box19941_14_gram104 : Tree 12 := .close 52 0x809480a3a06390629265906595646532954164b063b0b63060b49184b654653284b064b06320b6a7a630a0b460b4a0b360526532a0b1b6a7a8b3a1b3a073b671a671a34140316320612043ba6052653250b143516320a1b470b3b073605254b170b150b1b051b731
private theorem box19941_14_gram104_checked : box19941_14_gram104.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram100_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram104_run (by decide +kernel)

def box19941_14_gram100 : Tree 12 := .split 5 0xb0737081657187b381b3 1 11 (79087867400195) box19941_14_gram101 box19941_14_gram104
private theorem box19941_14_gram100_checked : box19941_14_gram100.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram94_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram100_run box19941_14_gram100_left_eq box19941_14_gram100_right_eq box19941_14_gram101_checked box19941_14_gram104_checked

def box19941_14_gram94 : Tree 12 := .split 0 0x0 3 11 (-126205784793150) box19941_14_gram95 box19941_14_gram100
private theorem box19941_14_gram94_checked : box19941_14_gram94.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram93_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram94_run box19941_14_gram94_left_eq box19941_14_gram94_right_eq box19941_14_gram95_checked box19941_14_gram100_checked

private def box19941_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram93_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4a05174baa5b4a1b454b1))).map Grid.toRows)
private def box19941_14_gram105_run0 : Option (Grid 12) := box19941_14_gram105_run0Rows.map Grid.ofRows
private theorem box19941_14_gram105_run0_eq : (box19941_14_gram93_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4a05174baa5b4a1b454b1)) = box19941_14_gram105_run0 := by decide +kernel

private theorem box19941_14_gram105_run : box19941_14_gram93_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4a05174baa5b4a1b454b1) = box19941_14_gram105_run0 :=
  box19941_14_gram105_run0_eq

private def box19941_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram105_run0 0 0 3 11 (-126205784793150) false).map Grid.toRows)
private def box19941_14_gram105_left : Option (Grid 12) := box19941_14_gram105_leftRows.map Grid.ofRows
private theorem box19941_14_gram105_left_eq : splitChild? row19941Orientation.signs box19941_14_gram105_run0 0 0 3 11 (-126205784793150) false = box19941_14_gram105_left := by decide +kernel

private def box19941_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram105_run0 0 0 3 11 (-126205784793150) true).map Grid.toRows)
private def box19941_14_gram105_right : Option (Grid 12) := box19941_14_gram105_rightRows.map Grid.ofRows
private theorem box19941_14_gram105_right_eq : splitChild? row19941Orientation.signs box19941_14_gram105_run0 0 0 3 11 (-126205784793150) true = box19941_14_gram105_right := by decide +kernel

private def box19941_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram105_left.bind (run row19941Orientation.signs 32 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1632071838173b073605250b17081b671657174baa3b787b381b3b073b731))).map Grid.toRows)
private def box19941_14_gram106_run0 : Option (Grid 12) := box19941_14_gram106_run0Rows.map Grid.ofRows
private theorem box19941_14_gram106_run0_eq : (box19941_14_gram105_left.bind (run row19941Orientation.signs 32 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1632071838173b073605250b17081b671657174baa3b787b381b3b073b731)) = box19941_14_gram106_run0 := by decide +kernel

private def box19941_14_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram106_run0.bind (run row19941Orientation.signs 24 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b6716120b6a761b460b4a674))).map Grid.toRows)
private def box19941_14_gram106_run32 : Option (Grid 12) := box19941_14_gram106_run32Rows.map Grid.ofRows
private theorem box19941_14_gram106_run32_eq : (box19941_14_gram106_run0.bind (run row19941Orientation.signs 24 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b6716120b6a761b460b4a674)) = box19941_14_gram106_run32 := by decide +kernel

private theorem box19941_14_gram106_run : box19941_14_gram105_left.bind (run row19941Orientation.signs 56 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1632071838173b073605250b17081b671657174baa3b787b381b3b073b731) = box19941_14_gram106_run32 :=
  run_from_eq row19941Orientation.signs 32 24 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1632071838173b073605250b17081b671657174baa3b787b381b3b073b731 box19941_14_gram106_run0_eq (box19941_14_gram106_run32_eq)

private def box19941_14_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram106_run32 0 0 1 11 (79087867400195) false).map Grid.toRows)
private def box19941_14_gram106_left : Option (Grid 12) := box19941_14_gram106_leftRows.map Grid.ofRows
private theorem box19941_14_gram106_left_eq : splitChild? row19941Orientation.signs box19941_14_gram106_run32 0 0 1 11 (79087867400195) false = box19941_14_gram106_left := by decide +kernel

private def box19941_14_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram106_run32 0 0 1 11 (79087867400195) true).map Grid.toRows)
private def box19941_14_gram106_right : Option (Grid 12) := box19941_14_gram106_rightRows.map Grid.ofRows
private theorem box19941_14_gram106_right_eq : splitChild? row19941Orientation.signs box19941_14_gram106_run32 0 0 1 11 (79087867400195) true = box19941_14_gram106_right := by decide +kernel

private def box19941_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram106_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b486949184976484b064b0b680b6a78694a67480736052653264b150b140b1703184b06320612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b7316120))).map Grid.toRows)
private def box19941_14_gram107_run0 : Option (Grid 12) := box19941_14_gram107_run0Rows.map Grid.ofRows
private theorem box19941_14_gram107_run0_eq : (box19941_14_gram106_left.bind (run row19941Orientation.signs 32 0x80949062927197617261618061b460b486949184976484b064b0b680b6a78694a67480736052653264b150b140b1703184b06320612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b7316120)) = box19941_14_gram107_run0 := by decide +kernel

private def box19941_14_gram107_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram107_run0.bind (run row19941Orientation.signs 13 0x80949062927197617261618061b460b486949184976484b064b0))).map Grid.toRows)
private def box19941_14_gram107_run32 : Option (Grid 12) := box19941_14_gram107_run32Rows.map Grid.ofRows
private theorem box19941_14_gram107_run32_eq : (box19941_14_gram107_run0.bind (run row19941Orientation.signs 13 0x80949062927197617261618061b460b486949184976484b064b0)) = box19941_14_gram107_run32 := by decide +kernel

private theorem box19941_14_gram107_run : box19941_14_gram106_left.bind (run row19941Orientation.signs 45 0x80949062927197617261618061b460b486949184976484b064b0b680b6a78694a67480736052653264b150b140b1703184b06320612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b7316120) = box19941_14_gram107_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x80949062927197617261618061b460b486949184976484b064b0b680b6a78694a67480736052653264b150b140b1703184b06320612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b7316120 box19941_14_gram107_run0_eq (box19941_14_gram107_run32_eq)

def box19941_14_gram107 : Tree 12 := .close 45 0x80949062927197617261618061b460b486949184976484b064b0b680b6a78694a67480736052653264b150b140b1703184b06320612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b051b7316120
private theorem box19941_14_gram107_checked : box19941_14_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram106_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram107_run (by decide +kernel)

private def box19941_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram106_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_14_gram108_run0 : Option (Grid 12) := box19941_14_gram108_run0Rows.map Grid.ofRows
private theorem box19941_14_gram108_run0_eq : (box19941_14_gram106_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_14_gram108_run0 := by decide +kernel

private theorem box19941_14_gram108_run : box19941_14_gram106_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_14_gram108_run0 :=
  box19941_14_gram108_run0_eq

def box19941_14_gram108 : Tree 12 := .close 1 0xb031
private theorem box19941_14_gram108_checked : box19941_14_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram108_run (by decide +kernel)

def box19941_14_gram106 : Tree 12 := .split 56 0xb6a761b460b4a67464b1b6716120b6a761b460b4a67464b1b6716120b6a760b4a67464b1b6716120b6a761b460b4a67464b1b671b6a7a67464b161b464b0b6a7a65361536152653263206052653250b140b1632071838173b073605250b17081b671657174baa3b787b381b3b073b731 1 11 (79087867400195) box19941_14_gram107 box19941_14_gram108
private theorem box19941_14_gram106_checked : box19941_14_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram105_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram106_run box19941_14_gram106_left_eq box19941_14_gram106_right_eq box19941_14_gram107_checked box19941_14_gram108_checked

private def box19941_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram105_right.bind (run row19941Orientation.signs 9 0x65716120b073605250b1708187b381b3b073))).map Grid.toRows)
private def box19941_14_gram109_run0 : Option (Grid 12) := box19941_14_gram109_run0Rows.map Grid.ofRows
private theorem box19941_14_gram109_run0_eq : (box19941_14_gram105_right.bind (run row19941Orientation.signs 9 0x65716120b073605250b1708187b381b3b073)) = box19941_14_gram109_run0 := by decide +kernel

private theorem box19941_14_gram109_run : box19941_14_gram105_right.bind (run row19941Orientation.signs 9 0x65716120b073605250b1708187b381b3b073) = box19941_14_gram109_run0 :=
  box19941_14_gram109_run0_eq

private def box19941_14_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram109_run0 0 0 1 11 (79087867400195) false).map Grid.toRows)
private def box19941_14_gram109_left : Option (Grid 12) := box19941_14_gram109_leftRows.map Grid.ofRows
private theorem box19941_14_gram109_left_eq : splitChild? row19941Orientation.signs box19941_14_gram109_run0 0 0 1 11 (79087867400195) false = box19941_14_gram109_left := by decide +kernel

private def box19941_14_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram109_run0 0 0 1 11 (79087867400195) true).map Grid.toRows)
private def box19941_14_gram109_right : Option (Grid 12) := box19941_14_gram109_rightRows.map Grid.ofRows
private theorem box19941_14_gram109_right_eq : splitChild? row19941Orientation.signs box19941_14_gram109_run0 0 0 1 11 (79087867400195) true = box19941_14_gram109_right := by decide +kernel

private def box19941_14_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram109_left.bind (run row19941Orientation.signs 29 0xb073605250b140b1b671b730431071bab6a7b073a65361526532a341b730632060526532a5b150b140b14351a1b4b07354b170b1b051b7316320))).map Grid.toRows)
private def box19941_14_gram110_run0 : Option (Grid 12) := box19941_14_gram110_run0Rows.map Grid.ofRows
private theorem box19941_14_gram110_run0_eq : (box19941_14_gram109_left.bind (run row19941Orientation.signs 29 0xb073605250b140b1b671b730431071bab6a7b073a65361526532a341b730632060526532a5b150b140b14351a1b4b07354b170b1b051b7316320)) = box19941_14_gram110_run0 := by decide +kernel

private theorem box19941_14_gram110_run : box19941_14_gram109_left.bind (run row19941Orientation.signs 29 0xb073605250b140b1b671b730431071bab6a7b073a65361526532a341b730632060526532a5b150b140b14351a1b4b07354b170b1b051b7316320) = box19941_14_gram110_run0 :=
  box19941_14_gram110_run0_eq

private def box19941_14_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram110_run0 0 0 4 11 (55911361029229) false).map Grid.toRows)
private def box19941_14_gram110_left : Option (Grid 12) := box19941_14_gram110_leftRows.map Grid.ofRows
private theorem box19941_14_gram110_left_eq : splitChild? row19941Orientation.signs box19941_14_gram110_run0 0 0 4 11 (55911361029229) false = box19941_14_gram110_left := by decide +kernel

private def box19941_14_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram110_run0 0 0 4 11 (55911361029229) true).map Grid.toRows)
private def box19941_14_gram110_right : Option (Grid 12) := box19941_14_gram110_rightRows.map Grid.ofRows
private theorem box19941_14_gram110_right_eq : splitChild? row19941Orientation.signs box19941_14_gram110_run0 0 0 4 11 (55911361029229) true = box19941_14_gram110_right := by decide +kernel

private def box19941_14_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram110_left.bind (run row19941Orientation.signs 32 0x10b550b4b064b654b054b06350626052653264b150b1b6a163b06130b6a761b460b4b654a654b05450626052653263b0b6806370b6a760b48694b654703184b064b0b680a63071baa3b4a1b4a0b460b4869454b140b184b064b0))).map Grid.toRows)
private def box19941_14_gram111_run0 : Option (Grid 12) := box19941_14_gram111_run0Rows.map Grid.ofRows
private theorem box19941_14_gram111_run0_eq : (box19941_14_gram110_left.bind (run row19941Orientation.signs 32 0x10b550b4b064b654b054b06350626052653264b150b1b6a163b06130b6a761b460b4b654a654b05450626052653263b0b6806370b6a760b48694b654703184b064b0b680a63071baa3b4a1b4a0b460b4869454b140b184b064b0)) = box19941_14_gram111_run0 := by decide +kernel

private def box19941_14_gram111_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram111_run0.bind (run row19941Orientation.signs 13 0x10b550b4b064b654b054b06350626052653264b150b1b6a163b0))).map Grid.toRows)
private def box19941_14_gram111_run32 : Option (Grid 12) := box19941_14_gram111_run32Rows.map Grid.ofRows
private theorem box19941_14_gram111_run32_eq : (box19941_14_gram111_run0.bind (run row19941Orientation.signs 13 0x10b550b4b064b654b054b06350626052653264b150b1b6a163b0)) = box19941_14_gram111_run32 := by decide +kernel

private theorem box19941_14_gram111_run : box19941_14_gram110_left.bind (run row19941Orientation.signs 45 0x10b550b4b064b654b054b06350626052653264b150b1b6a163b06130b6a761b460b4b654a654b05450626052653263b0b6806370b6a760b48694b654703184b064b0b680a63071baa3b4a1b4a0b460b4869454b140b184b064b0) = box19941_14_gram111_run32 :=
  run_from_eq row19941Orientation.signs 32 13 0x10b550b4b064b654b054b06350626052653264b150b1b6a163b06130b6a761b460b4b654a654b05450626052653263b0b6806370b6a760b48694b654703184b064b0b680a63071baa3b4a1b4a0b460b4869454b140b184b064b0 box19941_14_gram111_run0_eq (box19941_14_gram111_run32_eq)

def box19941_14_gram111 : Tree 12 := .close 45 0x10b550b4b064b654b054b06350626052653264b150b1b6a163b06130b6a761b460b4b654a654b05450626052653263b0b6806370b6a760b48694b654703184b064b0b680a63071baa3b4a1b4a0b460b4869454b140b184b064b0
private theorem box19941_14_gram111_checked : box19941_14_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram111_run (by decide +kernel)

private def box19941_14_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram110_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_14_gram112_run0 : Option (Grid 12) := box19941_14_gram112_run0Rows.map Grid.ofRows
private theorem box19941_14_gram112_run0_eq : (box19941_14_gram110_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71baa1b4)) = box19941_14_gram112_run0 := by decide +kernel

private theorem box19941_14_gram112_run : box19941_14_gram110_right.bind (run row19941Orientation.signs 8 0xb1a7b7a474b1b7a1b74174ba71baa1b4) = box19941_14_gram112_run0 :=
  box19941_14_gram112_run0_eq

def box19941_14_gram112 : Tree 12 := .close 8 0xb1a7b7a474b1b7a1b74174ba71baa1b4
private theorem box19941_14_gram112_checked : box19941_14_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram110_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram112_run (by decide +kernel)

def box19941_14_gram110 : Tree 12 := .split 29 0xb073605250b140b1b671b730431071bab6a7b073a65361526532a341b730632060526532a5b150b140b14351a1b4b07354b170b1b051b7316320 4 11 (55911361029229) box19941_14_gram111 box19941_14_gram112
private theorem box19941_14_gram110_checked : box19941_14_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram109_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram110_run box19941_14_gram110_left_eq box19941_14_gram110_right_eq box19941_14_gram111_checked box19941_14_gram112_checked

private def box19941_14_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram109_right.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b4918484b064b063b0b630b6a7b654b0545062a6b1726164b061b460b4b6546532978164b0b6806180b6a7637586949184a653653275b184b064b06320b6a775b481738073a65360526532a5b1a3b150b140b1632074ba71baa1b487b381b370b3b0736052653254b170b150b1b671b051b7316320))).map Grid.toRows)
private def box19941_14_gram113_run0 : Option (Grid 12) := box19941_14_gram113_run0Rows.map Grid.ofRows
private theorem box19941_14_gram113_run0_eq : (box19941_14_gram109_right.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b4918484b064b063b0b630b6a7b654b0545062a6b1726164b061b460b4b6546532978164b0b6806180b6a7637586949184a653653275b184b064b06320b6a775b481738073a65360526532a5b1a3b150b140b1632074ba71baa1b487b381b370b3b0736052653254b170b150b1b671b051b7316320)) = box19941_14_gram113_run0 := by decide +kernel

private def box19941_14_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram113_run0.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b4918484b064b063b0b630b6a7b654b0545062a6b1726164b061b460b4b6546532978164b0b6806180b6a7637586949184a6536532))).map Grid.toRows)
private def box19941_14_gram113_run32 : Option (Grid 12) := box19941_14_gram113_run32Rows.map Grid.ofRows
private theorem box19941_14_gram113_run32_eq : (box19941_14_gram113_run0.bind (run row19941Orientation.signs 32 0x8094906292719761613061b460b4918484b064b063b0b630b6a7b654b0545062a6b1726164b061b460b4b6546532978164b0b6806180b6a7637586949184a6536532)) = box19941_14_gram113_run32 := by decide +kernel

private def box19941_14_gram113_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram113_run32.bind (run row19941Orientation.signs 1 0x8094))).map Grid.toRows)
private def box19941_14_gram113_run64 : Option (Grid 12) := box19941_14_gram113_run64Rows.map Grid.ofRows
private theorem box19941_14_gram113_run64_eq : (box19941_14_gram113_run32.bind (run row19941Orientation.signs 1 0x8094)) = box19941_14_gram113_run64 := by decide +kernel

private theorem box19941_14_gram113_run : box19941_14_gram109_right.bind (run row19941Orientation.signs 65 0x8094906292719761613061b460b4918484b064b063b0b630b6a7b654b0545062a6b1726164b061b460b4b6546532978164b0b6806180b6a7637586949184a653653275b184b064b06320b6a775b481738073a65360526532a5b1a3b150b140b1632074ba71baa1b487b381b370b3b0736052653254b170b150b1b671b051b7316320) = box19941_14_gram113_run64 :=
  run_from_eq row19941Orientation.signs 32 33 0x8094906292719761613061b460b4918484b064b063b0b630b6a7b654b0545062a6b1726164b061b460b4b6546532978164b0b6806180b6a7637586949184a653653275b184b064b06320b6a775b481738073a65360526532a5b1a3b150b140b1632074ba71baa1b487b381b370b3b0736052653254b170b150b1b671b051b7316320 box19941_14_gram113_run0_eq (run_from_eq row19941Orientation.signs 32 1 0x8094906292719761613061b460b4918484b064b063b0b630b6a7b654b0545062a6b1726164b061b460b4b6546532978164b0b6806180b6a7637586949184a6536532 box19941_14_gram113_run32_eq (box19941_14_gram113_run64_eq))

def box19941_14_gram113 : Tree 12 := .close 65 0x8094906292719761613061b460b4918484b064b063b0b630b6a7b654b0545062a6b1726164b061b460b4b6546532978164b0b6806180b6a7637586949184a653653275b184b064b06320b6a775b481738073a65360526532a5b1a3b150b140b1632074ba71baa1b487b381b370b3b0736052653254b170b150b1b671b051b7316320
private theorem box19941_14_gram113_checked : box19941_14_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram109_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram113_run (by decide +kernel)

def box19941_14_gram109 : Tree 12 := .split 9 0x65716120b073605250b1708187b381b3b073 1 11 (79087867400195) box19941_14_gram110 box19941_14_gram113
private theorem box19941_14_gram109_checked : box19941_14_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram105_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram109_run box19941_14_gram109_left_eq box19941_14_gram109_right_eq box19941_14_gram110_checked box19941_14_gram113_checked

def box19941_14_gram105 : Tree 12 := .split 8 0x70b4b07370b4a05174baa5b4a1b454b1 3 11 (-126205784793150) box19941_14_gram106 box19941_14_gram109
private theorem box19941_14_gram105_checked : box19941_14_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram93_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram105_run box19941_14_gram105_left_eq box19941_14_gram105_right_eq box19941_14_gram106_checked box19941_14_gram109_checked

def box19941_14_gram93 : Tree 12 := .split 1 0xb051 4 11 (44323107843746) box19941_14_gram94 box19941_14_gram105
private theorem box19941_14_gram93_checked : box19941_14_gram93.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram92_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram93_run box19941_14_gram93_left_eq box19941_14_gram93_right_eq box19941_14_gram94_checked box19941_14_gram105_checked

private def box19941_14_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram92_right.bind (run row19941Orientation.signs 12 0x71838173807387316532708187b381b365b2b671b731b031))).map Grid.toRows)
private def box19941_14_gram114_run0 : Option (Grid 12) := box19941_14_gram114_run0Rows.map Grid.ofRows
private theorem box19941_14_gram114_run0_eq : (box19941_14_gram92_right.bind (run row19941Orientation.signs 12 0x71838173807387316532708187b381b365b2b671b731b031)) = box19941_14_gram114_run0 := by decide +kernel

private theorem box19941_14_gram114_run : box19941_14_gram92_right.bind (run row19941Orientation.signs 12 0x71838173807387316532708187b381b365b2b671b731b031) = box19941_14_gram114_run0 :=
  box19941_14_gram114_run0_eq

private def box19941_14_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram114_run0 0 0 4 11 (44323107843746) false).map Grid.toRows)
private def box19941_14_gram114_left : Option (Grid 12) := box19941_14_gram114_leftRows.map Grid.ofRows
private theorem box19941_14_gram114_left_eq : splitChild? row19941Orientation.signs box19941_14_gram114_run0 0 0 4 11 (44323107843746) false = box19941_14_gram114_left := by decide +kernel

private def box19941_14_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_14_gram114_run0 0 0 4 11 (44323107843746) true).map Grid.toRows)
private def box19941_14_gram114_right : Option (Grid 12) := box19941_14_gram114_rightRows.map Grid.ofRows
private theorem box19941_14_gram114_right_eq : splitChild? row19941Orientation.signs box19941_14_gram114_run0 0 0 4 11 (44323107843746) true = box19941_14_gram114_right := by decide +kernel

private def box19941_14_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram114_left.bind (run row19941Orientation.signs 32 0x4098809480a3a04390626052603292719761a031403184b06180619886a763a750b491a4a974a174a8b387a374a372a3b073a2537253605297814371a341a531403174baa9b475b4a1b450b4748354b143b184b0))).map Grid.toRows)
private def box19941_14_gram115_run0 : Option (Grid 12) := box19941_14_gram115_run0Rows.map Grid.ofRows
private theorem box19941_14_gram115_run0_eq : (box19941_14_gram114_left.bind (run row19941Orientation.signs 32 0x4098809480a3a04390626052603292719761a031403184b06180619886a763a750b491a4a974a174a8b387a374a372a3b073a2537253605297814371a341a531403174baa9b475b4a1b450b4748354b143b184b0)) = box19941_14_gram115_run0 := by decide +kernel

private def box19941_14_gram115_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram115_run0.bind (run row19941Orientation.signs 10 0x4098809480a3a04390626052603292719761a031))).map Grid.toRows)
private def box19941_14_gram115_run32 : Option (Grid 12) := box19941_14_gram115_run32Rows.map Grid.ofRows
private theorem box19941_14_gram115_run32_eq : (box19941_14_gram115_run0.bind (run row19941Orientation.signs 10 0x4098809480a3a04390626052603292719761a031)) = box19941_14_gram115_run32 := by decide +kernel

private theorem box19941_14_gram115_run : box19941_14_gram114_left.bind (run row19941Orientation.signs 42 0x4098809480a3a04390626052603292719761a031403184b06180619886a763a750b491a4a974a174a8b387a374a372a3b073a2537253605297814371a341a531403174baa9b475b4a1b450b4748354b143b184b0) = box19941_14_gram115_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x4098809480a3a04390626052603292719761a031403184b06180619886a763a750b491a4a974a174a8b387a374a372a3b073a2537253605297814371a341a531403174baa9b475b4a1b450b4748354b143b184b0 box19941_14_gram115_run0_eq (box19941_14_gram115_run32_eq)

def box19941_14_gram115 : Tree 12 := .close 42 0x4098809480a3a04390626052603292719761a031403184b06180619886a763a750b491a4a974a174a8b387a374a372a3b073a2537253605297814371a341a531403174baa9b475b4a1b450b4748354b143b184b0
private theorem box19941_14_gram115_checked : box19941_14_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram114_left = true :=
  Tree.checkToFrom_close_eq box19941_14_gram115_run (by decide +kernel)

private def box19941_14_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram114_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b1403184b0b980b2404296b26560b4b07380739062b67143719271b3418731403164b06120b6a7b974917487b381b370b371838173b073a653605243b150b19781b671b341a34187319031403174baa5b4a1b4918487b381b3b07354b143b1b34184b0))).map Grid.toRows)
private def box19941_14_gram116_run0 : Option (Grid 12) := box19941_14_gram116_run0Rows.map Grid.ofRows
private theorem box19941_14_gram116_run0_eq : (box19941_14_gram114_right.bind (run row19941Orientation.signs 32 0x80949062605292b150b1403184b0b980b2404296b26560b4b07380739062b67143719271b3418731403164b06120b6a7b974917487b381b370b371838173b073a653605243b150b19781b671b341a34187319031403174baa5b4a1b4918487b381b3b07354b143b1b34184b0)) = box19941_14_gram116_run0 := by decide +kernel

private def box19941_14_gram116_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_14_gram116_run0.bind (run row19941Orientation.signs 22 0x80949062605292b150b1403184b0b980b2404296b26560b4b07380739062b67143719271b3418731403164b0))).map Grid.toRows)
private def box19941_14_gram116_run32 : Option (Grid 12) := box19941_14_gram116_run32Rows.map Grid.ofRows
private theorem box19941_14_gram116_run32_eq : (box19941_14_gram116_run0.bind (run row19941Orientation.signs 22 0x80949062605292b150b1403184b0b980b2404296b26560b4b07380739062b67143719271b3418731403164b0)) = box19941_14_gram116_run32 := by decide +kernel

private theorem box19941_14_gram116_run : box19941_14_gram114_right.bind (run row19941Orientation.signs 54 0x80949062605292b150b1403184b0b980b2404296b26560b4b07380739062b67143719271b3418731403164b06120b6a7b974917487b381b370b371838173b073a653605243b150b19781b671b341a34187319031403174baa5b4a1b4918487b381b3b07354b143b1b34184b0) = box19941_14_gram116_run32 :=
  run_from_eq row19941Orientation.signs 32 22 0x80949062605292b150b1403184b0b980b2404296b26560b4b07380739062b67143719271b3418731403164b06120b6a7b974917487b381b370b371838173b073a653605243b150b19781b671b341a34187319031403174baa5b4a1b4918487b381b3b07354b143b1b34184b0 box19941_14_gram116_run0_eq (box19941_14_gram116_run32_eq)

def box19941_14_gram116 : Tree 12 := .close 54 0x80949062605292b150b1403184b0b980b2404296b26560b4b07380739062b67143719271b3418731403164b06120b6a7b974917487b381b370b371838173b073a653605243b150b19781b671b341a34187319031403174baa5b4a1b4918487b381b3b07354b143b1b34184b0
private theorem box19941_14_gram116_checked : box19941_14_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram114_right = true :=
  Tree.checkToFrom_close_eq box19941_14_gram116_run (by decide +kernel)

def box19941_14_gram114 : Tree 12 := .split 12 0x71838173807387316532708187b381b365b2b671b731b031 4 11 (44323107843746) box19941_14_gram115 box19941_14_gram116
private theorem box19941_14_gram114_checked : box19941_14_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram92_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram114_run box19941_14_gram114_left_eq box19941_14_gram114_right_eq box19941_14_gram115_checked box19941_14_gram116_checked

def box19941_14_gram92 : Tree 12 := .split 0 0x0 1 11 (90676120585678) box19941_14_gram93 box19941_14_gram114
private theorem box19941_14_gram92_checked : box19941_14_gram92.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram90_right = true :=
  Tree.checkToFrom_split_eq box19941_14_gram92_run box19941_14_gram92_left_eq box19941_14_gram92_right_eq box19941_14_gram93_checked box19941_14_gram114_checked

def box19941_14_gram90 : Tree 12 := .split 0 0x0 3 11 (-138558942629654) box19941_14_gram91 box19941_14_gram92
theorem box19941_14_gram90_checked : box19941_14_gram90.checkToFrom row19941Orientation.signs (fun _ => false) box19941_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box19941_14_gram90_run box19941_14_gram90_left_eq box19941_14_gram90_right_eq box19941_14_gram91_checked box19941_14_gram92_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
