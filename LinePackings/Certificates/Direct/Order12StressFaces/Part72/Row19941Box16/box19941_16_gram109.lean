module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box16.Bounds

/-! # Gram checks for row 19941 on coherence interval 16

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_16_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram3_right.bind (run row19941Orientation.signs 1 0xb731))).map Grid.toRows)
private def box19941_16_gram109_run0 : Option (Grid 12) := box19941_16_gram109_run0Rows.map Grid.ofRows
private theorem box19941_16_gram109_run0_eq : (box19941_16_gram3_right.bind (run row19941Orientation.signs 1 0xb731)) = box19941_16_gram109_run0 := by decide +kernel

private theorem box19941_16_gram109_run : box19941_16_gram3_right.bind (run row19941Orientation.signs 1 0xb731) = box19941_16_gram109_run0 :=
  box19941_16_gram109_run0_eq

private def box19941_16_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram109_run0 0 0 4 11 (68405297885429) false).map Grid.toRows)
private def box19941_16_gram109_left : Option (Grid 12) := box19941_16_gram109_leftRows.map Grid.ofRows
private theorem box19941_16_gram109_left_eq : splitChild? row19941Orientation.signs box19941_16_gram109_run0 0 0 4 11 (68405297885429) false = box19941_16_gram109_left := by decide +kernel

private def box19941_16_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram109_run0 0 0 4 11 (68405297885429) true).map Grid.toRows)
private def box19941_16_gram109_right : Option (Grid 12) := box19941_16_gram109_rightRows.map Grid.ofRows
private theorem box19941_16_gram109_right_eq : splitChild? row19941Orientation.signs box19941_16_gram109_run0 0 0 4 11 (68405297885429) true = box19941_16_gram109_right := by decide +kernel

private theorem box19941_16_gram110_run : box19941_16_gram109_left.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram109_left :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram109_left

private def box19941_16_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram109_left 0 0 3 11 (-138108412509569) false).map Grid.toRows)
private def box19941_16_gram110_left : Option (Grid 12) := box19941_16_gram110_leftRows.map Grid.ofRows
private theorem box19941_16_gram110_left_eq : splitChild? row19941Orientation.signs box19941_16_gram109_left 0 0 3 11 (-138108412509569) false = box19941_16_gram110_left := by decide +kernel

private def box19941_16_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram109_left 0 0 3 11 (-138108412509569) true).map Grid.toRows)
private def box19941_16_gram110_right : Option (Grid 12) := box19941_16_gram110_rightRows.map Grid.ofRows
private theorem box19941_16_gram110_right_eq : splitChild? row19941Orientation.signs box19941_16_gram109_left 0 0 3 11 (-138108412509569) true = box19941_16_gram110_right := by decide +kernel

private def box19941_16_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram110_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram111_run0 : Option (Grid 12) := box19941_16_gram111_run0Rows.map Grid.ofRows
private theorem box19941_16_gram111_run0_eq : (box19941_16_gram110_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram111_run0 := by decide +kernel

private theorem box19941_16_gram111_run : box19941_16_gram110_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram111_run0 :=
  box19941_16_gram111_run0_eq

def box19941_16_gram111 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram111_checked : box19941_16_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram111_run (by decide +kernel)

private theorem box19941_16_gram112_run : box19941_16_gram110_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram110_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram110_right

private def box19941_16_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram110_right 0 0 1 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram112_left : Option (Grid 12) := box19941_16_gram112_leftRows.map Grid.ofRows
private theorem box19941_16_gram112_left_eq : splitChild? row19941Orientation.signs box19941_16_gram110_right 0 0 1 11 (91492429629098) false = box19941_16_gram112_left := by decide +kernel

private def box19941_16_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram110_right 0 0 1 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram112_right : Option (Grid 12) := box19941_16_gram112_rightRows.map Grid.ofRows
private theorem box19941_16_gram112_right_eq : splitChild? row19941Orientation.signs box19941_16_gram110_right 0 0 1 11 (91492429629098) true = box19941_16_gram112_right := by decide +kernel

private def box19941_16_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram112_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_16_gram113_run0 : Option (Grid 12) := box19941_16_gram113_run0Rows.map Grid.ofRows
private theorem box19941_16_gram113_run0_eq : (box19941_16_gram112_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_16_gram113_run0 := by decide +kernel

private theorem box19941_16_gram113_run : box19941_16_gram112_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_16_gram113_run0 :=
  box19941_16_gram113_run0_eq

private def box19941_16_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram113_run0 0 0 4 11 (45318166141760) false).map Grid.toRows)
private def box19941_16_gram113_left : Option (Grid 12) := box19941_16_gram113_leftRows.map Grid.ofRows
private theorem box19941_16_gram113_left_eq : splitChild? row19941Orientation.signs box19941_16_gram113_run0 0 0 4 11 (45318166141760) false = box19941_16_gram113_left := by decide +kernel

private def box19941_16_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram113_run0 0 0 4 11 (45318166141760) true).map Grid.toRows)
private def box19941_16_gram113_right : Option (Grid 12) := box19941_16_gram113_rightRows.map Grid.ofRows
private theorem box19941_16_gram113_right_eq : splitChild? row19941Orientation.signs box19941_16_gram113_run0 0 0 4 11 (45318166141760) true = box19941_16_gram113_right := by decide +kernel

private def box19941_16_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram113_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_16_gram114_run0 : Option (Grid 12) := box19941_16_gram114_run0Rows.map Grid.ofRows
private theorem box19941_16_gram114_run0_eq : (box19941_16_gram113_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_16_gram114_run0 := by decide +kernel

private theorem box19941_16_gram114_run : box19941_16_gram113_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_16_gram114_run0 :=
  box19941_16_gram114_run0_eq

private def box19941_16_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram114_run0 0 0 3 11 (-126343986941168) false).map Grid.toRows)
private def box19941_16_gram114_left : Option (Grid 12) := box19941_16_gram114_leftRows.map Grid.ofRows
private theorem box19941_16_gram114_left_eq : splitChild? row19941Orientation.signs box19941_16_gram114_run0 0 0 3 11 (-126343986941168) false = box19941_16_gram114_left := by decide +kernel

private def box19941_16_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram114_run0 0 0 3 11 (-126343986941168) true).map Grid.toRows)
private def box19941_16_gram114_right : Option (Grid 12) := box19941_16_gram114_rightRows.map Grid.ofRows
private theorem box19941_16_gram114_right_eq : splitChild? row19941Orientation.signs box19941_16_gram114_run0 0 0 3 11 (-126343986941168) true = box19941_16_gram114_right := by decide +kernel

private def box19941_16_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram114_left.bind (run row19941Orientation.signs 8 0x657171838173b073708193b887b381b3))).map Grid.toRows)
private def box19941_16_gram115_run0 : Option (Grid 12) := box19941_16_gram115_run0Rows.map Grid.ofRows
private theorem box19941_16_gram115_run0_eq : (box19941_16_gram114_left.bind (run row19941Orientation.signs 8 0x657171838173b073708193b887b381b3)) = box19941_16_gram115_run0 := by decide +kernel

private theorem box19941_16_gram115_run : box19941_16_gram114_left.bind (run row19941Orientation.signs 8 0x657171838173b073708193b887b381b3) = box19941_16_gram115_run0 :=
  box19941_16_gram115_run0_eq

private def box19941_16_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram115_run0 0 0 1 11 (79948863757263) false).map Grid.toRows)
private def box19941_16_gram115_left : Option (Grid 12) := box19941_16_gram115_leftRows.map Grid.ofRows
private theorem box19941_16_gram115_left_eq : splitChild? row19941Orientation.signs box19941_16_gram115_run0 0 0 1 11 (79948863757263) false = box19941_16_gram115_left := by decide +kernel

private def box19941_16_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram115_run0 0 0 1 11 (79948863757263) true).map Grid.toRows)
private def box19941_16_gram115_right : Option (Grid 12) := box19941_16_gram115_rightRows.map Grid.ofRows
private theorem box19941_16_gram115_right_eq : splitChild? row19941Orientation.signs box19941_16_gram115_run0 0 0 1 11 (79948863757263) true = box19941_16_gram115_right := by decide +kernel

private def box19941_16_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram115_left.bind (run row19941Orientation.signs 30 0xb6a760b4b671a67164b06120b6a760b4a6716120a8b3a1b36052653250b140b1a341632060b487b3b073b652605243b150b140b1b671b251b731b031))).map Grid.toRows)
private def box19941_16_gram116_run0 : Option (Grid 12) := box19941_16_gram116_run0Rows.map Grid.ofRows
private theorem box19941_16_gram116_run0_eq : (box19941_16_gram115_left.bind (run row19941Orientation.signs 30 0xb6a760b4b671a67164b06120b6a760b4a6716120a8b3a1b36052653250b140b1a341632060b487b3b073b652605243b150b140b1b671b251b731b031)) = box19941_16_gram116_run0 := by decide +kernel

private theorem box19941_16_gram116_run : box19941_16_gram115_left.bind (run row19941Orientation.signs 30 0xb6a760b4b671a67164b06120b6a760b4a6716120a8b3a1b36052653250b140b1a341632060b487b3b073b652605243b150b140b1b671b251b731b031) = box19941_16_gram116_run0 :=
  box19941_16_gram116_run0_eq

private def box19941_16_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram116_run0 0 0 4 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram116_left : Option (Grid 12) := box19941_16_gram116_leftRows.map Grid.ofRows
private theorem box19941_16_gram116_left_eq : splitChild? row19941Orientation.signs box19941_16_gram116_run0 0 0 4 11 (33774600269926) false = box19941_16_gram116_left := by decide +kernel

private def box19941_16_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram116_run0 0 0 4 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram116_right : Option (Grid 12) := box19941_16_gram116_rightRows.map Grid.ofRows
private theorem box19941_16_gram116_right_eq : splitChild? row19941Orientation.signs box19941_16_gram116_run0 0 0 4 11 (33774600269926) true = box19941_16_gram116_right := by decide +kernel

private def box19941_16_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram116_left.bind (run row19941Orientation.signs 32 0x9062605250b1923193b890b860b4b654b05480a3b0735062653263b164b06180b940b6a760b48694a8b3a0b3b7a380a3a0439062a671a051a34192319031403164b043bab6a7a5b4a3b4a1b460b4918454b143b1b671a67184b064b06120))).map Grid.toRows)
private def box19941_16_gram117_run0 : Option (Grid 12) := box19941_16_gram117_run0Rows.map Grid.ofRows
private theorem box19941_16_gram117_run0_eq : (box19941_16_gram116_left.bind (run row19941Orientation.signs 32 0x9062605250b1923193b890b860b4b654b05480a3b0735062653263b164b06180b940b6a760b48694a8b3a0b3b7a380a3a0439062a671a051a34192319031403164b043bab6a7a5b4a3b4a1b460b4918454b143b1b671a67184b064b06120)) = box19941_16_gram117_run0 := by decide +kernel

private def box19941_16_gram117_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram117_run0.bind (run row19941Orientation.signs 15 0x9062605250b1923193b890b860b4b654b05480a3b0735062653263b164b0))).map Grid.toRows)
private def box19941_16_gram117_run32 : Option (Grid 12) := box19941_16_gram117_run32Rows.map Grid.ofRows
private theorem box19941_16_gram117_run32_eq : (box19941_16_gram117_run0.bind (run row19941Orientation.signs 15 0x9062605250b1923193b890b860b4b654b05480a3b0735062653263b164b0)) = box19941_16_gram117_run32 := by decide +kernel

private theorem box19941_16_gram117_run : box19941_16_gram116_left.bind (run row19941Orientation.signs 47 0x9062605250b1923193b890b860b4b654b05480a3b0735062653263b164b06180b940b6a760b48694a8b3a0b3b7a380a3a0439062a671a051a34192319031403164b043bab6a7a5b4a3b4a1b460b4918454b143b1b671a67184b064b06120) = box19941_16_gram117_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x9062605250b1923193b890b860b4b654b05480a3b0735062653263b164b06180b940b6a760b48694a8b3a0b3b7a380a3a0439062a671a051a34192319031403164b043bab6a7a5b4a3b4a1b460b4918454b143b1b671a67184b064b06120 box19941_16_gram117_run0_eq (box19941_16_gram117_run32_eq)

def box19941_16_gram117 : Tree 12 := .close 47 0x9062605250b1923193b890b860b4b654b05480a3b0735062653263b164b06180b940b6a760b48694a8b3a0b3b7a380a3a0439062a671a051a34192319031403164b043bab6a7a5b4a3b4a1b460b4918454b143b1b671a67184b064b06120
private theorem box19941_16_gram117_checked : box19941_16_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram117_run (by decide +kernel)

private def box19941_16_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram116_right.bind (run row19941Orientation.signs 30 0x80949062927197617261618061b48694918480a3978184b064b0b6a7a0b4918480a3a6b1a0b1b671a051a34184b06120a5b4a1b461b460b454b140b1))).map Grid.toRows)
private def box19941_16_gram118_run0 : Option (Grid 12) := box19941_16_gram118_run0Rows.map Grid.ofRows
private theorem box19941_16_gram118_run0_eq : (box19941_16_gram116_right.bind (run row19941Orientation.signs 30 0x80949062927197617261618061b48694918480a3978184b064b0b6a7a0b4918480a3a6b1a0b1b671a051a34184b06120a5b4a1b461b460b454b140b1)) = box19941_16_gram118_run0 := by decide +kernel

private theorem box19941_16_gram118_run : box19941_16_gram116_right.bind (run row19941Orientation.signs 30 0x80949062927197617261618061b48694918480a3978184b064b0b6a7a0b4918480a3a6b1a0b1b671a051a34184b06120a5b4a1b461b460b454b140b1) = box19941_16_gram118_run0 :=
  box19941_16_gram118_run0_eq

def box19941_16_gram118 : Tree 12 := .close 30 0x80949062927197617261618061b48694918480a3978184b064b0b6a7a0b4918480a3a6b1a0b1b671a051a34184b06120a5b4a1b461b460b454b140b1
private theorem box19941_16_gram118_checked : box19941_16_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram118_run (by decide +kernel)

def box19941_16_gram116 : Tree 12 := .split 30 0xb6a760b4b671a67164b06120b6a760b4a6716120a8b3a1b36052653250b140b1a341632060b487b3b073b652605243b150b140b1b671b251b731b031 4 11 (33774600269926) box19941_16_gram117 box19941_16_gram118
private theorem box19941_16_gram116_checked : box19941_16_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram116_run box19941_16_gram116_left_eq box19941_16_gram116_right_eq box19941_16_gram117_checked box19941_16_gram118_checked

private def box19941_16_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram115_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram119_run0 : Option (Grid 12) := box19941_16_gram119_run0Rows.map Grid.ofRows
private theorem box19941_16_gram119_run0_eq : (box19941_16_gram115_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram119_run0 := by decide +kernel

private theorem box19941_16_gram119_run : box19941_16_gram115_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram119_run0 :=
  box19941_16_gram119_run0_eq

def box19941_16_gram119 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram119_checked : box19941_16_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram119_run (by decide +kernel)

def box19941_16_gram115 : Tree 12 := .split 8 0x657171838173b073708193b887b381b3 1 11 (79948863757263) box19941_16_gram116 box19941_16_gram119
private theorem box19941_16_gram115_checked : box19941_16_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram115_run box19941_16_gram115_left_eq box19941_16_gram115_right_eq box19941_16_gram116_checked box19941_16_gram119_checked

private def box19941_16_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram114_right.bind (run row19941Orientation.signs 12 0x65326320b073605250b1708165718173b073708187b381b3))).map Grid.toRows)
private def box19941_16_gram120_run0 : Option (Grid 12) := box19941_16_gram120_run0Rows.map Grid.ofRows
private theorem box19941_16_gram120_run0_eq : (box19941_16_gram114_right.bind (run row19941Orientation.signs 12 0x65326320b073605250b1708165718173b073708187b381b3)) = box19941_16_gram120_run0 := by decide +kernel

private theorem box19941_16_gram120_run : box19941_16_gram114_right.bind (run row19941Orientation.signs 12 0x65326320b073605250b1708165718173b073708187b381b3) = box19941_16_gram120_run0 :=
  box19941_16_gram120_run0_eq

private def box19941_16_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram120_run0 0 0 1 11 (79948863757263) false).map Grid.toRows)
private def box19941_16_gram120_left : Option (Grid 12) := box19941_16_gram120_leftRows.map Grid.ofRows
private theorem box19941_16_gram120_left_eq : splitChild? row19941Orientation.signs box19941_16_gram120_run0 0 0 1 11 (79948863757263) false = box19941_16_gram120_left := by decide +kernel

private def box19941_16_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram120_run0 0 0 1 11 (79948863757263) true).map Grid.toRows)
private def box19941_16_gram120_right : Option (Grid 12) := box19941_16_gram120_rightRows.map Grid.ofRows
private theorem box19941_16_gram120_right_eq : splitChild? row19941Orientation.signs box19941_16_gram120_run0 0 0 1 11 (79948863757263) true = box19941_16_gram120_right := by decide +kernel

private def box19941_16_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram120_left.bind (run row19941Orientation.signs 24 0xb671612060b46532b67164b0632061206052653250b140b1b67143516320b073b652605254b170b150b1b251b051b731))).map Grid.toRows)
private def box19941_16_gram121_run0 : Option (Grid 12) := box19941_16_gram121_run0Rows.map Grid.ofRows
private theorem box19941_16_gram121_run0_eq : (box19941_16_gram120_left.bind (run row19941Orientation.signs 24 0xb671612060b46532b67164b0632061206052653250b140b1b67143516320b073b652605254b170b150b1b251b051b731)) = box19941_16_gram121_run0 := by decide +kernel

private theorem box19941_16_gram121_run : box19941_16_gram120_left.bind (run row19941Orientation.signs 24 0xb671612060b46532b67164b0632061206052653250b140b1b67143516320b073b652605254b170b150b1b251b051b731) = box19941_16_gram121_run0 :=
  box19941_16_gram121_run0_eq

private def box19941_16_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram121_run0 0 0 4 11 (33774600269926) false).map Grid.toRows)
private def box19941_16_gram121_left : Option (Grid 12) := box19941_16_gram121_leftRows.map Grid.ofRows
private theorem box19941_16_gram121_left_eq : splitChild? row19941Orientation.signs box19941_16_gram121_run0 0 0 4 11 (33774600269926) false = box19941_16_gram121_left := by decide +kernel

private def box19941_16_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram121_run0 0 0 4 11 (33774600269926) true).map Grid.toRows)
private def box19941_16_gram121_right : Option (Grid 12) := box19941_16_gram121_rightRows.map Grid.ofRows
private theorem box19941_16_gram121_right_eq : splitChild? row19941Orientation.signs box19941_16_gram121_run0 0 0 4 11 (33774600269926) true = box19941_16_gram121_right := by decide +kernel

private def box19941_16_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram121_left.bind (run row19941Orientation.signs 32 0x84b08490b054b0a380a390625062605250b19031403143ba9286a0b460b4869493849184b654a8b3a0b382a3b073a253a0436532b671a341403184b064b063206120321043bab6a760b4a8b3b7a32153b671a6714351a34153414031612043baa2b5a5b4a3b4a1b460b454b164b0))).map Grid.toRows)
private def box19941_16_gram122_run0 : Option (Grid 12) := box19941_16_gram122_run0Rows.map Grid.ofRows
private theorem box19941_16_gram122_run0_eq : (box19941_16_gram121_left.bind (run row19941Orientation.signs 32 0x84b08490b054b0a380a390625062605250b19031403143ba9286a0b460b4869493849184b654a8b3a0b382a3b073a253a0436532b671a341403184b064b063206120321043bab6a760b4a8b3b7a32153b671a6714351a34153414031612043baa2b5a5b4a3b4a1b460b454b164b0)) = box19941_16_gram122_run0 := by decide +kernel

private def box19941_16_gram122_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram122_run0.bind (run row19941Orientation.signs 23 0x84b08490b054b0a380a390625062605250b19031403143ba9286a0b460b4869493849184b654a8b3a0b382a3b073))).map Grid.toRows)
private def box19941_16_gram122_run32 : Option (Grid 12) := box19941_16_gram122_run32Rows.map Grid.ofRows
private theorem box19941_16_gram122_run32_eq : (box19941_16_gram122_run0.bind (run row19941Orientation.signs 23 0x84b08490b054b0a380a390625062605250b19031403143ba9286a0b460b4869493849184b654a8b3a0b382a3b073)) = box19941_16_gram122_run32 := by decide +kernel

private theorem box19941_16_gram122_run : box19941_16_gram121_left.bind (run row19941Orientation.signs 55 0x84b08490b054b0a380a390625062605250b19031403143ba9286a0b460b4869493849184b654a8b3a0b382a3b073a253a0436532b671a341403184b064b063206120321043bab6a760b4a8b3b7a32153b671a6714351a34153414031612043baa2b5a5b4a3b4a1b460b454b164b0) = box19941_16_gram122_run32 :=
  run_from_eq row19941Orientation.signs 32 23 0x84b08490b054b0a380a390625062605250b19031403143ba9286a0b460b4869493849184b654a8b3a0b382a3b073a253a0436532b671a341403184b064b063206120321043bab6a760b4a8b3b7a32153b671a6714351a34153414031612043baa2b5a5b4a3b4a1b460b454b164b0 box19941_16_gram122_run0_eq (box19941_16_gram122_run32_eq)

def box19941_16_gram122 : Tree 12 := .close 55 0x84b08490b054b0a380a390625062605250b19031403143ba9286a0b460b4869493849184b654a8b3a0b382a3b073a253a0436532b671a341403184b064b063206120321043bab6a760b4a8b3b7a32153b671a6714351a34153414031612043baa2b5a5b4a3b4a1b460b454b164b0
private theorem box19941_16_gram122_checked : box19941_16_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram122_run (by decide +kernel)

private def box19941_16_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram121_right.bind (run row19941Orientation.signs 32 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184b964a9649564b65486b380b370b3b6a3b073956260526532a6b1b051a34184b064b063b043b061b0b730b6305310b054506261b460b4b65480a3653264b0b680b6a763758694a8b380a360526532a34164b0a630b6a76375a0b460b4a8b3a653b6714351a0519541a34184b064b0612075baa5b4a1b460b4918454b140b184b0))).map Grid.toRows)
private def box19941_16_gram123_run0 : Option (Grid 12) := box19941_16_gram123_run0Rows.map Grid.ofRows
private theorem box19941_16_gram123_run0_eq : (box19941_16_gram121_right.bind (run row19941Orientation.signs 32 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184b964a9649564b65486b380b370b3b6a3b073956260526532a6b1b051a34184b064b063b043b061b0b730b6305310b054506261b460b4b65480a3653264b0b680b6a763758694a8b380a360526532a34164b0a630b6a76375a0b460b4a8b3a653b6714351a0519541a34184b064b0612075baa5b4a1b460b4918454b140b184b0)) = box19941_16_gram123_run0 := by decide +kernel

private def box19941_16_gram123_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram123_run0.bind (run row19941Orientation.signs 32 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184b964a9649564b65486b380b370b3b6a3b073956260526532a6b1b051a34184b064b063b043b061b0b730b6305310b054506261b460b4b65480a3653264b0b680))).map Grid.toRows)
private def box19941_16_gram123_run32 : Option (Grid 12) := box19941_16_gram123_run32Rows.map Grid.ofRows
private theorem box19941_16_gram123_run32_eq : (box19941_16_gram123_run0.bind (run row19941Orientation.signs 32 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184b964a9649564b65486b380b370b3b6a3b073956260526532a6b1b051a34184b064b063b043b061b0b730b6305310b054506261b460b4b65480a3653264b0b680)) = box19941_16_gram123_run32 := by decide +kernel

private def box19941_16_gram123_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram123_run32.bind (run row19941Orientation.signs 32 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184))).map Grid.toRows)
private def box19941_16_gram123_run64 : Option (Grid 12) := box19941_16_gram123_run64Rows.map Grid.ofRows
private theorem box19941_16_gram123_run64_eq : (box19941_16_gram123_run32.bind (run row19941Orientation.signs 32 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184)) = box19941_16_gram123_run64 := by decide +kernel

private def box19941_16_gram123_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram123_run64.bind (run row19941Orientation.signs 6 0xb093b983b053936253629062))).map Grid.toRows)
private def box19941_16_gram123_run96 : Option (Grid 12) := box19941_16_gram123_run96Rows.map Grid.ofRows
private theorem box19941_16_gram123_run96_eq : (box19941_16_gram123_run64.bind (run row19941Orientation.signs 6 0xb093b983b053936253629062)) = box19941_16_gram123_run96 := by decide +kernel

private theorem box19941_16_gram123_run : box19941_16_gram121_right.bind (run row19941Orientation.signs 102 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184b964a9649564b65486b380b370b3b6a3b073956260526532a6b1b051a34184b064b063b043b061b0b730b6305310b054506261b460b4b65480a3653264b0b680b6a763758694a8b380a360526532a34164b0a630b6a76375a0b460b4a8b3a653b6714351a0519541a34184b064b0612075baa5b4a1b460b4918454b140b184b0) = box19941_16_gram123_run96 :=
  run_from_eq row19941Orientation.signs 32 70 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184b964a9649564b65486b380b370b3b6a3b073956260526532a6b1b051a34184b064b063b043b061b0b730b6305310b054506261b460b4b65480a3653264b0b680b6a763758694a8b380a360526532a34164b0a630b6a76375a0b460b4a8b3a653b6714351a0519541a34184b064b0612075baa5b4a1b460b4918454b140b184b0 box19941_16_gram123_run0_eq (run_from_eq row19941Orientation.signs 32 38 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184b964a9649564b65486b380b370b3b6a3b073956260526532a6b1b051a34184b064b063b043b061b0b730b6305310b054506261b460b4b65480a3653264b0b680 box19941_16_gram123_run32_eq (run_from_eq row19941Orientation.signs 32 6 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184 box19941_16_gram123_run64_eq (box19941_16_gram123_run96_eq)))

def box19941_16_gram123 : Tree 12 := .close 102 0xb093b983b05393625362906250626052b9426042653242b150b140b1927197615361726163b0b240713061302130321093b890b8649897a68496429621b5b2659265906561b460b486949184b964a9649564b65486b380b370b3b6a3b073956260526532a6b1b051a34184b064b063b043b061b0b730b6305310b054506261b460b4b65480a3653264b0b680b6a763758694a8b380a360526532a34164b0a630b6a76375a0b460b4a8b3a653b6714351a0519541a34184b064b0612075baa5b4a1b460b4918454b140b184b0
private theorem box19941_16_gram123_checked : box19941_16_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram123_run (by decide +kernel)

def box19941_16_gram121 : Tree 12 := .split 24 0xb671612060b46532b67164b0632061206052653250b140b1b67143516320b073b652605254b170b150b1b251b051b731 4 11 (33774600269926) box19941_16_gram122 box19941_16_gram123
private theorem box19941_16_gram121_checked : box19941_16_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram121_run box19941_16_gram121_left_eq box19941_16_gram121_right_eq box19941_16_gram122_checked box19941_16_gram123_checked

private def box19941_16_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram120_right.bind (run row19941Orientation.signs 32 0x809480a3a06390626052926590659564653264b063b0b63060b4b654653263b19571954164b06180b6a7869484b064b0a630b6a760b49184b654a8b3a0b3a6326532a0b1b671403184b064b06320612043bab6a77183a0738073a653a25360526532a5b150b1b671a34163206120a2b5a5b4a1b487b3a1b381b370b3b073605254b143b170b150b1b251b051b731))).map Grid.toRows)
private def box19941_16_gram124_run0 : Option (Grid 12) := box19941_16_gram124_run0Rows.map Grid.ofRows
private theorem box19941_16_gram124_run0_eq : (box19941_16_gram120_right.bind (run row19941Orientation.signs 32 0x809480a3a06390626052926590659564653264b063b0b63060b4b654653263b19571954164b06180b6a7869484b064b0a630b6a760b49184b654a8b3a0b3a6326532a0b1b671403184b064b06320612043bab6a77183a0738073a653a25360526532a5b150b1b671a34163206120a2b5a5b4a1b487b3a1b381b370b3b073605254b143b170b150b1b251b051b731)) = box19941_16_gram124_run0 := by decide +kernel

private def box19941_16_gram124_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram124_run0.bind (run row19941Orientation.signs 32 0x809480a3a06390626052926590659564653264b063b0b63060b4b654653263b19571954164b06180b6a7869484b064b0a630b6a760b49184b654a8b3a0b3a6326532a0b1b671403184b064b06320))).map Grid.toRows)
private def box19941_16_gram124_run32 : Option (Grid 12) := box19941_16_gram124_run32Rows.map Grid.ofRows
private theorem box19941_16_gram124_run32_eq : (box19941_16_gram124_run0.bind (run row19941Orientation.signs 32 0x809480a3a06390626052926590659564653264b063b0b63060b4b654653263b19571954164b06180b6a7869484b064b0a630b6a760b49184b654a8b3a0b3a6326532a0b1b671403184b064b06320)) = box19941_16_gram124_run32 := by decide +kernel

private def box19941_16_gram124_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram124_run32.bind (run row19941Orientation.signs 7 0x809480a3a0639062605292659065))).map Grid.toRows)
private def box19941_16_gram124_run64 : Option (Grid 12) := box19941_16_gram124_run64Rows.map Grid.ofRows
private theorem box19941_16_gram124_run64_eq : (box19941_16_gram124_run32.bind (run row19941Orientation.signs 7 0x809480a3a0639062605292659065)) = box19941_16_gram124_run64 := by decide +kernel

private theorem box19941_16_gram124_run : box19941_16_gram120_right.bind (run row19941Orientation.signs 71 0x809480a3a06390626052926590659564653264b063b0b63060b4b654653263b19571954164b06180b6a7869484b064b0a630b6a760b49184b654a8b3a0b3a6326532a0b1b671403184b064b06320612043bab6a77183a0738073a653a25360526532a5b150b1b671a34163206120a2b5a5b4a1b487b3a1b381b370b3b073605254b143b170b150b1b251b051b731) = box19941_16_gram124_run64 :=
  run_from_eq row19941Orientation.signs 32 39 0x809480a3a06390626052926590659564653264b063b0b63060b4b654653263b19571954164b06180b6a7869484b064b0a630b6a760b49184b654a8b3a0b3a6326532a0b1b671403184b064b06320612043bab6a77183a0738073a653a25360526532a5b150b1b671a34163206120a2b5a5b4a1b487b3a1b381b370b3b073605254b143b170b150b1b251b051b731 box19941_16_gram124_run0_eq (run_from_eq row19941Orientation.signs 32 7 0x809480a3a06390626052926590659564653264b063b0b63060b4b654653263b19571954164b06180b6a7869484b064b0a630b6a760b49184b654a8b3a0b3a6326532a0b1b671403184b064b06320 box19941_16_gram124_run32_eq (box19941_16_gram124_run64_eq))

def box19941_16_gram124 : Tree 12 := .close 71 0x809480a3a06390626052926590659564653264b063b0b63060b4b654653263b19571954164b06180b6a7869484b064b0a630b6a760b49184b654a8b3a0b3a6326532a0b1b671403184b064b06320612043bab6a77183a0738073a653a25360526532a5b150b1b671a34163206120a2b5a5b4a1b487b3a1b381b370b3b073605254b143b170b150b1b251b051b731
private theorem box19941_16_gram124_checked : box19941_16_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram124_run (by decide +kernel)

def box19941_16_gram120 : Tree 12 := .split 12 0x65326320b073605250b1708165718173b073708187b381b3 1 11 (79948863757263) box19941_16_gram121 box19941_16_gram124
private theorem box19941_16_gram120_checked : box19941_16_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram114_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram120_run box19941_16_gram120_left_eq box19941_16_gram120_right_eq box19941_16_gram121_checked box19941_16_gram124_checked

def box19941_16_gram114 : Tree 12 := .split 1 0xa1b4 3 11 (-126343986941168) box19941_16_gram115 box19941_16_gram120
private theorem box19941_16_gram114_checked : box19941_16_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram114_run box19941_16_gram114_left_eq box19941_16_gram114_right_eq box19941_16_gram115_checked box19941_16_gram120_checked

private def box19941_16_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram113_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4a05174baa5b4a1b454b1))).map Grid.toRows)
private def box19941_16_gram125_run0 : Option (Grid 12) := box19941_16_gram125_run0Rows.map Grid.ofRows
private theorem box19941_16_gram125_run0_eq : (box19941_16_gram113_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4a05174baa5b4a1b454b1)) = box19941_16_gram125_run0 := by decide +kernel

private theorem box19941_16_gram125_run : box19941_16_gram113_right.bind (run row19941Orientation.signs 8 0x70b4b07370b4a05174baa5b4a1b454b1) = box19941_16_gram125_run0 :=
  box19941_16_gram125_run0_eq

private def box19941_16_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram125_run0 0 0 3 11 (-126343986941168) false).map Grid.toRows)
private def box19941_16_gram125_left : Option (Grid 12) := box19941_16_gram125_leftRows.map Grid.ofRows
private theorem box19941_16_gram125_left_eq : splitChild? row19941Orientation.signs box19941_16_gram125_run0 0 0 3 11 (-126343986941168) false = box19941_16_gram125_left := by decide +kernel

private def box19941_16_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram125_run0 0 0 3 11 (-126343986941168) true).map Grid.toRows)
private def box19941_16_gram125_right : Option (Grid 12) := box19941_16_gram125_rightRows.map Grid.ofRows
private theorem box19941_16_gram125_right_eq : splitChild? row19941Orientation.signs box19941_16_gram125_run0 0 0 3 11 (-126343986941168) true = box19941_16_gram125_right := by decide +kernel

private def box19941_16_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram125_left.bind (run row19941Orientation.signs 32 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a65361536152653263206052653250b140b16571632061208173b073605250b1708174baa3b787b381b3b073b731))).map Grid.toRows)
private def box19941_16_gram126_run0 : Option (Grid 12) := box19941_16_gram126_run0Rows.map Grid.ofRows
private theorem box19941_16_gram126_run0_eq : (box19941_16_gram125_left.bind (run row19941Orientation.signs 32 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a65361536152653263206052653250b140b16571632061208173b073605250b1708174baa3b787b381b3b073b731)) = box19941_16_gram126_run0 := by decide +kernel

private def box19941_16_gram126_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram126_run0.bind (run row19941Orientation.signs 1 0xb6a7))).map Grid.toRows)
private def box19941_16_gram126_run32 : Option (Grid 12) := box19941_16_gram126_run32Rows.map Grid.ofRows
private theorem box19941_16_gram126_run32_eq : (box19941_16_gram126_run0.bind (run row19941Orientation.signs 1 0xb6a7)) = box19941_16_gram126_run32 := by decide +kernel

private theorem box19941_16_gram126_run : box19941_16_gram125_left.bind (run row19941Orientation.signs 33 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a65361536152653263206052653250b140b16571632061208173b073605250b1708174baa3b787b381b3b073b731) = box19941_16_gram126_run32 :=
  run_from_eq row19941Orientation.signs 32 1 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a65361536152653263206052653250b140b16571632061208173b073605250b1708174baa3b787b381b3b073b731 box19941_16_gram126_run0_eq (box19941_16_gram126_run32_eq)

private def box19941_16_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram126_run32 0 0 1 11 (79948863757263) false).map Grid.toRows)
private def box19941_16_gram126_left : Option (Grid 12) := box19941_16_gram126_leftRows.map Grid.ofRows
private theorem box19941_16_gram126_left_eq : splitChild? row19941Orientation.signs box19941_16_gram126_run32 0 0 1 11 (79948863757263) false = box19941_16_gram126_left := by decide +kernel

private def box19941_16_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram126_run32 0 0 1 11 (79948863757263) true).map Grid.toRows)
private def box19941_16_gram126_right : Option (Grid 12) := box19941_16_gram126_rightRows.map Grid.ofRows
private theorem box19941_16_gram126_right_eq : splitChild? row19941Orientation.signs box19941_16_gram126_run32 0 0 1 11 (79948863757263) true = box19941_16_gram126_right := by decide +kernel

private def box19941_16_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram126_left.bind (run row19941Orientation.signs 32 0x8094906292719761613061b463b0b68060b486949184976463b17261b05184b064b0b68061808694506264b1b051618061b460b486945062b67184b064b06120b6a760b4a6748073605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b731b0316120))).map Grid.toRows)
private def box19941_16_gram127_run0 : Option (Grid 12) := box19941_16_gram127_run0Rows.map Grid.ofRows
private theorem box19941_16_gram127_run0_eq : (box19941_16_gram126_left.bind (run row19941Orientation.signs 32 0x8094906292719761613061b463b0b68060b486949184976463b17261b05184b064b0b68061808694506264b1b051618061b460b486945062b67184b064b06120b6a760b4a6748073605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b731b0316120)) = box19941_16_gram127_run0 := by decide +kernel

private def box19941_16_gram127_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram127_run0.bind (run row19941Orientation.signs 29 0x8094906292719761613061b463b0b68060b486949184976463b17261b05184b064b0b68061808694506264b1b051618061b460b486945062b671))).map Grid.toRows)
private def box19941_16_gram127_run32 : Option (Grid 12) := box19941_16_gram127_run32Rows.map Grid.ofRows
private theorem box19941_16_gram127_run32_eq : (box19941_16_gram127_run0.bind (run row19941Orientation.signs 29 0x8094906292719761613061b463b0b68060b486949184976463b17261b05184b064b0b68061808694506264b1b051618061b460b486945062b671)) = box19941_16_gram127_run32 := by decide +kernel

private theorem box19941_16_gram127_run : box19941_16_gram126_left.bind (run row19941Orientation.signs 61 0x8094906292719761613061b463b0b68060b486949184976463b17261b05184b064b0b68061808694506264b1b051618061b460b486945062b67184b064b06120b6a760b4a6748073605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b731b0316120) = box19941_16_gram127_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0x8094906292719761613061b463b0b68060b486949184976463b17261b05184b064b0b68061808694506264b1b051618061b460b486945062b67184b064b06120b6a760b4a6748073605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b731b0316120 box19941_16_gram127_run0_eq (box19941_16_gram127_run32_eq)

def box19941_16_gram127 : Tree 12 := .close 61 0x8094906292719761613061b463b0b68060b486949184976463b17261b05184b064b0b68061808694506264b1b051618061b460b486945062b67184b064b06120b6a760b4a6748073605264b150b140b1b6717031612074ba71bab6a7a1b461b460b4a67487b3b073605274b164b150b140b1b671b731b0316120
private theorem box19941_16_gram127_checked : box19941_16_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram126_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram127_run (by decide +kernel)

private def box19941_16_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram126_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram128_run0 : Option (Grid 12) := box19941_16_gram128_run0Rows.map Grid.ofRows
private theorem box19941_16_gram128_run0_eq : (box19941_16_gram126_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram128_run0 := by decide +kernel

private theorem box19941_16_gram128_run : box19941_16_gram126_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram128_run0 :=
  box19941_16_gram128_run0_eq

def box19941_16_gram128 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram128_checked : box19941_16_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram126_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram128_run (by decide +kernel)

def box19941_16_gram126 : Tree 12 := .split 33 0xb6a760b4a67464b1b6a761b4a67464b1b671b6a7a65361536152653263206052653250b140b16571632061208173b073605250b1708174baa3b787b381b3b073b731 1 11 (79948863757263) box19941_16_gram127 box19941_16_gram128
private theorem box19941_16_gram126_checked : box19941_16_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram125_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram126_run box19941_16_gram126_left_eq box19941_16_gram126_right_eq box19941_16_gram127_checked box19941_16_gram128_checked

private def box19941_16_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram125_right.bind (run row19941Orientation.signs 12 0xb073653270816571632061208173605250b187b381b3b073))).map Grid.toRows)
private def box19941_16_gram129_run0 : Option (Grid 12) := box19941_16_gram129_run0Rows.map Grid.ofRows
private theorem box19941_16_gram129_run0_eq : (box19941_16_gram125_right.bind (run row19941Orientation.signs 12 0xb073653270816571632061208173605250b187b381b3b073)) = box19941_16_gram129_run0 := by decide +kernel

private theorem box19941_16_gram129_run : box19941_16_gram125_right.bind (run row19941Orientation.signs 12 0xb073653270816571632061208173605250b187b381b3b073) = box19941_16_gram129_run0 :=
  box19941_16_gram129_run0_eq

private def box19941_16_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram129_run0 0 0 1 11 (79948863757263) false).map Grid.toRows)
private def box19941_16_gram129_left : Option (Grid 12) := box19941_16_gram129_leftRows.map Grid.ofRows
private theorem box19941_16_gram129_left_eq : splitChild? row19941Orientation.signs box19941_16_gram129_run0 0 0 1 11 (79948863757263) false = box19941_16_gram129_left := by decide +kernel

private def box19941_16_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram129_run0 0 0 1 11 (79948863757263) true).map Grid.toRows)
private def box19941_16_gram129_right : Option (Grid 12) := box19941_16_gram129_rightRows.map Grid.ofRows
private theorem box19941_16_gram129_right_eq : splitChild? row19941Orientation.signs box19941_16_gram129_run0 0 0 1 11 (79948863757263) true = box19941_16_gram129_right := by decide +kernel

private def box19941_16_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram129_left.bind (run row19941Orientation.signs 24 0xb6a7a65360526532b671a3416320612060526532a5b150b14351632071baa1b4b073605254b170b150b140b1b051b731))).map Grid.toRows)
private def box19941_16_gram130_run0 : Option (Grid 12) := box19941_16_gram130_run0Rows.map Grid.ofRows
private theorem box19941_16_gram130_run0_eq : (box19941_16_gram129_left.bind (run row19941Orientation.signs 24 0xb6a7a65360526532b671a3416320612060526532a5b150b14351632071baa1b4b073605254b170b150b140b1b051b731)) = box19941_16_gram130_run0 := by decide +kernel

private theorem box19941_16_gram130_run : box19941_16_gram129_left.bind (run row19941Orientation.signs 24 0xb6a7a65360526532b671a3416320612060526532a5b150b14351632071baa1b4b073605254b170b150b140b1b051b731) = box19941_16_gram130_run0 :=
  box19941_16_gram130_run0_eq

private def box19941_16_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram130_run0 0 0 4 11 (56861732013594) false).map Grid.toRows)
private def box19941_16_gram130_left : Option (Grid 12) := box19941_16_gram130_leftRows.map Grid.ofRows
private theorem box19941_16_gram130_left_eq : splitChild? row19941Orientation.signs box19941_16_gram130_run0 0 0 4 11 (56861732013594) false = box19941_16_gram130_left := by decide +kernel

private def box19941_16_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram130_run0 0 0 4 11 (56861732013594) true).map Grid.toRows)
private def box19941_16_gram130_right : Option (Grid 12) := box19941_16_gram130_rightRows.map Grid.ofRows
private theorem box19941_16_gram130_right_eq : splitChild? row19941Orientation.signs box19941_16_gram130_run0 0 0 4 11 (56861732013594) true = box19941_16_gram130_right := by decide +kernel

private def box19941_16_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram130_left.bind (run row19941Orientation.signs 32 0x10b550b4b054b063506260526532b6a163b061b0b6305310321021b5b26561b460b4b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6546052653264b0b680b6a7637586946052653264b0b680a630b6a76375a3b460b48694a65364b1b6714351a051a34184b06120431075ba71baa5b4a1b461b4a0b460b454b140b164b0))).map Grid.toRows)
private def box19941_16_gram131_run0 : Option (Grid 12) := box19941_16_gram131_run0Rows.map Grid.ofRows
private theorem box19941_16_gram131_run0_eq : (box19941_16_gram130_left.bind (run row19941Orientation.signs 32 0x10b550b4b054b063506260526532b6a163b061b0b6305310321021b5b26561b460b4b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6546052653264b0b680b6a7637586946052653264b0b680a630b6a76375a3b460b48694a65364b1b6714351a051a34184b06120431075ba71baa5b4a1b461b4a0b460b454b140b164b0)) = box19941_16_gram131_run0 := by decide +kernel

private def box19941_16_gram131_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram131_run0.bind (run row19941Orientation.signs 32 0x10b550b4b054b063506260526532b6a163b061b0b6305310321021b5b26561b460b4b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6546052653264b0b680))).map Grid.toRows)
private def box19941_16_gram131_run32 : Option (Grid 12) := box19941_16_gram131_run32Rows.map Grid.ofRows
private theorem box19941_16_gram131_run32_eq : (box19941_16_gram131_run0.bind (run row19941Orientation.signs 32 0x10b550b4b054b063506260526532b6a163b061b0b6305310321021b5b26561b460b4b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6546052653264b0b680)) = box19941_16_gram131_run32 := by decide +kernel

private def box19941_16_gram131_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram131_run32.bind (run row19941Orientation.signs 4 0x10b550b4b054b063))).map Grid.toRows)
private def box19941_16_gram131_run64 : Option (Grid 12) := box19941_16_gram131_run64Rows.map Grid.ofRows
private theorem box19941_16_gram131_run64_eq : (box19941_16_gram131_run32.bind (run row19941Orientation.signs 4 0x10b550b4b054b063)) = box19941_16_gram131_run64 := by decide +kernel

private theorem box19941_16_gram131_run : box19941_16_gram130_left.bind (run row19941Orientation.signs 68 0x10b550b4b054b063506260526532b6a163b061b0b6305310321021b5b26561b460b4b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6546052653264b0b680b6a7637586946052653264b0b680a630b6a76375a3b460b48694a65364b1b6714351a051a34184b06120431075ba71baa5b4a1b461b4a0b460b454b140b164b0) = box19941_16_gram131_run64 :=
  run_from_eq row19941Orientation.signs 32 36 0x10b550b4b054b063506260526532b6a163b061b0b6305310321021b5b26561b460b4b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6546052653264b0b680b6a7637586946052653264b0b680a630b6a76375a3b460b48694a65364b1b6714351a051a34184b06120431075ba71baa5b4a1b461b4a0b460b454b140b164b0 box19941_16_gram131_run0_eq (run_from_eq row19941Orientation.signs 32 4 0x10b550b4b054b063506260526532b6a163b061b0b6305310321021b5b26561b460b4b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6546052653264b0b680 box19941_16_gram131_run32_eq (box19941_16_gram131_run64_eq))

def box19941_16_gram131 : Tree 12 := .close 68 0x10b550b4b054b063506260526532b6a163b061b0b6305310321021b5b26561b460b4b654b054506260526532b6a164b063b061b0b630b6a761b460b4b654a6546052653264b0b680b6a7637586946052653264b0b680a630b6a76375a3b460b48694a65364b1b6714351a051a34184b06120431075ba71baa5b4a1b461b4a0b460b454b140b164b0
private theorem box19941_16_gram131_checked : box19941_16_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram130_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram131_run (by decide +kernel)

private def box19941_16_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram130_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4))).map Grid.toRows)
private def box19941_16_gram132_run0 : Option (Grid 12) := box19941_16_gram132_run0Rows.map Grid.ofRows
private theorem box19941_16_gram132_run0_eq : (box19941_16_gram130_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4)) = box19941_16_gram132_run0 := by decide +kernel

private theorem box19941_16_gram132_run : box19941_16_gram130_right.bind (run row19941Orientation.signs 6 0xba71b7a1b74174ba71baa1b4) = box19941_16_gram132_run0 :=
  box19941_16_gram132_run0_eq

def box19941_16_gram132 : Tree 12 := .close 6 0xba71b7a1b74174ba71baa1b4
private theorem box19941_16_gram132_checked : box19941_16_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram130_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram132_run (by decide +kernel)

def box19941_16_gram130 : Tree 12 := .split 24 0xb6a7a65360526532b671a3416320612060526532a5b150b14351632071baa1b4b073605254b170b150b140b1b051b731 4 11 (56861732013594) box19941_16_gram131 box19941_16_gram132
private theorem box19941_16_gram130_checked : box19941_16_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram129_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram130_run box19941_16_gram130_left_eq box19941_16_gram130_right_eq box19941_16_gram131_checked box19941_16_gram132_checked

private def box19941_16_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram129_right.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b463b0b63060b4b654653263b1b05164b0b6806180b6a7869450626052a6b164b0b680b6a760b48694b6546532a6b1635164b0b6806180b6a761b48694a674978164b0b680b6a786949184a65360526532a34184b064b06320b6a78073a65360526532a5b1a3b150b140b1b67143516320612074ba71baa1b487b381b370b3b073605254b170b150b1b051b731))).map Grid.toRows)
private def box19941_16_gram133_run0 : Option (Grid 12) := box19941_16_gram133_run0Rows.map Grid.ofRows
private theorem box19941_16_gram133_run0_eq : (box19941_16_gram129_right.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b463b0b63060b4b654653263b1b05164b0b6806180b6a7869450626052a6b164b0b680b6a760b48694b6546532a6b1635164b0b6806180b6a761b48694a674978164b0b680b6a786949184a65360526532a34184b064b06320b6a78073a65360526532a5b1a3b150b140b1b67143516320612074ba71baa1b487b381b370b3b073605254b170b150b1b051b731)) = box19941_16_gram133_run0 := by decide +kernel

private def box19941_16_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram133_run0.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b463b0b63060b4b654653263b1b05164b0b6806180b6a7869450626052a6b164b0b680b6a760b48694b6546532a6b1635164b0b6806180b6a761b48694a674978164b0b680b6a786949184a653))).map Grid.toRows)
private def box19941_16_gram133_run32 : Option (Grid 12) := box19941_16_gram133_run32Rows.map Grid.ofRows
private theorem box19941_16_gram133_run32_eq : (box19941_16_gram133_run0.bind (run row19941Orientation.signs 32 0x80949062927197617261613061b463b0b63060b4b654653263b1b05164b0b6806180b6a7869450626052a6b164b0b680b6a760b48694b6546532a6b1635164b0b6806180b6a761b48694a674978164b0b680b6a786949184a653)) = box19941_16_gram133_run32 := by decide +kernel

private def box19941_16_gram133_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram133_run32.bind (run row19941Orientation.signs 13 0x80949062927197617261613061b463b0b63060b4b654653263b1))).map Grid.toRows)
private def box19941_16_gram133_run64 : Option (Grid 12) := box19941_16_gram133_run64Rows.map Grid.ofRows
private theorem box19941_16_gram133_run64_eq : (box19941_16_gram133_run32.bind (run row19941Orientation.signs 13 0x80949062927197617261613061b463b0b63060b4b654653263b1)) = box19941_16_gram133_run64 := by decide +kernel

private theorem box19941_16_gram133_run : box19941_16_gram129_right.bind (run row19941Orientation.signs 77 0x80949062927197617261613061b463b0b63060b4b654653263b1b05164b0b6806180b6a7869450626052a6b164b0b680b6a760b48694b6546532a6b1635164b0b6806180b6a761b48694a674978164b0b680b6a786949184a65360526532a34184b064b06320b6a78073a65360526532a5b1a3b150b140b1b67143516320612074ba71baa1b487b381b370b3b073605254b170b150b1b051b731) = box19941_16_gram133_run64 :=
  run_from_eq row19941Orientation.signs 32 45 0x80949062927197617261613061b463b0b63060b4b654653263b1b05164b0b6806180b6a7869450626052a6b164b0b680b6a760b48694b6546532a6b1635164b0b6806180b6a761b48694a674978164b0b680b6a786949184a65360526532a34184b064b06320b6a78073a65360526532a5b1a3b150b140b1b67143516320612074ba71baa1b487b381b370b3b073605254b170b150b1b051b731 box19941_16_gram133_run0_eq (run_from_eq row19941Orientation.signs 32 13 0x80949062927197617261613061b463b0b63060b4b654653263b1b05164b0b6806180b6a7869450626052a6b164b0b680b6a760b48694b6546532a6b1635164b0b6806180b6a761b48694a674978164b0b680b6a786949184a653 box19941_16_gram133_run32_eq (box19941_16_gram133_run64_eq))

def box19941_16_gram133 : Tree 12 := .close 77 0x80949062927197617261613061b463b0b63060b4b654653263b1b05164b0b6806180b6a7869450626052a6b164b0b680b6a760b48694b6546532a6b1635164b0b6806180b6a761b48694a674978164b0b680b6a786949184a65360526532a34184b064b06320b6a78073a65360526532a5b1a3b150b140b1b67143516320612074ba71baa1b487b381b370b3b073605254b170b150b1b051b731
private theorem box19941_16_gram133_checked : box19941_16_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram129_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram133_run (by decide +kernel)

def box19941_16_gram129 : Tree 12 := .split 12 0xb073653270816571632061208173605250b187b381b3b073 1 11 (79948863757263) box19941_16_gram130 box19941_16_gram133
private theorem box19941_16_gram129_checked : box19941_16_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram129_run box19941_16_gram129_left_eq box19941_16_gram129_right_eq box19941_16_gram130_checked box19941_16_gram133_checked

def box19941_16_gram125 : Tree 12 := .split 8 0x70b4b07370b4a05174baa5b4a1b454b1 3 11 (-126343986941168) box19941_16_gram126 box19941_16_gram129
private theorem box19941_16_gram125_checked : box19941_16_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram125_run box19941_16_gram125_left_eq box19941_16_gram125_right_eq box19941_16_gram126_checked box19941_16_gram129_checked

def box19941_16_gram113 : Tree 12 := .split 1 0xb051 4 11 (45318166141760) box19941_16_gram114 box19941_16_gram125
private theorem box19941_16_gram113_checked : box19941_16_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram112_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram113_run box19941_16_gram113_left_eq box19941_16_gram113_right_eq box19941_16_gram114_checked box19941_16_gram125_checked

private def box19941_16_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram112_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram134_run0 : Option (Grid 12) := box19941_16_gram134_run0Rows.map Grid.ofRows
private theorem box19941_16_gram134_run0_eq : (box19941_16_gram112_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram134_run0 := by decide +kernel

private theorem box19941_16_gram134_run : box19941_16_gram112_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram134_run0 :=
  box19941_16_gram134_run0_eq

def box19941_16_gram134 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram134_checked : box19941_16_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram112_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram134_run (by decide +kernel)

def box19941_16_gram112 : Tree 12 := .split 0 0x0 1 11 (91492429629098) box19941_16_gram113 box19941_16_gram134
private theorem box19941_16_gram112_checked : box19941_16_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram110_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram112_run box19941_16_gram112_left_eq box19941_16_gram112_right_eq box19941_16_gram113_checked box19941_16_gram134_checked

def box19941_16_gram110 : Tree 12 := .split 0 0x0 3 11 (-138108412509569) box19941_16_gram111 box19941_16_gram112
private theorem box19941_16_gram110_checked : box19941_16_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram109_left = true :=
  Tree.checkToFrom_split_eq box19941_16_gram110_run box19941_16_gram110_left_eq box19941_16_gram110_right_eq box19941_16_gram111_checked box19941_16_gram112_checked

private def box19941_16_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram109_right.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_16_gram135_run0 : Option (Grid 12) := box19941_16_gram135_run0Rows.map Grid.ofRows
private theorem box19941_16_gram135_run0_eq : (box19941_16_gram109_right.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_16_gram135_run0 := by decide +kernel

private theorem box19941_16_gram135_run : box19941_16_gram109_right.bind (run row19941Orientation.signs 1 0x74ba) = box19941_16_gram135_run0 :=
  box19941_16_gram135_run0_eq

private def box19941_16_gram135_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram135_run0 0 0 3 11 (-148580966414671) false).map Grid.toRows)
private def box19941_16_gram135_left : Option (Grid 12) := box19941_16_gram135_leftRows.map Grid.ofRows
private theorem box19941_16_gram135_left_eq : splitChild? row19941Orientation.signs box19941_16_gram135_run0 0 0 3 11 (-148580966414671) false = box19941_16_gram135_left := by decide +kernel

private def box19941_16_gram135_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram135_run0 0 0 3 11 (-148580966414671) true).map Grid.toRows)
private def box19941_16_gram135_right : Option (Grid 12) := box19941_16_gram135_rightRows.map Grid.ofRows
private theorem box19941_16_gram135_right_eq : splitChild? row19941Orientation.signs box19941_16_gram135_run0 0 0 3 11 (-148580966414671) true = box19941_16_gram135_right := by decide +kernel

private def box19941_16_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram135_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram136_run0 : Option (Grid 12) := box19941_16_gram136_run0Rows.map Grid.ofRows
private theorem box19941_16_gram136_run0_eq : (box19941_16_gram135_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram136_run0 := by decide +kernel

private theorem box19941_16_gram136_run : box19941_16_gram135_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram136_run0 :=
  box19941_16_gram136_run0_eq

def box19941_16_gram136 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram136_checked : box19941_16_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram135_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram136_run (by decide +kernel)

private theorem box19941_16_gram137_run : box19941_16_gram135_right.bind (run row19941Orientation.signs 0 0x0) = box19941_16_gram135_right :=
  run_from_zero row19941Orientation.signs 0 box19941_16_gram135_right

private def box19941_16_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram135_right 0 0 1 11 (91492429629098) false).map Grid.toRows)
private def box19941_16_gram137_left : Option (Grid 12) := box19941_16_gram137_leftRows.map Grid.ofRows
private theorem box19941_16_gram137_left_eq : splitChild? row19941Orientation.signs box19941_16_gram135_right 0 0 1 11 (91492429629098) false = box19941_16_gram137_left := by decide +kernel

private def box19941_16_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_16_gram135_right 0 0 1 11 (91492429629098) true).map Grid.toRows)
private def box19941_16_gram137_right : Option (Grid 12) := box19941_16_gram137_rightRows.map Grid.ofRows
private theorem box19941_16_gram137_right_eq : splitChild? row19941Orientation.signs box19941_16_gram135_right 0 0 1 11 (91492429629098) true = box19941_16_gram137_right := by decide +kernel

private def box19941_16_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram137_left.bind (run row19941Orientation.signs 15 0xba7171baa1b4b471b74174bab471b74174bab471b74174bab74174bab741))).map Grid.toRows)
private def box19941_16_gram138_run0 : Option (Grid 12) := box19941_16_gram138_run0Rows.map Grid.ofRows
private theorem box19941_16_gram138_run0_eq : (box19941_16_gram137_left.bind (run row19941Orientation.signs 15 0xba7171baa1b4b471b74174bab471b74174bab471b74174bab74174bab741)) = box19941_16_gram138_run0 := by decide +kernel

private theorem box19941_16_gram138_run : box19941_16_gram137_left.bind (run row19941Orientation.signs 15 0xba7171baa1b4b471b74174bab471b74174bab471b74174bab74174bab741) = box19941_16_gram138_run0 :=
  box19941_16_gram138_run0_eq

def box19941_16_gram138 : Tree 12 := .close 15 0xba7171baa1b4b471b74174bab471b74174bab471b74174bab74174bab741
private theorem box19941_16_gram138_checked : box19941_16_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram137_left = true :=
  Tree.checkToFrom_close_eq box19941_16_gram138_run (by decide +kernel)

private def box19941_16_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_16_gram137_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_16_gram139_run0 : Option (Grid 12) := box19941_16_gram139_run0Rows.map Grid.ofRows
private theorem box19941_16_gram139_run0_eq : (box19941_16_gram137_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_16_gram139_run0 := by decide +kernel

private theorem box19941_16_gram139_run : box19941_16_gram137_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_16_gram139_run0 :=
  box19941_16_gram139_run0_eq

def box19941_16_gram139 : Tree 12 := .close 1 0xb031
private theorem box19941_16_gram139_checked : box19941_16_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_16_gram139_run (by decide +kernel)

def box19941_16_gram137 : Tree 12 := .split 0 0x0 1 11 (91492429629098) box19941_16_gram138 box19941_16_gram139
private theorem box19941_16_gram137_checked : box19941_16_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram135_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram137_run box19941_16_gram137_left_eq box19941_16_gram137_right_eq box19941_16_gram138_checked box19941_16_gram139_checked

def box19941_16_gram135 : Tree 12 := .split 1 0x74ba 3 11 (-148580966414671) box19941_16_gram136 box19941_16_gram137
private theorem box19941_16_gram135_checked : box19941_16_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram109_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram135_run box19941_16_gram135_left_eq box19941_16_gram135_right_eq box19941_16_gram136_checked box19941_16_gram137_checked

def box19941_16_gram109 : Tree 12 := .split 1 0xb731 4 11 (68405297885429) box19941_16_gram110 box19941_16_gram135
theorem box19941_16_gram109_checked : box19941_16_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_16_gram3_right = true :=
  Tree.checkToFrom_split_eq box19941_16_gram109_run box19941_16_gram109_left_eq box19941_16_gram109_right_eq box19941_16_gram110_checked box19941_16_gram135_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
