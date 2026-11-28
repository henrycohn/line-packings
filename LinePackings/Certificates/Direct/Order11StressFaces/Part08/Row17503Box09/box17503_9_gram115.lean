module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram115_run : box17503_9_gram114_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram114_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram114_left

private def box17503_9_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram114_left 0 0 8 10 (-173368048372835) false).map Grid.toRows)
private def box17503_9_gram115_left : Option (Grid 11) := box17503_9_gram115_leftRows.map Grid.ofRows
private theorem box17503_9_gram115_left_eq : splitChild? row17503Orientation.signs box17503_9_gram114_left 0 0 8 10 (-173368048372835) false = box17503_9_gram115_left := by decide +kernel

private def box17503_9_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram114_left 0 0 8 10 (-173368048372835) true).map Grid.toRows)
private def box17503_9_gram115_right : Option (Grid 11) := box17503_9_gram115_rightRows.map Grid.ofRows
private theorem box17503_9_gram115_right_eq : splitChild? row17503Orientation.signs box17503_9_gram114_left 0 0 8 10 (-173368048372835) true = box17503_9_gram115_right := by decide +kernel

private def box17503_9_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram115_left.bind (run row17503Orientation.signs 2 0x918484a1))).map Grid.toRows)
private def box17503_9_gram116_run0 : Option (Grid 11) := box17503_9_gram116_run0Rows.map Grid.ofRows
private theorem box17503_9_gram116_run0_eq : (box17503_9_gram115_left.bind (run row17503Orientation.signs 2 0x918484a1)) = box17503_9_gram116_run0 := by decide +kernel

private theorem box17503_9_gram116_run : box17503_9_gram115_left.bind (run row17503Orientation.signs 2 0x918484a1) = box17503_9_gram116_run0 :=
  box17503_9_gram116_run0_eq

private def box17503_9_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram116_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram116_left : Option (Grid 11) := box17503_9_gram116_leftRows.map Grid.ofRows
private theorem box17503_9_gram116_left_eq : splitChild? row17503Orientation.signs box17503_9_gram116_run0 0 0 1 8 (125347651575098) false = box17503_9_gram116_left := by decide +kernel

private def box17503_9_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram116_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram116_right : Option (Grid 11) := box17503_9_gram116_rightRows.map Grid.ofRows
private theorem box17503_9_gram116_right_eq : splitChild? row17503Orientation.signs box17503_9_gram116_run0 0 0 1 8 (125347651575098) true = box17503_9_gram116_right := by decide +kernel

private def box17503_9_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram116_left.bind (run row17503Orientation.signs 8 0x518390a1a980a081a0419041918484a1408187318031))).map Grid.toRows)
private def box17503_9_gram117_run0 : Option (Grid 11) := box17503_9_gram117_run0Rows.map Grid.ofRows
private theorem box17503_9_gram117_run0_eq : (box17503_9_gram116_left.bind (run row17503Orientation.signs 8 0x518390a1a980a081a0419041918484a1408187318031)) = box17503_9_gram117_run0 := by decide +kernel

private def box17503_9_gram117_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram117_run0.bind (run row17503Orientation.signs 3 0x518390a1a980))).map Grid.toRows)
private def box17503_9_gram117_run8 : Option (Grid 11) := box17503_9_gram117_run8Rows.map Grid.ofRows
private theorem box17503_9_gram117_run8_eq : (box17503_9_gram117_run0.bind (run row17503Orientation.signs 3 0x518390a1a980)) = box17503_9_gram117_run8 := by decide +kernel

private theorem box17503_9_gram117_run : box17503_9_gram116_left.bind (run row17503Orientation.signs 11 0x518390a1a980a081a0419041918484a1408187318031) = box17503_9_gram117_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x518390a1a980a081a0419041918484a1408187318031 box17503_9_gram117_run0_eq (box17503_9_gram117_run8_eq)

private def box17503_9_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram117_run8 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram117_left : Option (Grid 11) := box17503_9_gram117_leftRows.map Grid.ofRows
private theorem box17503_9_gram117_left_eq : splitChild? row17503Orientation.signs box17503_9_gram117_run8 0 0 1 10 (60200535394214) false = box17503_9_gram117_left := by decide +kernel

private def box17503_9_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram117_run8 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram117_right : Option (Grid 11) := box17503_9_gram117_rightRows.map Grid.ofRows
private theorem box17503_9_gram117_right_eq : splitChild? row17503Orientation.signs box17503_9_gram117_run8 0 0 1 10 (60200535394214) true = box17503_9_gram117_right := by decide +kernel

private def box17503_9_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram117_left.bind (run row17503Orientation.signs 6 0x75a8908497a187a184a1a081))).map Grid.toRows)
private def box17503_9_gram118_run0 : Option (Grid 11) := box17503_9_gram118_run0Rows.map Grid.ofRows
private theorem box17503_9_gram118_run0_eq : (box17503_9_gram117_left.bind (run row17503Orientation.signs 6 0x75a8908497a187a184a1a081)) = box17503_9_gram118_run0 := by decide +kernel

private theorem box17503_9_gram118_run : box17503_9_gram117_left.bind (run row17503Orientation.signs 6 0x75a8908497a187a184a1a081) = box17503_9_gram118_run0 :=
  box17503_9_gram118_run0_eq

private def box17503_9_gram118_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram118_run0 0 0 8 10 (-185942216481570) false).map Grid.toRows)
private def box17503_9_gram118_left : Option (Grid 11) := box17503_9_gram118_leftRows.map Grid.ofRows
private theorem box17503_9_gram118_left_eq : splitChild? row17503Orientation.signs box17503_9_gram118_run0 0 0 8 10 (-185942216481570) false = box17503_9_gram118_left := by decide +kernel

private def box17503_9_gram118_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram118_run0 0 0 8 10 (-185942216481570) true).map Grid.toRows)
private def box17503_9_gram118_right : Option (Grid 11) := box17503_9_gram118_rightRows.map Grid.ofRows
private theorem box17503_9_gram118_right_eq : splitChild? row17503Orientation.signs box17503_9_gram118_run0 0 0 8 10 (-185942216481570) true = box17503_9_gram118_right := by decide +kernel

private def box17503_9_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram118_left.bind (run row17503Orientation.signs 8 0xa0855062a05260a1a6716571a27161a950a8a69772966194a05275a192a1a251a98064a951a850a851879184908497a190a1a08184a0a980))).map Grid.toRows)
private def box17503_9_gram119_run0 : Option (Grid 11) := box17503_9_gram119_run0Rows.map Grid.ofRows
private theorem box17503_9_gram119_run0_eq : (box17503_9_gram118_left.bind (run row17503Orientation.signs 8 0xa0855062a05260a1a6716571a27161a950a8a69772966194a05275a192a1a251a98064a951a850a851879184908497a190a1a08184a0a980)) = box17503_9_gram119_run0 := by decide +kernel

private def box17503_9_gram119_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram119_run0.bind (run row17503Orientation.signs 8 0xa0855062a05260a1a6716571a27161a950a8a69772966194a05275a192a1a251a98064a951a850a8))).map Grid.toRows)
private def box17503_9_gram119_run8 : Option (Grid 11) := box17503_9_gram119_run8Rows.map Grid.ofRows
private theorem box17503_9_gram119_run8_eq : (box17503_9_gram119_run0.bind (run row17503Orientation.signs 8 0xa0855062a05260a1a6716571a27161a950a8a69772966194a05275a192a1a251a98064a951a850a8)) = box17503_9_gram119_run8 := by decide +kernel

private def box17503_9_gram119_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram119_run8.bind (run row17503Orientation.signs 8 0xa0855062a05260a1a6716571a27161a950a8a69772966194))).map Grid.toRows)
private def box17503_9_gram119_run16 : Option (Grid 11) := box17503_9_gram119_run16Rows.map Grid.ofRows
private theorem box17503_9_gram119_run16_eq : (box17503_9_gram119_run8.bind (run row17503Orientation.signs 8 0xa0855062a05260a1a6716571a27161a950a8a69772966194)) = box17503_9_gram119_run16 := by decide +kernel

private def box17503_9_gram119_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram119_run16.bind (run row17503Orientation.signs 4 0xa0855062a05260a1))).map Grid.toRows)
private def box17503_9_gram119_run24 : Option (Grid 11) := box17503_9_gram119_run24Rows.map Grid.ofRows
private theorem box17503_9_gram119_run24_eq : (box17503_9_gram119_run16.bind (run row17503Orientation.signs 4 0xa0855062a05260a1)) = box17503_9_gram119_run24 := by decide +kernel

private theorem box17503_9_gram119_run : box17503_9_gram118_left.bind (run row17503Orientation.signs 28 0xa0855062a05260a1a6716571a27161a950a8a69772966194a05275a192a1a251a98064a951a850a851879184908497a190a1a08184a0a980) = box17503_9_gram119_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa0855062a05260a1a6716571a27161a950a8a69772966194a05275a192a1a251a98064a951a850a851879184908497a190a1a08184a0a980 box17503_9_gram119_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa0855062a05260a1a6716571a27161a950a8a69772966194a05275a192a1a251a98064a951a850a8 box17503_9_gram119_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa0855062a05260a1a6716571a27161a950a8a69772966194 box17503_9_gram119_run16_eq (box17503_9_gram119_run24_eq)))

def box17503_9_gram119 : Tree 11 := .close 28 0xa0855062a05260a1a6716571a27161a950a8a69772966194a05275a192a1a251a98064a951a850a851879184908497a190a1a08184a0a980
private theorem box17503_9_gram119_checked : box17503_9_gram119.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram118_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram119_run (by decide +kernel)

private def box17503_9_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram118_right.bind (run row17503Orientation.signs 8 0x9276728575a192a182a1a2512180215051a850a8518750a287a1a081))).map Grid.toRows)
private def box17503_9_gram120_run0 : Option (Grid 11) := box17503_9_gram120_run0Rows.map Grid.ofRows
private theorem box17503_9_gram120_run0_eq : (box17503_9_gram118_right.bind (run row17503Orientation.signs 8 0x9276728575a192a182a1a2512180215051a850a8518750a287a1a081)) = box17503_9_gram120_run0 := by decide +kernel

private def box17503_9_gram120_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram120_run0.bind (run row17503Orientation.signs 6 0x9276728575a192a182a1a251))).map Grid.toRows)
private def box17503_9_gram120_run8 : Option (Grid 11) := box17503_9_gram120_run8Rows.map Grid.ofRows
private theorem box17503_9_gram120_run8_eq : (box17503_9_gram120_run0.bind (run row17503Orientation.signs 6 0x9276728575a192a182a1a251)) = box17503_9_gram120_run8 := by decide +kernel

private theorem box17503_9_gram120_run : box17503_9_gram118_right.bind (run row17503Orientation.signs 14 0x9276728575a192a182a1a2512180215051a850a8518750a287a1a081) = box17503_9_gram120_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x9276728575a192a182a1a2512180215051a850a8518750a287a1a081 box17503_9_gram120_run0_eq (box17503_9_gram120_run8_eq)

def box17503_9_gram120 : Tree 11 := .close 14 0x9276728575a192a182a1a2512180215051a850a8518750a287a1a081
private theorem box17503_9_gram120_checked : box17503_9_gram120.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram118_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram120_run (by decide +kernel)

def box17503_9_gram118 : Tree 11 := .split 6 0x75a8908497a187a184a1a081 8 10 (-185942216481570) box17503_9_gram119 box17503_9_gram120
private theorem box17503_9_gram118_checked : box17503_9_gram118.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram117_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram118_run box17503_9_gram118_left_eq box17503_9_gram118_right_eq box17503_9_gram119_checked box17503_9_gram120_checked

private def box17503_9_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram117_right.bind (run row17503Orientation.signs 6 0x518353a897a1a980a310a081))).map Grid.toRows)
private def box17503_9_gram121_run0 : Option (Grid 11) := box17503_9_gram121_run0Rows.map Grid.ofRows
private theorem box17503_9_gram121_run0_eq : (box17503_9_gram117_right.bind (run row17503Orientation.signs 6 0x518353a897a1a980a310a081)) = box17503_9_gram121_run0 := by decide +kernel

private theorem box17503_9_gram121_run : box17503_9_gram117_right.bind (run row17503Orientation.signs 6 0x518353a897a1a980a310a081) = box17503_9_gram121_run0 :=
  box17503_9_gram121_run0_eq

private def box17503_9_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram121_run0 0 0 8 10 (-185942216481570) false).map Grid.toRows)
private def box17503_9_gram121_left : Option (Grid 11) := box17503_9_gram121_leftRows.map Grid.ofRows
private theorem box17503_9_gram121_left_eq : splitChild? row17503Orientation.signs box17503_9_gram121_run0 0 0 8 10 (-185942216481570) false = box17503_9_gram121_left := by decide +kernel

private def box17503_9_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram121_run0 0 0 8 10 (-185942216481570) true).map Grid.toRows)
private def box17503_9_gram121_right : Option (Grid 11) := box17503_9_gram121_rightRows.map Grid.ofRows
private theorem box17503_9_gram121_right_eq : splitChild? row17503Orientation.signs box17503_9_gram121_run0 0 0 8 10 (-185942216481570) true = box17503_9_gram121_right := by decide +kernel

private def box17503_9_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram121_left.bind (run row17503Orientation.signs 8 0xa2969276a28592a172a1a6718271218061a9a69797a67296619492a121a0a98064a99184908487a190a1a08184a0a980))).map Grid.toRows)
private def box17503_9_gram122_run0 : Option (Grid 11) := box17503_9_gram122_run0Rows.map Grid.ofRows
private theorem box17503_9_gram122_run0_eq : (box17503_9_gram121_left.bind (run row17503Orientation.signs 8 0xa2969276a28592a172a1a6718271218061a9a69797a67296619492a121a0a98064a99184908487a190a1a08184a0a980)) = box17503_9_gram122_run0 := by decide +kernel

private def box17503_9_gram122_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram122_run0.bind (run row17503Orientation.signs 8 0xa2969276a28592a172a1a6718271218061a9a69797a67296619492a121a0a980))).map Grid.toRows)
private def box17503_9_gram122_run8 : Option (Grid 11) := box17503_9_gram122_run8Rows.map Grid.ofRows
private theorem box17503_9_gram122_run8_eq : (box17503_9_gram122_run0.bind (run row17503Orientation.signs 8 0xa2969276a28592a172a1a6718271218061a9a69797a67296619492a121a0a980)) = box17503_9_gram122_run8 := by decide +kernel

private def box17503_9_gram122_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram122_run8.bind (run row17503Orientation.signs 8 0xa2969276a28592a172a1a67182712180))).map Grid.toRows)
private def box17503_9_gram122_run16 : Option (Grid 11) := box17503_9_gram122_run16Rows.map Grid.ofRows
private theorem box17503_9_gram122_run16_eq : (box17503_9_gram122_run8.bind (run row17503Orientation.signs 8 0xa2969276a28592a172a1a67182712180)) = box17503_9_gram122_run16 := by decide +kernel

private theorem box17503_9_gram122_run : box17503_9_gram121_left.bind (run row17503Orientation.signs 24 0xa2969276a28592a172a1a6718271218061a9a69797a67296619492a121a0a98064a99184908487a190a1a08184a0a980) = box17503_9_gram122_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0xa2969276a28592a172a1a6718271218061a9a69797a67296619492a121a0a98064a99184908487a190a1a08184a0a980 box17503_9_gram122_run0_eq (run_from_eq row17503Orientation.signs 8 8 0xa2969276a28592a172a1a6718271218061a9a69797a67296619492a121a0a980 box17503_9_gram122_run8_eq (box17503_9_gram122_run16_eq))

def box17503_9_gram122 : Tree 11 := .close 24 0xa2969276a28592a172a1a6718271218061a9a69797a67296619492a121a0a98064a99184908487a190a1a08184a0a980
private theorem box17503_9_gram122_checked : box17503_9_gram122.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram121_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram122_run (by decide +kernel)

private def box17503_9_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram121_right.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a182a17281a251218082a587a1a25151a8))).map Grid.toRows)
private def box17503_9_gram123_run0 : Option (Grid 11) := box17503_9_gram123_run0Rows.map Grid.ofRows
private theorem box17503_9_gram123_run0_eq : (box17503_9_gram121_right.bind (run row17503Orientation.signs 8 0x21877296927682a5a28592a182a17281a251218082a587a1a25151a8)) = box17503_9_gram123_run0 := by decide +kernel

private def box17503_9_gram123_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram123_run0.bind (run row17503Orientation.signs 6 0x21877296927682a5a28592a1))).map Grid.toRows)
private def box17503_9_gram123_run8 : Option (Grid 11) := box17503_9_gram123_run8Rows.map Grid.ofRows
private theorem box17503_9_gram123_run8_eq : (box17503_9_gram123_run0.bind (run row17503Orientation.signs 6 0x21877296927682a5a28592a1)) = box17503_9_gram123_run8 := by decide +kernel

private theorem box17503_9_gram123_run : box17503_9_gram121_right.bind (run row17503Orientation.signs 14 0x21877296927682a5a28592a182a17281a251218082a587a1a25151a8) = box17503_9_gram123_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21877296927682a5a28592a182a17281a251218082a587a1a25151a8 box17503_9_gram123_run0_eq (box17503_9_gram123_run8_eq)

def box17503_9_gram123 : Tree 11 := .close 14 0x21877296927682a5a28592a182a17281a251218082a587a1a25151a8
private theorem box17503_9_gram123_checked : box17503_9_gram123.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram121_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram123_run (by decide +kernel)

def box17503_9_gram121 : Tree 11 := .split 6 0x518353a897a1a980a310a081 8 10 (-185942216481570) box17503_9_gram122 box17503_9_gram123
private theorem box17503_9_gram121_checked : box17503_9_gram121.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram117_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram121_run box17503_9_gram121_left_eq box17503_9_gram121_right_eq box17503_9_gram122_checked box17503_9_gram123_checked

def box17503_9_gram117 : Tree 11 := .split 11 0x518390a1a980a081a0419041918484a1408187318031 1 10 (60200535394214) box17503_9_gram118 box17503_9_gram121
private theorem box17503_9_gram117_checked : box17503_9_gram117.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram116_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram117_run box17503_9_gram117_left_eq box17503_9_gram117_right_eq box17503_9_gram118_checked box17503_9_gram121_checked

private def box17503_9_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram116_right.bind (run row17503Orientation.signs 8 0x90a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031))).map Grid.toRows)
private def box17503_9_gram124_run0 : Option (Grid 11) := box17503_9_gram124_run0Rows.map Grid.ofRows
private theorem box17503_9_gram124_run0_eq : (box17503_9_gram116_right.bind (run row17503Orientation.signs 8 0x90a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031)) = box17503_9_gram124_run0 := by decide +kernel

private def box17503_9_gram124_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram124_run0.bind (run row17503Orientation.signs 8 0x90a1a0414031a98090a14381a0414031))).map Grid.toRows)
private def box17503_9_gram124_run8 : Option (Grid 11) := box17503_9_gram124_run8Rows.map Grid.ofRows
private theorem box17503_9_gram124_run8_eq : (box17503_9_gram124_run0.bind (run row17503Orientation.signs 8 0x90a1a0414031a98090a14381a0414031)) = box17503_9_gram124_run8 := by decide +kernel

private theorem box17503_9_gram124_run : box17503_9_gram116_right.bind (run row17503Orientation.signs 16 0x90a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031) = box17503_9_gram124_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x90a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031 box17503_9_gram124_run0_eq (box17503_9_gram124_run8_eq)

private def box17503_9_gram124_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram124_run8 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram124_left : Option (Grid 11) := box17503_9_gram124_leftRows.map Grid.ofRows
private theorem box17503_9_gram124_left_eq : splitChild? row17503Orientation.signs box17503_9_gram124_run8 0 0 1 10 (60200535394214) false = box17503_9_gram124_left := by decide +kernel

private def box17503_9_gram124_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram124_run8 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram124_right : Option (Grid 11) := box17503_9_gram124_rightRows.map Grid.ofRows
private theorem box17503_9_gram124_right_eq : splitChild? row17503Orientation.signs box17503_9_gram124_run8 0 0 1 10 (60200535394214) true = box17503_9_gram124_right := by decide +kernel

private def box17503_9_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram124_left.bind (run row17503Orientation.signs 8 0x619464a997a190a1a980918484a190a1a041))).map Grid.toRows)
private def box17503_9_gram125_run0 : Option (Grid 11) := box17503_9_gram125_run0Rows.map Grid.ofRows
private theorem box17503_9_gram125_run0_eq : (box17503_9_gram124_left.bind (run row17503Orientation.signs 8 0x619464a997a190a1a980918484a190a1a041)) = box17503_9_gram125_run0 := by decide +kernel

private def box17503_9_gram125_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram125_run0.bind (run row17503Orientation.signs 1 0x6194))).map Grid.toRows)
private def box17503_9_gram125_run8 : Option (Grid 11) := box17503_9_gram125_run8Rows.map Grid.ofRows
private theorem box17503_9_gram125_run8_eq : (box17503_9_gram125_run0.bind (run row17503Orientation.signs 1 0x6194)) = box17503_9_gram125_run8 := by decide +kernel

private theorem box17503_9_gram125_run : box17503_9_gram124_left.bind (run row17503Orientation.signs 9 0x619464a997a190a1a980918484a190a1a041) = box17503_9_gram125_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x619464a997a190a1a980918484a190a1a041 box17503_9_gram125_run0_eq (box17503_9_gram125_run8_eq)

private def box17503_9_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram125_run8 0 0 8 10 (-185942216481570) false).map Grid.toRows)
private def box17503_9_gram125_left : Option (Grid 11) := box17503_9_gram125_leftRows.map Grid.ofRows
private theorem box17503_9_gram125_left_eq : splitChild? row17503Orientation.signs box17503_9_gram125_run8 0 0 8 10 (-185942216481570) false = box17503_9_gram125_left := by decide +kernel

private def box17503_9_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram125_run8 0 0 8 10 (-185942216481570) true).map Grid.toRows)
private def box17503_9_gram125_right : Option (Grid 11) := box17503_9_gram125_rightRows.map Grid.ofRows
private theorem box17503_9_gram125_right_eq : splitChild? row17503Orientation.signs box17503_9_gram125_run8 0 0 8 10 (-185942216481570) true = box17503_9_gram125_right := by decide +kernel

private def box17503_9_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram125_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980))).map Grid.toRows)
private def box17503_9_gram126_run0 : Option (Grid 11) := box17503_9_gram126_run0Rows.map Grid.ofRows
private theorem box17503_9_gram126_run0_eq : (box17503_9_gram125_left.bind (run row17503Orientation.signs 8 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980)) = box17503_9_gram126_run0 := by decide +kernel

private def box17503_9_gram126_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram126_run0.bind (run row17503Orientation.signs 7 0xa085506265a160a1a671512061a9))).map Grid.toRows)
private def box17503_9_gram126_run8 : Option (Grid 11) := box17503_9_gram126_run8Rows.map Grid.ofRows
private theorem box17503_9_gram126_run8_eq : (box17503_9_gram126_run0.bind (run row17503Orientation.signs 7 0xa085506265a160a1a671512061a9)) = box17503_9_gram126_run8 := by decide +kernel

private theorem box17503_9_gram126_run : box17503_9_gram125_left.bind (run row17503Orientation.signs 15 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980) = box17503_9_gram126_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980 box17503_9_gram126_run0_eq (box17503_9_gram126_run8_eq)

def box17503_9_gram126 : Tree 11 := .close 15 0xa085506265a160a1a671512061a991a851a850a8a697718387a1a081a980
private theorem box17503_9_gram126_checked : box17503_9_gram126.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram125_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram126_run (by decide +kernel)

private def box17503_9_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram125_right.bind (run row17503Orientation.signs 8 0xa251218021305120a210321021a9927672a1a25121a051a8a980512050a8a081))).map Grid.toRows)
private def box17503_9_gram127_run0 : Option (Grid 11) := box17503_9_gram127_run0Rows.map Grid.ofRows
private theorem box17503_9_gram127_run0_eq : (box17503_9_gram125_right.bind (run row17503Orientation.signs 8 0xa251218021305120a210321021a9927672a1a25121a051a8a980512050a8a081)) = box17503_9_gram127_run0 := by decide +kernel

private def box17503_9_gram127_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram127_run0.bind (run row17503Orientation.signs 8 0xa251218021305120a210321021a99276))).map Grid.toRows)
private def box17503_9_gram127_run8 : Option (Grid 11) := box17503_9_gram127_run8Rows.map Grid.ofRows
private theorem box17503_9_gram127_run8_eq : (box17503_9_gram127_run0.bind (run row17503Orientation.signs 8 0xa251218021305120a210321021a99276)) = box17503_9_gram127_run8 := by decide +kernel

private theorem box17503_9_gram127_run : box17503_9_gram125_right.bind (run row17503Orientation.signs 16 0xa251218021305120a210321021a9927672a1a25121a051a8a980512050a8a081) = box17503_9_gram127_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0xa251218021305120a210321021a9927672a1a25121a051a8a980512050a8a081 box17503_9_gram127_run0_eq (box17503_9_gram127_run8_eq)

def box17503_9_gram127 : Tree 11 := .close 16 0xa251218021305120a210321021a9927672a1a25121a051a8a980512050a8a081
private theorem box17503_9_gram127_checked : box17503_9_gram127.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram125_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram127_run (by decide +kernel)

def box17503_9_gram125 : Tree 11 := .split 9 0x619464a997a190a1a980918484a190a1a041 8 10 (-185942216481570) box17503_9_gram126 box17503_9_gram127
private theorem box17503_9_gram125_checked : box17503_9_gram125.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram124_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram125_run box17503_9_gram125_left_eq box17503_9_gram125_right_eq box17503_9_gram126_checked box17503_9_gram127_checked

private def box17503_9_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram124_right.bind (run row17503Orientation.signs 8 0x90a121a0a98090a1a341a0414031a9804381908191a897a184a1a081a980))).map Grid.toRows)
private def box17503_9_gram128_run0 : Option (Grid 11) := box17503_9_gram128_run0Rows.map Grid.ofRows
private theorem box17503_9_gram128_run0_eq : (box17503_9_gram124_right.bind (run row17503Orientation.signs 8 0x90a121a0a98090a1a341a0414031a9804381908191a897a184a1a081a980)) = box17503_9_gram128_run0 := by decide +kernel

private def box17503_9_gram128_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram128_run0.bind (run row17503Orientation.signs 7 0x90a121a0a98090a1a341a0414031))).map Grid.toRows)
private def box17503_9_gram128_run8 : Option (Grid 11) := box17503_9_gram128_run8Rows.map Grid.ofRows
private theorem box17503_9_gram128_run8_eq : (box17503_9_gram128_run0.bind (run row17503Orientation.signs 7 0x90a121a0a98090a1a341a0414031)) = box17503_9_gram128_run8 := by decide +kernel

private theorem box17503_9_gram128_run : box17503_9_gram124_right.bind (run row17503Orientation.signs 15 0x90a121a0a98090a1a341a0414031a9804381908191a897a184a1a081a980) = box17503_9_gram128_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x90a121a0a98090a1a341a0414031a9804381908191a897a184a1a081a980 box17503_9_gram128_run0_eq (box17503_9_gram128_run8_eq)

private def box17503_9_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram128_run8 0 0 8 10 (-185942216481570) false).map Grid.toRows)
private def box17503_9_gram128_left : Option (Grid 11) := box17503_9_gram128_leftRows.map Grid.ofRows
private theorem box17503_9_gram128_left_eq : splitChild? row17503Orientation.signs box17503_9_gram128_run8 0 0 8 10 (-185942216481570) false = box17503_9_gram128_left := by decide +kernel

private def box17503_9_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram128_run8 0 0 8 10 (-185942216481570) true).map Grid.toRows)
private def box17503_9_gram128_right : Option (Grid 11) := box17503_9_gram128_rightRows.map Grid.ofRows
private theorem box17503_9_gram128_right_eq : splitChild? row17503Orientation.signs box17503_9_gram128_run8 0 0 8 10 (-185942216481570) true = box17503_9_gram128_right := by decide +kernel

private def box17503_9_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram128_left.bind (run row17503Orientation.signs 8 0x402142802180824084204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a1a081a980))).map Grid.toRows)
private def box17503_9_gram129_run0 : Option (Grid 11) := box17503_9_gram129_run0Rows.map Grid.ofRows
private theorem box17503_9_gram129_run0_eq : (box17503_9_gram128_left.bind (run row17503Orientation.signs 8 0x402142802180824084204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a1a081a980)) = box17503_9_gram129_run0 := by decide +kernel

private def box17503_9_gram129_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram129_run0.bind (run row17503Orientation.signs 8 0x402142802180824084204296927682a597a192a172a1a27142a021a064a9))).map Grid.toRows)
private def box17503_9_gram129_run8 : Option (Grid 11) := box17503_9_gram129_run8Rows.map Grid.ofRows
private theorem box17503_9_gram129_run8_eq : (box17503_9_gram129_run0.bind (run row17503Orientation.signs 8 0x402142802180824084204296927682a597a192a172a1a27142a021a064a9)) = box17503_9_gram129_run8 := by decide +kernel

private def box17503_9_gram129_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram129_run8.bind (run row17503Orientation.signs 7 0x4021428021808240842042969276))).map Grid.toRows)
private def box17503_9_gram129_run16 : Option (Grid 11) := box17503_9_gram129_run16Rows.map Grid.ofRows
private theorem box17503_9_gram129_run16_eq : (box17503_9_gram129_run8.bind (run row17503Orientation.signs 7 0x4021428021808240842042969276)) = box17503_9_gram129_run16 := by decide +kernel

private theorem box17503_9_gram129_run : box17503_9_gram128_left.bind (run row17503Orientation.signs 23 0x402142802180824084204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a1a081a980) = box17503_9_gram129_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x402142802180824084204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a1a081a980 box17503_9_gram129_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x402142802180824084204296927682a597a192a172a1a27142a021a064a9 box17503_9_gram129_run8_eq (box17503_9_gram129_run16_eq))

def box17503_9_gram129 : Tree 11 := .close 23 0x402142802180824084204296927682a597a192a172a1a27142a021a064a991a87296718387a184a192a1a081a980
private theorem box17503_9_gram129_checked : box17503_9_gram129.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram128_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram129_run (by decide +kernel)

private def box17503_9_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram128_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_9_gram130_run0 : Option (Grid 11) := box17503_9_gram130_run0Rows.map Grid.ofRows
private theorem box17503_9_gram130_run0_eq : (box17503_9_gram128_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_9_gram130_run0 := by decide +kernel

private theorem box17503_9_gram130_run : box17503_9_gram128_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_9_gram130_run0 :=
  box17503_9_gram130_run0_eq

private def box17503_9_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram130_run0 0 0 1 8 (137542440410966) false).map Grid.toRows)
private def box17503_9_gram130_left : Option (Grid 11) := box17503_9_gram130_leftRows.map Grid.ofRows
private theorem box17503_9_gram130_left_eq : splitChild? row17503Orientation.signs box17503_9_gram130_run0 0 0 1 8 (137542440410966) false = box17503_9_gram130_left := by decide +kernel

private def box17503_9_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram130_run0 0 0 1 8 (137542440410966) true).map Grid.toRows)
private def box17503_9_gram130_right : Option (Grid 11) := box17503_9_gram130_rightRows.map Grid.ofRows
private theorem box17503_9_gram130_right_eq : splitChild? row17503Orientation.signs box17503_9_gram130_run0 0 0 1 8 (137542440410966) true = box17503_9_gram130_right := by decide +kernel

private def box17503_9_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram130_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a85183a0818031))).map Grid.toRows)
private def box17503_9_gram131_run0 : Option (Grid 11) := box17503_9_gram131_run0Rows.map Grid.ofRows
private theorem box17503_9_gram131_run0_eq : (box17503_9_gram130_left.bind (run row17503Orientation.signs 8 0x927692a172a1a2512180215051a850a85183a0818031)) = box17503_9_gram131_run0 := by decide +kernel

private def box17503_9_gram131_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram131_run0.bind (run row17503Orientation.signs 3 0x927692a172a1))).map Grid.toRows)
private def box17503_9_gram131_run8 : Option (Grid 11) := box17503_9_gram131_run8Rows.map Grid.ofRows
private theorem box17503_9_gram131_run8_eq : (box17503_9_gram131_run0.bind (run row17503Orientation.signs 3 0x927692a172a1)) = box17503_9_gram131_run8 := by decide +kernel

private theorem box17503_9_gram131_run : box17503_9_gram130_left.bind (run row17503Orientation.signs 11 0x927692a172a1a2512180215051a850a85183a0818031) = box17503_9_gram131_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x927692a172a1a2512180215051a850a85183a0818031 box17503_9_gram131_run0_eq (box17503_9_gram131_run8_eq)

def box17503_9_gram131 : Tree 11 := .close 11 0x927692a172a1a2512180215051a850a85183a0818031
private theorem box17503_9_gram131_checked : box17503_9_gram131.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram130_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram131_run (by decide +kernel)

private def box17503_9_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram130_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0512051a850a8718387a1a0818031))).map Grid.toRows)
private def box17503_9_gram132_run0 : Option (Grid 11) := box17503_9_gram132_run0Rows.map Grid.ofRows
private theorem box17503_9_gram132_run0_eq : (box17503_9_gram130_right.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a25121a0512051a850a8718387a1a0818031)) = box17503_9_gram132_run0 := by decide +kernel

private def box17503_9_gram132_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram132_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251))).map Grid.toRows)
private def box17503_9_gram132_run8 : Option (Grid 11) := box17503_9_gram132_run8Rows.map Grid.ofRows
private theorem box17503_9_gram132_run8_eq : (box17503_9_gram132_run0.bind (run row17503Orientation.signs 8 0x21a921a77296927697a192a172a1a251)) = box17503_9_gram132_run8 := by decide +kernel

private theorem box17503_9_gram132_run : box17503_9_gram130_right.bind (run row17503Orientation.signs 16 0x21a921a77296927697a192a172a1a25121a0512051a850a8718387a1a0818031) = box17503_9_gram132_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x21a921a77296927697a192a172a1a25121a0512051a850a8718387a1a0818031 box17503_9_gram132_run0_eq (box17503_9_gram132_run8_eq)

def box17503_9_gram132 : Tree 11 := .close 16 0x21a921a77296927697a192a172a1a25121a0512051a850a8718387a1a0818031
private theorem box17503_9_gram132_checked : box17503_9_gram132.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram130_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram132_run (by decide +kernel)

def box17503_9_gram130 : Tree 11 := .split 1 0x53a8 1 8 (137542440410966) box17503_9_gram131 box17503_9_gram132
private theorem box17503_9_gram130_checked : box17503_9_gram130.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram128_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram130_run box17503_9_gram130_left_eq box17503_9_gram130_right_eq box17503_9_gram131_checked box17503_9_gram132_checked

def box17503_9_gram128 : Tree 11 := .split 15 0x90a121a0a98090a1a341a0414031a9804381908191a897a184a1a081a980 8 10 (-185942216481570) box17503_9_gram129 box17503_9_gram130
private theorem box17503_9_gram128_checked : box17503_9_gram128.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram124_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram128_run box17503_9_gram128_left_eq box17503_9_gram128_right_eq box17503_9_gram129_checked box17503_9_gram130_checked

def box17503_9_gram124 : Tree 11 := .split 16 0x90a1a0414031a98090a14381a041403191a8908384a1a98193814381a0818031 1 10 (60200535394214) box17503_9_gram125 box17503_9_gram128
private theorem box17503_9_gram124_checked : box17503_9_gram124.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram116_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram124_run box17503_9_gram124_left_eq box17503_9_gram124_right_eq box17503_9_gram125_checked box17503_9_gram128_checked

def box17503_9_gram116 : Tree 11 := .split 2 0x918484a1 1 8 (125347651575098) box17503_9_gram117 box17503_9_gram124
private theorem box17503_9_gram116_checked : box17503_9_gram116.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram115_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram116_run box17503_9_gram116_left_eq box17503_9_gram116_right_eq box17503_9_gram117_checked box17503_9_gram124_checked

private def box17503_9_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram115_right.bind (run row17503Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box17503_9_gram133_run0 : Option (Grid 11) := box17503_9_gram133_run0Rows.map Grid.ofRows
private theorem box17503_9_gram133_run0_eq : (box17503_9_gram115_right.bind (run row17503Orientation.signs 1 0x53a8)) = box17503_9_gram133_run0 := by decide +kernel

private theorem box17503_9_gram133_run : box17503_9_gram115_right.bind (run row17503Orientation.signs 1 0x53a8) = box17503_9_gram133_run0 :=
  box17503_9_gram133_run0_eq

private def box17503_9_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram133_run0 0 0 1 8 (125347651575098) false).map Grid.toRows)
private def box17503_9_gram133_left : Option (Grid 11) := box17503_9_gram133_leftRows.map Grid.ofRows
private theorem box17503_9_gram133_left_eq : splitChild? row17503Orientation.signs box17503_9_gram133_run0 0 0 1 8 (125347651575098) false = box17503_9_gram133_left := by decide +kernel

private def box17503_9_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram133_run0 0 0 1 8 (125347651575098) true).map Grid.toRows)
private def box17503_9_gram133_right : Option (Grid 11) := box17503_9_gram133_rightRows.map Grid.ofRows
private theorem box17503_9_gram133_right_eq : splitChild? row17503Orientation.signs box17503_9_gram133_run0 0 0 1 8 (125347651575098) true = box17503_9_gram133_right := by decide +kernel

private def box17503_9_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram133_left.bind (run row17503Orientation.signs 7 0xa04175a851a85183408187318031))).map Grid.toRows)
private def box17503_9_gram134_run0 : Option (Grid 11) := box17503_9_gram134_run0Rows.map Grid.ofRows
private theorem box17503_9_gram134_run0_eq : (box17503_9_gram133_left.bind (run row17503Orientation.signs 7 0xa04175a851a85183408187318031)) = box17503_9_gram134_run0 := by decide +kernel

private theorem box17503_9_gram134_run : box17503_9_gram133_left.bind (run row17503Orientation.signs 7 0xa04175a851a85183408187318031) = box17503_9_gram134_run0 :=
  box17503_9_gram134_run0_eq

private def box17503_9_gram134_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram134_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram134_left : Option (Grid 11) := box17503_9_gram134_leftRows.map Grid.ofRows
private theorem box17503_9_gram134_left_eq : splitChild? row17503Orientation.signs box17503_9_gram134_run0 0 0 1 10 (60200535394214) false = box17503_9_gram134_left := by decide +kernel

private def box17503_9_gram134_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram134_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram134_right : Option (Grid 11) := box17503_9_gram134_rightRows.map Grid.ofRows
private theorem box17503_9_gram134_right_eq : splitChild? row17503Orientation.signs box17503_9_gram134_run0 0 0 1 10 (60200535394214) true = box17503_9_gram134_right := by decide +kernel

private def box17503_9_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram134_left.bind (run row17503Orientation.signs 8 0x80212180821021a9927682a5a285728597a175a182a1a251873151879184718387a175a184a1a981))).map Grid.toRows)
private def box17503_9_gram135_run0 : Option (Grid 11) := box17503_9_gram135_run0Rows.map Grid.ofRows
private theorem box17503_9_gram135_run0_eq : (box17503_9_gram134_left.bind (run row17503Orientation.signs 8 0x80212180821021a9927682a5a285728597a175a182a1a251873151879184718387a175a184a1a981)) = box17503_9_gram135_run0 := by decide +kernel

private def box17503_9_gram135_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram135_run0.bind (run row17503Orientation.signs 8 0x80212180821021a9927682a5a285728597a175a182a1a251))).map Grid.toRows)
private def box17503_9_gram135_run8 : Option (Grid 11) := box17503_9_gram135_run8Rows.map Grid.ofRows
private theorem box17503_9_gram135_run8_eq : (box17503_9_gram135_run0.bind (run row17503Orientation.signs 8 0x80212180821021a9927682a5a285728597a175a182a1a251)) = box17503_9_gram135_run8 := by decide +kernel

private def box17503_9_gram135_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram135_run8.bind (run row17503Orientation.signs 4 0x80212180821021a9))).map Grid.toRows)
private def box17503_9_gram135_run16 : Option (Grid 11) := box17503_9_gram135_run16Rows.map Grid.ofRows
private theorem box17503_9_gram135_run16_eq : (box17503_9_gram135_run8.bind (run row17503Orientation.signs 4 0x80212180821021a9)) = box17503_9_gram135_run16 := by decide +kernel

private theorem box17503_9_gram135_run : box17503_9_gram134_left.bind (run row17503Orientation.signs 20 0x80212180821021a9927682a5a285728597a175a182a1a251873151879184718387a175a184a1a981) = box17503_9_gram135_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80212180821021a9927682a5a285728597a175a182a1a251873151879184718387a175a184a1a981 box17503_9_gram135_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80212180821021a9927682a5a285728597a175a182a1a251 box17503_9_gram135_run8_eq (box17503_9_gram135_run16_eq))

def box17503_9_gram135 : Tree 11 := .close 20 0x80212180821021a9927682a5a285728597a175a182a1a251873151879184718387a175a184a1a981
private theorem box17503_9_gram135_checked : box17503_9_gram135.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram134_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram135_run (by decide +kernel)

private def box17503_9_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram134_right.bind (run row17503Orientation.signs 8 0xa251518750a2718387a175a1a081a371))).map Grid.toRows)
private def box17503_9_gram136_run0 : Option (Grid 11) := box17503_9_gram136_run0Rows.map Grid.ofRows
private theorem box17503_9_gram136_run0_eq : (box17503_9_gram134_right.bind (run row17503Orientation.signs 8 0xa251518750a2718387a175a1a081a371)) = box17503_9_gram136_run0 := by decide +kernel

private theorem box17503_9_gram136_run : box17503_9_gram134_right.bind (run row17503Orientation.signs 8 0xa251518750a2718387a175a1a081a371) = box17503_9_gram136_run0 :=
  box17503_9_gram136_run0_eq

private def box17503_9_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram136_run0 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram136_left : Option (Grid 11) := box17503_9_gram136_leftRows.map Grid.ofRows
private theorem box17503_9_gram136_left_eq : splitChild? row17503Orientation.signs box17503_9_gram136_run0 0 0 8 10 (-160793880264100) false = box17503_9_gram136_left := by decide +kernel

private def box17503_9_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram136_run0 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram136_right : Option (Grid 11) := box17503_9_gram136_rightRows.map Grid.ofRows
private theorem box17503_9_gram136_right_eq : splitChild? row17503Orientation.signs box17503_9_gram136_run0 0 0 8 10 (-160793880264100) true = box17503_9_gram136_right := by decide +kernel

private def box17503_9_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram136_left.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a891849084a08184a0))).map Grid.toRows)
private def box17503_9_gram137_run0 : Option (Grid 11) := box17503_9_gram137_run0Rows.map Grid.ofRows
private theorem box17503_9_gram137_run0_eq : (box17503_9_gram136_left.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a891849084a08184a0)) = box17503_9_gram137_run0 := by decide +kernel

private def box17503_9_gram137_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram137_run0.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a251a980))).map Grid.toRows)
private def box17503_9_gram137_run8 : Option (Grid 11) := box17503_9_gram137_run8Rows.map Grid.ofRows
private theorem box17503_9_gram137_run8_eq : (box17503_9_gram137_run0.bind (run row17503Orientation.signs 8 0x9276728597a175a192a182a1a2818271a251a980)) = box17503_9_gram137_run8 := by decide +kernel

private def box17503_9_gram137_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram137_run8.bind (run row17503Orientation.signs 2 0x92767285))).map Grid.toRows)
private def box17503_9_gram137_run16 : Option (Grid 11) := box17503_9_gram137_run16Rows.map Grid.ofRows
private theorem box17503_9_gram137_run16_eq : (box17503_9_gram137_run8.bind (run row17503Orientation.signs 2 0x92767285)) = box17503_9_gram137_run16 := by decide +kernel

private theorem box17503_9_gram137_run : box17503_9_gram136_left.bind (run row17503Orientation.signs 18 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a891849084a08184a0) = box17503_9_gram137_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a891849084a08184a0 box17503_9_gram137_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x9276728597a175a192a182a1a2818271a251a980 box17503_9_gram137_run8_eq (box17503_9_gram137_run16_eq))

def box17503_9_gram137 : Tree 11 := .close 18 0x9276728597a175a192a182a1a2818271a251a9802180215051a850a891849084a08184a0
private theorem box17503_9_gram137_checked : box17503_9_gram137.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram136_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram137_run (by decide +kernel)

private def box17503_9_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram136_right.bind (run row17503Orientation.signs 8 0x108380a2a082a28182a02130321032a821a882a5a28582a1a381a081))).map Grid.toRows)
private def box17503_9_gram138_run0 : Option (Grid 11) := box17503_9_gram138_run0Rows.map Grid.ofRows
private theorem box17503_9_gram138_run0_eq : (box17503_9_gram136_right.bind (run row17503Orientation.signs 8 0x108380a2a082a28182a02130321032a821a882a5a28582a1a381a081)) = box17503_9_gram138_run0 := by decide +kernel

private def box17503_9_gram138_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram138_run0.bind (run row17503Orientation.signs 6 0x108380a2a082a28182a02130))).map Grid.toRows)
private def box17503_9_gram138_run8 : Option (Grid 11) := box17503_9_gram138_run8Rows.map Grid.ofRows
private theorem box17503_9_gram138_run8_eq : (box17503_9_gram138_run0.bind (run row17503Orientation.signs 6 0x108380a2a082a28182a02130)) = box17503_9_gram138_run8 := by decide +kernel

private theorem box17503_9_gram138_run : box17503_9_gram136_right.bind (run row17503Orientation.signs 14 0x108380a2a082a28182a02130321032a821a882a5a28582a1a381a081) = box17503_9_gram138_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x108380a2a082a28182a02130321032a821a882a5a28582a1a381a081 box17503_9_gram138_run0_eq (box17503_9_gram138_run8_eq)

def box17503_9_gram138 : Tree 11 := .close 14 0x108380a2a082a28182a02130321032a821a882a5a28582a1a381a081
private theorem box17503_9_gram138_checked : box17503_9_gram138.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram136_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram138_run (by decide +kernel)

def box17503_9_gram136 : Tree 11 := .split 8 0xa251518750a2718387a175a1a081a371 8 10 (-160793880264100) box17503_9_gram137 box17503_9_gram138
private theorem box17503_9_gram136_checked : box17503_9_gram136.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram134_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram136_run box17503_9_gram136_left_eq box17503_9_gram136_right_eq box17503_9_gram137_checked box17503_9_gram138_checked

def box17503_9_gram134 : Tree 11 := .split 7 0xa04175a851a85183408187318031 1 10 (60200535394214) box17503_9_gram135 box17503_9_gram136
private theorem box17503_9_gram134_checked : box17503_9_gram134.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram133_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram134_run box17503_9_gram134_left_eq box17503_9_gram134_right_eq box17503_9_gram135_checked box17503_9_gram136_checked

private def box17503_9_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram133_right.bind (run row17503Orientation.signs 5 0xa3414031438184a18031))).map Grid.toRows)
private def box17503_9_gram139_run0 : Option (Grid 11) := box17503_9_gram139_run0Rows.map Grid.ofRows
private theorem box17503_9_gram139_run0_eq : (box17503_9_gram133_right.bind (run row17503Orientation.signs 5 0xa3414031438184a18031)) = box17503_9_gram139_run0 := by decide +kernel

private theorem box17503_9_gram139_run : box17503_9_gram133_right.bind (run row17503Orientation.signs 5 0xa3414031438184a18031) = box17503_9_gram139_run0 :=
  box17503_9_gram139_run0_eq

private def box17503_9_gram139_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram139_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram139_left : Option (Grid 11) := box17503_9_gram139_leftRows.map Grid.ofRows
private theorem box17503_9_gram139_left_eq : splitChild? row17503Orientation.signs box17503_9_gram139_run0 0 0 1 10 (60200535394214) false = box17503_9_gram139_left := by decide +kernel

private def box17503_9_gram139_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram139_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram139_right : Option (Grid 11) := box17503_9_gram139_rightRows.map Grid.ofRows
private theorem box17503_9_gram139_right_eq : splitChild? row17503Orientation.signs box17503_9_gram139_run0 0 0 1 10 (60200535394214) true = box17503_9_gram139_right := by decide +kernel

private def box17503_9_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram139_left.bind (run row17503Orientation.signs 8 0xa9805183908390439381438153a8918484a1a081a041))).map Grid.toRows)
private def box17503_9_gram140_run0 : Option (Grid 11) := box17503_9_gram140_run0Rows.map Grid.ofRows
private theorem box17503_9_gram140_run0_eq : (box17503_9_gram139_left.bind (run row17503Orientation.signs 8 0xa9805183908390439381438153a8918484a1a081a041)) = box17503_9_gram140_run0 := by decide +kernel

private def box17503_9_gram140_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram140_run0.bind (run row17503Orientation.signs 3 0xa98051839083))).map Grid.toRows)
private def box17503_9_gram140_run8 : Option (Grid 11) := box17503_9_gram140_run8Rows.map Grid.ofRows
private theorem box17503_9_gram140_run8_eq : (box17503_9_gram140_run0.bind (run row17503Orientation.signs 3 0xa98051839083)) = box17503_9_gram140_run8 := by decide +kernel

private theorem box17503_9_gram140_run : box17503_9_gram139_left.bind (run row17503Orientation.signs 11 0xa9805183908390439381438153a8918484a1a081a041) = box17503_9_gram140_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0xa9805183908390439381438153a8918484a1a081a041 box17503_9_gram140_run0_eq (box17503_9_gram140_run8_eq)

private def box17503_9_gram140_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram140_run8 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram140_left : Option (Grid 11) := box17503_9_gram140_leftRows.map Grid.ofRows
private theorem box17503_9_gram140_left_eq : splitChild? row17503Orientation.signs box17503_9_gram140_run8 0 0 8 10 (-160793880264100) false = box17503_9_gram140_left := by decide +kernel

private def box17503_9_gram140_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram140_run8 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram140_right : Option (Grid 11) := box17503_9_gram140_rightRows.map Grid.ofRows
private theorem box17503_9_gram140_right_eq : splitChild? row17503Orientation.signs box17503_9_gram140_run8 0 0 8 10 (-160793880264100) true = box17503_9_gram140_right := by decide +kernel

private def box17503_9_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram140_left.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1a251a98051a8908484a190a1a081a980))).map Grid.toRows)
private def box17503_9_gram141_run0 : Option (Grid 11) := box17503_9_gram141_run0Rows.map Grid.ofRows
private theorem box17503_9_gram141_run0_eq : (box17503_9_gram140_left.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1a251a98051a8908484a190a1a081a980)) = box17503_9_gram141_run0 := by decide +kernel

private def box17503_9_gram141_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram141_run0.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1))).map Grid.toRows)
private def box17503_9_gram141_run8 : Option (Grid 11) := box17503_9_gram141_run8Rows.map Grid.ofRows
private theorem box17503_9_gram141_run8_eq : (box17503_9_gram141_run0.bind (run row17503Orientation.signs 8 0x813232818231218082302130321021a9927682a597a172a1)) = box17503_9_gram141_run8 := by decide +kernel

private def box17503_9_gram141_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram141_run8.bind (run row17503Orientation.signs 4 0x8132328182312180))).map Grid.toRows)
private def box17503_9_gram141_run16 : Option (Grid 11) := box17503_9_gram141_run16Rows.map Grid.ofRows
private theorem box17503_9_gram141_run16_eq : (box17503_9_gram141_run8.bind (run row17503Orientation.signs 4 0x8132328182312180)) = box17503_9_gram141_run16 := by decide +kernel

private theorem box17503_9_gram141_run : box17503_9_gram140_left.bind (run row17503Orientation.signs 20 0x813232818231218082302130321021a9927682a597a172a1a251a98051a8908484a190a1a081a980) = box17503_9_gram141_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x813232818231218082302130321021a9927682a597a172a1a251a98051a8908484a190a1a081a980 box17503_9_gram141_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x813232818231218082302130321021a9927682a597a172a1 box17503_9_gram141_run8_eq (box17503_9_gram141_run16_eq))

def box17503_9_gram141 : Tree 11 := .close 20 0x813232818231218082302130321021a9927682a597a172a1a251a98051a8908484a190a1a081a980
private theorem box17503_9_gram141_checked : box17503_9_gram141.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram140_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram141_run (by decide +kernel)

private def box17503_9_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram140_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98021a951879276a285904397a175a182a172a14381a25151a887a184a1a081))).map Grid.toRows)
private def box17503_9_gram142_run0 : Option (Grid 11) := box17503_9_gram142_run0Rows.map Grid.ofRows
private theorem box17503_9_gram142_run0_eq : (box17503_9_gram140_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98021a951879276a285904397a175a182a172a14381a25151a887a184a1a081)) = box17503_9_gram142_run0 := by decide +kernel

private def box17503_9_gram142_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram142_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98021a951879276a285904397a175a1))).map Grid.toRows)
private def box17503_9_gram142_run8 : Option (Grid 11) := box17503_9_gram142_run8Rows.map Grid.ofRows
private theorem box17503_9_gram142_run8_eq : (box17503_9_gram142_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0a98021a951879276a285904397a175a1)) = box17503_9_gram142_run8 := by decide +kernel

private def box17503_9_gram142_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram142_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0))).map Grid.toRows)
private def box17503_9_gram142_run16 : Option (Grid 11) := box17503_9_gram142_run16Rows.map Grid.ofRows
private theorem box17503_9_gram142_run16_eq : (box17503_9_gram142_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a021a0)) = box17503_9_gram142_run16 := by decide +kernel

private theorem box17503_9_gram142_run : box17503_9_gram140_right.bind (run row17503Orientation.signs 24 0x21a77296a28597a192a1a25182a021a0a98021a951879276a285904397a175a182a172a14381a25151a887a184a1a081) = box17503_9_gram142_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x21a77296a28597a192a1a25182a021a0a98021a951879276a285904397a175a182a172a14381a25151a887a184a1a081 box17503_9_gram142_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x21a77296a28597a192a1a25182a021a0a98021a951879276a285904397a175a1 box17503_9_gram142_run8_eq (box17503_9_gram142_run16_eq))

def box17503_9_gram142 : Tree 11 := .close 24 0x21a77296a28597a192a1a25182a021a0a98021a951879276a285904397a175a182a172a14381a25151a887a184a1a081
private theorem box17503_9_gram142_checked : box17503_9_gram142.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram140_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram142_run (by decide +kernel)

def box17503_9_gram140 : Tree 11 := .split 11 0xa9805183908390439381438153a8918484a1a081a041 8 10 (-160793880264100) box17503_9_gram141 box17503_9_gram142
private theorem box17503_9_gram140_checked : box17503_9_gram140.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram139_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram140_run box17503_9_gram140_left_eq box17503_9_gram140_right_eq box17503_9_gram141_checked box17503_9_gram142_checked

private def box17503_9_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram139_right.bind (run row17503Orientation.signs 8 0xa0414031518390839381438153a8918484a1a381))).map Grid.toRows)
private def box17503_9_gram143_run0 : Option (Grid 11) := box17503_9_gram143_run0Rows.map Grid.ofRows
private theorem box17503_9_gram143_run0_eq : (box17503_9_gram139_right.bind (run row17503Orientation.signs 8 0xa0414031518390839381438153a8918484a1a381)) = box17503_9_gram143_run0 := by decide +kernel

private def box17503_9_gram143_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram143_run0.bind (run row17503Orientation.signs 2 0xa0414031))).map Grid.toRows)
private def box17503_9_gram143_run8 : Option (Grid 11) := box17503_9_gram143_run8Rows.map Grid.ofRows
private theorem box17503_9_gram143_run8_eq : (box17503_9_gram143_run0.bind (run row17503Orientation.signs 2 0xa0414031)) = box17503_9_gram143_run8 := by decide +kernel

private theorem box17503_9_gram143_run : box17503_9_gram139_right.bind (run row17503Orientation.signs 10 0xa0414031518390839381438153a8918484a1a381) = box17503_9_gram143_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa0414031518390839381438153a8918484a1a381 box17503_9_gram143_run0_eq (box17503_9_gram143_run8_eq)

private def box17503_9_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram143_run8 0 0 8 10 (-160793880264100) false).map Grid.toRows)
private def box17503_9_gram143_left : Option (Grid 11) := box17503_9_gram143_leftRows.map Grid.ofRows
private theorem box17503_9_gram143_left_eq : splitChild? row17503Orientation.signs box17503_9_gram143_run8 0 0 8 10 (-160793880264100) false = box17503_9_gram143_left := by decide +kernel

private def box17503_9_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram143_run8 0 0 8 10 (-160793880264100) true).map Grid.toRows)
private def box17503_9_gram143_right : Option (Grid 11) := box17503_9_gram143_rightRows.map Grid.ofRows
private theorem box17503_9_gram143_right_eq : splitChild? row17503Orientation.signs box17503_9_gram143_run8 0 0 8 10 (-160793880264100) true = box17503_9_gram143_right := by decide +kernel

private def box17503_9_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram143_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a075a1a251a98051a890a1a980512050a8918484a1a081))).map Grid.toRows)
private def box17503_9_gram144_run0 : Option (Grid 11) := box17503_9_gram144_run0Rows.map Grid.ofRows
private theorem box17503_9_gram144_run0_eq : (box17503_9_gram143_left.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a075a1a251a98051a890a1a980512050a8918484a1a081)) = box17503_9_gram144_run0 := by decide +kernel

private def box17503_9_gram144_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram144_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a075a1a251a980))).map Grid.toRows)
private def box17503_9_gram144_run8 : Option (Grid 11) := box17503_9_gram144_run8Rows.map Grid.ofRows
private theorem box17503_9_gram144_run8_eq : (box17503_9_gram144_run0.bind (run row17503Orientation.signs 8 0x218021308210321021a9927697a1a251725121a075a1a251a980)) = box17503_9_gram144_run8 := by decide +kernel

private def box17503_9_gram144_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram144_run8.bind (run row17503Orientation.signs 5 0x218021308210321021a9))).map Grid.toRows)
private def box17503_9_gram144_run16 : Option (Grid 11) := box17503_9_gram144_run16Rows.map Grid.ofRows
private theorem box17503_9_gram144_run16_eq : (box17503_9_gram144_run8.bind (run row17503Orientation.signs 5 0x218021308210321021a9)) = box17503_9_gram144_run16 := by decide +kernel

private theorem box17503_9_gram144_run : box17503_9_gram143_left.bind (run row17503Orientation.signs 21 0x218021308210321021a9927697a1a251725121a075a1a251a98051a890a1a980512050a8918484a1a081) = box17503_9_gram144_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x218021308210321021a9927697a1a251725121a075a1a251a98051a890a1a980512050a8918484a1a081 box17503_9_gram144_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x218021308210321021a9927697a1a251725121a075a1a251a980 box17503_9_gram144_run8_eq (box17503_9_gram144_run16_eq))

def box17503_9_gram144 : Tree 11 := .close 21 0x218021308210321021a9927697a1a251725121a075a1a251a98051a890a1a980512050a8918484a1a081
private theorem box17503_9_gram144_checked : box17503_9_gram144.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram143_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram144_run (by decide +kernel)

private def box17503_9_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram143_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a1725182a021a0a98075a1a25151a8a381a081))).map Grid.toRows)
private def box17503_9_gram145_run0 : Option (Grid 11) := box17503_9_gram145_run0Rows.map Grid.ofRows
private theorem box17503_9_gram145_run0_eq : (box17503_9_gram143_right.bind (run row17503Orientation.signs 8 0x312021a932a89276a28597a1725182a021a0a98075a1a25151a8a381a081)) = box17503_9_gram145_run0 := by decide +kernel

private def box17503_9_gram145_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram145_run0.bind (run row17503Orientation.signs 7 0x312021a932a89276a28597a17251))).map Grid.toRows)
private def box17503_9_gram145_run8 : Option (Grid 11) := box17503_9_gram145_run8Rows.map Grid.ofRows
private theorem box17503_9_gram145_run8_eq : (box17503_9_gram145_run0.bind (run row17503Orientation.signs 7 0x312021a932a89276a28597a17251)) = box17503_9_gram145_run8 := by decide +kernel

private theorem box17503_9_gram145_run : box17503_9_gram143_right.bind (run row17503Orientation.signs 15 0x312021a932a89276a28597a1725182a021a0a98075a1a25151a8a381a081) = box17503_9_gram145_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x312021a932a89276a28597a1725182a021a0a98075a1a25151a8a381a081 box17503_9_gram145_run0_eq (box17503_9_gram145_run8_eq)

def box17503_9_gram145 : Tree 11 := .close 15 0x312021a932a89276a28597a1725182a021a0a98075a1a25151a8a381a081
private theorem box17503_9_gram145_checked : box17503_9_gram145.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram143_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram145_run (by decide +kernel)

def box17503_9_gram143 : Tree 11 := .split 10 0xa0414031518390839381438153a8918484a1a381 8 10 (-160793880264100) box17503_9_gram144 box17503_9_gram145
private theorem box17503_9_gram143_checked : box17503_9_gram143.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram139_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram143_run box17503_9_gram143_left_eq box17503_9_gram143_right_eq box17503_9_gram144_checked box17503_9_gram145_checked

def box17503_9_gram139 : Tree 11 := .split 5 0xa3414031438184a18031 1 10 (60200535394214) box17503_9_gram140 box17503_9_gram143
private theorem box17503_9_gram139_checked : box17503_9_gram139.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram133_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram139_run box17503_9_gram139_left_eq box17503_9_gram139_right_eq box17503_9_gram140_checked box17503_9_gram143_checked

def box17503_9_gram133 : Tree 11 := .split 1 0x53a8 1 8 (125347651575098) box17503_9_gram134 box17503_9_gram139
private theorem box17503_9_gram133_checked : box17503_9_gram133.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram115_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram133_run box17503_9_gram133_left_eq box17503_9_gram133_right_eq box17503_9_gram134_checked box17503_9_gram139_checked

def box17503_9_gram115 : Tree 11 := .split 0 0x0 8 10 (-173368048372835) box17503_9_gram116 box17503_9_gram133
theorem box17503_9_gram115_checked : box17503_9_gram115.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram114_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram115_run box17503_9_gram115_left_eq box17503_9_gram115_right_eq box17503_9_gram116_checked box17503_9_gram133_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
