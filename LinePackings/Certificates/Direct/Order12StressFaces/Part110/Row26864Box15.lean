module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26864Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26864 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26864_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26864Pattern row26864Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box26864_15_start : Option (Grid 12) := box26864_15_startRows.map Grid.ofRows
private theorem box26864_15_start_eq : (some (angleStart row26864Pattern row26864Cuts (209329421742506, 209698857649439))) = box26864_15_start := by decide +kernel

private def box26864_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_start.bind (run row26864Orientation.signs 6 0x71a490438043804121303210))).map Grid.toRows)
private def box26864_15_gram0_run0 : Option (Grid 12) := box26864_15_gram0_run0Rows.map Grid.ofRows
private theorem box26864_15_gram0_run0_eq : (box26864_15_start.bind (run row26864Orientation.signs 6 0x71a490438043804121303210)) = box26864_15_gram0_run0 := by decide +kernel

private theorem box26864_15_gram0_run : box26864_15_start.bind (run row26864Orientation.signs 6 0x71a490438043804121303210) = box26864_15_gram0_run0 :=
  box26864_15_gram0_run0_eq

private def box26864_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram0_run0 0 0 1 7 (-49656396223694) false).map Grid.toRows)
private def box26864_15_gram0_left : Option (Grid 12) := box26864_15_gram0_leftRows.map Grid.ofRows
private theorem box26864_15_gram0_left_eq : splitChild? row26864Orientation.signs box26864_15_gram0_run0 0 0 1 7 (-49656396223694) false = box26864_15_gram0_left := by decide +kernel

private def box26864_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram0_run0 0 0 1 7 (-49656396223694) true).map Grid.toRows)
private def box26864_15_gram0_right : Option (Grid 12) := box26864_15_gram0_rightRows.map Grid.ofRows
private theorem box26864_15_gram0_right_eq : splitChild? row26864Orientation.signs box26864_15_gram0_run0 0 0 1 7 (-49656396223694) true = box26864_15_gram0_right := by decide +kernel

private def box26864_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram0_left.bind (run row26864Orientation.signs 2 0x87407081))).map Grid.toRows)
private def box26864_15_gram1_run0 : Option (Grid 12) := box26864_15_gram1_run0Rows.map Grid.ofRows
private theorem box26864_15_gram1_run0_eq : (box26864_15_gram0_left.bind (run row26864Orientation.signs 2 0x87407081)) = box26864_15_gram1_run0 := by decide +kernel

private theorem box26864_15_gram1_run : box26864_15_gram0_left.bind (run row26864Orientation.signs 2 0x87407081) = box26864_15_gram1_run0 :=
  box26864_15_gram1_run0_eq

private def box26864_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram1_run0 0 0 1 10 (102375036665702) false).map Grid.toRows)
private def box26864_15_gram1_left : Option (Grid 12) := box26864_15_gram1_leftRows.map Grid.ofRows
private theorem box26864_15_gram1_left_eq : splitChild? row26864Orientation.signs box26864_15_gram1_run0 0 0 1 10 (102375036665702) false = box26864_15_gram1_left := by decide +kernel

private def box26864_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram1_run0 0 0 1 10 (102375036665702) true).map Grid.toRows)
private def box26864_15_gram1_right : Option (Grid 12) := box26864_15_gram1_rightRows.map Grid.ofRows
private theorem box26864_15_gram1_right_eq : splitChild? row26864Orientation.signs box26864_15_gram1_run0 0 0 1 10 (102375036665702) true = box26864_15_gram1_right := by decide +kernel

private theorem box26864_15_gram2_run : box26864_15_gram1_left.bind (run row26864Orientation.signs 0 0x0) = box26864_15_gram1_left :=
  run_from_zero row26864Orientation.signs 0 box26864_15_gram1_left

private def box26864_15_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram1_left 0 0 1 7 (-103273318651540) false).map Grid.toRows)
private def box26864_15_gram2_left : Option (Grid 12) := box26864_15_gram2_leftRows.map Grid.ofRows
private theorem box26864_15_gram2_left_eq : splitChild? row26864Orientation.signs box26864_15_gram1_left 0 0 1 7 (-103273318651540) false = box26864_15_gram2_left := by decide +kernel

private def box26864_15_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram1_left 0 0 1 7 (-103273318651540) true).map Grid.toRows)
private def box26864_15_gram2_right : Option (Grid 12) := box26864_15_gram2_rightRows.map Grid.ofRows
private theorem box26864_15_gram2_right_eq : splitChild? row26864Orientation.signs box26864_15_gram1_left 0 0 1 7 (-103273318651540) true = box26864_15_gram2_right := by decide +kernel

private def box26864_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram2_left.bind (run row26864Orientation.signs 25 0x74a9a97474a9a9747421423187218230321074a9218082303210a08242813280218082303210218082307180827090727081))).map Grid.toRows)
private def box26864_15_gram3_run0 : Option (Grid 12) := box26864_15_gram3_run0Rows.map Grid.ofRows
private theorem box26864_15_gram3_run0_eq : (box26864_15_gram2_left.bind (run row26864Orientation.signs 25 0x74a9a97474a9a9747421423187218230321074a9218082303210a08242813280218082303210218082307180827090727081)) = box26864_15_gram3_run0 := by decide +kernel

private theorem box26864_15_gram3_run : box26864_15_gram2_left.bind (run row26864Orientation.signs 25 0x74a9a97474a9a9747421423187218230321074a9218082303210a08242813280218082303210218082307180827090727081) = box26864_15_gram3_run0 :=
  box26864_15_gram3_run0_eq

private def box26864_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram3_run0 0 0 1 10 (66125704309652) false).map Grid.toRows)
private def box26864_15_gram3_left : Option (Grid 12) := box26864_15_gram3_leftRows.map Grid.ofRows
private theorem box26864_15_gram3_left_eq : splitChild? row26864Orientation.signs box26864_15_gram3_run0 0 0 1 10 (66125704309652) false = box26864_15_gram3_left := by decide +kernel

private def box26864_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram3_run0 0 0 1 10 (66125704309652) true).map Grid.toRows)
private def box26864_15_gram3_right : Option (Grid 12) := box26864_15_gram3_rightRows.map Grid.ofRows
private theorem box26864_15_gram3_right_eq : splitChild? row26864Orientation.signs box26864_15_gram3_run0 0 0 1 10 (66125704309652) true = box26864_15_gram3_right := by decide +kernel

private def box26864_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram3_left.bind (run row26864Orientation.signs 31 0x9074749290827082984292818231423174802180987098408240429798a491a490a492a187a074a0a480a97074a991a790a7a287a97487a174a1a481a081))).map Grid.toRows)
private def box26864_15_gram4_run0 : Option (Grid 12) := box26864_15_gram4_run0Rows.map Grid.ofRows
private theorem box26864_15_gram4_run0_eq : (box26864_15_gram3_left.bind (run row26864Orientation.signs 31 0x9074749290827082984292818231423174802180987098408240429798a491a490a492a187a074a0a480a97074a991a790a7a287a97487a174a1a481a081)) = box26864_15_gram4_run0 := by decide +kernel

private theorem box26864_15_gram4_run : box26864_15_gram3_left.bind (run row26864Orientation.signs 31 0x9074749290827082984292818231423174802180987098408240429798a491a490a492a187a074a0a480a97074a991a790a7a287a97487a174a1a481a081) = box26864_15_gram4_run0 :=
  box26864_15_gram4_run0_eq

def box26864_15_gram4 : Tree 12 := .close 31 0x9074749290827082984292818231423174802180987098408240429798a491a490a492a187a074a0a480a97074a991a790a7a287a97487a174a1a481a081
private theorem box26864_15_gram4_checked : box26864_15_gram4.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box26864_15_gram4_run (by decide +kernel)

private def box26864_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram3_right.bind (run row26864Orientation.signs 32 0x90747093904374829082708293729842924182314231732121807340824032408230321074a942977480928032802180a970824074a9429798a491a490a492a37481a381734187a082a0a480a970a340a974a481a281a081))).map Grid.toRows)
private def box26864_15_gram5_run0 : Option (Grid 12) := box26864_15_gram5_run0Rows.map Grid.ofRows
private theorem box26864_15_gram5_run0_eq : (box26864_15_gram3_right.bind (run row26864Orientation.signs 32 0x90747093904374829082708293729842924182314231732121807340824032408230321074a942977480928032802180a970824074a9429798a491a490a492a37481a381734187a082a0a480a970a340a974a481a281a081)) = box26864_15_gram5_run0 := by decide +kernel

private def box26864_15_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram5_run0.bind (run row26864Orientation.signs 12 0x907470939043748290827082937298429241823142317321))).map Grid.toRows)
private def box26864_15_gram5_run32 : Option (Grid 12) := box26864_15_gram5_run32Rows.map Grid.ofRows
private theorem box26864_15_gram5_run32_eq : (box26864_15_gram5_run0.bind (run row26864Orientation.signs 12 0x907470939043748290827082937298429241823142317321)) = box26864_15_gram5_run32 := by decide +kernel

private theorem box26864_15_gram5_run : box26864_15_gram3_right.bind (run row26864Orientation.signs 44 0x90747093904374829082708293729842924182314231732121807340824032408230321074a942977480928032802180a970824074a9429798a491a490a492a37481a381734187a082a0a480a970a340a974a481a281a081) = box26864_15_gram5_run32 :=
  run_from_eq row26864Orientation.signs 32 12 0x90747093904374829082708293729842924182314231732121807340824032408230321074a942977480928032802180a970824074a9429798a491a490a492a37481a381734187a082a0a480a970a340a974a481a281a081 box26864_15_gram5_run0_eq (box26864_15_gram5_run32_eq)

def box26864_15_gram5 : Tree 12 := .close 44 0x90747093904374829082708293729842924182314231732121807340824032408230321074a942977480928032802180a970824074a9429798a491a490a492a37481a381734187a082a0a480a970a340a974a481a281a081
private theorem box26864_15_gram5_checked : box26864_15_gram5.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram3_right = true :=
  Tree.checkToFrom_close_eq box26864_15_gram5_run (by decide +kernel)

def box26864_15_gram3 : Tree 12 := .split 25 0x74a9a97474a9a9747421423187218230321074a9218082303210a08242813280218082303210218082307180827090727081 1 10 (66125704309652) box26864_15_gram4 box26864_15_gram5
private theorem box26864_15_gram3_checked : box26864_15_gram3.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram2_left = true :=
  Tree.checkToFrom_split_eq box26864_15_gram3_run box26864_15_gram3_left_eq box26864_15_gram3_right_eq box26864_15_gram4_checked box26864_15_gram5_checked

private def box26864_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram2_right.bind (run row26864Orientation.signs 6 0xa08282303210218082308271))).map Grid.toRows)
private def box26864_15_gram6_run0 : Option (Grid 12) := box26864_15_gram6_run0Rows.map Grid.ofRows
private theorem box26864_15_gram6_run0_eq : (box26864_15_gram2_right.bind (run row26864Orientation.signs 6 0xa08282303210218082308271)) = box26864_15_gram6_run0 := by decide +kernel

private theorem box26864_15_gram6_run : box26864_15_gram2_right.bind (run row26864Orientation.signs 6 0xa08282303210218082308271) = box26864_15_gram6_run0 :=
  box26864_15_gram6_run0_eq

private def box26864_15_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram6_run0 0 0 1 10 (66125704309652) false).map Grid.toRows)
private def box26864_15_gram6_left : Option (Grid 12) := box26864_15_gram6_leftRows.map Grid.ofRows
private theorem box26864_15_gram6_left_eq : splitChild? row26864Orientation.signs box26864_15_gram6_run0 0 0 1 10 (66125704309652) false = box26864_15_gram6_left := by decide +kernel

private def box26864_15_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram6_run0 0 0 1 10 (66125704309652) true).map Grid.toRows)
private def box26864_15_gram6_right : Option (Grid 12) := box26864_15_gram6_rightRows.map Grid.ofRows
private theorem box26864_15_gram6_right_eq : splitChild? row26864Orientation.signs box26864_15_gram6_run0 0 0 1 10 (66125704309652) true = box26864_15_gram6_right := by decide +kernel

private def box26864_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram6_left.bind (run row26864Orientation.signs 3 0xa28791a487a1))).map Grid.toRows)
private def box26864_15_gram7_run0 : Option (Grid 12) := box26864_15_gram7_run0Rows.map Grid.ofRows
private theorem box26864_15_gram7_run0_eq : (box26864_15_gram6_left.bind (run row26864Orientation.signs 3 0xa28791a487a1)) = box26864_15_gram7_run0 := by decide +kernel

private theorem box26864_15_gram7_run : box26864_15_gram6_left.bind (run row26864Orientation.signs 3 0xa28791a487a1) = box26864_15_gram7_run0 :=
  box26864_15_gram7_run0_eq

private def box26864_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram7_run0 0 0 1 7 (-76464857437617) false).map Grid.toRows)
private def box26864_15_gram7_left : Option (Grid 12) := box26864_15_gram7_leftRows.map Grid.ofRows
private theorem box26864_15_gram7_left_eq : splitChild? row26864Orientation.signs box26864_15_gram7_run0 0 0 1 7 (-76464857437617) false = box26864_15_gram7_left := by decide +kernel

private def box26864_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram7_run0 0 0 1 7 (-76464857437617) true).map Grid.toRows)
private def box26864_15_gram7_right : Option (Grid 12) := box26864_15_gram7_rightRows.map Grid.ofRows
private theorem box26864_15_gram7_right_eq : splitChild? row26864Orientation.signs box26864_15_gram7_run0 0 0 1 7 (-76464857437617) true = box26864_15_gram7_right := by decide +kernel

private def box26864_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram7_left.bind (run row26864Orientation.signs 11 0x70949084907292a17081a97198712180917487a17481))).map Grid.toRows)
private def box26864_15_gram8_run0 : Option (Grid 12) := box26864_15_gram8_run0Rows.map Grid.ofRows
private theorem box26864_15_gram8_run0_eq : (box26864_15_gram7_left.bind (run row26864Orientation.signs 11 0x70949084907292a17081a97198712180917487a17481)) = box26864_15_gram8_run0 := by decide +kernel

private theorem box26864_15_gram8_run : box26864_15_gram7_left.bind (run row26864Orientation.signs 11 0x70949084907292a17081a97198712180917487a17481) = box26864_15_gram8_run0 :=
  box26864_15_gram8_run0_eq

def box26864_15_gram8 : Tree 12 := .close 11 0x70949084907292a17081a97198712180917487a17481
private theorem box26864_15_gram8_checked : box26864_15_gram8.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box26864_15_gram8_run (by decide +kernel)

private def box26864_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram7_right.bind (run row26864Orientation.signs 13 0x9084907292a17081a9719871a27121808270917487a174817081))).map Grid.toRows)
private def box26864_15_gram9_run0 : Option (Grid 12) := box26864_15_gram9_run0Rows.map Grid.ofRows
private theorem box26864_15_gram9_run0_eq : (box26864_15_gram7_right.bind (run row26864Orientation.signs 13 0x9084907292a17081a9719871a27121808270917487a174817081)) = box26864_15_gram9_run0 := by decide +kernel

private theorem box26864_15_gram9_run : box26864_15_gram7_right.bind (run row26864Orientation.signs 13 0x9084907292a17081a9719871a27121808270917487a174817081) = box26864_15_gram9_run0 :=
  box26864_15_gram9_run0_eq

def box26864_15_gram9 : Tree 12 := .close 13 0x9084907292a17081a9719871a27121808270917487a174817081
private theorem box26864_15_gram9_checked : box26864_15_gram9.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box26864_15_gram9_run (by decide +kernel)

def box26864_15_gram7 : Tree 12 := .split 3 0xa28791a487a1 1 7 (-76464857437617) box26864_15_gram8 box26864_15_gram9
private theorem box26864_15_gram7_checked : box26864_15_gram7.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram6_left = true :=
  Tree.checkToFrom_split_eq box26864_15_gram7_run box26864_15_gram7_left_eq box26864_15_gram7_right_eq box26864_15_gram8_checked box26864_15_gram9_checked

private def box26864_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram6_right.bind (run row26864Orientation.signs 14 0x8230321098a491a4a38187a082a0a480a2802180a34082a1a081a041))).map Grid.toRows)
private def box26864_15_gram10_run0 : Option (Grid 12) := box26864_15_gram10_run0Rows.map Grid.ofRows
private theorem box26864_15_gram10_run0_eq : (box26864_15_gram6_right.bind (run row26864Orientation.signs 14 0x8230321098a491a4a38187a082a0a480a2802180a34082a1a081a041)) = box26864_15_gram10_run0 := by decide +kernel

private theorem box26864_15_gram10_run : box26864_15_gram6_right.bind (run row26864Orientation.signs 14 0x8230321098a491a4a38187a082a0a480a2802180a34082a1a081a041) = box26864_15_gram10_run0 :=
  box26864_15_gram10_run0_eq

private def box26864_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram10_run0 0 0 1 7 (-76464857437617) false).map Grid.toRows)
private def box26864_15_gram10_left : Option (Grid 12) := box26864_15_gram10_leftRows.map Grid.ofRows
private theorem box26864_15_gram10_left_eq : splitChild? row26864Orientation.signs box26864_15_gram10_run0 0 0 1 7 (-76464857437617) false = box26864_15_gram10_left := by decide +kernel

private def box26864_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram10_run0 0 0 1 7 (-76464857437617) true).map Grid.toRows)
private def box26864_15_gram10_right : Option (Grid 12) := box26864_15_gram10_rightRows.map Grid.ofRows
private theorem box26864_15_gram10_right_eq : splitChild? row26864Orientation.signs box26864_15_gram10_run0 0 0 1 7 (-76464857437617) true = box26864_15_gram10_right := by decide +kernel

private def box26864_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram10_left.bind (run row26864Orientation.signs 30 0xa497a940a4979072a980928098409072928098409072928121809840907292a3a971a271823121809174748170818231321074a987a1a97132802180))).map Grid.toRows)
private def box26864_15_gram11_run0 : Option (Grid 12) := box26864_15_gram11_run0Rows.map Grid.ofRows
private theorem box26864_15_gram11_run0_eq : (box26864_15_gram10_left.bind (run row26864Orientation.signs 30 0xa497a940a4979072a980928098409072928098409072928121809840907292a3a971a271823121809174748170818231321074a987a1a97132802180)) = box26864_15_gram11_run0 := by decide +kernel

private theorem box26864_15_gram11_run : box26864_15_gram10_left.bind (run row26864Orientation.signs 30 0xa497a940a4979072a980928098409072928098409072928121809840907292a3a971a271823121809174748170818231321074a987a1a97132802180) = box26864_15_gram11_run0 :=
  box26864_15_gram11_run0_eq

def box26864_15_gram11 : Tree 12 := .close 30 0xa497a940a4979072a980928098409072928098409072928121809840907292a3a971a271823121809174748170818231321074a987a1a97132802180
private theorem box26864_15_gram11_checked : box26864_15_gram11.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram10_left = true :=
  Tree.checkToFrom_close_eq box26864_15_gram11_run (by decide +kernel)

private def box26864_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram10_right.bind (run row26864Orientation.signs 22 0x91a7a9809840907290419280918098403210907292812180984090729281708182313210917487a174a12180))).map Grid.toRows)
private def box26864_15_gram12_run0 : Option (Grid 12) := box26864_15_gram12_run0Rows.map Grid.ofRows
private theorem box26864_15_gram12_run0_eq : (box26864_15_gram10_right.bind (run row26864Orientation.signs 22 0x91a7a9809840907290419280918098403210907292812180984090729281708182313210917487a174a12180)) = box26864_15_gram12_run0 := by decide +kernel

private theorem box26864_15_gram12_run : box26864_15_gram10_right.bind (run row26864Orientation.signs 22 0x91a7a9809840907290419280918098403210907292812180984090729281708182313210917487a174a12180) = box26864_15_gram12_run0 :=
  box26864_15_gram12_run0_eq

private def box26864_15_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram12_run0 0 0 1 10 (84250370487677) false).map Grid.toRows)
private def box26864_15_gram12_left : Option (Grid 12) := box26864_15_gram12_leftRows.map Grid.ofRows
private theorem box26864_15_gram12_left_eq : splitChild? row26864Orientation.signs box26864_15_gram12_run0 0 0 1 10 (84250370487677) false = box26864_15_gram12_left := by decide +kernel

private def box26864_15_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram12_run0 0 0 1 10 (84250370487677) true).map Grid.toRows)
private def box26864_15_gram12_right : Option (Grid 12) := box26864_15_gram12_rightRows.map Grid.ofRows
private theorem box26864_15_gram12_right_eq : splitChild? row26864Orientation.signs box26864_15_gram12_run0 0 0 1 10 (84250370487677) true = box26864_15_gram12_right := by decide +kernel

private def box26864_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram12_left.bind (run row26864Orientation.signs 4 0x7194917474a1a481))).map Grid.toRows)
private def box26864_15_gram13_run0 : Option (Grid 12) := box26864_15_gram13_run0Rows.map Grid.ofRows
private theorem box26864_15_gram13_run0_eq : (box26864_15_gram12_left.bind (run row26864Orientation.signs 4 0x7194917474a1a481)) = box26864_15_gram13_run0 := by decide +kernel

private theorem box26864_15_gram13_run : box26864_15_gram12_left.bind (run row26864Orientation.signs 4 0x7194917474a1a481) = box26864_15_gram13_run0 :=
  box26864_15_gram13_run0_eq

def box26864_15_gram13 : Tree 12 := .close 4 0x7194917474a1a481
private theorem box26864_15_gram13_checked : box26864_15_gram13.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram12_left = true :=
  Tree.checkToFrom_close_eq box26864_15_gram13_run (by decide +kernel)

private def box26864_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram12_right.bind (run row26864Orientation.signs 21 0xa172a28021808240429792b67481b2819281823182a042a021804297b1a587a174a182a1ba81a081a271))).map Grid.toRows)
private def box26864_15_gram14_run0 : Option (Grid 12) := box26864_15_gram14_run0Rows.map Grid.ofRows
private theorem box26864_15_gram14_run0_eq : (box26864_15_gram12_right.bind (run row26864Orientation.signs 21 0xa172a28021808240429792b67481b2819281823182a042a021804297b1a587a174a182a1ba81a081a271)) = box26864_15_gram14_run0 := by decide +kernel

private theorem box26864_15_gram14_run : box26864_15_gram12_right.bind (run row26864Orientation.signs 21 0xa172a28021808240429792b67481b2819281823182a042a021804297b1a587a174a182a1ba81a081a271) = box26864_15_gram14_run0 :=
  box26864_15_gram14_run0_eq

def box26864_15_gram14 : Tree 12 := .close 21 0xa172a28021808240429792b67481b2819281823182a042a021804297b1a587a174a182a1ba81a081a271
private theorem box26864_15_gram14_checked : box26864_15_gram14.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram12_right = true :=
  Tree.checkToFrom_close_eq box26864_15_gram14_run (by decide +kernel)

def box26864_15_gram12 : Tree 12 := .split 22 0x91a7a9809840907290419280918098403210907292812180984090729281708182313210917487a174a12180 1 10 (84250370487677) box26864_15_gram13 box26864_15_gram14
private theorem box26864_15_gram12_checked : box26864_15_gram12.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box26864_15_gram12_run box26864_15_gram12_left_eq box26864_15_gram12_right_eq box26864_15_gram13_checked box26864_15_gram14_checked

def box26864_15_gram10 : Tree 12 := .split 14 0x8230321098a491a4a38187a082a0a480a2802180a34082a1a081a041 1 7 (-76464857437617) box26864_15_gram11 box26864_15_gram12
private theorem box26864_15_gram10_checked : box26864_15_gram10.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram6_right = true :=
  Tree.checkToFrom_split_eq box26864_15_gram10_run box26864_15_gram10_left_eq box26864_15_gram10_right_eq box26864_15_gram11_checked box26864_15_gram12_checked

def box26864_15_gram6 : Tree 12 := .split 6 0xa08282303210218082308271 1 10 (66125704309652) box26864_15_gram7 box26864_15_gram10
private theorem box26864_15_gram6_checked : box26864_15_gram6.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram2_right = true :=
  Tree.checkToFrom_split_eq box26864_15_gram6_run box26864_15_gram6_left_eq box26864_15_gram6_right_eq box26864_15_gram7_checked box26864_15_gram10_checked

def box26864_15_gram2 : Tree 12 := .split 0 0x0 1 7 (-103273318651540) box26864_15_gram3 box26864_15_gram6
private theorem box26864_15_gram2_checked : box26864_15_gram2.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram1_left = true :=
  Tree.checkToFrom_split_eq box26864_15_gram2_run box26864_15_gram2_left_eq box26864_15_gram2_right_eq box26864_15_gram3_checked box26864_15_gram6_checked

private def box26864_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram1_right.bind (run row26864Orientation.signs 8 0xa05454a354a1a381a184a084a451a041))).map Grid.toRows)
private def box26864_15_gram15_run0 : Option (Grid 12) := box26864_15_gram15_run0Rows.map Grid.ofRows
private theorem box26864_15_gram15_run0_eq : (box26864_15_gram1_right.bind (run row26864Orientation.signs 8 0xa05454a354a1a381a184a084a451a041)) = box26864_15_gram15_run0 := by decide +kernel

private theorem box26864_15_gram15_run : box26864_15_gram1_right.bind (run row26864Orientation.signs 8 0xa05454a354a1a381a184a084a451a041) = box26864_15_gram15_run0 :=
  box26864_15_gram15_run0_eq

def box26864_15_gram15 : Tree 12 := .close 8 0xa05454a354a1a381a184a084a451a041
private theorem box26864_15_gram15_checked : box26864_15_gram15.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram1_right = true :=
  Tree.checkToFrom_close_eq box26864_15_gram15_run (by decide +kernel)

def box26864_15_gram1 : Tree 12 := .split 2 0x87407081 1 10 (102375036665702) box26864_15_gram2 box26864_15_gram15
private theorem box26864_15_gram1_checked : box26864_15_gram1.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box26864_15_gram1_run box26864_15_gram1_left_eq box26864_15_gram1_right_eq box26864_15_gram2_checked box26864_15_gram15_checked

private def box26864_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram0_right.bind (run row26864Orientation.signs 3 0xa07270818740))).map Grid.toRows)
private def box26864_15_gram16_run0 : Option (Grid 12) := box26864_15_gram16_run0Rows.map Grid.ofRows
private theorem box26864_15_gram16_run0_eq : (box26864_15_gram0_right.bind (run row26864Orientation.signs 3 0xa07270818740)) = box26864_15_gram16_run0 := by decide +kernel

private theorem box26864_15_gram16_run : box26864_15_gram0_right.bind (run row26864Orientation.signs 3 0xa07270818740) = box26864_15_gram16_run0 :=
  box26864_15_gram16_run0_eq

private def box26864_15_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram16_run0 0 0 1 10 (89678169362064) false).map Grid.toRows)
private def box26864_15_gram16_left : Option (Grid 12) := box26864_15_gram16_leftRows.map Grid.ofRows
private theorem box26864_15_gram16_left_eq : splitChild? row26864Orientation.signs box26864_15_gram16_run0 0 0 1 10 (89678169362064) false = box26864_15_gram16_left := by decide +kernel

private def box26864_15_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram16_run0 0 0 1 10 (89678169362064) true).map Grid.toRows)
private def box26864_15_gram16_right : Option (Grid 12) := box26864_15_gram16_rightRows.map Grid.ofRows
private theorem box26864_15_gram16_right_eq : splitChild? row26864Orientation.signs box26864_15_gram16_run0 0 0 1 10 (89678169362064) true = box26864_15_gram16_right := by decide +kernel

private def box26864_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram16_left.bind (run row26864Orientation.signs 11 0xa287218082303210218091a471a482a0a480a0818230))).map Grid.toRows)
private def box26864_15_gram17_run0 : Option (Grid 12) := box26864_15_gram17_run0Rows.map Grid.ofRows
private theorem box26864_15_gram17_run0_eq : (box26864_15_gram16_left.bind (run row26864Orientation.signs 11 0xa287218082303210218091a471a482a0a480a0818230)) = box26864_15_gram17_run0 := by decide +kernel

private theorem box26864_15_gram17_run : box26864_15_gram16_left.bind (run row26864Orientation.signs 11 0xa287218082303210218091a471a482a0a480a0818230) = box26864_15_gram17_run0 :=
  box26864_15_gram17_run0_eq

private def box26864_15_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram17_run0 0 0 1 7 (3353780796481) false).map Grid.toRows)
private def box26864_15_gram17_left : Option (Grid 12) := box26864_15_gram17_leftRows.map Grid.ofRows
private theorem box26864_15_gram17_left_eq : splitChild? row26864Orientation.signs box26864_15_gram17_run0 0 0 1 7 (3353780796481) false = box26864_15_gram17_left := by decide +kernel

private def box26864_15_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram17_run0 0 0 1 7 (3353780796481) true).map Grid.toRows)
private def box26864_15_gram17_right : Option (Grid 12) := box26864_15_gram17_rightRows.map Grid.ofRows
private theorem box26864_15_gram17_right_eq : splitChild? row26864Orientation.signs box26864_15_gram17_run0 0 0 1 7 (3353780796481) true = box26864_15_gram17_right := by decide +kernel

private def box26864_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram17_left.bind (run row26864Orientation.signs 7 0x708182a0a974917487a17481a271))).map Grid.toRows)
private def box26864_15_gram18_run0 : Option (Grid 12) := box26864_15_gram18_run0Rows.map Grid.ofRows
private theorem box26864_15_gram18_run0_eq : (box26864_15_gram17_left.bind (run row26864Orientation.signs 7 0x708182a0a974917487a17481a271)) = box26864_15_gram18_run0 := by decide +kernel

private theorem box26864_15_gram18_run : box26864_15_gram17_left.bind (run row26864Orientation.signs 7 0x708182a0a974917487a17481a271) = box26864_15_gram18_run0 :=
  box26864_15_gram18_run0_eq

private def box26864_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram18_run0 0 0 1 10 (59777270657833) false).map Grid.toRows)
private def box26864_15_gram18_left : Option (Grid 12) := box26864_15_gram18_leftRows.map Grid.ofRows
private theorem box26864_15_gram18_left_eq : splitChild? row26864Orientation.signs box26864_15_gram18_run0 0 0 1 10 (59777270657833) false = box26864_15_gram18_left := by decide +kernel

private def box26864_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram18_run0 0 0 1 10 (59777270657833) true).map Grid.toRows)
private def box26864_15_gram18_right : Option (Grid 12) := box26864_15_gram18_rightRows.map Grid.ofRows
private theorem box26864_15_gram18_right_eq : splitChild? row26864Orientation.signs box26864_15_gram18_run0 0 0 1 10 (59777270657833) true = box26864_15_gram18_right := by decide +kernel

private def box26864_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram18_left.bind (run row26864Orientation.signs 32 0x907292a0904182a0914091849072904192a09180a9409840907292819081a271918021809840907292a082a098a4a9749174907292a174817081a27121a0b3a8b0a8ba5387a1a381a081a271a3412180))).map Grid.toRows)
private def box26864_15_gram19_run0 : Option (Grid 12) := box26864_15_gram19_run0Rows.map Grid.ofRows
private theorem box26864_15_gram19_run0_eq : (box26864_15_gram18_left.bind (run row26864Orientation.signs 32 0x907292a0904182a0914091849072904192a09180a9409840907292819081a271918021809840907292a082a098a4a9749174907292a174817081a27121a0b3a8b0a8ba5387a1a381a081a271a3412180)) = box26864_15_gram19_run0 := by decide +kernel

private def box26864_15_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram19_run0.bind (run row26864Orientation.signs 8 0x907292a0904182a09140918490729041))).map Grid.toRows)
private def box26864_15_gram19_run32 : Option (Grid 12) := box26864_15_gram19_run32Rows.map Grid.ofRows
private theorem box26864_15_gram19_run32_eq : (box26864_15_gram19_run0.bind (run row26864Orientation.signs 8 0x907292a0904182a09140918490729041)) = box26864_15_gram19_run32 := by decide +kernel

private theorem box26864_15_gram19_run : box26864_15_gram18_left.bind (run row26864Orientation.signs 40 0x907292a0904182a0914091849072904192a09180a9409840907292819081a271918021809840907292a082a098a4a9749174907292a174817081a27121a0b3a8b0a8ba5387a1a381a081a271a3412180) = box26864_15_gram19_run32 :=
  run_from_eq row26864Orientation.signs 32 8 0x907292a0904182a0914091849072904192a09180a9409840907292819081a271918021809840907292a082a098a4a9749174907292a174817081a27121a0b3a8b0a8ba5387a1a381a081a271a3412180 box26864_15_gram19_run0_eq (box26864_15_gram19_run32_eq)

private def box26864_15_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram19_run32 0 0 1 7 (-23151307713607) false).map Grid.toRows)
private def box26864_15_gram19_left : Option (Grid 12) := box26864_15_gram19_leftRows.map Grid.ofRows
private theorem box26864_15_gram19_left_eq : splitChild? row26864Orientation.signs box26864_15_gram19_run32 0 0 1 7 (-23151307713607) false = box26864_15_gram19_left := by decide +kernel

private def box26864_15_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26864Orientation.signs box26864_15_gram19_run32 0 0 1 7 (-23151307713607) true).map Grid.toRows)
private def box26864_15_gram19_right : Option (Grid 12) := box26864_15_gram19_rightRows.map Grid.ofRows
private theorem box26864_15_gram19_right_eq : splitChild? row26864Orientation.signs box26864_15_gram19_run32 0 0 1 7 (-23151307713607) true = box26864_15_gram19_right := by decide +kernel

private def box26864_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram19_left.bind (run row26864Orientation.signs 7 0x81977194917487a1748198409140))).map Grid.toRows)
private def box26864_15_gram20_run0 : Option (Grid 12) := box26864_15_gram20_run0Rows.map Grid.ofRows
private theorem box26864_15_gram20_run0_eq : (box26864_15_gram19_left.bind (run row26864Orientation.signs 7 0x81977194917487a1748198409140)) = box26864_15_gram20_run0 := by decide +kernel

private theorem box26864_15_gram20_run : box26864_15_gram19_left.bind (run row26864Orientation.signs 7 0x81977194917487a1748198409140) = box26864_15_gram20_run0 :=
  box26864_15_gram20_run0_eq

def box26864_15_gram20 : Tree 12 := .close 7 0x81977194917487a1748198409140
private theorem box26864_15_gram20_checked : box26864_15_gram20.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram19_left = true :=
  Tree.checkToFrom_close_eq box26864_15_gram20_run (by decide +kernel)

private def box26864_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram19_right.bind (run row26864Orientation.signs 29 0x8120218782b6b296b2938692b96298719271934182a08690b280328021809140b29691749072607287a174817081a271827192a0a98021809840))).map Grid.toRows)
private def box26864_15_gram21_run0 : Option (Grid 12) := box26864_15_gram21_run0Rows.map Grid.ofRows
private theorem box26864_15_gram21_run0_eq : (box26864_15_gram19_right.bind (run row26864Orientation.signs 29 0x8120218782b6b296b2938692b96298719271934182a08690b280328021809140b29691749072607287a174817081a271827192a0a98021809840)) = box26864_15_gram21_run0 := by decide +kernel

private theorem box26864_15_gram21_run : box26864_15_gram19_right.bind (run row26864Orientation.signs 29 0x8120218782b6b296b2938692b96298719271934182a08690b280328021809140b29691749072607287a174817081a271827192a0a98021809840) = box26864_15_gram21_run0 :=
  box26864_15_gram21_run0_eq

def box26864_15_gram21 : Tree 12 := .close 29 0x8120218782b6b296b2938692b96298719271934182a08690b280328021809140b29691749072607287a174817081a271827192a0a98021809840
private theorem box26864_15_gram21_checked : box26864_15_gram21.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram19_right = true :=
  Tree.checkToFrom_close_eq box26864_15_gram21_run (by decide +kernel)

def box26864_15_gram19 : Tree 12 := .split 40 0x907292a0904182a0914091849072904192a09180a9409840907292819081a271918021809840907292a082a098a4a9749174907292a174817081a27121a0b3a8b0a8ba5387a1a381a081a271a3412180 1 7 (-23151307713607) box26864_15_gram20 box26864_15_gram21
private theorem box26864_15_gram19_checked : box26864_15_gram19.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram18_left = true :=
  Tree.checkToFrom_split_eq box26864_15_gram19_run box26864_15_gram19_left_eq box26864_15_gram19_right_eq box26864_15_gram20_checked box26864_15_gram21_checked

private def box26864_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram18_right.bind (run row26864Orientation.signs 32 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a6729041ba2192a07490a98021809840a297b296b1a5a974917476929072b2a19041ba2192a082a07490a980218098409140a297b29670a29072b2a1b9819281a271904182a0a98021809840914070a290729281a271904182a0918021809840a97470a2907292a1a27182a0a4802180b1a5a974917470a274a182a1ba81a081a271))).map Grid.toRows)
private def box26864_15_gram22_run0 : Option (Grid 12) := box26864_15_gram22_run0Rows.map Grid.ofRows
private theorem box26864_15_gram22_run0_eq : (box26864_15_gram18_right.bind (run row26864Orientation.signs 32 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a6729041ba2192a07490a98021809840a297b296b1a5a974917476929072b2a19041ba2192a082a07490a980218098409140a297b29670a29072b2a1b9819281a271904182a0a98021809840914070a290729281a271904182a0918021809840a97470a2907292a1a27182a0a4802180b1a5a974917470a274a182a1ba81a081a271)) = box26864_15_gram22_run0 := by decide +kernel

private def box26864_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram22_run0.bind (run row26864Orientation.signs 32 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a6729041ba2192a07490a98021809840a297b296b1a5a974917476929072b2a19041ba2192a082a07490a980218098409140a297b29670a29072b2a1b9819281a271))).map Grid.toRows)
private def box26864_15_gram22_run32 : Option (Grid 12) := box26864_15_gram22_run32Rows.map Grid.ofRows
private theorem box26864_15_gram22_run32_eq : (box26864_15_gram22_run0.bind (run row26864Orientation.signs 32 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a6729041ba2192a07490a98021809840a297b296b1a5a974917476929072b2a19041ba2192a082a07490a980218098409140a297b29670a29072b2a1b9819281a271)) = box26864_15_gram22_run32 := by decide +kernel

private def box26864_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram22_run32.bind (run row26864Orientation.signs 32 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a672))).map Grid.toRows)
private def box26864_15_gram22_run64 : Option (Grid 12) := box26864_15_gram22_run64Rows.map Grid.ofRows
private theorem box26864_15_gram22_run64_eq : (box26864_15_gram22_run32.bind (run row26864Orientation.signs 32 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a672)) = box26864_15_gram22_run64 := by decide +kernel

private def box26864_15_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram22_run64.bind (run row26864Orientation.signs 7 0xa420a29792b64296a97464a2a642))).map Grid.toRows)
private def box26864_15_gram22_run96 : Option (Grid 12) := box26864_15_gram22_run96Rows.map Grid.ofRows
private theorem box26864_15_gram22_run96_eq : (box26864_15_gram22_run64.bind (run row26864Orientation.signs 7 0xa420a29792b64296a97464a2a642)) = box26864_15_gram22_run96 := by decide +kernel

private theorem box26864_15_gram22_run : box26864_15_gram18_right.bind (run row26864Orientation.signs 103 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a6729041ba2192a07490a98021809840a297b296b1a5a974917476929072b2a19041ba2192a082a07490a980218098409140a297b29670a29072b2a1b9819281a271904182a0a98021809840914070a290729281a271904182a0918021809840a97470a2907292a1a27182a0a4802180b1a5a974917470a274a182a1ba81a081a271) = box26864_15_gram22_run96 :=
  run_from_eq row26864Orientation.signs 32 71 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a6729041ba2192a07490a98021809840a297b296b1a5a974917476929072b2a19041ba2192a082a07490a980218098409140a297b29670a29072b2a1b9819281a271904182a0a98021809840914070a290729281a271904182a0918021809840a97470a2907292a1a27182a0a4802180b1a5a974917470a274a182a1ba81a081a271 box26864_15_gram22_run0_eq (run_from_eq row26864Orientation.signs 32 39 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a6729041ba2192a07490a98021809840a297b296b1a5a974917476929072b2a19041ba2192a082a07490a980218098409140a297b29670a29072b2a1b9819281a271 box26864_15_gram22_run32_eq (run_from_eq row26864Orientation.signs 32 7 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a672 box26864_15_gram22_run64_eq (box26864_15_gram22_run96_eq)))

def box26864_15_gram22 : Tree 12 := .close 103 0xa420a29792b64296a97464a2a642b281928164a082a042a07490a98021809840a620a29792b6b1a560a460b2b182907282b1b281ba2192a082a0a620b0a8a297b296b1a560a4a694a97470a2a6729041ba2192a07490a98021809840a297b296b1a5a974917476929072b2a19041ba2192a082a07490a980218098409140a297b29670a29072b2a1b9819281a271904182a0a98021809840914070a290729281a271904182a0918021809840a97470a2907292a1a27182a0a4802180b1a5a974917470a274a182a1ba81a081a271
private theorem box26864_15_gram22_checked : box26864_15_gram22.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram18_right = true :=
  Tree.checkToFrom_close_eq box26864_15_gram22_run (by decide +kernel)

def box26864_15_gram18 : Tree 12 := .split 7 0x708182a0a974917487a17481a271 1 10 (59777270657833) box26864_15_gram19 box26864_15_gram22
private theorem box26864_15_gram18_checked : box26864_15_gram18.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram17_left = true :=
  Tree.checkToFrom_split_eq box26864_15_gram18_run box26864_15_gram18_left_eq box26864_15_gram18_right_eq box26864_15_gram19_checked box26864_15_gram22_checked

private def box26864_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram17_right.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a18021809840874091407140b3a8b2968296ba5370a2a07290726072b962a381928190817081a271984182a08690b280a18091802180984087407140b0a8b2969174ba5370a2a0729072607292a17481a38190817081a971a27182719841a180718021808740a34082a798a491a4a974917470a2a07287a174a17081a971a27182718741))).map Grid.toRows)
private def box26864_15_gram23_run0 : Option (Grid 12) := box26864_15_gram23_run0Rows.map Grid.ofRows
private theorem box26864_15_gram23_run0_eq : (box26864_15_gram17_right.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a18021809840874091407140b3a8b2968296ba5370a2a07290726072b962a381928190817081a271984182a08690b280a18091802180984087407140b0a8b2969174ba5370a2a0729072607292a17481a38190817081a971a27182719841a180718021808740a34082a798a491a4a974917470a2a07287a174a17081a971a27182718741)) = box26864_15_gram23_run0 := by decide +kernel

private def box26864_15_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram23_run0.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a18021809840874091407140b3a8b2968296ba5370a2a07290726072b962a381928190817081a271984182a08690b280a18091802180984087407140b0a8b2969174ba53))).map Grid.toRows)
private def box26864_15_gram23_run32 : Option (Grid 12) := box26864_15_gram23_run32Rows.map Grid.ofRows
private theorem box26864_15_gram23_run32_eq : (box26864_15_gram23_run0.bind (run row26864Orientation.signs 32 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a18021809840874091407140b3a8b2968296ba5370a2a07290726072b962a381928190817081a271984182a08690b280a18091802180984087407140b0a8b2969174ba53)) = box26864_15_gram23_run32 := by decide +kernel

private def box26864_15_gram23_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram23_run32.bind (run row26864Orientation.signs 23 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a1802180))).map Grid.toRows)
private def box26864_15_gram23_run64 : Option (Grid 12) := box26864_15_gram23_run64Rows.map Grid.ofRows
private theorem box26864_15_gram23_run64_eq : (box26864_15_gram23_run32.bind (run row26864Orientation.signs 23 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a1802180)) = box26864_15_gram23_run64 := by decide +kernel

private theorem box26864_15_gram23_run : box26864_15_gram17_right.bind (run row26864Orientation.signs 87 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a18021809840874091407140b3a8b2968296ba5370a2a07290726072b962a381928190817081a271984182a08690b280a18091802180984087407140b0a8b2969174ba5370a2a0729072607292a17481a38190817081a971a27182719841a180718021808740a34082a798a491a4a974917470a2a07287a174a17081a971a27182718741) = box26864_15_gram23_run64 :=
  run_from_eq row26864Orientation.signs 32 55 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a18021809840874091407140b3a8b2968296ba5370a2a07290726072b962a381928190817081a271984182a08690b280a18091802180984087407140b0a8b2969174ba5370a2a0729072607292a17481a38190817081a971a27182719841a180718021808740a34082a798a491a4a974917470a2a07287a174a17081a971a27182718741 box26864_15_gram23_run0_eq (run_from_eq row26864Orientation.signs 32 23 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a18021809840874091407140b3a8b2968296ba5370a2a07290726072b962a381928190817081a271984182a08690b280a18091802180984087407140b0a8b2969174ba53 box26864_15_gram23_run32_eq (box26864_15_gram23_run64_eq))

def box26864_15_gram23 : Tree 12 := .close 87 0x20a8a29782b6b296b986a974b293a072b962748192817081a2719841934182a08690a980a480b2803280a18021809840874091407140b3a8b2968296ba5370a2a07290726072b962a381928190817081a271984182a08690b280a18091802180984087407140b0a8b2969174ba5370a2a0729072607292a17481a38190817081a971a27182719841a180718021808740a34082a798a491a4a974917470a2a07287a174a17081a971a27182718741
private theorem box26864_15_gram23_checked : box26864_15_gram23.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram17_right = true :=
  Tree.checkToFrom_close_eq box26864_15_gram23_run (by decide +kernel)

def box26864_15_gram17 : Tree 12 := .split 11 0xa287218082303210218091a471a482a0a480a0818230 1 7 (3353780796481) box26864_15_gram18 box26864_15_gram23
private theorem box26864_15_gram17_checked : box26864_15_gram17.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram16_left = true :=
  Tree.checkToFrom_split_eq box26864_15_gram17_run box26864_15_gram17_left_eq box26864_15_gram17_right_eq box26864_15_gram18_checked box26864_15_gram23_checked

private def box26864_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram16_right.bind (run row26864Orientation.signs 32 0xb296b962b98192819180218098408230b2103210b0849072b4819281b08190817081827198418741b43182a02180b1a591a471a49874917470a287a174a182a1ba81a041a18082303210))).map Grid.toRows)
private def box26864_15_gram24_run0 : Option (Grid 12) := box26864_15_gram24_run0Rows.map Grid.ofRows
private theorem box26864_15_gram24_run0_eq : (box26864_15_gram16_right.bind (run row26864Orientation.signs 32 0xb296b962b98192819180218098408230b2103210b0849072b4819281b08190817081827198418741b43182a02180b1a591a471a49874917470a287a174a182a1ba81a041a18082303210)) = box26864_15_gram24_run0 := by decide +kernel

private def box26864_15_gram24_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26864_15_gram24_run0.bind (run row26864Orientation.signs 5 0xb296b962b98192819180))).map Grid.toRows)
private def box26864_15_gram24_run32 : Option (Grid 12) := box26864_15_gram24_run32Rows.map Grid.ofRows
private theorem box26864_15_gram24_run32_eq : (box26864_15_gram24_run0.bind (run row26864Orientation.signs 5 0xb296b962b98192819180)) = box26864_15_gram24_run32 := by decide +kernel

private theorem box26864_15_gram24_run : box26864_15_gram16_right.bind (run row26864Orientation.signs 37 0xb296b962b98192819180218098408230b2103210b0849072b4819281b08190817081827198418741b43182a02180b1a591a471a49874917470a287a174a182a1ba81a041a18082303210) = box26864_15_gram24_run32 :=
  run_from_eq row26864Orientation.signs 32 5 0xb296b962b98192819180218098408230b2103210b0849072b4819281b08190817081827198418741b43182a02180b1a591a471a49874917470a287a174a182a1ba81a041a18082303210 box26864_15_gram24_run0_eq (box26864_15_gram24_run32_eq)

def box26864_15_gram24 : Tree 12 := .close 37 0xb296b962b98192819180218098408230b2103210b0849072b4819281b08190817081827198418741b43182a02180b1a591a471a49874917470a287a174a182a1ba81a041a18082303210
private theorem box26864_15_gram24_checked : box26864_15_gram24.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram16_right = true :=
  Tree.checkToFrom_close_eq box26864_15_gram24_run (by decide +kernel)

def box26864_15_gram16 : Tree 12 := .split 3 0xa07270818740 1 10 (89678169362064) box26864_15_gram17 box26864_15_gram24
private theorem box26864_15_gram16_checked : box26864_15_gram16.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box26864_15_gram16_run box26864_15_gram16_left_eq box26864_15_gram16_right_eq box26864_15_gram17_checked box26864_15_gram24_checked

def box26864_15_gram0 : Tree 12 := .split 6 0x71a490438043804121303210 1 7 (-49656396223694) box26864_15_gram1 box26864_15_gram16
private theorem box26864_15_gram0_checked : box26864_15_gram0.checkToFrom row26864Orientation.signs (fun _ => false) box26864_15_start = true :=
  Tree.checkToFrom_split_eq box26864_15_gram0_run box26864_15_gram0_left_eq box26864_15_gram0_right_eq box26864_15_gram1_checked box26864_15_gram16_checked

def box26864_15 : CoherenceTree 12 := .box box26864_15_gram0

theorem box26864_15_checked : box26864_15.withAngles row26864Pattern row26864Orientation.signs row26864Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26864Pattern) (s := row26864Orientation.signs) (cuts := row26864Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box26864_15_gram0)
    box26864_15_start_eq box26864_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
