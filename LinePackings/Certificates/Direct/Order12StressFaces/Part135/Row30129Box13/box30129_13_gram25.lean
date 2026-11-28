module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part135.Row30129Box13.Bounds

/-! # Gram checks for row 30129 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30129_13_gram25_run : box30129_13_gram24_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram24_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram24_left

private def box30129_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram24_left 0 0 5 8 (-112154747085334) false).map Grid.toRows)
private def box30129_13_gram25_left : Option (Grid 12) := box30129_13_gram25_leftRows.map Grid.ofRows
private theorem box30129_13_gram25_left_eq : splitChild? row30129Orientation.signs box30129_13_gram24_left 0 0 5 8 (-112154747085334) false = box30129_13_gram25_left := by decide +kernel

private def box30129_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram24_left 0 0 5 8 (-112154747085334) true).map Grid.toRows)
private def box30129_13_gram25_right : Option (Grid 12) := box30129_13_gram25_rightRows.map Grid.ofRows
private theorem box30129_13_gram25_right_eq : splitChild? row30129Orientation.signs box30129_13_gram24_left 0 0 5 8 (-112154747085334) true = box30129_13_gram25_right := by decide +kernel

private def box30129_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram25_left.bind (run row30129Orientation.signs 32 0x86b161206085805250815061502161baa6b8a6b586b5a1b581b521b5ba852185b265658286526152805285ba21ba86b5a1b5ba85a2852185b2656582865285baba85b194b5a8b485b185))).map Grid.toRows)
private def box30129_13_gram26_run0 : Option (Grid 12) := box30129_13_gram26_run0Rows.map Grid.ofRows
private theorem box30129_13_gram26_run0_eq : (box30129_13_gram25_left.bind (run row30129Orientation.signs 32 0x86b161206085805250815061502161baa6b8a6b586b5a1b581b521b5ba852185b265658286526152805285ba21ba86b5a1b5ba85a2852185b2656582865285baba85b194b5a8b485b185)) = box30129_13_gram26_run0 := by decide +kernel

private def box30129_13_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram26_run0.bind (run row30129Orientation.signs 5 0x86b16120608580525081))).map Grid.toRows)
private def box30129_13_gram26_run32 : Option (Grid 12) := box30129_13_gram26_run32Rows.map Grid.ofRows
private theorem box30129_13_gram26_run32_eq : (box30129_13_gram26_run0.bind (run row30129Orientation.signs 5 0x86b16120608580525081)) = box30129_13_gram26_run32 := by decide +kernel

private theorem box30129_13_gram26_run : box30129_13_gram25_left.bind (run row30129Orientation.signs 37 0x86b161206085805250815061502161baa6b8a6b586b5a1b581b521b5ba852185b265658286526152805285ba21ba86b5a1b5ba85a2852185b2656582865285baba85b194b5a8b485b185) = box30129_13_gram26_run32 :=
  run_from_eq row30129Orientation.signs 32 5 0x86b161206085805250815061502161baa6b8a6b586b5a1b581b521b5ba852185b265658286526152805285ba21ba86b5a1b5ba85a2852185b2656582865285baba85b194b5a8b485b185 box30129_13_gram26_run0_eq (box30129_13_gram26_run32_eq)

def box30129_13_gram26 : Tree 12 := .close 37 0x86b161206085805250815061502161baa6b8a6b586b5a1b581b521b5ba852185b265658286526152805285ba21ba86b5a1b5ba85a2852185b2656582865285baba85b194b5a8b485b185
private theorem box30129_13_gram26_checked : box30129_13_gram26.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram25_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram26_run (by decide +kernel)

private theorem box30129_13_gram27_run : box30129_13_gram25_right.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram25_right :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram25_right

private def box30129_13_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram25_right 0 0 4 5 (95829129543431) false).map Grid.toRows)
private def box30129_13_gram27_left : Option (Grid 12) := box30129_13_gram27_leftRows.map Grid.ofRows
private theorem box30129_13_gram27_left_eq : splitChild? row30129Orientation.signs box30129_13_gram25_right 0 0 4 5 (95829129543431) false = box30129_13_gram27_left := by decide +kernel

private def box30129_13_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram25_right 0 0 4 5 (95829129543431) true).map Grid.toRows)
private def box30129_13_gram27_right : Option (Grid 12) := box30129_13_gram27_rightRows.map Grid.ofRows
private theorem box30129_13_gram27_right_eq : splitChild? row30129Orientation.signs box30129_13_gram25_right 0 0 4 5 (95829129543431) true = box30129_13_gram27_right := by decide +kernel

private theorem box30129_13_gram28_run : box30129_13_gram27_left.bind (run row30129Orientation.signs 0 0x0) = box30129_13_gram27_left :=
  run_from_zero row30129Orientation.signs 0 box30129_13_gram27_left

private def box30129_13_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram27_left 0 0 2 8 (-191720894980235) false).map Grid.toRows)
private def box30129_13_gram28_left : Option (Grid 12) := box30129_13_gram28_leftRows.map Grid.ofRows
private theorem box30129_13_gram28_left_eq : splitChild? row30129Orientation.signs box30129_13_gram27_left 0 0 2 8 (-191720894980235) false = box30129_13_gram28_left := by decide +kernel

private def box30129_13_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram27_left 0 0 2 8 (-191720894980235) true).map Grid.toRows)
private def box30129_13_gram28_right : Option (Grid 12) := box30129_13_gram28_rightRows.map Grid.ofRows
private theorem box30129_13_gram28_right_eq : splitChild? row30129Orientation.signs box30129_13_gram27_left 0 0 2 8 (-191720894980235) true = box30129_13_gram28_right := by decide +kernel

private def box30129_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram28_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286526582865265828652))).map Grid.toRows)
private def box30129_13_gram29_run0 : Option (Grid 12) := box30129_13_gram29_run0Rows.map Grid.ofRows
private theorem box30129_13_gram29_run0_eq : (box30129_13_gram28_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286526582865265828652)) = box30129_13_gram29_run0 := by decide +kernel

private theorem box30129_13_gram29_run : box30129_13_gram28_left.bind (run row30129Orientation.signs 9 0x86b5658286b5658286526582865265828652) = box30129_13_gram29_run0 :=
  box30129_13_gram29_run0_eq

private def box30129_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram29_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram29_left : Option (Grid 12) := box30129_13_gram29_leftRows.map Grid.ofRows
private theorem box30129_13_gram29_left_eq : splitChild? row30129Orientation.signs box30129_13_gram29_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram29_left := by decide +kernel

private def box30129_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram29_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram29_right : Option (Grid 12) := box30129_13_gram29_rightRows.map Grid.ofRows
private theorem box30129_13_gram29_right_eq : splitChild? row30129Orientation.signs box30129_13_gram29_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram29_right := by decide +kernel

private def box30129_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram29_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652))).map Grid.toRows)
private def box30129_13_gram30_run0 : Option (Grid 12) := box30129_13_gram30_run0Rows.map Grid.ofRows
private theorem box30129_13_gram30_run0_eq : (box30129_13_gram29_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652)) = box30129_13_gram30_run0 := by decide +kernel

private theorem box30129_13_gram30_run : box30129_13_gram29_left.bind (run row30129Orientation.signs 6 0x865265b8b5a886b565828652) = box30129_13_gram30_run0 :=
  box30129_13_gram30_run0_eq

def box30129_13_gram30 : Tree 12 := .close 6 0x865265b8b5a886b565828652
private theorem box30129_13_gram30_checked : box30129_13_gram30.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram30_run (by decide +kernel)

private def box30129_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram29_right.bind (run row30129Orientation.signs 3 0x865265b886b5))).map Grid.toRows)
private def box30129_13_gram31_run0 : Option (Grid 12) := box30129_13_gram31_run0Rows.map Grid.ofRows
private theorem box30129_13_gram31_run0_eq : (box30129_13_gram29_right.bind (run row30129Orientation.signs 3 0x865265b886b5)) = box30129_13_gram31_run0 := by decide +kernel

private theorem box30129_13_gram31_run : box30129_13_gram29_right.bind (run row30129Orientation.signs 3 0x865265b886b5) = box30129_13_gram31_run0 :=
  box30129_13_gram31_run0_eq

def box30129_13_gram31 : Tree 12 := .close 3 0x865265b886b5
private theorem box30129_13_gram31_checked : box30129_13_gram31.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram31_run (by decide +kernel)

def box30129_13_gram29 : Tree 12 := .split 9 0x86b5658286b5658286526582865265828652 5 8 (-99360185795851) box30129_13_gram30 box30129_13_gram31
private theorem box30129_13_gram29_checked : box30129_13_gram29.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram28_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram29_run box30129_13_gram29_left_eq box30129_13_gram29_right_eq box30129_13_gram30_checked box30129_13_gram31_checked

private def box30129_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram28_right.bind (run row30129Orientation.signs 5 0x86b56582865265828652))).map Grid.toRows)
private def box30129_13_gram32_run0 : Option (Grid 12) := box30129_13_gram32_run0Rows.map Grid.ofRows
private theorem box30129_13_gram32_run0_eq : (box30129_13_gram28_right.bind (run row30129Orientation.signs 5 0x86b56582865265828652)) = box30129_13_gram32_run0 := by decide +kernel

private theorem box30129_13_gram32_run : box30129_13_gram28_right.bind (run row30129Orientation.signs 5 0x86b56582865265828652) = box30129_13_gram32_run0 :=
  box30129_13_gram32_run0_eq

private def box30129_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram32_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram32_left : Option (Grid 12) := box30129_13_gram32_leftRows.map Grid.ofRows
private theorem box30129_13_gram32_left_eq : splitChild? row30129Orientation.signs box30129_13_gram32_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram32_left := by decide +kernel

private def box30129_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram32_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram32_right : Option (Grid 12) := box30129_13_gram32_rightRows.map Grid.ofRows
private theorem box30129_13_gram32_right_eq : splitChild? row30129Orientation.signs box30129_13_gram32_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram32_right := by decide +kernel

private def box30129_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram32_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061baa6b821b572a5719575a46073706360a1b1a6b28686b576a5a685a465a16575a47684215460546582a06286526152408161baa6b864b8a2b842b8b1a6b28686b5a685a465a682658221ba64b861a8b28686b581b5ba85b194658286526152a0528052a6b8b5a8b2a8b485a285))).map Grid.toRows)
private def box30129_13_gram33_run0 : Option (Grid 12) := box30129_13_gram33_run0Rows.map Grid.ofRows
private theorem box30129_13_gram33_run0_eq : (box30129_13_gram32_left.bind (run row30129Orientation.signs 32 0x6021217071206120721061baa6b821b572a5719575a46073706360a1b1a6b28686b576a5a685a465a16575a47684215460546582a06286526152408161baa6b864b8a2b842b8b1a6b28686b5a685a465a682658221ba64b861a8b28686b581b5ba85b194658286526152a0528052a6b8b5a8b2a8b485a285)) = box30129_13_gram33_run0 := by decide +kernel

private def box30129_13_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram33_run0.bind (run row30129Orientation.signs 28 0x6021217071206120721061baa6b821b572a5719575a46073706360a1b1a6b28686b576a5a685a465a16575a47684215460546582a0628652))).map Grid.toRows)
private def box30129_13_gram33_run32 : Option (Grid 12) := box30129_13_gram33_run32Rows.map Grid.ofRows
private theorem box30129_13_gram33_run32_eq : (box30129_13_gram33_run0.bind (run row30129Orientation.signs 28 0x6021217071206120721061baa6b821b572a5719575a46073706360a1b1a6b28686b576a5a685a465a16575a47684215460546582a0628652)) = box30129_13_gram33_run32 := by decide +kernel

private theorem box30129_13_gram33_run : box30129_13_gram32_left.bind (run row30129Orientation.signs 60 0x6021217071206120721061baa6b821b572a5719575a46073706360a1b1a6b28686b576a5a685a465a16575a47684215460546582a06286526152408161baa6b864b8a2b842b8b1a6b28686b5a685a465a682658221ba64b861a8b28686b581b5ba85b194658286526152a0528052a6b8b5a8b2a8b485a285) = box30129_13_gram33_run32 :=
  run_from_eq row30129Orientation.signs 32 28 0x6021217071206120721061baa6b821b572a5719575a46073706360a1b1a6b28686b576a5a685a465a16575a47684215460546582a06286526152408161baa6b864b8a2b842b8b1a6b28686b5a685a465a682658221ba64b861a8b28686b581b5ba85b194658286526152a0528052a6b8b5a8b2a8b485a285 box30129_13_gram33_run0_eq (box30129_13_gram33_run32_eq)

def box30129_13_gram33 : Tree 12 := .close 60 0x6021217071206120721061baa6b821b572a5719575a46073706360a1b1a6b28686b576a5a685a465a16575a47684215460546582a06286526152408161baa6b864b8a2b842b8b1a6b28686b5a685a465a682658221ba64b861a8b28686b581b5ba85b194658286526152a0528052a6b8b5a8b2a8b485a285
private theorem box30129_13_gram33_checked : box30129_13_gram33.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram33_run (by decide +kernel)

private def box30129_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram32_right.bind (run row30129Orientation.signs 14 0x856265b886b565828562865286b56582865286b5658286b565828652))).map Grid.toRows)
private def box30129_13_gram34_run0 : Option (Grid 12) := box30129_13_gram34_run0Rows.map Grid.ofRows
private theorem box30129_13_gram34_run0_eq : (box30129_13_gram32_right.bind (run row30129Orientation.signs 14 0x856265b886b565828562865286b56582865286b5658286b565828652)) = box30129_13_gram34_run0 := by decide +kernel

private theorem box30129_13_gram34_run : box30129_13_gram32_right.bind (run row30129Orientation.signs 14 0x856265b886b565828562865286b56582865286b5658286b565828652) = box30129_13_gram34_run0 :=
  box30129_13_gram34_run0_eq

def box30129_13_gram34 : Tree 12 := .close 14 0x856265b886b565828562865286b56582865286b5658286b565828652
private theorem box30129_13_gram34_checked : box30129_13_gram34.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram32_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram34_run (by decide +kernel)

def box30129_13_gram32 : Tree 12 := .split 5 0x86b56582865265828652 5 8 (-99360185795851) box30129_13_gram33 box30129_13_gram34
private theorem box30129_13_gram32_checked : box30129_13_gram32.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram28_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram32_run box30129_13_gram32_left_eq box30129_13_gram32_right_eq box30129_13_gram33_checked box30129_13_gram34_checked

def box30129_13_gram28 : Tree 12 := .split 0 0x0 2 8 (-191720894980235) box30129_13_gram29 box30129_13_gram32
private theorem box30129_13_gram28_checked : box30129_13_gram28.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram27_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram28_run box30129_13_gram28_left_eq box30129_13_gram28_right_eq box30129_13_gram29_checked box30129_13_gram32_checked

private def box30129_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154))).map Grid.toRows)
private def box30129_13_gram35_run0 : Option (Grid 12) := box30129_13_gram35_run0Rows.map Grid.ofRows
private theorem box30129_13_gram35_run0_eq : (box30129_13_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154)) = box30129_13_gram35_run0 := by decide +kernel

private theorem box30129_13_gram35_run : box30129_13_gram27_right.bind (run row30129Orientation.signs 3 0xb194b4859154) = box30129_13_gram35_run0 :=
  box30129_13_gram35_run0_eq

private def box30129_13_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram35_run0 0 0 2 8 (-191720894980235) false).map Grid.toRows)
private def box30129_13_gram35_left : Option (Grid 12) := box30129_13_gram35_leftRows.map Grid.ofRows
private theorem box30129_13_gram35_left_eq : splitChild? row30129Orientation.signs box30129_13_gram35_run0 0 0 2 8 (-191720894980235) false = box30129_13_gram35_left := by decide +kernel

private def box30129_13_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram35_run0 0 0 2 8 (-191720894980235) true).map Grid.toRows)
private def box30129_13_gram35_right : Option (Grid 12) := box30129_13_gram35_rightRows.map Grid.ofRows
private theorem box30129_13_gram35_right_eq : splitChild? row30129Orientation.signs box30129_13_gram35_run0 0 0 2 8 (-191720894980235) true = box30129_13_gram35_right := by decide +kernel

private def box30129_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram35_left.bind (run row30129Orientation.signs 4 0xa6b8865265828652))).map Grid.toRows)
private def box30129_13_gram36_run0 : Option (Grid 12) := box30129_13_gram36_run0Rows.map Grid.ofRows
private theorem box30129_13_gram36_run0_eq : (box30129_13_gram35_left.bind (run row30129Orientation.signs 4 0xa6b8865265828652)) = box30129_13_gram36_run0 := by decide +kernel

private theorem box30129_13_gram36_run : box30129_13_gram35_left.bind (run row30129Orientation.signs 4 0xa6b8865265828652) = box30129_13_gram36_run0 :=
  box30129_13_gram36_run0_eq

private def box30129_13_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram36_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram36_left : Option (Grid 12) := box30129_13_gram36_leftRows.map Grid.ofRows
private theorem box30129_13_gram36_left_eq : splitChild? row30129Orientation.signs box30129_13_gram36_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram36_left := by decide +kernel

private def box30129_13_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram36_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram36_right : Option (Grid 12) := box30129_13_gram36_rightRows.map Grid.ofRows
private theorem box30129_13_gram36_right_eq : splitChild? row30129Orientation.signs box30129_13_gram36_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram36_right := by decide +kernel

private def box30129_13_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram36_left.bind (run row30129Orientation.signs 14 0x615221ba65b8a2b861b8b5a886b581b561b5ba85b1852185b265b584))).map Grid.toRows)
private def box30129_13_gram37_run0 : Option (Grid 12) := box30129_13_gram37_run0Rows.map Grid.ofRows
private theorem box30129_13_gram37_run0_eq : (box30129_13_gram36_left.bind (run row30129Orientation.signs 14 0x615221ba65b8a2b861b8b5a886b581b561b5ba85b1852185b265b584)) = box30129_13_gram37_run0 := by decide +kernel

private theorem box30129_13_gram37_run : box30129_13_gram36_left.bind (run row30129Orientation.signs 14 0x615221ba65b8a2b861b8b5a886b581b561b5ba85b1852185b265b584) = box30129_13_gram37_run0 :=
  box30129_13_gram37_run0_eq

def box30129_13_gram37 : Tree 12 := .close 14 0x615221ba65b8a2b861b8b5a886b581b561b5ba85b1852185b265b584
private theorem box30129_13_gram37_checked : box30129_13_gram37.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram36_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram37_run (by decide +kernel)

private def box30129_13_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram36_right.bind (run row30129Orientation.signs 14 0x615221ba65b861b861a8b28686b581b5ba85a285b185218565828652))).map Grid.toRows)
private def box30129_13_gram38_run0 : Option (Grid 12) := box30129_13_gram38_run0Rows.map Grid.ofRows
private theorem box30129_13_gram38_run0_eq : (box30129_13_gram36_right.bind (run row30129Orientation.signs 14 0x615221ba65b861b861a8b28686b581b5ba85a285b185218565828652)) = box30129_13_gram38_run0 := by decide +kernel

private theorem box30129_13_gram38_run : box30129_13_gram36_right.bind (run row30129Orientation.signs 14 0x615221ba65b861b861a8b28686b581b5ba85a285b185218565828652) = box30129_13_gram38_run0 :=
  box30129_13_gram38_run0_eq

def box30129_13_gram38 : Tree 12 := .close 14 0x615221ba65b861b861a8b28686b581b5ba85a285b185218565828652
private theorem box30129_13_gram38_checked : box30129_13_gram38.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram36_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram38_run (by decide +kernel)

def box30129_13_gram36 : Tree 12 := .split 4 0xa6b8865265828652 5 8 (-99360185795851) box30129_13_gram37 box30129_13_gram38
private theorem box30129_13_gram36_checked : box30129_13_gram36.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram35_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram36_run box30129_13_gram36_left_eq box30129_13_gram36_right_eq box30129_13_gram37_checked box30129_13_gram38_checked

private def box30129_13_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram35_right.bind (run row30129Orientation.signs 14 0x6582865286b56582865286b56582865286b56582865286b565828652))).map Grid.toRows)
private def box30129_13_gram39_run0 : Option (Grid 12) := box30129_13_gram39_run0Rows.map Grid.ofRows
private theorem box30129_13_gram39_run0_eq : (box30129_13_gram35_right.bind (run row30129Orientation.signs 14 0x6582865286b56582865286b56582865286b56582865286b565828652)) = box30129_13_gram39_run0 := by decide +kernel

private theorem box30129_13_gram39_run : box30129_13_gram35_right.bind (run row30129Orientation.signs 14 0x6582865286b56582865286b56582865286b56582865286b565828652) = box30129_13_gram39_run0 :=
  box30129_13_gram39_run0_eq

private def box30129_13_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram39_run0 0 0 5 8 (-99360185795851) false).map Grid.toRows)
private def box30129_13_gram39_left : Option (Grid 12) := box30129_13_gram39_leftRows.map Grid.ofRows
private theorem box30129_13_gram39_left_eq : splitChild? row30129Orientation.signs box30129_13_gram39_run0 0 0 5 8 (-99360185795851) false = box30129_13_gram39_left := by decide +kernel

private def box30129_13_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30129Orientation.signs box30129_13_gram39_run0 0 0 5 8 (-99360185795851) true).map Grid.toRows)
private def box30129_13_gram39_right : Option (Grid 12) := box30129_13_gram39_rightRows.map Grid.ofRows
private theorem box30129_13_gram39_right_eq : splitChild? row30129Orientation.signs box30129_13_gram39_run0 0 0 5 8 (-99360185795851) true = box30129_13_gram39_right := by decide +kernel

private def box30129_13_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram39_left.bind (run row30129Orientation.signs 18 0x42b5b265426565b4b5946582865264b842b8b2a886b5b4856485a285b265b58465828652))).map Grid.toRows)
private def box30129_13_gram40_run0 : Option (Grid 12) := box30129_13_gram40_run0Rows.map Grid.ofRows
private theorem box30129_13_gram40_run0_eq : (box30129_13_gram39_left.bind (run row30129Orientation.signs 18 0x42b5b265426565b4b5946582865264b842b8b2a886b5b4856485a285b265b58465828652)) = box30129_13_gram40_run0 := by decide +kernel

private theorem box30129_13_gram40_run : box30129_13_gram39_left.bind (run row30129Orientation.signs 18 0x42b5b265426565b4b5946582865264b842b8b2a886b5b4856485a285b265b58465828652) = box30129_13_gram40_run0 :=
  box30129_13_gram40_run0_eq

def box30129_13_gram40 : Tree 12 := .close 18 0x42b5b265426565b4b5946582865264b842b8b2a886b5b4856485a285b265b58465828652
private theorem box30129_13_gram40_checked : box30129_13_gram40.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram39_left = true :=
  Tree.checkToFrom_close_eq box30129_13_gram40_run (by decide +kernel)

private def box30129_13_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30129_13_gram39_right.bind (run row30129Orientation.signs 26 0x41b881b6b1a686b5ba85a685a165816565828652615261bab58686b5a685a6826582615221baa6b8b28686b5ba85a28565828652))).map Grid.toRows)
private def box30129_13_gram41_run0 : Option (Grid 12) := box30129_13_gram41_run0Rows.map Grid.ofRows
private theorem box30129_13_gram41_run0_eq : (box30129_13_gram39_right.bind (run row30129Orientation.signs 26 0x41b881b6b1a686b5ba85a685a165816565828652615261bab58686b5a685a6826582615221baa6b8b28686b5ba85a28565828652)) = box30129_13_gram41_run0 := by decide +kernel

private theorem box30129_13_gram41_run : box30129_13_gram39_right.bind (run row30129Orientation.signs 26 0x41b881b6b1a686b5ba85a685a165816565828652615261bab58686b5a685a6826582615221baa6b8b28686b5ba85a28565828652) = box30129_13_gram41_run0 :=
  box30129_13_gram41_run0_eq

def box30129_13_gram41 : Tree 12 := .close 26 0x41b881b6b1a686b5ba85a685a165816565828652615261bab58686b5a685a6826582615221baa6b8b28686b5ba85a28565828652
private theorem box30129_13_gram41_checked : box30129_13_gram41.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram39_right = true :=
  Tree.checkToFrom_close_eq box30129_13_gram41_run (by decide +kernel)

def box30129_13_gram39 : Tree 12 := .split 14 0x6582865286b56582865286b56582865286b56582865286b565828652 5 8 (-99360185795851) box30129_13_gram40 box30129_13_gram41
private theorem box30129_13_gram39_checked : box30129_13_gram39.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram35_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram39_run box30129_13_gram39_left_eq box30129_13_gram39_right_eq box30129_13_gram40_checked box30129_13_gram41_checked

def box30129_13_gram35 : Tree 12 := .split 3 0xb194b4859154 2 8 (-191720894980235) box30129_13_gram36 box30129_13_gram39
private theorem box30129_13_gram35_checked : box30129_13_gram35.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram27_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram35_run box30129_13_gram35_left_eq box30129_13_gram35_right_eq box30129_13_gram36_checked box30129_13_gram39_checked

def box30129_13_gram27 : Tree 12 := .split 0 0x0 4 5 (95829129543431) box30129_13_gram28 box30129_13_gram35
private theorem box30129_13_gram27_checked : box30129_13_gram27.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box30129_13_gram27_run box30129_13_gram27_left_eq box30129_13_gram27_right_eq box30129_13_gram28_checked box30129_13_gram35_checked

def box30129_13_gram25 : Tree 12 := .split 0 0x0 5 8 (-112154747085334) box30129_13_gram26 box30129_13_gram27
theorem box30129_13_gram25_checked : box30129_13_gram25.checkToFrom row30129Orientation.signs (fun _ => false) box30129_13_gram24_left = true :=
  Tree.checkToFrom_split_eq box30129_13_gram25_run box30129_13_gram25_left_eq box30129_13_gram25_right_eq box30129_13_gram26_checked box30129_13_gram27_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
