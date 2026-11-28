module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part107.Row26365Box15.Bounds

/-! # Gram checks for row 26365 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box26365_15_gram200_run : box26365_15_gram0_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram0_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram0_right

private def box26365_15_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram0_right 0 0 2 4 (-106239557762503) false).map Grid.toRows)
private def box26365_15_gram200_left : Option (Grid 12) := box26365_15_gram200_leftRows.map Grid.ofRows
private theorem box26365_15_gram200_left_eq : splitChild? row26365Orientation.signs box26365_15_gram0_right 0 0 2 4 (-106239557762503) false = box26365_15_gram200_left := by decide +kernel

private def box26365_15_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram0_right 0 0 2 4 (-106239557762503) true).map Grid.toRows)
private def box26365_15_gram200_right : Option (Grid 12) := box26365_15_gram200_rightRows.map Grid.ofRows
private theorem box26365_15_gram200_right_eq : splitChild? row26365Orientation.signs box26365_15_gram0_right 0 0 2 4 (-106239557762503) true = box26365_15_gram200_right := by decide +kernel

private def box26365_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram200_left.bind (run row26365Orientation.signs 7 0x9240904180438432913232402140))).map Grid.toRows)
private def box26365_15_gram201_run0 : Option (Grid 12) := box26365_15_gram201_run0Rows.map Grid.ofRows
private theorem box26365_15_gram201_run0_eq : (box26365_15_gram200_left.bind (run row26365Orientation.signs 7 0x9240904180438432913232402140)) = box26365_15_gram201_run0 := by decide +kernel

private theorem box26365_15_gram201_run : box26365_15_gram200_left.bind (run row26365Orientation.signs 7 0x9240904180438432913232402140) = box26365_15_gram201_run0 :=
  box26365_15_gram201_run0_eq

private def box26365_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram201_run0 0 0 2 9 (-80522616110513) false).map Grid.toRows)
private def box26365_15_gram201_left : Option (Grid 12) := box26365_15_gram201_leftRows.map Grid.ofRows
private theorem box26365_15_gram201_left_eq : splitChild? row26365Orientation.signs box26365_15_gram201_run0 0 0 2 9 (-80522616110513) false = box26365_15_gram201_left := by decide +kernel

private def box26365_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram201_run0 0 0 2 9 (-80522616110513) true).map Grid.toRows)
private def box26365_15_gram201_right : Option (Grid 12) := box26365_15_gram201_rightRows.map Grid.ofRows
private theorem box26365_15_gram201_right_eq : splitChild? row26365Orientation.signs box26365_15_gram201_run0 0 0 2 9 (-80522616110513) true = box26365_15_gram201_right := by decide +kernel

private theorem box26365_15_gram202_run : box26365_15_gram201_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram201_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram201_left

private def box26365_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram201_left 0 0 2 4 (-135491390134217) false).map Grid.toRows)
private def box26365_15_gram202_left : Option (Grid 12) := box26365_15_gram202_leftRows.map Grid.ofRows
private theorem box26365_15_gram202_left_eq : splitChild? row26365Orientation.signs box26365_15_gram201_left 0 0 2 4 (-135491390134217) false = box26365_15_gram202_left := by decide +kernel

private def box26365_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram201_left 0 0 2 4 (-135491390134217) true).map Grid.toRows)
private def box26365_15_gram202_right : Option (Grid 12) := box26365_15_gram202_rightRows.map Grid.ofRows
private theorem box26365_15_gram202_right_eq : splitChild? row26365Orientation.signs box26365_15_gram201_left 0 0 2 4 (-135491390134217) true = box26365_15_gram202_right := by decide +kernel

private def box26365_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram202_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_15_gram203_run0 : Option (Grid 12) := box26365_15_gram203_run0Rows.map Grid.ofRows
private theorem box26365_15_gram203_run0_eq : (box26365_15_gram202_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_15_gram203_run0 := by decide +kernel

private theorem box26365_15_gram203_run : box26365_15_gram202_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_15_gram203_run0 :=
  box26365_15_gram203_run0_eq

def box26365_15_gram203 : Tree 12 := .close 1 0x4120
private theorem box26365_15_gram203_checked : box26365_15_gram203.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram202_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram203_run (by decide +kernel)

private theorem box26365_15_gram204_run : box26365_15_gram202_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram202_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram202_right

private def box26365_15_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram202_right 0 0 2 9 (-100155115456017) false).map Grid.toRows)
private def box26365_15_gram204_left : Option (Grid 12) := box26365_15_gram204_leftRows.map Grid.ofRows
private theorem box26365_15_gram204_left_eq : splitChild? row26365Orientation.signs box26365_15_gram202_right 0 0 2 9 (-100155115456017) false = box26365_15_gram204_left := by decide +kernel

private def box26365_15_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram202_right 0 0 2 9 (-100155115456017) true).map Grid.toRows)
private def box26365_15_gram204_right : Option (Grid 12) := box26365_15_gram204_rightRows.map Grid.ofRows
private theorem box26365_15_gram204_right_eq : splitChild? row26365Orientation.signs box26365_15_gram202_right 0 0 2 9 (-100155115456017) true = box26365_15_gram204_right := by decide +kernel

private def box26365_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram204_left.bind (run row26365Orientation.signs 2 0xa1656543))).map Grid.toRows)
private def box26365_15_gram205_run0 : Option (Grid 12) := box26365_15_gram205_run0Rows.map Grid.ofRows
private theorem box26365_15_gram205_run0_eq : (box26365_15_gram204_left.bind (run row26365Orientation.signs 2 0xa1656543)) = box26365_15_gram205_run0 := by decide +kernel

private theorem box26365_15_gram205_run : box26365_15_gram204_left.bind (run row26365Orientation.signs 2 0xa1656543) = box26365_15_gram205_run0 :=
  box26365_15_gram205_run0_eq

private def box26365_15_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram205_run0 0 0 2 4 (-120865473948360) false).map Grid.toRows)
private def box26365_15_gram205_left : Option (Grid 12) := box26365_15_gram205_leftRows.map Grid.ofRows
private theorem box26365_15_gram205_left_eq : splitChild? row26365Orientation.signs box26365_15_gram205_run0 0 0 2 4 (-120865473948360) false = box26365_15_gram205_left := by decide +kernel

private def box26365_15_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram205_run0 0 0 2 4 (-120865473948360) true).map Grid.toRows)
private def box26365_15_gram205_right : Option (Grid 12) := box26365_15_gram205_rightRows.map Grid.ofRows
private theorem box26365_15_gram205_right_eq : splitChild? row26365Orientation.signs box26365_15_gram205_run0 0 0 2 4 (-120865473948360) true = box26365_15_gram205_right := by decide +kernel

private def box26365_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram205_left.bind (run row26365Orientation.signs 32 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186a953a251a821a3215321a297a386a1865293a953a251a821a321a297a386a186a953a251a821a3215321a386a1865293a251a8215321a186a251a821a1865293a951a251a0515041a8215321a186a251a821a186a253a821a321a386a165659352935491a261934063409140a186639421946094964290426042a82132402140))).map Grid.toRows)
private def box26365_15_gram206_run0 : Option (Grid 12) := box26365_15_gram206_run0Rows.map Grid.ofRows
private theorem box26365_15_gram206_run0_eq : (box26365_15_gram205_left.bind (run row26365Orientation.signs 32 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186a953a251a821a3215321a297a386a1865293a953a251a821a321a297a386a186a953a251a821a3215321a386a1865293a251a8215321a186a251a821a1865293a951a251a0515041a8215321a186a251a821a186a253a821a321a386a165659352935491a261934063409140a186639421946094964290426042a82132402140)) = box26365_15_gram206_run0 := by decide +kernel

private def box26365_15_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram206_run0.bind (run row26365Orientation.signs 32 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186a953a251a821a3215321a297a386a1865293a953a251a821a321a297a386a186a953a251a821a3215321a386a1865293a251a8215321a186a251a821a1865293))).map Grid.toRows)
private def box26365_15_gram206_run32 : Option (Grid 12) := box26365_15_gram206_run32Rows.map Grid.ofRows
private theorem box26365_15_gram206_run32_eq : (box26365_15_gram206_run0.bind (run row26365Orientation.signs 32 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186a953a251a821a3215321a297a386a1865293a953a251a821a321a297a386a186a953a251a821a3215321a386a1865293a251a8215321a186a251a821a1865293)) = box26365_15_gram206_run32 := by decide +kernel

private def box26365_15_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram206_run32.bind (run row26365Orientation.signs 17 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186))).map Grid.toRows)
private def box26365_15_gram206_run64 : Option (Grid 12) := box26365_15_gram206_run64Rows.map Grid.ofRows
private theorem box26365_15_gram206_run64_eq : (box26365_15_gram206_run32.bind (run row26365Orientation.signs 17 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186)) = box26365_15_gram206_run64 := by decide +kernel

private theorem box26365_15_gram206_run : box26365_15_gram205_left.bind (run row26365Orientation.signs 81 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186a953a251a821a3215321a297a386a1865293a953a251a821a321a297a386a186a953a251a821a3215321a386a1865293a251a8215321a186a251a821a1865293a951a251a0515041a8215321a186a251a821a186a253a821a321a386a165659352935491a261934063409140a186639421946094964290426042a82132402140) = box26365_15_gram206_run64 :=
  run_from_eq row26365Orientation.signs 32 49 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186a953a251a821a3215321a297a386a1865293a953a251a821a321a297a386a186a953a251a821a3215321a386a1865293a251a8215321a186a251a821a1865293a951a251a0515041a8215321a186a251a821a186a253a821a321a386a165659352935491a261934063409140a186639421946094964290426042a82132402140 box26365_15_gram206_run0_eq (run_from_eq row26365Orientation.signs 32 17 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186a953a251a821a3215321a297a386a1865293a953a251a821a321a297a386a186a953a251a821a3215321a386a1865293a251a8215321a186a251a821a1865293 box26365_15_gram206_run32_eq (box26365_15_gram206_run64_eq))

private def box26365_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram206_run64 0 0 2 9 (-109971365128769) false).map Grid.toRows)
private def box26365_15_gram206_left : Option (Grid 12) := box26365_15_gram206_leftRows.map Grid.ofRows
private theorem box26365_15_gram206_left_eq : splitChild? row26365Orientation.signs box26365_15_gram206_run64 0 0 2 9 (-109971365128769) false = box26365_15_gram206_left := by decide +kernel

private def box26365_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram206_run64 0 0 2 9 (-109971365128769) true).map Grid.toRows)
private def box26365_15_gram206_right : Option (Grid 12) := box26365_15_gram206_rightRows.map Grid.ofRows
private theorem box26365_15_gram206_right_eq : splitChild? row26365Orientation.signs box26365_15_gram206_run64 0 0 2 9 (-109971365128769) true = box26365_15_gram206_right := by decide +kernel

private def box26365_15_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram206_left.bind (run row26365Orientation.signs 32 0x108380a1a041a431a03181a6a386a186a395a195a953a043a962a251a341a821a321532191406140a297a386a186a195639460945293a953a96296429042a251a821a321))).map Grid.toRows)
private def box26365_15_gram207_run0 : Option (Grid 12) := box26365_15_gram207_run0Rows.map Grid.ofRows
private theorem box26365_15_gram207_run0_eq : (box26365_15_gram206_left.bind (run row26365Orientation.signs 32 0x108380a1a041a431a03181a6a386a186a395a195a953a043a962a251a341a821a321532191406140a297a386a186a195639460945293a953a96296429042a251a821a321)) = box26365_15_gram207_run0 := by decide +kernel

private def box26365_15_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram207_run0.bind (run row26365Orientation.signs 2 0x108380a1))).map Grid.toRows)
private def box26365_15_gram207_run32 : Option (Grid 12) := box26365_15_gram207_run32Rows.map Grid.ofRows
private theorem box26365_15_gram207_run32_eq : (box26365_15_gram207_run0.bind (run row26365Orientation.signs 2 0x108380a1)) = box26365_15_gram207_run32 := by decide +kernel

private theorem box26365_15_gram207_run : box26365_15_gram206_left.bind (run row26365Orientation.signs 34 0x108380a1a041a431a03181a6a386a186a395a195a953a043a962a251a341a821a321532191406140a297a386a186a195639460945293a953a96296429042a251a821a321) = box26365_15_gram207_run32 :=
  run_from_eq row26365Orientation.signs 32 2 0x108380a1a041a431a03181a6a386a186a395a195a953a043a962a251a341a821a321532191406140a297a386a186a195639460945293a953a96296429042a251a821a321 box26365_15_gram207_run0_eq (box26365_15_gram207_run32_eq)

def box26365_15_gram207 : Tree 12 := .close 34 0x108380a1a041a431a03181a6a386a186a395a195a953a043a962a251a341a821a321532191406140a297a386a186a195639460945293a953a96296429042a251a821a321
private theorem box26365_15_gram207_checked : box26365_15_gram207.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram206_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram207_run (by decide +kernel)

private def box26365_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram206_right.bind (run row26365Orientation.signs 20 0xa195a143a962a281a861a261a951a341a82191406140a38691a5a1956092a96296429042a251a821))).map Grid.toRows)
private def box26365_15_gram208_run0 : Option (Grid 12) := box26365_15_gram208_run0Rows.map Grid.ofRows
private theorem box26365_15_gram208_run0_eq : (box26365_15_gram206_right.bind (run row26365Orientation.signs 20 0xa195a143a962a281a861a261a951a341a82191406140a38691a5a1956092a96296429042a251a821)) = box26365_15_gram208_run0 := by decide +kernel

private theorem box26365_15_gram208_run : box26365_15_gram206_right.bind (run row26365Orientation.signs 20 0xa195a143a962a281a861a261a951a341a82191406140a38691a5a1956092a96296429042a251a821) = box26365_15_gram208_run0 :=
  box26365_15_gram208_run0_eq

def box26365_15_gram208 : Tree 12 := .close 20 0xa195a143a962a281a861a261a951a341a82191406140a38691a5a1956092a96296429042a251a821
private theorem box26365_15_gram208_checked : box26365_15_gram208.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram206_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram208_run (by decide +kernel)

def box26365_15_gram206 : Tree 12 := .split 81 0xa297a386a186a953a251a821a321a297a386a186a953a251a821a321a297a386a186a953a251a821a3215321a297a386a1865293a953a251a821a321a297a386a186a953a251a821a3215321a386a1865293a251a8215321a186a251a821a1865293a951a251a0515041a8215321a186a251a821a186a253a821a321a386a165659352935491a261934063409140a186639421946094964290426042a82132402140 2 9 (-109971365128769) box26365_15_gram207 box26365_15_gram208
private theorem box26365_15_gram206_checked : box26365_15_gram206.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram205_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram206_run box26365_15_gram206_left_eq box26365_15_gram206_right_eq box26365_15_gram207_checked box26365_15_gram208_checked

private def box26365_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram205_right.bind (run row26365Orientation.signs 1 0xa264))).map Grid.toRows)
private def box26365_15_gram209_run0 : Option (Grid 12) := box26365_15_gram209_run0Rows.map Grid.ofRows
private theorem box26365_15_gram209_run0_eq : (box26365_15_gram205_right.bind (run row26365Orientation.signs 1 0xa264)) = box26365_15_gram209_run0 := by decide +kernel

private theorem box26365_15_gram209_run : box26365_15_gram205_right.bind (run row26365Orientation.signs 1 0xa264) = box26365_15_gram209_run0 :=
  box26365_15_gram209_run0_eq

private def box26365_15_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram209_run0 0 0 2 9 (-109971365128769) false).map Grid.toRows)
private def box26365_15_gram209_left : Option (Grid 12) := box26365_15_gram209_leftRows.map Grid.ofRows
private theorem box26365_15_gram209_left_eq : splitChild? row26365Orientation.signs box26365_15_gram209_run0 0 0 2 9 (-109971365128769) false = box26365_15_gram209_left := by decide +kernel

private def box26365_15_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram209_run0 0 0 2 9 (-109971365128769) true).map Grid.toRows)
private def box26365_15_gram209_right : Option (Grid 12) := box26365_15_gram209_rightRows.map Grid.ofRows
private theorem box26365_15_gram209_right_eq : splitChild? row26365Orientation.signs box26365_15_gram209_run0 0 0 2 9 (-109971365128769) true = box26365_15_gram209_right := by decide +kernel

private def box26365_15_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram209_left.bind (run row26365Orientation.signs 6 0x3210a2762194529376929642))).map Grid.toRows)
private def box26365_15_gram210_run0 : Option (Grid 12) := box26365_15_gram210_run0Rows.map Grid.ofRows
private theorem box26365_15_gram210_run0_eq : (box26365_15_gram209_left.bind (run row26365Orientation.signs 6 0x3210a2762194529376929642)) = box26365_15_gram210_run0 := by decide +kernel

private theorem box26365_15_gram210_run : box26365_15_gram209_left.bind (run row26365Orientation.signs 6 0x3210a2762194529376929642) = box26365_15_gram210_run0 :=
  box26365_15_gram210_run0_eq

private def box26365_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram210_run0 0 0 2 4 (-113552515855432) false).map Grid.toRows)
private def box26365_15_gram210_left : Option (Grid 12) := box26365_15_gram210_leftRows.map Grid.ofRows
private theorem box26365_15_gram210_left_eq : splitChild? row26365Orientation.signs box26365_15_gram210_run0 0 0 2 4 (-113552515855432) false = box26365_15_gram210_left := by decide +kernel

private def box26365_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram210_run0 0 0 2 4 (-113552515855432) true).map Grid.toRows)
private def box26365_15_gram210_right : Option (Grid 12) := box26365_15_gram210_rightRows.map Grid.ofRows
private theorem box26365_15_gram210_right_eq : splitChild? row26365Orientation.signs box26365_15_gram210_run0 0 0 2 4 (-113552515855432) true = box26365_15_gram210_right := by decide +kernel

private def box26365_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram210_left.bind (run row26365Orientation.signs 22 0xa195a962a2512140a186a276219452938143a842764232908460914061408043749260929642904260428432))).map Grid.toRows)
private def box26365_15_gram211_run0 : Option (Grid 12) := box26365_15_gram211_run0Rows.map Grid.ofRows
private theorem box26365_15_gram211_run0_eq : (box26365_15_gram210_left.bind (run row26365Orientation.signs 22 0xa195a962a2512140a186a276219452938143a842764232908460914061408043749260929642904260428432)) = box26365_15_gram211_run0 := by decide +kernel

private theorem box26365_15_gram211_run : box26365_15_gram210_left.bind (run row26365Orientation.signs 22 0xa195a962a2512140a186a276219452938143a842764232908460914061408043749260929642904260428432) = box26365_15_gram211_run0 :=
  box26365_15_gram211_run0_eq

def box26365_15_gram211 : Tree 12 := .close 22 0xa195a962a2512140a186a276219452938143a842764232908460914061408043749260929642904260428432
private theorem box26365_15_gram211_checked : box26365_15_gram211.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram210_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram211_run (by decide +kernel)

private def box26365_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram210_right.bind (run row26365Orientation.signs 24 0xa186a1958143a962a8428432a251324091406140a186a27652937692a8429642904260428432a2613241532160212140))).map Grid.toRows)
private def box26365_15_gram212_run0 : Option (Grid 12) := box26365_15_gram212_run0Rows.map Grid.ofRows
private theorem box26365_15_gram212_run0_eq : (box26365_15_gram210_right.bind (run row26365Orientation.signs 24 0xa186a1958143a962a8428432a251324091406140a186a27652937692a8429642904260428432a2613241532160212140)) = box26365_15_gram212_run0 := by decide +kernel

private theorem box26365_15_gram212_run : box26365_15_gram210_right.bind (run row26365Orientation.signs 24 0xa186a1958143a962a8428432a251324091406140a186a27652937692a8429642904260428432a2613241532160212140) = box26365_15_gram212_run0 :=
  box26365_15_gram212_run0_eq

def box26365_15_gram212 : Tree 12 := .close 24 0xa186a1958143a962a8428432a251324091406140a186a27652937692a8429642904260428432a2613241532160212140
private theorem box26365_15_gram212_checked : box26365_15_gram212.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram210_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram212_run (by decide +kernel)

def box26365_15_gram210 : Tree 12 := .split 6 0x3210a2762194529376929642 2 4 (-113552515855432) box26365_15_gram211 box26365_15_gram212
private theorem box26365_15_gram210_checked : box26365_15_gram210.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram209_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram210_run box26365_15_gram210_left_eq box26365_15_gram210_right_eq box26365_15_gram211_checked box26365_15_gram212_checked

private def box26365_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram209_right.bind (run row26365Orientation.signs 30 0x86a1a86181a6a186a1958143a962a842a251a1868463a842a251846063406140a18652936042a821914061403210a276639421947692609296429042))).map Grid.toRows)
private def box26365_15_gram213_run0 : Option (Grid 12) := box26365_15_gram213_run0Rows.map Grid.ofRows
private theorem box26365_15_gram213_run0_eq : (box26365_15_gram209_right.bind (run row26365Orientation.signs 30 0x86a1a86181a6a186a1958143a962a842a251a1868463a842a251846063406140a18652936042a821914061403210a276639421947692609296429042)) = box26365_15_gram213_run0 := by decide +kernel

private theorem box26365_15_gram213_run : box26365_15_gram209_right.bind (run row26365Orientation.signs 30 0x86a1a86181a6a186a1958143a962a842a251a1868463a842a251846063406140a18652936042a821914061403210a276639421947692609296429042) = box26365_15_gram213_run0 :=
  box26365_15_gram213_run0_eq

def box26365_15_gram213 : Tree 12 := .close 30 0x86a1a86181a6a186a1958143a962a842a251a1868463a842a251846063406140a18652936042a821914061403210a276639421947692609296429042
private theorem box26365_15_gram213_checked : box26365_15_gram213.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram209_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram213_run (by decide +kernel)

def box26365_15_gram209 : Tree 12 := .split 1 0xa264 2 9 (-109971365128769) box26365_15_gram210 box26365_15_gram213
private theorem box26365_15_gram209_checked : box26365_15_gram209.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram205_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram209_run box26365_15_gram209_left_eq box26365_15_gram209_right_eq box26365_15_gram210_checked box26365_15_gram213_checked

def box26365_15_gram205 : Tree 12 := .split 2 0xa1656543 2 4 (-120865473948360) box26365_15_gram206 box26365_15_gram209
private theorem box26365_15_gram205_checked : box26365_15_gram205.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram204_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram205_run box26365_15_gram205_left_eq box26365_15_gram205_right_eq box26365_15_gram206_checked box26365_15_gram209_checked

private def box26365_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram204_right.bind (run row26365Orientation.signs 20 0xa1656593a261964063406140a1866092a821a1656593964063409140614063942194609296429042))).map Grid.toRows)
private def box26365_15_gram214_run0 : Option (Grid 12) := box26365_15_gram214_run0Rows.map Grid.ofRows
private theorem box26365_15_gram214_run0_eq : (box26365_15_gram204_right.bind (run row26365Orientation.signs 20 0xa1656593a261964063406140a1866092a821a1656593964063409140614063942194609296429042)) = box26365_15_gram214_run0 := by decide +kernel

private theorem box26365_15_gram214_run : box26365_15_gram204_right.bind (run row26365Orientation.signs 20 0xa1656593a261964063406140a1866092a821a1656593964063409140614063942194609296429042) = box26365_15_gram214_run0 :=
  box26365_15_gram214_run0_eq

private def box26365_15_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram214_run0 0 0 2 4 (-120865473948360) false).map Grid.toRows)
private def box26365_15_gram214_left : Option (Grid 12) := box26365_15_gram214_leftRows.map Grid.ofRows
private theorem box26365_15_gram214_left_eq : splitChild? row26365Orientation.signs box26365_15_gram214_run0 0 0 2 4 (-120865473948360) false = box26365_15_gram214_left := by decide +kernel

private def box26365_15_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram214_run0 0 0 2 4 (-120865473948360) true).map Grid.toRows)
private def box26365_15_gram214_right : Option (Grid 12) := box26365_15_gram214_rightRows.map Grid.ofRows
private theorem box26365_15_gram214_right_eq : splitChild? row26365Orientation.signs box26365_15_gram214_run0 0 0 2 4 (-120865473948360) true = box26365_15_gram214_right := by decide +kernel

private def box26365_15_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram214_left.bind (run row26365Orientation.signs 31 0x81a6a195a953a8b2a9628132a951a251a32153219640934091406140a386a186a1656394329421946593529360929642934290426042a821924032402140))).map Grid.toRows)
private def box26365_15_gram215_run0 : Option (Grid 12) := box26365_15_gram215_run0Rows.map Grid.ofRows
private theorem box26365_15_gram215_run0_eq : (box26365_15_gram214_left.bind (run row26365Orientation.signs 31 0x81a6a195a953a8b2a9628132a951a251a32153219640934091406140a386a186a1656394329421946593529360929642934290426042a821924032402140)) = box26365_15_gram215_run0 := by decide +kernel

private theorem box26365_15_gram215_run : box26365_15_gram214_left.bind (run row26365Orientation.signs 31 0x81a6a195a953a8b2a9628132a951a251a32153219640934091406140a386a186a1656394329421946593529360929642934290426042a821924032402140) = box26365_15_gram215_run0 :=
  box26365_15_gram215_run0_eq

def box26365_15_gram215 : Tree 12 := .close 31 0x81a6a195a953a8b2a9628132a951a251a32153219640934091406140a386a186a1656394329421946593529360929642934290426042a821924032402140
private theorem box26365_15_gram215_checked : box26365_15_gram215.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram214_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram215_run (by decide +kernel)

private def box26365_15_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram214_right.bind (run row26365Orientation.signs 32 0xa195a962a251a297a1865293a9538143a84293428432a951a251a321532132403210a386a186a165659352939342a261a82163409140614021403210a186a1652194a2646593609296429042a821))).map Grid.toRows)
private def box26365_15_gram216_run0 : Option (Grid 12) := box26365_15_gram216_run0Rows.map Grid.ofRows
private theorem box26365_15_gram216_run0_eq : (box26365_15_gram214_right.bind (run row26365Orientation.signs 32 0xa195a962a251a297a1865293a9538143a84293428432a951a251a321532132403210a386a186a165659352939342a261a82163409140614021403210a186a1652194a2646593609296429042a821)) = box26365_15_gram216_run0 := by decide +kernel

private def box26365_15_gram216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram216_run0.bind (run row26365Orientation.signs 7 0xa195a962a251a297a1865293a953))).map Grid.toRows)
private def box26365_15_gram216_run32 : Option (Grid 12) := box26365_15_gram216_run32Rows.map Grid.ofRows
private theorem box26365_15_gram216_run32_eq : (box26365_15_gram216_run0.bind (run row26365Orientation.signs 7 0xa195a962a251a297a1865293a953)) = box26365_15_gram216_run32 := by decide +kernel

private theorem box26365_15_gram216_run : box26365_15_gram214_right.bind (run row26365Orientation.signs 39 0xa195a962a251a297a1865293a9538143a84293428432a951a251a321532132403210a386a186a165659352939342a261a82163409140614021403210a186a1652194a2646593609296429042a821) = box26365_15_gram216_run32 :=
  run_from_eq row26365Orientation.signs 32 7 0xa195a962a251a297a1865293a9538143a84293428432a951a251a321532132403210a386a186a165659352939342a261a82163409140614021403210a186a1652194a2646593609296429042a821 box26365_15_gram216_run0_eq (box26365_15_gram216_run32_eq)

def box26365_15_gram216 : Tree 12 := .close 39 0xa195a962a251a297a1865293a9538143a84293428432a951a251a321532132403210a386a186a165659352939342a261a82163409140614021403210a186a1652194a2646593609296429042a821
private theorem box26365_15_gram216_checked : box26365_15_gram216.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram214_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram216_run (by decide +kernel)

def box26365_15_gram214 : Tree 12 := .split 20 0xa1656593a261964063406140a1866092a821a1656593964063409140614063942194609296429042 2 4 (-120865473948360) box26365_15_gram215 box26365_15_gram216
private theorem box26365_15_gram214_checked : box26365_15_gram214.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram204_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram214_run box26365_15_gram214_left_eq box26365_15_gram214_right_eq box26365_15_gram215_checked box26365_15_gram216_checked

def box26365_15_gram204 : Tree 12 := .split 0 0x0 2 9 (-100155115456017) box26365_15_gram205 box26365_15_gram214
private theorem box26365_15_gram204_checked : box26365_15_gram204.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram202_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram204_run box26365_15_gram204_left_eq box26365_15_gram204_right_eq box26365_15_gram205_checked box26365_15_gram214_checked

def box26365_15_gram202 : Tree 12 := .split 0 0x0 2 4 (-135491390134217) box26365_15_gram203 box26365_15_gram204
private theorem box26365_15_gram202_checked : box26365_15_gram202.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram201_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram202_run box26365_15_gram202_left_eq box26365_15_gram202_right_eq box26365_15_gram203_checked box26365_15_gram204_checked

private def box26365_15_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram201_right.bind (run row26365Orientation.signs 32 0xa186a8b2a251a186a8b2a251a186a8b2a2516140a186a8b26092a251a186a82196406140a16565936092a2519640934063409140a1866092a82196406140a1656593529360929042a261964093406340a1866092a821429096406140a1653294659360929042429096409340634063926092964290424290329490424290))).map Grid.toRows)
private def box26365_15_gram217_run0 : Option (Grid 12) := box26365_15_gram217_run0Rows.map Grid.ofRows
private theorem box26365_15_gram217_run0_eq : (box26365_15_gram201_right.bind (run row26365Orientation.signs 32 0xa186a8b2a251a186a8b2a251a186a8b2a2516140a186a8b26092a251a186a82196406140a16565936092a2519640934063409140a1866092a82196406140a1656593529360929042a261964093406340a1866092a821429096406140a1653294659360929042429096409340634063926092964290424290329490424290)) = box26365_15_gram217_run0 := by decide +kernel

private def box26365_15_gram217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram217_run0.bind (run row26365Orientation.signs 31 0xa186a8b2a251a186a8b2a251a186a8b2a2516140a186a8b26092a251a186a82196406140a16565936092a2519640934063409140a1866092a82196406140))).map Grid.toRows)
private def box26365_15_gram217_run32 : Option (Grid 12) := box26365_15_gram217_run32Rows.map Grid.ofRows
private theorem box26365_15_gram217_run32_eq : (box26365_15_gram217_run0.bind (run row26365Orientation.signs 31 0xa186a8b2a251a186a8b2a251a186a8b2a2516140a186a8b26092a251a186a82196406140a16565936092a2519640934063409140a1866092a82196406140)) = box26365_15_gram217_run32 := by decide +kernel

private theorem box26365_15_gram217_run : box26365_15_gram201_right.bind (run row26365Orientation.signs 63 0xa186a8b2a251a186a8b2a251a186a8b2a2516140a186a8b26092a251a186a82196406140a16565936092a2519640934063409140a1866092a82196406140a1656593529360929042a261964093406340a1866092a821429096406140a1653294659360929042429096409340634063926092964290424290329490424290) = box26365_15_gram217_run32 :=
  run_from_eq row26365Orientation.signs 32 31 0xa186a8b2a251a186a8b2a251a186a8b2a2516140a186a8b26092a251a186a82196406140a16565936092a2519640934063409140a1866092a82196406140a1656593529360929042a261964093406340a1866092a821429096406140a1653294659360929042429096409340634063926092964290424290329490424290 box26365_15_gram217_run0_eq (box26365_15_gram217_run32_eq)

private def box26365_15_gram217_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram217_run32 0 0 2 4 (-127350740972641) false).map Grid.toRows)
private def box26365_15_gram217_left : Option (Grid 12) := box26365_15_gram217_leftRows.map Grid.ofRows
private theorem box26365_15_gram217_left_eq : splitChild? row26365Orientation.signs box26365_15_gram217_run32 0 0 2 4 (-127350740972641) false = box26365_15_gram217_left := by decide +kernel

private def box26365_15_gram217_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram217_run32 0 0 2 4 (-127350740972641) true).map Grid.toRows)
private def box26365_15_gram217_right : Option (Grid 12) := box26365_15_gram217_rightRows.map Grid.ofRows
private theorem box26365_15_gram217_right_eq : splitChild? row26365Orientation.signs box26365_15_gram217_run32 0 0 2 4 (-127350740972641) true = box26365_15_gram217_right := by decide +kernel

private def box26365_15_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram217_left.bind (run row26365Orientation.signs 1 0x4120))).map Grid.toRows)
private def box26365_15_gram218_run0 : Option (Grid 12) := box26365_15_gram218_run0Rows.map Grid.ofRows
private theorem box26365_15_gram218_run0_eq : (box26365_15_gram217_left.bind (run row26365Orientation.signs 1 0x4120)) = box26365_15_gram218_run0 := by decide +kernel

private theorem box26365_15_gram218_run : box26365_15_gram217_left.bind (run row26365Orientation.signs 1 0x4120) = box26365_15_gram218_run0 :=
  box26365_15_gram218_run0_eq

def box26365_15_gram218 : Tree 12 := .close 1 0x4120
private theorem box26365_15_gram218_checked : box26365_15_gram218.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram217_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram218_run (by decide +kernel)

private def box26365_15_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram217_right.bind (run row26365Orientation.signs 32 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143a8b2a762764275327432a951a3216340614073a9a386a186a1657364a2938463a9538143a8b276926092a76265a1a251a321964063406140a386a186a1656593a29352938463a953a8b2769260929342a251a3219640634091406140a386a186a1653294219465935293a8b2749260929642764293429042a951a25196406340))).map Grid.toRows)
private def box26365_15_gram219_run0 : Option (Grid 12) := box26365_15_gram219_run0Rows.map Grid.ofRows
private theorem box26365_15_gram219_run0_eq : (box26365_15_gram217_right.bind (run row26365Orientation.signs 32 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143a8b2a762764275327432a951a3216340614073a9a386a186a1657364a2938463a9538143a8b276926092a76265a1a251a321964063406140a386a186a1656593a29352938463a953a8b2769260929342a251a3219640634091406140a386a186a1653294219465935293a8b2749260929642764293429042a951a25196406340)) = box26365_15_gram219_run0 := by decide +kernel

private def box26365_15_gram219_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram219_run0.bind (run row26365Orientation.signs 32 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143a8b2a762764275327432a951a3216340614073a9a386a186a1657364a2938463a9538143a8b276926092a76265a1a251a321964063406140a386a186a1656593))).map Grid.toRows)
private def box26365_15_gram219_run32 : Option (Grid 12) := box26365_15_gram219_run32Rows.map Grid.ofRows
private theorem box26365_15_gram219_run32_eq : (box26365_15_gram219_run0.bind (run row26365Orientation.signs 32 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143a8b2a762764275327432a951a3216340614073a9a386a186a1657364a2938463a9538143a8b276926092a76265a1a251a321964063406140a386a186a1656593)) = box26365_15_gram219_run32 := by decide +kernel

private def box26365_15_gram219_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram219_run32.bind (run row26365Orientation.signs 23 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143))).map Grid.toRows)
private def box26365_15_gram219_run64 : Option (Grid 12) := box26365_15_gram219_run64Rows.map Grid.ofRows
private theorem box26365_15_gram219_run64_eq : (box26365_15_gram219_run32.bind (run row26365Orientation.signs 23 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143)) = box26365_15_gram219_run64 := by decide +kernel

private theorem box26365_15_gram219_run : box26365_15_gram217_right.bind (run row26365Orientation.signs 87 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143a8b2a762764275327432a951a3216340614073a9a386a186a1657364a2938463a9538143a8b276926092a76265a1a251a321964063406140a386a186a1656593a29352938463a953a8b2769260929342a251a3219640634091406140a386a186a1653294219465935293a8b2749260929642764293429042a951a25196406340) = box26365_15_gram219_run64 :=
  run_from_eq row26365Orientation.signs 32 55 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143a8b2a762764275327432a951a3216340614073a9a386a186a1657364a2938463a9538143a8b276926092a76265a1a251a321964063406140a386a186a1656593a29352938463a953a8b2769260929342a251a3219640634091406140a386a186a1653294219465935293a8b2749260929642764293429042a951a25196406340 box26365_15_gram219_run0_eq (run_from_eq row26365Orientation.signs 32 23 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143a8b2a762764275327432a951a3216340614073a9a386a186a1657364a2938463a9538143a8b276926092a76265a1a251a321964063406140a386a186a1656593 box26365_15_gram219_run32_eq (box26365_15_gram219_run64_eq))

def box26365_15_gram219 : Tree 12 := .close 87 0xa195a9539342a932a371a271a751a7217521732153213210a386a18671a521a5a1757194736475a374a3a2938143a8b2a762764275327432a951a3216340614073a9a386a186a1657364a2938463a9538143a8b276926092a76265a1a251a321964063406140a386a186a1656593a29352938463a953a8b2769260929342a251a3219640634091406140a386a186a1653294219465935293a8b2749260929642764293429042a951a25196406340
private theorem box26365_15_gram219_checked : box26365_15_gram219.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram217_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram219_run (by decide +kernel)

def box26365_15_gram217 : Tree 12 := .split 63 0xa186a8b2a251a186a8b2a251a186a8b2a2516140a186a8b26092a251a186a82196406140a16565936092a2519640934063409140a1866092a82196406140a1656593529360929042a261964093406340a1866092a821429096406140a1653294659360929042429096409340634063926092964290424290329490424290 2 4 (-127350740972641) box26365_15_gram218 box26365_15_gram219
private theorem box26365_15_gram217_checked : box26365_15_gram217.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram201_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram217_run box26365_15_gram217_left_eq box26365_15_gram217_right_eq box26365_15_gram218_checked box26365_15_gram219_checked

def box26365_15_gram201 : Tree 12 := .split 7 0x9240904180438432913232402140 2 9 (-80522616110513) box26365_15_gram202 box26365_15_gram217
private theorem box26365_15_gram201_checked : box26365_15_gram201.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram200_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram201_run box26365_15_gram201_left_eq box26365_15_gram201_right_eq box26365_15_gram202_checked box26365_15_gram217_checked

private theorem box26365_15_gram220_run : box26365_15_gram200_right.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram200_right :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram200_right

private def box26365_15_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram200_right 0 0 2 9 (-74831993377562) false).map Grid.toRows)
private def box26365_15_gram220_left : Option (Grid 12) := box26365_15_gram220_leftRows.map Grid.ofRows
private theorem box26365_15_gram220_left_eq : splitChild? row26365Orientation.signs box26365_15_gram200_right 0 0 2 9 (-74831993377562) false = box26365_15_gram220_left := by decide +kernel

private def box26365_15_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram200_right 0 0 2 9 (-74831993377562) true).map Grid.toRows)
private def box26365_15_gram220_right : Option (Grid 12) := box26365_15_gram220_rightRows.map Grid.ofRows
private theorem box26365_15_gram220_right_eq : splitChild? row26365Orientation.signs box26365_15_gram200_right 0 0 2 9 (-74831993377562) true = box26365_15_gram220_right := by decide +kernel

private theorem box26365_15_gram221_run : box26365_15_gram220_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram220_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram220_left

private def box26365_15_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram220_left 0 0 2 4 (-69996720669698) false).map Grid.toRows)
private def box26365_15_gram221_left : Option (Grid 12) := box26365_15_gram221_leftRows.map Grid.ofRows
private theorem box26365_15_gram221_left_eq : splitChild? row26365Orientation.signs box26365_15_gram220_left 0 0 2 4 (-69996720669698) false = box26365_15_gram221_left := by decide +kernel

private def box26365_15_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram220_left 0 0 2 4 (-69996720669698) true).map Grid.toRows)
private def box26365_15_gram221_right : Option (Grid 12) := box26365_15_gram221_rightRows.map Grid.ofRows
private theorem box26365_15_gram221_right_eq : splitChild? row26365Orientation.signs box26365_15_gram220_left 0 0 2 4 (-69996720669698) true = box26365_15_gram221_right := by decide +kernel

private theorem box26365_15_gram222_run : box26365_15_gram221_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram221_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram221_left

private def box26365_15_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram221_left 0 0 2 9 (-97309804089542) false).map Grid.toRows)
private def box26365_15_gram222_left : Option (Grid 12) := box26365_15_gram222_leftRows.map Grid.ofRows
private theorem box26365_15_gram222_left_eq : splitChild? row26365Orientation.signs box26365_15_gram221_left 0 0 2 9 (-97309804089542) false = box26365_15_gram222_left := by decide +kernel

private def box26365_15_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram221_left 0 0 2 9 (-97309804089542) true).map Grid.toRows)
private def box26365_15_gram222_right : Option (Grid 12) := box26365_15_gram222_rightRows.map Grid.ofRows
private theorem box26365_15_gram222_right_eq : splitChild? row26365Orientation.signs box26365_15_gram221_left 0 0 2 9 (-97309804089542) true = box26365_15_gram222_right := by decide +kernel

private theorem box26365_15_gram223_run : box26365_15_gram222_left.bind (run row26365Orientation.signs 0 0x0) = box26365_15_gram222_left :=
  run_from_zero row26365Orientation.signs 0 box26365_15_gram222_left

private def box26365_15_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram222_left 0 0 2 4 (-88118139216101) false).map Grid.toRows)
private def box26365_15_gram223_left : Option (Grid 12) := box26365_15_gram223_leftRows.map Grid.ofRows
private theorem box26365_15_gram223_left_eq : splitChild? row26365Orientation.signs box26365_15_gram222_left 0 0 2 4 (-88118139216101) false = box26365_15_gram223_left := by decide +kernel

private def box26365_15_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram222_left 0 0 2 4 (-88118139216101) true).map Grid.toRows)
private def box26365_15_gram223_right : Option (Grid 12) := box26365_15_gram223_rightRows.map Grid.ofRows
private theorem box26365_15_gram223_right_eq : splitChild? row26365Orientation.signs box26365_15_gram222_left 0 0 2 4 (-88118139216101) true = box26365_15_gram223_right := by decide +kernel

private def box26365_15_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram223_left.bind (run row26365Orientation.signs 32 0xa497a486a794a953a842a742a342a432532184602130a297a3865293a953a2438043a842a3428432a321532193406340324021403210a386a186a376a16521947364659352939072a84260429132329063409140742063107096769274926092a962964290422140))).map Grid.toRows)
private def box26365_15_gram224_run0 : Option (Grid 12) := box26365_15_gram224_run0Rows.map Grid.ofRows
private theorem box26365_15_gram224_run0_eq : (box26365_15_gram223_left.bind (run row26365Orientation.signs 32 0xa497a486a794a953a842a742a342a432532184602130a297a3865293a953a2438043a842a3428432a321532193406340324021403210a386a186a376a16521947364659352939072a84260429132329063409140742063107096769274926092a962964290422140)) = box26365_15_gram224_run0 := by decide +kernel

private def box26365_15_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram224_run0.bind (run row26365Orientation.signs 20 0xa497a486a794a953a842a742a342a432532184602130a297a3865293a953a2438043a842a3428432))).map Grid.toRows)
private def box26365_15_gram224_run32 : Option (Grid 12) := box26365_15_gram224_run32Rows.map Grid.ofRows
private theorem box26365_15_gram224_run32_eq : (box26365_15_gram224_run0.bind (run row26365Orientation.signs 20 0xa497a486a794a953a842a742a342a432532184602130a297a3865293a953a2438043a842a3428432)) = box26365_15_gram224_run32 := by decide +kernel

private theorem box26365_15_gram224_run : box26365_15_gram223_left.bind (run row26365Orientation.signs 52 0xa497a486a794a953a842a742a342a432532184602130a297a3865293a953a2438043a842a3428432a321532193406340324021403210a386a186a376a16521947364659352939072a84260429132329063409140742063107096769274926092a962964290422140) = box26365_15_gram224_run32 :=
  run_from_eq row26365Orientation.signs 32 20 0xa497a486a794a953a842a742a342a432532184602130a297a3865293a953a2438043a842a3428432a321532193406340324021403210a386a186a376a16521947364659352939072a84260429132329063409140742063107096769274926092a962964290422140 box26365_15_gram224_run0_eq (box26365_15_gram224_run32_eq)

def box26365_15_gram224 : Tree 12 := .close 52 0xa497a486a794a953a842a742a342a432532184602130a297a3865293a953a2438043a842a3428432a321532193406340324021403210a386a186a376a16521947364659352939072a84260429132329063409140742063107096769274926092a962964290422140
private theorem box26365_15_gram224_checked : box26365_15_gram224.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram223_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram224_run (by decide +kernel)

private def box26365_15_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram223_right.bind (run row26365Orientation.signs 9 0x209790727042709676927492609296429042))).map Grid.toRows)
private def box26365_15_gram225_run0 : Option (Grid 12) := box26365_15_gram225_run0Rows.map Grid.ofRows
private theorem box26365_15_gram225_run0_eq : (box26365_15_gram223_right.bind (run row26365Orientation.signs 9 0x209790727042709676927492609296429042)) = box26365_15_gram225_run0 := by decide +kernel

private theorem box26365_15_gram225_run : box26365_15_gram223_right.bind (run row26365Orientation.signs 9 0x209790727042709676927492609296429042) = box26365_15_gram225_run0 :=
  box26365_15_gram225_run0_eq

def box26365_15_gram225 : Tree 12 := .close 9 0x209790727042709676927492609296429042
private theorem box26365_15_gram225_checked : box26365_15_gram225.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram223_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram225_run (by decide +kernel)

def box26365_15_gram223 : Tree 12 := .split 0 0x0 2 4 (-88118139216101) box26365_15_gram224 box26365_15_gram225
private theorem box26365_15_gram223_checked : box26365_15_gram223.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram222_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram223_run box26365_15_gram223_left_eq box26365_15_gram223_right_eq box26365_15_gram224_checked box26365_15_gram225_checked

private def box26365_15_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram222_right.bind (run row26365Orientation.signs 32 0x52a3529353a2a251532121303210a297a18652a35293a9538143a342a251a3215321846021402130a386a186529321438043a8428432a94032403210a16521949132a0612160634061403210219460429132329021606310609296429042))).map Grid.toRows)
private def box26365_15_gram226_run0 : Option (Grid 12) := box26365_15_gram226_run0Rows.map Grid.ofRows
private theorem box26365_15_gram226_run0_eq : (box26365_15_gram222_right.bind (run row26365Orientation.signs 32 0x52a3529353a2a251532121303210a297a18652a35293a9538143a342a251a3215321846021402130a386a186529321438043a8428432a94032403210a16521949132a0612160634061403210219460429132329021606310609296429042)) = box26365_15_gram226_run0 := by decide +kernel

private def box26365_15_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram226_run0.bind (run row26365Orientation.signs 15 0x52a3529353a2a251532121303210a297a18652a35293a9538143a342a251))).map Grid.toRows)
private def box26365_15_gram226_run32 : Option (Grid 12) := box26365_15_gram226_run32Rows.map Grid.ofRows
private theorem box26365_15_gram226_run32_eq : (box26365_15_gram226_run0.bind (run row26365Orientation.signs 15 0x52a3529353a2a251532121303210a297a18652a35293a9538143a342a251)) = box26365_15_gram226_run32 := by decide +kernel

private theorem box26365_15_gram226_run : box26365_15_gram222_right.bind (run row26365Orientation.signs 47 0x52a3529353a2a251532121303210a297a18652a35293a9538143a342a251a3215321846021402130a386a186529321438043a8428432a94032403210a16521949132a0612160634061403210219460429132329021606310609296429042) = box26365_15_gram226_run32 :=
  run_from_eq row26365Orientation.signs 32 15 0x52a3529353a2a251532121303210a297a18652a35293a9538143a342a251a3215321846021402130a386a186529321438043a8428432a94032403210a16521949132a0612160634061403210219460429132329021606310609296429042 box26365_15_gram226_run0_eq (box26365_15_gram226_run32_eq)

def box26365_15_gram226 : Tree 12 := .close 47 0x52a3529353a2a251532121303210a297a18652a35293a9538143a342a251a3215321846021402130a386a186529321438043a8428432a94032403210a16521949132a0612160634061403210219460429132329021606310609296429042
private theorem box26365_15_gram226_checked : box26365_15_gram226.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram222_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram226_run (by decide +kernel)

def box26365_15_gram222 : Tree 12 := .split 0 0x0 2 9 (-97309804089542) box26365_15_gram223 box26365_15_gram226
private theorem box26365_15_gram222_checked : box26365_15_gram222.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram221_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram222_run box26365_15_gram222_left_eq box26365_15_gram222_right_eq box26365_15_gram223_checked box26365_15_gram226_checked

private def box26365_15_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram221_right.bind (run row26365Orientation.signs 17 0x80428432329092804280984093408240982084209864804384629062964290428042))).map Grid.toRows)
private def box26365_15_gram227_run0 : Option (Grid 12) := box26365_15_gram227_run0Rows.map Grid.ofRows
private theorem box26365_15_gram227_run0_eq : (box26365_15_gram221_right.bind (run row26365Orientation.signs 17 0x80428432329092804280984093408240982084209864804384629062964290428042)) = box26365_15_gram227_run0 := by decide +kernel

private theorem box26365_15_gram227_run : box26365_15_gram221_right.bind (run row26365Orientation.signs 17 0x80428432329092804280984093408240982084209864804384629062964290428042) = box26365_15_gram227_run0 :=
  box26365_15_gram227_run0_eq

def box26365_15_gram227 : Tree 12 := .close 17 0x80428432329092804280984093408240982084209864804384629062964290428042
private theorem box26365_15_gram227_checked : box26365_15_gram227.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram221_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram227_run (by decide +kernel)

def box26365_15_gram221 : Tree 12 := .split 0 0x0 2 4 (-69996720669698) box26365_15_gram222 box26365_15_gram227
private theorem box26365_15_gram221_checked : box26365_15_gram221.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram220_left = true :=
  Tree.checkToFrom_split_eq box26365_15_gram221_run box26365_15_gram221_left_eq box26365_15_gram221_right_eq box26365_15_gram222_checked box26365_15_gram227_checked

private def box26365_15_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram220_right.bind (run row26365Orientation.signs 22 0x7692964021306092968298323240321021949132213032102194913221303210219491322130329098729062))).map Grid.toRows)
private def box26365_15_gram228_run0 : Option (Grid 12) := box26365_15_gram228_run0Rows.map Grid.ofRows
private theorem box26365_15_gram228_run0_eq : (box26365_15_gram220_right.bind (run row26365Orientation.signs 22 0x7692964021306092968298323240321021949132213032102194913221303210219491322130329098729062)) = box26365_15_gram228_run0 := by decide +kernel

private theorem box26365_15_gram228_run : box26365_15_gram220_right.bind (run row26365Orientation.signs 22 0x7692964021306092968298323240321021949132213032102194913221303210219491322130329098729062) = box26365_15_gram228_run0 :=
  box26365_15_gram228_run0_eq

private def box26365_15_gram228_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram228_run0 0 0 2 4 (-69996720669698) false).map Grid.toRows)
private def box26365_15_gram228_left : Option (Grid 12) := box26365_15_gram228_leftRows.map Grid.ofRows
private theorem box26365_15_gram228_left_eq : splitChild? row26365Orientation.signs box26365_15_gram228_run0 0 0 2 4 (-69996720669698) false = box26365_15_gram228_left := by decide +kernel

private def box26365_15_gram228_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26365Orientation.signs box26365_15_gram228_run0 0 0 2 4 (-69996720669698) true).map Grid.toRows)
private def box26365_15_gram228_right : Option (Grid 12) := box26365_15_gram228_rightRows.map Grid.ofRows
private theorem box26365_15_gram228_right_eq : splitChild? row26365Orientation.signs box26365_15_gram228_run0 0 0 2 4 (-69996720669698) true = box26365_15_gram228_right := by decide +kernel

private def box26365_15_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram228_left.bind (run row26365Orientation.signs 32 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761a2518721852173215321846021307120321085a6a386a18671a5a165529381438043a762a342634275328432703265a1732121304210321073a9a386a18671a5a16571a481437692a762753265a1a951a251a32184609640634021402130a186a165529365438143214380437492639260928462a84296429042843291323240))).map Grid.toRows)
private def box26365_15_gram229_run0 : Option (Grid 12) := box26365_15_gram229_run0Rows.map Grid.ofRows
private theorem box26365_15_gram229_run0_eq : (box26365_15_gram228_left.bind (run row26365Orientation.signs 32 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761a2518721852173215321846021307120321085a6a386a18671a5a165529381438043a762a342634275328432703265a1732121304210321073a9a386a18671a5a16571a481437692a762753265a1a951a251a32184609640634021402130a186a165529365438143214380437492639260928462a84296429042843291323240)) = box26365_15_gram229_run0 := by decide +kernel

private def box26365_15_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram229_run0.bind (run row26365Orientation.signs 32 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761a2518721852173215321846021307120321085a6a386a18671a5a165529381438043a762a342634275328432703265a1732121304210321073a9a386a18671a5))).map Grid.toRows)
private def box26365_15_gram229_run32 : Option (Grid 12) := box26365_15_gram229_run32Rows.map Grid.ofRows
private theorem box26365_15_gram229_run32_eq : (box26365_15_gram229_run0.bind (run row26365Orientation.signs 32 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761a2518721852173215321846021307120321085a6a386a18671a5a165529381438043a762a342634275328432703265a1732121304210321073a9a386a18671a5)) = box26365_15_gram229_run32 := by decide +kernel

private def box26365_15_gram229_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram229_run32.bind (run row26365Orientation.signs 14 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761))).map Grid.toRows)
private def box26365_15_gram229_run64 : Option (Grid 12) := box26365_15_gram229_run64Rows.map Grid.ofRows
private theorem box26365_15_gram229_run64_eq : (box26365_15_gram229_run32.bind (run row26365Orientation.signs 14 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761)) = box26365_15_gram229_run64 := by decide +kernel

private theorem box26365_15_gram229_run : box26365_15_gram228_left.bind (run row26365Orientation.signs 78 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761a2518721852173215321846021307120321085a6a386a18671a5a165529381438043a762a342634275328432703265a1732121304210321073a9a386a18671a5a16571a481437692a762753265a1a951a251a32184609640634021402130a186a165529365438143214380437492639260928462a84296429042843291323240) = box26365_15_gram229_run64 :=
  run_from_eq row26365Orientation.signs 32 46 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761a2518721852173215321846021307120321085a6a386a18671a5a165529381438043a762a342634275328432703265a1732121304210321073a9a386a18671a5a16571a481437692a762753265a1a951a251a32184609640634021402130a186a165529365438143214380437492639260928462a84296429042843291323240 box26365_15_gram229_run0_eq (run_from_eq row26365Orientation.signs 32 14 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761a2518721852173215321846021307120321085a6a386a18671a5a165529381438043a762a342634275328432703265a1732121304210321073a9a386a18671a5 box26365_15_gram229_run32_eq (box26365_15_gram229_run64_eq))

def box26365_15_gram229 : Tree 12 := .close 78 0x71a887a571a5a19575a3a75381437392a972753284329132a8718761a2518721852173215321846021307120321085a6a386a18671a5a165529381438043a762a342634275328432703265a1732121304210321073a9a386a18671a5a16571a481437692a762753265a1a951a251a32184609640634021402130a186a165529365438143214380437492639260928462a84296429042843291323240
private theorem box26365_15_gram229_checked : box26365_15_gram229.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram228_left = true :=
  Tree.checkToFrom_close_eq box26365_15_gram229_run (by decide +kernel)

private def box26365_15_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26365_15_gram228_right.bind (run row26365Orientation.signs 2 0x43212140))).map Grid.toRows)
private def box26365_15_gram230_run0 : Option (Grid 12) := box26365_15_gram230_run0Rows.map Grid.ofRows
private theorem box26365_15_gram230_run0_eq : (box26365_15_gram228_right.bind (run row26365Orientation.signs 2 0x43212140)) = box26365_15_gram230_run0 := by decide +kernel

private theorem box26365_15_gram230_run : box26365_15_gram228_right.bind (run row26365Orientation.signs 2 0x43212140) = box26365_15_gram230_run0 :=
  box26365_15_gram230_run0_eq

def box26365_15_gram230 : Tree 12 := .close 2 0x43212140
private theorem box26365_15_gram230_checked : box26365_15_gram230.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram228_right = true :=
  Tree.checkToFrom_close_eq box26365_15_gram230_run (by decide +kernel)

def box26365_15_gram228 : Tree 12 := .split 22 0x7692964021306092968298323240321021949132213032102194913221303210219491322130329098729062 2 4 (-69996720669698) box26365_15_gram229 box26365_15_gram230
private theorem box26365_15_gram228_checked : box26365_15_gram228.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram220_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram228_run box26365_15_gram228_left_eq box26365_15_gram228_right_eq box26365_15_gram229_checked box26365_15_gram230_checked

def box26365_15_gram220 : Tree 12 := .split 0 0x0 2 9 (-74831993377562) box26365_15_gram221 box26365_15_gram228
private theorem box26365_15_gram220_checked : box26365_15_gram220.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram200_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram220_run box26365_15_gram220_left_eq box26365_15_gram220_right_eq box26365_15_gram221_checked box26365_15_gram228_checked

def box26365_15_gram200 : Tree 12 := .split 0 0x0 2 4 (-106239557762503) box26365_15_gram201 box26365_15_gram220
theorem box26365_15_gram200_checked : box26365_15_gram200.checkToFrom row26365Orientation.signs (fun _ => false) box26365_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box26365_15_gram200_run box26365_15_gram200_left_eq box26365_15_gram200_right_eq box26365_15_gram201_checked box26365_15_gram220_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
