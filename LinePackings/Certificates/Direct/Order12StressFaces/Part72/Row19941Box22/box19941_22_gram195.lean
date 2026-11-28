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
private theorem box19941_22_gram195_run : box19941_22_gram194_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram194_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram194_left

private def box19941_22_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram194_left 0 0 3 11 (-71131076820884) false).map Grid.toRows)
private def box19941_22_gram195_left : Option (Grid 12) := box19941_22_gram195_leftRows.map Grid.ofRows
private theorem box19941_22_gram195_left_eq : splitChild? row19941Orientation.signs box19941_22_gram194_left 0 0 3 11 (-71131076820884) false = box19941_22_gram195_left := by decide +kernel

private def box19941_22_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram194_left 0 0 3 11 (-71131076820884) true).map Grid.toRows)
private def box19941_22_gram195_right : Option (Grid 12) := box19941_22_gram195_rightRows.map Grid.ofRows
private theorem box19941_22_gram195_right_eq : splitChild? row19941Orientation.signs box19941_22_gram194_left 0 0 3 11 (-71131076820884) true = box19941_22_gram195_right := by decide +kernel

private theorem box19941_22_gram196_run : box19941_22_gram195_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram195_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram195_left

private def box19941_22_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram195_left 0 0 4 11 (71131076820883) false).map Grid.toRows)
private def box19941_22_gram196_left : Option (Grid 12) := box19941_22_gram196_leftRows.map Grid.ofRows
private theorem box19941_22_gram196_left_eq : splitChild? row19941Orientation.signs box19941_22_gram195_left 0 0 4 11 (71131076820883) false = box19941_22_gram196_left := by decide +kernel

private def box19941_22_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram195_left 0 0 4 11 (71131076820883) true).map Grid.toRows)
private def box19941_22_gram196_right : Option (Grid 12) := box19941_22_gram196_rightRows.map Grid.ofRows
private theorem box19941_22_gram196_right_eq : splitChild? row19941Orientation.signs box19941_22_gram195_left 0 0 4 11 (71131076820883) true = box19941_22_gram196_right := by decide +kernel

private theorem box19941_22_gram197_run : box19941_22_gram196_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram196_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram196_left

private def box19941_22_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram196_left 0 0 1 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram197_left : Option (Grid 12) := box19941_22_gram197_leftRows.map Grid.ofRows
private theorem box19941_22_gram197_left_eq : splitChild? row19941Orientation.signs box19941_22_gram196_left 0 0 1 11 (48313523612990) false = box19941_22_gram197_left := by decide +kernel

private def box19941_22_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram196_left 0 0 1 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram197_right : Option (Grid 12) := box19941_22_gram197_rightRows.map Grid.ofRows
private theorem box19941_22_gram197_right_eq : splitChild? row19941Orientation.signs box19941_22_gram196_left 0 0 1 11 (48313523612990) true = box19941_22_gram197_right := by decide +kernel

private def box19941_22_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram197_left.bind (run row19941Orientation.signs 5 0xb052b210b031b052b231))).map Grid.toRows)
private def box19941_22_gram198_run0 : Option (Grid 12) := box19941_22_gram198_run0Rows.map Grid.ofRows
private theorem box19941_22_gram198_run0_eq : (box19941_22_gram197_left.bind (run row19941Orientation.signs 5 0xb052b210b031b052b231)) = box19941_22_gram198_run0 := by decide +kernel

private theorem box19941_22_gram198_run : box19941_22_gram197_left.bind (run row19941Orientation.signs 5 0xb052b210b031b052b231) = box19941_22_gram198_run0 :=
  box19941_22_gram198_run0_eq

private def box19941_22_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram198_run0 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram198_left : Option (Grid 12) := box19941_22_gram198_leftRows.map Grid.ofRows
private theorem box19941_22_gram198_left_eq : splitChild? row19941Orientation.signs box19941_22_gram198_run0 0 0 4 11 (48313523612990) false = box19941_22_gram198_left := by decide +kernel

private def box19941_22_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram198_run0 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram198_right : Option (Grid 12) := box19941_22_gram198_rightRows.map Grid.ofRows
private theorem box19941_22_gram198_right_eq : splitChild? row19941Orientation.signs box19941_22_gram198_run0 0 0 4 11 (48313523612990) true = box19941_22_gram198_right := by decide +kernel

private theorem box19941_22_gram199_run : box19941_22_gram198_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram198_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram198_left

private def box19941_22_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram198_left 0 0 3 11 (-97447738038423) false).map Grid.toRows)
private def box19941_22_gram199_left : Option (Grid 12) := box19941_22_gram199_leftRows.map Grid.ofRows
private theorem box19941_22_gram199_left_eq : splitChild? row19941Orientation.signs box19941_22_gram198_left 0 0 3 11 (-97447738038423) false = box19941_22_gram199_left := by decide +kernel

private def box19941_22_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram198_left 0 0 3 11 (-97447738038423) true).map Grid.toRows)
private def box19941_22_gram199_right : Option (Grid 12) := box19941_22_gram199_rightRows.map Grid.ofRows
private theorem box19941_22_gram199_right_eq : splitChild? row19941Orientation.signs box19941_22_gram198_left 0 0 3 11 (-97447738038423) true = box19941_22_gram199_right := by decide +kernel

private theorem box19941_22_gram200_run : box19941_22_gram199_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram199_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram199_left

private def box19941_22_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram199_left 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram200_left : Option (Grid 12) := box19941_22_gram200_leftRows.map Grid.ofRows
private theorem box19941_22_gram200_left_eq : splitChild? row19941Orientation.signs box19941_22_gram199_left 0 0 1 11 (36904747009044) false = box19941_22_gram200_left := by decide +kernel

private def box19941_22_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram199_left 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram200_right : Option (Grid 12) := box19941_22_gram200_rightRows.map Grid.ofRows
private theorem box19941_22_gram200_right_eq : splitChild? row19941Orientation.signs box19941_22_gram199_left 0 0 1 11 (36904747009044) true = box19941_22_gram200_right := by decide +kernel

private def box19941_22_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram200_left.bind (run row19941Orientation.signs 22 0x5362325153212130321032b521535362321021536532534121b06320b253b052605254b143b150b1b031b210))).map Grid.toRows)
private def box19941_22_gram201_run0 : Option (Grid 12) := box19941_22_gram201_run0Rows.map Grid.ofRows
private theorem box19941_22_gram201_run0_eq : (box19941_22_gram200_left.bind (run row19941Orientation.signs 22 0x5362325153212130321032b521535362321021536532534121b06320b253b052605254b143b150b1b031b210)) = box19941_22_gram201_run0 := by decide +kernel

private theorem box19941_22_gram201_run : box19941_22_gram200_left.bind (run row19941Orientation.signs 22 0x5362325153212130321032b521535362321021536532534121b06320b253b052605254b143b150b1b031b210) = box19941_22_gram201_run0 :=
  box19941_22_gram201_run0_eq

def box19941_22_gram201 : Tree 12 := .close 22 0x5362325153212130321032b521535362321021536532534121b06320b253b052605254b143b150b1b031b210
private theorem box19941_22_gram201_checked : box19941_22_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram200_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram201_run (by decide +kernel)

private def box19941_22_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram200_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_22_gram202_run0 : Option (Grid 12) := box19941_22_gram202_run0Rows.map Grid.ofRows
private theorem box19941_22_gram202_run0_eq : (box19941_22_gram200_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_22_gram202_run0 := by decide +kernel

private theorem box19941_22_gram202_run : box19941_22_gram200_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_22_gram202_run0 :=
  box19941_22_gram202_run0_eq

def box19941_22_gram202 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_22_gram202_checked : box19941_22_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram200_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram202_run (by decide +kernel)

def box19941_22_gram200 : Tree 12 := .split 0 0x0 1 11 (36904747009044) box19941_22_gram201 box19941_22_gram202
private theorem box19941_22_gram200_checked : box19941_22_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram199_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram200_run box19941_22_gram200_left_eq box19941_22_gram200_right_eq box19941_22_gram201_checked box19941_22_gram202_checked

private def box19941_22_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram199_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_22_gram203_run0 : Option (Grid 12) := box19941_22_gram203_run0Rows.map Grid.ofRows
private theorem box19941_22_gram203_run0_eq : (box19941_22_gram199_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_22_gram203_run0 := by decide +kernel

private theorem box19941_22_gram203_run : box19941_22_gram199_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_22_gram203_run0 :=
  box19941_22_gram203_run0_eq

def box19941_22_gram203 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_22_gram203_checked : box19941_22_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram199_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram203_run (by decide +kernel)

def box19941_22_gram199 : Tree 12 := .split 0 0x0 3 11 (-97447738038423) box19941_22_gram200 box19941_22_gram203
private theorem box19941_22_gram199_checked : box19941_22_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram198_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram199_run box19941_22_gram199_left_eq box19941_22_gram199_right_eq box19941_22_gram200_checked box19941_22_gram203_checked

private theorem box19941_22_gram204_run : box19941_22_gram198_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram198_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram198_right

private def box19941_22_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram198_right 0 0 3 11 (-97447738038423) false).map Grid.toRows)
private def box19941_22_gram204_left : Option (Grid 12) := box19941_22_gram204_leftRows.map Grid.ofRows
private theorem box19941_22_gram204_left_eq : splitChild? row19941Orientation.signs box19941_22_gram198_right 0 0 3 11 (-97447738038423) false = box19941_22_gram204_left := by decide +kernel

private def box19941_22_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram198_right 0 0 3 11 (-97447738038423) true).map Grid.toRows)
private def box19941_22_gram204_right : Option (Grid 12) := box19941_22_gram204_rightRows.map Grid.ofRows
private theorem box19941_22_gram204_right_eq : splitChild? row19941Orientation.signs box19941_22_gram198_right 0 0 3 11 (-97447738038423) true = box19941_22_gram204_right := by decide +kernel

private theorem box19941_22_gram205_run : box19941_22_gram204_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram204_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram204_left

private def box19941_22_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram204_left 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram205_left : Option (Grid 12) := box19941_22_gram205_leftRows.map Grid.ofRows
private theorem box19941_22_gram205_left_eq : splitChild? row19941Orientation.signs box19941_22_gram204_left 0 0 4 11 (59722300216936) false = box19941_22_gram205_left := by decide +kernel

private def box19941_22_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram204_left 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram205_right : Option (Grid 12) := box19941_22_gram205_rightRows.map Grid.ofRows
private theorem box19941_22_gram205_right_eq : splitChild? row19941Orientation.signs box19941_22_gram204_left 0 0 4 11 (59722300216936) true = box19941_22_gram205_right := by decide +kernel

private theorem box19941_22_gram206_run : box19941_22_gram205_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram205_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram205_left

private def box19941_22_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram205_left 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram206_left : Option (Grid 12) := box19941_22_gram206_leftRows.map Grid.ofRows
private theorem box19941_22_gram206_left_eq : splitChild? row19941Orientation.signs box19941_22_gram205_left 0 0 1 11 (36904747009044) false = box19941_22_gram206_left := by decide +kernel

private def box19941_22_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram205_left 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram206_right : Option (Grid 12) := box19941_22_gram206_rightRows.map Grid.ofRows
private theorem box19941_22_gram206_right_eq : splitChild? row19941Orientation.signs box19941_22_gram205_left 0 0 1 11 (36904747009044) true = box19941_22_gram206_right := by decide +kernel

private def box19941_22_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram206_left.bind (run row19941Orientation.signs 22 0x2153536253212130321032b521535362321021536532534121b06320b253b052605254b143b150b1b031b210))).map Grid.toRows)
private def box19941_22_gram207_run0 : Option (Grid 12) := box19941_22_gram207_run0Rows.map Grid.ofRows
private theorem box19941_22_gram207_run0_eq : (box19941_22_gram206_left.bind (run row19941Orientation.signs 22 0x2153536253212130321032b521535362321021536532534121b06320b253b052605254b143b150b1b031b210)) = box19941_22_gram207_run0 := by decide +kernel

private theorem box19941_22_gram207_run : box19941_22_gram206_left.bind (run row19941Orientation.signs 22 0x2153536253212130321032b521535362321021536532534121b06320b253b052605254b143b150b1b031b210) = box19941_22_gram207_run0 :=
  box19941_22_gram207_run0_eq

def box19941_22_gram207 : Tree 12 := .close 22 0x2153536253212130321032b521535362321021536532534121b06320b253b052605254b143b150b1b031b210
private theorem box19941_22_gram207_checked : box19941_22_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram206_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram207_run (by decide +kernel)

private def box19941_22_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram206_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_22_gram208_run0 : Option (Grid 12) := box19941_22_gram208_run0Rows.map Grid.ofRows
private theorem box19941_22_gram208_run0_eq : (box19941_22_gram206_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_22_gram208_run0 := by decide +kernel

private theorem box19941_22_gram208_run : box19941_22_gram206_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_22_gram208_run0 :=
  box19941_22_gram208_run0_eq

def box19941_22_gram208 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_22_gram208_checked : box19941_22_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram206_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram208_run (by decide +kernel)

def box19941_22_gram206 : Tree 12 := .split 0 0x0 1 11 (36904747009044) box19941_22_gram207 box19941_22_gram208
private theorem box19941_22_gram206_checked : box19941_22_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram205_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram206_run box19941_22_gram206_left_eq box19941_22_gram206_right_eq box19941_22_gram207_checked box19941_22_gram208_checked

private theorem box19941_22_gram209_run : box19941_22_gram205_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram205_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram205_right

private def box19941_22_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram205_right 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram209_left : Option (Grid 12) := box19941_22_gram209_leftRows.map Grid.ofRows
private theorem box19941_22_gram209_left_eq : splitChild? row19941Orientation.signs box19941_22_gram205_right 0 0 1 11 (36904747009044) false = box19941_22_gram209_left := by decide +kernel

private def box19941_22_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram205_right 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram209_right : Option (Grid 12) := box19941_22_gram209_rightRows.map Grid.ofRows
private theorem box19941_22_gram209_right_eq : splitChild? row19941Orientation.signs box19941_22_gram205_right 0 0 1 11 (36904747009044) true = box19941_22_gram209_right := by decide +kernel

private def box19941_22_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram209_left.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b063203210b25321b0b031b210))).map Grid.toRows)
private def box19941_22_gram210_run0 : Option (Grid 12) := box19941_22_gram210_run0Rows.map Grid.ofRows
private theorem box19941_22_gram210_run0_eq : (box19941_22_gram209_left.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b063203210b25321b0b031b210)) = box19941_22_gram210_run0 := by decide +kernel

private theorem box19941_22_gram210_run : box19941_22_gram209_left.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b063203210b25321b0b031b210) = box19941_22_gram210_run0 :=
  box19941_22_gram210_run0_eq

def box19941_22_gram210 : Tree 12 := .close 14 0x52b3b2535362321021535362653221b063203210b25321b0b031b210
private theorem box19941_22_gram210_checked : box19941_22_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram209_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram210_run (by decide +kernel)

private def box19941_22_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram209_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_22_gram211_run0 : Option (Grid 12) := box19941_22_gram211_run0Rows.map Grid.ofRows
private theorem box19941_22_gram211_run0_eq : (box19941_22_gram209_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_22_gram211_run0 := by decide +kernel

private theorem box19941_22_gram211_run : box19941_22_gram209_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_22_gram211_run0 :=
  box19941_22_gram211_run0_eq

def box19941_22_gram211 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_22_gram211_checked : box19941_22_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram211_run (by decide +kernel)

def box19941_22_gram209 : Tree 12 := .split 0 0x0 1 11 (36904747009044) box19941_22_gram210 box19941_22_gram211
private theorem box19941_22_gram209_checked : box19941_22_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram205_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram209_run box19941_22_gram209_left_eq box19941_22_gram209_right_eq box19941_22_gram210_checked box19941_22_gram211_checked

def box19941_22_gram205 : Tree 12 := .split 0 0x0 4 11 (59722300216936) box19941_22_gram206 box19941_22_gram209
private theorem box19941_22_gram205_checked : box19941_22_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram204_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram205_run box19941_22_gram205_left_eq box19941_22_gram205_right_eq box19941_22_gram206_checked box19941_22_gram209_checked

private def box19941_22_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram204_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_22_gram212_run0 : Option (Grid 12) := box19941_22_gram212_run0Rows.map Grid.ofRows
private theorem box19941_22_gram212_run0_eq : (box19941_22_gram204_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_22_gram212_run0 := by decide +kernel

private theorem box19941_22_gram212_run : box19941_22_gram204_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_22_gram212_run0 :=
  box19941_22_gram212_run0_eq

def box19941_22_gram212 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_22_gram212_checked : box19941_22_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram204_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram212_run (by decide +kernel)

def box19941_22_gram204 : Tree 12 := .split 0 0x0 3 11 (-97447738038423) box19941_22_gram205 box19941_22_gram212
private theorem box19941_22_gram204_checked : box19941_22_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram198_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram204_run box19941_22_gram204_left_eq box19941_22_gram204_right_eq box19941_22_gram205_checked box19941_22_gram212_checked

def box19941_22_gram198 : Tree 12 := .split 5 0xb052b210b031b052b231 4 11 (48313523612990) box19941_22_gram199 box19941_22_gram204
private theorem box19941_22_gram198_checked : box19941_22_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram197_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram198_run box19941_22_gram198_left_eq box19941_22_gram198_right_eq box19941_22_gram199_checked box19941_22_gram204_checked

private def box19941_22_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram197_right.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_22_gram213_run0 : Option (Grid 12) := box19941_22_gram213_run0Rows.map Grid.ofRows
private theorem box19941_22_gram213_run0_eq : (box19941_22_gram197_right.bind (run row19941Orientation.signs 1 0xb051)) = box19941_22_gram213_run0 := by decide +kernel

private theorem box19941_22_gram213_run : box19941_22_gram197_right.bind (run row19941Orientation.signs 1 0xb051) = box19941_22_gram213_run0 :=
  box19941_22_gram213_run0_eq

private def box19941_22_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram213_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram213_left : Option (Grid 12) := box19941_22_gram213_leftRows.map Grid.ofRows
private theorem box19941_22_gram213_left_eq : splitChild? row19941Orientation.signs box19941_22_gram213_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram213_left := by decide +kernel

private def box19941_22_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram213_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram213_right : Option (Grid 12) := box19941_22_gram213_rightRows.map Grid.ofRows
private theorem box19941_22_gram213_right_eq : splitChild? row19941Orientation.signs box19941_22_gram213_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram213_right := by decide +kernel

private theorem box19941_22_gram214_run : box19941_22_gram213_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram213_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram213_left

private def box19941_22_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram213_left 0 0 4 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram214_left : Option (Grid 12) := box19941_22_gram214_leftRows.map Grid.ofRows
private theorem box19941_22_gram214_left_eq : splitChild? row19941Orientation.signs box19941_22_gram213_left 0 0 4 11 (48313523612990) false = box19941_22_gram214_left := by decide +kernel

private def box19941_22_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram213_left 0 0 4 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram214_right : Option (Grid 12) := box19941_22_gram214_rightRows.map Grid.ofRows
private theorem box19941_22_gram214_right_eq : splitChild? row19941Orientation.signs box19941_22_gram213_left 0 0 4 11 (48313523612990) true = box19941_22_gram214_right := by decide +kernel

private def box19941_22_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram214_left.bind (run row19941Orientation.signs 7 0x54b3b453543143b543b143ba54b1))).map Grid.toRows)
private def box19941_22_gram215_run0 : Option (Grid 12) := box19941_22_gram215_run0Rows.map Grid.ofRows
private theorem box19941_22_gram215_run0_eq : (box19941_22_gram214_left.bind (run row19941Orientation.signs 7 0x54b3b453543143b543b143ba54b1)) = box19941_22_gram215_run0 := by decide +kernel

private theorem box19941_22_gram215_run : box19941_22_gram214_left.bind (run row19941Orientation.signs 7 0x54b3b453543143b543b143ba54b1) = box19941_22_gram215_run0 :=
  box19941_22_gram215_run0_eq

def box19941_22_gram215 : Tree 12 := .close 7 0x54b3b453543143b543b143ba54b1
private theorem box19941_22_gram215_checked : box19941_22_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram214_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram215_run (by decide +kernel)

private def box19941_22_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram214_right.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_22_gram216_run0 : Option (Grid 12) := box19941_22_gram216_run0Rows.map Grid.ofRows
private theorem box19941_22_gram216_run0_eq : (box19941_22_gram214_right.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_22_gram216_run0 := by decide +kernel

private theorem box19941_22_gram216_run : box19941_22_gram214_right.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_22_gram216_run0 :=
  box19941_22_gram216_run0_eq

private def box19941_22_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram216_run0 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram216_left : Option (Grid 12) := box19941_22_gram216_leftRows.map Grid.ofRows
private theorem box19941_22_gram216_left_eq : splitChild? row19941Orientation.signs box19941_22_gram216_run0 0 0 1 11 (59722300216936) false = box19941_22_gram216_left := by decide +kernel

private def box19941_22_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram216_run0 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram216_right : Option (Grid 12) := box19941_22_gram216_rightRows.map Grid.ofRows
private theorem box19941_22_gram216_right_eq : splitChild? row19941Orientation.signs box19941_22_gram216_run0 0 0 1 11 (59722300216936) true = box19941_22_gram216_right := by decide +kernel

private def box19941_22_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram216_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1))).map Grid.toRows)
private def box19941_22_gram217_run0 : Option (Grid 12) := box19941_22_gram217_run0Rows.map Grid.ofRows
private theorem box19941_22_gram217_run0_eq : (box19941_22_gram216_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1)) = box19941_22_gram217_run0 := by decide +kernel

private theorem box19941_22_gram217_run : box19941_22_gram216_left.bind (run row19941Orientation.signs 5 0xb43143ba43b554b1a3b1) = box19941_22_gram217_run0 :=
  box19941_22_gram217_run0_eq

def box19941_22_gram217 : Tree 12 := .close 5 0xb43143ba43b554b1a3b1
private theorem box19941_22_gram217_checked : box19941_22_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram216_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram217_run (by decide +kernel)

private def box19941_22_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram216_right.bind (run row19941Orientation.signs 2 0x43baa3b1))).map Grid.toRows)
private def box19941_22_gram218_run0 : Option (Grid 12) := box19941_22_gram218_run0Rows.map Grid.ofRows
private theorem box19941_22_gram218_run0_eq : (box19941_22_gram216_right.bind (run row19941Orientation.signs 2 0x43baa3b1)) = box19941_22_gram218_run0 := by decide +kernel

private theorem box19941_22_gram218_run : box19941_22_gram216_right.bind (run row19941Orientation.signs 2 0x43baa3b1) = box19941_22_gram218_run0 :=
  box19941_22_gram218_run0_eq

private def box19941_22_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram218_run0 0 0 4 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram218_left : Option (Grid 12) := box19941_22_gram218_leftRows.map Grid.ofRows
private theorem box19941_22_gram218_left_eq : splitChild? row19941Orientation.signs box19941_22_gram218_run0 0 0 4 11 (59722300216936) false = box19941_22_gram218_left := by decide +kernel

private def box19941_22_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram218_run0 0 0 4 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram218_right : Option (Grid 12) := box19941_22_gram218_rightRows.map Grid.ofRows
private theorem box19941_22_gram218_right_eq : splitChild? row19941Orientation.signs box19941_22_gram218_run0 0 0 4 11 (59722300216936) true = box19941_22_gram218_right := by decide +kernel

private def box19941_22_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram218_left.bind (run row19941Orientation.signs 3 0x54b354b143b1))).map Grid.toRows)
private def box19941_22_gram219_run0 : Option (Grid 12) := box19941_22_gram219_run0Rows.map Grid.ofRows
private theorem box19941_22_gram219_run0_eq : (box19941_22_gram218_left.bind (run row19941Orientation.signs 3 0x54b354b143b1)) = box19941_22_gram219_run0 := by decide +kernel

private theorem box19941_22_gram219_run : box19941_22_gram218_left.bind (run row19941Orientation.signs 3 0x54b354b143b1) = box19941_22_gram219_run0 :=
  box19941_22_gram219_run0_eq

def box19941_22_gram219 : Tree 12 := .close 3 0x54b354b143b1
private theorem box19941_22_gram219_checked : box19941_22_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram218_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram219_run (by decide +kernel)

private def box19941_22_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram218_right.bind (run row19941Orientation.signs 4 0x54b343b143ba54b1))).map Grid.toRows)
private def box19941_22_gram220_run0 : Option (Grid 12) := box19941_22_gram220_run0Rows.map Grid.ofRows
private theorem box19941_22_gram220_run0_eq : (box19941_22_gram218_right.bind (run row19941Orientation.signs 4 0x54b343b143ba54b1)) = box19941_22_gram220_run0 := by decide +kernel

private theorem box19941_22_gram220_run : box19941_22_gram218_right.bind (run row19941Orientation.signs 4 0x54b343b143ba54b1) = box19941_22_gram220_run0 :=
  box19941_22_gram220_run0_eq

def box19941_22_gram220 : Tree 12 := .close 4 0x54b343b143ba54b1
private theorem box19941_22_gram220_checked : box19941_22_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram218_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram220_run (by decide +kernel)

def box19941_22_gram218 : Tree 12 := .split 2 0x43baa3b1 4 11 (59722300216936) box19941_22_gram219 box19941_22_gram220
private theorem box19941_22_gram218_checked : box19941_22_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram216_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram218_run box19941_22_gram218_left_eq box19941_22_gram218_right_eq box19941_22_gram219_checked box19941_22_gram220_checked

def box19941_22_gram216 : Tree 12 := .split 1 0xa1b4 1 11 (59722300216936) box19941_22_gram217 box19941_22_gram218
private theorem box19941_22_gram216_checked : box19941_22_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram214_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram216_run box19941_22_gram216_left_eq box19941_22_gram216_right_eq box19941_22_gram217_checked box19941_22_gram218_checked

def box19941_22_gram214 : Tree 12 := .split 0 0x0 4 11 (48313523612990) box19941_22_gram215 box19941_22_gram216
private theorem box19941_22_gram214_checked : box19941_22_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram213_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram214_run box19941_22_gram214_left_eq box19941_22_gram214_right_eq box19941_22_gram215_checked box19941_22_gram216_checked

private def box19941_22_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram213_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_22_gram221_run0 : Option (Grid 12) := box19941_22_gram221_run0Rows.map Grid.ofRows
private theorem box19941_22_gram221_run0_eq : (box19941_22_gram213_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_22_gram221_run0 := by decide +kernel

private theorem box19941_22_gram221_run : box19941_22_gram213_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_22_gram221_run0 :=
  box19941_22_gram221_run0_eq

def box19941_22_gram221 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_22_gram221_checked : box19941_22_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram213_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram221_run (by decide +kernel)

def box19941_22_gram213 : Tree 12 := .split 1 0xb051 3 11 (-93948630028777) box19941_22_gram214 box19941_22_gram221
private theorem box19941_22_gram213_checked : box19941_22_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram197_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram213_run box19941_22_gram213_left_eq box19941_22_gram213_right_eq box19941_22_gram214_checked box19941_22_gram221_checked

def box19941_22_gram197 : Tree 12 := .split 0 0x0 1 11 (48313523612990) box19941_22_gram198 box19941_22_gram213
private theorem box19941_22_gram197_checked : box19941_22_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram196_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram197_run box19941_22_gram197_left_eq box19941_22_gram197_right_eq box19941_22_gram198_checked box19941_22_gram213_checked

private theorem box19941_22_gram222_run : box19941_22_gram196_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram196_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram196_right

private def box19941_22_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram196_right 0 0 4 11 (93948630028776) false).map Grid.toRows)
private def box19941_22_gram222_left : Option (Grid 12) := box19941_22_gram222_leftRows.map Grid.ofRows
private theorem box19941_22_gram222_left_eq : splitChild? row19941Orientation.signs box19941_22_gram196_right 0 0 4 11 (93948630028776) false = box19941_22_gram222_left := by decide +kernel

private def box19941_22_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram196_right 0 0 4 11 (93948630028776) true).map Grid.toRows)
private def box19941_22_gram222_right : Option (Grid 12) := box19941_22_gram222_rightRows.map Grid.ofRows
private theorem box19941_22_gram222_right_eq : splitChild? row19941Orientation.signs box19941_22_gram196_right 0 0 4 11 (93948630028776) true = box19941_22_gram222_right := by decide +kernel

private theorem box19941_22_gram223_run : box19941_22_gram222_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram222_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram222_left

private def box19941_22_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram222_left 0 0 1 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram223_left : Option (Grid 12) := box19941_22_gram223_leftRows.map Grid.ofRows
private theorem box19941_22_gram223_left_eq : splitChild? row19941Orientation.signs box19941_22_gram222_left 0 0 1 11 (48313523612990) false = box19941_22_gram223_left := by decide +kernel

private def box19941_22_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram222_left 0 0 1 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram223_right : Option (Grid 12) := box19941_22_gram223_rightRows.map Grid.ofRows
private theorem box19941_22_gram223_right_eq : splitChild? row19941Orientation.signs box19941_22_gram222_left 0 0 1 11 (48313523612990) true = box19941_22_gram223_right := by decide +kernel

private def box19941_22_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram223_left.bind (run row19941Orientation.signs 3 0xb031b051b231))).map Grid.toRows)
private def box19941_22_gram224_run0 : Option (Grid 12) := box19941_22_gram224_run0Rows.map Grid.ofRows
private theorem box19941_22_gram224_run0_eq : (box19941_22_gram223_left.bind (run row19941Orientation.signs 3 0xb031b051b231)) = box19941_22_gram224_run0 := by decide +kernel

private theorem box19941_22_gram224_run : box19941_22_gram223_left.bind (run row19941Orientation.signs 3 0xb031b051b231) = box19941_22_gram224_run0 :=
  box19941_22_gram224_run0_eq

private def box19941_22_gram224_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram224_run0 0 0 3 11 (-97447738038423) false).map Grid.toRows)
private def box19941_22_gram224_left : Option (Grid 12) := box19941_22_gram224_leftRows.map Grid.ofRows
private theorem box19941_22_gram224_left_eq : splitChild? row19941Orientation.signs box19941_22_gram224_run0 0 0 3 11 (-97447738038423) false = box19941_22_gram224_left := by decide +kernel

private def box19941_22_gram224_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram224_run0 0 0 3 11 (-97447738038423) true).map Grid.toRows)
private def box19941_22_gram224_right : Option (Grid 12) := box19941_22_gram224_rightRows.map Grid.ofRows
private theorem box19941_22_gram224_right_eq : splitChild? row19941Orientation.signs box19941_22_gram224_run0 0 0 3 11 (-97447738038423) true = box19941_22_gram224_right := by decide +kernel

private theorem box19941_22_gram225_run : box19941_22_gram224_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram224_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram224_left

private def box19941_22_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram224_left 0 0 4 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram225_left : Option (Grid 12) := box19941_22_gram225_leftRows.map Grid.ofRows
private theorem box19941_22_gram225_left_eq : splitChild? row19941Orientation.signs box19941_22_gram224_left 0 0 4 11 (82539853424829) false = box19941_22_gram225_left := by decide +kernel

private def box19941_22_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram224_left 0 0 4 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram225_right : Option (Grid 12) := box19941_22_gram225_rightRows.map Grid.ofRows
private theorem box19941_22_gram225_right_eq : splitChild? row19941Orientation.signs box19941_22_gram224_left 0 0 4 11 (82539853424829) true = box19941_22_gram225_right := by decide +kernel

private theorem box19941_22_gram226_run : box19941_22_gram225_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram225_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram225_left

private def box19941_22_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram225_left 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram226_left : Option (Grid 12) := box19941_22_gram226_leftRows.map Grid.ofRows
private theorem box19941_22_gram226_left_eq : splitChild? row19941Orientation.signs box19941_22_gram225_left 0 0 1 11 (36904747009044) false = box19941_22_gram226_left := by decide +kernel

private def box19941_22_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram225_left 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram226_right : Option (Grid 12) := box19941_22_gram226_rightRows.map Grid.ofRows
private theorem box19941_22_gram226_right_eq : splitChild? row19941Orientation.signs box19941_22_gram225_left 0 0 1 11 (36904747009044) true = box19941_22_gram226_right := by decide +kernel

private def box19941_22_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram226_left.bind (run row19941Orientation.signs 15 0x52b3b25353623210215353626532321021b06320b052605250b1b031b210))).map Grid.toRows)
private def box19941_22_gram227_run0 : Option (Grid 12) := box19941_22_gram227_run0Rows.map Grid.ofRows
private theorem box19941_22_gram227_run0_eq : (box19941_22_gram226_left.bind (run row19941Orientation.signs 15 0x52b3b25353623210215353626532321021b06320b052605250b1b031b210)) = box19941_22_gram227_run0 := by decide +kernel

private theorem box19941_22_gram227_run : box19941_22_gram226_left.bind (run row19941Orientation.signs 15 0x52b3b25353623210215353626532321021b06320b052605250b1b031b210) = box19941_22_gram227_run0 :=
  box19941_22_gram227_run0_eq

def box19941_22_gram227 : Tree 12 := .close 15 0x52b3b25353623210215353626532321021b06320b052605250b1b031b210
private theorem box19941_22_gram227_checked : box19941_22_gram227.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram226_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram227_run (by decide +kernel)

private def box19941_22_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram226_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_22_gram228_run0 : Option (Grid 12) := box19941_22_gram228_run0Rows.map Grid.ofRows
private theorem box19941_22_gram228_run0_eq : (box19941_22_gram226_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_22_gram228_run0 := by decide +kernel

private theorem box19941_22_gram228_run : box19941_22_gram226_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_22_gram228_run0 :=
  box19941_22_gram228_run0_eq

def box19941_22_gram228 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_22_gram228_checked : box19941_22_gram228.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram226_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram228_run (by decide +kernel)

def box19941_22_gram226 : Tree 12 := .split 0 0x0 1 11 (36904747009044) box19941_22_gram227 box19941_22_gram228
private theorem box19941_22_gram226_checked : box19941_22_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram225_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram226_run box19941_22_gram226_left_eq box19941_22_gram226_right_eq box19941_22_gram227_checked box19941_22_gram228_checked

private theorem box19941_22_gram229_run : box19941_22_gram225_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram225_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram225_right

private def box19941_22_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram225_right 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram229_left : Option (Grid 12) := box19941_22_gram229_leftRows.map Grid.ofRows
private theorem box19941_22_gram229_left_eq : splitChild? row19941Orientation.signs box19941_22_gram225_right 0 0 1 11 (36904747009044) false = box19941_22_gram229_left := by decide +kernel

private def box19941_22_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram225_right 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram229_right : Option (Grid 12) := box19941_22_gram229_rightRows.map Grid.ofRows
private theorem box19941_22_gram229_right_eq : splitChild? row19941Orientation.signs box19941_22_gram225_right 0 0 1 11 (36904747009044) true = box19941_22_gram229_right := by decide +kernel

private def box19941_22_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram229_left.bind (run row19941Orientation.signs 13 0x52b3b253536232102153536265326320321021b0b052b031b210))).map Grid.toRows)
private def box19941_22_gram230_run0 : Option (Grid 12) := box19941_22_gram230_run0Rows.map Grid.ofRows
private theorem box19941_22_gram230_run0_eq : (box19941_22_gram229_left.bind (run row19941Orientation.signs 13 0x52b3b253536232102153536265326320321021b0b052b031b210)) = box19941_22_gram230_run0 := by decide +kernel

private theorem box19941_22_gram230_run : box19941_22_gram229_left.bind (run row19941Orientation.signs 13 0x52b3b253536232102153536265326320321021b0b052b031b210) = box19941_22_gram230_run0 :=
  box19941_22_gram230_run0_eq

def box19941_22_gram230 : Tree 12 := .close 13 0x52b3b253536232102153536265326320321021b0b052b031b210
private theorem box19941_22_gram230_checked : box19941_22_gram230.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram229_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram230_run (by decide +kernel)

private def box19941_22_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram229_right.bind (run row19941Orientation.signs 2 0x10b3b051))).map Grid.toRows)
private def box19941_22_gram231_run0 : Option (Grid 12) := box19941_22_gram231_run0Rows.map Grid.ofRows
private theorem box19941_22_gram231_run0_eq : (box19941_22_gram229_right.bind (run row19941Orientation.signs 2 0x10b3b051)) = box19941_22_gram231_run0 := by decide +kernel

private theorem box19941_22_gram231_run : box19941_22_gram229_right.bind (run row19941Orientation.signs 2 0x10b3b051) = box19941_22_gram231_run0 :=
  box19941_22_gram231_run0_eq

def box19941_22_gram231 : Tree 12 := .close 2 0x10b3b051
private theorem box19941_22_gram231_checked : box19941_22_gram231.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram229_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram231_run (by decide +kernel)

def box19941_22_gram229 : Tree 12 := .split 0 0x0 1 11 (36904747009044) box19941_22_gram230 box19941_22_gram231
private theorem box19941_22_gram229_checked : box19941_22_gram229.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram225_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram229_run box19941_22_gram229_left_eq box19941_22_gram229_right_eq box19941_22_gram230_checked box19941_22_gram231_checked

def box19941_22_gram225 : Tree 12 := .split 0 0x0 4 11 (82539853424829) box19941_22_gram226 box19941_22_gram229
private theorem box19941_22_gram225_checked : box19941_22_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram224_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram225_run box19941_22_gram225_left_eq box19941_22_gram225_right_eq box19941_22_gram226_checked box19941_22_gram229_checked

private def box19941_22_gram232_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram224_right.bind (run row19941Orientation.signs 3 0x10b3b052b231))).map Grid.toRows)
private def box19941_22_gram232_run0 : Option (Grid 12) := box19941_22_gram232_run0Rows.map Grid.ofRows
private theorem box19941_22_gram232_run0_eq : (box19941_22_gram224_right.bind (run row19941Orientation.signs 3 0x10b3b052b231)) = box19941_22_gram232_run0 := by decide +kernel

private theorem box19941_22_gram232_run : box19941_22_gram224_right.bind (run row19941Orientation.signs 3 0x10b3b052b231) = box19941_22_gram232_run0 :=
  box19941_22_gram232_run0_eq

def box19941_22_gram232 : Tree 12 := .close 3 0x10b3b052b231
private theorem box19941_22_gram232_checked : box19941_22_gram232.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram224_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram232_run (by decide +kernel)

def box19941_22_gram224 : Tree 12 := .split 3 0xb031b051b231 3 11 (-97447738038423) box19941_22_gram225 box19941_22_gram232
private theorem box19941_22_gram224_checked : box19941_22_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram223_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram224_run box19941_22_gram224_left_eq box19941_22_gram224_right_eq box19941_22_gram225_checked box19941_22_gram232_checked

private def box19941_22_gram233_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram223_right.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_22_gram233_run0 : Option (Grid 12) := box19941_22_gram233_run0Rows.map Grid.ofRows
private theorem box19941_22_gram233_run0_eq : (box19941_22_gram223_right.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_22_gram233_run0 := by decide +kernel

private theorem box19941_22_gram233_run : box19941_22_gram223_right.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_22_gram233_run0 :=
  box19941_22_gram233_run0_eq

private def box19941_22_gram233_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram233_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram233_left : Option (Grid 12) := box19941_22_gram233_leftRows.map Grid.ofRows
private theorem box19941_22_gram233_left_eq : splitChild? row19941Orientation.signs box19941_22_gram233_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram233_left := by decide +kernel

private def box19941_22_gram233_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram233_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram233_right : Option (Grid 12) := box19941_22_gram233_rightRows.map Grid.ofRows
private theorem box19941_22_gram233_right_eq : splitChild? row19941Orientation.signs box19941_22_gram233_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram233_right := by decide +kernel

private theorem box19941_22_gram234_run : box19941_22_gram233_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram233_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram233_left

private def box19941_22_gram234_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram233_left 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram234_left : Option (Grid 12) := box19941_22_gram234_leftRows.map Grid.ofRows
private theorem box19941_22_gram234_left_eq : splitChild? row19941Orientation.signs box19941_22_gram233_left 0 0 1 11 (59722300216936) false = box19941_22_gram234_left := by decide +kernel

private def box19941_22_gram234_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram233_left 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram234_right : Option (Grid 12) := box19941_22_gram234_rightRows.map Grid.ofRows
private theorem box19941_22_gram234_right_eq : splitChild? row19941Orientation.signs box19941_22_gram233_left 0 0 1 11 (59722300216936) true = box19941_22_gram234_right := by decide +kernel

private def box19941_22_gram235_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram234_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1))).map Grid.toRows)
private def box19941_22_gram235_run0 : Option (Grid 12) := box19941_22_gram235_run0Rows.map Grid.ofRows
private theorem box19941_22_gram235_run0_eq : (box19941_22_gram234_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1)) = box19941_22_gram235_run0 := by decide +kernel

private theorem box19941_22_gram235_run : box19941_22_gram234_left.bind (run row19941Orientation.signs 6 0xb43143ba43b554b1a3b153b1) = box19941_22_gram235_run0 :=
  box19941_22_gram235_run0_eq

def box19941_22_gram235 : Tree 12 := .close 6 0xb43143ba43b554b1a3b153b1
private theorem box19941_22_gram235_checked : box19941_22_gram235.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram234_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram235_run (by decide +kernel)

private def box19941_22_gram236_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram234_right.bind (run row19941Orientation.signs 3 0x74bab051b731))).map Grid.toRows)
private def box19941_22_gram236_run0 : Option (Grid 12) := box19941_22_gram236_run0Rows.map Grid.ofRows
private theorem box19941_22_gram236_run0_eq : (box19941_22_gram234_right.bind (run row19941Orientation.signs 3 0x74bab051b731)) = box19941_22_gram236_run0 := by decide +kernel

private theorem box19941_22_gram236_run : box19941_22_gram234_right.bind (run row19941Orientation.signs 3 0x74bab051b731) = box19941_22_gram236_run0 :=
  box19941_22_gram236_run0_eq

private def box19941_22_gram236_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram236_run0 0 0 4 11 (82539853424829) false).map Grid.toRows)
private def box19941_22_gram236_left : Option (Grid 12) := box19941_22_gram236_leftRows.map Grid.ofRows
private theorem box19941_22_gram236_left_eq : splitChild? row19941Orientation.signs box19941_22_gram236_run0 0 0 4 11 (82539853424829) false = box19941_22_gram236_left := by decide +kernel

private def box19941_22_gram236_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram236_run0 0 0 4 11 (82539853424829) true).map Grid.toRows)
private def box19941_22_gram236_right : Option (Grid 12) := box19941_22_gram236_rightRows.map Grid.ofRows
private theorem box19941_22_gram236_right_eq : splitChild? row19941Orientation.signs box19941_22_gram236_run0 0 0 4 11 (82539853424829) true = box19941_22_gram236_right := by decide +kernel

private def box19941_22_gram237_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram236_left.bind (run row19941Orientation.signs 6 0x54b343b143baa3b1a1b454b1))).map Grid.toRows)
private def box19941_22_gram237_run0 : Option (Grid 12) := box19941_22_gram237_run0Rows.map Grid.ofRows
private theorem box19941_22_gram237_run0_eq : (box19941_22_gram236_left.bind (run row19941Orientation.signs 6 0x54b343b143baa3b1a1b454b1)) = box19941_22_gram237_run0 := by decide +kernel

private theorem box19941_22_gram237_run : box19941_22_gram236_left.bind (run row19941Orientation.signs 6 0x54b343b143baa3b1a1b454b1) = box19941_22_gram237_run0 :=
  box19941_22_gram237_run0_eq

def box19941_22_gram237 : Tree 12 := .close 6 0x54b343b143baa3b1a1b454b1
private theorem box19941_22_gram237_checked : box19941_22_gram237.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram236_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram237_run (by decide +kernel)

private def box19941_22_gram238_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram236_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a171baa1b4b7a474b1))).map Grid.toRows)
private def box19941_22_gram238_run0 : Option (Grid 12) := box19941_22_gram238_run0Rows.map Grid.ofRows
private theorem box19941_22_gram238_run0_eq : (box19941_22_gram236_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a171baa1b4b7a474b1)) = box19941_22_gram238_run0 := by decide +kernel

private theorem box19941_22_gram238_run : box19941_22_gram236_right.bind (run row19941Orientation.signs 7 0xb07370b1b7a171baa1b4b7a474b1) = box19941_22_gram238_run0 :=
  box19941_22_gram238_run0_eq

def box19941_22_gram238 : Tree 12 := .close 7 0xb07370b1b7a171baa1b4b7a474b1
private theorem box19941_22_gram238_checked : box19941_22_gram238.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram236_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram238_run (by decide +kernel)

def box19941_22_gram236 : Tree 12 := .split 3 0x74bab051b731 4 11 (82539853424829) box19941_22_gram237 box19941_22_gram238
private theorem box19941_22_gram236_checked : box19941_22_gram236.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram234_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram236_run box19941_22_gram236_left_eq box19941_22_gram236_right_eq box19941_22_gram237_checked box19941_22_gram238_checked

def box19941_22_gram234 : Tree 12 := .split 0 0x0 1 11 (59722300216936) box19941_22_gram235 box19941_22_gram236
private theorem box19941_22_gram234_checked : box19941_22_gram234.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram233_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram234_run box19941_22_gram234_left_eq box19941_22_gram234_right_eq box19941_22_gram235_checked box19941_22_gram236_checked

private def box19941_22_gram239_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram233_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_22_gram239_run0 : Option (Grid 12) := box19941_22_gram239_run0Rows.map Grid.ofRows
private theorem box19941_22_gram239_run0_eq : (box19941_22_gram233_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_22_gram239_run0 := by decide +kernel

private theorem box19941_22_gram239_run : box19941_22_gram233_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_22_gram239_run0 :=
  box19941_22_gram239_run0_eq

def box19941_22_gram239 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_22_gram239_checked : box19941_22_gram239.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram233_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram239_run (by decide +kernel)

def box19941_22_gram233 : Tree 12 := .split 2 0xa1b4b051 3 11 (-93948630028777) box19941_22_gram234 box19941_22_gram239
private theorem box19941_22_gram233_checked : box19941_22_gram233.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram223_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram233_run box19941_22_gram233_left_eq box19941_22_gram233_right_eq box19941_22_gram234_checked box19941_22_gram239_checked

def box19941_22_gram223 : Tree 12 := .split 0 0x0 1 11 (48313523612990) box19941_22_gram224 box19941_22_gram233
private theorem box19941_22_gram223_checked : box19941_22_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram222_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram223_run box19941_22_gram223_left_eq box19941_22_gram223_right_eq box19941_22_gram224_checked box19941_22_gram233_checked

private theorem box19941_22_gram240_run : box19941_22_gram222_right.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram222_right :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram222_right

private def box19941_22_gram240_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram222_right 0 0 1 11 (48313523612990) false).map Grid.toRows)
private def box19941_22_gram240_left : Option (Grid 12) := box19941_22_gram240_leftRows.map Grid.ofRows
private theorem box19941_22_gram240_left_eq : splitChild? row19941Orientation.signs box19941_22_gram222_right 0 0 1 11 (48313523612990) false = box19941_22_gram240_left := by decide +kernel

private def box19941_22_gram240_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram222_right 0 0 1 11 (48313523612990) true).map Grid.toRows)
private def box19941_22_gram240_right : Option (Grid 12) := box19941_22_gram240_rightRows.map Grid.ofRows
private theorem box19941_22_gram240_right_eq : splitChild? row19941Orientation.signs box19941_22_gram222_right 0 0 1 11 (48313523612990) true = box19941_22_gram240_right := by decide +kernel

private def box19941_22_gram241_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram240_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b454b1b231))).map Grid.toRows)
private def box19941_22_gram241_run0 : Option (Grid 12) := box19941_22_gram241_run0Rows.map Grid.ofRows
private theorem box19941_22_gram241_run0_eq : (box19941_22_gram240_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b454b1b231)) = box19941_22_gram241_run0 := by decide +kernel

private theorem box19941_22_gram241_run : box19941_22_gram240_left.bind (run row19941Orientation.signs 6 0x43b774b1b7a1a1b454b1b231) = box19941_22_gram241_run0 :=
  box19941_22_gram241_run0_eq

private def box19941_22_gram241_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram241_run0 0 0 3 11 (-97447738038423) false).map Grid.toRows)
private def box19941_22_gram241_left : Option (Grid 12) := box19941_22_gram241_leftRows.map Grid.ofRows
private theorem box19941_22_gram241_left_eq : splitChild? row19941Orientation.signs box19941_22_gram241_run0 0 0 3 11 (-97447738038423) false = box19941_22_gram241_left := by decide +kernel

private def box19941_22_gram241_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram241_run0 0 0 3 11 (-97447738038423) true).map Grid.toRows)
private def box19941_22_gram241_right : Option (Grid 12) := box19941_22_gram241_rightRows.map Grid.ofRows
private theorem box19941_22_gram241_right_eq : splitChild? row19941Orientation.signs box19941_22_gram241_run0 0 0 3 11 (-97447738038423) true = box19941_22_gram241_right := by decide +kernel

private def box19941_22_gram242_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram241_left.bind (run row19941Orientation.signs 14 0x6320b05260525041b21040b1b07370b1b073b05270b154b3b07343b1))).map Grid.toRows)
private def box19941_22_gram242_run0 : Option (Grid 12) := box19941_22_gram242_run0Rows.map Grid.ofRows
private theorem box19941_22_gram242_run0_eq : (box19941_22_gram241_left.bind (run row19941Orientation.signs 14 0x6320b05260525041b21040b1b07370b1b073b05270b154b3b07343b1)) = box19941_22_gram242_run0 := by decide +kernel

private theorem box19941_22_gram242_run : box19941_22_gram241_left.bind (run row19941Orientation.signs 14 0x6320b05260525041b21040b1b07370b1b073b05270b154b3b07343b1) = box19941_22_gram242_run0 :=
  box19941_22_gram242_run0_eq

private def box19941_22_gram242_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram242_run0 0 0 4 11 (105357406632722) false).map Grid.toRows)
private def box19941_22_gram242_left : Option (Grid 12) := box19941_22_gram242_leftRows.map Grid.ofRows
private theorem box19941_22_gram242_left_eq : splitChild? row19941Orientation.signs box19941_22_gram242_run0 0 0 4 11 (105357406632722) false = box19941_22_gram242_left := by decide +kernel

private def box19941_22_gram242_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram242_run0 0 0 4 11 (105357406632722) true).map Grid.toRows)
private def box19941_22_gram242_right : Option (Grid 12) := box19941_22_gram242_rightRows.map Grid.ofRows
private theorem box19941_22_gram242_right_eq : splitChild? row19941Orientation.signs box19941_22_gram242_run0 0 0 4 11 (105357406632722) true = box19941_22_gram242_right := by decide +kernel

private def box19941_22_gram243_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram242_left.bind (run row19941Orientation.signs 7 0xb052b253b210b07370b1b7a1a1b4))).map Grid.toRows)
private def box19941_22_gram243_run0 : Option (Grid 12) := box19941_22_gram243_run0Rows.map Grid.ofRows
private theorem box19941_22_gram243_run0_eq : (box19941_22_gram242_left.bind (run row19941Orientation.signs 7 0xb052b253b210b07370b1b7a1a1b4)) = box19941_22_gram243_run0 := by decide +kernel

private theorem box19941_22_gram243_run : box19941_22_gram242_left.bind (run row19941Orientation.signs 7 0xb052b253b210b07370b1b7a1a1b4) = box19941_22_gram243_run0 :=
  box19941_22_gram243_run0_eq

private def box19941_22_gram243_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram243_run0 0 0 1 11 (36904747009044) false).map Grid.toRows)
private def box19941_22_gram243_left : Option (Grid 12) := box19941_22_gram243_leftRows.map Grid.ofRows
private theorem box19941_22_gram243_left_eq : splitChild? row19941Orientation.signs box19941_22_gram243_run0 0 0 1 11 (36904747009044) false = box19941_22_gram243_left := by decide +kernel

private def box19941_22_gram243_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram243_run0 0 0 1 11 (36904747009044) true).map Grid.toRows)
private def box19941_22_gram243_right : Option (Grid 12) := box19941_22_gram243_rightRows.map Grid.ofRows
private theorem box19941_22_gram243_right_eq : splitChild? row19941Orientation.signs box19941_22_gram243_run0 0 0 1 11 (36904747009044) true = box19941_22_gram243_right := by decide +kernel

private def box19941_22_gram244_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram243_left.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b03240425354b143b140b1b031))).map Grid.toRows)
private def box19941_22_gram244_run0 : Option (Grid 12) := box19941_22_gram244_run0Rows.map Grid.ofRows
private theorem box19941_22_gram244_run0_eq : (box19941_22_gram243_left.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b03240425354b143b140b1b031)) = box19941_22_gram244_run0 := by decide +kernel

private theorem box19941_22_gram244_run : box19941_22_gram243_left.bind (run row19941Orientation.signs 14 0x52b3b2535362321021535362653221b03240425354b143b140b1b031) = box19941_22_gram244_run0 :=
  box19941_22_gram244_run0_eq

def box19941_22_gram244 : Tree 12 := .close 14 0x52b3b2535362321021535362653221b03240425354b143b140b1b031
private theorem box19941_22_gram244_checked : box19941_22_gram244.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram243_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram244_run (by decide +kernel)

private def box19941_22_gram245_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram243_right.bind (run row19941Orientation.signs 2 0xb45354b1))).map Grid.toRows)
private def box19941_22_gram245_run0 : Option (Grid 12) := box19941_22_gram245_run0Rows.map Grid.ofRows
private theorem box19941_22_gram245_run0_eq : (box19941_22_gram243_right.bind (run row19941Orientation.signs 2 0xb45354b1)) = box19941_22_gram245_run0 := by decide +kernel

private theorem box19941_22_gram245_run : box19941_22_gram243_right.bind (run row19941Orientation.signs 2 0xb45354b1) = box19941_22_gram245_run0 :=
  box19941_22_gram245_run0_eq

def box19941_22_gram245 : Tree 12 := .close 2 0xb45354b1
private theorem box19941_22_gram245_checked : box19941_22_gram245.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram243_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram245_run (by decide +kernel)

def box19941_22_gram243 : Tree 12 := .split 7 0xb052b253b210b07370b1b7a1a1b4 1 11 (36904747009044) box19941_22_gram244 box19941_22_gram245
private theorem box19941_22_gram243_checked : box19941_22_gram243.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram242_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram243_run box19941_22_gram243_left_eq box19941_22_gram243_right_eq box19941_22_gram244_checked box19941_22_gram245_checked

private def box19941_22_gram246_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram242_right.bind (run row19941Orientation.signs 32 0x43b5536232102153536221b0321053b454b3b07321535362b0526532b7a121b03240b2534253b05240b1324053b454b371b3b073b253425370b140b1b7a13240b21053b454b371b3b073425370b1b7a1324043b542b5a1b454b343b140b1))).map Grid.toRows)
private def box19941_22_gram246_run0 : Option (Grid 12) := box19941_22_gram246_run0Rows.map Grid.ofRows
private theorem box19941_22_gram246_run0_eq : (box19941_22_gram242_right.bind (run row19941Orientation.signs 32 0x43b5536232102153536221b0321053b454b3b07321535362b0526532b7a121b03240b2534253b05240b1324053b454b371b3b073b253425370b140b1b7a13240b21053b454b371b3b073425370b1b7a1324043b542b5a1b454b343b140b1)) = box19941_22_gram246_run0 := by decide +kernel

private def box19941_22_gram246_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram246_run0.bind (run row19941Orientation.signs 15 0x43b5536232102153536221b0321053b454b3b07321535362b0526532b7a1))).map Grid.toRows)
private def box19941_22_gram246_run32 : Option (Grid 12) := box19941_22_gram246_run32Rows.map Grid.ofRows
private theorem box19941_22_gram246_run32_eq : (box19941_22_gram246_run0.bind (run row19941Orientation.signs 15 0x43b5536232102153536221b0321053b454b3b07321535362b0526532b7a1)) = box19941_22_gram246_run32 := by decide +kernel

private theorem box19941_22_gram246_run : box19941_22_gram242_right.bind (run row19941Orientation.signs 47 0x43b5536232102153536221b0321053b454b3b07321535362b0526532b7a121b03240b2534253b05240b1324053b454b371b3b073b253425370b140b1b7a13240b21053b454b371b3b073425370b1b7a1324043b542b5a1b454b343b140b1) = box19941_22_gram246_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0x43b5536232102153536221b0321053b454b3b07321535362b0526532b7a121b03240b2534253b05240b1324053b454b371b3b073b253425370b140b1b7a13240b21053b454b371b3b073425370b1b7a1324043b542b5a1b454b343b140b1 box19941_22_gram246_run0_eq (box19941_22_gram246_run32_eq)

def box19941_22_gram246 : Tree 12 := .close 47 0x43b5536232102153536221b0321053b454b3b07321535362b0526532b7a121b03240b2534253b05240b1324053b454b371b3b073b253425370b140b1b7a13240b21053b454b371b3b073425370b1b7a1324043b542b5a1b454b343b140b1
private theorem box19941_22_gram246_checked : box19941_22_gram246.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram242_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram246_run (by decide +kernel)

def box19941_22_gram242 : Tree 12 := .split 14 0x6320b05260525041b21040b1b07370b1b073b05270b154b3b07343b1 4 11 (105357406632722) box19941_22_gram243 box19941_22_gram246
private theorem box19941_22_gram242_checked : box19941_22_gram242.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram241_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram242_run box19941_22_gram242_left_eq box19941_22_gram242_right_eq box19941_22_gram243_checked box19941_22_gram246_checked

private def box19941_22_gram247_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram241_right.bind (run row19941Orientation.signs 4 0x10b3b052b231b031))).map Grid.toRows)
private def box19941_22_gram247_run0 : Option (Grid 12) := box19941_22_gram247_run0Rows.map Grid.ofRows
private theorem box19941_22_gram247_run0_eq : (box19941_22_gram241_right.bind (run row19941Orientation.signs 4 0x10b3b052b231b031)) = box19941_22_gram247_run0 := by decide +kernel

private theorem box19941_22_gram247_run : box19941_22_gram241_right.bind (run row19941Orientation.signs 4 0x10b3b052b231b031) = box19941_22_gram247_run0 :=
  box19941_22_gram247_run0_eq

def box19941_22_gram247 : Tree 12 := .close 4 0x10b3b052b231b031
private theorem box19941_22_gram247_checked : box19941_22_gram247.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram241_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram247_run (by decide +kernel)

def box19941_22_gram241 : Tree 12 := .split 6 0x43b774b1b7a1a1b454b1b231 3 11 (-97447738038423) box19941_22_gram242 box19941_22_gram247
private theorem box19941_22_gram241_checked : box19941_22_gram241.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram240_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram241_run box19941_22_gram241_left_eq box19941_22_gram241_right_eq box19941_22_gram242_checked box19941_22_gram247_checked

private def box19941_22_gram248_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram240_right.bind (run row19941Orientation.signs 2 0xa1b4b051))).map Grid.toRows)
private def box19941_22_gram248_run0 : Option (Grid 12) := box19941_22_gram248_run0Rows.map Grid.ofRows
private theorem box19941_22_gram248_run0_eq : (box19941_22_gram240_right.bind (run row19941Orientation.signs 2 0xa1b4b051)) = box19941_22_gram248_run0 := by decide +kernel

private theorem box19941_22_gram248_run : box19941_22_gram240_right.bind (run row19941Orientation.signs 2 0xa1b4b051) = box19941_22_gram248_run0 :=
  box19941_22_gram248_run0_eq

private def box19941_22_gram248_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram248_run0 0 0 3 11 (-93948630028777) false).map Grid.toRows)
private def box19941_22_gram248_left : Option (Grid 12) := box19941_22_gram248_leftRows.map Grid.ofRows
private theorem box19941_22_gram248_left_eq : splitChild? row19941Orientation.signs box19941_22_gram248_run0 0 0 3 11 (-93948630028777) false = box19941_22_gram248_left := by decide +kernel

private def box19941_22_gram248_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram248_run0 0 0 3 11 (-93948630028777) true).map Grid.toRows)
private def box19941_22_gram248_right : Option (Grid 12) := box19941_22_gram248_rightRows.map Grid.ofRows
private theorem box19941_22_gram248_right_eq : splitChild? row19941Orientation.signs box19941_22_gram248_run0 0 0 3 11 (-93948630028777) true = box19941_22_gram248_right := by decide +kernel

private theorem box19941_22_gram249_run : box19941_22_gram248_left.bind (run row19941Orientation.signs 0 0x0) = box19941_22_gram248_left :=
  run_from_zero row19941Orientation.signs 0 box19941_22_gram248_left

private def box19941_22_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram248_left 0 0 1 11 (59722300216936) false).map Grid.toRows)
private def box19941_22_gram249_left : Option (Grid 12) := box19941_22_gram249_leftRows.map Grid.ofRows
private theorem box19941_22_gram249_left_eq : splitChild? row19941Orientation.signs box19941_22_gram248_left 0 0 1 11 (59722300216936) false = box19941_22_gram249_left := by decide +kernel

private def box19941_22_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_22_gram248_left 0 0 1 11 (59722300216936) true).map Grid.toRows)
private def box19941_22_gram249_right : Option (Grid 12) := box19941_22_gram249_rightRows.map Grid.ofRows
private theorem box19941_22_gram249_right_eq : splitChild? row19941Orientation.signs box19941_22_gram248_left 0 0 1 11 (59722300216936) true = box19941_22_gram249_right := by decide +kernel

private def box19941_22_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram249_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051))).map Grid.toRows)
private def box19941_22_gram250_run0 : Option (Grid 12) := box19941_22_gram250_run0Rows.map Grid.ofRows
private theorem box19941_22_gram250_run0_eq : (box19941_22_gram249_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051)) = box19941_22_gram250_run0 := by decide +kernel

private theorem box19941_22_gram250_run : box19941_22_gram249_left.bind (run row19941Orientation.signs 5 0xb051b031503153b1b051) = box19941_22_gram250_run0 :=
  box19941_22_gram250_run0_eq

def box19941_22_gram250 : Tree 12 := .close 5 0xb051b031503153b1b051
private theorem box19941_22_gram250_checked : box19941_22_gram250.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram249_left = true :=
  Tree.checkToFrom_close_eq box19941_22_gram250_run (by decide +kernel)

private def box19941_22_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram249_right.bind (run row19941Orientation.signs 12 0xb7a1b74174ba71bab7a4b75474ba75a4a5b174b154b1b731))).map Grid.toRows)
private def box19941_22_gram251_run0 : Option (Grid 12) := box19941_22_gram251_run0Rows.map Grid.ofRows
private theorem box19941_22_gram251_run0_eq : (box19941_22_gram249_right.bind (run row19941Orientation.signs 12 0xb7a1b74174ba71bab7a4b75474ba75a4a5b174b154b1b731)) = box19941_22_gram251_run0 := by decide +kernel

private theorem box19941_22_gram251_run : box19941_22_gram249_right.bind (run row19941Orientation.signs 12 0xb7a1b74174ba71bab7a4b75474ba75a4a5b174b154b1b731) = box19941_22_gram251_run0 :=
  box19941_22_gram251_run0_eq

def box19941_22_gram251 : Tree 12 := .close 12 0xb7a1b74174ba71bab7a4b75474ba75a4a5b174b154b1b731
private theorem box19941_22_gram251_checked : box19941_22_gram251.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram249_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram251_run (by decide +kernel)

def box19941_22_gram249 : Tree 12 := .split 0 0x0 1 11 (59722300216936) box19941_22_gram250 box19941_22_gram251
private theorem box19941_22_gram249_checked : box19941_22_gram249.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram248_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram249_run box19941_22_gram249_left_eq box19941_22_gram249_right_eq box19941_22_gram250_checked box19941_22_gram251_checked

private def box19941_22_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031))).map Grid.toRows)
private def box19941_22_gram252_run0 : Option (Grid 12) := box19941_22_gram252_run0Rows.map Grid.ofRows
private theorem box19941_22_gram252_run0_eq : (box19941_22_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031)) = box19941_22_gram252_run0 := by decide +kernel

private theorem box19941_22_gram252_run : box19941_22_gram248_right.bind (run row19941Orientation.signs 3 0x20b1b231b031) = box19941_22_gram252_run0 :=
  box19941_22_gram252_run0_eq

def box19941_22_gram252 : Tree 12 := .close 3 0x20b1b231b031
private theorem box19941_22_gram252_checked : box19941_22_gram252.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram248_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram252_run (by decide +kernel)

def box19941_22_gram248 : Tree 12 := .split 2 0xa1b4b051 3 11 (-93948630028777) box19941_22_gram249 box19941_22_gram252
private theorem box19941_22_gram248_checked : box19941_22_gram248.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram240_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram248_run box19941_22_gram248_left_eq box19941_22_gram248_right_eq box19941_22_gram249_checked box19941_22_gram252_checked

def box19941_22_gram240 : Tree 12 := .split 0 0x0 1 11 (48313523612990) box19941_22_gram241 box19941_22_gram248
private theorem box19941_22_gram240_checked : box19941_22_gram240.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram222_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram240_run box19941_22_gram240_left_eq box19941_22_gram240_right_eq box19941_22_gram241_checked box19941_22_gram248_checked

def box19941_22_gram222 : Tree 12 := .split 0 0x0 4 11 (93948630028776) box19941_22_gram223 box19941_22_gram240
private theorem box19941_22_gram222_checked : box19941_22_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram196_right = true :=
  Tree.checkToFrom_split_eq box19941_22_gram222_run box19941_22_gram222_left_eq box19941_22_gram222_right_eq box19941_22_gram223_checked box19941_22_gram240_checked

def box19941_22_gram196 : Tree 12 := .split 0 0x0 4 11 (71131076820883) box19941_22_gram197 box19941_22_gram222
private theorem box19941_22_gram196_checked : box19941_22_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram195_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram196_run box19941_22_gram196_left_eq box19941_22_gram196_right_eq box19941_22_gram197_checked box19941_22_gram222_checked

private def box19941_22_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_22_gram195_right.bind (run row19941Orientation.signs 2 0xb253b231))).map Grid.toRows)
private def box19941_22_gram253_run0 : Option (Grid 12) := box19941_22_gram253_run0Rows.map Grid.ofRows
private theorem box19941_22_gram253_run0_eq : (box19941_22_gram195_right.bind (run row19941Orientation.signs 2 0xb253b231)) = box19941_22_gram253_run0 := by decide +kernel

private theorem box19941_22_gram253_run : box19941_22_gram195_right.bind (run row19941Orientation.signs 2 0xb253b231) = box19941_22_gram253_run0 :=
  box19941_22_gram253_run0_eq

def box19941_22_gram253 : Tree 12 := .close 2 0xb253b231
private theorem box19941_22_gram253_checked : box19941_22_gram253.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram195_right = true :=
  Tree.checkToFrom_close_eq box19941_22_gram253_run (by decide +kernel)

def box19941_22_gram195 : Tree 12 := .split 0 0x0 3 11 (-71131076820884) box19941_22_gram196 box19941_22_gram253
theorem box19941_22_gram195_checked : box19941_22_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_22_gram194_left = true :=
  Tree.checkToFrom_split_eq box19941_22_gram195_run box19941_22_gram195_left_eq box19941_22_gram195_right_eq box19941_22_gram196_checked box19941_22_gram253_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
