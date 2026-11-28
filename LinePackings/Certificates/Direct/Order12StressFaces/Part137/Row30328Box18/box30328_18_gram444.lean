module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box18.Bounds

/-! # Gram checks for row 30328 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_18_gram444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram370_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75))).map Grid.toRows)
private def box30328_18_gram444_run0 : Option (Grid 12) := box30328_18_gram444_run0Rows.map Grid.ofRows
private theorem box30328_18_gram444_run0_eq : (box30328_18_gram370_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75)) = box30328_18_gram444_run0 := by decide +kernel

private theorem box30328_18_gram444_run : box30328_18_gram370_right.bind (run row30328Orientation.signs 4 0x72a6a6b765a7ba75) = box30328_18_gram444_run0 :=
  box30328_18_gram444_run0_eq

private def box30328_18_gram444_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram444_run0 0 0 0 5 (161302494906259) false).map Grid.toRows)
private def box30328_18_gram444_left : Option (Grid 12) := box30328_18_gram444_leftRows.map Grid.ofRows
private theorem box30328_18_gram444_left_eq : splitChild? row30328Orientation.signs box30328_18_gram444_run0 0 0 0 5 (161302494906259) false = box30328_18_gram444_left := by decide +kernel

private def box30328_18_gram444_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram444_run0 0 0 0 5 (161302494906259) true).map Grid.toRows)
private def box30328_18_gram444_right : Option (Grid 12) := box30328_18_gram444_rightRows.map Grid.ofRows
private theorem box30328_18_gram444_right_eq : splitChild? row30328Orientation.signs box30328_18_gram444_run0 0 0 0 5 (161302494906259) true = box30328_18_gram444_right := by decide +kernel

private theorem box30328_18_gram445_run : box30328_18_gram444_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram444_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram444_left

private def box30328_18_gram445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram444_left 0 0 0 7 (161302494906259) false).map Grid.toRows)
private def box30328_18_gram445_left : Option (Grid 12) := box30328_18_gram445_leftRows.map Grid.ofRows
private theorem box30328_18_gram445_left_eq : splitChild? row30328Orientation.signs box30328_18_gram444_left 0 0 0 7 (161302494906259) false = box30328_18_gram445_left := by decide +kernel

private def box30328_18_gram445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram444_left 0 0 0 7 (161302494906259) true).map Grid.toRows)
private def box30328_18_gram445_right : Option (Grid 12) := box30328_18_gram445_rightRows.map Grid.ofRows
private theorem box30328_18_gram445_right_eq : splitChild? row30328Orientation.signs box30328_18_gram444_left 0 0 0 7 (161302494906259) true = box30328_18_gram445_right := by decide +kernel

private theorem box30328_18_gram446_run : box30328_18_gram445_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram445_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram445_left

private def box30328_18_gram446_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram445_left 0 0 5 7 (-82637645565363) false).map Grid.toRows)
private def box30328_18_gram446_left : Option (Grid 12) := box30328_18_gram446_leftRows.map Grid.ofRows
private theorem box30328_18_gram446_left_eq : splitChild? row30328Orientation.signs box30328_18_gram445_left 0 0 5 7 (-82637645565363) false = box30328_18_gram446_left := by decide +kernel

private def box30328_18_gram446_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram445_left 0 0 5 7 (-82637645565363) true).map Grid.toRows)
private def box30328_18_gram446_right : Option (Grid 12) := box30328_18_gram446_rightRows.map Grid.ofRows
private theorem box30328_18_gram446_right_eq : splitChild? row30328Orientation.signs box30328_18_gram445_left 0 0 5 7 (-82637645565363) true = box30328_18_gram446_right := by decide +kernel

private def box30328_18_gram447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram446_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75))).map Grid.toRows)
private def box30328_18_gram447_run0 : Option (Grid 12) := box30328_18_gram447_run0Rows.map Grid.ofRows
private theorem box30328_18_gram447_run0_eq : (box30328_18_gram446_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75)) = box30328_18_gram447_run0 := by decide +kernel

private theorem box30328_18_gram447_run : box30328_18_gram446_left.bind (run row30328Orientation.signs 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75) = box30328_18_gram447_run0 :=
  box30328_18_gram447_run0_eq

private def box30328_18_gram447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram447_run0 0 0 0 5 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram447_left : Option (Grid 12) := box30328_18_gram447_leftRows.map Grid.ofRows
private theorem box30328_18_gram447_left_eq : splitChild? row30328Orientation.signs box30328_18_gram447_run0 0 0 0 5 (138304980232201) false = box30328_18_gram447_left := by decide +kernel

private def box30328_18_gram447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram447_run0 0 0 0 5 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram447_right : Option (Grid 12) := box30328_18_gram447_rightRows.map Grid.ofRows
private theorem box30328_18_gram447_right_eq : splitChild? row30328Orientation.signs box30328_18_gram447_run0 0 0 0 5 (138304980232201) true = box30328_18_gram447_right := by decide +kernel

private def box30328_18_gram448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram447_left.bind (run row30328Orientation.signs 2 0x82b68650))).map Grid.toRows)
private def box30328_18_gram448_run0 : Option (Grid 12) := box30328_18_gram448_run0Rows.map Grid.ofRows
private theorem box30328_18_gram448_run0_eq : (box30328_18_gram447_left.bind (run row30328Orientation.signs 2 0x82b68650)) = box30328_18_gram448_run0 := by decide +kernel

private theorem box30328_18_gram448_run : box30328_18_gram447_left.bind (run row30328Orientation.signs 2 0x82b68650) = box30328_18_gram448_run0 :=
  box30328_18_gram448_run0_eq

private def box30328_18_gram448_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram448_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram448_left : Option (Grid 12) := box30328_18_gram448_leftRows.map Grid.ofRows
private theorem box30328_18_gram448_left_eq : splitChild? row30328Orientation.signs box30328_18_gram448_run0 0 0 0 7 (138304980232201) false = box30328_18_gram448_left := by decide +kernel

private def box30328_18_gram448_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram448_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram448_right : Option (Grid 12) := box30328_18_gram448_rightRows.map Grid.ofRows
private theorem box30328_18_gram448_right_eq : splitChild? row30328Orientation.signs box30328_18_gram448_run0 0 0 0 7 (138304980232201) true = box30328_18_gram448_right := by decide +kernel

private def box30328_18_gram449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram448_left.bind (run row30328Orientation.signs 15 0x763063b860b8b38787b5867585708730b052805282508230b0a7a0723270))).map Grid.toRows)
private def box30328_18_gram449_run0 : Option (Grid 12) := box30328_18_gram449_run0Rows.map Grid.ofRows
private theorem box30328_18_gram449_run0_eq : (box30328_18_gram448_left.bind (run row30328Orientation.signs 15 0x763063b860b8b38787b5867585708730b052805282508230b0a7a0723270)) = box30328_18_gram449_run0 := by decide +kernel

private theorem box30328_18_gram449_run : box30328_18_gram448_left.bind (run row30328Orientation.signs 15 0x763063b860b8b38787b5867585708730b052805282508230b0a7a0723270) = box30328_18_gram449_run0 :=
  box30328_18_gram449_run0_eq

def box30328_18_gram449 : Tree 12 := .close 15 0x763063b860b8b38787b5867585708730b052805282508230b0a7a0723270
private theorem box30328_18_gram449_checked : box30328_18_gram449.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram448_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram449_run (by decide +kernel)

private def box30328_18_gram450_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram448_right.bind (run row30328Orientation.signs 22 0x80738762728082508730762060b882b6b052805286508250b0a782b6b2a68273a0738073a672a07232707230))).map Grid.toRows)
private def box30328_18_gram450_run0 : Option (Grid 12) := box30328_18_gram450_run0Rows.map Grid.ofRows
private theorem box30328_18_gram450_run0_eq : (box30328_18_gram448_right.bind (run row30328Orientation.signs 22 0x80738762728082508730762060b882b6b052805286508250b0a782b6b2a68273a0738073a672a07232707230)) = box30328_18_gram450_run0 := by decide +kernel

private theorem box30328_18_gram450_run : box30328_18_gram448_right.bind (run row30328Orientation.signs 22 0x80738762728082508730762060b882b6b052805286508250b0a782b6b2a68273a0738073a672a07232707230) = box30328_18_gram450_run0 :=
  box30328_18_gram450_run0_eq

def box30328_18_gram450 : Tree 12 := .close 22 0x80738762728082508730762060b882b6b052805286508250b0a782b6b2a68273a0738073a672a07232707230
private theorem box30328_18_gram450_checked : box30328_18_gram450.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram448_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram450_run (by decide +kernel)

def box30328_18_gram448 : Tree 12 := .split 2 0x82b68650 0 7 (138304980232201) box30328_18_gram449 box30328_18_gram450
private theorem box30328_18_gram448_checked : box30328_18_gram448.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram447_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram448_run box30328_18_gram448_left_eq box30328_18_gram448_right_eq box30328_18_gram449_checked box30328_18_gram450_checked

private def box30328_18_gram451_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram447_right.bind (run row30328Orientation.signs 14 0x763063b8b38787308052821080528210805282b68650605281502150))).map Grid.toRows)
private def box30328_18_gram451_run0 : Option (Grid 12) := box30328_18_gram451_run0Rows.map Grid.ofRows
private theorem box30328_18_gram451_run0_eq : (box30328_18_gram447_right.bind (run row30328Orientation.signs 14 0x763063b8b38787308052821080528210805282b68650605281502150)) = box30328_18_gram451_run0 := by decide +kernel

private theorem box30328_18_gram451_run : box30328_18_gram447_right.bind (run row30328Orientation.signs 14 0x763063b8b38787308052821080528210805282b68650605281502150) = box30328_18_gram451_run0 :=
  box30328_18_gram451_run0_eq

def box30328_18_gram451 : Tree 12 := .close 14 0x763063b8b38787308052821080528210805282b68650605281502150
private theorem box30328_18_gram451_checked : box30328_18_gram451.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram447_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram451_run (by decide +kernel)

def box30328_18_gram447 : Tree 12 := .split 11 0x82303270b2a672a680736052a6b765b7b3a787b5ba75 0 5 (138304980232201) box30328_18_gram448 box30328_18_gram451
private theorem box30328_18_gram447_checked : box30328_18_gram447.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram446_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram447_run box30328_18_gram447_left_eq box30328_18_gram447_right_eq box30328_18_gram448_checked box30328_18_gram451_checked

private def box30328_18_gram452_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram446_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_18_gram452_run0 : Option (Grid 12) := box30328_18_gram452_run0Rows.map Grid.ofRows
private theorem box30328_18_gram452_run0_eq : (box30328_18_gram446_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_18_gram452_run0 := by decide +kernel

private theorem box30328_18_gram452_run : box30328_18_gram446_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_18_gram452_run0 :=
  box30328_18_gram452_run0_eq

def box30328_18_gram452 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_18_gram452_checked : box30328_18_gram452.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram446_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram452_run (by decide +kernel)

def box30328_18_gram446 : Tree 12 := .split 0 0x0 5 7 (-82637645565363) box30328_18_gram447 box30328_18_gram452
private theorem box30328_18_gram446_checked : box30328_18_gram446.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram445_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram446_run box30328_18_gram446_left_eq box30328_18_gram446_right_eq box30328_18_gram447_checked box30328_18_gram452_checked

private def box30328_18_gram453_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram445_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_18_gram453_run0 : Option (Grid 12) := box30328_18_gram453_run0Rows.map Grid.ofRows
private theorem box30328_18_gram453_run0_eq : (box30328_18_gram445_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230)) = box30328_18_gram453_run0 := by decide +kernel

private theorem box30328_18_gram453_run : box30328_18_gram445_right.bind (run row30328Orientation.signs 9 0xa27332707230a32032a7a073a37232707230) = box30328_18_gram453_run0 :=
  box30328_18_gram453_run0_eq

def box30328_18_gram453 : Tree 12 := .close 9 0xa27332707230a32032a7a073a37232707230
private theorem box30328_18_gram453_checked : box30328_18_gram453.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram445_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram453_run (by decide +kernel)

def box30328_18_gram445 : Tree 12 := .split 0 0x0 0 7 (161302494906259) box30328_18_gram446 box30328_18_gram453
private theorem box30328_18_gram445_checked : box30328_18_gram445.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram444_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram445_run box30328_18_gram445_left_eq box30328_18_gram445_right_eq box30328_18_gram446_checked box30328_18_gram453_checked

private def box30328_18_gram454_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram444_right.bind (run row30328Orientation.signs 1 0xa052))).map Grid.toRows)
private def box30328_18_gram454_run0 : Option (Grid 12) := box30328_18_gram454_run0Rows.map Grid.ofRows
private theorem box30328_18_gram454_run0_eq : (box30328_18_gram444_right.bind (run row30328Orientation.signs 1 0xa052)) = box30328_18_gram454_run0 := by decide +kernel

private theorem box30328_18_gram454_run : box30328_18_gram444_right.bind (run row30328Orientation.signs 1 0xa052) = box30328_18_gram454_run0 :=
  box30328_18_gram454_run0_eq

private def box30328_18_gram454_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram454_run0 0 0 0 7 (161302494906259) false).map Grid.toRows)
private def box30328_18_gram454_left : Option (Grid 12) := box30328_18_gram454_leftRows.map Grid.ofRows
private theorem box30328_18_gram454_left_eq : splitChild? row30328Orientation.signs box30328_18_gram454_run0 0 0 0 7 (161302494906259) false = box30328_18_gram454_left := by decide +kernel

private def box30328_18_gram454_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram454_run0 0 0 0 7 (161302494906259) true).map Grid.toRows)
private def box30328_18_gram454_right : Option (Grid 12) := box30328_18_gram454_rightRows.map Grid.ofRows
private theorem box30328_18_gram454_right_eq : splitChild? row30328Orientation.signs box30328_18_gram454_run0 0 0 0 7 (161302494906259) true = box30328_18_gram454_right := by decide +kernel

private theorem box30328_18_gram455_run : box30328_18_gram454_left.bind (run row30328Orientation.signs 0 0x0) = box30328_18_gram454_left :=
  run_from_zero row30328Orientation.signs 0 box30328_18_gram454_left

private def box30328_18_gram455_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram454_left 0 0 5 7 (-82637645565363) false).map Grid.toRows)
private def box30328_18_gram455_left : Option (Grid 12) := box30328_18_gram455_leftRows.map Grid.ofRows
private theorem box30328_18_gram455_left_eq : splitChild? row30328Orientation.signs box30328_18_gram454_left 0 0 5 7 (-82637645565363) false = box30328_18_gram455_left := by decide +kernel

private def box30328_18_gram455_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram454_left 0 0 5 7 (-82637645565363) true).map Grid.toRows)
private def box30328_18_gram455_right : Option (Grid 12) := box30328_18_gram455_rightRows.map Grid.ofRows
private theorem box30328_18_gram455_right_eq : splitChild? row30328Orientation.signs box30328_18_gram454_left 0 0 5 7 (-82637645565363) true = box30328_18_gram455_right := by decide +kernel

private def box30328_18_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram455_left.bind (run row30328Orientation.signs 6 0x8675807365b7b3a787b5ba75))).map Grid.toRows)
private def box30328_18_gram456_run0 : Option (Grid 12) := box30328_18_gram456_run0Rows.map Grid.ofRows
private theorem box30328_18_gram456_run0_eq : (box30328_18_gram455_left.bind (run row30328Orientation.signs 6 0x8675807365b7b3a787b5ba75)) = box30328_18_gram456_run0 := by decide +kernel

private theorem box30328_18_gram456_run : box30328_18_gram455_left.bind (run row30328Orientation.signs 6 0x8675807365b7b3a787b5ba75) = box30328_18_gram456_run0 :=
  box30328_18_gram456_run0_eq

private def box30328_18_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram456_run0 0 0 0 5 (184300009580316) false).map Grid.toRows)
private def box30328_18_gram456_left : Option (Grid 12) := box30328_18_gram456_leftRows.map Grid.ofRows
private theorem box30328_18_gram456_left_eq : splitChild? row30328Orientation.signs box30328_18_gram456_run0 0 0 0 5 (184300009580316) false = box30328_18_gram456_left := by decide +kernel

private def box30328_18_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram456_run0 0 0 0 5 (184300009580316) true).map Grid.toRows)
private def box30328_18_gram456_right : Option (Grid 12) := box30328_18_gram456_rightRows.map Grid.ofRows
private theorem box30328_18_gram456_right_eq : splitChild? row30328Orientation.signs box30328_18_gram456_run0 0 0 0 5 (184300009580316) true = box30328_18_gram456_right := by decide +kernel

private def box30328_18_gram457_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram456_left.bind (run row30328Orientation.signs 1 0x6052))).map Grid.toRows)
private def box30328_18_gram457_run0 : Option (Grid 12) := box30328_18_gram457_run0Rows.map Grid.ofRows
private theorem box30328_18_gram457_run0_eq : (box30328_18_gram456_left.bind (run row30328Orientation.signs 1 0x6052)) = box30328_18_gram457_run0 := by decide +kernel

private theorem box30328_18_gram457_run : box30328_18_gram456_left.bind (run row30328Orientation.signs 1 0x6052) = box30328_18_gram457_run0 :=
  box30328_18_gram457_run0_eq

private def box30328_18_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram457_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram457_left : Option (Grid 12) := box30328_18_gram457_leftRows.map Grid.ofRows
private theorem box30328_18_gram457_left_eq : splitChild? row30328Orientation.signs box30328_18_gram457_run0 0 0 0 7 (138304980232201) false = box30328_18_gram457_left := by decide +kernel

private def box30328_18_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram457_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram457_right : Option (Grid 12) := box30328_18_gram457_rightRows.map Grid.ofRows
private theorem box30328_18_gram457_right_eq : splitChild? row30328Orientation.signs box30328_18_gram457_run0 0 0 0 7 (138304980232201) true = box30328_18_gram457_right := by decide +kernel

private def box30328_18_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram457_left.bind (run row30328Orientation.signs 10 0x763063b8b376607363b8b3766370637286703270))).map Grid.toRows)
private def box30328_18_gram458_run0 : Option (Grid 12) := box30328_18_gram458_run0Rows.map Grid.ofRows
private theorem box30328_18_gram458_run0_eq : (box30328_18_gram457_left.bind (run row30328Orientation.signs 10 0x763063b8b376607363b8b3766370637286703270)) = box30328_18_gram458_run0 := by decide +kernel

private theorem box30328_18_gram458_run : box30328_18_gram457_left.bind (run row30328Orientation.signs 10 0x763063b8b376607363b8b3766370637286703270) = box30328_18_gram458_run0 :=
  box30328_18_gram458_run0_eq

def box30328_18_gram458 : Tree 12 := .close 10 0x763063b8b376607363b8b3766370637286703270
private theorem box30328_18_gram458_checked : box30328_18_gram458.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram457_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram458_run (by decide +kernel)

private def box30328_18_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram457_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b3768652805263708250823082b6b2a68073a672637232707230))).map Grid.toRows)
private def box30328_18_gram459_run0 : Option (Grid 12) := box30328_18_gram459_run0Rows.map Grid.ofRows
private theorem box30328_18_gram459_run0_eq : (box30328_18_gram457_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b3768652805263708250823082b6b2a68073a672637232707230)) = box30328_18_gram459_run0 := by decide +kernel

private theorem box30328_18_gram459_run : box30328_18_gram457_right.bind (run row30328Orientation.signs 17 0x87608730763063b8b3768652805263708250823082b6b2a68073a672637232707230) = box30328_18_gram459_run0 :=
  box30328_18_gram459_run0_eq

def box30328_18_gram459 : Tree 12 := .close 17 0x87608730763063b8b3768652805263708250823082b6b2a68073a672637232707230
private theorem box30328_18_gram459_checked : box30328_18_gram459.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram457_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram459_run (by decide +kernel)

def box30328_18_gram457 : Tree 12 := .split 1 0x6052 0 7 (138304980232201) box30328_18_gram458 box30328_18_gram459
private theorem box30328_18_gram457_checked : box30328_18_gram457.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram456_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram457_run box30328_18_gram457_left_eq box30328_18_gram457_right_eq box30328_18_gram458_checked box30328_18_gram459_checked

private def box30328_18_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram456_right.bind (run row30328Orientation.signs 2 0xa0526052))).map Grid.toRows)
private def box30328_18_gram460_run0 : Option (Grid 12) := box30328_18_gram460_run0Rows.map Grid.ofRows
private theorem box30328_18_gram460_run0_eq : (box30328_18_gram456_right.bind (run row30328Orientation.signs 2 0xa0526052)) = box30328_18_gram460_run0 := by decide +kernel

private theorem box30328_18_gram460_run : box30328_18_gram456_right.bind (run row30328Orientation.signs 2 0xa0526052) = box30328_18_gram460_run0 :=
  box30328_18_gram460_run0_eq

private def box30328_18_gram460_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram460_run0 0 0 0 7 (138304980232201) false).map Grid.toRows)
private def box30328_18_gram460_left : Option (Grid 12) := box30328_18_gram460_leftRows.map Grid.ofRows
private theorem box30328_18_gram460_left_eq : splitChild? row30328Orientation.signs box30328_18_gram460_run0 0 0 0 7 (138304980232201) false = box30328_18_gram460_left := by decide +kernel

private def box30328_18_gram460_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_18_gram460_run0 0 0 0 7 (138304980232201) true).map Grid.toRows)
private def box30328_18_gram460_right : Option (Grid 12) := box30328_18_gram460_rightRows.map Grid.ofRows
private theorem box30328_18_gram460_right_eq : splitChild? row30328Orientation.signs box30328_18_gram460_run0 0 0 0 7 (138304980232201) true = box30328_18_gram460_right := by decide +kernel

private def box30328_18_gram461_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram460_left.bind (run row30328Orientation.signs 15 0x60526520607363b8b3768670637063b8b3766372605265a072a032a0a370))).map Grid.toRows)
private def box30328_18_gram461_run0 : Option (Grid 12) := box30328_18_gram461_run0Rows.map Grid.ofRows
private theorem box30328_18_gram461_run0_eq : (box30328_18_gram460_left.bind (run row30328Orientation.signs 15 0x60526520607363b8b3768670637063b8b3766372605265a072a032a0a370)) = box30328_18_gram461_run0 := by decide +kernel

private theorem box30328_18_gram461_run : box30328_18_gram460_left.bind (run row30328Orientation.signs 15 0x60526520607363b8b3768670637063b8b3766372605265a072a032a0a370) = box30328_18_gram461_run0 :=
  box30328_18_gram461_run0_eq

def box30328_18_gram461 : Tree 12 := .close 15 0x60526520607363b8b3768670637063b8b3766372605265a072a032a0a370
private theorem box30328_18_gram461_checked : box30328_18_gram461.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram460_left = true :=
  Tree.checkToFrom_close_eq box30328_18_gram461_run (by decide +kernel)

private def box30328_18_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram460_right.bind (run row30328Orientation.signs 28 0x80b6b076b0a560858675807387628652605265a082a072a0ba60a860a8508230a8b782b6b2a6b076b0a5a0738073a672605265a032707230))).map Grid.toRows)
private def box30328_18_gram462_run0 : Option (Grid 12) := box30328_18_gram462_run0Rows.map Grid.ofRows
private theorem box30328_18_gram462_run0_eq : (box30328_18_gram460_right.bind (run row30328Orientation.signs 28 0x80b6b076b0a560858675807387628652605265a082a072a0ba60a860a8508230a8b782b6b2a6b076b0a5a0738073a672605265a032707230)) = box30328_18_gram462_run0 := by decide +kernel

private theorem box30328_18_gram462_run : box30328_18_gram460_right.bind (run row30328Orientation.signs 28 0x80b6b076b0a560858675807387628652605265a082a072a0ba60a860a8508230a8b782b6b2a6b076b0a5a0738073a672605265a032707230) = box30328_18_gram462_run0 :=
  box30328_18_gram462_run0_eq

def box30328_18_gram462 : Tree 12 := .close 28 0x80b6b076b0a560858675807387628652605265a082a072a0ba60a860a8508230a8b782b6b2a6b076b0a5a0738073a672605265a032707230
private theorem box30328_18_gram462_checked : box30328_18_gram462.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram460_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram462_run (by decide +kernel)

def box30328_18_gram460 : Tree 12 := .split 2 0xa0526052 0 7 (138304980232201) box30328_18_gram461 box30328_18_gram462
private theorem box30328_18_gram460_checked : box30328_18_gram460.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram456_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram460_run box30328_18_gram460_left_eq box30328_18_gram460_right_eq box30328_18_gram461_checked box30328_18_gram462_checked

def box30328_18_gram456 : Tree 12 := .split 6 0x8675807365b7b3a787b5ba75 0 5 (184300009580316) box30328_18_gram457 box30328_18_gram460
private theorem box30328_18_gram456_checked : box30328_18_gram456.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram455_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram456_run box30328_18_gram456_left_eq box30328_18_gram456_right_eq box30328_18_gram457_checked box30328_18_gram460_checked

private def box30328_18_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram455_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_18_gram463_run0 : Option (Grid 12) := box30328_18_gram463_run0Rows.map Grid.ofRows
private theorem box30328_18_gram463_run0_eq : (box30328_18_gram455_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_18_gram463_run0 := by decide +kernel

private theorem box30328_18_gram463_run : box30328_18_gram455_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_18_gram463_run0 :=
  box30328_18_gram463_run0_eq

def box30328_18_gram463 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_18_gram463_checked : box30328_18_gram463.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram455_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram463_run (by decide +kernel)

def box30328_18_gram455 : Tree 12 := .split 0 0x0 5 7 (-82637645565363) box30328_18_gram456 box30328_18_gram463
private theorem box30328_18_gram455_checked : box30328_18_gram455.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram454_left = true :=
  Tree.checkToFrom_split_eq box30328_18_gram455_run box30328_18_gram455_left_eq box30328_18_gram455_right_eq box30328_18_gram456_checked box30328_18_gram463_checked

private def box30328_18_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_18_gram454_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230))).map Grid.toRows)
private def box30328_18_gram464_run0 : Option (Grid 12) := box30328_18_gram464_run0Rows.map Grid.ofRows
private theorem box30328_18_gram464_run0_eq : (box30328_18_gram454_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230)) = box30328_18_gram464_run0 := by decide +kernel

private theorem box30328_18_gram464_run : box30328_18_gram454_right.bind (run row30328Orientation.signs 7 0xa073a32032a7a073a37232707230) = box30328_18_gram464_run0 :=
  box30328_18_gram464_run0_eq

def box30328_18_gram464 : Tree 12 := .close 7 0xa073a32032a7a073a37232707230
private theorem box30328_18_gram464_checked : box30328_18_gram464.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram454_right = true :=
  Tree.checkToFrom_close_eq box30328_18_gram464_run (by decide +kernel)

def box30328_18_gram454 : Tree 12 := .split 1 0xa052 0 7 (161302494906259) box30328_18_gram455 box30328_18_gram464
private theorem box30328_18_gram454_checked : box30328_18_gram454.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram444_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram454_run box30328_18_gram454_left_eq box30328_18_gram454_right_eq box30328_18_gram455_checked box30328_18_gram464_checked

def box30328_18_gram444 : Tree 12 := .split 4 0x72a6a6b765a7ba75 0 5 (161302494906259) box30328_18_gram445 box30328_18_gram454
theorem box30328_18_gram444_checked : box30328_18_gram444.checkToFrom row30328Orientation.signs (fun _ => false) box30328_18_gram370_right = true :=
  Tree.checkToFrom_split_eq box30328_18_gram444_run box30328_18_gram444_left_eq box30328_18_gram444_right_eq box30328_18_gram445_checked box30328_18_gram454_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
