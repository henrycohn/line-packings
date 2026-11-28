module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box12.Bounds

/-! # Gram checks for row 30328 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30328_12_gram193_run : box30328_12_gram177_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram177_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram177_right

private def box30328_12_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram177_right 0 0 0 5 (182923577977626) false).map Grid.toRows)
private def box30328_12_gram193_left : Option (Grid 12) := box30328_12_gram193_leftRows.map Grid.ofRows
private theorem box30328_12_gram193_left_eq : splitChild? row30328Orientation.signs box30328_12_gram177_right 0 0 0 5 (182923577977626) false = box30328_12_gram193_left := by decide +kernel

private def box30328_12_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram177_right 0 0 0 5 (182923577977626) true).map Grid.toRows)
private def box30328_12_gram193_right : Option (Grid 12) := box30328_12_gram193_rightRows.map Grid.ofRows
private theorem box30328_12_gram193_right_eq : splitChild? row30328Orientation.signs box30328_12_gram177_right 0 0 0 5 (182923577977626) true = box30328_12_gram193_right := by decide +kernel

private def box30328_12_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram193_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_12_gram194_run0 : Option (Grid 12) := box30328_12_gram194_run0Rows.map Grid.ofRows
private theorem box30328_12_gram194_run0_eq : (box30328_12_gram193_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150)) = box30328_12_gram194_run0 := by decide +kernel

private theorem box30328_12_gram194_run : box30328_12_gram193_left.bind (run row30328Orientation.signs 10 0x72a0a07272a0a051712072b571a5a152b2512150) = box30328_12_gram194_run0 :=
  box30328_12_gram194_run0_eq

private def box30328_12_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram194_run0 0 0 0 7 (43329746641927) false).map Grid.toRows)
private def box30328_12_gram194_left : Option (Grid 12) := box30328_12_gram194_leftRows.map Grid.ofRows
private theorem box30328_12_gram194_left_eq : splitChild? row30328Orientation.signs box30328_12_gram194_run0 0 0 0 7 (43329746641927) false = box30328_12_gram194_left := by decide +kernel

private def box30328_12_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram194_run0 0 0 0 7 (43329746641927) true).map Grid.toRows)
private def box30328_12_gram194_right : Option (Grid 12) := box30328_12_gram194_rightRows.map Grid.ofRows
private theorem box30328_12_gram194_right_eq : splitChild? row30328Orientation.signs box30328_12_gram194_run0 0 0 0 7 (43329746641927) true = box30328_12_gram194_right := by decide +kernel

private def box30328_12_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram194_left.bind (run row30328Orientation.signs 9 0x21707250715072b571a5a172b27171207210))).map Grid.toRows)
private def box30328_12_gram195_run0 : Option (Grid 12) := box30328_12_gram195_run0Rows.map Grid.ofRows
private theorem box30328_12_gram195_run0_eq : (box30328_12_gram194_left.bind (run row30328Orientation.signs 9 0x21707250715072b571a5a172b27171207210)) = box30328_12_gram195_run0 := by decide +kernel

private theorem box30328_12_gram195_run : box30328_12_gram194_left.bind (run row30328Orientation.signs 9 0x21707250715072b571a5a172b27171207210) = box30328_12_gram195_run0 :=
  box30328_12_gram195_run0_eq

def box30328_12_gram195 : Tree 12 := .close 9 0x21707250715072b571a5a172b27171207210
private theorem box30328_12_gram195_checked : box30328_12_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram194_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram195_run (by decide +kernel)

private theorem box30328_12_gram196_run : box30328_12_gram194_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram194_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram194_right

private def box30328_12_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram194_right 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram196_left : Option (Grid 12) := box30328_12_gram196_leftRows.map Grid.ofRows
private theorem box30328_12_gram196_left_eq : splitChild? row30328Orientation.signs box30328_12_gram194_right 0 0 5 7 (-140054615874931) false = box30328_12_gram196_left := by decide +kernel

private def box30328_12_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram194_right 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram196_right : Option (Grid 12) := box30328_12_gram196_rightRows.map Grid.ofRows
private theorem box30328_12_gram196_right_eq : splitChild? row30328Orientation.signs box30328_12_gram194_right 0 0 5 7 (-140054615874931) true = box30328_12_gram196_right := by decide +kernel

private def box30328_12_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram196_left.bind (run row30328Orientation.signs 29 0x217072507150215050b770b5b052b271b071507171b0b170217072b571a5a172b052b271b071721071a5b0a5a1727120721072b5b2a571a5ba75))).map Grid.toRows)
private def box30328_12_gram197_run0 : Option (Grid 12) := box30328_12_gram197_run0Rows.map Grid.ofRows
private theorem box30328_12_gram197_run0_eq : (box30328_12_gram196_left.bind (run row30328Orientation.signs 29 0x217072507150215050b770b5b052b271b071507171b0b170217072b571a5a172b052b271b071721071a5b0a5a1727120721072b5b2a571a5ba75)) = box30328_12_gram197_run0 := by decide +kernel

private theorem box30328_12_gram197_run : box30328_12_gram196_left.bind (run row30328Orientation.signs 29 0x217072507150215050b770b5b052b271b071507171b0b170217072b571a5a172b052b271b071721071a5b0a5a1727120721072b5b2a571a5ba75) = box30328_12_gram197_run0 :=
  box30328_12_gram197_run0_eq

def box30328_12_gram197 : Tree 12 := .close 29 0x217072507150215050b770b5b052b271b071507171b0b170217072b571a5a172b052b271b071721071a5b0a5a1727120721072b5b2a571a5ba75
private theorem box30328_12_gram197_checked : box30328_12_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram196_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram197_run (by decide +kernel)

private def box30328_12_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram196_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5))).map Grid.toRows)
private def box30328_12_gram198_run0 : Option (Grid 12) := box30328_12_gram198_run0Rows.map Grid.ofRows
private theorem box30328_12_gram198_run0_eq : (box30328_12_gram196_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5)) = box30328_12_gram198_run0 := by decide +kernel

private theorem box30328_12_gram198_run : box30328_12_gram196_right.bind (run row30328Orientation.signs 11 0x21707250715072b571a5a172b2717120721072b571a5) = box30328_12_gram198_run0 :=
  box30328_12_gram198_run0_eq

def box30328_12_gram198 : Tree 12 := .close 11 0x21707250715072b571a5a172b2717120721072b571a5
private theorem box30328_12_gram198_checked : box30328_12_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram196_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram198_run (by decide +kernel)

def box30328_12_gram196 : Tree 12 := .split 0 0x0 5 7 (-140054615874931) box30328_12_gram197 box30328_12_gram198
private theorem box30328_12_gram196_checked : box30328_12_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram194_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram196_run box30328_12_gram196_left_eq box30328_12_gram196_right_eq box30328_12_gram197_checked box30328_12_gram198_checked

def box30328_12_gram194 : Tree 12 := .split 10 0x72a0a07272a0a051712072b571a5a152b2512150 0 7 (43329746641927) box30328_12_gram195 box30328_12_gram196
private theorem box30328_12_gram194_checked : box30328_12_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram193_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram194_run box30328_12_gram194_left_eq box30328_12_gram194_right_eq box30328_12_gram195_checked box30328_12_gram196_checked

private def box30328_12_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram193_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150))).map Grid.toRows)
private def box30328_12_gram199_run0 : Option (Grid 12) := box30328_12_gram199_run0Rows.map Grid.ofRows
private theorem box30328_12_gram199_run0_eq : (box30328_12_gram193_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150)) = box30328_12_gram199_run0 := by decide +kernel

private theorem box30328_12_gram199_run : box30328_12_gram193_right.bind (run row30328Orientation.signs 5 0xa0516120a152b2512150) = box30328_12_gram199_run0 :=
  box30328_12_gram199_run0_eq

private def box30328_12_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram199_run0 0 0 0 7 (43329746641927) false).map Grid.toRows)
private def box30328_12_gram199_left : Option (Grid 12) := box30328_12_gram199_leftRows.map Grid.ofRows
private theorem box30328_12_gram199_left_eq : splitChild? row30328Orientation.signs box30328_12_gram199_run0 0 0 0 7 (43329746641927) false = box30328_12_gram199_left := by decide +kernel

private def box30328_12_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram199_run0 0 0 0 7 (43329746641927) true).map Grid.toRows)
private def box30328_12_gram199_right : Option (Grid 12) := box30328_12_gram199_rightRows.map Grid.ofRows
private theorem box30328_12_gram199_right_eq : splitChild? row30328Orientation.signs box30328_12_gram199_run0 0 0 0 7 (43329746641927) true = box30328_12_gram199_right := by decide +kernel

private theorem box30328_12_gram200_run : box30328_12_gram199_left.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram199_left :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram199_left

private def box30328_12_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram199_left 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram200_left : Option (Grid 12) := box30328_12_gram200_leftRows.map Grid.ofRows
private theorem box30328_12_gram200_left_eq : splitChild? row30328Orientation.signs box30328_12_gram199_left 0 0 5 7 (-140054615874931) false = box30328_12_gram200_left := by decide +kernel

private def box30328_12_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram199_left 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram200_right : Option (Grid 12) := box30328_12_gram200_rightRows.map Grid.ofRows
private theorem box30328_12_gram200_right_eq : splitChild? row30328Orientation.signs box30328_12_gram199_left 0 0 5 7 (-140054615874931) true = box30328_12_gram200_right := by decide +kernel

private def box30328_12_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram200_left.bind (run row30328Orientation.signs 28 0x10a5a072a2b172b17251502171b0b170217072b571a5a172b052b271b07172512170712072b571a5a1b2b251217072b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_12_gram201_run0 : Option (Grid 12) := box30328_12_gram201_run0Rows.map Grid.ofRows
private theorem box30328_12_gram201_run0_eq : (box30328_12_gram200_left.bind (run row30328Orientation.signs 28 0x10a5a072a2b172b17251502171b0b170217072b571a5a172b052b271b07172512170712072b571a5a1b2b251217072b5b2a571a5b0a5ba75)) = box30328_12_gram201_run0 := by decide +kernel

private theorem box30328_12_gram201_run : box30328_12_gram200_left.bind (run row30328Orientation.signs 28 0x10a5a072a2b172b17251502171b0b170217072b571a5a172b052b271b07172512170712072b571a5a1b2b251217072b5b2a571a5b0a5ba75) = box30328_12_gram201_run0 :=
  box30328_12_gram201_run0_eq

def box30328_12_gram201 : Tree 12 := .close 28 0x10a5a072a2b172b17251502171b0b170217072b571a5a172b052b271b07172512170712072b571a5a1b2b251217072b5b2a571a5b0a5ba75
private theorem box30328_12_gram201_checked : box30328_12_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram200_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram201_run (by decide +kernel)

private def box30328_12_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram200_right.bind (run row30328Orientation.signs 11 0x50212170715072b571a5a152b2512170712072b571a5))).map Grid.toRows)
private def box30328_12_gram202_run0 : Option (Grid 12) := box30328_12_gram202_run0Rows.map Grid.ofRows
private theorem box30328_12_gram202_run0_eq : (box30328_12_gram200_right.bind (run row30328Orientation.signs 11 0x50212170715072b571a5a152b2512170712072b571a5)) = box30328_12_gram202_run0 := by decide +kernel

private theorem box30328_12_gram202_run : box30328_12_gram200_right.bind (run row30328Orientation.signs 11 0x50212170715072b571a5a152b2512170712072b571a5) = box30328_12_gram202_run0 :=
  box30328_12_gram202_run0_eq

def box30328_12_gram202 : Tree 12 := .close 11 0x50212170715072b571a5a152b2512170712072b571a5
private theorem box30328_12_gram202_checked : box30328_12_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram200_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram202_run (by decide +kernel)

def box30328_12_gram200 : Tree 12 := .split 0 0x0 5 7 (-140054615874931) box30328_12_gram201 box30328_12_gram202
private theorem box30328_12_gram200_checked : box30328_12_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram199_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram200_run box30328_12_gram200_left_eq box30328_12_gram200_right_eq box30328_12_gram201_checked box30328_12_gram202_checked

private theorem box30328_12_gram203_run : box30328_12_gram199_right.bind (run row30328Orientation.signs 0 0x0) = box30328_12_gram199_right :=
  run_from_zero row30328Orientation.signs 0 box30328_12_gram199_right

private def box30328_12_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram199_right 0 0 5 7 (-140054615874931) false).map Grid.toRows)
private def box30328_12_gram203_left : Option (Grid 12) := box30328_12_gram203_leftRows.map Grid.ofRows
private theorem box30328_12_gram203_left_eq : splitChild? row30328Orientation.signs box30328_12_gram199_right 0 0 5 7 (-140054615874931) false = box30328_12_gram203_left := by decide +kernel

private def box30328_12_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram199_right 0 0 5 7 (-140054615874931) true).map Grid.toRows)
private def box30328_12_gram203_right : Option (Grid 12) := box30328_12_gram203_rightRows.map Grid.ofRows
private theorem box30328_12_gram203_right_eq : splitChild? row30328Orientation.signs box30328_12_gram199_right 0 0 5 7 (-140054615874931) true = box30328_12_gram203_right := by decide +kernel

private def box30328_12_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram203_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_12_gram204_run0 : Option (Grid 12) := box30328_12_gram204_run0Rows.map Grid.ofRows
private theorem box30328_12_gram204_run0_eq : (box30328_12_gram203_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_12_gram204_run0 := by decide +kernel

private theorem box30328_12_gram204_run : box30328_12_gram203_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_12_gram204_run0 :=
  box30328_12_gram204_run0_eq

private def box30328_12_gram204_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram204_run0 0 0 0 5 (194556397255601) false).map Grid.toRows)
private def box30328_12_gram204_left : Option (Grid 12) := box30328_12_gram204_leftRows.map Grid.ofRows
private theorem box30328_12_gram204_left_eq : splitChild? row30328Orientation.signs box30328_12_gram204_run0 0 0 0 5 (194556397255601) false = box30328_12_gram204_left := by decide +kernel

private def box30328_12_gram204_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram204_run0 0 0 0 5 (194556397255601) true).map Grid.toRows)
private def box30328_12_gram204_right : Option (Grid 12) := box30328_12_gram204_rightRows.map Grid.ofRows
private theorem box30328_12_gram204_right_eq : splitChild? row30328Orientation.signs box30328_12_gram204_run0 0 0 0 5 (194556397255601) true = box30328_12_gram204_right := by decide +kernel

private def box30328_12_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram204_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b272502150))).map Grid.toRows)
private def box30328_12_gram205_run0 : Option (Grid 12) := box30328_12_gram205_run0Rows.map Grid.ofRows
private theorem box30328_12_gram205_run0_eq : (box30328_12_gram204_left.bind (run row30328Orientation.signs 32 0x61a9a672a1729172617271b0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b272502150)) = box30328_12_gram205_run0 := by decide +kernel

private def box30328_12_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram205_run0.bind (run row30328Orientation.signs 4 0x61a9a672a1729172))).map Grid.toRows)
private def box30328_12_gram205_run32 : Option (Grid 12) := box30328_12_gram205_run32Rows.map Grid.ofRows
private theorem box30328_12_gram205_run32_eq : (box30328_12_gram205_run0.bind (run row30328Orientation.signs 4 0x61a9a672a1729172)) = box30328_12_gram205_run32 := by decide +kernel

private theorem box30328_12_gram205_run : box30328_12_gram204_left.bind (run row30328Orientation.signs 36 0x61a9a672a1729172617271b0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b272502150) = box30328_12_gram205_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x61a9a672a1729172617271b0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b272502150 box30328_12_gram205_run0_eq (box30328_12_gram205_run32_eq)

def box30328_12_gram205 : Tree 12 := .close 36 0x61a9a672a1729172617271b0a67097a26072b052b271b071a051a1b071b02170721092a6a2b572b571a5a672a172a072b052b271b071a0517120721072b571a5b0a5a1b272502150
private theorem box30328_12_gram205_checked : box30328_12_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram204_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram205_run (by decide +kernel)

private def box30328_12_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram204_right.bind (run row30328Orientation.signs 32 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a0726072a051a1b071b072a0a67063703270b310531063b8a2b5867397a2a6723172a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a587656372a1723172a072b052b271b071a051ba21a1b071b0327021706520721072b5b1a571a5a172a0726072b052b271b071a0517120721092a672b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_12_gram206_run0 : Option (Grid 12) := box30328_12_gram206_run0Rows.map Grid.ofRows
private theorem box30328_12_gram206_run0_eq : (box30328_12_gram204_right.bind (run row30328Orientation.signs 32 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a0726072a051a1b071b072a0a67063703270b310531063b8a2b5867397a2a6723172a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a587656372a1723172a072b052b271b071a051ba21a1b071b0327021706520721072b5b1a571a5a172a0726072b052b271b071a0517120721092a672b571a5b0a5a152b2512150)) = box30328_12_gram206_run0 := by decide +kernel

private def box30328_12_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram206_run0.bind (run row30328Orientation.signs 32 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a0726072a051a1b071b072a0a67063703270b310531063b8a2b5867397a2a6723172a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a587656372a172))).map Grid.toRows)
private def box30328_12_gram206_run32 : Option (Grid 12) := box30328_12_gram206_run32Rows.map Grid.ofRows
private theorem box30328_12_gram206_run32_eq : (box30328_12_gram206_run0.bind (run row30328Orientation.signs 32 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a0726072a051a1b071b072a0a67063703270b310531063b8a2b5867397a2a6723172a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a587656372a172)) = box30328_12_gram206_run32 := by decide +kernel

private def box30328_12_gram206_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram206_run32.bind (run row30328Orientation.signs 19 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a072))).map Grid.toRows)
private def box30328_12_gram206_run64 : Option (Grid 12) := box30328_12_gram206_run64Rows.map Grid.ofRows
private theorem box30328_12_gram206_run64_eq : (box30328_12_gram206_run32.bind (run row30328Orientation.signs 19 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a072)) = box30328_12_gram206_run64 := by decide +kernel

private theorem box30328_12_gram206_run : box30328_12_gram204_right.bind (run row30328Orientation.signs 83 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a0726072a051a1b071b072a0a67063703270b310531063b8a2b5867397a2a6723172a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a587656372a1723172a072b052b271b071a051ba21a1b071b0327021706520721072b5b1a571a5a172a0726072b052b271b071a0517120721092a672b571a5b0a5a152b2512150) = box30328_12_gram206_run64 :=
  run_from_eq row30328Orientation.signs 32 51 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a0726072a051a1b071b072a0a67063703270b310531063b8a2b5867397a2a6723172a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a587656372a1723172a072b052b271b071a051ba21a1b071b0327021706520721072b5b1a571a5a172a0726072b052b271b071a0517120721092a672b571a5b0a5a152b2512150 box30328_12_gram206_run0_eq (run_from_eq row30328Orientation.signs 32 19 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a0726072a051a1b071b072a0a67063703270b310531063b8a2b5867397a2a6723172a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a587656372a172 box30328_12_gram206_run32_eq (box30328_12_gram206_run64_eq))

def box30328_12_gram206 : Tree 12 := .close 83 0x61949172617297617261643172a031707160316061a963b886536572a172917261723172a0726072a051a1b071b072a0a67063703270b310531063b8a2b5867397a2a6723172a0726072b052b271b071a051a1b071b072a06370b310a2b5b1a587656372a1723172a072b052b271b071a051ba21a1b071b0327021706520721072b5b1a571a5a172a0726072b052b271b071a0517120721092a672b571a5b0a5a152b2512150
private theorem box30328_12_gram206_checked : box30328_12_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram204_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram206_run (by decide +kernel)

def box30328_12_gram204 : Tree 12 := .split 1 0xba75 0 5 (194556397255601) box30328_12_gram205 box30328_12_gram206
private theorem box30328_12_gram204_checked : box30328_12_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram203_left = true :=
  Tree.checkToFrom_split_eq box30328_12_gram204_run box30328_12_gram204_left_eq box30328_12_gram204_right_eq box30328_12_gram205_checked box30328_12_gram206_checked

private def box30328_12_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram203_right.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_12_gram207_run0 : Option (Grid 12) := box30328_12_gram207_run0Rows.map Grid.ofRows
private theorem box30328_12_gram207_run0_eq : (box30328_12_gram203_right.bind (run row30328Orientation.signs 1 0xba75)) = box30328_12_gram207_run0 := by decide +kernel

private theorem box30328_12_gram207_run : box30328_12_gram203_right.bind (run row30328Orientation.signs 1 0xba75) = box30328_12_gram207_run0 :=
  box30328_12_gram207_run0_eq

private def box30328_12_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram207_run0 0 0 0 5 (194556397255601) false).map Grid.toRows)
private def box30328_12_gram207_left : Option (Grid 12) := box30328_12_gram207_leftRows.map Grid.ofRows
private theorem box30328_12_gram207_left_eq : splitChild? row30328Orientation.signs box30328_12_gram207_run0 0 0 0 5 (194556397255601) false = box30328_12_gram207_left := by decide +kernel

private def box30328_12_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_12_gram207_run0 0 0 0 5 (194556397255601) true).map Grid.toRows)
private def box30328_12_gram207_right : Option (Grid 12) := box30328_12_gram207_rightRows.map Grid.ofRows
private theorem box30328_12_gram207_right_eq : splitChild? row30328Orientation.signs box30328_12_gram207_run0 0 0 0 5 (194556397255601) true = box30328_12_gram207_right := by decide +kernel

private def box30328_12_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram207_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150))).map Grid.toRows)
private def box30328_12_gram208_run0 : Option (Grid 12) := box30328_12_gram208_run0Rows.map Grid.ofRows
private theorem box30328_12_gram208_run0_eq : (box30328_12_gram207_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150)) = box30328_12_gram208_run0 := by decide +kernel

private theorem box30328_12_gram208_run : box30328_12_gram207_left.bind (run row30328Orientation.signs 9 0x217072507150712072b571a5a152b2512150) = box30328_12_gram208_run0 :=
  box30328_12_gram208_run0_eq

def box30328_12_gram208 : Tree 12 := .close 9 0x217072507150712072b571a5a152b2512150
private theorem box30328_12_gram208_checked : box30328_12_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_12_gram208_run (by decide +kernel)

private def box30328_12_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram207_right.bind (run row30328Orientation.signs 32 0x7630761061a963b8a1729172607271b072a0a670b3702170b310a2b572b5867597a2a672657231726072b052b271b071a051327021707120721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150))).map Grid.toRows)
private def box30328_12_gram209_run0 : Option (Grid 12) := box30328_12_gram209_run0Rows.map Grid.ofRows
private theorem box30328_12_gram209_run0_eq : (box30328_12_gram207_right.bind (run row30328Orientation.signs 32 0x7630761061a963b8a1729172607271b072a0a670b3702170b310a2b572b5867597a2a672657231726072b052b271b071a051327021707120721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150)) = box30328_12_gram209_run0 := by decide +kernel

private def box30328_12_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_12_gram209_run0.bind (run row30328Orientation.signs 13 0x7630761061a963b8a1729172607271b072a0a670b3702170b310))).map Grid.toRows)
private def box30328_12_gram209_run32 : Option (Grid 12) := box30328_12_gram209_run32Rows.map Grid.ofRows
private theorem box30328_12_gram209_run32_eq : (box30328_12_gram209_run0.bind (run row30328Orientation.signs 13 0x7630761061a963b8a1729172607271b072a0a670b3702170b310)) = box30328_12_gram209_run32 := by decide +kernel

private theorem box30328_12_gram209_run : box30328_12_gram207_right.bind (run row30328Orientation.signs 45 0x7630761061a963b8a1729172607271b072a0a670b3702170b310a2b572b5867597a2a672657231726072b052b271b071a051327021707120721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150) = box30328_12_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 13 0x7630761061a963b8a1729172607271b072a0a670b3702170b310a2b572b5867597a2a672657231726072b052b271b071a051327021707120721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150 box30328_12_gram209_run0_eq (box30328_12_gram209_run32_eq)

def box30328_12_gram209 : Tree 12 := .close 45 0x7630761061a963b8a1729172607271b072a0a670b3702170b310a2b572b5867597a2a672657231726072b052b271b071a051327021707120721092a6a2b572b5b1a571a5a175a672b2717251712072b571a5b0a5a152b2512150
private theorem box30328_12_gram209_checked : box30328_12_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_12_gram209_run (by decide +kernel)

def box30328_12_gram207 : Tree 12 := .split 1 0xba75 0 5 (194556397255601) box30328_12_gram208 box30328_12_gram209
private theorem box30328_12_gram207_checked : box30328_12_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram203_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram207_run box30328_12_gram207_left_eq box30328_12_gram207_right_eq box30328_12_gram208_checked box30328_12_gram209_checked

def box30328_12_gram203 : Tree 12 := .split 0 0x0 5 7 (-140054615874931) box30328_12_gram204 box30328_12_gram207
private theorem box30328_12_gram203_checked : box30328_12_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram199_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram203_run box30328_12_gram203_left_eq box30328_12_gram203_right_eq box30328_12_gram204_checked box30328_12_gram207_checked

def box30328_12_gram199 : Tree 12 := .split 5 0xa0516120a152b2512150 0 7 (43329746641927) box30328_12_gram200 box30328_12_gram203
private theorem box30328_12_gram199_checked : box30328_12_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram199_run box30328_12_gram199_left_eq box30328_12_gram199_right_eq box30328_12_gram200_checked box30328_12_gram203_checked

def box30328_12_gram193 : Tree 12 := .split 0 0x0 0 5 (182923577977626) box30328_12_gram194 box30328_12_gram199
theorem box30328_12_gram193_checked : box30328_12_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_12_gram177_right = true :=
  Tree.checkToFrom_split_eq box30328_12_gram193_run box30328_12_gram193_left_eq box30328_12_gram193_right_eq box30328_12_gram194_checked box30328_12_gram199_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
