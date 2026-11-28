module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box08.Bounds

/-! # Gram checks for row 30328 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram192_left.bind (run row30328Orientation.signs 2 0x61202150))).map Grid.toRows)
private def box30328_8_gram193_run0 : Option (Grid 12) := box30328_8_gram193_run0Rows.map Grid.ofRows
private theorem box30328_8_gram193_run0_eq : (box30328_8_gram192_left.bind (run row30328Orientation.signs 2 0x61202150)) = box30328_8_gram193_run0 := by decide +kernel

private theorem box30328_8_gram193_run : box30328_8_gram192_left.bind (run row30328Orientation.signs 2 0x61202150) = box30328_8_gram193_run0 :=
  box30328_8_gram193_run0_eq

private def box30328_8_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram193_run0 0 0 0 7 (88234466724835) false).map Grid.toRows)
private def box30328_8_gram193_left : Option (Grid 12) := box30328_8_gram193_leftRows.map Grid.ofRows
private theorem box30328_8_gram193_left_eq : splitChild? row30328Orientation.signs box30328_8_gram193_run0 0 0 0 7 (88234466724835) false = box30328_8_gram193_left := by decide +kernel

private def box30328_8_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram193_run0 0 0 0 7 (88234466724835) true).map Grid.toRows)
private def box30328_8_gram193_right : Option (Grid 12) := box30328_8_gram193_rightRows.map Grid.ofRows
private theorem box30328_8_gram193_right_eq : splitChild? row30328Orientation.signs box30328_8_gram193_run0 0 0 0 7 (88234466724835) true = box30328_8_gram193_right := by decide +kernel

private theorem box30328_8_gram194_run : box30328_8_gram193_left.bind (run row30328Orientation.signs 0 0x0) = box30328_8_gram193_left :=
  run_from_zero row30328Orientation.signs 0 box30328_8_gram193_left

private def box30328_8_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram193_left 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram194_left : Option (Grid 12) := box30328_8_gram194_leftRows.map Grid.ofRows
private theorem box30328_8_gram194_left_eq : splitChild? row30328Orientation.signs box30328_8_gram193_left 0 0 5 7 (-138080568547050) false = box30328_8_gram194_left := by decide +kernel

private def box30328_8_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram193_left 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram194_right : Option (Grid 12) := box30328_8_gram194_rightRows.map Grid.ofRows
private theorem box30328_8_gram194_right_eq : splitChild? row30328Orientation.signs box30328_8_gram193_left 0 0 5 7 (-138080568547050) true = box30328_8_gram194_right := by decide +kernel

private def box30328_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram194_left.bind (run row30328Orientation.signs 2 0xa1b5ba75))).map Grid.toRows)
private def box30328_8_gram195_run0 : Option (Grid 12) := box30328_8_gram195_run0Rows.map Grid.ofRows
private theorem box30328_8_gram195_run0_eq : (box30328_8_gram194_left.bind (run row30328Orientation.signs 2 0xa1b5ba75)) = box30328_8_gram195_run0 := by decide +kernel

private theorem box30328_8_gram195_run : box30328_8_gram194_left.bind (run row30328Orientation.signs 2 0xa1b5ba75) = box30328_8_gram195_run0 :=
  box30328_8_gram195_run0_eq

private def box30328_8_gram195_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram195_run0 0 0 0 5 (170285581321247) false).map Grid.toRows)
private def box30328_8_gram195_left : Option (Grid 12) := box30328_8_gram195_leftRows.map Grid.ofRows
private theorem box30328_8_gram195_left_eq : splitChild? row30328Orientation.signs box30328_8_gram195_run0 0 0 0 5 (170285581321247) false = box30328_8_gram195_left := by decide +kernel

private def box30328_8_gram195_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram195_run0 0 0 0 5 (170285581321247) true).map Grid.toRows)
private def box30328_8_gram195_right : Option (Grid 12) := box30328_8_gram195_rightRows.map Grid.ofRows
private theorem box30328_8_gram195_right_eq : splitChild? row30328Orientation.signs box30328_8_gram195_run0 0 0 0 5 (170285581321247) true = box30328_8_gram195_right := by decide +kernel

private def box30328_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram195_left.bind (run row30328Orientation.signs 32 0x6583865365726372537286b176b053a072a032a0a3726172a0726072b052b271b071a051a1b071b03270b1707210a0b7a2b572b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a153702150))).map Grid.toRows)
private def box30328_8_gram196_run0 : Option (Grid 12) := box30328_8_gram196_run0Rows.map Grid.ofRows
private theorem box30328_8_gram196_run0_eq : (box30328_8_gram195_left.bind (run row30328Orientation.signs 32 0x6583865365726372537286b176b053a072a032a0a3726172a0726072b052b271b071a051a1b071b03270b1707210a0b7a2b572b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a153702150)) = box30328_8_gram196_run0 := by decide +kernel

private def box30328_8_gram196_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram196_run0.bind (run row30328Orientation.signs 9 0x6583865365726372537286b176b053a072a0))).map Grid.toRows)
private def box30328_8_gram196_run32 : Option (Grid 12) := box30328_8_gram196_run32Rows.map Grid.ofRows
private theorem box30328_8_gram196_run32_eq : (box30328_8_gram196_run0.bind (run row30328Orientation.signs 9 0x6583865365726372537286b176b053a072a0)) = box30328_8_gram196_run32 := by decide +kernel

private theorem box30328_8_gram196_run : box30328_8_gram195_left.bind (run row30328Orientation.signs 41 0x6583865365726372537286b176b053a072a032a0a3726172a0726072b052b271b071a051a1b071b03270b1707210a0b7a2b572b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a153702150) = box30328_8_gram196_run32 :=
  run_from_eq row30328Orientation.signs 32 9 0x6583865365726372537286b176b053a072a032a0a3726172a0726072b052b271b071a051a1b071b03270b1707210a0b7a2b572b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a153702150 box30328_8_gram196_run0_eq (box30328_8_gram196_run32_eq)

def box30328_8_gram196 : Tree 12 := .close 41 0x6583865365726372537286b176b053a072a032a0a3726172a0726072b052b271b071a051a1b071b03270b1707210a0b7a2b572b571a5a172b052b271b071a0517120721072b571a5b0a5a1b2b2a153702150
private theorem box30328_8_gram196_checked : box30328_8_gram196.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram195_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram196_run (by decide +kernel)

private def box30328_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram195_right.bind (run row30328Orientation.signs 32 0x76327261762172a032a0763061a963b88673a372a17291726172a0726072a051a6b0a1b071b072a032a06370b31063b892a6a2b5b1a58675876597a2b3a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520721092a672b571a5a6726372a172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_8_gram197_run0 : Option (Grid 12) := box30328_8_gram197_run0Rows.map Grid.ofRows
private theorem box30328_8_gram197_run0_eq : (box30328_8_gram195_right.bind (run row30328Orientation.signs 32 0x76327261762172a032a0763061a963b88673a372a17291726172a0726072a051a6b0a1b071b072a032a06370b31063b892a6a2b5b1a58675876597a2b3a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520721092a672b571a5a6726372a172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150)) = box30328_8_gram197_run0 := by decide +kernel

private def box30328_8_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram197_run0.bind (run row30328Orientation.signs 32 0x76327261762172a032a0763061a963b88673a372a17291726172a0726072a051a6b0a1b071b072a032a06370b31063b892a6a2b5b1a58675876597a2b3a2a6726572a372a1723172))).map Grid.toRows)
private def box30328_8_gram197_run32 : Option (Grid 12) := box30328_8_gram197_run32Rows.map Grid.ofRows
private theorem box30328_8_gram197_run32_eq : (box30328_8_gram197_run0.bind (run row30328Orientation.signs 32 0x76327261762172a032a0763061a963b88673a372a17291726172a0726072a051a6b0a1b071b072a032a06370b31063b892a6a2b5b1a58675876597a2b3a2a6726572a372a1723172)) = box30328_8_gram197_run32 := by decide +kernel

private def box30328_8_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram197_run32.bind (run row30328Orientation.signs 4 0x76327261762172a0))).map Grid.toRows)
private def box30328_8_gram197_run64 : Option (Grid 12) := box30328_8_gram197_run64Rows.map Grid.ofRows
private theorem box30328_8_gram197_run64_eq : (box30328_8_gram197_run32.bind (run row30328Orientation.signs 4 0x76327261762172a0)) = box30328_8_gram197_run64 := by decide +kernel

private theorem box30328_8_gram197_run : box30328_8_gram195_right.bind (run row30328Orientation.signs 68 0x76327261762172a032a0763061a963b88673a372a17291726172a0726072a051a6b0a1b071b072a032a06370b31063b892a6a2b5b1a58675876597a2b3a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520721092a672b571a5a6726372a172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150) = box30328_8_gram197_run64 :=
  run_from_eq row30328Orientation.signs 32 36 0x76327261762172a032a0763061a963b88673a372a17291726172a0726072a051a6b0a1b071b072a032a06370b31063b892a6a2b5b1a58675876597a2b3a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520721092a672b571a5a6726372a172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150 box30328_8_gram197_run0_eq (run_from_eq row30328Orientation.signs 32 4 0x76327261762172a032a0763061a963b88673a372a17291726172a0726072a051a6b0a1b071b072a032a06370b31063b892a6a2b5b1a58675876597a2b3a2a6726572a372a1723172 box30328_8_gram197_run32_eq (box30328_8_gram197_run64_eq))

def box30328_8_gram197 : Tree 12 := .close 68 0x76327261762172a032a0763061a963b88673a372a17291726172a0726072a051a6b0a1b071b072a032a06370b31063b892a6a2b5b1a58675876597a2b3a2a6726572a372a1723172a0726072b052b271b071a051a1b071b032706520721092a672b571a5a6726372a172a0726072b052b271b071a05132707120721072b571a5b0a5a1b2b2a12150
private theorem box30328_8_gram197_checked : box30328_8_gram197.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram195_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram197_run (by decide +kernel)

def box30328_8_gram195 : Tree 12 := .split 2 0xa1b5ba75 0 5 (170285581321247) box30328_8_gram196 box30328_8_gram197
private theorem box30328_8_gram195_checked : box30328_8_gram195.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram194_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram195_run box30328_8_gram195_left_eq box30328_8_gram195_right_eq box30328_8_gram196_checked box30328_8_gram197_checked

private def box30328_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram194_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75))).map Grid.toRows)
private def box30328_8_gram198_run0 : Option (Grid 12) := box30328_8_gram198_run0Rows.map Grid.ofRows
private theorem box30328_8_gram198_run0_eq : (box30328_8_gram194_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75)) = box30328_8_gram198_run0 := by decide +kernel

private theorem box30328_8_gram198_run : box30328_8_gram194_right.bind (run row30328Orientation.signs 3 0x72a0a0b5ba75) = box30328_8_gram198_run0 :=
  box30328_8_gram198_run0_eq

private def box30328_8_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram198_run0 0 0 0 5 (170285581321247) false).map Grid.toRows)
private def box30328_8_gram198_left : Option (Grid 12) := box30328_8_gram198_leftRows.map Grid.ofRows
private theorem box30328_8_gram198_left_eq : splitChild? row30328Orientation.signs box30328_8_gram198_run0 0 0 0 5 (170285581321247) false = box30328_8_gram198_left := by decide +kernel

private def box30328_8_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram198_run0 0 0 0 5 (170285581321247) true).map Grid.toRows)
private def box30328_8_gram198_right : Option (Grid 12) := box30328_8_gram198_rightRows.map Grid.ofRows
private theorem box30328_8_gram198_right_eq : splitChild? row30328Orientation.signs box30328_8_gram198_run0 0 0 0 5 (170285581321247) true = box30328_8_gram198_right := by decide +kernel

private def box30328_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram198_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075b271a051a12071207210a0b772b571a5a152b052b2512150))).map Grid.toRows)
private def box30328_8_gram199_run0 : Option (Grid 12) := box30328_8_gram199_run0Rows.map Grid.ofRows
private theorem box30328_8_gram199_run0_eq : (box30328_8_gram198_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075b271a051a12071207210a0b772b571a5a152b052b2512150)) = box30328_8_gram199_run0 := by decide +kernel

private theorem box30328_8_gram199_run : box30328_8_gram198_left.bind (run row30328Orientation.signs 17 0x20a7a2b572b5b275a075b271a051a12071207210a0b772b571a5a152b052b2512150) = box30328_8_gram199_run0 :=
  box30328_8_gram199_run0_eq

def box30328_8_gram199 : Tree 12 := .close 17 0x20a7a2b572b5b275a075b271a051a12071207210a0b772b571a5a152b052b2512150
private theorem box30328_8_gram199_checked : box30328_8_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram198_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram199_run (by decide +kernel)

private def box30328_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram198_right.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_8_gram200_run0 : Option (Grid 12) := box30328_8_gram200_run0Rows.map Grid.ofRows
private theorem box30328_8_gram200_run0_eq : (box30328_8_gram198_right.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150)) = box30328_8_gram200_run0 := by decide +kernel

private theorem box30328_8_gram200_run : box30328_8_gram198_right.bind (run row30328Orientation.signs 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150) = box30328_8_gram200_run0 :=
  box30328_8_gram200_run0_eq

def box30328_8_gram200 : Tree 12 := .close 14 0x21707250715072b571a5a172b2717120721072b571a5a152b2512150
private theorem box30328_8_gram200_checked : box30328_8_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram198_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram200_run (by decide +kernel)

def box30328_8_gram198 : Tree 12 := .split 3 0x72a0a0b5ba75 0 5 (170285581321247) box30328_8_gram199 box30328_8_gram200
private theorem box30328_8_gram198_checked : box30328_8_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram194_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram198_run box30328_8_gram198_left_eq box30328_8_gram198_right_eq box30328_8_gram199_checked box30328_8_gram200_checked

def box30328_8_gram194 : Tree 12 := .split 0 0x0 5 7 (-138080568547050) box30328_8_gram195 box30328_8_gram198
private theorem box30328_8_gram194_checked : box30328_8_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram193_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram194_run box30328_8_gram194_left_eq box30328_8_gram194_right_eq box30328_8_gram195_checked box30328_8_gram198_checked

private def box30328_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram193_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_8_gram201_run0 : Option (Grid 12) := box30328_8_gram201_run0Rows.map Grid.ofRows
private theorem box30328_8_gram201_run0_eq : (box30328_8_gram193_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_8_gram201_run0 := by decide +kernel

private theorem box30328_8_gram201_run : box30328_8_gram193_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_8_gram201_run0 :=
  box30328_8_gram201_run0_eq

private def box30328_8_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram201_run0 0 0 5 7 (-138080568547050) false).map Grid.toRows)
private def box30328_8_gram201_left : Option (Grid 12) := box30328_8_gram201_leftRows.map Grid.ofRows
private theorem box30328_8_gram201_left_eq : splitChild? row30328Orientation.signs box30328_8_gram201_run0 0 0 5 7 (-138080568547050) false = box30328_8_gram201_left := by decide +kernel

private def box30328_8_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram201_run0 0 0 5 7 (-138080568547050) true).map Grid.toRows)
private def box30328_8_gram201_right : Option (Grid 12) := box30328_8_gram201_rightRows.map Grid.ofRows
private theorem box30328_8_gram201_right_eq : splitChild? row30328Orientation.signs box30328_8_gram201_run0 0 0 5 7 (-138080568547050) true = box30328_8_gram201_right := by decide +kernel

private def box30328_8_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram201_left.bind (run row30328Orientation.signs 26 0xa0b5b052b2a0a0b5b052b2a0b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75))).map Grid.toRows)
private def box30328_8_gram202_run0 : Option (Grid 12) := box30328_8_gram202_run0Rows.map Grid.ofRows
private theorem box30328_8_gram202_run0_eq : (box30328_8_gram201_left.bind (run row30328Orientation.signs 26 0xa0b5b052b2a0a0b5b052b2a0b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75)) = box30328_8_gram202_run0 := by decide +kernel

private theorem box30328_8_gram202_run : box30328_8_gram201_left.bind (run row30328Orientation.signs 26 0xa0b5b052b2a0a0b5b052b2a0b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75) = box30328_8_gram202_run0 :=
  box30328_8_gram202_run0_eq

private def box30328_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram202_run0 0 0 0 5 (170285581321247) false).map Grid.toRows)
private def box30328_8_gram202_left : Option (Grid 12) := box30328_8_gram202_leftRows.map Grid.ofRows
private theorem box30328_8_gram202_left_eq : splitChild? row30328Orientation.signs box30328_8_gram202_run0 0 0 0 5 (170285581321247) false = box30328_8_gram202_left := by decide +kernel

private def box30328_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram202_run0 0 0 0 5 (170285581321247) true).map Grid.toRows)
private def box30328_8_gram202_right : Option (Grid 12) := box30328_8_gram202_rightRows.map Grid.ofRows
private theorem box30328_8_gram202_right_eq : splitChild? row30328Orientation.signs box30328_8_gram202_run0 0 0 0 5 (170285581321247) true = box30328_8_gram202_right := by decide +kernel

private def box30328_8_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram202_left.bind (run row30328Orientation.signs 32 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a032a0531063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5b1a5a372a17261723172a072b052b271b071a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150))).map Grid.toRows)
private def box30328_8_gram203_run0 : Option (Grid 12) := box30328_8_gram203_run0Rows.map Grid.ofRows
private theorem box30328_8_gram203_run0_eq : (box30328_8_gram202_left.bind (run row30328Orientation.signs 32 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a032a0531063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5b1a5a372a17261723172a072b052b271b071a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150)) = box30328_8_gram203_run0 := by decide +kernel

private def box30328_8_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram203_run0.bind (run row30328Orientation.signs 32 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a032a0531063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5b1a5a372a1726172))).map Grid.toRows)
private def box30328_8_gram203_run32 : Option (Grid 12) := box30328_8_gram203_run32Rows.map Grid.ofRows
private theorem box30328_8_gram203_run32_eq : (box30328_8_gram203_run0.bind (run row30328Orientation.signs 32 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a032a0531063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5b1a5a372a1726172)) = box30328_8_gram203_run32 := by decide +kernel

private def box30328_8_gram203_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram203_run32.bind (run row30328Orientation.signs 24 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753))).map Grid.toRows)
private def box30328_8_gram203_run64 : Option (Grid 12) := box30328_8_gram203_run64Rows.map Grid.ofRows
private theorem box30328_8_gram203_run64_eq : (box30328_8_gram203_run32.bind (run row30328Orientation.signs 24 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753)) = box30328_8_gram203_run64 := by decide +kernel

private theorem box30328_8_gram203_run : box30328_8_gram202_left.bind (run row30328Orientation.signs 88 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a032a0531063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5b1a5a372a17261723172a072b052b271b071a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150) = box30328_8_gram203_run64 :=
  run_from_eq row30328Orientation.signs 32 56 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a032a0531063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5b1a5a372a17261723172a072b052b271b071a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150 box30328_8_gram203_run0_eq (run_from_eq row30328Orientation.signs 32 24 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a032a0531063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5b1a5a372a1726172 box30328_8_gram203_run32_eq (box30328_8_gram203_run64_eq))

def box30328_8_gram203 : Tree 12 := .close 88 0x85638653538285626352653232a063b882b665838673a25382536572a3726372a072a05172a032a063b8867382738753a253a3726372a172a072a05171b0b3a072a032a0531063b8a2b5b1a5a372a172a072b05286b1b271b071a05171b0b3a072a032a03170a2b5b1a5a372a17261723172a072b052b271b071a051a1b071b072a032a072b5a0b571a5b0a5a372b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a02150
private theorem box30328_8_gram203_checked : box30328_8_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram203_run (by decide +kernel)

private def box30328_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram202_right.bind (run row30328Orientation.signs 32 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5a0b5b3a5b1a5b0a586738273807387536072b052a1b0b2a072a06370b3105310321063b86072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b0b2a072a032a07130a0b5b1a5b0a5a3723172b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a52150))).map Grid.toRows)
private def box30328_8_gram204_run0 : Option (Grid 12) := box30328_8_gram204_run0Rows.map Grid.ofRows
private theorem box30328_8_gram204_run0_eq : (box30328_8_gram202_right.bind (run row30328Orientation.signs 32 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5a0b5b3a5b1a5b0a586738273807387536072b052a1b0b2a072a06370b3105310321063b86072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b0b2a072a032a07130a0b5b1a5b0a5a3723172b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a52150)) = box30328_8_gram204_run0 := by decide +kernel

private def box30328_8_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram204_run0.bind (run row30328Orientation.signs 32 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5a0b5b3a5b1a5b0a586738273807387536072b052a1b0b2a072a06370b3105310321063b86072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a56172))).map Grid.toRows)
private def box30328_8_gram204_run32 : Option (Grid 12) := box30328_8_gram204_run32Rows.map Grid.ofRows
private theorem box30328_8_gram204_run32_eq : (box30328_8_gram204_run0.bind (run row30328Orientation.signs 32 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5a0b5b3a5b1a5b0a586738273807387536072b052a1b0b2a072a06370b3105310321063b86072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a56172)) = box30328_8_gram204_run32 := by decide +kernel

private def box30328_8_gram204_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram204_run32.bind (run row30328Orientation.signs 32 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5))).map Grid.toRows)
private def box30328_8_gram204_run64 : Option (Grid 12) := box30328_8_gram204_run64Rows.map Grid.ofRows
private theorem box30328_8_gram204_run64_eq : (box30328_8_gram204_run32.bind (run row30328Orientation.signs 32 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5)) = box30328_8_gram204_run64 := by decide +kernel

private def box30328_8_gram204_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram204_run64.bind (run row30328Orientation.signs 1 0x7286))).map Grid.toRows)
private def box30328_8_gram204_run96 : Option (Grid 12) := box30328_8_gram204_run96Rows.map Grid.ofRows
private theorem box30328_8_gram204_run96_eq : (box30328_8_gram204_run64.bind (run row30328Orientation.signs 1 0x7286)) = box30328_8_gram204_run96 := by decide +kernel

private theorem box30328_8_gram204_run : box30328_8_gram202_right.bind (run row30328Orientation.signs 97 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5a0b5b3a5b1a5b0a586738273807387536072b052a1b0b2a072a06370b3105310321063b86072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b0b2a072a032a07130a0b5b1a5b0a5a3723172b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a52150) = box30328_8_gram204_run96 :=
  run_from_eq row30328Orientation.signs 32 65 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5a0b5b3a5b1a5b0a586738273807387536072b052a1b0b2a072a06370b3105310321063b86072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b0b2a072a032a07130a0b5b1a5b0a5a3723172b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a52150 box30328_8_gram204_run0_eq (run_from_eq row30328Orientation.signs 32 33 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5a0b5b3a5b1a5b0a586738273807387536072b052a1b0b2a072a06370b3105310321063b86072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a56172 box30328_8_gram204_run32_eq (run_from_eq row30328Orientation.signs 32 1 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5 box30328_8_gram204_run64_eq (box30328_8_gram204_run96_eq)))

def box30328_8_gram204 : Tree 12 := .close 97 0x7286827672b58765b2656583726386538253538265728732653272a08730652063b882b680b6a2b5a0b5b0a5867382536072b052a051a1b0b2a072a0637063b8a2b5a0b5b3a5b1a5b0a586738273807387536072b052a1b0b2a072a06370b3105310321063b86072b05286b1a051a1b0b2a072a03170b310a2b5a0b5b1a5b0a561723172b052a051a1b0b2a072a032a07130a0b5b1a5b0a5a3723172b052a051a1b0b2a072a032707120721072b5a0b571a5b0a5b052a051a1b0b2a0a0b5b0a52150
private theorem box30328_8_gram204_checked : box30328_8_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram204_run (by decide +kernel)

def box30328_8_gram202 : Tree 12 := .split 26 0xa0b5b052b2a0a0b5b052b2a0b052b2a0a0b5b052b2a0a0b56372b052b2a0327072b5a0b5b052b2a072a0a0b5b052b2a5b0a5ba75 0 5 (170285581321247) box30328_8_gram203 box30328_8_gram204
private theorem box30328_8_gram202_checked : box30328_8_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram202_run box30328_8_gram202_left_eq box30328_8_gram202_right_eq box30328_8_gram203_checked box30328_8_gram204_checked

private def box30328_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram201_right.bind (run row30328Orientation.signs 7 0x807372a065b7b3a787b5a0b5ba75))).map Grid.toRows)
private def box30328_8_gram205_run0 : Option (Grid 12) := box30328_8_gram205_run0Rows.map Grid.ofRows
private theorem box30328_8_gram205_run0_eq : (box30328_8_gram201_right.bind (run row30328Orientation.signs 7 0x807372a065b7b3a787b5a0b5ba75)) = box30328_8_gram205_run0 := by decide +kernel

private theorem box30328_8_gram205_run : box30328_8_gram201_right.bind (run row30328Orientation.signs 7 0x807372a065b7b3a787b5a0b5ba75) = box30328_8_gram205_run0 :=
  box30328_8_gram205_run0_eq

private def box30328_8_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram205_run0 0 0 0 5 (170285581321247) false).map Grid.toRows)
private def box30328_8_gram205_left : Option (Grid 12) := box30328_8_gram205_leftRows.map Grid.ofRows
private theorem box30328_8_gram205_left_eq : splitChild? row30328Orientation.signs box30328_8_gram205_run0 0 0 0 5 (170285581321247) false = box30328_8_gram205_left := by decide +kernel

private def box30328_8_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram205_run0 0 0 0 5 (170285581321247) true).map Grid.toRows)
private def box30328_8_gram205_right : Option (Grid 12) := box30328_8_gram205_rightRows.map Grid.ofRows
private theorem box30328_8_gram205_right_eq : splitChild? row30328Orientation.signs box30328_8_gram205_run0 0 0 0 5 (170285581321247) true = box30328_8_gram205_right := by decide +kernel

private def box30328_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram205_left.bind (run row30328Orientation.signs 10 0x63723270652072b571a5a152b0526052b2512150))).map Grid.toRows)
private def box30328_8_gram206_run0 : Option (Grid 12) := box30328_8_gram206_run0Rows.map Grid.ofRows
private theorem box30328_8_gram206_run0_eq : (box30328_8_gram205_left.bind (run row30328Orientation.signs 10 0x63723270652072b571a5a152b0526052b2512150)) = box30328_8_gram206_run0 := by decide +kernel

private theorem box30328_8_gram206_run : box30328_8_gram205_left.bind (run row30328Orientation.signs 10 0x63723270652072b571a5a152b0526052b2512150) = box30328_8_gram206_run0 :=
  box30328_8_gram206_run0_eq

private def box30328_8_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram206_run0 0 0 0 7 (99956054524322) false).map Grid.toRows)
private def box30328_8_gram206_left : Option (Grid 12) := box30328_8_gram206_leftRows.map Grid.ofRows
private theorem box30328_8_gram206_left_eq : splitChild? row30328Orientation.signs box30328_8_gram206_run0 0 0 0 7 (99956054524322) false = box30328_8_gram206_left := by decide +kernel

private def box30328_8_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram206_run0 0 0 0 7 (99956054524322) true).map Grid.toRows)
private def box30328_8_gram206_right : Option (Grid 12) := box30328_8_gram206_rightRows.map Grid.ofRows
private theorem box30328_8_gram206_right_eq : splitChild? row30328Orientation.signs box30328_8_gram206_run0 0 0 0 7 (99956054524322) true = box30328_8_gram206_right := by decide +kernel

private def box30328_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram206_left.bind (run row30328Orientation.signs 10 0x7150712072b571a5a172b27171a5a17271207210))).map Grid.toRows)
private def box30328_8_gram207_run0 : Option (Grid 12) := box30328_8_gram207_run0Rows.map Grid.ofRows
private theorem box30328_8_gram207_run0_eq : (box30328_8_gram206_left.bind (run row30328Orientation.signs 10 0x7150712072b571a5a172b27171a5a17271207210)) = box30328_8_gram207_run0 := by decide +kernel

private theorem box30328_8_gram207_run : box30328_8_gram206_left.bind (run row30328Orientation.signs 10 0x7150712072b571a5a172b27171a5a17271207210) = box30328_8_gram207_run0 :=
  box30328_8_gram207_run0_eq

def box30328_8_gram207 : Tree 12 := .close 10 0x7150712072b571a5a172b27171a5a17271207210
private theorem box30328_8_gram207_checked : box30328_8_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram206_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram207_run (by decide +kernel)

private def box30328_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram206_right.bind (run row30328Orientation.signs 32 0x652060b880b66583b073807386536370b310531063b853a7b1a5867587656572a372a17231726072b052b27172a032707120a0b772b571a5a172b05272a07120b210b0a7b376a0b5a0736370))).map Grid.toRows)
private def box30328_8_gram208_run0 : Option (Grid 12) := box30328_8_gram208_run0Rows.map Grid.ofRows
private theorem box30328_8_gram208_run0_eq : (box30328_8_gram206_right.bind (run row30328Orientation.signs 32 0x652060b880b66583b073807386536370b310531063b853a7b1a5867587656572a372a17231726072b052b27172a032707120a0b772b571a5a172b05272a07120b210b0a7b376a0b5a0736370)) = box30328_8_gram208_run0 := by decide +kernel

private def box30328_8_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram208_run0.bind (run row30328Orientation.signs 6 0x652060b880b66583b0738073))).map Grid.toRows)
private def box30328_8_gram208_run32 : Option (Grid 12) := box30328_8_gram208_run32Rows.map Grid.ofRows
private theorem box30328_8_gram208_run32_eq : (box30328_8_gram208_run0.bind (run row30328Orientation.signs 6 0x652060b880b66583b0738073)) = box30328_8_gram208_run32 := by decide +kernel

private theorem box30328_8_gram208_run : box30328_8_gram206_right.bind (run row30328Orientation.signs 38 0x652060b880b66583b073807386536370b310531063b853a7b1a5867587656572a372a17231726072b052b27172a032707120a0b772b571a5a172b05272a07120b210b0a7b376a0b5a0736370) = box30328_8_gram208_run32 :=
  run_from_eq row30328Orientation.signs 32 6 0x652060b880b66583b073807386536370b310531063b853a7b1a5867587656572a372a17231726072b052b27172a032707120a0b772b571a5a172b05272a07120b210b0a7b376a0b5a0736370 box30328_8_gram208_run0_eq (box30328_8_gram208_run32_eq)

def box30328_8_gram208 : Tree 12 := .close 38 0x652060b880b66583b073807386536370b310531063b853a7b1a5867587656572a372a17231726072b052b27172a032707120a0b772b571a5a172b05272a07120b210b0a7b376a0b5a0736370
private theorem box30328_8_gram208_checked : box30328_8_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram206_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram208_run (by decide +kernel)

def box30328_8_gram206 : Tree 12 := .split 10 0x63723270652072b571a5a152b0526052b2512150 0 7 (99956054524322) box30328_8_gram207 box30328_8_gram208
private theorem box30328_8_gram206_checked : box30328_8_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram205_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram206_run box30328_8_gram206_left_eq box30328_8_gram206_right_eq box30328_8_gram207_checked box30328_8_gram208_checked

private def box30328_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram205_right.bind (run row30328Orientation.signs 32 0x63b872b5a0b571a586756072b052a1b0b2a03270b37672b5a0b5b052b2a072a06370b0526052b2a0a0b5b0a56372b052b2a03270652072b5a0b5b0a5b0526052b2512150))).map Grid.toRows)
private def box30328_8_gram209_run0 : Option (Grid 12) := box30328_8_gram209_run0Rows.map Grid.ofRows
private theorem box30328_8_gram209_run0_eq : (box30328_8_gram205_right.bind (run row30328Orientation.signs 32 0x63b872b5a0b571a586756072b052a1b0b2a03270b37672b5a0b5b052b2a072a06370b0526052b2a0a0b5b0a56372b052b2a03270652072b5a0b5b0a5b0526052b2512150)) = box30328_8_gram209_run0 := by decide +kernel

private def box30328_8_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram209_run0.bind (run row30328Orientation.signs 2 0x63b872b5))).map Grid.toRows)
private def box30328_8_gram209_run32 : Option (Grid 12) := box30328_8_gram209_run32Rows.map Grid.ofRows
private theorem box30328_8_gram209_run32_eq : (box30328_8_gram209_run0.bind (run row30328Orientation.signs 2 0x63b872b5)) = box30328_8_gram209_run32 := by decide +kernel

private theorem box30328_8_gram209_run : box30328_8_gram205_right.bind (run row30328Orientation.signs 34 0x63b872b5a0b571a586756072b052a1b0b2a03270b37672b5a0b5b052b2a072a06370b0526052b2a0a0b5b0a56372b052b2a03270652072b5a0b5b0a5b0526052b2512150) = box30328_8_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 2 0x63b872b5a0b571a586756072b052a1b0b2a03270b37672b5a0b5b052b2a072a06370b0526052b2a0a0b5b0a56372b052b2a03270652072b5a0b5b0a5b0526052b2512150 box30328_8_gram209_run0_eq (box30328_8_gram209_run32_eq)

private def box30328_8_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram209_run32 0 0 0 7 (99956054524322) false).map Grid.toRows)
private def box30328_8_gram209_left : Option (Grid 12) := box30328_8_gram209_leftRows.map Grid.ofRows
private theorem box30328_8_gram209_left_eq : splitChild? row30328Orientation.signs box30328_8_gram209_run32 0 0 0 7 (99956054524322) false = box30328_8_gram209_left := by decide +kernel

private def box30328_8_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_8_gram209_run32 0 0 0 7 (99956054524322) true).map Grid.toRows)
private def box30328_8_gram209_right : Option (Grid 12) := box30328_8_gram209_rightRows.map Grid.ofRows
private theorem box30328_8_gram209_right_eq : splitChild? row30328Orientation.signs box30328_8_gram209_run32 0 0 0 7 (99956054524322) true = box30328_8_gram209_right := by decide +kernel

private def box30328_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram209_left.bind (run row30328Orientation.signs 32 0x7653538285728732653282a072a05310321063b8a8b782b6a2b58675b27587656572a072a05131707120b3107210a2b572b5b1a571a5a175a1723172b052b27172a0327071207210))).map Grid.toRows)
private def box30328_8_gram210_run0 : Option (Grid 12) := box30328_8_gram210_run0Rows.map Grid.ofRows
private theorem box30328_8_gram210_run0_eq : (box30328_8_gram209_left.bind (run row30328Orientation.signs 32 0x7653538285728732653282a072a05310321063b8a8b782b6a2b58675b27587656572a072a05131707120b3107210a2b572b5b1a571a5a175a1723172b052b27172a0327071207210)) = box30328_8_gram210_run0 := by decide +kernel

private def box30328_8_gram210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram210_run0.bind (run row30328Orientation.signs 4 0x7653538285728732))).map Grid.toRows)
private def box30328_8_gram210_run32 : Option (Grid 12) := box30328_8_gram210_run32Rows.map Grid.ofRows
private theorem box30328_8_gram210_run32_eq : (box30328_8_gram210_run0.bind (run row30328Orientation.signs 4 0x7653538285728732)) = box30328_8_gram210_run32 := by decide +kernel

private theorem box30328_8_gram210_run : box30328_8_gram209_left.bind (run row30328Orientation.signs 36 0x7653538285728732653282a072a05310321063b8a8b782b6a2b58675b27587656572a072a05131707120b3107210a2b572b5b1a571a5a175a1723172b052b27172a0327071207210) = box30328_8_gram210_run32 :=
  run_from_eq row30328Orientation.signs 32 4 0x7653538285728732653282a072a05310321063b8a8b782b6a2b58675b27587656572a072a05131707120b3107210a2b572b5b1a571a5a175a1723172b052b27172a0327071207210 box30328_8_gram210_run0_eq (box30328_8_gram210_run32_eq)

def box30328_8_gram210 : Tree 12 := .close 36 0x7653538285728732653282a072a05310321063b8a8b782b6a2b58675b27587656572a072a05131707120b3107210a2b572b5b1a571a5a175a1723172b052b27172a0327071207210
private theorem box30328_8_gram210_checked : box30328_8_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram209_left = true :=
  Tree.checkToFrom_close_eq box30328_8_gram210_run (by decide +kernel)

private def box30328_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram209_right.bind (run row30328Orientation.signs 32 0x76808760873080b68073865365726072b052b07172a063707130531063b8b376a2b572b5a0b571a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120))).map Grid.toRows)
private def box30328_8_gram211_run0 : Option (Grid 12) := box30328_8_gram211_run0Rows.map Grid.ofRows
private theorem box30328_8_gram211_run0_eq : (box30328_8_gram209_right.bind (run row30328Orientation.signs 32 0x76808760873080b68073865365726072b052b07172a063707130531063b8b376a2b572b5a0b571a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120)) = box30328_8_gram211_run0 := by decide +kernel

private def box30328_8_gram211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_8_gram211_run0.bind (run row30328Orientation.signs 21 0x76808760873080b68073865365726072b052b07172a063707130531063b8b376a2b572b5a0b571a58675))).map Grid.toRows)
private def box30328_8_gram211_run32 : Option (Grid 12) := box30328_8_gram211_run32Rows.map Grid.ofRows
private theorem box30328_8_gram211_run32_eq : (box30328_8_gram211_run0.bind (run row30328Orientation.signs 21 0x76808760873080b68073865365726072b052b07172a063707130531063b8b376a2b572b5a0b571a58675)) = box30328_8_gram211_run32 := by decide +kernel

private theorem box30328_8_gram211_run : box30328_8_gram209_right.bind (run row30328Orientation.signs 53 0x76808760873080b68073865365726072b052b07172a063707130531063b8b376a2b572b5a0b571a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120) = box30328_8_gram211_run32 :=
  run_from_eq row30328Orientation.signs 32 21 0x76808760873080b68073865365726072b052b07172a063707130531063b8b376a2b572b5a0b571a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120 box30328_8_gram211_run0_eq (box30328_8_gram211_run32_eq)

def box30328_8_gram211 : Tree 12 := .close 53 0x76808760873080b68073865365726072b052b07172a063707130531063b8b376a2b572b5a0b571a58675b27587656572a17231726072b052b27172a032a0a37063707130312063b8b37672b5a0b571a5b0a58675a073a1726072b052b2a072a063703270713065203120
private theorem box30328_8_gram211_checked : box30328_8_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram209_right = true :=
  Tree.checkToFrom_close_eq box30328_8_gram211_run (by decide +kernel)

def box30328_8_gram209 : Tree 12 := .split 34 0x63b872b5a0b571a586756072b052a1b0b2a03270b37672b5a0b5b052b2a072a06370b0526052b2a0a0b5b0a56372b052b2a03270652072b5a0b5b0a5b0526052b2512150 0 7 (99956054524322) box30328_8_gram210 box30328_8_gram211
private theorem box30328_8_gram209_checked : box30328_8_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram205_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram209_run box30328_8_gram209_left_eq box30328_8_gram209_right_eq box30328_8_gram210_checked box30328_8_gram211_checked

def box30328_8_gram205 : Tree 12 := .split 7 0x807372a065b7b3a787b5a0b5ba75 0 5 (170285581321247) box30328_8_gram206 box30328_8_gram209
private theorem box30328_8_gram205_checked : box30328_8_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram201_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram205_run box30328_8_gram205_left_eq box30328_8_gram205_right_eq box30328_8_gram206_checked box30328_8_gram209_checked

def box30328_8_gram201 : Tree 12 := .split 1 0xa073 5 7 (-138080568547050) box30328_8_gram202 box30328_8_gram205
private theorem box30328_8_gram201_checked : box30328_8_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram193_right = true :=
  Tree.checkToFrom_split_eq box30328_8_gram201_run box30328_8_gram201_left_eq box30328_8_gram201_right_eq box30328_8_gram202_checked box30328_8_gram205_checked

def box30328_8_gram193 : Tree 12 := .split 2 0x61202150 0 7 (88234466724835) box30328_8_gram194 box30328_8_gram201
theorem box30328_8_gram193_checked : box30328_8_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_8_gram192_left = true :=
  Tree.checkToFrom_split_eq box30328_8_gram193_run box30328_8_gram193_left_eq box30328_8_gram193_right_eq box30328_8_gram194_checked box30328_8_gram201_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
