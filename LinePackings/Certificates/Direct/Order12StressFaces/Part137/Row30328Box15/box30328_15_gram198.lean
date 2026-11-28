module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box15.Bounds

/-! # Gram checks for row 30328 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram197_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram198_run0 : Option (Grid 12) := box30328_15_gram198_run0Rows.map Grid.ofRows
private theorem box30328_15_gram198_run0_eq : (box30328_15_gram197_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75)) = box30328_15_gram198_run0 := by decide +kernel

private theorem box30328_15_gram198_run : box30328_15_gram197_left.bind (run row30328Orientation.signs 5 0x71a572b5a1b5b2a5ba75) = box30328_15_gram198_run0 :=
  box30328_15_gram198_run0_eq

private def box30328_15_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram198_run0 0 0 0 5 (183611521031369) false).map Grid.toRows)
private def box30328_15_gram198_left : Option (Grid 12) := box30328_15_gram198_leftRows.map Grid.ofRows
private theorem box30328_15_gram198_left_eq : splitChild? row30328Orientation.signs box30328_15_gram198_run0 0 0 0 5 (183611521031369) false = box30328_15_gram198_left := by decide +kernel

private def box30328_15_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram198_run0 0 0 0 5 (183611521031369) true).map Grid.toRows)
private def box30328_15_gram198_right : Option (Grid 12) := box30328_15_gram198_rightRows.map Grid.ofRows
private theorem box30328_15_gram198_right_eq : splitChild? row30328Orientation.signs box30328_15_gram198_run0 0 0 0 5 (183611521031369) true = box30328_15_gram198_right := by decide +kernel

private def box30328_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram198_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_15_gram199_run0 : Option (Grid 12) := box30328_15_gram199_run0Rows.map Grid.ofRows
private theorem box30328_15_gram199_run0_eq : (box30328_15_gram198_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150)) = box30328_15_gram199_run0 := by decide +kernel

private theorem box30328_15_gram199_run : box30328_15_gram198_left.bind (run row30328Orientation.signs 6 0x6120a0b5b0a5b052a0512150) = box30328_15_gram199_run0 :=
  box30328_15_gram199_run0_eq

private def box30328_15_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram199_run0 0 0 0 7 (44820424855727) false).map Grid.toRows)
private def box30328_15_gram199_left : Option (Grid 12) := box30328_15_gram199_leftRows.map Grid.ofRows
private theorem box30328_15_gram199_left_eq : splitChild? row30328Orientation.signs box30328_15_gram199_run0 0 0 0 7 (44820424855727) false = box30328_15_gram199_left := by decide +kernel

private def box30328_15_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram199_run0 0 0 0 7 (44820424855727) true).map Grid.toRows)
private def box30328_15_gram199_right : Option (Grid 12) := box30328_15_gram199_rightRows.map Grid.ofRows
private theorem box30328_15_gram199_right_eq : splitChild? row30328Orientation.signs box30328_15_gram199_run0 0 0 0 7 (44820424855727) true = box30328_15_gram199_right := by decide +kernel

private def box30328_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram199_left.bind (run row30328Orientation.signs 32 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b17021ba92a697a2b0a2a672a0726072b271b071a051a1b071b072a0ba70a670a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a0ba70a670712072b571a5a172a072b052b271a051a1b072a0712072b571a5b052b271a051a1b072a0712072b5a072b052b27172a07120))).map Grid.toRows)
private def box30328_15_gram200_run0 : Option (Grid 12) := box30328_15_gram200_run0Rows.map Grid.ofRows
private theorem box30328_15_gram200_run0_eq : (box30328_15_gram199_left.bind (run row30328Orientation.signs 32 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b17021ba92a697a2b0a2a672a0726072b271b071a051a1b071b072a0ba70a670a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a0ba70a670712072b571a5a172a072b052b271a051a1b072a0712072b571a5b052b271a051a1b072a0712072b5a072b052b27172a07120)) = box30328_15_gram200_run0 := by decide +kernel

private def box30328_15_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram200_run0.bind (run row30328Orientation.signs 32 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b17021ba92a697a2b0a2a672a0726072b271b071a051a1b071b072a0ba70a670a270b170217092a672b571a5a0726072b052b271))).map Grid.toRows)
private def box30328_15_gram200_run32 : Option (Grid 12) := box30328_15_gram200_run32Rows.map Grid.ofRows
private theorem box30328_15_gram200_run32_eq : (box30328_15_gram200_run0.bind (run row30328Orientation.signs 32 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b17021ba92a697a2b0a2a672a0726072b271b071a051a1b071b072a0ba70a670a270b170217092a672b571a5a0726072b052b271)) = box30328_15_gram200_run32 := by decide +kernel

private def box30328_15_gram200_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram200_run32.bind (run row30328Orientation.signs 7 0x7196917697a291726172a2b176b0))).map Grid.toRows)
private def box30328_15_gram200_run64 : Option (Grid 12) := box30328_15_gram200_run64Rows.map Grid.ofRows
private theorem box30328_15_gram200_run64_eq : (box30328_15_gram200_run32.bind (run row30328Orientation.signs 7 0x7196917697a291726172a2b176b0)) = box30328_15_gram200_run64 := by decide +kernel

private theorem box30328_15_gram200_run : box30328_15_gram199_left.bind (run row30328Orientation.signs 71 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b17021ba92a697a2b0a2a672a0726072b271b071a051a1b071b072a0ba70a670a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a0ba70a670712072b571a5a172a072b052b271a051a1b072a0712072b571a5b052b271a051a1b072a0712072b5a072b052b27172a07120) = box30328_15_gram200_run64 :=
  run_from_eq row30328Orientation.signs 32 39 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b17021ba92a697a2b0a2a672a0726072b271b071a051a1b071b072a0ba70a670a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a0ba70a670712072b571a5a172a072b052b271a051a1b072a0712072b571a5b052b271a051a1b072a0712072b5a072b052b27172a07120 box30328_15_gram200_run0_eq (run_from_eq row30328Orientation.signs 32 7 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b17021ba92a697a2b0a2a672a0726072b271b071a051a1b071b072a0ba70a670a270b170217092a672b571a5a0726072b052b271 box30328_15_gram200_run32_eq (box30328_15_gram200_run64_eq))

def box30328_15_gram200 : Tree 12 := .close 71 0x7196917697a291726172a2b176b0a1b071b0b2a072a0ba70a270b17021ba92a697a2b0a2a672a0726072b271b071a051a1b071b072a0ba70a670a270b170217092a672b571a5a0726072b052b271b071a051a1b071b072a0ba70a670712072b571a5a172a072b052b271a051a1b072a0712072b571a5b052b271a051a1b072a0712072b5a072b052b27172a07120
private theorem box30328_15_gram200_checked : box30328_15_gram200.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram199_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram200_run (by decide +kernel)

private theorem box30328_15_gram201_run : box30328_15_gram199_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram199_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram199_right

private def box30328_15_gram201_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram199_right 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram201_left : Option (Grid 12) := box30328_15_gram201_leftRows.map Grid.ofRows
private theorem box30328_15_gram201_left_eq : splitChild? row30328Orientation.signs box30328_15_gram199_right 0 0 5 7 (-185025801520688) false = box30328_15_gram201_left := by decide +kernel

private def box30328_15_gram201_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram199_right 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram201_right : Option (Grid 12) := box30328_15_gram201_rightRows.map Grid.ofRows
private theorem box30328_15_gram201_right_eq : splitChild? row30328Orientation.signs box30328_15_gram199_right 0 0 5 7 (-185025801520688) true = box30328_15_gram201_right := by decide +kernel

private def box30328_15_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram201_left.bind (run row30328Orientation.signs 32 0x92a6a072b052b071a051a6b0a1b071b0b2a072a06072b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b071b072a072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram202_run0 : Option (Grid 12) := box30328_15_gram202_run0Rows.map Grid.ofRows
private theorem box30328_15_gram202_run0_eq : (box30328_15_gram201_left.bind (run row30328Orientation.signs 32 0x92a6a072b052b071a051a6b0a1b071b0b2a072a06072b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b071b072a072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_15_gram202_run0 := by decide +kernel

private def box30328_15_gram202_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram202_run0.bind (run row30328Orientation.signs 10 0x92a6a072b052b071a051a6b0a1b071b0b2a072a0))).map Grid.toRows)
private def box30328_15_gram202_run32 : Option (Grid 12) := box30328_15_gram202_run32Rows.map Grid.ofRows
private theorem box30328_15_gram202_run32_eq : (box30328_15_gram202_run0.bind (run row30328Orientation.signs 10 0x92a6a072b052b071a051a6b0a1b071b0b2a072a0)) = box30328_15_gram202_run32 := by decide +kernel

private theorem box30328_15_gram202_run : box30328_15_gram201_left.bind (run row30328Orientation.signs 42 0x92a6a072b052b071a051a6b0a1b071b0b2a072a06072b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b071b072a072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_15_gram202_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x92a6a072b052b071a051a6b0a1b071b0b2a072a06072b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b071b072a072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75 box30328_15_gram202_run0_eq (box30328_15_gram202_run32_eq)

private def box30328_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram202_run32 0 0 0 5 (172045596350065) false).map Grid.toRows)
private def box30328_15_gram202_left : Option (Grid 12) := box30328_15_gram202_leftRows.map Grid.ofRows
private theorem box30328_15_gram202_left_eq : splitChild? row30328Orientation.signs box30328_15_gram202_run32 0 0 0 5 (172045596350065) false = box30328_15_gram202_left := by decide +kernel

private def box30328_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram202_run32 0 0 0 5 (172045596350065) true).map Grid.toRows)
private def box30328_15_gram202_right : Option (Grid 12) := box30328_15_gram202_rightRows.map Grid.ofRows
private theorem box30328_15_gram202_right_eq : splitChild? row30328Orientation.signs box30328_15_gram202_run32 0 0 0 5 (172045596350065) true = box30328_15_gram202_right := by decide +kernel

private def box30328_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram202_left.bind (run row30328Orientation.signs 32 0x726176b072a061a9a0b5a672a172917261726072b052a2b1b271b071a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b052a2b1b071a051ba21a1b071b0b2a072a02150))).map Grid.toRows)
private def box30328_15_gram203_run0 : Option (Grid 12) := box30328_15_gram203_run0Rows.map Grid.ofRows
private theorem box30328_15_gram203_run0_eq : (box30328_15_gram202_left.bind (run row30328Orientation.signs 32 0x726176b072a061a9a0b5a672a172917261726072b052a2b1b271b071a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b052a2b1b071a051ba21a1b071b0b2a072a02150)) = box30328_15_gram203_run0 := by decide +kernel

private def box30328_15_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram203_run0.bind (run row30328Orientation.signs 7 0x726176b072a061a9a0b5a672a172))).map Grid.toRows)
private def box30328_15_gram203_run32 : Option (Grid 12) := box30328_15_gram203_run32Rows.map Grid.ofRows
private theorem box30328_15_gram203_run32_eq : (box30328_15_gram203_run0.bind (run row30328Orientation.signs 7 0x726176b072a061a9a0b5a672a172)) = box30328_15_gram203_run32 := by decide +kernel

private theorem box30328_15_gram203_run : box30328_15_gram202_left.bind (run row30328Orientation.signs 39 0x726176b072a061a9a0b5a672a172917261726072b052a2b1b271b071a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b052a2b1b071a051ba21a1b071b0b2a072a02150) = box30328_15_gram203_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x726176b072a061a9a0b5a672a172917261726072b052a2b1b271b071a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b052a2b1b071a051ba21a1b071b0b2a072a02150 box30328_15_gram203_run0_eq (box30328_15_gram203_run32_eq)

def box30328_15_gram203 : Tree 12 := .close 39 0x726176b072a061a9a0b5a672a172917261726072b052a2b1b271b071a051a6b076b0a1b071b097a072a0ba70a270b17092a690a2a672a0726072b052a2b1b071a051ba21a1b071b0b2a072a02150
private theorem box30328_15_gram203_checked : box30328_15_gram203.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram202_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram203_run (by decide +kernel)

private def box30328_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram202_right.bind (run row30328Orientation.signs 32 0x76b0761061a9b0a571a2b0a270a2a672a17260727152a2b1b271b2617261a0517621a6b076b0a1b071b072a061a9a2b5a0b5b1a5b0a571a2917261726072b052a2b172b1a051ba21a6b0a1b071b0b2a072a0a2b5a0b5b1a5b0a597a2a1726072b052a2b1b271a051ba21a1b071b072a0ba502150))).map Grid.toRows)
private def box30328_15_gram204_run0 : Option (Grid 12) := box30328_15_gram204_run0Rows.map Grid.ofRows
private theorem box30328_15_gram204_run0_eq : (box30328_15_gram202_right.bind (run row30328Orientation.signs 32 0x76b0761061a9b0a571a2b0a270a2a672a17260727152a2b1b271b2617261a0517621a6b076b0a1b071b072a061a9a2b5a0b5b1a5b0a571a2917261726072b052a2b172b1a051ba21a6b0a1b071b0b2a072a0a2b5a0b5b1a5b0a597a2a1726072b052a2b1b271a051ba21a1b071b072a0ba502150)) = box30328_15_gram204_run0 := by decide +kernel

private def box30328_15_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram204_run0.bind (run row30328Orientation.signs 26 0x76b0761061a9b0a571a2b0a270a2a672a17260727152a2b1b271b2617261a0517621a6b076b0a1b071b072a061a9a2b5a0b5b1a5))).map Grid.toRows)
private def box30328_15_gram204_run32 : Option (Grid 12) := box30328_15_gram204_run32Rows.map Grid.ofRows
private theorem box30328_15_gram204_run32_eq : (box30328_15_gram204_run0.bind (run row30328Orientation.signs 26 0x76b0761061a9b0a571a2b0a270a2a672a17260727152a2b1b271b2617261a0517621a6b076b0a1b071b072a061a9a2b5a0b5b1a5)) = box30328_15_gram204_run32 := by decide +kernel

private theorem box30328_15_gram204_run : box30328_15_gram202_right.bind (run row30328Orientation.signs 58 0x76b0761061a9b0a571a2b0a270a2a672a17260727152a2b1b271b2617261a0517621a6b076b0a1b071b072a061a9a2b5a0b5b1a5b0a571a2917261726072b052a2b172b1a051ba21a6b0a1b071b0b2a072a0a2b5a0b5b1a5b0a597a2a1726072b052a2b1b271a051ba21a1b071b072a0ba502150) = box30328_15_gram204_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x76b0761061a9b0a571a2b0a270a2a672a17260727152a2b1b271b2617261a0517621a6b076b0a1b071b072a061a9a2b5a0b5b1a5b0a571a2917261726072b052a2b172b1a051ba21a6b0a1b071b0b2a072a0a2b5a0b5b1a5b0a597a2a1726072b052a2b1b271a051ba21a1b071b072a0ba502150 box30328_15_gram204_run0_eq (box30328_15_gram204_run32_eq)

def box30328_15_gram204 : Tree 12 := .close 58 0x76b0761061a9b0a571a2b0a270a2a672a17260727152a2b1b271b2617261a0517621a6b076b0a1b071b072a061a9a2b5a0b5b1a5b0a571a2917261726072b052a2b172b1a051ba21a6b0a1b071b0b2a072a0a2b5a0b5b1a5b0a597a2a1726072b052a2b1b271a051ba21a1b071b072a0ba502150
private theorem box30328_15_gram204_checked : box30328_15_gram204.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram202_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram204_run (by decide +kernel)

def box30328_15_gram202 : Tree 12 := .split 42 0x92a6a072b052b071a051a6b0a1b071b0b2a072a06072b052b071a051ba21a1b071b0b2a0a072b052b271b071a051a1b071b072a072b571a5a072b052a051a1b0b2a072a0b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (172045596350065) box30328_15_gram203 box30328_15_gram204
private theorem box30328_15_gram202_checked : box30328_15_gram202.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram201_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram202_run box30328_15_gram202_left_eq box30328_15_gram202_right_eq box30328_15_gram203_checked box30328_15_gram204_checked

private def box30328_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram201_right.bind (run row30328Orientation.signs 32 0x61a9a67291726172a6b076b0a1b072a0ba70a270b17097a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270a0726072b052b271b071a051a1b071b072a0217092a672b571a5b052b271b071a051a1b072a071a5b0a5a672a072b052a05172a0712072b5a1b5a0b5b2a5ba75))).map Grid.toRows)
private def box30328_15_gram205_run0 : Option (Grid 12) := box30328_15_gram205_run0Rows.map Grid.ofRows
private theorem box30328_15_gram205_run0_eq : (box30328_15_gram201_right.bind (run row30328Orientation.signs 32 0x61a9a67291726172a6b076b0a1b072a0ba70a270b17097a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270a0726072b052b271b071a051a1b071b072a0217092a672b571a5b052b271b071a051a1b072a071a5b0a5a672a072b052a05172a0712072b5a1b5a0b5b2a5ba75)) = box30328_15_gram205_run0 := by decide +kernel

private def box30328_15_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram205_run0.bind (run row30328Orientation.signs 25 0x61a9a67291726172a6b076b0a1b072a0ba70a270b17097a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270))).map Grid.toRows)
private def box30328_15_gram205_run32 : Option (Grid 12) := box30328_15_gram205_run32Rows.map Grid.ofRows
private theorem box30328_15_gram205_run32_eq : (box30328_15_gram205_run0.bind (run row30328Orientation.signs 25 0x61a9a67291726172a6b076b0a1b072a0ba70a270b17097a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270)) = box30328_15_gram205_run32 := by decide +kernel

private theorem box30328_15_gram205_run : box30328_15_gram201_right.bind (run row30328Orientation.signs 57 0x61a9a67291726172a6b076b0a1b072a0ba70a270b17097a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270a0726072b052b271b071a051a1b071b072a0217092a672b571a5b052b271b071a051a1b072a071a5b0a5a672a072b052a05172a0712072b5a1b5a0b5b2a5ba75) = box30328_15_gram205_run32 :=
  run_from_eq row30328Orientation.signs 32 25 0x61a9a67291726172a6b076b0a1b072a0ba70a270b17097a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270a0726072b052b271b071a051a1b071b072a0217092a672b571a5b052b271b071a051a1b072a071a5b0a5a672a072b052a05172a0712072b5a1b5a0b5b2a5ba75 box30328_15_gram205_run0_eq (box30328_15_gram205_run32_eq)

def box30328_15_gram205 : Tree 12 := .close 57 0x61a9a67291726172a6b076b0a1b072a0ba70a270b17097a2a0726072b052b071a051ba2176b0a1b071b0b2a072a0ba70a270a0726072b052b271b071a051a1b071b072a0217092a672b571a5b052b271b071a051a1b072a071a5b0a5a672a072b052a05172a0712072b5a1b5a0b5b2a5ba75
private theorem box30328_15_gram205_checked : box30328_15_gram205.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram201_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram205_run (by decide +kernel)

def box30328_15_gram201 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram202 box30328_15_gram205
private theorem box30328_15_gram201_checked : box30328_15_gram201.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram199_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram201_run box30328_15_gram201_left_eq box30328_15_gram201_right_eq box30328_15_gram202_checked box30328_15_gram205_checked

def box30328_15_gram199 : Tree 12 := .split 6 0x6120a0b5b0a5b052a0512150 0 7 (44820424855727) box30328_15_gram200 box30328_15_gram201
private theorem box30328_15_gram199_checked : box30328_15_gram199.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram198_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram199_run box30328_15_gram199_left_eq box30328_15_gram199_right_eq box30328_15_gram200_checked box30328_15_gram201_checked

private def box30328_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram198_right.bind (run row30328Orientation.signs 3 0xa05161202150))).map Grid.toRows)
private def box30328_15_gram206_run0 : Option (Grid 12) := box30328_15_gram206_run0Rows.map Grid.ofRows
private theorem box30328_15_gram206_run0_eq : (box30328_15_gram198_right.bind (run row30328Orientation.signs 3 0xa05161202150)) = box30328_15_gram206_run0 := by decide +kernel

private theorem box30328_15_gram206_run : box30328_15_gram198_right.bind (run row30328Orientation.signs 3 0xa05161202150) = box30328_15_gram206_run0 :=
  box30328_15_gram206_run0_eq

private def box30328_15_gram206_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram206_run0 0 0 0 7 (44820424855727) false).map Grid.toRows)
private def box30328_15_gram206_left : Option (Grid 12) := box30328_15_gram206_leftRows.map Grid.ofRows
private theorem box30328_15_gram206_left_eq : splitChild? row30328Orientation.signs box30328_15_gram206_run0 0 0 0 7 (44820424855727) false = box30328_15_gram206_left := by decide +kernel

private def box30328_15_gram206_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram206_run0 0 0 0 7 (44820424855727) true).map Grid.toRows)
private def box30328_15_gram206_right : Option (Grid 12) := box30328_15_gram206_rightRows.map Grid.ofRows
private theorem box30328_15_gram206_right_eq : splitChild? row30328Orientation.signs box30328_15_gram206_run0 0 0 0 7 (44820424855727) true = box30328_15_gram206_right := by decide +kernel

private theorem box30328_15_gram207_run : box30328_15_gram206_left.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram206_left :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram206_left

private def box30328_15_gram207_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram206_left 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram207_left : Option (Grid 12) := box30328_15_gram207_leftRows.map Grid.ofRows
private theorem box30328_15_gram207_left_eq : splitChild? row30328Orientation.signs box30328_15_gram206_left 0 0 5 7 (-185025801520688) false = box30328_15_gram207_left := by decide +kernel

private def box30328_15_gram207_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram206_left 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram207_right : Option (Grid 12) := box30328_15_gram207_rightRows.map Grid.ofRows
private theorem box30328_15_gram207_right_eq : splitChild? row30328Orientation.signs box30328_15_gram206_left 0 0 5 7 (-185025801520688) true = box30328_15_gram207_right := by decide +kernel

private def box30328_15_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram207_left.bind (run row30328Orientation.signs 32 0x76b0761061a971a2b0a2a67291726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a0ba70b17021ba92a6b0a290a2a0726072a2b1a0b1b071ba21a6b0a1b071b0b2a072a0b170217092a672b5b0a2a0726072a2b1a0b1b271b071a1b07120721021ba72b571a5b0a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75a17272507150))).map Grid.toRows)
private def box30328_15_gram208_run0 : Option (Grid 12) := box30328_15_gram208_run0Rows.map Grid.ofRows
private theorem box30328_15_gram208_run0_eq : (box30328_15_gram207_left.bind (run row30328Orientation.signs 32 0x76b0761061a971a2b0a2a67291726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a0ba70b17021ba92a6b0a290a2a0726072a2b1a0b1b071ba21a6b0a1b071b0b2a072a0b170217092a672b5b0a2a0726072a2b1a0b1b271b071a1b07120721021ba72b571a5b0a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75a17272507150)) = box30328_15_gram208_run0 := by decide +kernel

private def box30328_15_gram208_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram208_run0.bind (run row30328Orientation.signs 32 0x76b0761061a971a2b0a2a67291726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a0ba70b17021ba92a6b0a290a2a0726072a2b1a0b1b071ba21a6b0a1b071b0b2a072a0b170217092a672b5b0a2a072))).map Grid.toRows)
private def box30328_15_gram208_run32 : Option (Grid 12) := box30328_15_gram208_run32Rows.map Grid.ofRows
private theorem box30328_15_gram208_run32_eq : (box30328_15_gram208_run0.bind (run row30328Orientation.signs 32 0x76b0761061a971a2b0a2a67291726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a0ba70b17021ba92a6b0a290a2a0726072a2b1a0b1b071ba21a6b0a1b071b0b2a072a0b170217092a672b5b0a2a072)) = box30328_15_gram208_run32 := by decide +kernel

private def box30328_15_gram208_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram208_run32.bind (run row30328Orientation.signs 10 0x76b0761061a971a2b0a2a67291726072a2b172b1))).map Grid.toRows)
private def box30328_15_gram208_run64 : Option (Grid 12) := box30328_15_gram208_run64Rows.map Grid.ofRows
private theorem box30328_15_gram208_run64_eq : (box30328_15_gram208_run32.bind (run row30328Orientation.signs 10 0x76b0761061a971a2b0a2a67291726072a2b172b1)) = box30328_15_gram208_run64 := by decide +kernel

private theorem box30328_15_gram208_run : box30328_15_gram207_left.bind (run row30328Orientation.signs 74 0x76b0761061a971a2b0a2a67291726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a0ba70b17021ba92a6b0a290a2a0726072a2b1a0b1b071ba21a6b0a1b071b0b2a072a0b170217092a672b5b0a2a0726072a2b1a0b1b271b071a1b07120721021ba72b571a5b0a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75a17272507150) = box30328_15_gram208_run64 :=
  run_from_eq row30328Orientation.signs 32 42 0x76b0761061a971a2b0a2a67291726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a0ba70b17021ba92a6b0a290a2a0726072a2b1a0b1b071ba21a6b0a1b071b0b2a072a0b170217092a672b5b0a2a0726072a2b1a0b1b271b071a1b07120721021ba72b571a5b0a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75a17272507150 box30328_15_gram208_run0_eq (run_from_eq row30328Orientation.signs 32 10 0x76b0761061a971a2b0a2a67291726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a0ba70b17021ba92a6b0a290a2a0726072a2b1a0b1b071ba21a6b0a1b071b0b2a072a0b170217092a672b5b0a2a072 box30328_15_gram208_run32_eq (box30328_15_gram208_run64_eq))

def box30328_15_gram208 : Tree 12 := .close 74 0x76b0761061a971a2b0a2a67291726072a2b172b1a0b1b071a6b076b0a1b071b097a0b2a072a0ba70b17021ba92a6b0a290a2a0726072a2b1a0b1b071ba21a6b0a1b071b0b2a072a0b170217092a672b5b0a2a0726072a2b1a0b1b271b071a1b07120721021ba72b571a5b0a2a672a172a072b052b271b071a051ba217120721021ba72b5a1b5b2a571a5b0a5ba75a17272507150
private theorem box30328_15_gram208_checked : box30328_15_gram208.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram207_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram208_run (by decide +kernel)

private def box30328_15_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram207_right.bind (run row30328Orientation.signs 32 0x61a9a6729172617272b1b271a6b0a1b0b1a597a271a2a172a07260727152b052a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5a172a072b052b271b071a051ba212170721021ba71a5a172712021ba72b5a1b5b2a571a5b0a5ba75))).map Grid.toRows)
private def box30328_15_gram209_run0 : Option (Grid 12) := box30328_15_gram209_run0Rows.map Grid.ofRows
private theorem box30328_15_gram209_run0_eq : (box30328_15_gram207_right.bind (run row30328Orientation.signs 32 0x61a9a6729172617272b1b271a6b0a1b0b1a597a271a2a172a07260727152b052a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5a172a072b052b271b071a051ba212170721021ba71a5a172712021ba72b5a1b5b2a571a5b0a5ba75)) = box30328_15_gram209_run0 := by decide +kernel

private def box30328_15_gram209_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram209_run0.bind (run row30328Orientation.signs 17 0x61a9a6729172617272b1b271a6b0a1b0b1a597a271a2a172a07260727152b052a2b1))).map Grid.toRows)
private def box30328_15_gram209_run32 : Option (Grid 12) := box30328_15_gram209_run32Rows.map Grid.ofRows
private theorem box30328_15_gram209_run32_eq : (box30328_15_gram209_run0.bind (run row30328Orientation.signs 17 0x61a9a6729172617272b1b271a6b0a1b0b1a597a271a2a172a07260727152b052a2b1)) = box30328_15_gram209_run32 := by decide +kernel

private theorem box30328_15_gram209_run : box30328_15_gram207_right.bind (run row30328Orientation.signs 49 0x61a9a6729172617272b1b271a6b0a1b0b1a597a271a2a172a07260727152b052a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5a172a072b052b271b071a051ba212170721021ba71a5a172712021ba72b5a1b5b2a571a5b0a5ba75) = box30328_15_gram209_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x61a9a6729172617272b1b271a6b0a1b0b1a597a271a2a172a07260727152b052a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5a172a072b052b271b071a051ba212170721021ba71a5a172712021ba72b5a1b5b2a571a5b0a5ba75 box30328_15_gram209_run0_eq (box30328_15_gram209_run32_eq)

def box30328_15_gram209 : Tree 12 := .close 49 0x61a9a6729172617272b1b271a6b0a1b0b1a597a271a2a172a07260727152b052a2b1b271b0717251a051ba21a1b071b0217021ba92a672b571a5a172a072b052b271b071a051ba212170721021ba71a5a172712021ba72b5a1b5b2a571a5b0a5ba75
private theorem box30328_15_gram209_checked : box30328_15_gram209.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram207_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram209_run (by decide +kernel)

def box30328_15_gram207 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram208 box30328_15_gram209
private theorem box30328_15_gram207_checked : box30328_15_gram207.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram206_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram207_run box30328_15_gram207_left_eq box30328_15_gram207_right_eq box30328_15_gram208_checked box30328_15_gram209_checked

private theorem box30328_15_gram210_run : box30328_15_gram206_right.bind (run row30328Orientation.signs 0 0x0) = box30328_15_gram206_right :=
  run_from_zero row30328Orientation.signs 0 box30328_15_gram206_right

private def box30328_15_gram210_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram206_right 0 0 5 7 (-185025801520688) false).map Grid.toRows)
private def box30328_15_gram210_left : Option (Grid 12) := box30328_15_gram210_leftRows.map Grid.ofRows
private theorem box30328_15_gram210_left_eq : splitChild? row30328Orientation.signs box30328_15_gram206_right 0 0 5 7 (-185025801520688) false = box30328_15_gram210_left := by decide +kernel

private def box30328_15_gram210_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram206_right 0 0 5 7 (-185025801520688) true).map Grid.toRows)
private def box30328_15_gram210_right : Option (Grid 12) := box30328_15_gram210_rightRows.map Grid.ofRows
private theorem box30328_15_gram210_right_eq : splitChild? row30328Orientation.signs box30328_15_gram206_right 0 0 5 7 (-185025801520688) true = box30328_15_gram210_right := by decide +kernel

private def box30328_15_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram210_left.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_15_gram211_run0 : Option (Grid 12) := box30328_15_gram211_run0Rows.map Grid.ofRows
private theorem box30328_15_gram211_run0_eq : (box30328_15_gram210_left.bind (run row30328Orientation.signs 1 0x7150)) = box30328_15_gram211_run0 := by decide +kernel

private theorem box30328_15_gram211_run : box30328_15_gram210_left.bind (run row30328Orientation.signs 1 0x7150) = box30328_15_gram211_run0 :=
  box30328_15_gram211_run0_eq

def box30328_15_gram211 : Tree 12 := .close 1 0x7150
private theorem box30328_15_gram211_checked : box30328_15_gram211.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram210_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram211_run (by decide +kernel)

private def box30328_15_gram212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram210_right.bind (run row30328Orientation.signs 32 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051a1b071b0b2a072a072b571a5b0a2a0727152b071a051a1b0b2a072a0712021ba72b5a0b571a5b0a5b0a2a051a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a05121baa1b2b2a121baa1b5ba75))).map Grid.toRows)
private def box30328_15_gram212_run0 : Option (Grid 12) := box30328_15_gram212_run0Rows.map Grid.ofRows
private theorem box30328_15_gram212_run0_eq : (box30328_15_gram210_right.bind (run row30328Orientation.signs 32 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051a1b071b0b2a072a072b571a5b0a2a0727152b071a051a1b0b2a072a0712021ba72b5a0b571a5b0a5b0a2a051a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a05121baa1b2b2a121baa1b5ba75)) = box30328_15_gram212_run0 := by decide +kernel

private def box30328_15_gram212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram212_run0.bind (run row30328Orientation.signs 32 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051a1b071b0b2a072a072b571a5b0a2a0727152b071a051a1b0b2a072a0712021ba72b5a0b571a5b0a5b0a2))).map Grid.toRows)
private def box30328_15_gram212_run32 : Option (Grid 12) := box30328_15_gram212_run32Rows.map Grid.ofRows
private theorem box30328_15_gram212_run32_eq : (box30328_15_gram212_run0.bind (run row30328Orientation.signs 32 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051a1b071b0b2a072a072b571a5b0a2a0727152b071a051a1b0b2a072a0712021ba72b5a0b571a5b0a5b0a2)) = box30328_15_gram212_run32 := by decide +kernel

private def box30328_15_gram212_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram212_run32.bind (run row30328Orientation.signs 21 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052))).map Grid.toRows)
private def box30328_15_gram212_run64 : Option (Grid 12) := box30328_15_gram212_run64Rows.map Grid.ofRows
private theorem box30328_15_gram212_run64_eq : (box30328_15_gram212_run32.bind (run row30328Orientation.signs 21 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052)) = box30328_15_gram212_run64 := by decide +kernel

private theorem box30328_15_gram212_run : box30328_15_gram210_right.bind (run row30328Orientation.signs 85 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051a1b071b0b2a072a072b571a5b0a2a0727152b071a051a1b0b2a072a0712021ba72b5a0b571a5b0a5b0a2a051a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a05121baa1b2b2a121baa1b5ba75) = box30328_15_gram212_run64 :=
  run_from_eq row30328Orientation.signs 32 53 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051a1b071b0b2a072a072b571a5b0a2a0727152b071a051a1b0b2a072a0712021ba72b5a0b571a5b0a5b0a2a051a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a05121baa1b2b2a121baa1b5ba75 box30328_15_gram212_run0_eq (run_from_eq row30328Orientation.signs 32 21 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051a1b071b0b2a072a072b571a5b0a2a0727152b071a051a1b0b2a072a0712021ba72b5a0b571a5b0a5b0a2 box30328_15_gram212_run32_eq (box30328_15_gram212_run64_eq))

private def box30328_15_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram212_run64 0 0 0 5 (195177445712672) false).map Grid.toRows)
private def box30328_15_gram212_left : Option (Grid 12) := box30328_15_gram212_leftRows.map Grid.ofRows
private theorem box30328_15_gram212_left_eq : splitChild? row30328Orientation.signs box30328_15_gram212_run64 0 0 0 5 (195177445712672) false = box30328_15_gram212_left := by decide +kernel

private def box30328_15_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_15_gram212_run64 0 0 0 5 (195177445712672) true).map Grid.toRows)
private def box30328_15_gram212_right : Option (Grid 12) := box30328_15_gram212_rightRows.map Grid.ofRows
private theorem box30328_15_gram212_right_eq : splitChild? row30328Orientation.signs box30328_15_gram212_run64 0 0 0 5 (195177445712672) true = box30328_15_gram212_right := by decide +kernel

private def box30328_15_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram212_left.bind (run row30328Orientation.signs 32 0x762176b072a0716061a9217671a2a672a172a0726072b052b271b0716071b2617261a0517621a6b0a1b071b072a061a9a2b5b1a5a672a17291726172a0726072b052b271b071a051ba21a6b0a1b071b072a0a2b5b1a597a2a172a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a072b052a2b1b0717251a051ba21a1b071b0b2a02150))).map Grid.toRows)
private def box30328_15_gram213_run0 : Option (Grid 12) := box30328_15_gram213_run0Rows.map Grid.ofRows
private theorem box30328_15_gram213_run0_eq : (box30328_15_gram212_left.bind (run row30328Orientation.signs 32 0x762176b072a0716061a9217671a2a672a172a0726072b052b271b0716071b2617261a0517621a6b0a1b071b072a061a9a2b5b1a5a672a17291726172a0726072b052b271b071a051ba21a6b0a1b071b072a0a2b5b1a597a2a172a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a072b052a2b1b0717251a051ba21a1b071b0b2a02150)) = box30328_15_gram213_run0 := by decide +kernel

private def box30328_15_gram213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram213_run0.bind (run row30328Orientation.signs 32 0x762176b072a0716061a9217671a2a672a172a0726072b052b271b0716071b2617261a0517621a6b0a1b071b072a061a9a2b5b1a5a672a17291726172a0726072b052b271b071a051ba21a6b0))).map Grid.toRows)
private def box30328_15_gram213_run32 : Option (Grid 12) := box30328_15_gram213_run32Rows.map Grid.ofRows
private theorem box30328_15_gram213_run32_eq : (box30328_15_gram213_run0.bind (run row30328Orientation.signs 32 0x762176b072a0716061a9217671a2a672a172a0726072b052b271b0716071b2617261a0517621a6b0a1b071b072a061a9a2b5b1a5a672a17291726172a0726072b052b271b071a051ba21a6b0)) = box30328_15_gram213_run32 := by decide +kernel

private def box30328_15_gram213_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram213_run32.bind (run row30328Orientation.signs 6 0x762176b072a0716061a92176))).map Grid.toRows)
private def box30328_15_gram213_run64 : Option (Grid 12) := box30328_15_gram213_run64Rows.map Grid.ofRows
private theorem box30328_15_gram213_run64_eq : (box30328_15_gram213_run32.bind (run row30328Orientation.signs 6 0x762176b072a0716061a92176)) = box30328_15_gram213_run64 := by decide +kernel

private theorem box30328_15_gram213_run : box30328_15_gram212_left.bind (run row30328Orientation.signs 70 0x762176b072a0716061a9217671a2a672a172a0726072b052b271b0716071b2617261a0517621a6b0a1b071b072a061a9a2b5b1a5a672a17291726172a0726072b052b271b071a051ba21a6b0a1b071b072a0a2b5b1a597a2a172a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a072b052a2b1b0717251a051ba21a1b071b0b2a02150) = box30328_15_gram213_run64 :=
  run_from_eq row30328Orientation.signs 32 38 0x762176b072a0716061a9217671a2a672a172a0726072b052b271b0716071b2617261a0517621a6b0a1b071b072a061a9a2b5b1a5a672a17291726172a0726072b052b271b071a051ba21a6b0a1b071b072a0a2b5b1a597a2a172a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a072b052a2b1b0717251a051ba21a1b071b0b2a02150 box30328_15_gram213_run0_eq (run_from_eq row30328Orientation.signs 32 6 0x762176b072a0716061a9217671a2a672a172a0726072b052b271b0716071b2617261a0517621a6b0a1b071b072a061a9a2b5b1a5a672a17291726172a0726072b052b271b071a051ba21a6b0 box30328_15_gram213_run32_eq (box30328_15_gram213_run64_eq))

def box30328_15_gram213 : Tree 12 := .close 70 0x762176b072a0716061a9217671a2a672a172a0726072b052b271b0716071b2617261a0517621a6b0a1b071b072a061a9a2b5b1a5a672a17291726172a0726072b052b271b071a051ba21a6b0a1b071b072a0a2b5b1a597a2a172a0726072b052b271b071a051ba21a1b071b072a092a6a2b5b1a5a672a072b052a2b1b0717251a051ba21a1b071b0b2a02150
private theorem box30328_15_gram213_checked : box30328_15_gram213.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram212_left = true :=
  Tree.checkToFrom_close_eq box30328_15_gram213_run (by decide +kernel)

private def box30328_15_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram212_right.bind (run row30328Orientation.signs 32 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b310531021ba63b8a8b731b782b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17261726072715272b1a0b1b2717251ba21a6b0a1b063703270317092a6a2b5a0b5b1a5b0a56372a17260727152b052a2b1b2717251a051ba213270b310531021bab1a5b0a5a17231727152a2b17251ba21537032702150))).map Grid.toRows)
private def box30328_15_gram214_run0 : Option (Grid 12) := box30328_15_gram214_run0Rows.map Grid.ofRows
private theorem box30328_15_gram214_run0_eq : (box30328_15_gram212_right.bind (run row30328Orientation.signs 32 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b310531021ba63b8a8b731b782b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17261726072715272b1a0b1b2717251ba21a6b0a1b063703270317092a6a2b5a0b5b1a5b0a56372a17260727152b052a2b1b2717251a051ba213270b310531021bab1a5b0a5a17231727152a2b17251ba21537032702150)) = box30328_15_gram214_run0 := by decide +kernel

private def box30328_15_gram214_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram214_run0.bind (run row30328Orientation.signs 32 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b310531021ba63b8a8b731b782b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17261726072715272b1a0b1b2717251ba21a6b0a1b06370))).map Grid.toRows)
private def box30328_15_gram214_run32 : Option (Grid 12) := box30328_15_gram214_run32Rows.map Grid.ofRows
private theorem box30328_15_gram214_run32_eq : (box30328_15_gram214_run0.bind (run row30328Orientation.signs 32 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b310531021ba63b8a8b731b782b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17261726072715272b1a0b1b2717251ba21a6b0a1b06370)) = box30328_15_gram214_run32 := by decide +kernel

private def box30328_15_gram214_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram214_run32.bind (run row30328Orientation.signs 32 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b3105310))).map Grid.toRows)
private def box30328_15_gram214_run64 : Option (Grid 12) := box30328_15_gram214_run64Rows.map Grid.ofRows
private theorem box30328_15_gram214_run64_eq : (box30328_15_gram214_run32.bind (run row30328Orientation.signs 32 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b3105310)) = box30328_15_gram214_run64 := by decide +kernel

private def box30328_15_gram214_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram214_run64.bind (run row30328Orientation.signs 32 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b0))).map Grid.toRows)
private def box30328_15_gram214_run96 : Option (Grid 12) := box30328_15_gram214_run96Rows.map Grid.ofRows
private theorem box30328_15_gram214_run96_eq : (box30328_15_gram214_run64.bind (run row30328Orientation.signs 32 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b0)) = box30328_15_gram214_run96 := by decide +kernel

private def box30328_15_gram214_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_15_gram214_run96.bind (run row30328Orientation.signs 22 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a032703170))).map Grid.toRows)
private def box30328_15_gram214_run128 : Option (Grid 12) := box30328_15_gram214_run128Rows.map Grid.ofRows
private theorem box30328_15_gram214_run128_eq : (box30328_15_gram214_run96.bind (run row30328Orientation.signs 22 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a032703170)) = box30328_15_gram214_run128 := by decide +kernel

private theorem box30328_15_gram214_run : box30328_15_gram212_right.bind (run row30328Orientation.signs 150 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b310531021ba63b8a8b731b782b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17261726072715272b1a0b1b2717251ba21a6b0a1b063703270317092a6a2b5a0b5b1a5b0a56372a17260727152b052a2b1b2717251a051ba213270b310531021bab1a5b0a5a17231727152a2b17251ba21537032702150) = box30328_15_gram214_run128 :=
  run_from_eq row30328Orientation.signs 32 118 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b310531021ba63b8a8b731b782b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17261726072715272b1a0b1b2717251ba21a6b0a1b063703270317092a6a2b5a0b5b1a5b0a56372a17260727152b052a2b1b2717251a051ba213270b310531021bab1a5b0a5a17231727152a2b17251ba21537032702150 box30328_15_gram214_run0_eq (run_from_eq row30328Orientation.signs 32 86 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b310531021ba63b8a8b731b782b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17261726072715272b1a0b1b2717251ba21a6b0a1b06370 box30328_15_gram214_run32_eq (run_from_eq row30328Orientation.signs 32 54 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b3105310 box30328_15_gram214_run64_eq (run_from_eq row30328Orientation.signs 32 22 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b0 box30328_15_gram214_run96_eq (box30328_15_gram214_run128_eq))))

def box30328_15_gram214 : Tree 12 := .close 150 0x6184867387a281a26372a17261727152a832a2b172b1b271b261726172516431a8217621a1b072a0327031707160316061a963b882b631762176a2b5a0b5b1a5b0a58194a8538653b3a271a2b0a2a6726572a372a17291728172617260727152a0b172617251ba21a6b0a1b071b0b2a021ba61a963b8a2b5a0b5b1a5b0a58753865397a2b3a271a2b0a2a672a3729172607272b1a0b17251ba21a6b0a1b0b2a082a0637032706520b310531021ba63b8a8b731b782b692a6a2b5a0b5b1a5b0a586738073a853875397a2b3a271a2b0a2a672a372a17261726072715272b1a0b1b2717251ba21a6b0a1b063703270317092a6a2b5a0b5b1a5b0a56372a17260727152b052a2b1b2717251a051ba213270b310531021bab1a5b0a5a17231727152a2b17251ba21537032702150
private theorem box30328_15_gram214_checked : box30328_15_gram214.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram212_right = true :=
  Tree.checkToFrom_close_eq box30328_15_gram214_run (by decide +kernel)

def box30328_15_gram212 : Tree 12 := .split 85 0xa072b052b071a051ba21a1b071b0b2a072a021baa072b052b071a051ba21a1b071b0b2a072a0a072b052b071a051ba21a1b071b0b2a072a0b0a2a072b071a051a1b071b0b2a072a072b571a5b0a2a0727152b071a051a1b0b2a072a0712021ba72b5a0b571a5b0a5b0a2a051a1b0b2a0a0b5b0a5b0a2a0b1a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052a051a1b0b2a0a0b5b0a5b052b2a1a05121baa1b2b2a121baa1b5ba75 0 5 (195177445712672) box30328_15_gram213 box30328_15_gram214
private theorem box30328_15_gram212_checked : box30328_15_gram212.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram210_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram212_run box30328_15_gram212_left_eq box30328_15_gram212_right_eq box30328_15_gram213_checked box30328_15_gram214_checked

def box30328_15_gram210 : Tree 12 := .split 0 0x0 5 7 (-185025801520688) box30328_15_gram211 box30328_15_gram212
private theorem box30328_15_gram210_checked : box30328_15_gram210.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram206_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram210_run box30328_15_gram210_left_eq box30328_15_gram210_right_eq box30328_15_gram211_checked box30328_15_gram212_checked

def box30328_15_gram206 : Tree 12 := .split 3 0xa05161202150 0 7 (44820424855727) box30328_15_gram207 box30328_15_gram210
private theorem box30328_15_gram206_checked : box30328_15_gram206.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram198_right = true :=
  Tree.checkToFrom_split_eq box30328_15_gram206_run box30328_15_gram206_left_eq box30328_15_gram206_right_eq box30328_15_gram207_checked box30328_15_gram210_checked

def box30328_15_gram198 : Tree 12 := .split 5 0x71a572b5a1b5b2a5ba75 0 5 (183611521031369) box30328_15_gram199 box30328_15_gram206
theorem box30328_15_gram198_checked : box30328_15_gram198.checkToFrom row30328Orientation.signs (fun _ => false) box30328_15_gram197_left = true :=
  Tree.checkToFrom_split_eq box30328_15_gram198_run box30328_15_gram198_left_eq box30328_15_gram198_right_eq box30328_15_gram199_checked box30328_15_gram206_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
