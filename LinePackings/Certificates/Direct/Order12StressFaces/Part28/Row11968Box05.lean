module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11968Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 11968 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box11968_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row11968Pattern row11968Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box11968_5_start : Option (Grid 12) := box11968_5_startRows.map Grid.ofRows
private theorem box11968_5_start_eq : (some (angleStart row11968Pattern row11968Cuts (205635062673177, 206004498580110))) = box11968_5_start := by decide +kernel

private def box11968_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_start.bind (run row11968Orientation.signs 15 0x613021303276b263b372763260323276b263763232766592976276323270))).map Grid.toRows)
private def box11968_5_gram0_run0 : Option (Grid 12) := box11968_5_gram0_run0Rows.map Grid.ofRows
private theorem box11968_5_gram0_run0_eq : (box11968_5_start.bind (run row11968Orientation.signs 15 0x613021303276b263b372763260323276b263763232766592976276323270)) = box11968_5_gram0_run0 := by decide +kernel

private theorem box11968_5_gram0_run : box11968_5_start.bind (run row11968Orientation.signs 15 0x613021303276b263b372763260323276b263763232766592976276323270) = box11968_5_gram0_run0 :=
  box11968_5_gram0_run0_eq

private def box11968_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram0_run0 0 0 5 11 (-111070772519927) false).map Grid.toRows)
private def box11968_5_gram0_left : Option (Grid 12) := box11968_5_gram0_leftRows.map Grid.ofRows
private theorem box11968_5_gram0_left_eq : splitChild? row11968Orientation.signs box11968_5_gram0_run0 0 0 5 11 (-111070772519927) false = box11968_5_gram0_left := by decide +kernel

private def box11968_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram0_run0 0 0 5 11 (-111070772519927) true).map Grid.toRows)
private def box11968_5_gram0_right : Option (Grid 12) := box11968_5_gram0_rightRows.map Grid.ofRows
private theorem box11968_5_gram0_right_eq : splitChild? row11968Orientation.signs box11968_5_gram0_run0 0 0 5 11 (-111070772519927) true = box11968_5_gram0_right := by decide +kernel

private def box11968_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram0_left.bind (run row11968Orientation.signs 4 0x53b7b59665b853b8))).map Grid.toRows)
private def box11968_5_gram1_run0 : Option (Grid 12) := box11968_5_gram1_run0Rows.map Grid.ofRows
private theorem box11968_5_gram1_run0_eq : (box11968_5_gram0_left.bind (run row11968Orientation.signs 4 0x53b7b59665b853b8)) = box11968_5_gram1_run0 := by decide +kernel

private theorem box11968_5_gram1_run : box11968_5_gram0_left.bind (run row11968Orientation.signs 4 0x53b7b59665b853b8) = box11968_5_gram1_run0 :=
  box11968_5_gram1_run0_eq

private def box11968_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram1_run0 0 0 5 6 (93553153180097) false).map Grid.toRows)
private def box11968_5_gram1_left : Option (Grid 12) := box11968_5_gram1_leftRows.map Grid.ofRows
private theorem box11968_5_gram1_left_eq : splitChild? row11968Orientation.signs box11968_5_gram1_run0 0 0 5 6 (93553153180097) false = box11968_5_gram1_left := by decide +kernel

private def box11968_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram1_run0 0 0 5 6 (93553153180097) true).map Grid.toRows)
private def box11968_5_gram1_right : Option (Grid 12) := box11968_5_gram1_rightRows.map Grid.ofRows
private theorem box11968_5_gram1_right_eq : splitChild? row11968Orientation.signs box11968_5_gram1_run0 0 0 5 6 (93553153180097) true = box11968_5_gram1_right := by decide +kernel

private def box11968_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram1_left.bind (run row11968Orientation.signs 32 0x9365b130639853b75386b085b3759365b263b063b37261726398609853b7219793659783b263b3729052873290316398917251202197b596958693658265a1949783b263659291725062973287322130639853869286328593658265))).map Grid.toRows)
private def box11968_5_gram2_run0 : Option (Grid 12) := box11968_5_gram2_run0Rows.map Grid.ofRows
private theorem box11968_5_gram2_run0_eq : (box11968_5_gram1_left.bind (run row11968Orientation.signs 32 0x9365b130639853b75386b085b3759365b263b063b37261726398609853b7219793659783b263b3729052873290316398917251202197b596958693658265a1949783b263659291725062973287322130639853869286328593658265)) = box11968_5_gram2_run0 := by decide +kernel

private def box11968_5_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram2_run0.bind (run row11968Orientation.signs 14 0x9365b130639853b75386b085b3759365b263b063b372617263986098))).map Grid.toRows)
private def box11968_5_gram2_run32 : Option (Grid 12) := box11968_5_gram2_run32Rows.map Grid.ofRows
private theorem box11968_5_gram2_run32_eq : (box11968_5_gram2_run0.bind (run row11968Orientation.signs 14 0x9365b130639853b75386b085b3759365b263b063b372617263986098)) = box11968_5_gram2_run32 := by decide +kernel

private theorem box11968_5_gram2_run : box11968_5_gram1_left.bind (run row11968Orientation.signs 46 0x9365b130639853b75386b085b3759365b263b063b37261726398609853b7219793659783b263b3729052873290316398917251202197b596958693658265a1949783b263659291725062973287322130639853869286328593658265) = box11968_5_gram2_run32 :=
  run_from_eq row11968Orientation.signs 32 14 0x9365b130639853b75386b085b3759365b263b063b37261726398609853b7219793659783b263b3729052873290316398917251202197b596958693658265a1949783b263659291725062973287322130639853869286328593658265 box11968_5_gram2_run0_eq (box11968_5_gram2_run32_eq)

private def box11968_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram2_run32 0 0 5 11 (-142093130736664) false).map Grid.toRows)
private def box11968_5_gram2_left : Option (Grid 12) := box11968_5_gram2_leftRows.map Grid.ofRows
private theorem box11968_5_gram2_left_eq : splitChild? row11968Orientation.signs box11968_5_gram2_run32 0 0 5 11 (-142093130736664) false = box11968_5_gram2_left := by decide +kernel

private def box11968_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram2_run32 0 0 5 11 (-142093130736664) true).map Grid.toRows)
private def box11968_5_gram2_right : Option (Grid 12) := box11968_5_gram2_rightRows.map Grid.ofRows
private theorem box11968_5_gram2_right_eq : splitChild? row11968Orientation.signs box11968_5_gram2_run32 0 0 5 11 (-142093130736664) true = box11968_5_gram2_right := by decide +kernel

private def box11968_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram2_left.bind (run row11968Orientation.signs 9 0xa194a972a172972121303286a7b5a2b582b5))).map Grid.toRows)
private def box11968_5_gram3_run0 : Option (Grid 12) := box11968_5_gram3_run0Rows.map Grid.ofRows
private theorem box11968_5_gram3_run0_eq : (box11968_5_gram2_left.bind (run row11968Orientation.signs 9 0xa194a972a172972121303286a7b5a2b582b5)) = box11968_5_gram3_run0 := by decide +kernel

private theorem box11968_5_gram3_run : box11968_5_gram2_left.bind (run row11968Orientation.signs 9 0xa194a972a172972121303286a7b5a2b582b5) = box11968_5_gram3_run0 :=
  box11968_5_gram3_run0_eq

def box11968_5_gram3 : Tree 12 := .close 9 0xa194a972a172972121303286a7b5a2b582b5
private theorem box11968_5_gram3_checked : box11968_5_gram3.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box11968_5_gram3_run (by decide +kernel)

private def box11968_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram2_right.bind (run row11968Orientation.signs 32 0x51ba51b7b1a5a1945163b132a1325132a941a3b8639853b75386b276a975b375a3759365b372a172917276322130639853b721975386a7b5a2b532859783b263b372))).map Grid.toRows)
private def box11968_5_gram4_run0 : Option (Grid 12) := box11968_5_gram4_run0Rows.map Grid.ofRows
private theorem box11968_5_gram4_run0_eq : (box11968_5_gram2_right.bind (run row11968Orientation.signs 32 0x51ba51b7b1a5a1945163b132a1325132a941a3b8639853b75386b276a975b375a3759365b372a172917276322130639853b721975386a7b5a2b532859783b263b372)) = box11968_5_gram4_run0 := by decide +kernel

private def box11968_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram4_run0.bind (run row11968Orientation.signs 1 0x51ba))).map Grid.toRows)
private def box11968_5_gram4_run32 : Option (Grid 12) := box11968_5_gram4_run32Rows.map Grid.ofRows
private theorem box11968_5_gram4_run32_eq : (box11968_5_gram4_run0.bind (run row11968Orientation.signs 1 0x51ba)) = box11968_5_gram4_run32 := by decide +kernel

private theorem box11968_5_gram4_run : box11968_5_gram2_right.bind (run row11968Orientation.signs 33 0x51ba51b7b1a5a1945163b132a1325132a941a3b8639853b75386b276a975b375a3759365b372a172917276322130639853b721975386a7b5a2b532859783b263b372) = box11968_5_gram4_run32 :=
  run_from_eq row11968Orientation.signs 32 1 0x51ba51b7b1a5a1945163b132a1325132a941a3b8639853b75386b276a975b375a3759365b372a172917276322130639853b721975386a7b5a2b532859783b263b372 box11968_5_gram4_run0_eq (box11968_5_gram4_run32_eq)

def box11968_5_gram4 : Tree 12 := .close 33 0x51ba51b7b1a5a1945163b132a1325132a941a3b8639853b75386b276a975b375a3759365b372a172917276322130639853b721975386a7b5a2b532859783b263b372
private theorem box11968_5_gram4_checked : box11968_5_gram4.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box11968_5_gram4_run (by decide +kernel)

def box11968_5_gram2 : Tree 12 := .split 46 0x9365b130639853b75386b085b3759365b263b063b37261726398609853b7219793659783b263b3729052873290316398917251202197b596958693658265a1949783b263659291725062973287322130639853869286328593658265 5 11 (-142093130736664) box11968_5_gram3 box11968_5_gram4
private theorem box11968_5_gram2_checked : box11968_5_gram2.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box11968_5_gram2_run box11968_5_gram2_left_eq box11968_5_gram2_right_eq box11968_5_gram3_checked box11968_5_gram4_checked

private def box11968_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram1_right.bind (run row11968Orientation.signs 20 0x53b8b896b5969586b96565b8b8969586b96565b8b896b5969586b375b96565b8b896b965b5969586))).map Grid.toRows)
private def box11968_5_gram5_run0 : Option (Grid 12) := box11968_5_gram5_run0Rows.map Grid.ofRows
private theorem box11968_5_gram5_run0_eq : (box11968_5_gram1_right.bind (run row11968Orientation.signs 20 0x53b8b896b5969586b96565b8b8969586b96565b8b896b5969586b375b96565b8b896b965b5969586)) = box11968_5_gram5_run0 := by decide +kernel

private theorem box11968_5_gram5_run : box11968_5_gram1_right.bind (run row11968Orientation.signs 20 0x53b8b896b5969586b96565b8b8969586b96565b8b896b5969586b375b96565b8b896b965b5969586) = box11968_5_gram5_run0 :=
  box11968_5_gram5_run0_eq

private def box11968_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram5_run0 0 0 5 6 (115225668305019) false).map Grid.toRows)
private def box11968_5_gram5_left : Option (Grid 12) := box11968_5_gram5_leftRows.map Grid.ofRows
private theorem box11968_5_gram5_left_eq : splitChild? row11968Orientation.signs box11968_5_gram5_run0 0 0 5 6 (115225668305019) false = box11968_5_gram5_left := by decide +kernel

private def box11968_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram5_run0 0 0 5 6 (115225668305019) true).map Grid.toRows)
private def box11968_5_gram5_right : Option (Grid 12) := box11968_5_gram5_rightRows.map Grid.ofRows
private theorem box11968_5_gram5_right_eq : splitChild? row11968Orientation.signs box11968_5_gram5_run0 0 0 5 6 (115225668305019) true = box11968_5_gram5_right := by decide +kernel

private def box11968_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram5_left.bind (run row11968Orientation.signs 32 0x512051ba51b881a72197b896a7b597b587b5b965b1a491a4a19497b2b172a17291725062a952973287322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753))).map Grid.toRows)
private def box11968_5_gram6_run0 : Option (Grid 12) := box11968_5_gram6_run0Rows.map Grid.ofRows
private theorem box11968_5_gram6_run0_eq : (box11968_5_gram5_left.bind (run row11968Orientation.signs 32 0x512051ba51b881a72197b896a7b597b587b5b965b1a491a4a19497b2b172a17291725062a952973287322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753)) = box11968_5_gram6_run0 := by decide +kernel

private def box11968_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram6_run0.bind (run row11968Orientation.signs 7 0x512051ba51b881a72197b896a7b5))).map Grid.toRows)
private def box11968_5_gram6_run32 : Option (Grid 12) := box11968_5_gram6_run32Rows.map Grid.ofRows
private theorem box11968_5_gram6_run32_eq : (box11968_5_gram6_run0.bind (run row11968Orientation.signs 7 0x512051ba51b881a72197b896a7b5)) = box11968_5_gram6_run32 := by decide +kernel

private theorem box11968_5_gram6_run : box11968_5_gram5_left.bind (run row11968Orientation.signs 39 0x512051ba51b881a72197b896a7b597b587b5b965b1a491a4a19497b2b172a17291725062a952973287322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753) = box11968_5_gram6_run32 :=
  run_from_eq row11968Orientation.signs 32 7 0x512051ba51b881a72197b896a7b597b587b5b965b1a491a4a19497b2b172a17291725062a952973287322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753 box11968_5_gram6_run0_eq (box11968_5_gram6_run32_eq)

def box11968_5_gram6 : Tree 12 := .close 39 0x512051ba51b881a72197b896a7b597b587b5b965b1a491a4a19497b2b172a17291725062a952973287322130a2b8b4a8a2b7b896b59695869286a7b572853285b96587659365b2658265b1738753
private theorem box11968_5_gram6_checked : box11968_5_gram6.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box11968_5_gram6_run (by decide +kernel)

private def box11968_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram5_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_5_gram7_run0 : Option (Grid 12) := box11968_5_gram7_run0Rows.map Grid.ofRows
private theorem box11968_5_gram7_run0_eq : (box11968_5_gram5_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_5_gram7_run0 := by decide +kernel

private theorem box11968_5_gram7_run : box11968_5_gram5_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_5_gram7_run0 :=
  box11968_5_gram7_run0_eq

def box11968_5_gram7 : Tree 12 := .close 1 0xb065
private theorem box11968_5_gram7_checked : box11968_5_gram7.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box11968_5_gram7_run (by decide +kernel)

def box11968_5_gram5 : Tree 12 := .split 20 0x53b8b896b5969586b96565b8b8969586b96565b8b896b5969586b375b96565b8b896b965b5969586 5 6 (115225668305019) box11968_5_gram6 box11968_5_gram7
private theorem box11968_5_gram5_checked : box11968_5_gram5.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box11968_5_gram5_run box11968_5_gram5_left_eq box11968_5_gram5_right_eq box11968_5_gram6_checked box11968_5_gram7_checked

def box11968_5_gram1 : Tree 12 := .split 4 0x53b7b59665b853b8 5 6 (93553153180097) box11968_5_gram2 box11968_5_gram5
private theorem box11968_5_gram1_checked : box11968_5_gram1.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box11968_5_gram1_run box11968_5_gram1_left_eq box11968_5_gram1_right_eq box11968_5_gram2_checked box11968_5_gram5_checked

private theorem box11968_5_gram8_run : box11968_5_gram0_right.bind (run row11968Orientation.signs 0 0x0) = box11968_5_gram0_right :=
  run_from_zero row11968Orientation.signs 0 box11968_5_gram0_right

private def box11968_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram0_right 0 0 5 6 (127459561297800) false).map Grid.toRows)
private def box11968_5_gram8_left : Option (Grid 12) := box11968_5_gram8_leftRows.map Grid.ofRows
private theorem box11968_5_gram8_left_eq : splitChild? row11968Orientation.signs box11968_5_gram0_right 0 0 5 6 (127459561297800) false = box11968_5_gram8_left := by decide +kernel

private def box11968_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram0_right 0 0 5 6 (127459561297800) true).map Grid.toRows)
private def box11968_5_gram8_right : Option (Grid 12) := box11968_5_gram8_rightRows.map Grid.ofRows
private theorem box11968_5_gram8_right_eq : splitChild? row11968Orientation.signs box11968_5_gram0_right 0 0 5 6 (127459561297800) true = box11968_5_gram8_right := by decide +kernel

private def box11968_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram8_left.bind (run row11968Orientation.signs 1 0x5362))).map Grid.toRows)
private def box11968_5_gram9_run0 : Option (Grid 12) := box11968_5_gram9_run0Rows.map Grid.ofRows
private theorem box11968_5_gram9_run0_eq : (box11968_5_gram8_left.bind (run row11968Orientation.signs 1 0x5362)) = box11968_5_gram9_run0 := by decide +kernel

private theorem box11968_5_gram9_run : box11968_5_gram8_left.bind (run row11968Orientation.signs 1 0x5362) = box11968_5_gram9_run0 :=
  box11968_5_gram9_run0_eq

private def box11968_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram9_run0 0 0 5 11 (-65027163378807) false).map Grid.toRows)
private def box11968_5_gram9_left : Option (Grid 12) := box11968_5_gram9_leftRows.map Grid.ofRows
private theorem box11968_5_gram9_left_eq : splitChild? row11968Orientation.signs box11968_5_gram9_run0 0 0 5 11 (-65027163378807) false = box11968_5_gram9_left := by decide +kernel

private def box11968_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram9_run0 0 0 5 11 (-65027163378807) true).map Grid.toRows)
private def box11968_5_gram9_right : Option (Grid 12) := box11968_5_gram9_rightRows.map Grid.ofRows
private theorem box11968_5_gram9_right_eq : splitChild? row11968Orientation.signs box11968_5_gram9_run0 0 0 5 11 (-65027163378807) true = box11968_5_gram9_right := by decide +kernel

private theorem box11968_5_gram10_run : box11968_5_gram9_left.bind (run row11968Orientation.signs 0 0x0) = box11968_5_gram9_left :=
  run_from_zero row11968Orientation.signs 0 box11968_5_gram9_left

private def box11968_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram9_left 0 0 5 6 (88187092656645) false).map Grid.toRows)
private def box11968_5_gram10_left : Option (Grid 12) := box11968_5_gram10_leftRows.map Grid.ofRows
private theorem box11968_5_gram10_left_eq : splitChild? row11968Orientation.signs box11968_5_gram9_left 0 0 5 6 (88187092656645) false = box11968_5_gram10_left := by decide +kernel

private def box11968_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram9_left 0 0 5 6 (88187092656645) true).map Grid.toRows)
private def box11968_5_gram10_right : Option (Grid 12) := box11968_5_gram10_rightRows.map Grid.ofRows
private theorem box11968_5_gram10_right_eq : splitChild? row11968Orientation.signs box11968_5_gram9_left 0 0 5 6 (88187092656645) true = box11968_5_gram10_right := by decide +kernel

private def box11968_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram10_left.bind (run row11968Orientation.signs 32 0x632121303210639861972197769572959765617276329721932121306398219795863285936597836592917253629732873221306398538692863286936582655362))).map Grid.toRows)
private def box11968_5_gram11_run0 : Option (Grid 12) := box11968_5_gram11_run0Rows.map Grid.ofRows
private theorem box11968_5_gram11_run0_eq : (box11968_5_gram10_left.bind (run row11968Orientation.signs 32 0x632121303210639861972197769572959765617276329721932121306398219795863285936597836592917253629732873221306398538692863286936582655362)) = box11968_5_gram11_run0 := by decide +kernel

private def box11968_5_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram11_run0.bind (run row11968Orientation.signs 1 0x6321))).map Grid.toRows)
private def box11968_5_gram11_run32 : Option (Grid 12) := box11968_5_gram11_run32Rows.map Grid.ofRows
private theorem box11968_5_gram11_run32_eq : (box11968_5_gram11_run0.bind (run row11968Orientation.signs 1 0x6321)) = box11968_5_gram11_run32 := by decide +kernel

private theorem box11968_5_gram11_run : box11968_5_gram10_left.bind (run row11968Orientation.signs 33 0x632121303210639861972197769572959765617276329721932121306398219795863285936597836592917253629732873221306398538692863286936582655362) = box11968_5_gram11_run32 :=
  run_from_eq row11968Orientation.signs 32 1 0x632121303210639861972197769572959765617276329721932121306398219795863285936597836592917253629732873221306398538692863286936582655362 box11968_5_gram11_run0_eq (box11968_5_gram11_run32_eq)

def box11968_5_gram11 : Tree 12 := .close 33 0x632121303210639861972197769572959765617276329721932121306398219795863285936597836592917253629732873221306398538692863286936582655362
private theorem box11968_5_gram11_checked : box11968_5_gram11.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box11968_5_gram11_run (by decide +kernel)

private def box11968_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram10_right.bind (run row11968Orientation.signs 4 0x8732958653768265))).map Grid.toRows)
private def box11968_5_gram12_run0 : Option (Grid 12) := box11968_5_gram12_run0Rows.map Grid.ofRows
private theorem box11968_5_gram12_run0_eq : (box11968_5_gram10_right.bind (run row11968Orientation.signs 4 0x8732958653768265)) = box11968_5_gram12_run0 := by decide +kernel

private theorem box11968_5_gram12_run : box11968_5_gram10_right.bind (run row11968Orientation.signs 4 0x8732958653768265) = box11968_5_gram12_run0 :=
  box11968_5_gram12_run0_eq

private def box11968_5_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram12_run0 0 0 5 11 (-88048967949367) false).map Grid.toRows)
private def box11968_5_gram12_left : Option (Grid 12) := box11968_5_gram12_leftRows.map Grid.ofRows
private theorem box11968_5_gram12_left_eq : splitChild? row11968Orientation.signs box11968_5_gram12_run0 0 0 5 11 (-88048967949367) false = box11968_5_gram12_left := by decide +kernel

private def box11968_5_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram12_run0 0 0 5 11 (-88048967949367) true).map Grid.toRows)
private def box11968_5_gram12_right : Option (Grid 12) := box11968_5_gram12_rightRows.map Grid.ofRows
private theorem box11968_5_gram12_right_eq : splitChild? row11968Orientation.signs box11968_5_gram12_run0 0 0 5 11 (-88048967949367) true = box11968_5_gram12_right := by decide +kernel

private def box11968_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5))).map Grid.toRows)
private def box11968_5_gram13_run0 : Option (Grid 12) := box11968_5_gram13_run0Rows.map Grid.ofRows
private theorem box11968_5_gram13_run0_eq : (box11968_5_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5)) = box11968_5_gram13_run0 := by decide +kernel

private theorem box11968_5_gram13_run : box11968_5_gram12_left.bind (run row11968Orientation.signs 2 0xa7b5a2b5) = box11968_5_gram13_run0 :=
  box11968_5_gram13_run0_eq

private def box11968_5_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram13_run0 0 0 5 6 (107823326977222) false).map Grid.toRows)
private def box11968_5_gram13_left : Option (Grid 12) := box11968_5_gram13_leftRows.map Grid.ofRows
private theorem box11968_5_gram13_left_eq : splitChild? row11968Orientation.signs box11968_5_gram13_run0 0 0 5 6 (107823326977222) false = box11968_5_gram13_left := by decide +kernel

private def box11968_5_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram13_run0 0 0 5 6 (107823326977222) true).map Grid.toRows)
private def box11968_5_gram13_right : Option (Grid 12) := box11968_5_gram13_rightRows.map Grid.ofRows
private theorem box11968_5_gram13_right_eq : splitChild? row11968Orientation.signs box11968_5_gram13_run0 0 0 5 6 (107823326977222) true = box11968_5_gram13_right := by decide +kernel

private def box11968_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram13_left.bind (run row11968Orientation.signs 26 0x9321213032102197728591a49783a1729172219787b5a2857285a975a87597659732873221309586928632868765936582655362))).map Grid.toRows)
private def box11968_5_gram14_run0 : Option (Grid 12) := box11968_5_gram14_run0Rows.map Grid.ofRows
private theorem box11968_5_gram14_run0_eq : (box11968_5_gram13_left.bind (run row11968Orientation.signs 26 0x9321213032102197728591a49783a1729172219787b5a2857285a975a87597659732873221309586928632868765936582655362)) = box11968_5_gram14_run0 := by decide +kernel

private theorem box11968_5_gram14_run : box11968_5_gram13_left.bind (run row11968Orientation.signs 26 0x9321213032102197728591a49783a1729172219787b5a2857285a975a87597659732873221309586928632868765936582655362) = box11968_5_gram14_run0 :=
  box11968_5_gram14_run0_eq

def box11968_5_gram14 : Tree 12 := .close 26 0x9321213032102197728591a49783a1729172219787b5a2857285a975a87597659732873221309586928632868765936582655362
private theorem box11968_5_gram14_checked : box11968_5_gram14.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram13_left = true :=
  Tree.checkToFrom_close_eq box11968_5_gram14_run (by decide +kernel)

private def box11968_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram13_right.bind (run row11968Orientation.signs 27 0x619881a761a7768591a4a194a172a952a27187b5a2b5a2857285a875a194917297328732a9869586b2869286a6b5a875876593658265))).map Grid.toRows)
private def box11968_5_gram15_run0 : Option (Grid 12) := box11968_5_gram15_run0Rows.map Grid.ofRows
private theorem box11968_5_gram15_run0_eq : (box11968_5_gram13_right.bind (run row11968Orientation.signs 27 0x619881a761a7768591a4a194a172a952a27187b5a2b5a2857285a875a194917297328732a9869586b2869286a6b5a875876593658265)) = box11968_5_gram15_run0 := by decide +kernel

private theorem box11968_5_gram15_run : box11968_5_gram13_right.bind (run row11968Orientation.signs 27 0x619881a761a7768591a4a194a172a952a27187b5a2b5a2857285a875a194917297328732a9869586b2869286a6b5a875876593658265) = box11968_5_gram15_run0 :=
  box11968_5_gram15_run0_eq

def box11968_5_gram15 : Tree 12 := .close 27 0x619881a761a7768591a4a194a172a952a27187b5a2b5a2857285a875a194917297328732a9869586b2869286a6b5a875876593658265
private theorem box11968_5_gram15_checked : box11968_5_gram15.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram13_right = true :=
  Tree.checkToFrom_close_eq box11968_5_gram15_run (by decide +kernel)

def box11968_5_gram13 : Tree 12 := .split 2 0xa7b5a2b5 5 6 (107823326977222) box11968_5_gram14 box11968_5_gram15
private theorem box11968_5_gram13_checked : box11968_5_gram13.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram12_left = true :=
  Tree.checkToFrom_split_eq box11968_5_gram13_run box11968_5_gram13_left_eq box11968_5_gram13_right_eq box11968_5_gram14_checked box11968_5_gram15_checked

private def box11968_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5))).map Grid.toRows)
private def box11968_5_gram16_run0 : Option (Grid 12) := box11968_5_gram16_run0Rows.map Grid.ofRows
private theorem box11968_5_gram16_run0_eq : (box11968_5_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5)) = box11968_5_gram16_run0 := by decide +kernel

private theorem box11968_5_gram16_run : box11968_5_gram12_right.bind (run row11968Orientation.signs 1 0xa7b5) = box11968_5_gram16_run0 :=
  box11968_5_gram16_run0_eq

private def box11968_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram16_run0 0 0 5 6 (107823326977222) false).map Grid.toRows)
private def box11968_5_gram16_left : Option (Grid 12) := box11968_5_gram16_leftRows.map Grid.ofRows
private theorem box11968_5_gram16_left_eq : splitChild? row11968Orientation.signs box11968_5_gram16_run0 0 0 5 6 (107823326977222) false = box11968_5_gram16_left := by decide +kernel

private def box11968_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram16_run0 0 0 5 6 (107823326977222) true).map Grid.toRows)
private def box11968_5_gram16_right : Option (Grid 12) := box11968_5_gram16_rightRows.map Grid.ofRows
private theorem box11968_5_gram16_right_eq : splitChild? row11968Orientation.signs box11968_5_gram16_run0 0 0 5 6 (107823326977222) true = box11968_5_gram16_right := by decide +kernel

private def box11968_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram16_left.bind (run row11968Orientation.signs 27 0x217371a272a1a2712130321021a721977285a19497839172213087b5a975976597328732958692863286a2b5b2858765936582655362))).map Grid.toRows)
private def box11968_5_gram17_run0 : Option (Grid 12) := box11968_5_gram17_run0Rows.map Grid.ofRows
private theorem box11968_5_gram17_run0_eq : (box11968_5_gram16_left.bind (run row11968Orientation.signs 27 0x217371a272a1a2712130321021a721977285a19497839172213087b5a975976597328732958692863286a2b5b2858765936582655362)) = box11968_5_gram17_run0 := by decide +kernel

private theorem box11968_5_gram17_run : box11968_5_gram16_left.bind (run row11968Orientation.signs 27 0x217371a272a1a2712130321021a721977285a19497839172213087b5a975976597328732958692863286a2b5b2858765936582655362) = box11968_5_gram17_run0 :=
  box11968_5_gram17_run0_eq

def box11968_5_gram17 : Tree 12 := .close 27 0x217371a272a1a2712130321021a721977285a19497839172213087b5a975976597328732958692863286a2b5b2858765936582655362
private theorem box11968_5_gram17_checked : box11968_5_gram17.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box11968_5_gram17_run (by decide +kernel)

private def box11968_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram16_right.bind (run row11968Orientation.signs 29 0x61a7619791a4a19491726172a952a652a2719721213032102197978576857285a19487b5a2b5a975917297328732972195869286976593658265))).map Grid.toRows)
private def box11968_5_gram18_run0 : Option (Grid 12) := box11968_5_gram18_run0Rows.map Grid.ofRows
private theorem box11968_5_gram18_run0_eq : (box11968_5_gram16_right.bind (run row11968Orientation.signs 29 0x61a7619791a4a19491726172a952a652a2719721213032102197978576857285a19487b5a2b5a975917297328732972195869286976593658265)) = box11968_5_gram18_run0 := by decide +kernel

private theorem box11968_5_gram18_run : box11968_5_gram16_right.bind (run row11968Orientation.signs 29 0x61a7619791a4a19491726172a952a652a2719721213032102197978576857285a19487b5a2b5a975917297328732972195869286976593658265) = box11968_5_gram18_run0 :=
  box11968_5_gram18_run0_eq

def box11968_5_gram18 : Tree 12 := .close 29 0x61a7619791a4a19491726172a952a652a2719721213032102197978576857285a19487b5a2b5a975917297328732972195869286976593658265
private theorem box11968_5_gram18_checked : box11968_5_gram18.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box11968_5_gram18_run (by decide +kernel)

def box11968_5_gram16 : Tree 12 := .split 1 0xa7b5 5 6 (107823326977222) box11968_5_gram17 box11968_5_gram18
private theorem box11968_5_gram16_checked : box11968_5_gram16.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram12_right = true :=
  Tree.checkToFrom_split_eq box11968_5_gram16_run box11968_5_gram16_left_eq box11968_5_gram16_right_eq box11968_5_gram17_checked box11968_5_gram18_checked

def box11968_5_gram12 : Tree 12 := .split 4 0x8732958653768265 5 11 (-88048967949367) box11968_5_gram13 box11968_5_gram16
private theorem box11968_5_gram12_checked : box11968_5_gram12.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram10_right = true :=
  Tree.checkToFrom_split_eq box11968_5_gram12_run box11968_5_gram12_left_eq box11968_5_gram12_right_eq box11968_5_gram13_checked box11968_5_gram16_checked

def box11968_5_gram10 : Tree 12 := .split 0 0x0 5 6 (88187092656645) box11968_5_gram11 box11968_5_gram12
private theorem box11968_5_gram10_checked : box11968_5_gram10.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram9_left = true :=
  Tree.checkToFrom_split_eq box11968_5_gram10_run box11968_5_gram10_left_eq box11968_5_gram10_right_eq box11968_5_gram11_checked box11968_5_gram12_checked

private def box11968_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram9_right.bind (run row11968Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11968_5_gram19_run0 : Option (Grid 12) := box11968_5_gram19_run0Rows.map Grid.ofRows
private theorem box11968_5_gram19_run0_eq : (box11968_5_gram9_right.bind (run row11968Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11968_5_gram19_run0 := by decide +kernel

private theorem box11968_5_gram19_run : box11968_5_gram9_right.bind (run row11968Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11968_5_gram19_run0 :=
  box11968_5_gram19_run0_eq

def box11968_5_gram19 : Tree 12 := .close 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5
private theorem box11968_5_gram19_checked : box11968_5_gram19.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram9_right = true :=
  Tree.checkToFrom_close_eq box11968_5_gram19_run (by decide +kernel)

def box11968_5_gram9 : Tree 12 := .split 1 0x5362 5 11 (-65027163378807) box11968_5_gram10 box11968_5_gram19
private theorem box11968_5_gram9_checked : box11968_5_gram9.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box11968_5_gram9_run box11968_5_gram9_left_eq box11968_5_gram9_right_eq box11968_5_gram10_checked box11968_5_gram19_checked

private def box11968_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram8_right.bind (run row11968Orientation.signs 1 0x5376))).map Grid.toRows)
private def box11968_5_gram20_run0 : Option (Grid 12) := box11968_5_gram20_run0Rows.map Grid.ofRows
private theorem box11968_5_gram20_run0_eq : (box11968_5_gram8_right.bind (run row11968Orientation.signs 1 0x5376)) = box11968_5_gram20_run0 := by decide +kernel

private theorem box11968_5_gram20_run : box11968_5_gram8_right.bind (run row11968Orientation.signs 1 0x5376) = box11968_5_gram20_run0 :=
  box11968_5_gram20_run0_eq

private def box11968_5_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram20_run0 0 0 5 11 (-65027163378807) false).map Grid.toRows)
private def box11968_5_gram20_left : Option (Grid 12) := box11968_5_gram20_leftRows.map Grid.ofRows
private theorem box11968_5_gram20_left_eq : splitChild? row11968Orientation.signs box11968_5_gram20_run0 0 0 5 11 (-65027163378807) false = box11968_5_gram20_left := by decide +kernel

private def box11968_5_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram20_run0 0 0 5 11 (-65027163378807) true).map Grid.toRows)
private def box11968_5_gram20_right : Option (Grid 12) := box11968_5_gram20_rightRows.map Grid.ofRows
private theorem box11968_5_gram20_right_eq : splitChild? row11968Orientation.signs box11968_5_gram20_run0 0 0 5 11 (-65027163378807) true = box11968_5_gram20_right := by decide +kernel

private theorem box11968_5_gram21_run : box11968_5_gram20_left.bind (run row11968Orientation.signs 0 0x0) = box11968_5_gram20_left :=
  run_from_zero row11968Orientation.signs 0 box11968_5_gram20_left

private def box11968_5_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram20_left 0 0 5 6 (152159250452559) false).map Grid.toRows)
private def box11968_5_gram21_left : Option (Grid 12) := box11968_5_gram21_leftRows.map Grid.ofRows
private theorem box11968_5_gram21_left_eq : splitChild? row11968Orientation.signs box11968_5_gram20_left 0 0 5 6 (152159250452559) false = box11968_5_gram21_left := by decide +kernel

private def box11968_5_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram20_left 0 0 5 6 (152159250452559) true).map Grid.toRows)
private def box11968_5_gram21_right : Option (Grid 12) := box11968_5_gram21_rightRows.map Grid.ofRows
private theorem box11968_5_gram21_right_eq : splitChild? row11968Orientation.signs box11968_5_gram20_left 0 0 5 6 (152159250452559) true = box11968_5_gram21_right := by decide +kernel

private def box11968_5_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram21_left.bind (run row11968Orientation.signs 2 0x92868265))).map Grid.toRows)
private def box11968_5_gram22_run0 : Option (Grid 12) := box11968_5_gram22_run0Rows.map Grid.ofRows
private theorem box11968_5_gram22_run0_eq : (box11968_5_gram21_left.bind (run row11968Orientation.signs 2 0x92868265)) = box11968_5_gram22_run0 := by decide +kernel

private theorem box11968_5_gram22_run : box11968_5_gram21_left.bind (run row11968Orientation.signs 2 0x92868265) = box11968_5_gram22_run0 :=
  box11968_5_gram22_run0_eq

private def box11968_5_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram22_run0 0 0 5 11 (-88018490382001) false).map Grid.toRows)
private def box11968_5_gram22_left : Option (Grid 12) := box11968_5_gram22_leftRows.map Grid.ofRows
private theorem box11968_5_gram22_left_eq : splitChild? row11968Orientation.signs box11968_5_gram22_run0 0 0 5 11 (-88018490382001) false = box11968_5_gram22_left := by decide +kernel

private def box11968_5_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram22_run0 0 0 5 11 (-88018490382001) true).map Grid.toRows)
private def box11968_5_gram22_right : Option (Grid 12) := box11968_5_gram22_rightRows.map Grid.ofRows
private theorem box11968_5_gram22_right_eq : splitChild? row11968Orientation.signs box11968_5_gram22_run0 0 0 5 11 (-88018490382001) true = box11968_5_gram22_right := by decide +kernel

private def box11968_5_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram22_left.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_5_gram23_run0 : Option (Grid 12) := box11968_5_gram23_run0Rows.map Grid.ofRows
private theorem box11968_5_gram23_run0_eq : (box11968_5_gram22_left.bind (run row11968Orientation.signs 1 0xb065)) = box11968_5_gram23_run0 := by decide +kernel

private theorem box11968_5_gram23_run : box11968_5_gram22_left.bind (run row11968Orientation.signs 1 0xb065) = box11968_5_gram23_run0 :=
  box11968_5_gram23_run0_eq

def box11968_5_gram23 : Tree 12 := .close 1 0xb065
private theorem box11968_5_gram23_checked : box11968_5_gram23.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram22_left = true :=
  Tree.checkToFrom_close_eq box11968_5_gram23_run (by decide +kernel)

private def box11968_5_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram22_right.bind (run row11968Orientation.signs 7 0xa194917297b6a986a7b5a6b576b5))).map Grid.toRows)
private def box11968_5_gram24_run0 : Option (Grid 12) := box11968_5_gram24_run0Rows.map Grid.ofRows
private theorem box11968_5_gram24_run0_eq : (box11968_5_gram22_right.bind (run row11968Orientation.signs 7 0xa194917297b6a986a7b5a6b576b5)) = box11968_5_gram24_run0 := by decide +kernel

private theorem box11968_5_gram24_run : box11968_5_gram22_right.bind (run row11968Orientation.signs 7 0xa194917297b6a986a7b5a6b576b5) = box11968_5_gram24_run0 :=
  box11968_5_gram24_run0_eq

private def box11968_5_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram24_run0 0 0 5 6 (139809405875179) false).map Grid.toRows)
private def box11968_5_gram24_left : Option (Grid 12) := box11968_5_gram24_leftRows.map Grid.ofRows
private theorem box11968_5_gram24_left_eq : splitChild? row11968Orientation.signs box11968_5_gram24_run0 0 0 5 6 (139809405875179) false = box11968_5_gram24_left := by decide +kernel

private def box11968_5_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11968Orientation.signs box11968_5_gram24_run0 0 0 5 6 (139809405875179) true).map Grid.toRows)
private def box11968_5_gram24_right : Option (Grid 12) := box11968_5_gram24_rightRows.map Grid.ofRows
private theorem box11968_5_gram24_right_eq : splitChild? row11968Orientation.signs box11968_5_gram24_run0 0 0 5 6 (139809405875179) true = box11968_5_gram24_right := by decide +kernel

private def box11968_5_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram24_left.bind (run row11968Orientation.signs 18 0xa3212130321021a7a2b572a5a194a952a27121309586b286a2863276a285a37582655362))).map Grid.toRows)
private def box11968_5_gram25_run0 : Option (Grid 12) := box11968_5_gram25_run0Rows.map Grid.ofRows
private theorem box11968_5_gram25_run0_eq : (box11968_5_gram24_left.bind (run row11968Orientation.signs 18 0xa3212130321021a7a2b572a5a194a952a27121309586b286a2863276a285a37582655362)) = box11968_5_gram25_run0 := by decide +kernel

private theorem box11968_5_gram25_run : box11968_5_gram24_left.bind (run row11968Orientation.signs 18 0xa3212130321021a7a2b572a5a194a952a27121309586b286a2863276a285a37582655362) = box11968_5_gram25_run0 :=
  box11968_5_gram25_run0_eq

def box11968_5_gram25 : Tree 12 := .close 18 0xa3212130321021a7a2b572a5a194a952a27121309586b286a2863276a285a37582655362
private theorem box11968_5_gram25_checked : box11968_5_gram25.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram24_left = true :=
  Tree.checkToFrom_close_eq box11968_5_gram25_run (by decide +kernel)

private def box11968_5_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram24_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_5_gram26_run0 : Option (Grid 12) := box11968_5_gram26_run0Rows.map Grid.ofRows
private theorem box11968_5_gram26_run0_eq : (box11968_5_gram24_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_5_gram26_run0 := by decide +kernel

private theorem box11968_5_gram26_run : box11968_5_gram24_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_5_gram26_run0 :=
  box11968_5_gram26_run0_eq

def box11968_5_gram26 : Tree 12 := .close 1 0xb065
private theorem box11968_5_gram26_checked : box11968_5_gram26.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram24_right = true :=
  Tree.checkToFrom_close_eq box11968_5_gram26_run (by decide +kernel)

def box11968_5_gram24 : Tree 12 := .split 7 0xa194917297b6a986a7b5a6b576b5 5 6 (139809405875179) box11968_5_gram25 box11968_5_gram26
private theorem box11968_5_gram24_checked : box11968_5_gram24.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram22_right = true :=
  Tree.checkToFrom_split_eq box11968_5_gram24_run box11968_5_gram24_left_eq box11968_5_gram24_right_eq box11968_5_gram25_checked box11968_5_gram26_checked

def box11968_5_gram22 : Tree 12 := .split 2 0x92868265 5 11 (-88018490382001) box11968_5_gram23 box11968_5_gram24
private theorem box11968_5_gram22_checked : box11968_5_gram22.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram21_left = true :=
  Tree.checkToFrom_split_eq box11968_5_gram22_run box11968_5_gram22_left_eq box11968_5_gram22_right_eq box11968_5_gram23_checked box11968_5_gram24_checked

private def box11968_5_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram21_right.bind (run row11968Orientation.signs 1 0xb065))).map Grid.toRows)
private def box11968_5_gram27_run0 : Option (Grid 12) := box11968_5_gram27_run0Rows.map Grid.ofRows
private theorem box11968_5_gram27_run0_eq : (box11968_5_gram21_right.bind (run row11968Orientation.signs 1 0xb065)) = box11968_5_gram27_run0 := by decide +kernel

private theorem box11968_5_gram27_run : box11968_5_gram21_right.bind (run row11968Orientation.signs 1 0xb065) = box11968_5_gram27_run0 :=
  box11968_5_gram27_run0_eq

def box11968_5_gram27 : Tree 12 := .close 1 0xb065
private theorem box11968_5_gram27_checked : box11968_5_gram27.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram21_right = true :=
  Tree.checkToFrom_close_eq box11968_5_gram27_run (by decide +kernel)

def box11968_5_gram21 : Tree 12 := .split 0 0x0 5 6 (152159250452559) box11968_5_gram22 box11968_5_gram27
private theorem box11968_5_gram21_checked : box11968_5_gram21.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram20_left = true :=
  Tree.checkToFrom_split_eq box11968_5_gram21_run box11968_5_gram21_left_eq box11968_5_gram21_right_eq box11968_5_gram22_checked box11968_5_gram27_checked

private def box11968_5_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11968_5_gram20_right.bind (run row11968Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5))).map Grid.toRows)
private def box11968_5_gram28_run0 : Option (Grid 12) := box11968_5_gram28_run0Rows.map Grid.ofRows
private theorem box11968_5_gram28_run0_eq : (box11968_5_gram20_right.bind (run row11968Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5)) = box11968_5_gram28_run0 := by decide +kernel

private theorem box11968_5_gram28_run : box11968_5_gram20_right.bind (run row11968Orientation.signs 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5) = box11968_5_gram28_run0 :=
  box11968_5_gram28_run0_eq

def box11968_5_gram28 : Tree 12 := .close 7 0xa7b5b5a7a7b5b5a7a7b5b5a7a7b5
private theorem box11968_5_gram28_checked : box11968_5_gram28.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram20_right = true :=
  Tree.checkToFrom_close_eq box11968_5_gram28_run (by decide +kernel)

def box11968_5_gram20 : Tree 12 := .split 1 0x5376 5 11 (-65027163378807) box11968_5_gram21 box11968_5_gram28
private theorem box11968_5_gram20_checked : box11968_5_gram20.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box11968_5_gram20_run box11968_5_gram20_left_eq box11968_5_gram20_right_eq box11968_5_gram21_checked box11968_5_gram28_checked

def box11968_5_gram8 : Tree 12 := .split 0 0x0 5 6 (127459561297800) box11968_5_gram9 box11968_5_gram20
private theorem box11968_5_gram8_checked : box11968_5_gram8.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box11968_5_gram8_run box11968_5_gram8_left_eq box11968_5_gram8_right_eq box11968_5_gram9_checked box11968_5_gram20_checked

def box11968_5_gram0 : Tree 12 := .split 15 0x613021303276b263b372763260323276b263763232766592976276323270 5 11 (-111070772519927) box11968_5_gram1 box11968_5_gram8
private theorem box11968_5_gram0_checked : box11968_5_gram0.checkToFrom row11968Orientation.signs (fun _ => false) box11968_5_start = true :=
  Tree.checkToFrom_split_eq box11968_5_gram0_run box11968_5_gram0_left_eq box11968_5_gram0_right_eq box11968_5_gram1_checked box11968_5_gram8_checked

def box11968_5 : CoherenceTree 12 := .box box11968_5_gram0

theorem box11968_5_checked : box11968_5.withAngles row11968Pattern row11968Orientation.signs row11968Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row11968Pattern) (s := row11968Orientation.signs) (cuts := row11968Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box11968_5_gram0)
    box11968_5_start_eq box11968_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
