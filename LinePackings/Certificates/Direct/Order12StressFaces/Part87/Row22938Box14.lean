module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_14_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (208959985835573, 209329421742506)))).map Grid.toRows)
private def box22938_14_start : Option (Grid 12) := box22938_14_startRows.map Grid.ofRows
private theorem box22938_14_start_eq : (some (angleStart row22938Pattern row22938Cuts (208959985835573, 209329421742506))) = box22938_14_start := by decide +kernel

private def box22938_14_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_start.bind (run row22938Orientation.signs 2 0x76b57382))).map Grid.toRows)
private def box22938_14_gram0_run0 : Option (Grid 12) := box22938_14_gram0_run0Rows.map Grid.ofRows
private theorem box22938_14_gram0_run0_eq : (box22938_14_start.bind (run row22938Orientation.signs 2 0x76b57382)) = box22938_14_gram0_run0 := by decide +kernel

private theorem box22938_14_gram0_run : box22938_14_start.bind (run row22938Orientation.signs 2 0x76b57382) = box22938_14_gram0_run0 :=
  box22938_14_gram0_run0_eq

private def box22938_14_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram0_run0 0 0 4 5 (130965085973284) false).map Grid.toRows)
private def box22938_14_gram0_left : Option (Grid 12) := box22938_14_gram0_leftRows.map Grid.ofRows
private theorem box22938_14_gram0_left_eq : splitChild? row22938Orientation.signs box22938_14_gram0_run0 0 0 4 5 (130965085973284) false = box22938_14_gram0_left := by decide +kernel

private def box22938_14_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram0_run0 0 0 4 5 (130965085973284) true).map Grid.toRows)
private def box22938_14_gram0_right : Option (Grid 12) := box22938_14_gram0_rightRows.map Grid.ofRows
private theorem box22938_14_gram0_right_eq : splitChild? row22938Orientation.signs box22938_14_gram0_run0 0 0 4 5 (130965085973284) true = box22938_14_gram0_right := by decide +kernel

private def box22938_14_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram0_left.bind (run row22938Orientation.signs 11 0x85325021923021303210213032102130321095412160))).map Grid.toRows)
private def box22938_14_gram1_run0 : Option (Grid 12) := box22938_14_gram1_run0Rows.map Grid.ofRows
private theorem box22938_14_gram1_run0_eq : (box22938_14_gram0_left.bind (run row22938Orientation.signs 11 0x85325021923021303210213032102130321095412160)) = box22938_14_gram1_run0 := by decide +kernel

private theorem box22938_14_gram1_run : box22938_14_gram0_left.bind (run row22938Orientation.signs 11 0x85325021923021303210213032102130321095412160) = box22938_14_gram1_run0 :=
  box22938_14_gram1_run0_eq

private def box22938_14_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram1_run0 0 0 4 5 (91783019928574) false).map Grid.toRows)
private def box22938_14_gram1_left : Option (Grid 12) := box22938_14_gram1_leftRows.map Grid.ofRows
private theorem box22938_14_gram1_left_eq : splitChild? row22938Orientation.signs box22938_14_gram1_run0 0 0 4 5 (91783019928574) false = box22938_14_gram1_left := by decide +kernel

private def box22938_14_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram1_run0 0 0 4 5 (91783019928574) true).map Grid.toRows)
private def box22938_14_gram1_right : Option (Grid 12) := box22938_14_gram1_rightRows.map Grid.ofRows
private theorem box22938_14_gram1_right_eq : splitChild? row22938Orientation.signs box22938_14_gram1_run0 0 0 4 5 (91783019928574) true = box22938_14_gram1_right := by decide +kernel

private def box22938_14_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram1_left.bind (run row22938Orientation.signs 16 0x43b9b354438253415431b4854285438284324285b87587548451435142518541))).map Grid.toRows)
private def box22938_14_gram2_run0 : Option (Grid 12) := box22938_14_gram2_run0Rows.map Grid.ofRows
private theorem box22938_14_gram2_run0_eq : (box22938_14_gram1_left.bind (run row22938Orientation.signs 16 0x43b9b354438253415431b4854285438284324285b87587548451435142518541)) = box22938_14_gram2_run0 := by decide +kernel

private theorem box22938_14_gram2_run : box22938_14_gram1_left.bind (run row22938Orientation.signs 16 0x43b9b354438253415431b4854285438284324285b87587548451435142518541) = box22938_14_gram2_run0 :=
  box22938_14_gram2_run0_eq

def box22938_14_gram2 : Tree 12 := .close 16 0x43b9b354438253415431b4854285438284324285b87587548451435142518541
private theorem box22938_14_gram2_checked : box22938_14_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram2_run (by decide +kernel)

private theorem box22938_14_gram3_run : box22938_14_gram1_right.bind (run row22938Orientation.signs 0 0x0) = box22938_14_gram1_right :=
  run_from_zero row22938Orientation.signs 0 box22938_14_gram1_right

private def box22938_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram1_right 0 0 0 5 (170471628244525) false).map Grid.toRows)
private def box22938_14_gram3_left : Option (Grid 12) := box22938_14_gram3_leftRows.map Grid.ofRows
private theorem box22938_14_gram3_left_eq : splitChild? row22938Orientation.signs box22938_14_gram1_right 0 0 0 5 (170471628244525) false = box22938_14_gram3_left := by decide +kernel

private def box22938_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram1_right 0 0 0 5 (170471628244525) true).map Grid.toRows)
private def box22938_14_gram3_right : Option (Grid 12) := box22938_14_gram3_rightRows.map Grid.ofRows
private theorem box22938_14_gram3_right_eq : splitChild? row22938Orientation.signs box22938_14_gram1_right 0 0 0 5 (170471628244525) true = box22938_14_gram3_right := by decide +kernel

private def box22938_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram3_left.bind (run row22938Orientation.signs 26 0x95323251923153212160954021305320321092a797b52165615260524051502121609540914021303210a2876052405150212150))).map Grid.toRows)
private def box22938_14_gram4_run0 : Option (Grid 12) := box22938_14_gram4_run0Rows.map Grid.ofRows
private theorem box22938_14_gram4_run0_eq : (box22938_14_gram3_left.bind (run row22938Orientation.signs 26 0x95323251923153212160954021305320321092a797b52165615260524051502121609540914021303210a2876052405150212150)) = box22938_14_gram4_run0 := by decide +kernel

private theorem box22938_14_gram4_run : box22938_14_gram3_left.bind (run row22938Orientation.signs 26 0x95323251923153212160954021305320321092a797b52165615260524051502121609540914021303210a2876052405150212150) = box22938_14_gram4_run0 :=
  box22938_14_gram4_run0_eq

def box22938_14_gram4 : Tree 12 := .close 26 0x95323251923153212160954021305320321092a797b52165615260524051502121609540914021303210a2876052405150212150
private theorem box22938_14_gram4_checked : box22938_14_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram4_run (by decide +kernel)

private def box22938_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram3_right.bind (run row22938Orientation.signs 7 0x3210a28721303210216060524051))).map Grid.toRows)
private def box22938_14_gram5_run0 : Option (Grid 12) := box22938_14_gram5_run0Rows.map Grid.ofRows
private theorem box22938_14_gram5_run0_eq : (box22938_14_gram3_right.bind (run row22938Orientation.signs 7 0x3210a28721303210216060524051)) = box22938_14_gram5_run0 := by decide +kernel

private theorem box22938_14_gram5_run : box22938_14_gram3_right.bind (run row22938Orientation.signs 7 0x3210a28721303210216060524051) = box22938_14_gram5_run0 :=
  box22938_14_gram5_run0_eq

private def box22938_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram5_run0 0 0 4 5 (111374052950929) false).map Grid.toRows)
private def box22938_14_gram5_left : Option (Grid 12) := box22938_14_gram5_leftRows.map Grid.ofRows
private theorem box22938_14_gram5_left_eq : splitChild? row22938Orientation.signs box22938_14_gram5_run0 0 0 4 5 (111374052950929) false = box22938_14_gram5_left := by decide +kernel

private def box22938_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram5_run0 0 0 4 5 (111374052950929) true).map Grid.toRows)
private def box22938_14_gram5_right : Option (Grid 12) := box22938_14_gram5_rightRows.map Grid.ofRows
private theorem box22938_14_gram5_right_eq : splitChild? row22938Orientation.signs box22938_14_gram5_run0 0 0 4 5 (111374052950929) true = box22938_14_gram5_right := by decide +kernel

private def box22938_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram5_left.bind (run row22938Orientation.signs 14 0x952092a797b595829852983292319540914092a797b5405185419540))).map Grid.toRows)
private def box22938_14_gram6_run0 : Option (Grid 12) := box22938_14_gram6_run0Rows.map Grid.ofRows
private theorem box22938_14_gram6_run0_eq : (box22938_14_gram5_left.bind (run row22938Orientation.signs 14 0x952092a797b595829852983292319540914092a797b5405185419540)) = box22938_14_gram6_run0 := by decide +kernel

private theorem box22938_14_gram6_run : box22938_14_gram5_left.bind (run row22938Orientation.signs 14 0x952092a797b595829852983292319540914092a797b5405185419540) = box22938_14_gram6_run0 :=
  box22938_14_gram6_run0_eq

def box22938_14_gram6 : Tree 12 := .close 14 0x952092a797b595829852983292319540914092a797b5405185419540
private theorem box22938_14_gram6_checked : box22938_14_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram6_run (by decide +kernel)

private def box22938_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram5_right.bind (run row22938Orientation.signs 10 0x92a7b375b0757395709597b59541954091404051))).map Grid.toRows)
private def box22938_14_gram7_run0 : Option (Grid 12) := box22938_14_gram7_run0Rows.map Grid.ofRows
private theorem box22938_14_gram7_run0_eq : (box22938_14_gram5_right.bind (run row22938Orientation.signs 10 0x92a7b375b0757395709597b59541954091404051)) = box22938_14_gram7_run0 := by decide +kernel

private theorem box22938_14_gram7_run : box22938_14_gram5_right.bind (run row22938Orientation.signs 10 0x92a7b375b0757395709597b59541954091404051) = box22938_14_gram7_run0 :=
  box22938_14_gram7_run0_eq

private def box22938_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram7_run0 0 0 0 5 (189900524993515) false).map Grid.toRows)
private def box22938_14_gram7_left : Option (Grid 12) := box22938_14_gram7_leftRows.map Grid.ofRows
private theorem box22938_14_gram7_left_eq : splitChild? row22938Orientation.signs box22938_14_gram7_run0 0 0 0 5 (189900524993515) false = box22938_14_gram7_left := by decide +kernel

private def box22938_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram7_run0 0 0 0 5 (189900524993515) true).map Grid.toRows)
private def box22938_14_gram7_right : Option (Grid 12) := box22938_14_gram7_rightRows.map Grid.ofRows
private theorem box22938_14_gram7_right_eq : splitChild? row22938Orientation.signs box22938_14_gram7_run0 0 0 0 5 (189900524993515) true = box22938_14_gram7_right := by decide +kernel

private def box22938_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram7_left.bind (run row22938Orientation.signs 10 0x60b9b065b094b453965260524351923195405310))).map Grid.toRows)
private def box22938_14_gram8_run0 : Option (Grid 12) := box22938_14_gram8_run0Rows.map Grid.ofRows
private theorem box22938_14_gram8_run0_eq : (box22938_14_gram7_left.bind (run row22938Orientation.signs 10 0x60b9b065b094b453965260524351923195405310)) = box22938_14_gram8_run0 := by decide +kernel

private theorem box22938_14_gram8_run : box22938_14_gram7_left.bind (run row22938Orientation.signs 10 0x60b9b065b094b453965260524351923195405310) = box22938_14_gram8_run0 :=
  box22938_14_gram8_run0_eq

def box22938_14_gram8 : Tree 12 := .close 10 0x60b9b065b094b453965260524351923195405310
private theorem box22938_14_gram8_checked : box22938_14_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram8_run (by decide +kernel)

private def box22938_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram7_right.bind (run row22938Orientation.signs 10 0x60b990b6b065b094b45396526052435192315310))).map Grid.toRows)
private def box22938_14_gram9_run0 : Option (Grid 12) := box22938_14_gram9_run0Rows.map Grid.ofRows
private theorem box22938_14_gram9_run0_eq : (box22938_14_gram7_right.bind (run row22938Orientation.signs 10 0x60b990b6b065b094b45396526052435192315310)) = box22938_14_gram9_run0 := by decide +kernel

private theorem box22938_14_gram9_run : box22938_14_gram7_right.bind (run row22938Orientation.signs 10 0x60b990b6b065b094b45396526052435192315310) = box22938_14_gram9_run0 :=
  box22938_14_gram9_run0_eq

def box22938_14_gram9 : Tree 12 := .close 10 0x60b990b6b065b094b45396526052435192315310
private theorem box22938_14_gram9_checked : box22938_14_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram7_right = true :=
  Tree.checkToFrom_close_eq box22938_14_gram9_run (by decide +kernel)

def box22938_14_gram7 : Tree 12 := .split 10 0x92a7b375b0757395709597b59541954091404051 0 5 (189900524993515) box22938_14_gram8 box22938_14_gram9
private theorem box22938_14_gram7_checked : box22938_14_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box22938_14_gram7_run box22938_14_gram7_left_eq box22938_14_gram7_right_eq box22938_14_gram8_checked box22938_14_gram9_checked

def box22938_14_gram5 : Tree 12 := .split 7 0x3210a28721303210216060524051 4 5 (111374052950929) box22938_14_gram6 box22938_14_gram7
private theorem box22938_14_gram5_checked : box22938_14_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box22938_14_gram5_run box22938_14_gram5_left_eq box22938_14_gram5_right_eq box22938_14_gram6_checked box22938_14_gram7_checked

def box22938_14_gram3 : Tree 12 := .split 0 0x0 0 5 (170471628244525) box22938_14_gram4 box22938_14_gram5
private theorem box22938_14_gram3_checked : box22938_14_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_14_gram3_run box22938_14_gram3_left_eq box22938_14_gram3_right_eq box22938_14_gram4_checked box22938_14_gram5_checked

def box22938_14_gram1 : Tree 12 := .split 11 0x85325021923021303210213032102130321095412160 4 5 (91783019928574) box22938_14_gram2 box22938_14_gram3
private theorem box22938_14_gram1_checked : box22938_14_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_14_gram1_run box22938_14_gram1_left_eq box22938_14_gram1_right_eq box22938_14_gram2_checked box22938_14_gram3_checked

private def box22938_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram0_right.bind (run row22938Orientation.signs 12 0x502192302130321061522130321021303210645121602130))).map Grid.toRows)
private def box22938_14_gram10_run0 : Option (Grid 12) := box22938_14_gram10_run0Rows.map Grid.ofRows
private theorem box22938_14_gram10_run0_eq : (box22938_14_gram0_right.bind (run row22938Orientation.signs 12 0x502192302130321061522130321021303210645121602130)) = box22938_14_gram10_run0 := by decide +kernel

private theorem box22938_14_gram10_run : box22938_14_gram0_right.bind (run row22938Orientation.signs 12 0x502192302130321061522130321021303210645121602130) = box22938_14_gram10_run0 :=
  box22938_14_gram10_run0_eq

private def box22938_14_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram10_run0 0 0 4 5 (170147253857895) false).map Grid.toRows)
private def box22938_14_gram10_left : Option (Grid 12) := box22938_14_gram10_leftRows.map Grid.ofRows
private theorem box22938_14_gram10_left_eq : splitChild? row22938Orientation.signs box22938_14_gram10_run0 0 0 4 5 (170147253857895) false = box22938_14_gram10_left := by decide +kernel

private def box22938_14_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram10_run0 0 0 4 5 (170147253857895) true).map Grid.toRows)
private def box22938_14_gram10_right : Option (Grid 12) := box22938_14_gram10_rightRows.map Grid.ofRows
private theorem box22938_14_gram10_right_eq : splitChild? row22938Orientation.signs box22938_14_gram10_run0 0 0 4 5 (170147253857895) true = box22938_14_gram10_right := by decide +kernel

private def box22938_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram10_left.bind (run row22938Orientation.signs 2 0x40519541))).map Grid.toRows)
private def box22938_14_gram11_run0 : Option (Grid 12) := box22938_14_gram11_run0Rows.map Grid.ofRows
private theorem box22938_14_gram11_run0_eq : (box22938_14_gram10_left.bind (run row22938Orientation.signs 2 0x40519541)) = box22938_14_gram11_run0 := by decide +kernel

private theorem box22938_14_gram11_run : box22938_14_gram10_left.bind (run row22938Orientation.signs 2 0x40519541) = box22938_14_gram11_run0 :=
  box22938_14_gram11_run0_eq

private def box22938_14_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram11_run0 0 0 0 5 (170471628244525) false).map Grid.toRows)
private def box22938_14_gram11_left : Option (Grid 12) := box22938_14_gram11_leftRows.map Grid.ofRows
private theorem box22938_14_gram11_left_eq : splitChild? row22938Orientation.signs box22938_14_gram11_run0 0 0 0 5 (170471628244525) false = box22938_14_gram11_left := by decide +kernel

private def box22938_14_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram11_run0 0 0 0 5 (170471628244525) true).map Grid.toRows)
private def box22938_14_gram11_right : Option (Grid 12) := box22938_14_gram11_rightRows.map Grid.ofRows
private theorem box22938_14_gram11_right_eq : splitChild? row22938Orientation.signs box22938_14_gram11_run0 0 0 0 5 (170471628244525) true = box22938_14_gram11_right := by decide +kernel

private def box22938_14_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram11_left.bind (run row22938Orientation.signs 30 0xb395b3656352953232519231532121609540914021305320321092b62165b25361526052502121609640213064205320321060524251405150212150))).map Grid.toRows)
private def box22938_14_gram12_run0 : Option (Grid 12) := box22938_14_gram12_run0Rows.map Grid.ofRows
private theorem box22938_14_gram12_run0_eq : (box22938_14_gram11_left.bind (run row22938Orientation.signs 30 0xb395b3656352953232519231532121609540914021305320321092b62165b25361526052502121609640213064205320321060524251405150212150)) = box22938_14_gram12_run0 := by decide +kernel

private theorem box22938_14_gram12_run : box22938_14_gram11_left.bind (run row22938Orientation.signs 30 0xb395b3656352953232519231532121609540914021305320321092b62165b25361526052502121609640213064205320321060524251405150212150) = box22938_14_gram12_run0 :=
  box22938_14_gram12_run0_eq

def box22938_14_gram12 : Tree 12 := .close 30 0xb395b3656352953232519231532121609540914021305320321092b62165b25361526052502121609640213064205320321060524251405150212150
private theorem box22938_14_gram12_checked : box22938_14_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram11_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram12_run (by decide +kernel)

private def box22938_14_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram11_right.bind (run row22938Orientation.signs 7 0x438242513210a287216060525310))).map Grid.toRows)
private def box22938_14_gram13_run0 : Option (Grid 12) := box22938_14_gram13_run0Rows.map Grid.ofRows
private theorem box22938_14_gram13_run0_eq : (box22938_14_gram11_right.bind (run row22938Orientation.signs 7 0x438242513210a287216060525310)) = box22938_14_gram13_run0 := by decide +kernel

private theorem box22938_14_gram13_run : box22938_14_gram11_right.bind (run row22938Orientation.signs 7 0x438242513210a287216060525310) = box22938_14_gram13_run0 :=
  box22938_14_gram13_run0_eq

private def box22938_14_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram13_run0 0 0 4 5 (150556169915589) false).map Grid.toRows)
private def box22938_14_gram13_left : Option (Grid 12) := box22938_14_gram13_leftRows.map Grid.ofRows
private theorem box22938_14_gram13_left_eq : splitChild? row22938Orientation.signs box22938_14_gram13_run0 0 0 4 5 (150556169915589) false = box22938_14_gram13_left := by decide +kernel

private def box22938_14_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram13_run0 0 0 4 5 (150556169915589) true).map Grid.toRows)
private def box22938_14_gram13_right : Option (Grid 12) := box22938_14_gram13_rightRows.map Grid.ofRows
private theorem box22938_14_gram13_right_eq : splitChild? row22938Orientation.signs box22938_14_gram13_run0 0 0 4 5 (150556169915589) true = box22938_14_gram13_right := by decide +kernel

private def box22938_14_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram13_left.bind (run row22938Orientation.signs 18 0x972092a797b570959052952092a797b59541954092409140925342534351425140519540))).map Grid.toRows)
private def box22938_14_gram14_run0 : Option (Grid 12) := box22938_14_gram14_run0Rows.map Grid.ofRows
private theorem box22938_14_gram14_run0_eq : (box22938_14_gram13_left.bind (run row22938Orientation.signs 18 0x972092a797b570959052952092a797b59541954092409140925342534351425140519540)) = box22938_14_gram14_run0 := by decide +kernel

private theorem box22938_14_gram14_run : box22938_14_gram13_left.bind (run row22938Orientation.signs 18 0x972092a797b570959052952092a797b59541954092409140925342534351425140519540) = box22938_14_gram14_run0 :=
  box22938_14_gram14_run0_eq

def box22938_14_gram14 : Tree 12 := .close 18 0x972092a797b570959052952092a797b59541954092409140925342534351425140519540
private theorem box22938_14_gram14_checked : box22938_14_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram13_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram14_run (by decide +kernel)

private def box22938_14_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram13_right.bind (run row22938Orientation.signs 1 0x6451))).map Grid.toRows)
private def box22938_14_gram15_run0 : Option (Grid 12) := box22938_14_gram15_run0Rows.map Grid.ofRows
private theorem box22938_14_gram15_run0_eq : (box22938_14_gram13_right.bind (run row22938Orientation.signs 1 0x6451)) = box22938_14_gram15_run0 := by decide +kernel

private theorem box22938_14_gram15_run : box22938_14_gram13_right.bind (run row22938Orientation.signs 1 0x6451) = box22938_14_gram15_run0 :=
  box22938_14_gram15_run0_eq

private def box22938_14_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram15_run0 0 0 0 5 (189900524993515) false).map Grid.toRows)
private def box22938_14_gram15_left : Option (Grid 12) := box22938_14_gram15_leftRows.map Grid.ofRows
private theorem box22938_14_gram15_left_eq : splitChild? row22938Orientation.signs box22938_14_gram15_run0 0 0 0 5 (189900524993515) false = box22938_14_gram15_left := by decide +kernel

private def box22938_14_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram15_run0 0 0 0 5 (189900524993515) true).map Grid.toRows)
private def box22938_14_gram15_right : Option (Grid 12) := box22938_14_gram15_rightRows.map Grid.ofRows
private theorem box22938_14_gram15_right_eq : splitChild? row22938Orientation.signs box22938_14_gram15_run0 0 0 0 5 (189900524993515) true = box22938_14_gram15_right := by decide +kernel

private def box22938_14_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram15_left.bind (run row22938Orientation.signs 22 0x90b6b076709576929672923196402130321092a797b59541216021303210b065914360524351405121505310))).map Grid.toRows)
private def box22938_14_gram16_run0 : Option (Grid 12) := box22938_14_gram16_run0Rows.map Grid.ofRows
private theorem box22938_14_gram16_run0_eq : (box22938_14_gram15_left.bind (run row22938Orientation.signs 22 0x90b6b076709576929672923196402130321092a797b59541216021303210b065914360524351405121505310)) = box22938_14_gram16_run0 := by decide +kernel

private theorem box22938_14_gram16_run : box22938_14_gram15_left.bind (run row22938Orientation.signs 22 0x90b6b076709576929672923196402130321092a797b59541216021303210b065914360524351405121505310) = box22938_14_gram16_run0 :=
  box22938_14_gram16_run0_eq

def box22938_14_gram16 : Tree 12 := .close 22 0x90b6b076709576929672923196402130321092a797b59541216021303210b065914360524351405121505310
private theorem box22938_14_gram16_checked : box22938_14_gram16.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram15_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram16_run (by decide +kernel)

private def box22938_14_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram15_right.bind (run row22938Orientation.signs 16 0x509290529541952092a797b59543914390434351954192319150215095405310))).map Grid.toRows)
private def box22938_14_gram17_run0 : Option (Grid 12) := box22938_14_gram17_run0Rows.map Grid.ofRows
private theorem box22938_14_gram17_run0_eq : (box22938_14_gram15_right.bind (run row22938Orientation.signs 16 0x509290529541952092a797b59543914390434351954192319150215095405310)) = box22938_14_gram17_run0 := by decide +kernel

private theorem box22938_14_gram17_run : box22938_14_gram15_right.bind (run row22938Orientation.signs 16 0x509290529541952092a797b59543914390434351954192319150215095405310) = box22938_14_gram17_run0 :=
  box22938_14_gram17_run0_eq

def box22938_14_gram17 : Tree 12 := .close 16 0x509290529541952092a797b59543914390434351954192319150215095405310
private theorem box22938_14_gram17_checked : box22938_14_gram17.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram15_right = true :=
  Tree.checkToFrom_close_eq box22938_14_gram17_run (by decide +kernel)

def box22938_14_gram15 : Tree 12 := .split 1 0x6451 0 5 (189900524993515) box22938_14_gram16 box22938_14_gram17
private theorem box22938_14_gram15_checked : box22938_14_gram15.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram13_right = true :=
  Tree.checkToFrom_split_eq box22938_14_gram15_run box22938_14_gram15_left_eq box22938_14_gram15_right_eq box22938_14_gram16_checked box22938_14_gram17_checked

def box22938_14_gram13 : Tree 12 := .split 7 0x438242513210a287216060525310 4 5 (150556169915589) box22938_14_gram14 box22938_14_gram15
private theorem box22938_14_gram13_checked : box22938_14_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram11_right = true :=
  Tree.checkToFrom_split_eq box22938_14_gram13_run box22938_14_gram13_left_eq box22938_14_gram13_right_eq box22938_14_gram14_checked box22938_14_gram15_checked

def box22938_14_gram11 : Tree 12 := .split 2 0x40519541 0 5 (170471628244525) box22938_14_gram12 box22938_14_gram13
private theorem box22938_14_gram11_checked : box22938_14_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram10_left = true :=
  Tree.checkToFrom_split_eq box22938_14_gram11_run box22938_14_gram11_left_eq box22938_14_gram11_right_eq box22938_14_gram12_checked box22938_14_gram13_checked

private def box22938_14_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram10_right.bind (run row22938Orientation.signs 3 0x426564514251))).map Grid.toRows)
private def box22938_14_gram18_run0 : Option (Grid 12) := box22938_14_gram18_run0Rows.map Grid.ofRows
private theorem box22938_14_gram18_run0_eq : (box22938_14_gram10_right.bind (run row22938Orientation.signs 3 0x426564514251)) = box22938_14_gram18_run0 := by decide +kernel

private theorem box22938_14_gram18_run : box22938_14_gram10_right.bind (run row22938Orientation.signs 3 0x426564514251) = box22938_14_gram18_run0 :=
  box22938_14_gram18_run0_eq

private def box22938_14_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram18_run0 0 0 0 5 (170471628244525) false).map Grid.toRows)
private def box22938_14_gram18_left : Option (Grid 12) := box22938_14_gram18_leftRows.map Grid.ofRows
private theorem box22938_14_gram18_left_eq : splitChild? row22938Orientation.signs box22938_14_gram18_run0 0 0 0 5 (170471628244525) false = box22938_14_gram18_left := by decide +kernel

private def box22938_14_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram18_run0 0 0 0 5 (170471628244525) true).map Grid.toRows)
private def box22938_14_gram18_right : Option (Grid 12) := box22938_14_gram18_rightRows.map Grid.ofRows
private theorem box22938_14_gram18_right_eq : splitChild? row22938Orientation.signs box22938_14_gram18_run0 0 0 0 5 (170471628244525) true = box22938_14_gram18_right := by decide +kernel

private def box22938_14_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram18_left.bind (run row22938Orientation.signs 18 0xb395b3659543635295329231532143212130532032102165914361524321426021606052))).map Grid.toRows)
private def box22938_14_gram19_run0 : Option (Grid 12) := box22938_14_gram19_run0Rows.map Grid.ofRows
private theorem box22938_14_gram19_run0_eq : (box22938_14_gram18_left.bind (run row22938Orientation.signs 18 0xb395b3659543635295329231532143212130532032102165914361524321426021606052)) = box22938_14_gram19_run0 := by decide +kernel

private theorem box22938_14_gram19_run : box22938_14_gram18_left.bind (run row22938Orientation.signs 18 0xb395b3659543635295329231532143212130532032102165914361524321426021606052) = box22938_14_gram19_run0 :=
  box22938_14_gram19_run0_eq

def box22938_14_gram19 : Tree 12 := .close 18 0xb395b3659543635295329231532143212130532032102165914361524321426021606052
private theorem box22938_14_gram19_checked : box22938_14_gram19.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram18_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram19_run (by decide +kernel)

private def box22938_14_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram18_right.bind (run row22938Orientation.signs 13 0x4351432142534321213032104382423143902160605240515310))).map Grid.toRows)
private def box22938_14_gram20_run0 : Option (Grid 12) := box22938_14_gram20_run0Rows.map Grid.ofRows
private theorem box22938_14_gram20_run0_eq : (box22938_14_gram18_right.bind (run row22938Orientation.signs 13 0x4351432142534321213032104382423143902160605240515310)) = box22938_14_gram20_run0 := by decide +kernel

private theorem box22938_14_gram20_run : box22938_14_gram18_right.bind (run row22938Orientation.signs 13 0x4351432142534321213032104382423143902160605240515310) = box22938_14_gram20_run0 :=
  box22938_14_gram20_run0_eq

private def box22938_14_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram20_run0 0 0 4 5 (189738337800200) false).map Grid.toRows)
private def box22938_14_gram20_left : Option (Grid 12) := box22938_14_gram20_leftRows.map Grid.ofRows
private theorem box22938_14_gram20_left_eq : splitChild? row22938Orientation.signs box22938_14_gram20_run0 0 0 4 5 (189738337800200) false = box22938_14_gram20_left := by decide +kernel

private def box22938_14_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram20_run0 0 0 4 5 (189738337800200) true).map Grid.toRows)
private def box22938_14_gram20_right : Option (Grid 12) := box22938_14_gram20_rightRows.map Grid.ofRows
private theorem box22938_14_gram20_right_eq : splitChild? row22938Orientation.signs box22938_14_gram20_run0 0 0 4 5 (189738337800200) true = box22938_14_gram20_right := by decide +kernel

private def box22938_14_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram20_left.bind (run row22938Orientation.signs 1 0x9143))).map Grid.toRows)
private def box22938_14_gram21_run0 : Option (Grid 12) := box22938_14_gram21_run0Rows.map Grid.ofRows
private theorem box22938_14_gram21_run0_eq : (box22938_14_gram20_left.bind (run row22938Orientation.signs 1 0x9143)) = box22938_14_gram21_run0 := by decide +kernel

private theorem box22938_14_gram21_run : box22938_14_gram20_left.bind (run row22938Orientation.signs 1 0x9143) = box22938_14_gram21_run0 :=
  box22938_14_gram21_run0_eq

private def box22938_14_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram21_run0 0 0 0 5 (189900524993515) false).map Grid.toRows)
private def box22938_14_gram21_left : Option (Grid 12) := box22938_14_gram21_leftRows.map Grid.ofRows
private theorem box22938_14_gram21_left_eq : splitChild? row22938Orientation.signs box22938_14_gram21_run0 0 0 0 5 (189900524993515) false = box22938_14_gram21_left := by decide +kernel

private def box22938_14_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_14_gram21_run0 0 0 0 5 (189900524993515) true).map Grid.toRows)
private def box22938_14_gram21_right : Option (Grid 12) := box22938_14_gram21_rightRows.map Grid.ofRows
private theorem box22938_14_gram21_right_eq : splitChild? row22938Orientation.signs box22938_14_gram21_run0 0 0 0 5 (189900524993515) true = box22938_14_gram21_right := by decide +kernel

private def box22938_14_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram21_left.bind (run row22938Orientation.signs 32 0x98b5b895b593b8929562983285328561b36182619541962092b6b896b162615298329632913281328261923190319640213063103210b29892b6b89661529832963291328132b861826164519231964021306310321092b6b2539043b16261529632813282616451923143909640213063103210b365b253615281322130631032102160615021303210b1656052645143514051615021505310))).map Grid.toRows)
private def box22938_14_gram22_run0 : Option (Grid 12) := box22938_14_gram22_run0Rows.map Grid.ofRows
private theorem box22938_14_gram22_run0_eq : (box22938_14_gram21_left.bind (run row22938Orientation.signs 32 0x98b5b895b593b8929562983285328561b36182619541962092b6b896b162615298329632913281328261923190319640213063103210b29892b6b89661529832963291328132b861826164519231964021306310321092b6b2539043b16261529632813282616451923143909640213063103210b365b253615281322130631032102160615021303210b1656052645143514051615021505310)) = box22938_14_gram22_run0 := by decide +kernel

private def box22938_14_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram22_run0.bind (run row22938Orientation.signs 32 0x98b5b895b593b8929562983285328561b36182619541962092b6b896b162615298329632913281328261923190319640213063103210b29892b6b89661529832963291328132b861826164519231964021306310321092b6b253))).map Grid.toRows)
private def box22938_14_gram22_run32 : Option (Grid 12) := box22938_14_gram22_run32Rows.map Grid.ofRows
private theorem box22938_14_gram22_run32_eq : (box22938_14_gram22_run0.bind (run row22938Orientation.signs 32 0x98b5b895b593b8929562983285328561b36182619541962092b6b896b162615298329632913281328261923190319640213063103210b29892b6b89661529832963291328132b861826164519231964021306310321092b6b253)) = box22938_14_gram22_run32 := by decide +kernel

private def box22938_14_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram22_run32.bind (run row22938Orientation.signs 13 0x98b5b895b593b8929562983285328561b36182619541962092b6))).map Grid.toRows)
private def box22938_14_gram22_run64 : Option (Grid 12) := box22938_14_gram22_run64Rows.map Grid.ofRows
private theorem box22938_14_gram22_run64_eq : (box22938_14_gram22_run32.bind (run row22938Orientation.signs 13 0x98b5b895b593b8929562983285328561b36182619541962092b6)) = box22938_14_gram22_run64 := by decide +kernel

private theorem box22938_14_gram22_run : box22938_14_gram21_left.bind (run row22938Orientation.signs 77 0x98b5b895b593b8929562983285328561b36182619541962092b6b896b162615298329632913281328261923190319640213063103210b29892b6b89661529832963291328132b861826164519231964021306310321092b6b2539043b16261529632813282616451923143909640213063103210b365b253615281322130631032102160615021303210b1656052645143514051615021505310) = box22938_14_gram22_run64 :=
  run_from_eq row22938Orientation.signs 32 45 0x98b5b895b593b8929562983285328561b36182619541962092b6b896b162615298329632913281328261923190319640213063103210b29892b6b89661529832963291328132b861826164519231964021306310321092b6b2539043b16261529632813282616451923143909640213063103210b365b253615281322130631032102160615021303210b1656052645143514051615021505310 box22938_14_gram22_run0_eq (run_from_eq row22938Orientation.signs 32 13 0x98b5b895b593b8929562983285328561b36182619541962092b6b896b162615298329632913281328261923190319640213063103210b29892b6b89661529832963291328132b861826164519231964021306310321092b6b253 box22938_14_gram22_run32_eq (box22938_14_gram22_run64_eq))

def box22938_14_gram22 : Tree 12 := .close 77 0x98b5b895b593b8929562983285328561b36182619541962092b6b896b162615298329632913281328261923190319640213063103210b29892b6b89661529832963291328132b861826164519231964021306310321092b6b2539043b16261529632813282616451923143909640213063103210b365b253615281322130631032102160615021303210b1656052645143514051615021505310
private theorem box22938_14_gram22_checked : box22938_14_gram22.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram21_left = true :=
  Tree.checkToFrom_close_eq box22938_14_gram22_run (by decide +kernel)

private def box22938_14_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram21_right.bind (run row22938Orientation.signs 15 0x30b6b395b095b06550944093954390436352605243514051953195305310))).map Grid.toRows)
private def box22938_14_gram23_run0 : Option (Grid 12) := box22938_14_gram23_run0Rows.map Grid.ofRows
private theorem box22938_14_gram23_run0_eq : (box22938_14_gram21_right.bind (run row22938Orientation.signs 15 0x30b6b395b095b06550944093954390436352605243514051953195305310)) = box22938_14_gram23_run0 := by decide +kernel

private theorem box22938_14_gram23_run : box22938_14_gram21_right.bind (run row22938Orientation.signs 15 0x30b6b395b095b06550944093954390436352605243514051953195305310) = box22938_14_gram23_run0 :=
  box22938_14_gram23_run0_eq

def box22938_14_gram23 : Tree 12 := .close 15 0x30b6b395b095b06550944093954390436352605243514051953195305310
private theorem box22938_14_gram23_checked : box22938_14_gram23.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram21_right = true :=
  Tree.checkToFrom_close_eq box22938_14_gram23_run (by decide +kernel)

def box22938_14_gram21 : Tree 12 := .split 1 0x9143 0 5 (189900524993515) box22938_14_gram22 box22938_14_gram23
private theorem box22938_14_gram21_checked : box22938_14_gram21.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram20_left = true :=
  Tree.checkToFrom_split_eq box22938_14_gram21_run box22938_14_gram21_left_eq box22938_14_gram21_right_eq box22938_14_gram22_checked box22938_14_gram23_checked

private def box22938_14_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_14_gram20_right.bind (run row22938Orientation.signs 14 0x40939041403143904310914390434031439043109043435140514031))).map Grid.toRows)
private def box22938_14_gram24_run0 : Option (Grid 12) := box22938_14_gram24_run0Rows.map Grid.ofRows
private theorem box22938_14_gram24_run0_eq : (box22938_14_gram20_right.bind (run row22938Orientation.signs 14 0x40939041403143904310914390434031439043109043435140514031)) = box22938_14_gram24_run0 := by decide +kernel

private theorem box22938_14_gram24_run : box22938_14_gram20_right.bind (run row22938Orientation.signs 14 0x40939041403143904310914390434031439043109043435140514031) = box22938_14_gram24_run0 :=
  box22938_14_gram24_run0_eq

def box22938_14_gram24 : Tree 12 := .close 14 0x40939041403143904310914390434031439043109043435140514031
private theorem box22938_14_gram24_checked : box22938_14_gram24.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram20_right = true :=
  Tree.checkToFrom_close_eq box22938_14_gram24_run (by decide +kernel)

def box22938_14_gram20 : Tree 12 := .split 13 0x4351432142534321213032104382423143902160605240515310 4 5 (189738337800200) box22938_14_gram21 box22938_14_gram24
private theorem box22938_14_gram20_checked : box22938_14_gram20.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram18_right = true :=
  Tree.checkToFrom_split_eq box22938_14_gram20_run box22938_14_gram20_left_eq box22938_14_gram20_right_eq box22938_14_gram21_checked box22938_14_gram24_checked

def box22938_14_gram18 : Tree 12 := .split 3 0x426564514251 0 5 (170471628244525) box22938_14_gram19 box22938_14_gram20
private theorem box22938_14_gram18_checked : box22938_14_gram18.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram10_right = true :=
  Tree.checkToFrom_split_eq box22938_14_gram18_run box22938_14_gram18_left_eq box22938_14_gram18_right_eq box22938_14_gram19_checked box22938_14_gram20_checked

def box22938_14_gram10 : Tree 12 := .split 12 0x502192302130321061522130321021303210645121602130 4 5 (170147253857895) box22938_14_gram11 box22938_14_gram18
private theorem box22938_14_gram10_checked : box22938_14_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_14_gram10_run box22938_14_gram10_left_eq box22938_14_gram10_right_eq box22938_14_gram11_checked box22938_14_gram18_checked

def box22938_14_gram0 : Tree 12 := .split 2 0x76b57382 4 5 (130965085973284) box22938_14_gram1 box22938_14_gram10
private theorem box22938_14_gram0_checked : box22938_14_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_14_start = true :=
  Tree.checkToFrom_split_eq box22938_14_gram0_run box22938_14_gram0_left_eq box22938_14_gram0_right_eq box22938_14_gram1_checked box22938_14_gram10_checked

def box22938_14 : CoherenceTree 12 := .box box22938_14_gram0

theorem box22938_14_checked : box22938_14.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (208959985835573, 209329421742506) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (208959985835573, 209329421742506)) (t := box22938_14_gram0)
    box22938_14_start_eq box22938_14_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
