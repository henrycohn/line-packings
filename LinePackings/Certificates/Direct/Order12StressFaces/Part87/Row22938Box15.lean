module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_15_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (209329421742506, 209698857649439)))).map Grid.toRows)
private def box22938_15_start : Option (Grid 12) := box22938_15_startRows.map Grid.ofRows
private theorem box22938_15_start_eq : (some (angleStart row22938Pattern row22938Cuts (209329421742506, 209698857649439))) = box22938_15_start := by decide +kernel

private def box22938_15_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_start.bind (run row22938Orientation.signs 3 0x76b521657382))).map Grid.toRows)
private def box22938_15_gram0_run0 : Option (Grid 12) := box22938_15_gram0_run0Rows.map Grid.ofRows
private theorem box22938_15_gram0_run0_eq : (box22938_15_start.bind (run row22938Orientation.signs 3 0x76b521657382)) = box22938_15_gram0_run0 := by decide +kernel

private theorem box22938_15_gram0_run : box22938_15_start.bind (run row22938Orientation.signs 3 0x76b521657382) = box22938_15_gram0_run0 :=
  box22938_15_gram0_run0_eq

private def box22938_15_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram0_run0 0 0 4 5 (132016779699426) false).map Grid.toRows)
private def box22938_15_gram0_left : Option (Grid 12) := box22938_15_gram0_leftRows.map Grid.ofRows
private theorem box22938_15_gram0_left_eq : splitChild? row22938Orientation.signs box22938_15_gram0_run0 0 0 4 5 (132016779699426) false = box22938_15_gram0_left := by decide +kernel

private def box22938_15_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram0_run0 0 0 4 5 (132016779699426) true).map Grid.toRows)
private def box22938_15_gram0_right : Option (Grid 12) := box22938_15_gram0_rightRows.map Grid.ofRows
private theorem box22938_15_gram0_right_eq : splitChild? row22938Orientation.signs box22938_15_gram0_run0 0 0 4 5 (132016779699426) true = box22938_15_gram0_right := by decide +kernel

private def box22938_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram0_left.bind (run row22938Orientation.signs 13 0x9541853250219230213032102130321021303210216021303210))).map Grid.toRows)
private def box22938_15_gram1_run0 : Option (Grid 12) := box22938_15_gram1_run0Rows.map Grid.ofRows
private theorem box22938_15_gram1_run0_eq : (box22938_15_gram0_left.bind (run row22938Orientation.signs 13 0x9541853250219230213032102130321021303210216021303210)) = box22938_15_gram1_run0 := by decide +kernel

private theorem box22938_15_gram1_run : box22938_15_gram0_left.bind (run row22938Orientation.signs 13 0x9541853250219230213032102130321021303210216021303210) = box22938_15_gram1_run0 :=
  box22938_15_gram1_run0_eq

private def box22938_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram1_run0 0 0 4 5 (93175855618707) false).map Grid.toRows)
private def box22938_15_gram1_left : Option (Grid 12) := box22938_15_gram1_leftRows.map Grid.ofRows
private theorem box22938_15_gram1_left_eq : splitChild? row22938Orientation.signs box22938_15_gram1_run0 0 0 4 5 (93175855618707) false = box22938_15_gram1_left := by decide +kernel

private def box22938_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram1_run0 0 0 4 5 (93175855618707) true).map Grid.toRows)
private def box22938_15_gram1_right : Option (Grid 12) := box22938_15_gram1_rightRows.map Grid.ofRows
private theorem box22938_15_gram1_right_eq : splitChild? row22938Orientation.signs box22938_15_gram1_run0 0 0 4 5 (93175855618707) true = box22938_15_gram1_right := by decide +kernel

private def box22938_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram1_left.bind (run row22938Orientation.signs 17 0x43b9b354438253415431b4854285b8758754438284324285b8658451435142518541))).map Grid.toRows)
private def box22938_15_gram2_run0 : Option (Grid 12) := box22938_15_gram2_run0Rows.map Grid.ofRows
private theorem box22938_15_gram2_run0_eq : (box22938_15_gram1_left.bind (run row22938Orientation.signs 17 0x43b9b354438253415431b4854285b8758754438284324285b8658451435142518541)) = box22938_15_gram2_run0 := by decide +kernel

private theorem box22938_15_gram2_run : box22938_15_gram1_left.bind (run row22938Orientation.signs 17 0x43b9b354438253415431b4854285b8758754438284324285b8658451435142518541) = box22938_15_gram2_run0 :=
  box22938_15_gram2_run0_eq

def box22938_15_gram2 : Tree 12 := .close 17 0x43b9b354438253415431b4854285b8758754438284324285b8658451435142518541
private theorem box22938_15_gram2_checked : box22938_15_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram2_run (by decide +kernel)

private theorem box22938_15_gram3_run : box22938_15_gram1_right.bind (run row22938Orientation.signs 0 0x0) = box22938_15_gram1_right :=
  run_from_zero row22938Orientation.signs 0 box22938_15_gram1_right

private def box22938_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram1_right 0 0 0 5 (171001829546430) false).map Grid.toRows)
private def box22938_15_gram3_left : Option (Grid 12) := box22938_15_gram3_leftRows.map Grid.ofRows
private theorem box22938_15_gram3_left_eq : splitChild? row22938Orientation.signs box22938_15_gram1_right 0 0 0 5 (171001829546430) false = box22938_15_gram3_left := by decide +kernel

private def box22938_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram1_right 0 0 0 5 (171001829546430) true).map Grid.toRows)
private def box22938_15_gram3_right : Option (Grid 12) := box22938_15_gram3_rightRows.map Grid.ofRows
private theorem box22938_15_gram3_right_eq : splitChild? row22938Orientation.signs box22938_15_gram1_right 0 0 0 5 (171001829546430) true = box22938_15_gram3_right := by decide +kernel

private def box22938_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram3_left.bind (run row22938Orientation.signs 28 0x953232519231532191602160954021305320321092a797b5216561526052405150212160954021303210a287216561526052405150212150))).map Grid.toRows)
private def box22938_15_gram4_run0 : Option (Grid 12) := box22938_15_gram4_run0Rows.map Grid.ofRows
private theorem box22938_15_gram4_run0_eq : (box22938_15_gram3_left.bind (run row22938Orientation.signs 28 0x953232519231532191602160954021305320321092a797b5216561526052405150212160954021303210a287216561526052405150212150)) = box22938_15_gram4_run0 := by decide +kernel

private theorem box22938_15_gram4_run : box22938_15_gram3_left.bind (run row22938Orientation.signs 28 0x953232519231532191602160954021305320321092a797b5216561526052405150212160954021303210a287216561526052405150212150) = box22938_15_gram4_run0 :=
  box22938_15_gram4_run0_eq

def box22938_15_gram4 : Tree 12 := .close 28 0x953232519231532191602160954021305320321092a797b5216561526052405150212160954021303210a287216561526052405150212150
private theorem box22938_15_gram4_checked : box22938_15_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram4_run (by decide +kernel)

private def box22938_15_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram3_right.bind (run row22938Orientation.signs 9 0x80323210a287213032102160605240515310))).map Grid.toRows)
private def box22938_15_gram5_run0 : Option (Grid 12) := box22938_15_gram5_run0Rows.map Grid.ofRows
private theorem box22938_15_gram5_run0_eq : (box22938_15_gram3_right.bind (run row22938Orientation.signs 9 0x80323210a287213032102160605240515310)) = box22938_15_gram5_run0 := by decide +kernel

private theorem box22938_15_gram5_run : box22938_15_gram3_right.bind (run row22938Orientation.signs 9 0x80323210a287213032102160605240515310) = box22938_15_gram5_run0 :=
  box22938_15_gram5_run0_eq

private def box22938_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram5_run0 0 0 4 5 (112596317659066) false).map Grid.toRows)
private def box22938_15_gram5_left : Option (Grid 12) := box22938_15_gram5_leftRows.map Grid.ofRows
private theorem box22938_15_gram5_left_eq : splitChild? row22938Orientation.signs box22938_15_gram5_run0 0 0 4 5 (112596317659066) false = box22938_15_gram5_left := by decide +kernel

private def box22938_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram5_run0 0 0 4 5 (112596317659066) true).map Grid.toRows)
private def box22938_15_gram5_right : Option (Grid 12) := box22938_15_gram5_rightRows.map Grid.ofRows
private theorem box22938_15_gram5_right_eq : splitChild? row22938Orientation.signs box22938_15_gram5_run0 0 0 4 5 (112596317659066) true = box22938_15_gram5_right := by decide +kernel

private def box22938_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram5_left.bind (run row22938Orientation.signs 15 0x5092952092a797b5925395829852983292319840914092a797b585419540))).map Grid.toRows)
private def box22938_15_gram6_run0 : Option (Grid 12) := box22938_15_gram6_run0Rows.map Grid.ofRows
private theorem box22938_15_gram6_run0_eq : (box22938_15_gram5_left.bind (run row22938Orientation.signs 15 0x5092952092a797b5925395829852983292319840914092a797b585419540)) = box22938_15_gram6_run0 := by decide +kernel

private theorem box22938_15_gram6_run : box22938_15_gram5_left.bind (run row22938Orientation.signs 15 0x5092952092a797b5925395829852983292319840914092a797b585419540) = box22938_15_gram6_run0 :=
  box22938_15_gram6_run0_eq

def box22938_15_gram6 : Tree 12 := .close 15 0x5092952092a797b5925395829852983292319840914092a797b585419540
private theorem box22938_15_gram6_checked : box22938_15_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram6_run (by decide +kernel)

private def box22938_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram5_right.bind (run row22938Orientation.signs 10 0xb375b0757395709592a797b59541954091404051))).map Grid.toRows)
private def box22938_15_gram7_run0 : Option (Grid 12) := box22938_15_gram7_run0Rows.map Grid.ofRows
private theorem box22938_15_gram7_run0_eq : (box22938_15_gram5_right.bind (run row22938Orientation.signs 10 0xb375b0757395709592a797b59541954091404051)) = box22938_15_gram7_run0 := by decide +kernel

private theorem box22938_15_gram7_run : box22938_15_gram5_right.bind (run row22938Orientation.signs 10 0xb375b0757395709592a797b59541954091404051) = box22938_15_gram7_run0 :=
  box22938_15_gram7_run0_eq

private def box22938_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram7_run0 0 0 0 5 (190350343597934) false).map Grid.toRows)
private def box22938_15_gram7_left : Option (Grid 12) := box22938_15_gram7_leftRows.map Grid.ofRows
private theorem box22938_15_gram7_left_eq : splitChild? row22938Orientation.signs box22938_15_gram7_run0 0 0 0 5 (190350343597934) false = box22938_15_gram7_left := by decide +kernel

private def box22938_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram7_run0 0 0 0 5 (190350343597934) true).map Grid.toRows)
private def box22938_15_gram7_right : Option (Grid 12) := box22938_15_gram7_rightRows.map Grid.ofRows
private theorem box22938_15_gram7_right_eq : splitChild? row22938Orientation.signs box22938_15_gram7_run0 0 0 0 5 (190350343597934) true = box22938_15_gram7_right := by decide +kernel

private def box22938_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram7_left.bind (run row22938Orientation.signs 10 0x60b9b065b094b453965260524351925095405310))).map Grid.toRows)
private def box22938_15_gram8_run0 : Option (Grid 12) := box22938_15_gram8_run0Rows.map Grid.ofRows
private theorem box22938_15_gram8_run0_eq : (box22938_15_gram7_left.bind (run row22938Orientation.signs 10 0x60b9b065b094b453965260524351925095405310)) = box22938_15_gram8_run0 := by decide +kernel

private theorem box22938_15_gram8_run : box22938_15_gram7_left.bind (run row22938Orientation.signs 10 0x60b9b065b094b453965260524351925095405310) = box22938_15_gram8_run0 :=
  box22938_15_gram8_run0_eq

def box22938_15_gram8 : Tree 12 := .close 10 0x60b9b065b094b453965260524351925095405310
private theorem box22938_15_gram8_checked : box22938_15_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram8_run (by decide +kernel)

private def box22938_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram7_right.bind (run row22938Orientation.signs 10 0xb490b430b395b375b065b094b453435195405310))).map Grid.toRows)
private def box22938_15_gram9_run0 : Option (Grid 12) := box22938_15_gram9_run0Rows.map Grid.ofRows
private theorem box22938_15_gram9_run0_eq : (box22938_15_gram7_right.bind (run row22938Orientation.signs 10 0xb490b430b395b375b065b094b453435195405310)) = box22938_15_gram9_run0 := by decide +kernel

private theorem box22938_15_gram9_run : box22938_15_gram7_right.bind (run row22938Orientation.signs 10 0xb490b430b395b375b065b094b453435195405310) = box22938_15_gram9_run0 :=
  box22938_15_gram9_run0_eq

def box22938_15_gram9 : Tree 12 := .close 10 0xb490b430b395b375b065b094b453435195405310
private theorem box22938_15_gram9_checked : box22938_15_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram7_right = true :=
  Tree.checkToFrom_close_eq box22938_15_gram9_run (by decide +kernel)

def box22938_15_gram7 : Tree 12 := .split 10 0xb375b0757395709592a797b59541954091404051 0 5 (190350343597934) box22938_15_gram8 box22938_15_gram9
private theorem box22938_15_gram7_checked : box22938_15_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box22938_15_gram7_run box22938_15_gram7_left_eq box22938_15_gram7_right_eq box22938_15_gram8_checked box22938_15_gram9_checked

def box22938_15_gram5 : Tree 12 := .split 9 0x80323210a287213032102160605240515310 4 5 (112596317659066) box22938_15_gram6 box22938_15_gram7
private theorem box22938_15_gram5_checked : box22938_15_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box22938_15_gram5_run box22938_15_gram5_left_eq box22938_15_gram5_right_eq box22938_15_gram6_checked box22938_15_gram7_checked

def box22938_15_gram3 : Tree 12 := .split 0 0x0 0 5 (171001829546430) box22938_15_gram4 box22938_15_gram5
private theorem box22938_15_gram3_checked : box22938_15_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_15_gram3_run box22938_15_gram3_left_eq box22938_15_gram3_right_eq box22938_15_gram4_checked box22938_15_gram5_checked

def box22938_15_gram1 : Tree 12 := .split 13 0x9541853250219230213032102130321021303210216021303210 4 5 (93175855618707) box22938_15_gram2 box22938_15_gram3
private theorem box22938_15_gram1_checked : box22938_15_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_15_gram1_run box22938_15_gram1_left_eq box22938_15_gram1_right_eq box22938_15_gram2_checked box22938_15_gram3_checked

private def box22938_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram0_right.bind (run row22938Orientation.signs 9 0x708261525021923021303210213032102160))).map Grid.toRows)
private def box22938_15_gram10_run0 : Option (Grid 12) := box22938_15_gram10_run0Rows.map Grid.ofRows
private theorem box22938_15_gram10_run0_eq : (box22938_15_gram0_right.bind (run row22938Orientation.signs 9 0x708261525021923021303210213032102160)) = box22938_15_gram10_run0 := by decide +kernel

private theorem box22938_15_gram10_run : box22938_15_gram0_right.bind (run row22938Orientation.signs 9 0x708261525021923021303210213032102160) = box22938_15_gram10_run0 :=
  box22938_15_gram10_run0_eq

private def box22938_15_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram10_run0 0 0 4 5 (170857818674432) false).map Grid.toRows)
private def box22938_15_gram10_left : Option (Grid 12) := box22938_15_gram10_leftRows.map Grid.ofRows
private theorem box22938_15_gram10_left_eq : splitChild? row22938Orientation.signs box22938_15_gram10_run0 0 0 4 5 (170857818674432) false = box22938_15_gram10_left := by decide +kernel

private def box22938_15_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram10_run0 0 0 4 5 (170857818674432) true).map Grid.toRows)
private def box22938_15_gram10_right : Option (Grid 12) := box22938_15_gram10_rightRows.map Grid.ofRows
private theorem box22938_15_gram10_right_eq : splitChild? row22938Orientation.signs box22938_15_gram10_run0 0 0 4 5 (170857818674432) true = box22938_15_gram10_right := by decide +kernel

private theorem box22938_15_gram11_run : box22938_15_gram10_left.bind (run row22938Orientation.signs 0 0x0) = box22938_15_gram10_left :=
  run_from_zero row22938Orientation.signs 0 box22938_15_gram10_left

private def box22938_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram10_left 0 0 0 5 (171001829546430) false).map Grid.toRows)
private def box22938_15_gram11_left : Option (Grid 12) := box22938_15_gram11_leftRows.map Grid.ofRows
private theorem box22938_15_gram11_left_eq : splitChild? row22938Orientation.signs box22938_15_gram10_left 0 0 0 5 (171001829546430) false = box22938_15_gram11_left := by decide +kernel

private def box22938_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram10_left 0 0 0 5 (171001829546430) true).map Grid.toRows)
private def box22938_15_gram11_right : Option (Grid 12) := box22938_15_gram11_rightRows.map Grid.ofRows
private theorem box22938_15_gram11_right_eq : splitChild? row22938Orientation.signs box22938_15_gram10_left 0 0 0 5 (171001829546430) true = box22938_15_gram11_right := by decide +kernel

private def box22938_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram11_left.bind (run row22938Orientation.signs 22 0x93b5b395b3656352325153212160954021305320321021656152605240519541502121602130321060522150))).map Grid.toRows)
private def box22938_15_gram12_run0 : Option (Grid 12) := box22938_15_gram12_run0Rows.map Grid.ofRows
private theorem box22938_15_gram12_run0_eq : (box22938_15_gram11_left.bind (run row22938Orientation.signs 22 0x93b5b395b3656352325153212160954021305320321021656152605240519541502121602130321060522150)) = box22938_15_gram12_run0 := by decide +kernel

private theorem box22938_15_gram12_run : box22938_15_gram11_left.bind (run row22938Orientation.signs 22 0x93b5b395b3656352325153212160954021305320321021656152605240519541502121602130321060522150) = box22938_15_gram12_run0 :=
  box22938_15_gram12_run0_eq

def box22938_15_gram12 : Tree 12 := .close 22 0x93b5b395b3656352325153212160954021305320321021656152605240519541502121602130321060522150
private theorem box22938_15_gram12_checked : box22938_15_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram12_run (by decide +kernel)

private def box22938_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram11_right.bind (run row22938Orientation.signs 10 0xa287213071203210438242512160b06560525310))).map Grid.toRows)
private def box22938_15_gram13_run0 : Option (Grid 12) := box22938_15_gram13_run0Rows.map Grid.ofRows
private theorem box22938_15_gram13_run0_eq : (box22938_15_gram11_right.bind (run row22938Orientation.signs 10 0xa287213071203210438242512160b06560525310)) = box22938_15_gram13_run0 := by decide +kernel

private theorem box22938_15_gram13_run : box22938_15_gram11_right.bind (run row22938Orientation.signs 10 0xa287213071203210438242512160b06560525310) = box22938_15_gram13_run0 :=
  box22938_15_gram13_run0_eq

private def box22938_15_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram13_run0 0 0 4 5 (151437299186929) false).map Grid.toRows)
private def box22938_15_gram13_left : Option (Grid 12) := box22938_15_gram13_leftRows.map Grid.ofRows
private theorem box22938_15_gram13_left_eq : splitChild? row22938Orientation.signs box22938_15_gram13_run0 0 0 4 5 (151437299186929) false = box22938_15_gram13_left := by decide +kernel

private def box22938_15_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram13_run0 0 0 4 5 (151437299186929) true).map Grid.toRows)
private def box22938_15_gram13_right : Option (Grid 12) := box22938_15_gram13_rightRows.map Grid.ofRows
private theorem box22938_15_gram13_right_eq : splitChild? row22938Orientation.signs box22938_15_gram13_run0 0 0 4 5 (151437299186929) true = box22938_15_gram13_right := by decide +kernel

private def box22938_15_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram13_left.bind (run row22938Orientation.signs 28 0xb590b560952092a750b697b5b094b083b4539532923195409130b395b375907292407395709592a797b59253954195409140435142514051))).map Grid.toRows)
private def box22938_15_gram14_run0 : Option (Grid 12) := box22938_15_gram14_run0Rows.map Grid.ofRows
private theorem box22938_15_gram14_run0_eq : (box22938_15_gram13_left.bind (run row22938Orientation.signs 28 0xb590b560952092a750b697b5b094b083b4539532923195409130b395b375907292407395709592a797b59253954195409140435142514051)) = box22938_15_gram14_run0 := by decide +kernel

private theorem box22938_15_gram14_run : box22938_15_gram13_left.bind (run row22938Orientation.signs 28 0xb590b560952092a750b697b5b094b083b4539532923195409130b395b375907292407395709592a797b59253954195409140435142514051) = box22938_15_gram14_run0 :=
  box22938_15_gram14_run0_eq

def box22938_15_gram14 : Tree 12 := .close 28 0xb590b560952092a750b697b5b094b083b4539532923195409130b395b375907292407395709592a797b59253954195409140435142514051
private theorem box22938_15_gram14_checked : box22938_15_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram13_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram14_run (by decide +kernel)

private def box22938_15_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram13_right.bind (run row22938Orientation.signs 4 0x9541914064514051))).map Grid.toRows)
private def box22938_15_gram15_run0 : Option (Grid 12) := box22938_15_gram15_run0Rows.map Grid.ofRows
private theorem box22938_15_gram15_run0_eq : (box22938_15_gram13_right.bind (run row22938Orientation.signs 4 0x9541914064514051)) = box22938_15_gram15_run0 := by decide +kernel

private theorem box22938_15_gram15_run : box22938_15_gram13_right.bind (run row22938Orientation.signs 4 0x9541914064514051) = box22938_15_gram15_run0 :=
  box22938_15_gram15_run0_eq

private def box22938_15_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram15_run0 0 0 0 5 (190350343597934) false).map Grid.toRows)
private def box22938_15_gram15_left : Option (Grid 12) := box22938_15_gram15_leftRows.map Grid.ofRows
private theorem box22938_15_gram15_left_eq : splitChild? row22938Orientation.signs box22938_15_gram15_run0 0 0 0 5 (190350343597934) false = box22938_15_gram15_left := by decide +kernel

private def box22938_15_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram15_run0 0 0 0 5 (190350343597934) true).map Grid.toRows)
private def box22938_15_gram15_right : Option (Grid 12) := box22938_15_gram15_rightRows.map Grid.ofRows
private theorem box22938_15_gram15_right_eq : splitChild? row22938Orientation.signs box22938_15_gram15_run0 0 0 0 5 (190350343597934) true = box22938_15_gram15_right := by decide +kernel

private def box22938_15_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram15_left.bind (run row22938Orientation.signs 23 0x90b6b096b0767095769296727681923196402130321092a797b57162954121609540b06591436052435140515310))).map Grid.toRows)
private def box22938_15_gram16_run0 : Option (Grid 12) := box22938_15_gram16_run0Rows.map Grid.ofRows
private theorem box22938_15_gram16_run0_eq : (box22938_15_gram15_left.bind (run row22938Orientation.signs 23 0x90b6b096b0767095769296727681923196402130321092a797b57162954121609540b06591436052435140515310)) = box22938_15_gram16_run0 := by decide +kernel

private theorem box22938_15_gram16_run : box22938_15_gram15_left.bind (run row22938Orientation.signs 23 0x90b6b096b0767095769296727681923196402130321092a797b57162954121609540b06591436052435140515310) = box22938_15_gram16_run0 :=
  box22938_15_gram16_run0_eq

def box22938_15_gram16 : Tree 12 := .close 23 0x90b6b096b0767095769296727681923196402130321092a797b57162954121609540b06591436052435140515310
private theorem box22938_15_gram16_checked : box22938_15_gram16.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram15_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram16_run (by decide +kernel)

private def box22938_15_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram15_right.bind (run row22938Orientation.signs 30 0x60b990b6b07670959675b06576925092768195419231216096409520321092a797b59543914390437162615260524351405195419150215095405310))).map Grid.toRows)
private def box22938_15_gram17_run0 : Option (Grid 12) := box22938_15_gram17_run0Rows.map Grid.ofRows
private theorem box22938_15_gram17_run0_eq : (box22938_15_gram15_right.bind (run row22938Orientation.signs 30 0x60b990b6b07670959675b06576925092768195419231216096409520321092a797b59543914390437162615260524351405195419150215095405310)) = box22938_15_gram17_run0 := by decide +kernel

private theorem box22938_15_gram17_run : box22938_15_gram15_right.bind (run row22938Orientation.signs 30 0x60b990b6b07670959675b06576925092768195419231216096409520321092a797b59543914390437162615260524351405195419150215095405310) = box22938_15_gram17_run0 :=
  box22938_15_gram17_run0_eq

def box22938_15_gram17 : Tree 12 := .close 30 0x60b990b6b07670959675b06576925092768195419231216096409520321092a797b59543914390437162615260524351405195419150215095405310
private theorem box22938_15_gram17_checked : box22938_15_gram17.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram15_right = true :=
  Tree.checkToFrom_close_eq box22938_15_gram17_run (by decide +kernel)

def box22938_15_gram15 : Tree 12 := .split 4 0x9541914064514051 0 5 (190350343597934) box22938_15_gram16 box22938_15_gram17
private theorem box22938_15_gram15_checked : box22938_15_gram15.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram13_right = true :=
  Tree.checkToFrom_split_eq box22938_15_gram15_run box22938_15_gram15_left_eq box22938_15_gram15_right_eq box22938_15_gram16_checked box22938_15_gram17_checked

def box22938_15_gram13 : Tree 12 := .split 10 0xa287213071203210438242512160b06560525310 4 5 (151437299186929) box22938_15_gram14 box22938_15_gram15
private theorem box22938_15_gram13_checked : box22938_15_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram11_right = true :=
  Tree.checkToFrom_split_eq box22938_15_gram13_run box22938_15_gram13_left_eq box22938_15_gram13_right_eq box22938_15_gram14_checked box22938_15_gram15_checked

def box22938_15_gram11 : Tree 12 := .split 0 0x0 0 5 (171001829546430) box22938_15_gram12 box22938_15_gram13
private theorem box22938_15_gram11_checked : box22938_15_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram10_left = true :=
  Tree.checkToFrom_split_eq box22938_15_gram11_run box22938_15_gram11_left_eq box22938_15_gram11_right_eq box22938_15_gram12_checked box22938_15_gram13_checked

private def box22938_15_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram10_right.bind (run row22938Orientation.signs 3 0x426564514251))).map Grid.toRows)
private def box22938_15_gram18_run0 : Option (Grid 12) := box22938_15_gram18_run0Rows.map Grid.ofRows
private theorem box22938_15_gram18_run0_eq : (box22938_15_gram10_right.bind (run row22938Orientation.signs 3 0x426564514251)) = box22938_15_gram18_run0 := by decide +kernel

private theorem box22938_15_gram18_run : box22938_15_gram10_right.bind (run row22938Orientation.signs 3 0x426564514251) = box22938_15_gram18_run0 :=
  box22938_15_gram18_run0_eq

private def box22938_15_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram18_run0 0 0 0 5 (171001829546430) false).map Grid.toRows)
private def box22938_15_gram18_left : Option (Grid 12) := box22938_15_gram18_leftRows.map Grid.ofRows
private theorem box22938_15_gram18_left_eq : splitChild? row22938Orientation.signs box22938_15_gram18_run0 0 0 0 5 (171001829546430) false = box22938_15_gram18_left := by decide +kernel

private def box22938_15_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram18_run0 0 0 0 5 (171001829546430) true).map Grid.toRows)
private def box22938_15_gram18_right : Option (Grid 12) := box22938_15_gram18_rightRows.map Grid.ofRows
private theorem box22938_15_gram18_right_eq : splitChild? row22938Orientation.signs box22938_15_gram18_run0 0 0 0 5 (171001829546430) true = box22938_15_gram18_right := by decide +kernel

private def box22938_15_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram18_left.bind (run row22938Orientation.signs 22 0xb395b36595436352953232519231532143212160213053203210216591436152605243215021426021606052))).map Grid.toRows)
private def box22938_15_gram19_run0 : Option (Grid 12) := box22938_15_gram19_run0Rows.map Grid.ofRows
private theorem box22938_15_gram19_run0_eq : (box22938_15_gram18_left.bind (run row22938Orientation.signs 22 0xb395b36595436352953232519231532143212160213053203210216591436152605243215021426021606052)) = box22938_15_gram19_run0 := by decide +kernel

private theorem box22938_15_gram19_run : box22938_15_gram18_left.bind (run row22938Orientation.signs 22 0xb395b36595436352953232519231532143212160213053203210216591436152605243215021426021606052) = box22938_15_gram19_run0 :=
  box22938_15_gram19_run0_eq

def box22938_15_gram19 : Tree 12 := .close 22 0xb395b36595436352953232519231532143212160213053203210216591436152605243215021426021606052
private theorem box22938_15_gram19_checked : box22938_15_gram19.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram18_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram19_run (by decide +kernel)

private def box22938_15_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram18_right.bind (run row22938Orientation.signs 13 0x4351432142534321213032104382423143902160605240515310))).map Grid.toRows)
private def box22938_15_gram20_run0 : Option (Grid 12) := box22938_15_gram20_run0Rows.map Grid.ofRows
private theorem box22938_15_gram20_run0_eq : (box22938_15_gram18_right.bind (run row22938Orientation.signs 13 0x4351432142534321213032104382423143902160605240515310)) = box22938_15_gram20_run0 := by decide +kernel

private theorem box22938_15_gram20_run : box22938_15_gram18_right.bind (run row22938Orientation.signs 13 0x4351432142534321213032104382423143902160605240515310) = box22938_15_gram20_run0 :=
  box22938_15_gram20_run0_eq

private def box22938_15_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram20_run0 0 0 4 5 (190278338161935) false).map Grid.toRows)
private def box22938_15_gram20_left : Option (Grid 12) := box22938_15_gram20_leftRows.map Grid.ofRows
private theorem box22938_15_gram20_left_eq : splitChild? row22938Orientation.signs box22938_15_gram20_run0 0 0 4 5 (190278338161935) false = box22938_15_gram20_left := by decide +kernel

private def box22938_15_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram20_run0 0 0 4 5 (190278338161935) true).map Grid.toRows)
private def box22938_15_gram20_right : Option (Grid 12) := box22938_15_gram20_rightRows.map Grid.ofRows
private theorem box22938_15_gram20_right_eq : splitChild? row22938Orientation.signs box22938_15_gram20_run0 0 0 4 5 (190278338161935) true = box22938_15_gram20_right := by decide +kernel

private def box22938_15_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram20_left.bind (run row22938Orientation.signs 1 0x9143))).map Grid.toRows)
private def box22938_15_gram21_run0 : Option (Grid 12) := box22938_15_gram21_run0Rows.map Grid.ofRows
private theorem box22938_15_gram21_run0_eq : (box22938_15_gram20_left.bind (run row22938Orientation.signs 1 0x9143)) = box22938_15_gram21_run0 := by decide +kernel

private theorem box22938_15_gram21_run : box22938_15_gram20_left.bind (run row22938Orientation.signs 1 0x9143) = box22938_15_gram21_run0 :=
  box22938_15_gram21_run0_eq

private def box22938_15_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram21_run0 0 0 0 5 (190350343597934) false).map Grid.toRows)
private def box22938_15_gram21_left : Option (Grid 12) := box22938_15_gram21_leftRows.map Grid.ofRows
private theorem box22938_15_gram21_left_eq : splitChild? row22938Orientation.signs box22938_15_gram21_run0 0 0 0 5 (190350343597934) false = box22938_15_gram21_left := by decide +kernel

private def box22938_15_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_15_gram21_run0 0 0 0 5 (190350343597934) true).map Grid.toRows)
private def box22938_15_gram21_right : Option (Grid 12) := box22938_15_gram21_rightRows.map Grid.ofRows
private theorem box22938_15_gram21_right_eq : splitChild? row22938Orientation.signs box22938_15_gram21_run0 0 0 0 5 (190350343597934) true = box22938_15_gram21_right := by decide +kernel

private def box22938_15_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram21_left.bind (run row22938Orientation.signs 32 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6b8759863615298329632853291328132b86185618261645192319640213063103210b29892b6b8759863b2539043b16261529832963285328132b861856182616451923143909640213063103210b365b2539043b162635261528132439021303210b253645121606150324021303210b1654253605243514051615021505310))).map Grid.toRows)
private def box22938_15_gram22_run0 : Option (Grid 12) := box22938_15_gram22_run0Rows.map Grid.ofRows
private theorem box22938_15_gram22_run0_eq : (box22938_15_gram21_left.bind (run row22938Orientation.signs 32 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6b8759863615298329632853291328132b86185618261645192319640213063103210b29892b6b8759863b2539043b16261529832963285328132b861856182616451923143909640213063103210b365b2539043b162635261528132439021303210b253645121606150324021303210b1654253605243514051615021505310)) = box22938_15_gram22_run0 := by decide +kernel

private def box22938_15_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram22_run0.bind (run row22938Orientation.signs 32 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6b8759863615298329632853291328132b86185618261645192319640213063103210b29892b6b8759863b2539043b16261529832963285328132b86185618261))).map Grid.toRows)
private def box22938_15_gram22_run32 : Option (Grid 12) := box22938_15_gram22_run32Rows.map Grid.ofRows
private theorem box22938_15_gram22_run32_eq : (box22938_15_gram22_run0.bind (run row22938Orientation.signs 32 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6b8759863615298329632853291328132b86185618261645192319640213063103210b29892b6b8759863b2539043b16261529832963285328132b86185618261)) = box22938_15_gram22_run32 := by decide +kernel

private def box22938_15_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram22_run32.bind (run row22938Orientation.signs 32 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6))).map Grid.toRows)
private def box22938_15_gram22_run64 : Option (Grid 12) := box22938_15_gram22_run64Rows.map Grid.ofRows
private theorem box22938_15_gram22_run64_eq : (box22938_15_gram22_run32.bind (run row22938Orientation.signs 32 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6)) = box22938_15_gram22_run64 := by decide +kernel

private def box22938_15_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram22_run64.bind (run row22938Orientation.signs 8 0xb89698b5b895b89298328532b8618561))).map Grid.toRows)
private def box22938_15_gram22_run96 : Option (Grid 12) := box22938_15_gram22_run96Rows.map Grid.ofRows
private theorem box22938_15_gram22_run96_eq : (box22938_15_gram22_run64.bind (run row22938Orientation.signs 8 0xb89698b5b895b89298328532b8618561)) = box22938_15_gram22_run96 := by decide +kernel

private theorem box22938_15_gram22_run : box22938_15_gram21_left.bind (run row22938Orientation.signs 104 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6b8759863615298329632853291328132b86185618261645192319640213063103210b29892b6b8759863b2539043b16261529832963285328132b861856182616451923143909640213063103210b365b2539043b162635261528132439021303210b253645121606150324021303210b1654253605243514051615021505310) = box22938_15_gram22_run96 :=
  run_from_eq row22938Orientation.signs 32 72 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6b8759863615298329632853291328132b86185618261645192319640213063103210b29892b6b8759863b2539043b16261529832963285328132b861856182616451923143909640213063103210b365b2539043b162635261528132439021303210b253645121606150324021303210b1654253605243514051615021505310 box22938_15_gram22_run0_eq (run_from_eq row22938Orientation.signs 32 40 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6b8759863615298329632853291328132b86185618261645192319640213063103210b29892b6b8759863b2539043b16261529832963285328132b86185618261 box22938_15_gram22_run32_eq (run_from_eq row22938Orientation.signs 32 8 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6 box22938_15_gram22_run64_eq (box22938_15_gram22_run96_eq)))

def box22938_15_gram22 : Tree 12 := .close 104 0xb89698b5b895b89298328532b861856182619541923192b6b896b1626152983296329132813282619640213063103210b29892b6b89661529832963281328261923190319640213063103210b29892b6b8759863615298329632853291328132b86185618261645192319640213063103210b29892b6b8759863b2539043b16261529832963285328132b861856182616451923143909640213063103210b365b2539043b162635261528132439021303210b253645121606150324021303210b1654253605243514051615021505310
private theorem box22938_15_gram22_checked : box22938_15_gram22.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram21_left = true :=
  Tree.checkToFrom_close_eq box22938_15_gram22_run (by decide +kernel)

private def box22938_15_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram21_right.bind (run row22938Orientation.signs 17 0x30b6b395b095b075b065539450944093954390436352605243514051953195305310))).map Grid.toRows)
private def box22938_15_gram23_run0 : Option (Grid 12) := box22938_15_gram23_run0Rows.map Grid.ofRows
private theorem box22938_15_gram23_run0_eq : (box22938_15_gram21_right.bind (run row22938Orientation.signs 17 0x30b6b395b095b075b065539450944093954390436352605243514051953195305310)) = box22938_15_gram23_run0 := by decide +kernel

private theorem box22938_15_gram23_run : box22938_15_gram21_right.bind (run row22938Orientation.signs 17 0x30b6b395b095b075b065539450944093954390436352605243514051953195305310) = box22938_15_gram23_run0 :=
  box22938_15_gram23_run0_eq

def box22938_15_gram23 : Tree 12 := .close 17 0x30b6b395b095b075b065539450944093954390436352605243514051953195305310
private theorem box22938_15_gram23_checked : box22938_15_gram23.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram21_right = true :=
  Tree.checkToFrom_close_eq box22938_15_gram23_run (by decide +kernel)

def box22938_15_gram21 : Tree 12 := .split 1 0x9143 0 5 (190350343597934) box22938_15_gram22 box22938_15_gram23
private theorem box22938_15_gram21_checked : box22938_15_gram21.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram20_left = true :=
  Tree.checkToFrom_split_eq box22938_15_gram21_run box22938_15_gram21_left_eq box22938_15_gram21_right_eq box22938_15_gram22_checked box22938_15_gram23_checked

private def box22938_15_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_15_gram20_right.bind (run row22938Orientation.signs 12 0x409390414031439043109143904340314390431040514031))).map Grid.toRows)
private def box22938_15_gram24_run0 : Option (Grid 12) := box22938_15_gram24_run0Rows.map Grid.ofRows
private theorem box22938_15_gram24_run0_eq : (box22938_15_gram20_right.bind (run row22938Orientation.signs 12 0x409390414031439043109143904340314390431040514031)) = box22938_15_gram24_run0 := by decide +kernel

private theorem box22938_15_gram24_run : box22938_15_gram20_right.bind (run row22938Orientation.signs 12 0x409390414031439043109143904340314390431040514031) = box22938_15_gram24_run0 :=
  box22938_15_gram24_run0_eq

def box22938_15_gram24 : Tree 12 := .close 12 0x409390414031439043109143904340314390431040514031
private theorem box22938_15_gram24_checked : box22938_15_gram24.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram20_right = true :=
  Tree.checkToFrom_close_eq box22938_15_gram24_run (by decide +kernel)

def box22938_15_gram20 : Tree 12 := .split 13 0x4351432142534321213032104382423143902160605240515310 4 5 (190278338161935) box22938_15_gram21 box22938_15_gram24
private theorem box22938_15_gram20_checked : box22938_15_gram20.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram18_right = true :=
  Tree.checkToFrom_split_eq box22938_15_gram20_run box22938_15_gram20_left_eq box22938_15_gram20_right_eq box22938_15_gram21_checked box22938_15_gram24_checked

def box22938_15_gram18 : Tree 12 := .split 3 0x426564514251 0 5 (171001829546430) box22938_15_gram19 box22938_15_gram20
private theorem box22938_15_gram18_checked : box22938_15_gram18.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram10_right = true :=
  Tree.checkToFrom_split_eq box22938_15_gram18_run box22938_15_gram18_left_eq box22938_15_gram18_right_eq box22938_15_gram19_checked box22938_15_gram20_checked

def box22938_15_gram10 : Tree 12 := .split 9 0x708261525021923021303210213032102160 4 5 (170857818674432) box22938_15_gram11 box22938_15_gram18
private theorem box22938_15_gram10_checked : box22938_15_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_15_gram10_run box22938_15_gram10_left_eq box22938_15_gram10_right_eq box22938_15_gram11_checked box22938_15_gram18_checked

def box22938_15_gram0 : Tree 12 := .split 3 0x76b521657382 4 5 (132016779699426) box22938_15_gram1 box22938_15_gram10
private theorem box22938_15_gram0_checked : box22938_15_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_15_start = true :=
  Tree.checkToFrom_split_eq box22938_15_gram0_run box22938_15_gram0_left_eq box22938_15_gram0_right_eq box22938_15_gram1_checked box22938_15_gram10_checked

def box22938_15 : CoherenceTree 12 := .box box22938_15_gram0

theorem box22938_15_checked : box22938_15.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (209329421742506, 209698857649439) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (209329421742506, 209698857649439)) (t := box22938_15_gram0)
    box22938_15_start_eq box22938_15_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
