module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (206004498580110, 206373934487043)))).map Grid.toRows)
private def box22938_6_start : Option (Grid 12) := box22938_6_startRows.map Grid.ofRows
private theorem box22938_6_start_eq : (some (angleStart row22938Pattern row22938Cuts (206004498580110, 206373934487043))) = box22938_6_start := by decide +kernel

private def box22938_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_start.bind (run row22938Orientation.signs 13 0x92302130321021303210a28776b5216561526481216021303210))).map Grid.toRows)
private def box22938_6_gram0_run0 : Option (Grid 12) := box22938_6_gram0_run0Rows.map Grid.ofRows
private theorem box22938_6_gram0_run0_eq : (box22938_6_start.bind (run row22938Orientation.signs 13 0x92302130321021303210a28776b5216561526481216021303210)) = box22938_6_gram0_run0 := by decide +kernel

private theorem box22938_6_gram0_run : box22938_6_start.bind (run row22938Orientation.signs 13 0x92302130321021303210a28776b5216561526481216021303210) = box22938_6_gram0_run0 :=
  box22938_6_gram0_run0_eq

private def box22938_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram0_run0 0 0 4 5 (122626563050737) false).map Grid.toRows)
private def box22938_6_gram0_left : Option (Grid 12) := box22938_6_gram0_leftRows.map Grid.ofRows
private theorem box22938_6_gram0_left_eq : splitChild? row22938Orientation.signs box22938_6_gram0_run0 0 0 4 5 (122626563050737) false = box22938_6_gram0_left := by decide +kernel

private def box22938_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram0_run0 0 0 4 5 (122626563050737) true).map Grid.toRows)
private def box22938_6_gram0_right : Option (Grid 12) := box22938_6_gram0_rightRows.map Grid.ofRows
private theorem box22938_6_gram0_right_eq : splitChild? row22938Orientation.signs box22938_6_gram0_run0 0 0 4 5 (122626563050737) true = box22938_6_gram0_right := by decide +kernel

private def box22938_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram0_left.bind (run row22938Orientation.signs 14 0x63528532548195413210853221602130321060524351502121303210))).map Grid.toRows)
private def box22938_6_gram1_run0 : Option (Grid 12) := box22938_6_gram1_run0Rows.map Grid.ofRows
private theorem box22938_6_gram1_run0_eq : (box22938_6_gram0_left.bind (run row22938Orientation.signs 14 0x63528532548195413210853221602130321060524351502121303210)) = box22938_6_gram1_run0 := by decide +kernel

private theorem box22938_6_gram1_run : box22938_6_gram0_left.bind (run row22938Orientation.signs 14 0x63528532548195413210853221602130321060524351502121303210) = box22938_6_gram1_run0 :=
  box22938_6_gram1_run0_eq

private def box22938_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram1_run0 0 0 4 5 (80752913296191) false).map Grid.toRows)
private def box22938_6_gram1_left : Option (Grid 12) := box22938_6_gram1_leftRows.map Grid.ofRows
private theorem box22938_6_gram1_left_eq : splitChild? row22938Orientation.signs box22938_6_gram1_run0 0 0 4 5 (80752913296191) false = box22938_6_gram1_left := by decide +kernel

private def box22938_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram1_run0 0 0 4 5 (80752913296191) true).map Grid.toRows)
private def box22938_6_gram1_right : Option (Grid 12) := box22938_6_gram1_rightRows.map Grid.ofRows
private theorem box22938_6_gram1_right_eq : splitChild? row22938Orientation.signs box22938_6_gram1_run0 0 0 4 5 (80752913296191) true = box22938_6_gram1_right := by decide +kernel

private def box22938_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram1_left.bind (run row22938Orientation.signs 24 0x43b9b38643b5b475b394b854b453438263528432534143b9b386b48574854285b87587654265b8548754845143518541))).map Grid.toRows)
private def box22938_6_gram2_run0 : Option (Grid 12) := box22938_6_gram2_run0Rows.map Grid.ofRows
private theorem box22938_6_gram2_run0_eq : (box22938_6_gram1_left.bind (run row22938Orientation.signs 24 0x43b9b38643b5b475b394b854b453438263528432534143b9b386b48574854285b87587654265b8548754845143518541)) = box22938_6_gram2_run0 := by decide +kernel

private theorem box22938_6_gram2_run : box22938_6_gram1_left.bind (run row22938Orientation.signs 24 0x43b9b38643b5b475b394b854b453438263528432534143b9b386b48574854285b87587654265b8548754845143518541) = box22938_6_gram2_run0 :=
  box22938_6_gram2_run0_eq

def box22938_6_gram2 : Tree 12 := .close 24 0x43b9b38643b5b475b394b854b453438263528432534143b9b386b48574854285b87587654265b8548754845143518541
private theorem box22938_6_gram2_checked : box22938_6_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_6_gram2_run (by decide +kernel)

private def box22938_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram1_right.bind (run row22938Orientation.signs 4 0x9640643242514051))).map Grid.toRows)
private def box22938_6_gram3_run0 : Option (Grid 12) := box22938_6_gram3_run0Rows.map Grid.ofRows
private theorem box22938_6_gram3_run0_eq : (box22938_6_gram1_right.bind (run row22938Orientation.signs 4 0x9640643242514051)) = box22938_6_gram3_run0 := by decide +kernel

private theorem box22938_6_gram3_run : box22938_6_gram1_right.bind (run row22938Orientation.signs 4 0x9640643242514051) = box22938_6_gram3_run0 :=
  box22938_6_gram3_run0_eq

private def box22938_6_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram3_run0 0 0 0 5 (166217045121845) false).map Grid.toRows)
private def box22938_6_gram3_left : Option (Grid 12) := box22938_6_gram3_leftRows.map Grid.ofRows
private theorem box22938_6_gram3_left_eq : splitChild? row22938Orientation.signs box22938_6_gram3_run0 0 0 0 5 (166217045121845) false = box22938_6_gram3_left := by decide +kernel

private def box22938_6_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram3_run0 0 0 0 5 (166217045121845) true).map Grid.toRows)
private def box22938_6_gram3_right : Option (Grid 12) := box22938_6_gram3_rightRows.map Grid.ofRows
private theorem box22938_6_gram3_right_eq : splitChild? row22938Orientation.signs box22938_6_gram3_run0 0 0 0 5 (166217045121845) true = box22938_6_gram3_right := by decide +kernel

private def box22938_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram3_left.bind (run row22938Orientation.signs 21 0x92a797b595629231916021609640954021306120321092b62165b2536152605240515021645021505310))).map Grid.toRows)
private def box22938_6_gram4_run0 : Option (Grid 12) := box22938_6_gram4_run0Rows.map Grid.ofRows
private theorem box22938_6_gram4_run0_eq : (box22938_6_gram3_left.bind (run row22938Orientation.signs 21 0x92a797b595629231916021609640954021306120321092b62165b2536152605240515021645021505310)) = box22938_6_gram4_run0 := by decide +kernel

private theorem box22938_6_gram4_run : box22938_6_gram3_left.bind (run row22938Orientation.signs 21 0x92a797b595629231916021609640954021306120321092b62165b2536152605240515021645021505310) = box22938_6_gram4_run0 :=
  box22938_6_gram4_run0_eq

def box22938_6_gram4 : Tree 12 := .close 21 0x92a797b595629231916021609640954021306120321092b62165b2536152605240515021645021505310
private theorem box22938_6_gram4_checked : box22938_6_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_6_gram4_run (by decide +kernel)

private def box22938_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram3_right.bind (run row22938Orientation.signs 15 0x952092a797b5958285619231918261529832923192a797b5954091404051))).map Grid.toRows)
private def box22938_6_gram5_run0 : Option (Grid 12) := box22938_6_gram5_run0Rows.map Grid.ofRows
private theorem box22938_6_gram5_run0_eq : (box22938_6_gram3_right.bind (run row22938Orientation.signs 15 0x952092a797b5958285619231918261529832923192a797b5954091404051)) = box22938_6_gram5_run0 := by decide +kernel

private theorem box22938_6_gram5_run : box22938_6_gram3_right.bind (run row22938Orientation.signs 15 0x952092a797b5958285619231918261529832923192a797b5954091404051) = box22938_6_gram5_run0 :=
  box22938_6_gram5_run0_eq

def box22938_6_gram5 : Tree 12 := .close 15 0x952092a797b5958285619231918261529832923192a797b5954091404051
private theorem box22938_6_gram5_checked : box22938_6_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_6_gram5_run (by decide +kernel)

def box22938_6_gram3 : Tree 12 := .split 4 0x9640643242514051 0 5 (166217045121845) box22938_6_gram4 box22938_6_gram5
private theorem box22938_6_gram3_checked : box22938_6_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_6_gram3_run box22938_6_gram3_left_eq box22938_6_gram3_right_eq box22938_6_gram4_checked box22938_6_gram5_checked

def box22938_6_gram1 : Tree 12 := .split 14 0x63528532548195413210853221602130321060524351502121303210 4 5 (80752913296191) box22938_6_gram2 box22938_6_gram3
private theorem box22938_6_gram1_checked : box22938_6_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_6_gram1_run box22938_6_gram1_left_eq box22938_6_gram1_right_eq box22938_6_gram2_checked box22938_6_gram3_checked

private def box22938_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram0_right.bind (run row22938Orientation.signs 5 0x85328561502132106152))).map Grid.toRows)
private def box22938_6_gram6_run0 : Option (Grid 12) := box22938_6_gram6_run0Rows.map Grid.ofRows
private theorem box22938_6_gram6_run0_eq : (box22938_6_gram0_right.bind (run row22938Orientation.signs 5 0x85328561502132106152)) = box22938_6_gram6_run0 := by decide +kernel

private theorem box22938_6_gram6_run : box22938_6_gram0_right.bind (run row22938Orientation.signs 5 0x85328561502132106152) = box22938_6_gram6_run0 :=
  box22938_6_gram6_run0_eq

private def box22938_6_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram6_run0 0 0 4 5 (164500248768890) false).map Grid.toRows)
private def box22938_6_gram6_left : Option (Grid 12) := box22938_6_gram6_leftRows.map Grid.ofRows
private theorem box22938_6_gram6_left_eq : splitChild? row22938Orientation.signs box22938_6_gram6_run0 0 0 4 5 (164500248768890) false = box22938_6_gram6_left := by decide +kernel

private def box22938_6_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram6_run0 0 0 4 5 (164500248768890) true).map Grid.toRows)
private def box22938_6_gram6_right : Option (Grid 12) := box22938_6_gram6_rightRows.map Grid.ofRows
private theorem box22938_6_gram6_right_eq : splitChild? row22938Orientation.signs box22938_6_gram6_run0 0 0 4 5 (164500248768890) true = box22938_6_gram6_right := by decide +kernel

private def box22938_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram6_left.bind (run row22938Orientation.signs 29 0x952092a7509797b570955092907295329541923192a797b57095958298329132954192a797b595829182983292a797b595419231954091404051))).map Grid.toRows)
private def box22938_6_gram7_run0 : Option (Grid 12) := box22938_6_gram7_run0Rows.map Grid.ofRows
private theorem box22938_6_gram7_run0_eq : (box22938_6_gram6_left.bind (run row22938Orientation.signs 29 0x952092a7509797b570955092907295329541923192a797b57095958298329132954192a797b595829182983292a797b595419231954091404051)) = box22938_6_gram7_run0 := by decide +kernel

private theorem box22938_6_gram7_run : box22938_6_gram6_left.bind (run row22938Orientation.signs 29 0x952092a7509797b570955092907295329541923192a797b57095958298329132954192a797b595829182983292a797b595419231954091404051) = box22938_6_gram7_run0 :=
  box22938_6_gram7_run0_eq

def box22938_6_gram7 : Tree 12 := .close 29 0x952092a7509797b570955092907295329541923192a797b57095958298329132954192a797b595829182983292a797b595419231954091404051
private theorem box22938_6_gram7_checked : box22938_6_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram6_left = true :=
  Tree.checkToFrom_close_eq box22938_6_gram7_run (by decide +kernel)

private theorem box22938_6_gram8_run : box22938_6_gram6_right.bind (run row22938Orientation.signs 0 0x0) = box22938_6_gram6_right :=
  run_from_zero row22938Orientation.signs 0 box22938_6_gram6_right

private def box22938_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram6_right 0 0 0 5 (166217045121845) false).map Grid.toRows)
private def box22938_6_gram8_left : Option (Grid 12) := box22938_6_gram8_leftRows.map Grid.ofRows
private theorem box22938_6_gram8_left_eq : splitChild? row22938Orientation.signs box22938_6_gram6_right 0 0 0 5 (166217045121845) false = box22938_6_gram8_left := by decide +kernel

private def box22938_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram6_right 0 0 0 5 (166217045121845) true).map Grid.toRows)
private def box22938_6_gram8_right : Option (Grid 12) := box22938_6_gram8_rightRows.map Grid.ofRows
private theorem box22938_6_gram8_right_eq : splitChild? row22938Orientation.signs box22938_6_gram6_right 0 0 0 5 (166217045121845) true = box22938_6_gram8_right := by decide +kernel

private def box22938_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram8_left.bind (run row22938Orientation.signs 30 0xb5939532b36192315321213053206310321092b62165b253b1626152963295419231916021602130612063103210b165b25361526052502121505310))).map Grid.toRows)
private def box22938_6_gram9_run0 : Option (Grid 12) := box22938_6_gram9_run0Rows.map Grid.ofRows
private theorem box22938_6_gram9_run0_eq : (box22938_6_gram8_left.bind (run row22938Orientation.signs 30 0xb5939532b36192315321213053206310321092b62165b253b1626152963295419231916021602130612063103210b165b25361526052502121505310)) = box22938_6_gram9_run0 := by decide +kernel

private theorem box22938_6_gram9_run : box22938_6_gram8_left.bind (run row22938Orientation.signs 30 0xb5939532b36192315321213053206310321092b62165b253b1626152963295419231916021602130612063103210b165b25361526052502121505310) = box22938_6_gram9_run0 :=
  box22938_6_gram9_run0_eq

def box22938_6_gram9 : Tree 12 := .close 30 0xb5939532b36192315321213053206310321092b62165b253b1626152963295419231916021602130612063103210b165b25361526052502121505310
private theorem box22938_6_gram9_checked : box22938_6_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box22938_6_gram9_run (by decide +kernel)

private def box22938_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram8_right.bind (run row22938Orientation.signs 7 0x6451213032106152216060525310))).map Grid.toRows)
private def box22938_6_gram10_run0 : Option (Grid 12) := box22938_6_gram10_run0Rows.map Grid.ofRows
private theorem box22938_6_gram10_run0_eq : (box22938_6_gram8_right.bind (run row22938Orientation.signs 7 0x6451213032106152216060525310)) = box22938_6_gram10_run0 := by decide +kernel

private theorem box22938_6_gram10_run : box22938_6_gram8_right.bind (run row22938Orientation.signs 7 0x6451213032106152216060525310) = box22938_6_gram10_run0 :=
  box22938_6_gram10_run0_eq

private def box22938_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram10_run0 0 0 4 5 (185437091627966) false).map Grid.toRows)
private def box22938_6_gram10_left : Option (Grid 12) := box22938_6_gram10_leftRows.map Grid.ofRows
private theorem box22938_6_gram10_left_eq : splitChild? row22938Orientation.signs box22938_6_gram10_run0 0 0 4 5 (185437091627966) false = box22938_6_gram10_left := by decide +kernel

private def box22938_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_6_gram10_run0 0 0 4 5 (185437091627966) true).map Grid.toRows)
private def box22938_6_gram10_right : Option (Grid 12) := box22938_6_gram10_rightRows.map Grid.ofRows
private theorem box22938_6_gram10_right_eq : splitChild? row22938Orientation.signs box22938_6_gram10_run0 0 0 4 5 (185437091627966) true = box22938_6_gram10_right := by decide +kernel

private def box22938_6_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram10_left.bind (run row22938Orientation.signs 14 0x972097b57095952092a797b595419231914343514321435042654051))).map Grid.toRows)
private def box22938_6_gram11_run0 : Option (Grid 12) := box22938_6_gram11_run0Rows.map Grid.ofRows
private theorem box22938_6_gram11_run0_eq : (box22938_6_gram10_left.bind (run row22938Orientation.signs 14 0x972097b57095952092a797b595419231914343514321435042654051)) = box22938_6_gram11_run0 := by decide +kernel

private theorem box22938_6_gram11_run : box22938_6_gram10_left.bind (run row22938Orientation.signs 14 0x972097b57095952092a797b595419231914343514321435042654051) = box22938_6_gram11_run0 :=
  box22938_6_gram11_run0_eq

def box22938_6_gram11 : Tree 12 := .close 14 0x972097b57095952092a797b595419231914343514321435042654051
private theorem box22938_6_gram11_checked : box22938_6_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram10_left = true :=
  Tree.checkToFrom_close_eq box22938_6_gram11_run (by decide +kernel)

private def box22938_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_6_gram10_right.bind (run row22938Orientation.signs 28 0xb4324231b4904390b460b395b075b06595439043504360529541534150414031439043109143904343515341403143214390426564514051))).map Grid.toRows)
private def box22938_6_gram12_run0 : Option (Grid 12) := box22938_6_gram12_run0Rows.map Grid.ofRows
private theorem box22938_6_gram12_run0_eq : (box22938_6_gram10_right.bind (run row22938Orientation.signs 28 0xb4324231b4904390b460b395b075b06595439043504360529541534150414031439043109143904343515341403143214390426564514051)) = box22938_6_gram12_run0 := by decide +kernel

private theorem box22938_6_gram12_run : box22938_6_gram10_right.bind (run row22938Orientation.signs 28 0xb4324231b4904390b460b395b075b06595439043504360529541534150414031439043109143904343515341403143214390426564514051) = box22938_6_gram12_run0 :=
  box22938_6_gram12_run0_eq

def box22938_6_gram12 : Tree 12 := .close 28 0xb4324231b4904390b460b395b075b06595439043504360529541534150414031439043109143904343515341403143214390426564514051
private theorem box22938_6_gram12_checked : box22938_6_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box22938_6_gram12_run (by decide +kernel)

def box22938_6_gram10 : Tree 12 := .split 7 0x6451213032106152216060525310 4 5 (185437091627966) box22938_6_gram11 box22938_6_gram12
private theorem box22938_6_gram10_checked : box22938_6_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box22938_6_gram10_run box22938_6_gram10_left_eq box22938_6_gram10_right_eq box22938_6_gram11_checked box22938_6_gram12_checked

def box22938_6_gram8 : Tree 12 := .split 0 0x0 0 5 (166217045121845) box22938_6_gram9 box22938_6_gram10
private theorem box22938_6_gram8_checked : box22938_6_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_6_gram8_run box22938_6_gram8_left_eq box22938_6_gram8_right_eq box22938_6_gram9_checked box22938_6_gram10_checked

def box22938_6_gram6 : Tree 12 := .split 5 0x85328561502132106152 4 5 (164500248768890) box22938_6_gram7 box22938_6_gram8
private theorem box22938_6_gram6_checked : box22938_6_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_6_gram6_run box22938_6_gram6_left_eq box22938_6_gram6_right_eq box22938_6_gram7_checked box22938_6_gram8_checked

def box22938_6_gram0 : Tree 12 := .split 13 0x92302130321021303210a28776b5216561526481216021303210 4 5 (122626563050737) box22938_6_gram1 box22938_6_gram6
private theorem box22938_6_gram0_checked : box22938_6_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_6_start = true :=
  Tree.checkToFrom_split_eq box22938_6_gram0_run box22938_6_gram0_left_eq box22938_6_gram0_right_eq box22938_6_gram1_checked box22938_6_gram6_checked

def box22938_6 : CoherenceTree 12 := .box box22938_6_gram0

theorem box22938_6_checked : box22938_6.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (206004498580110, 206373934487043) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (206004498580110, 206373934487043)) (t := box22938_6_gram0)
    box22938_6_start_eq box22938_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
