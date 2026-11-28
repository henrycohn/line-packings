module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box22938_5_start : Option (Grid 12) := box22938_5_startRows.map Grid.ofRows
private theorem box22938_5_start_eq : (some (angleStart row22938Pattern row22938Cuts (205635062673177, 206004498580110))) = box22938_5_start := by decide +kernel

private def box22938_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_start.bind (run row22938Orientation.signs 7 0x9230213032106481a28121602130))).map Grid.toRows)
private def box22938_5_gram0_run0 : Option (Grid 12) := box22938_5_gram0_run0Rows.map Grid.ofRows
private theorem box22938_5_gram0_run0_eq : (box22938_5_start.bind (run row22938Orientation.signs 7 0x9230213032106481a28121602130)) = box22938_5_gram0_run0 := by decide +kernel

private theorem box22938_5_gram0_run : box22938_5_start.bind (run row22938Orientation.signs 7 0x9230213032106481a28121602130) = box22938_5_gram0_run0 :=
  box22938_5_gram0_run0_eq

private def box22938_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram0_run0 0 0 4 5 (121601322672337) false).map Grid.toRows)
private def box22938_5_gram0_left : Option (Grid 12) := box22938_5_gram0_leftRows.map Grid.ofRows
private theorem box22938_5_gram0_left_eq : splitChild? row22938Orientation.signs box22938_5_gram0_run0 0 0 4 5 (121601322672337) false = box22938_5_gram0_left := by decide +kernel

private def box22938_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram0_run0 0 0 4 5 (121601322672337) true).map Grid.toRows)
private def box22938_5_gram0_right : Option (Grid 12) := box22938_5_gram0_rightRows.map Grid.ofRows
private theorem box22938_5_gram0_right_eq : splitChild? row22938Orientation.signs box22938_5_gram0_run0 0 0 4 5 (121601322672337) true = box22938_5_gram0_right := by decide +kernel

private def box22938_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram0_left.bind (run row22938Orientation.signs 12 0x954163528532548132105021213032108532435121303210))).map Grid.toRows)
private def box22938_5_gram1_run0 : Option (Grid 12) := box22938_5_gram1_run0Rows.map Grid.ofRows
private theorem box22938_5_gram1_run0_eq : (box22938_5_gram0_left.bind (run row22938Orientation.signs 12 0x954163528532548132105021213032108532435121303210)) = box22938_5_gram1_run0 := by decide +kernel

private theorem box22938_5_gram1_run : box22938_5_gram0_left.bind (run row22938Orientation.signs 12 0x954163528532548132105021213032108532435121303210) = box22938_5_gram1_run0 :=
  box22938_5_gram1_run0_eq

private def box22938_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram1_run0 0 0 4 5 (79399766265177) false).map Grid.toRows)
private def box22938_5_gram1_left : Option (Grid 12) := box22938_5_gram1_leftRows.map Grid.ofRows
private theorem box22938_5_gram1_left_eq : splitChild? row22938Orientation.signs box22938_5_gram1_run0 0 0 4 5 (79399766265177) false = box22938_5_gram1_left := by decide +kernel

private def box22938_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram1_run0 0 0 4 5 (79399766265177) true).map Grid.toRows)
private def box22938_5_gram1_right : Option (Grid 12) := box22938_5_gram1_rightRows.map Grid.ofRows
private theorem box22938_5_gram1_right_eq : splitChild? row22938Orientation.signs box22938_5_gram1_run0 0 0 4 5 (79399766265177) true = box22938_5_gram1_right := by decide +kernel

private def box22938_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram1_left.bind (run row22938Orientation.signs 13 0xb394b354b453534143b9b386b485b875b8548754845143518541))).map Grid.toRows)
private def box22938_5_gram2_run0 : Option (Grid 12) := box22938_5_gram2_run0Rows.map Grid.ofRows
private theorem box22938_5_gram2_run0_eq : (box22938_5_gram1_left.bind (run row22938Orientation.signs 13 0xb394b354b453534143b9b386b485b875b8548754845143518541)) = box22938_5_gram2_run0 := by decide +kernel

private theorem box22938_5_gram2_run : box22938_5_gram1_left.bind (run row22938Orientation.signs 13 0xb394b354b453534143b9b386b485b875b8548754845143518541) = box22938_5_gram2_run0 :=
  box22938_5_gram2_run0_eq

def box22938_5_gram2 : Tree 12 := .close 13 0xb394b354b453534143b9b386b485b875b8548754845143518541
private theorem box22938_5_gram2_checked : box22938_5_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_5_gram2_run (by decide +kernel)

private def box22938_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251))).map Grid.toRows)
private def box22938_5_gram3_run0 : Option (Grid 12) := box22938_5_gram3_run0Rows.map Grid.ofRows
private theorem box22938_5_gram3_run0_eq : (box22938_5_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251)) = box22938_5_gram3_run0 := by decide +kernel

private theorem box22938_5_gram3_run : box22938_5_gram1_right.bind (run row22938Orientation.signs 3 0x964064324251) = box22938_5_gram3_run0 :=
  box22938_5_gram3_run0_eq

private def box22938_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram3_run0 0 0 0 5 (165683688952970) false).map Grid.toRows)
private def box22938_5_gram3_left : Option (Grid 12) := box22938_5_gram3_leftRows.map Grid.ofRows
private theorem box22938_5_gram3_left_eq : splitChild? row22938Orientation.signs box22938_5_gram3_run0 0 0 0 5 (165683688952970) false = box22938_5_gram3_left := by decide +kernel

private def box22938_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram3_run0 0 0 0 5 (165683688952970) true).map Grid.toRows)
private def box22938_5_gram3_right : Option (Grid 12) := box22938_5_gram3_rightRows.map Grid.ofRows
private theorem box22938_5_gram3_right_eq : splitChild? row22938Orientation.signs box22938_5_gram3_run0 0 0 0 5 (165683688952970) true = box22938_5_gram3_right := by decide +kernel

private def box22938_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram3_left.bind (run row22938Orientation.signs 19 0x92a797b5956292319160216096409540213061203210a28792b62165b2536152605264502150))).map Grid.toRows)
private def box22938_5_gram4_run0 : Option (Grid 12) := box22938_5_gram4_run0Rows.map Grid.ofRows
private theorem box22938_5_gram4_run0_eq : (box22938_5_gram3_left.bind (run row22938Orientation.signs 19 0x92a797b5956292319160216096409540213061203210a28792b62165b2536152605264502150)) = box22938_5_gram4_run0 := by decide +kernel

private theorem box22938_5_gram4_run : box22938_5_gram3_left.bind (run row22938Orientation.signs 19 0x92a797b5956292319160216096409540213061203210a28792b62165b2536152605264502150) = box22938_5_gram4_run0 :=
  box22938_5_gram4_run0_eq

def box22938_5_gram4 : Tree 12 := .close 19 0x92a797b5956292319160216096409540213061203210a28792b62165b2536152605264502150
private theorem box22938_5_gram4_checked : box22938_5_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_5_gram4_run (by decide +kernel)

private def box22938_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram3_right.bind (run row22938Orientation.signs 22 0x40b9b497b09797b57095b06550929582983285619231749091822130321092a797b561522160954060524051))).map Grid.toRows)
private def box22938_5_gram5_run0 : Option (Grid 12) := box22938_5_gram5_run0Rows.map Grid.ofRows
private theorem box22938_5_gram5_run0_eq : (box22938_5_gram3_right.bind (run row22938Orientation.signs 22 0x40b9b497b09797b57095b06550929582983285619231749091822130321092a797b561522160954060524051)) = box22938_5_gram5_run0 := by decide +kernel

private theorem box22938_5_gram5_run : box22938_5_gram3_right.bind (run row22938Orientation.signs 22 0x40b9b497b09797b57095b06550929582983285619231749091822130321092a797b561522160954060524051) = box22938_5_gram5_run0 :=
  box22938_5_gram5_run0_eq

def box22938_5_gram5 : Tree 12 := .close 22 0x40b9b497b09797b57095b06550929582983285619231749091822130321092a797b561522160954060524051
private theorem box22938_5_gram5_checked : box22938_5_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_5_gram5_run (by decide +kernel)

def box22938_5_gram3 : Tree 12 := .split 3 0x964064324251 0 5 (165683688952970) box22938_5_gram4 box22938_5_gram5
private theorem box22938_5_gram3_checked : box22938_5_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_5_gram3_run box22938_5_gram3_left_eq box22938_5_gram3_right_eq box22938_5_gram4_checked box22938_5_gram5_checked

def box22938_5_gram1 : Tree 12 := .split 12 0x954163528532548132105021213032108532435121303210 4 5 (79399766265177) box22938_5_gram2 box22938_5_gram3
private theorem box22938_5_gram1_checked : box22938_5_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_5_gram1_run box22938_5_gram1_left_eq box22938_5_gram1_right_eq box22938_5_gram2_checked box22938_5_gram3_checked

private def box22938_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram0_right.bind (run row22938Orientation.signs 7 0x8561502121303210615221303210))).map Grid.toRows)
private def box22938_5_gram6_run0 : Option (Grid 12) := box22938_5_gram6_run0Rows.map Grid.ofRows
private theorem box22938_5_gram6_run0_eq : (box22938_5_gram0_right.bind (run row22938Orientation.signs 7 0x8561502121303210615221303210)) = box22938_5_gram6_run0 := by decide +kernel

private theorem box22938_5_gram6_run : box22938_5_gram0_right.bind (run row22938Orientation.signs 7 0x8561502121303210615221303210) = box22938_5_gram6_run0 :=
  box22938_5_gram6_run0_eq

private def box22938_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram6_run0 0 0 4 5 (163802910626223) false).map Grid.toRows)
private def box22938_5_gram6_left : Option (Grid 12) := box22938_5_gram6_leftRows.map Grid.ofRows
private theorem box22938_5_gram6_left_eq : splitChild? row22938Orientation.signs box22938_5_gram6_run0 0 0 4 5 (163802910626223) false = box22938_5_gram6_left := by decide +kernel

private def box22938_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram6_run0 0 0 4 5 (163802910626223) true).map Grid.toRows)
private def box22938_5_gram6_right : Option (Grid 12) := box22938_5_gram6_rightRows.map Grid.ofRows
private theorem box22938_5_gram6_right_eq : splitChild? row22938Orientation.signs box22938_5_gram6_run0 0 0 4 5 (163802910626223) true = box22938_5_gram6_right := by decide +kernel

private def box22938_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram6_left.bind (run row22938Orientation.signs 21 0x972092a797b57095958290729832954192a797b5709595829182983292a797b595419231954091404051))).map Grid.toRows)
private def box22938_5_gram7_run0 : Option (Grid 12) := box22938_5_gram7_run0Rows.map Grid.ofRows
private theorem box22938_5_gram7_run0_eq : (box22938_5_gram6_left.bind (run row22938Orientation.signs 21 0x972092a797b57095958290729832954192a797b5709595829182983292a797b595419231954091404051)) = box22938_5_gram7_run0 := by decide +kernel

private theorem box22938_5_gram7_run : box22938_5_gram6_left.bind (run row22938Orientation.signs 21 0x972092a797b57095958290729832954192a797b5709595829182983292a797b595419231954091404051) = box22938_5_gram7_run0 :=
  box22938_5_gram7_run0_eq

def box22938_5_gram7 : Tree 12 := .close 21 0x972092a797b57095958290729832954192a797b5709595829182983292a797b595419231954091404051
private theorem box22938_5_gram7_checked : box22938_5_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram6_left = true :=
  Tree.checkToFrom_close_eq box22938_5_gram7_run (by decide +kernel)

private def box22938_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram6_right.bind (run row22938Orientation.signs 1 0x6451))).map Grid.toRows)
private def box22938_5_gram8_run0 : Option (Grid 12) := box22938_5_gram8_run0Rows.map Grid.ofRows
private theorem box22938_5_gram8_run0_eq : (box22938_5_gram6_right.bind (run row22938Orientation.signs 1 0x6451)) = box22938_5_gram8_run0 := by decide +kernel

private theorem box22938_5_gram8_run : box22938_5_gram6_right.bind (run row22938Orientation.signs 1 0x6451) = box22938_5_gram8_run0 :=
  box22938_5_gram8_run0_eq

private def box22938_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram8_run0 0 0 0 5 (165683688952970) false).map Grid.toRows)
private def box22938_5_gram8_left : Option (Grid 12) := box22938_5_gram8_leftRows.map Grid.ofRows
private theorem box22938_5_gram8_left_eq : splitChild? row22938Orientation.signs box22938_5_gram8_run0 0 0 0 5 (165683688952970) false = box22938_5_gram8_left := by decide +kernel

private def box22938_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram8_run0 0 0 0 5 (165683688952970) true).map Grid.toRows)
private def box22938_5_gram8_right : Option (Grid 12) := box22938_5_gram8_rightRows.map Grid.ofRows
private theorem box22938_5_gram8_right_eq : splitChild? row22938Orientation.signs box22938_5_gram8_run0 0 0 0 5 (165683688952970) true = box22938_5_gram8_right := by decide +kernel

private def box22938_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram8_left.bind (run row22938Orientation.signs 23 0x319291322130321092b62165b2536152963292319160216096402130631053103210216561526052405150212150))).map Grid.toRows)
private def box22938_5_gram9_run0 : Option (Grid 12) := box22938_5_gram9_run0Rows.map Grid.ofRows
private theorem box22938_5_gram9_run0_eq : (box22938_5_gram8_left.bind (run row22938Orientation.signs 23 0x319291322130321092b62165b2536152963292319160216096402130631053103210216561526052405150212150)) = box22938_5_gram9_run0 := by decide +kernel

private theorem box22938_5_gram9_run : box22938_5_gram8_left.bind (run row22938Orientation.signs 23 0x319291322130321092b62165b2536152963292319160216096402130631053103210216561526052405150212150) = box22938_5_gram9_run0 :=
  box22938_5_gram9_run0_eq

def box22938_5_gram9 : Tree 12 := .close 23 0x319291322130321092b62165b2536152963292319160216096402130631053103210216561526052405150212150
private theorem box22938_5_gram9_checked : box22938_5_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box22938_5_gram9_run (by decide +kernel)

private def box22938_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram8_right.bind (run row22938Orientation.signs 9 0x708264512130321061528061216060525310))).map Grid.toRows)
private def box22938_5_gram10_run0 : Option (Grid 12) := box22938_5_gram10_run0Rows.map Grid.ofRows
private theorem box22938_5_gram10_run0_eq : (box22938_5_gram8_right.bind (run row22938Orientation.signs 9 0x708264512130321061528061216060525310)) = box22938_5_gram10_run0 := by decide +kernel

private theorem box22938_5_gram10_run : box22938_5_gram8_right.bind (run row22938Orientation.signs 9 0x708264512130321061528061216060525310) = box22938_5_gram10_run0 :=
  box22938_5_gram10_run0_eq

private def box22938_5_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram10_run0 0 0 4 5 (184903704603166) false).map Grid.toRows)
private def box22938_5_gram10_left : Option (Grid 12) := box22938_5_gram10_leftRows.map Grid.ofRows
private theorem box22938_5_gram10_left_eq : splitChild? row22938Orientation.signs box22938_5_gram10_run0 0 0 4 5 (184903704603166) false = box22938_5_gram10_left := by decide +kernel

private def box22938_5_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_5_gram10_run0 0 0 4 5 (184903704603166) true).map Grid.toRows)
private def box22938_5_gram10_right : Option (Grid 12) := box22938_5_gram10_rightRows.map Grid.ofRows
private theorem box22938_5_gram10_right_eq : splitChild? row22938Orientation.signs box22938_5_gram10_run0 0 0 4 5 (184903704603166) true = box22938_5_gram10_right := by decide +kernel

private def box22938_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram10_left.bind (run row22938Orientation.signs 18 0x972092a797b57095954197b5914343519541923143214390916043509640954042654051))).map Grid.toRows)
private def box22938_5_gram11_run0 : Option (Grid 12) := box22938_5_gram11_run0Rows.map Grid.ofRows
private theorem box22938_5_gram11_run0_eq : (box22938_5_gram10_left.bind (run row22938Orientation.signs 18 0x972092a797b57095954197b5914343519541923143214390916043509640954042654051)) = box22938_5_gram11_run0 := by decide +kernel

private theorem box22938_5_gram11_run : box22938_5_gram10_left.bind (run row22938Orientation.signs 18 0x972092a797b57095954197b5914343519541923143214390916043509640954042654051) = box22938_5_gram11_run0 :=
  box22938_5_gram11_run0_eq

def box22938_5_gram11 : Tree 12 := .close 18 0x972092a797b57095954197b5914343519541923143214390916043509640954042654051
private theorem box22938_5_gram11_checked : box22938_5_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram10_left = true :=
  Tree.checkToFrom_close_eq box22938_5_gram11_run (by decide +kernel)

private def box22938_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_5_gram10_right.bind (run row22938Orientation.signs 30 0xb490b460b4304310b395b075b365b0659543904363526052954153415041403143903240431042539143435153414231403143214390426564514051))).map Grid.toRows)
private def box22938_5_gram12_run0 : Option (Grid 12) := box22938_5_gram12_run0Rows.map Grid.ofRows
private theorem box22938_5_gram12_run0_eq : (box22938_5_gram10_right.bind (run row22938Orientation.signs 30 0xb490b460b4304310b395b075b365b0659543904363526052954153415041403143903240431042539143435153414231403143214390426564514051)) = box22938_5_gram12_run0 := by decide +kernel

private theorem box22938_5_gram12_run : box22938_5_gram10_right.bind (run row22938Orientation.signs 30 0xb490b460b4304310b395b075b365b0659543904363526052954153415041403143903240431042539143435153414231403143214390426564514051) = box22938_5_gram12_run0 :=
  box22938_5_gram12_run0_eq

def box22938_5_gram12 : Tree 12 := .close 30 0xb490b460b4304310b395b075b365b0659543904363526052954153415041403143903240431042539143435153414231403143214390426564514051
private theorem box22938_5_gram12_checked : box22938_5_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram10_right = true :=
  Tree.checkToFrom_close_eq box22938_5_gram12_run (by decide +kernel)

def box22938_5_gram10 : Tree 12 := .split 9 0x708264512130321061528061216060525310 4 5 (184903704603166) box22938_5_gram11 box22938_5_gram12
private theorem box22938_5_gram10_checked : box22938_5_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box22938_5_gram10_run box22938_5_gram10_left_eq box22938_5_gram10_right_eq box22938_5_gram11_checked box22938_5_gram12_checked

def box22938_5_gram8 : Tree 12 := .split 1 0x6451 0 5 (165683688952970) box22938_5_gram9 box22938_5_gram10
private theorem box22938_5_gram8_checked : box22938_5_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_5_gram8_run box22938_5_gram8_left_eq box22938_5_gram8_right_eq box22938_5_gram9_checked box22938_5_gram10_checked

def box22938_5_gram6 : Tree 12 := .split 7 0x8561502121303210615221303210 4 5 (163802910626223) box22938_5_gram7 box22938_5_gram8
private theorem box22938_5_gram6_checked : box22938_5_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_5_gram6_run box22938_5_gram6_left_eq box22938_5_gram6_right_eq box22938_5_gram7_checked box22938_5_gram8_checked

def box22938_5_gram0 : Tree 12 := .split 7 0x9230213032106481a28121602130 4 5 (121601322672337) box22938_5_gram1 box22938_5_gram6
private theorem box22938_5_gram0_checked : box22938_5_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_5_start = true :=
  Tree.checkToFrom_split_eq box22938_5_gram0_run box22938_5_gram0_left_eq box22938_5_gram0_right_eq box22938_5_gram1_checked box22938_5_gram6_checked

def box22938_5 : CoherenceTree 12 := .box box22938_5_gram0

theorem box22938_5_checked : box22938_5.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box22938_5_gram0)
    box22938_5_start_eq box22938_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
