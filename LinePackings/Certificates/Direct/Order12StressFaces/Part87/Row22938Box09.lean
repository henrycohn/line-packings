module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_9_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (207112806300908, 207482242207841)))).map Grid.toRows)
private def box22938_9_start : Option (Grid 12) := box22938_9_startRows.map Grid.ofRows
private theorem box22938_9_start_eq : (some (angleStart row22938Pattern row22938Cuts (207112806300908, 207482242207841))) = box22938_9_start := by decide +kernel

private def box22938_9_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_start.bind (run row22938Orientation.signs 9 0x213032102130321076b52165738264812160))).map Grid.toRows)
private def box22938_9_gram0_run0 : Option (Grid 12) := box22938_9_gram0_run0Rows.map Grid.ofRows
private theorem box22938_9_gram0_run0_eq : (box22938_9_start.bind (run row22938Orientation.signs 9 0x213032102130321076b52165738264812160)) = box22938_9_gram0_run0 := by decide +kernel

private theorem box22938_9_gram0_run : box22938_9_start.bind (run row22938Orientation.signs 9 0x213032102130321076b52165738264812160) = box22938_9_gram0_run0 :=
  box22938_9_gram0_run0_eq

private def box22938_9_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram0_run0 0 0 4 5 (125729341966329) false).map Grid.toRows)
private def box22938_9_gram0_left : Option (Grid 12) := box22938_9_gram0_leftRows.map Grid.ofRows
private theorem box22938_9_gram0_left_eq : splitChild? row22938Orientation.signs box22938_9_gram0_run0 0 0 4 5 (125729341966329) false = box22938_9_gram0_left := by decide +kernel

private def box22938_9_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram0_run0 0 0 4 5 (125729341966329) true).map Grid.toRows)
private def box22938_9_gram0_right : Option (Grid 12) := box22938_9_gram0_rightRows.map Grid.ofRows
private theorem box22938_9_gram0_right_eq : splitChild? row22938Orientation.signs box22938_9_gram0_run0 0 0 4 5 (125729341966329) true = box22938_9_gram0_right := by decide +kernel

private def box22938_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram0_left.bind (run row22938Orientation.signs 15 0x54816352853232102160923021303210a287605243519541502121303210))).map Grid.toRows)
private def box22938_9_gram1_run0 : Option (Grid 12) := box22938_9_gram1_run0Rows.map Grid.ofRows
private theorem box22938_9_gram1_run0_eq : (box22938_9_gram0_left.bind (run row22938Orientation.signs 15 0x54816352853232102160923021303210a287605243519541502121303210)) = box22938_9_gram1_run0 := by decide +kernel

private theorem box22938_9_gram1_run : box22938_9_gram0_left.bind (run row22938Orientation.signs 15 0x54816352853232102160923021303210a287605243519541502121303210) = box22938_9_gram1_run0 :=
  box22938_9_gram1_run0_eq

private def box22938_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram1_run0 0 0 4 5 (84852946164413) false).map Grid.toRows)
private def box22938_9_gram1_left : Option (Grid 12) := box22938_9_gram1_leftRows.map Grid.ofRows
private theorem box22938_9_gram1_left_eq : splitChild? row22938Orientation.signs box22938_9_gram1_run0 0 0 4 5 (84852946164413) false = box22938_9_gram1_left := by decide +kernel

private def box22938_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram1_run0 0 0 4 5 (84852946164413) true).map Grid.toRows)
private def box22938_9_gram1_right : Option (Grid 12) := box22938_9_gram1_rightRows.map Grid.ofRows
private theorem box22938_9_gram1_right_eq : splitChild? row22938Orientation.signs box22938_9_gram1_run0 0 0 4 5 (84852946164413) true = box22938_9_gram1_right := by decide +kernel

private def box22938_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram1_left.bind (run row22938Orientation.signs 32 0x543043b950b6b38653b4b394b094b854b083b453438263528432534150414031b3864285b394b854805443828432b4854285b875b86587548451435142518541))).map Grid.toRows)
private def box22938_9_gram2_run0 : Option (Grid 12) := box22938_9_gram2_run0Rows.map Grid.ofRows
private theorem box22938_9_gram2_run0_eq : (box22938_9_gram1_left.bind (run row22938Orientation.signs 32 0x543043b950b6b38653b4b394b094b854b083b453438263528432534150414031b3864285b394b854805443828432b4854285b875b86587548451435142518541)) = box22938_9_gram2_run0 := by decide +kernel

private theorem box22938_9_gram2_run : box22938_9_gram1_left.bind (run row22938Orientation.signs 32 0x543043b950b6b38653b4b394b094b854b083b453438263528432534150414031b3864285b394b854805443828432b4854285b875b86587548451435142518541) = box22938_9_gram2_run0 :=
  box22938_9_gram2_run0_eq

def box22938_9_gram2 : Tree 12 := .close 32 0x543043b950b6b38653b4b394b094b854b083b453438263528432534150414031b3864285b394b854805443828432b4854285b875b86587548451435142518541
private theorem box22938_9_gram2_checked : box22938_9_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_9_gram2_run (by decide +kernel)

private def box22938_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram1_right.bind (run row22938Orientation.signs 2 0x64324251))).map Grid.toRows)
private def box22938_9_gram3_run0 : Option (Grid 12) := box22938_9_gram3_run0Rows.map Grid.ofRows
private theorem box22938_9_gram3_run0_eq : (box22938_9_gram1_right.bind (run row22938Orientation.signs 2 0x64324251)) = box22938_9_gram3_run0 := by decide +kernel

private theorem box22938_9_gram3_run : box22938_9_gram1_right.bind (run row22938Orientation.signs 2 0x64324251) = box22938_9_gram3_run0 :=
  box22938_9_gram3_run0_eq

private def box22938_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram3_run0 0 0 0 5 (167815125754235) false).map Grid.toRows)
private def box22938_9_gram3_left : Option (Grid 12) := box22938_9_gram3_leftRows.map Grid.ofRows
private theorem box22938_9_gram3_left_eq : splitChild? row22938Orientation.signs box22938_9_gram3_run0 0 0 0 5 (167815125754235) false = box22938_9_gram3_left := by decide +kernel

private def box22938_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram3_run0 0 0 0 5 (167815125754235) true).map Grid.toRows)
private def box22938_9_gram3_right : Option (Grid 12) := box22938_9_gram3_rightRows.map Grid.ofRows
private theorem box22938_9_gram3_right_eq : splitChild? row22938Orientation.signs box22938_9_gram3_run0 0 0 0 5 (167815125754235) true = box22938_9_gram3_right := by decide +kernel

private def box22938_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram3_left.bind (run row22938Orientation.signs 28 0x943292314321429042602160321092b62165b253438261526052425140519231502164909160216096402130612053103210605264502150))).map Grid.toRows)
private def box22938_9_gram4_run0 : Option (Grid 12) := box22938_9_gram4_run0Rows.map Grid.ofRows
private theorem box22938_9_gram4_run0_eq : (box22938_9_gram3_left.bind (run row22938Orientation.signs 28 0x943292314321429042602160321092b62165b253438261526052425140519231502164909160216096402130612053103210605264502150)) = box22938_9_gram4_run0 := by decide +kernel

private theorem box22938_9_gram4_run : box22938_9_gram3_left.bind (run row22938Orientation.signs 28 0x943292314321429042602160321092b62165b253438261526052425140519231502164909160216096402130612053103210605264502150) = box22938_9_gram4_run0 :=
  box22938_9_gram4_run0_eq

def box22938_9_gram4 : Tree 12 := .close 28 0x943292314321429042602160321092b62165b253438261526052425140519231502164909160216096402130612053103210605264502150
private theorem box22938_9_gram4_checked : box22938_9_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_9_gram4_run (by decide +kernel)

private def box22938_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram3_right.bind (run row22938Orientation.signs 22 0x905295415490952092a797b595828561923191826152983292312130321092a797b521609540914060524051))).map Grid.toRows)
private def box22938_9_gram5_run0 : Option (Grid 12) := box22938_9_gram5_run0Rows.map Grid.ofRows
private theorem box22938_9_gram5_run0_eq : (box22938_9_gram3_right.bind (run row22938Orientation.signs 22 0x905295415490952092a797b595828561923191826152983292312130321092a797b521609540914060524051)) = box22938_9_gram5_run0 := by decide +kernel

private theorem box22938_9_gram5_run : box22938_9_gram3_right.bind (run row22938Orientation.signs 22 0x905295415490952092a797b595828561923191826152983292312130321092a797b521609540914060524051) = box22938_9_gram5_run0 :=
  box22938_9_gram5_run0_eq

def box22938_9_gram5 : Tree 12 := .close 22 0x905295415490952092a797b595828561923191826152983292312130321092a797b521609540914060524051
private theorem box22938_9_gram5_checked : box22938_9_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_9_gram5_run (by decide +kernel)

def box22938_9_gram3 : Tree 12 := .split 2 0x64324251 0 5 (167815125754235) box22938_9_gram4 box22938_9_gram5
private theorem box22938_9_gram3_checked : box22938_9_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_9_gram3_run box22938_9_gram3_left_eq box22938_9_gram3_right_eq box22938_9_gram4_checked box22938_9_gram5_checked

def box22938_9_gram1 : Tree 12 := .split 15 0x54816352853232102160923021303210a287605243519541502121303210 4 5 (84852946164413) box22938_9_gram2 box22938_9_gram3
private theorem box22938_9_gram1_checked : box22938_9_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_9_gram1_run box22938_9_gram1_left_eq box22938_9_gram1_right_eq box22938_9_gram2_checked box22938_9_gram3_checked

private def box22938_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram0_right.bind (run row22938Orientation.signs 11 0x50212130321021602130321060525021923021303210))).map Grid.toRows)
private def box22938_9_gram6_run0 : Option (Grid 12) := box22938_9_gram6_run0Rows.map Grid.ofRows
private theorem box22938_9_gram6_run0_eq : (box22938_9_gram0_right.bind (run row22938Orientation.signs 11 0x50212130321021602130321060525021923021303210)) = box22938_9_gram6_run0 := by decide +kernel

private theorem box22938_9_gram6_run : box22938_9_gram0_right.bind (run row22938Orientation.signs 11 0x50212130321021602130321060525021923021303210) = box22938_9_gram6_run0 :=
  box22938_9_gram6_run0_eq

private def box22938_9_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram6_run0 0 0 4 5 (166605792087085) false).map Grid.toRows)
private def box22938_9_gram6_left : Option (Grid 12) := box22938_9_gram6_leftRows.map Grid.ofRows
private theorem box22938_9_gram6_left_eq : splitChild? row22938Orientation.signs box22938_9_gram6_run0 0 0 4 5 (166605792087085) false = box22938_9_gram6_left := by decide +kernel

private def box22938_9_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram6_run0 0 0 4 5 (166605792087085) true).map Grid.toRows)
private def box22938_9_gram6_right : Option (Grid 12) := box22938_9_gram6_rightRows.map Grid.ofRows
private theorem box22938_9_gram6_right_eq : splitChild? row22938Orientation.signs box22938_9_gram6_run0 0 0 4 5 (166605792087085) true = box22938_9_gram6_right := by decide +kernel

private def box22938_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541))).map Grid.toRows)
private def box22938_9_gram7_run0 : Option (Grid 12) := box22938_9_gram7_run0Rows.map Grid.ofRows
private theorem box22938_9_gram7_run0_eq : (box22938_9_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541)) = box22938_9_gram7_run0 := by decide +kernel

private theorem box22938_9_gram7_run : box22938_9_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541) = box22938_9_gram7_run0 :=
  box22938_9_gram7_run0_eq

private def box22938_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram7_run0 0 0 0 5 (167815125754235) false).map Grid.toRows)
private def box22938_9_gram7_left : Option (Grid 12) := box22938_9_gram7_leftRows.map Grid.ofRows
private theorem box22938_9_gram7_left_eq : splitChild? row22938Orientation.signs box22938_9_gram7_run0 0 0 0 5 (167815125754235) false = box22938_9_gram7_left := by decide +kernel

private def box22938_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram7_run0 0 0 0 5 (167815125754235) true).map Grid.toRows)
private def box22938_9_gram7_right : Option (Grid 12) := box22938_9_gram7_rightRows.map Grid.ofRows
private theorem box22938_9_gram7_right_eq : splitChild? row22938Orientation.signs box22938_9_gram7_run0 0 0 0 5 (167815125754235) true = box22938_9_gram7_right := by decide +kernel

private def box22938_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram7_left.bind (run row22938Orientation.signs 32 0x60b9b098b09798b597b57095b875b865b06590838792967298329532853280328561826180619231502121609640954091402130642061205310321092a7a28797b5605242514051502121509540))).map Grid.toRows)
private def box22938_9_gram8_run0 : Option (Grid 12) := box22938_9_gram8_run0Rows.map Grid.ofRows
private theorem box22938_9_gram8_run0_eq : (box22938_9_gram7_left.bind (run row22938Orientation.signs 32 0x60b9b098b09798b597b57095b875b865b06590838792967298329532853280328561826180619231502121609640954091402130642061205310321092a7a28797b5605242514051502121509540)) = box22938_9_gram8_run0 := by decide +kernel

private def box22938_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram8_run0.bind (run row22938Orientation.signs 7 0x60b9b098b09798b597b57095b875))).map Grid.toRows)
private def box22938_9_gram8_run32 : Option (Grid 12) := box22938_9_gram8_run32Rows.map Grid.ofRows
private theorem box22938_9_gram8_run32_eq : (box22938_9_gram8_run0.bind (run row22938Orientation.signs 7 0x60b9b098b09798b597b57095b875)) = box22938_9_gram8_run32 := by decide +kernel

private theorem box22938_9_gram8_run : box22938_9_gram7_left.bind (run row22938Orientation.signs 39 0x60b9b098b09798b597b57095b875b865b06590838792967298329532853280328561826180619231502121609640954091402130642061205310321092a7a28797b5605242514051502121509540) = box22938_9_gram8_run32 :=
  run_from_eq row22938Orientation.signs 32 7 0x60b9b098b09798b597b57095b875b865b06590838792967298329532853280328561826180619231502121609640954091402130642061205310321092a7a28797b5605242514051502121509540 box22938_9_gram8_run0_eq (box22938_9_gram8_run32_eq)

def box22938_9_gram8 : Tree 12 := .close 39 0x60b9b098b09798b597b57095b875b865b06590838792967298329532853280328561826180619231502121609640954091402130642061205310321092a7a28797b5605242514051502121509540
private theorem box22938_9_gram8_checked : box22938_9_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box22938_9_gram8_run (by decide +kernel)

private def box22938_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram7_right.bind (run row22938Orientation.signs 5 0x92313210a28721606052))).map Grid.toRows)
private def box22938_9_gram9_run0 : Option (Grid 12) := box22938_9_gram9_run0Rows.map Grid.ofRows
private theorem box22938_9_gram9_run0_eq : (box22938_9_gram7_right.bind (run row22938Orientation.signs 5 0x92313210a28721606052)) = box22938_9_gram9_run0 := by decide +kernel

private theorem box22938_9_gram9_run : box22938_9_gram7_right.bind (run row22938Orientation.signs 5 0x92313210a28721606052) = box22938_9_gram9_run0 :=
  box22938_9_gram9_run0_eq

private def box22938_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram9_run0 0 0 4 5 (146167567026707) false).map Grid.toRows)
private def box22938_9_gram9_left : Option (Grid 12) := box22938_9_gram9_leftRows.map Grid.ofRows
private theorem box22938_9_gram9_left_eq : splitChild? row22938Orientation.signs box22938_9_gram9_run0 0 0 4 5 (146167567026707) false = box22938_9_gram9_left := by decide +kernel

private def box22938_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram9_run0 0 0 4 5 (146167567026707) true).map Grid.toRows)
private def box22938_9_gram9_right : Option (Grid 12) := box22938_9_gram9_rightRows.map Grid.ofRows
private theorem box22938_9_gram9_right_eq : splitChild? row22938Orientation.signs box22938_9_gram9_run0 0 0 4 5 (146167567026707) true = box22938_9_gram9_right := by decide +kernel

private def box22938_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram9_left.bind (run row22938Orientation.signs 6 0x5092952092a797b595419540))).map Grid.toRows)
private def box22938_9_gram10_run0 : Option (Grid 12) := box22938_9_gram10_run0Rows.map Grid.ofRows
private theorem box22938_9_gram10_run0_eq : (box22938_9_gram9_left.bind (run row22938Orientation.signs 6 0x5092952092a797b595419540)) = box22938_9_gram10_run0 := by decide +kernel

private theorem box22938_9_gram10_run : box22938_9_gram9_left.bind (run row22938Orientation.signs 6 0x5092952092a797b595419540) = box22938_9_gram10_run0 :=
  box22938_9_gram10_run0_eq

def box22938_9_gram10 : Tree 12 := .close 6 0x5092952092a797b595419540
private theorem box22938_9_gram10_checked : box22938_9_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box22938_9_gram10_run (by decide +kernel)

private def box22938_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram9_right.bind (run row22938Orientation.signs 13 0x972092a797b57095925395419140952092a797b5405195419540))).map Grid.toRows)
private def box22938_9_gram11_run0 : Option (Grid 12) := box22938_9_gram11_run0Rows.map Grid.ofRows
private theorem box22938_9_gram11_run0_eq : (box22938_9_gram9_right.bind (run row22938Orientation.signs 13 0x972092a797b57095925395419140952092a797b5405195419540)) = box22938_9_gram11_run0 := by decide +kernel

private theorem box22938_9_gram11_run : box22938_9_gram9_right.bind (run row22938Orientation.signs 13 0x972092a797b57095925395419140952092a797b5405195419540) = box22938_9_gram11_run0 :=
  box22938_9_gram11_run0_eq

def box22938_9_gram11 : Tree 12 := .close 13 0x972092a797b57095925395419140952092a797b5405195419540
private theorem box22938_9_gram11_checked : box22938_9_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram9_right = true :=
  Tree.checkToFrom_close_eq box22938_9_gram11_run (by decide +kernel)

def box22938_9_gram9 : Tree 12 := .split 5 0x92313210a28721606052 4 5 (146167567026707) box22938_9_gram10 box22938_9_gram11
private theorem box22938_9_gram9_checked : box22938_9_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box22938_9_gram9_run box22938_9_gram9_left_eq box22938_9_gram9_right_eq box22938_9_gram10_checked box22938_9_gram11_checked

def box22938_9_gram7 : Tree 12 := .split 3 0x914040519541 0 5 (167815125754235) box22938_9_gram8 box22938_9_gram9
private theorem box22938_9_gram7_checked : box22938_9_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram6_left = true :=
  Tree.checkToFrom_split_eq box22938_9_gram7_run box22938_9_gram7_left_eq box22938_9_gram7_right_eq box22938_9_gram8_checked box22938_9_gram9_checked

private def box22938_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram6_right.bind (run row22938Orientation.signs 1 0x6451))).map Grid.toRows)
private def box22938_9_gram12_run0 : Option (Grid 12) := box22938_9_gram12_run0Rows.map Grid.ofRows
private theorem box22938_9_gram12_run0_eq : (box22938_9_gram6_right.bind (run row22938Orientation.signs 1 0x6451)) = box22938_9_gram12_run0 := by decide +kernel

private theorem box22938_9_gram12_run : box22938_9_gram6_right.bind (run row22938Orientation.signs 1 0x6451) = box22938_9_gram12_run0 :=
  box22938_9_gram12_run0_eq

private def box22938_9_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram12_run0 0 0 0 5 (167815125754235) false).map Grid.toRows)
private def box22938_9_gram12_left : Option (Grid 12) := box22938_9_gram12_leftRows.map Grid.ofRows
private theorem box22938_9_gram12_left_eq : splitChild? row22938Orientation.signs box22938_9_gram12_run0 0 0 0 5 (167815125754235) false = box22938_9_gram12_left := by decide +kernel

private def box22938_9_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram12_run0 0 0 0 5 (167815125754235) true).map Grid.toRows)
private def box22938_9_gram12_right : Option (Grid 12) := box22938_9_gram12_rightRows.map Grid.ofRows
private theorem box22938_9_gram12_right_eq : splitChild? row22938Orientation.signs box22938_9_gram12_run0 0 0 0 5 (167815125754235) true = box22938_9_gram12_right := by decide +kernel

private def box22938_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram12_left.bind (run row22938Orientation.signs 32 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b1652165b253615260524051502121505310))).map Grid.toRows)
private def box22938_9_gram13_run0 : Option (Grid 12) := box22938_9_gram13_run0Rows.map Grid.ofRows
private theorem box22938_9_gram13_run0_eq : (box22938_9_gram12_left.bind (run row22938Orientation.signs 32 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b1652165b253615260524051502121505310)) = box22938_9_gram13_run0 := by decide +kernel

private def box22938_9_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram13_run0.bind (run row22938Orientation.signs 3 0xb5939532b361))).map Grid.toRows)
private def box22938_9_gram13_run32 : Option (Grid 12) := box22938_9_gram13_run32Rows.map Grid.ofRows
private theorem box22938_9_gram13_run32_eq : (box22938_9_gram13_run0.bind (run row22938Orientation.signs 3 0xb5939532b361)) = box22938_9_gram13_run32 := by decide +kernel

private theorem box22938_9_gram13_run : box22938_9_gram12_left.bind (run row22938Orientation.signs 35 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b1652165b253615260524051502121505310) = box22938_9_gram13_run32 :=
  run_from_eq row22938Orientation.signs 32 3 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b1652165b253615260524051502121505310 box22938_9_gram13_run0_eq (box22938_9_gram13_run32_eq)

def box22938_9_gram13 : Tree 12 := .close 35 0xb5939532b3619541923153212160213053206310321092b62165b253b16261526052963292315021916021609640213063103210b1652165b253615260524051502121505310
private theorem box22938_9_gram13_checked : box22938_9_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram12_left = true :=
  Tree.checkToFrom_close_eq box22938_9_gram13_run (by decide +kernel)

private def box22938_9_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram12_right.bind (run row22938Orientation.signs 7 0x2130712032106152216060525310))).map Grid.toRows)
private def box22938_9_gram14_run0 : Option (Grid 12) := box22938_9_gram14_run0Rows.map Grid.ofRows
private theorem box22938_9_gram14_run0_eq : (box22938_9_gram12_right.bind (run row22938Orientation.signs 7 0x2130712032106152216060525310)) = box22938_9_gram14_run0 := by decide +kernel

private theorem box22938_9_gram14_run : box22938_9_gram12_right.bind (run row22938Orientation.signs 7 0x2130712032106152216060525310) = box22938_9_gram14_run0 :=
  box22938_9_gram14_run0_eq

private def box22938_9_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram14_run0 0 0 4 5 (187044017147463) false).map Grid.toRows)
private def box22938_9_gram14_left : Option (Grid 12) := box22938_9_gram14_leftRows.map Grid.ofRows
private theorem box22938_9_gram14_left_eq : splitChild? row22938Orientation.signs box22938_9_gram14_run0 0 0 4 5 (187044017147463) false = box22938_9_gram14_left := by decide +kernel

private def box22938_9_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram14_run0 0 0 4 5 (187044017147463) true).map Grid.toRows)
private def box22938_9_gram14_right : Option (Grid 12) := box22938_9_gram14_rightRows.map Grid.ofRows
private theorem box22938_9_gram14_right_eq : splitChild? row22938Orientation.signs box22938_9_gram14_run0 0 0 4 5 (187044017147463) true = box22938_9_gram14_right := by decide +kernel

private def box22938_9_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram14_left.bind (run row22938Orientation.signs 8 0x95419143435143214390435042654051))).map Grid.toRows)
private def box22938_9_gram15_run0 : Option (Grid 12) := box22938_9_gram15_run0Rows.map Grid.ofRows
private theorem box22938_9_gram15_run0_eq : (box22938_9_gram14_left.bind (run row22938Orientation.signs 8 0x95419143435143214390435042654051)) = box22938_9_gram15_run0 := by decide +kernel

private theorem box22938_9_gram15_run : box22938_9_gram14_left.bind (run row22938Orientation.signs 8 0x95419143435143214390435042654051) = box22938_9_gram15_run0 :=
  box22938_9_gram15_run0_eq

private def box22938_9_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram15_run0 0 0 0 5 (187648683981038) false).map Grid.toRows)
private def box22938_9_gram15_left : Option (Grid 12) := box22938_9_gram15_leftRows.map Grid.ofRows
private theorem box22938_9_gram15_left_eq : splitChild? row22938Orientation.signs box22938_9_gram15_run0 0 0 0 5 (187648683981038) false = box22938_9_gram15_left := by decide +kernel

private def box22938_9_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_9_gram15_run0 0 0 0 5 (187648683981038) true).map Grid.toRows)
private def box22938_9_gram15_right : Option (Grid 12) := box22938_9_gram15_rightRows.map Grid.ofRows
private theorem box22938_9_gram15_right_eq : splitChild? row22938Orientation.signs box22938_9_gram15_run0 0 0 0 5 (187648683981038) true = box22938_9_gram15_right := by decide +kernel

private def box22938_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram15_left.bind (run row22938Orientation.signs 23 0x716271327690216096403240963021306310321097b573b5b3957095425395439043605264514351405121505310))).map Grid.toRows)
private def box22938_9_gram16_run0 : Option (Grid 12) := box22938_9_gram16_run0Rows.map Grid.ofRows
private theorem box22938_9_gram16_run0_eq : (box22938_9_gram15_left.bind (run row22938Orientation.signs 23 0x716271327690216096403240963021306310321097b573b5b3957095425395439043605264514351405121505310)) = box22938_9_gram16_run0 := by decide +kernel

private theorem box22938_9_gram16_run : box22938_9_gram15_left.bind (run row22938Orientation.signs 23 0x716271327690216096403240963021306310321097b573b5b3957095425395439043605264514351405121505310) = box22938_9_gram16_run0 :=
  box22938_9_gram16_run0_eq

def box22938_9_gram16 : Tree 12 := .close 23 0x716271327690216096403240963021306310321097b573b5b3957095425395439043605264514351405121505310
private theorem box22938_9_gram16_checked : box22938_9_gram16.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram15_left = true :=
  Tree.checkToFrom_close_eq box22938_9_gram16_run (by decide +kernel)

private def box22938_9_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram15_right.bind (run row22938Orientation.signs 11 0x30b6b395b095b0659543904363526052435195315310))).map Grid.toRows)
private def box22938_9_gram17_run0 : Option (Grid 12) := box22938_9_gram17_run0Rows.map Grid.ofRows
private theorem box22938_9_gram17_run0_eq : (box22938_9_gram15_right.bind (run row22938Orientation.signs 11 0x30b6b395b095b0659543904363526052435195315310)) = box22938_9_gram17_run0 := by decide +kernel

private theorem box22938_9_gram17_run : box22938_9_gram15_right.bind (run row22938Orientation.signs 11 0x30b6b395b095b0659543904363526052435195315310) = box22938_9_gram17_run0 :=
  box22938_9_gram17_run0_eq

def box22938_9_gram17 : Tree 12 := .close 11 0x30b6b395b095b0659543904363526052435195315310
private theorem box22938_9_gram17_checked : box22938_9_gram17.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram15_right = true :=
  Tree.checkToFrom_close_eq box22938_9_gram17_run (by decide +kernel)

def box22938_9_gram15 : Tree 12 := .split 8 0x95419143435143214390435042654051 0 5 (187648683981038) box22938_9_gram16 box22938_9_gram17
private theorem box22938_9_gram15_checked : box22938_9_gram15.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram14_left = true :=
  Tree.checkToFrom_split_eq box22938_9_gram15_run box22938_9_gram15_left_eq box22938_9_gram15_right_eq box22938_9_gram16_checked box22938_9_gram17_checked

private def box22938_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_9_gram14_right.bind (run row22938Orientation.signs 17 0x40939041403143904310914390434031439043109043435140314321439042514051))).map Grid.toRows)
private def box22938_9_gram18_run0 : Option (Grid 12) := box22938_9_gram18_run0Rows.map Grid.ofRows
private theorem box22938_9_gram18_run0_eq : (box22938_9_gram14_right.bind (run row22938Orientation.signs 17 0x40939041403143904310914390434031439043109043435140314321439042514051)) = box22938_9_gram18_run0 := by decide +kernel

private theorem box22938_9_gram18_run : box22938_9_gram14_right.bind (run row22938Orientation.signs 17 0x40939041403143904310914390434031439043109043435140314321439042514051) = box22938_9_gram18_run0 :=
  box22938_9_gram18_run0_eq

def box22938_9_gram18 : Tree 12 := .close 17 0x40939041403143904310914390434031439043109043435140314321439042514051
private theorem box22938_9_gram18_checked : box22938_9_gram18.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram14_right = true :=
  Tree.checkToFrom_close_eq box22938_9_gram18_run (by decide +kernel)

def box22938_9_gram14 : Tree 12 := .split 7 0x2130712032106152216060525310 4 5 (187044017147463) box22938_9_gram15 box22938_9_gram18
private theorem box22938_9_gram14_checked : box22938_9_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram12_right = true :=
  Tree.checkToFrom_split_eq box22938_9_gram14_run box22938_9_gram14_left_eq box22938_9_gram14_right_eq box22938_9_gram15_checked box22938_9_gram18_checked

def box22938_9_gram12 : Tree 12 := .split 1 0x6451 0 5 (167815125754235) box22938_9_gram13 box22938_9_gram14
private theorem box22938_9_gram12_checked : box22938_9_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_9_gram12_run box22938_9_gram12_left_eq box22938_9_gram12_right_eq box22938_9_gram13_checked box22938_9_gram14_checked

def box22938_9_gram6 : Tree 12 := .split 11 0x50212130321021602130321060525021923021303210 4 5 (166605792087085) box22938_9_gram7 box22938_9_gram12
private theorem box22938_9_gram6_checked : box22938_9_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_9_gram6_run box22938_9_gram6_left_eq box22938_9_gram6_right_eq box22938_9_gram7_checked box22938_9_gram12_checked

def box22938_9_gram0 : Tree 12 := .split 9 0x213032102130321076b52165738264812160 4 5 (125729341966329) box22938_9_gram1 box22938_9_gram6
private theorem box22938_9_gram0_checked : box22938_9_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_9_start = true :=
  Tree.checkToFrom_split_eq box22938_9_gram0_run box22938_9_gram0_left_eq box22938_9_gram0_right_eq box22938_9_gram1_checked box22938_9_gram6_checked

def box22938_9 : CoherenceTree 12 := .box box22938_9_gram0

theorem box22938_9_checked : box22938_9.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (207112806300908, 207482242207841) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (207112806300908, 207482242207841)) (t := box22938_9_gram0)
    box22938_9_start_eq box22938_9_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
