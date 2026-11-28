module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box22938_10_start : Option (Grid 12) := box22938_10_startRows.map Grid.ofRows
private theorem box22938_10_start_eq : (some (angleStart row22938Pattern row22938Cuts (207482242207841, 207851678114774))) = box22938_10_start := by decide +kernel

private def box22938_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_start.bind (run row22938Orientation.signs 3 0xa28764812160))).map Grid.toRows)
private def box22938_10_gram0_run0 : Option (Grid 12) := box22938_10_gram0_run0Rows.map Grid.ofRows
private theorem box22938_10_gram0_run0_eq : (box22938_10_start.bind (run row22938Orientation.signs 3 0xa28764812160)) = box22938_10_gram0_run0 := by decide +kernel

private theorem box22938_10_gram0_run : box22938_10_start.bind (run row22938Orientation.signs 3 0xa28764812160) = box22938_10_gram0_run0 :=
  box22938_10_gram0_run0_eq

private def box22938_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram0_run0 0 0 4 5 (126771352413650) false).map Grid.toRows)
private def box22938_10_gram0_left : Option (Grid 12) := box22938_10_gram0_leftRows.map Grid.ofRows
private theorem box22938_10_gram0_left_eq : splitChild? row22938Orientation.signs box22938_10_gram0_run0 0 0 4 5 (126771352413650) false = box22938_10_gram0_left := by decide +kernel

private def box22938_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram0_run0 0 0 4 5 (126771352413650) true).map Grid.toRows)
private def box22938_10_gram0_right : Option (Grid 12) := box22938_10_gram0_rightRows.map Grid.ofRows
private theorem box22938_10_gram0_right_eq : splitChild? row22938Orientation.signs box22938_10_gram0_run0 0 0 4 5 (126771352413650) true = box22938_10_gram0_right := by decide +kernel

private def box22938_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram0_left.bind (run row22938Orientation.signs 14 0x63528532548195415021923021303210853221303210435121303210))).map Grid.toRows)
private def box22938_10_gram1_run0 : Option (Grid 12) := box22938_10_gram1_run0Rows.map Grid.ofRows
private theorem box22938_10_gram1_run0_eq : (box22938_10_gram0_left.bind (run row22938Orientation.signs 14 0x63528532548195415021923021303210853221303210435121303210)) = box22938_10_gram1_run0 := by decide +kernel

private theorem box22938_10_gram1_run : box22938_10_gram0_left.bind (run row22938Orientation.signs 14 0x63528532548195415021923021303210853221303210435121303210) = box22938_10_gram1_run0 :=
  box22938_10_gram1_run0_eq

private def box22938_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram1_run0 0 0 4 5 (86231251163566) false).map Grid.toRows)
private def box22938_10_gram1_left : Option (Grid 12) := box22938_10_gram1_leftRows.map Grid.ofRows
private theorem box22938_10_gram1_left_eq : splitChild? row22938Orientation.signs box22938_10_gram1_run0 0 0 4 5 (86231251163566) false = box22938_10_gram1_left := by decide +kernel

private def box22938_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram1_run0 0 0 4 5 (86231251163566) true).map Grid.toRows)
private def box22938_10_gram1_right : Option (Grid 12) := box22938_10_gram1_rightRows.map Grid.ofRows
private theorem box22938_10_gram1_right_eq : splitChild? row22938Orientation.signs box22938_10_gram1_run0 0 0 4 5 (86231251163566) true = box22938_10_gram1_right := by decide +kernel

private def box22938_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram1_left.bind (run row22938Orientation.signs 32 0x985295429832953242815341543192312150954091405310321092b650b6b094b083b453b2539143438250414031964064204285b394438284324031b4854285b875b8658754438280528451435142518541))).map Grid.toRows)
private def box22938_10_gram2_run0 : Option (Grid 12) := box22938_10_gram2_run0Rows.map Grid.ofRows
private theorem box22938_10_gram2_run0_eq : (box22938_10_gram1_left.bind (run row22938Orientation.signs 32 0x985295429832953242815341543192312150954091405310321092b650b6b094b083b453b2539143438250414031964064204285b394438284324031b4854285b875b8658754438280528451435142518541)) = box22938_10_gram2_run0 := by decide +kernel

private def box22938_10_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram2_run0.bind (run row22938Orientation.signs 9 0x985295429832953242815341543192312150))).map Grid.toRows)
private def box22938_10_gram2_run32 : Option (Grid 12) := box22938_10_gram2_run32Rows.map Grid.ofRows
private theorem box22938_10_gram2_run32_eq : (box22938_10_gram2_run0.bind (run row22938Orientation.signs 9 0x985295429832953242815341543192312150)) = box22938_10_gram2_run32 := by decide +kernel

private theorem box22938_10_gram2_run : box22938_10_gram1_left.bind (run row22938Orientation.signs 41 0x985295429832953242815341543192312150954091405310321092b650b6b094b083b453b2539143438250414031964064204285b394438284324031b4854285b875b8658754438280528451435142518541) = box22938_10_gram2_run32 :=
  run_from_eq row22938Orientation.signs 32 9 0x985295429832953242815341543192312150954091405310321092b650b6b094b083b453b2539143438250414031964064204285b394438284324031b4854285b875b8658754438280528451435142518541 box22938_10_gram2_run0_eq (box22938_10_gram2_run32_eq)

def box22938_10_gram2 : Tree 12 := .close 41 0x985295429832953242815341543192312150954091405310321092b650b6b094b083b453b2539143438250414031964064204285b394438284324031b4854285b875b8658754438280528451435142518541
private theorem box22938_10_gram2_checked : box22938_10_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_10_gram2_run (by decide +kernel)

private def box22938_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram1_right.bind (run row22938Orientation.signs 2 0x64324251))).map Grid.toRows)
private def box22938_10_gram3_run0 : Option (Grid 12) := box22938_10_gram3_run0Rows.map Grid.ofRows
private theorem box22938_10_gram3_run0_eq : (box22938_10_gram1_right.bind (run row22938Orientation.signs 2 0x64324251)) = box22938_10_gram3_run0 := by decide +kernel

private theorem box22938_10_gram3_run : box22938_10_gram1_right.bind (run row22938Orientation.signs 2 0x64324251) = box22938_10_gram3_run0 :=
  box22938_10_gram3_run0_eq

private def box22938_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram3_run0 0 0 0 5 (168347138089521) false).map Grid.toRows)
private def box22938_10_gram3_left : Option (Grid 12) := box22938_10_gram3_leftRows.map Grid.ofRows
private theorem box22938_10_gram3_left_eq : splitChild? row22938Orientation.signs box22938_10_gram3_run0 0 0 0 5 (168347138089521) false = box22938_10_gram3_left := by decide +kernel

private def box22938_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram3_run0 0 0 0 5 (168347138089521) true).map Grid.toRows)
private def box22938_10_gram3_right : Option (Grid 12) := box22938_10_gram3_rightRows.map Grid.ofRows
private theorem box22938_10_gram3_right_eq : splitChild? row22938Orientation.signs box22938_10_gram3_run0 0 0 0 5 (168347138089521) true = box22938_10_gram3_right := by decide +kernel

private def box22938_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram3_left.bind (run row22938Orientation.signs 21 0x9532923153209120321092b62165b2536152916021609640954053103210615260524051502164502150))).map Grid.toRows)
private def box22938_10_gram4_run0 : Option (Grid 12) := box22938_10_gram4_run0Rows.map Grid.ofRows
private theorem box22938_10_gram4_run0_eq : (box22938_10_gram3_left.bind (run row22938Orientation.signs 21 0x9532923153209120321092b62165b2536152916021609640954053103210615260524051502164502150)) = box22938_10_gram4_run0 := by decide +kernel

private theorem box22938_10_gram4_run : box22938_10_gram3_left.bind (run row22938Orientation.signs 21 0x9532923153209120321092b62165b2536152916021609640954053103210615260524051502164502150) = box22938_10_gram4_run0 :=
  box22938_10_gram4_run0_eq

def box22938_10_gram4 : Tree 12 := .close 21 0x9532923153209120321092b62165b2536152916021609640954053103210615260524051502164502150
private theorem box22938_10_gram4_checked : box22938_10_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_10_gram4_run (by decide +kernel)

private def box22938_10_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram3_right.bind (run row22938Orientation.signs 24 0x952092a797b550929582983292a797b595828561923191826152983292312130321092a797b521609540914060524051))).map Grid.toRows)
private def box22938_10_gram5_run0 : Option (Grid 12) := box22938_10_gram5_run0Rows.map Grid.ofRows
private theorem box22938_10_gram5_run0_eq : (box22938_10_gram3_right.bind (run row22938Orientation.signs 24 0x952092a797b550929582983292a797b595828561923191826152983292312130321092a797b521609540914060524051)) = box22938_10_gram5_run0 := by decide +kernel

private theorem box22938_10_gram5_run : box22938_10_gram3_right.bind (run row22938Orientation.signs 24 0x952092a797b550929582983292a797b595828561923191826152983292312130321092a797b521609540914060524051) = box22938_10_gram5_run0 :=
  box22938_10_gram5_run0_eq

def box22938_10_gram5 : Tree 12 := .close 24 0x952092a797b550929582983292a797b595828561923191826152983292312130321092a797b521609540914060524051
private theorem box22938_10_gram5_checked : box22938_10_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram3_right = true :=
  Tree.checkToFrom_close_eq box22938_10_gram5_run (by decide +kernel)

def box22938_10_gram3 : Tree 12 := .split 2 0x64324251 0 5 (168347138089521) box22938_10_gram4 box22938_10_gram5
private theorem box22938_10_gram3_checked : box22938_10_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_10_gram3_run box22938_10_gram3_left_eq box22938_10_gram3_right_eq box22938_10_gram4_checked box22938_10_gram5_checked

def box22938_10_gram1 : Tree 12 := .split 14 0x63528532548195415021923021303210853221303210435121303210 4 5 (86231251163566) box22938_10_gram2 box22938_10_gram3
private theorem box22938_10_gram1_checked : box22938_10_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_10_gram1_run box22938_10_gram1_left_eq box22938_10_gram1_right_eq box22938_10_gram2_checked box22938_10_gram3_checked

private def box22938_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram0_right.bind (run row22938Orientation.signs 9 0x923032105021213032102130321021303210))).map Grid.toRows)
private def box22938_10_gram6_run0 : Option (Grid 12) := box22938_10_gram6_run0Rows.map Grid.ofRows
private theorem box22938_10_gram6_run0_eq : (box22938_10_gram0_right.bind (run row22938Orientation.signs 9 0x923032105021213032102130321021303210)) = box22938_10_gram6_run0 := by decide +kernel

private theorem box22938_10_gram6_run : box22938_10_gram0_right.bind (run row22938Orientation.signs 9 0x923032105021213032102130321021303210) = box22938_10_gram6_run0 :=
  box22938_10_gram6_run0_eq

private def box22938_10_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram6_run0 0 0 4 5 (167311515264212) false).map Grid.toRows)
private def box22938_10_gram6_left : Option (Grid 12) := box22938_10_gram6_leftRows.map Grid.ofRows
private theorem box22938_10_gram6_left_eq : splitChild? row22938Orientation.signs box22938_10_gram6_run0 0 0 4 5 (167311515264212) false = box22938_10_gram6_left := by decide +kernel

private def box22938_10_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram6_run0 0 0 4 5 (167311515264212) true).map Grid.toRows)
private def box22938_10_gram6_right : Option (Grid 12) := box22938_10_gram6_rightRows.map Grid.ofRows
private theorem box22938_10_gram6_right_eq : splitChild? row22938Orientation.signs box22938_10_gram6_run0 0 0 4 5 (167311515264212) true = box22938_10_gram6_right := by decide +kernel

private def box22938_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541))).map Grid.toRows)
private def box22938_10_gram7_run0 : Option (Grid 12) := box22938_10_gram7_run0Rows.map Grid.ofRows
private theorem box22938_10_gram7_run0_eq : (box22938_10_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541)) = box22938_10_gram7_run0 := by decide +kernel

private theorem box22938_10_gram7_run : box22938_10_gram6_left.bind (run row22938Orientation.signs 3 0x914040519541) = box22938_10_gram7_run0 :=
  box22938_10_gram7_run0_eq

private def box22938_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram7_run0 0 0 0 5 (168347138089521) false).map Grid.toRows)
private def box22938_10_gram7_left : Option (Grid 12) := box22938_10_gram7_leftRows.map Grid.ofRows
private theorem box22938_10_gram7_left_eq : splitChild? row22938Orientation.signs box22938_10_gram7_run0 0 0 0 5 (168347138089521) false = box22938_10_gram7_left := by decide +kernel

private def box22938_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram7_run0 0 0 0 5 (168347138089521) true).map Grid.toRows)
private def box22938_10_gram7_right : Option (Grid 12) := box22938_10_gram7_rightRows.map Grid.ofRows
private theorem box22938_10_gram7_right_eq : splitChild? row22938Orientation.signs box22938_10_gram7_run0 0 0 0 5 (168347138089521) true = box22938_10_gram7_right := by decide +kernel

private def box22938_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram7_left.bind (run row22938Orientation.signs 32 0xb5939532b361532121609540213053206310321092a797b52165b16261526052405150212160954021303210b1652165b2536152605240519231502121505310))).map Grid.toRows)
private def box22938_10_gram8_run0 : Option (Grid 12) := box22938_10_gram8_run0Rows.map Grid.ofRows
private theorem box22938_10_gram8_run0_eq : (box22938_10_gram7_left.bind (run row22938Orientation.signs 32 0xb5939532b361532121609540213053206310321092a797b52165b16261526052405150212160954021303210b1652165b2536152605240519231502121505310)) = box22938_10_gram8_run0 := by decide +kernel

private theorem box22938_10_gram8_run : box22938_10_gram7_left.bind (run row22938Orientation.signs 32 0xb5939532b361532121609540213053206310321092a797b52165b16261526052405150212160954021303210b1652165b2536152605240519231502121505310) = box22938_10_gram8_run0 :=
  box22938_10_gram8_run0_eq

def box22938_10_gram8 : Tree 12 := .close 32 0xb5939532b361532121609540213053206310321092a797b52165b16261526052405150212160954021303210b1652165b2536152605240519231502121505310
private theorem box22938_10_gram8_checked : box22938_10_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box22938_10_gram8_run (by decide +kernel)

private def box22938_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram7_right.bind (run row22938Orientation.signs 5 0x21303210216060525310))).map Grid.toRows)
private def box22938_10_gram9_run0 : Option (Grid 12) := box22938_10_gram9_run0Rows.map Grid.ofRows
private theorem box22938_10_gram9_run0_eq : (box22938_10_gram7_right.bind (run row22938Orientation.signs 5 0x21303210216060525310)) = box22938_10_gram9_run0 := by decide +kernel

private theorem box22938_10_gram9_run : box22938_10_gram7_right.bind (run row22938Orientation.signs 5 0x21303210216060525310) = box22938_10_gram9_run0 :=
  box22938_10_gram9_run0_eq

private def box22938_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram9_run0 0 0 4 5 (147041433838931) false).map Grid.toRows)
private def box22938_10_gram9_left : Option (Grid 12) := box22938_10_gram9_leftRows.map Grid.ofRows
private theorem box22938_10_gram9_left_eq : splitChild? row22938Orientation.signs box22938_10_gram9_run0 0 0 4 5 (147041433838931) false = box22938_10_gram9_left := by decide +kernel

private def box22938_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram9_run0 0 0 4 5 (147041433838931) true).map Grid.toRows)
private def box22938_10_gram9_right : Option (Grid 12) := box22938_10_gram9_rightRows.map Grid.ofRows
private theorem box22938_10_gram9_right_eq : splitChild? row22938Orientation.signs box22938_10_gram9_run0 0 0 4 5 (147041433838931) true = box22938_10_gram9_right := by decide +kernel

private def box22938_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram9_left.bind (run row22938Orientation.signs 14 0x509290529532954195409240914092a797b592534251405195419540))).map Grid.toRows)
private def box22938_10_gram10_run0 : Option (Grid 12) := box22938_10_gram10_run0Rows.map Grid.ofRows
private theorem box22938_10_gram10_run0_eq : (box22938_10_gram9_left.bind (run row22938Orientation.signs 14 0x509290529532954195409240914092a797b592534251405195419540)) = box22938_10_gram10_run0 := by decide +kernel

private theorem box22938_10_gram10_run : box22938_10_gram9_left.bind (run row22938Orientation.signs 14 0x509290529532954195409240914092a797b592534251405195419540) = box22938_10_gram10_run0 :=
  box22938_10_gram10_run0_eq

def box22938_10_gram10 : Tree 12 := .close 14 0x509290529532954195409240914092a797b592534251405195419540
private theorem box22938_10_gram10_checked : box22938_10_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box22938_10_gram10_run (by decide +kernel)

private def box22938_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram9_right.bind (run row22938Orientation.signs 16 0x50929541952092a797b59182983295419140952092a797b59253405195419540))).map Grid.toRows)
private def box22938_10_gram11_run0 : Option (Grid 12) := box22938_10_gram11_run0Rows.map Grid.ofRows
private theorem box22938_10_gram11_run0_eq : (box22938_10_gram9_right.bind (run row22938Orientation.signs 16 0x50929541952092a797b59182983295419140952092a797b59253405195419540)) = box22938_10_gram11_run0 := by decide +kernel

private theorem box22938_10_gram11_run : box22938_10_gram9_right.bind (run row22938Orientation.signs 16 0x50929541952092a797b59182983295419140952092a797b59253405195419540) = box22938_10_gram11_run0 :=
  box22938_10_gram11_run0_eq

def box22938_10_gram11 : Tree 12 := .close 16 0x50929541952092a797b59182983295419140952092a797b59253405195419540
private theorem box22938_10_gram11_checked : box22938_10_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram9_right = true :=
  Tree.checkToFrom_close_eq box22938_10_gram11_run (by decide +kernel)

def box22938_10_gram9 : Tree 12 := .split 5 0x21303210216060525310 4 5 (147041433838931) box22938_10_gram10 box22938_10_gram11
private theorem box22938_10_gram9_checked : box22938_10_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box22938_10_gram9_run box22938_10_gram9_left_eq box22938_10_gram9_right_eq box22938_10_gram10_checked box22938_10_gram11_checked

def box22938_10_gram7 : Tree 12 := .split 3 0x914040519541 0 5 (168347138089521) box22938_10_gram8 box22938_10_gram9
private theorem box22938_10_gram7_checked : box22938_10_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram6_left = true :=
  Tree.checkToFrom_split_eq box22938_10_gram7_run box22938_10_gram7_left_eq box22938_10_gram7_right_eq box22938_10_gram8_checked box22938_10_gram9_checked

private def box22938_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram6_right.bind (run row22938Orientation.signs 1 0x6451))).map Grid.toRows)
private def box22938_10_gram12_run0 : Option (Grid 12) := box22938_10_gram12_run0Rows.map Grid.ofRows
private theorem box22938_10_gram12_run0_eq : (box22938_10_gram6_right.bind (run row22938Orientation.signs 1 0x6451)) = box22938_10_gram12_run0 := by decide +kernel

private theorem box22938_10_gram12_run : box22938_10_gram6_right.bind (run row22938Orientation.signs 1 0x6451) = box22938_10_gram12_run0 :=
  box22938_10_gram12_run0_eq

private def box22938_10_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram12_run0 0 0 0 5 (168347138089521) false).map Grid.toRows)
private def box22938_10_gram12_left : Option (Grid 12) := box22938_10_gram12_leftRows.map Grid.ofRows
private theorem box22938_10_gram12_left_eq : splitChild? row22938Orientation.signs box22938_10_gram12_run0 0 0 0 5 (168347138089521) false = box22938_10_gram12_left := by decide +kernel

private def box22938_10_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram12_run0 0 0 0 5 (168347138089521) true).map Grid.toRows)
private def box22938_10_gram12_right : Option (Grid 12) := box22938_10_gram12_rightRows.map Grid.ofRows
private theorem box22938_10_gram12_right_eq : splitChild? row22938Orientation.signs box22938_10_gram12_run0 0 0 0 5 (168347138089521) true = box22938_10_gram12_right := by decide +kernel

private def box22938_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram12_left.bind (run row22938Orientation.signs 32 0xb865b593b892983295328532b8618561b36182619541923153212130532061206310321092b62165b253b162615260529632923150219160216096402130631053103210b1652165b253615260524051502121505310))).map Grid.toRows)
private def box22938_10_gram13_run0 : Option (Grid 12) := box22938_10_gram13_run0Rows.map Grid.ofRows
private theorem box22938_10_gram13_run0_eq : (box22938_10_gram12_left.bind (run row22938Orientation.signs 32 0xb865b593b892983295328532b8618561b36182619541923153212130532061206310321092b62165b253b162615260529632923150219160216096402130631053103210b1652165b253615260524051502121505310)) = box22938_10_gram13_run0 := by decide +kernel

private def box22938_10_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram13_run0.bind (run row22938Orientation.signs 11 0xb865b593b892983295328532b8618561b36182619541))).map Grid.toRows)
private def box22938_10_gram13_run32 : Option (Grid 12) := box22938_10_gram13_run32Rows.map Grid.ofRows
private theorem box22938_10_gram13_run32_eq : (box22938_10_gram13_run0.bind (run row22938Orientation.signs 11 0xb865b593b892983295328532b8618561b36182619541)) = box22938_10_gram13_run32 := by decide +kernel

private theorem box22938_10_gram13_run : box22938_10_gram12_left.bind (run row22938Orientation.signs 43 0xb865b593b892983295328532b8618561b36182619541923153212130532061206310321092b62165b253b162615260529632923150219160216096402130631053103210b1652165b253615260524051502121505310) = box22938_10_gram13_run32 :=
  run_from_eq row22938Orientation.signs 32 11 0xb865b593b892983295328532b8618561b36182619541923153212130532061206310321092b62165b253b162615260529632923150219160216096402130631053103210b1652165b253615260524051502121505310 box22938_10_gram13_run0_eq (box22938_10_gram13_run32_eq)

def box22938_10_gram13 : Tree 12 := .close 43 0xb865b593b892983295328532b8618561b36182619541923153212130532061206310321092b62165b253b162615260529632923150219160216096402130631053103210b1652165b253615260524051502121505310
private theorem box22938_10_gram13_checked : box22938_10_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram12_left = true :=
  Tree.checkToFrom_close_eq box22938_10_gram13_run (by decide +kernel)

private def box22938_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram12_right.bind (run row22938Orientation.signs 7 0x21303210b1656152216060525310))).map Grid.toRows)
private def box22938_10_gram14_run0 : Option (Grid 12) := box22938_10_gram14_run0Rows.map Grid.ofRows
private theorem box22938_10_gram14_run0_eq : (box22938_10_gram12_right.bind (run row22938Orientation.signs 7 0x21303210b1656152216060525310)) = box22938_10_gram14_run0 := by decide +kernel

private theorem box22938_10_gram14_run : box22938_10_gram12_right.bind (run row22938Orientation.signs 7 0x21303210b1656152216060525310) = box22938_10_gram14_run0 :=
  box22938_10_gram14_run0_eq

private def box22938_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram14_run0 0 0 4 5 (187581596689493) false).map Grid.toRows)
private def box22938_10_gram14_left : Option (Grid 12) := box22938_10_gram14_leftRows.map Grid.ofRows
private theorem box22938_10_gram14_left_eq : splitChild? row22938Orientation.signs box22938_10_gram14_run0 0 0 4 5 (187581596689493) false = box22938_10_gram14_left := by decide +kernel

private def box22938_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram14_run0 0 0 4 5 (187581596689493) true).map Grid.toRows)
private def box22938_10_gram14_right : Option (Grid 12) := box22938_10_gram14_rightRows.map Grid.ofRows
private theorem box22938_10_gram14_right_eq : splitChild? row22938Orientation.signs box22938_10_gram14_run0 0 0 4 5 (187581596689493) true = box22938_10_gram14_right := by decide +kernel

private def box22938_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram14_left.bind (run row22938Orientation.signs 6 0x914343514321435042654051))).map Grid.toRows)
private def box22938_10_gram15_run0 : Option (Grid 12) := box22938_10_gram15_run0Rows.map Grid.ofRows
private theorem box22938_10_gram15_run0_eq : (box22938_10_gram14_left.bind (run row22938Orientation.signs 6 0x914343514321435042654051)) = box22938_10_gram15_run0 := by decide +kernel

private theorem box22938_10_gram15_run : box22938_10_gram14_left.bind (run row22938Orientation.signs 6 0x914343514321435042654051) = box22938_10_gram15_run0 :=
  box22938_10_gram15_run0_eq

private def box22938_10_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram15_run0 0 0 0 5 (188099408102147) false).map Grid.toRows)
private def box22938_10_gram15_left : Option (Grid 12) := box22938_10_gram15_leftRows.map Grid.ofRows
private theorem box22938_10_gram15_left_eq : splitChild? row22938Orientation.signs box22938_10_gram15_run0 0 0 0 5 (188099408102147) false = box22938_10_gram15_left := by decide +kernel

private def box22938_10_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_10_gram15_run0 0 0 0 5 (188099408102147) true).map Grid.toRows)
private def box22938_10_gram15_right : Option (Grid 12) := box22938_10_gram15_rightRows.map Grid.ofRows
private theorem box22938_10_gram15_right_eq : splitChild? row22938Orientation.signs box22938_10_gram15_run0 0 0 0 5 (188099408102147) true = box22938_10_gram15_right := by decide +kernel

private def box22938_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram15_left.bind (run row22938Orientation.signs 27 0xb641b490b430b395b075b36590437082b162635261528061645195414390216021303210b065b2539143615260524351405121505310))).map Grid.toRows)
private def box22938_10_gram16_run0 : Option (Grid 12) := box22938_10_gram16_run0Rows.map Grid.ofRows
private theorem box22938_10_gram16_run0_eq : (box22938_10_gram15_left.bind (run row22938Orientation.signs 27 0xb641b490b430b395b075b36590437082b162635261528061645195414390216021303210b065b2539143615260524351405121505310)) = box22938_10_gram16_run0 := by decide +kernel

private theorem box22938_10_gram16_run : box22938_10_gram15_left.bind (run row22938Orientation.signs 27 0xb641b490b430b395b075b36590437082b162635261528061645195414390216021303210b065b2539143615260524351405121505310) = box22938_10_gram16_run0 :=
  box22938_10_gram16_run0_eq

def box22938_10_gram16 : Tree 12 := .close 27 0xb641b490b430b395b075b36590437082b162635261528061645195414390216021303210b065b2539143615260524351405121505310
private theorem box22938_10_gram16_checked : box22938_10_gram16.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram15_left = true :=
  Tree.checkToFrom_close_eq box22938_10_gram16_run (by decide +kernel)

private def box22938_10_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram15_right.bind (run row22938Orientation.signs 15 0x30b6b395b095b06550944093954390436352605243514051953195305310))).map Grid.toRows)
private def box22938_10_gram17_run0 : Option (Grid 12) := box22938_10_gram17_run0Rows.map Grid.ofRows
private theorem box22938_10_gram17_run0_eq : (box22938_10_gram15_right.bind (run row22938Orientation.signs 15 0x30b6b395b095b06550944093954390436352605243514051953195305310)) = box22938_10_gram17_run0 := by decide +kernel

private theorem box22938_10_gram17_run : box22938_10_gram15_right.bind (run row22938Orientation.signs 15 0x30b6b395b095b06550944093954390436352605243514051953195305310) = box22938_10_gram17_run0 :=
  box22938_10_gram17_run0_eq

def box22938_10_gram17 : Tree 12 := .close 15 0x30b6b395b095b06550944093954390436352605243514051953195305310
private theorem box22938_10_gram17_checked : box22938_10_gram17.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram15_right = true :=
  Tree.checkToFrom_close_eq box22938_10_gram17_run (by decide +kernel)

def box22938_10_gram15 : Tree 12 := .split 6 0x914343514321435042654051 0 5 (188099408102147) box22938_10_gram16 box22938_10_gram17
private theorem box22938_10_gram15_checked : box22938_10_gram15.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram14_left = true :=
  Tree.checkToFrom_split_eq box22938_10_gram15_run box22938_10_gram15_left_eq box22938_10_gram15_right_eq box22938_10_gram16_checked box22938_10_gram17_checked

private def box22938_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_10_gram14_right.bind (run row22938Orientation.signs 14 0x30414390904340314390431090434351403143214390426564514051))).map Grid.toRows)
private def box22938_10_gram18_run0 : Option (Grid 12) := box22938_10_gram18_run0Rows.map Grid.ofRows
private theorem box22938_10_gram18_run0_eq : (box22938_10_gram14_right.bind (run row22938Orientation.signs 14 0x30414390904340314390431090434351403143214390426564514051)) = box22938_10_gram18_run0 := by decide +kernel

private theorem box22938_10_gram18_run : box22938_10_gram14_right.bind (run row22938Orientation.signs 14 0x30414390904340314390431090434351403143214390426564514051) = box22938_10_gram18_run0 :=
  box22938_10_gram18_run0_eq

def box22938_10_gram18 : Tree 12 := .close 14 0x30414390904340314390431090434351403143214390426564514051
private theorem box22938_10_gram18_checked : box22938_10_gram18.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram14_right = true :=
  Tree.checkToFrom_close_eq box22938_10_gram18_run (by decide +kernel)

def box22938_10_gram14 : Tree 12 := .split 7 0x21303210b1656152216060525310 4 5 (187581596689493) box22938_10_gram15 box22938_10_gram18
private theorem box22938_10_gram14_checked : box22938_10_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram12_right = true :=
  Tree.checkToFrom_split_eq box22938_10_gram14_run box22938_10_gram14_left_eq box22938_10_gram14_right_eq box22938_10_gram15_checked box22938_10_gram18_checked

def box22938_10_gram12 : Tree 12 := .split 1 0x6451 0 5 (168347138089521) box22938_10_gram13 box22938_10_gram14
private theorem box22938_10_gram12_checked : box22938_10_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram6_right = true :=
  Tree.checkToFrom_split_eq box22938_10_gram12_run box22938_10_gram12_left_eq box22938_10_gram12_right_eq box22938_10_gram13_checked box22938_10_gram14_checked

def box22938_10_gram6 : Tree 12 := .split 9 0x923032105021213032102130321021303210 4 5 (167311515264212) box22938_10_gram7 box22938_10_gram12
private theorem box22938_10_gram6_checked : box22938_10_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_10_gram6_run box22938_10_gram6_left_eq box22938_10_gram6_right_eq box22938_10_gram7_checked box22938_10_gram12_checked

def box22938_10_gram0 : Tree 12 := .split 3 0xa28764812160 4 5 (126771352413650) box22938_10_gram1 box22938_10_gram6
private theorem box22938_10_gram0_checked : box22938_10_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_10_start = true :=
  Tree.checkToFrom_split_eq box22938_10_gram0_run box22938_10_gram0_left_eq box22938_10_gram0_right_eq box22938_10_gram1_checked box22938_10_gram6_checked

def box22938_10 : CoherenceTree 12 := .box box22938_10_gram0

theorem box22938_10_checked : box22938_10.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22938_10_gram0)
    box22938_10_start_eq box22938_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
