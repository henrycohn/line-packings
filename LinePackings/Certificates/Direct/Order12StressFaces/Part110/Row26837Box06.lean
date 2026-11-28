module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part110.Row26837Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 26837 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box26837_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row26837Pattern row26837Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box26837_6_start : Option (Grid 12) := box26837_6_startRows.map Grid.ofRows
private theorem box26837_6_start_eq : (some (angleStart row26837Pattern row26837Cuts (206373934487043, 206743370393976))) = box26837_6_start := by decide +kernel

private def box26837_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_start.bind (run row26837Orientation.signs 21 0x9253823032102130321050419031213032109154549121303210915490438043b5a25491804185312130))).map Grid.toRows)
private def box26837_6_gram0_run0 : Option (Grid 12) := box26837_6_gram0_run0Rows.map Grid.ofRows
private theorem box26837_6_gram0_run0_eq : (box26837_6_start.bind (run row26837Orientation.signs 21 0x9253823032102130321050419031213032109154549121303210915490438043b5a25491804185312130)) = box26837_6_gram0_run0 := by decide +kernel

private theorem box26837_6_gram0_run : box26837_6_start.bind (run row26837Orientation.signs 21 0x9253823032102130321050419031213032109154549121303210915490438043b5a25491804185312130) = box26837_6_gram0_run0 :=
  box26837_6_gram0_run0_eq

private def box26837_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram0_run0 0 0 0 6 (113944985933378) false).map Grid.toRows)
private def box26837_6_gram0_left : Option (Grid 12) := box26837_6_gram0_leftRows.map Grid.ofRows
private theorem box26837_6_gram0_left_eq : splitChild? row26837Orientation.signs box26837_6_gram0_run0 0 0 0 6 (113944985933378) false = box26837_6_gram0_left := by decide +kernel

private def box26837_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram0_run0 0 0 0 6 (113944985933378) true).map Grid.toRows)
private def box26837_6_gram0_right : Option (Grid 12) := box26837_6_gram0_rightRows.map Grid.ofRows
private theorem box26837_6_gram0_right_eq : splitChild? row26837Orientation.signs box26837_6_gram0_run0 0 0 0 6 (113944985933378) true = box26837_6_gram0_right := by decide +kernel

private def box26837_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram0_left.bind (run row26837Orientation.signs 4 0x8610641061806140))).map Grid.toRows)
private def box26837_6_gram1_run0 : Option (Grid 12) := box26837_6_gram1_run0Rows.map Grid.ofRows
private theorem box26837_6_gram1_run0_eq : (box26837_6_gram0_left.bind (run row26837Orientation.signs 4 0x8610641061806140)) = box26837_6_gram1_run0 := by decide +kernel

private theorem box26837_6_gram1_run : box26837_6_gram0_left.bind (run row26837Orientation.signs 4 0x8610641061806140) = box26837_6_gram1_run0 :=
  box26837_6_gram1_run0_eq

private def box26837_6_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram1_run0 0 0 4 6 (-92072944747203) false).map Grid.toRows)
private def box26837_6_gram1_left : Option (Grid 12) := box26837_6_gram1_leftRows.map Grid.ofRows
private theorem box26837_6_gram1_left_eq : splitChild? row26837Orientation.signs box26837_6_gram1_run0 0 0 4 6 (-92072944747203) false = box26837_6_gram1_left := by decide +kernel

private def box26837_6_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram1_run0 0 0 4 6 (-92072944747203) true).map Grid.toRows)
private def box26837_6_gram1_right : Option (Grid 12) := box26837_6_gram1_rightRows.map Grid.ofRows
private theorem box26837_6_gram1_right_eq : splitChild? row26837Orientation.signs box26837_6_gram1_run0 0 0 4 6 (-92072944747203) true = box26837_6_gram1_right := by decide +kernel

private def box26837_6_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram1_left.bind (run row26837Orientation.signs 2 0x64808640))).map Grid.toRows)
private def box26837_6_gram2_run0 : Option (Grid 12) := box26837_6_gram2_run0Rows.map Grid.ofRows
private theorem box26837_6_gram2_run0_eq : (box26837_6_gram1_left.bind (run row26837Orientation.signs 2 0x64808640)) = box26837_6_gram2_run0 := by decide +kernel

private theorem box26837_6_gram2_run : box26837_6_gram1_left.bind (run row26837Orientation.signs 2 0x64808640) = box26837_6_gram2_run0 :=
  box26837_6_gram2_run0_eq

def box26837_6_gram2 : Tree 12 := .close 2 0x64808640
private theorem box26837_6_gram2_checked : box26837_6_gram2.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram1_left = true :=
  Tree.checkToFrom_close_eq box26837_6_gram2_run (by decide +kernel)

private def box26837_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram1_right.bind (run row26837Orientation.signs 5 0x60949084986464808640))).map Grid.toRows)
private def box26837_6_gram3_run0 : Option (Grid 12) := box26837_6_gram3_run0Rows.map Grid.ofRows
private theorem box26837_6_gram3_run0_eq : (box26837_6_gram1_right.bind (run row26837Orientation.signs 5 0x60949084986464808640)) = box26837_6_gram3_run0 := by decide +kernel

private theorem box26837_6_gram3_run : box26837_6_gram1_right.bind (run row26837Orientation.signs 5 0x60949084986464808640) = box26837_6_gram3_run0 :=
  box26837_6_gram3_run0_eq

def box26837_6_gram3 : Tree 12 := .close 5 0x60949084986464808640
private theorem box26837_6_gram3_checked : box26837_6_gram3.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram1_right = true :=
  Tree.checkToFrom_close_eq box26837_6_gram3_run (by decide +kernel)

def box26837_6_gram1 : Tree 12 := .split 4 0x8610641061806140 4 6 (-92072944747203) box26837_6_gram2 box26837_6_gram3
private theorem box26837_6_gram1_checked : box26837_6_gram1.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram0_left = true :=
  Tree.checkToFrom_split_eq box26837_6_gram1_run box26837_6_gram1_left_eq box26837_6_gram1_right_eq box26837_6_gram2_checked box26837_6_gram3_checked

private theorem box26837_6_gram4_run : box26837_6_gram0_right.bind (run row26837Orientation.signs 0 0x0) = box26837_6_gram0_right :=
  run_from_zero row26837Orientation.signs 0 box26837_6_gram0_right

private def box26837_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram0_right 0 0 4 6 (-113944985933378) false).map Grid.toRows)
private def box26837_6_gram4_left : Option (Grid 12) := box26837_6_gram4_leftRows.map Grid.ofRows
private theorem box26837_6_gram4_left_eq : splitChild? row26837Orientation.signs box26837_6_gram0_right 0 0 4 6 (-113944985933378) false = box26837_6_gram4_left := by decide +kernel

private def box26837_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram0_right 0 0 4 6 (-113944985933378) true).map Grid.toRows)
private def box26837_6_gram4_right : Option (Grid 12) := box26837_6_gram4_rightRows.map Grid.ofRows
private theorem box26837_6_gram4_right_eq : splitChild? row26837Orientation.signs box26837_6_gram0_right 0 0 4 6 (-113944985933378) true = box26837_6_gram4_right := by decide +kernel

private def box26837_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram4_left.bind (run row26837Orientation.signs 1 0x6184))).map Grid.toRows)
private def box26837_6_gram5_run0 : Option (Grid 12) := box26837_6_gram5_run0Rows.map Grid.ofRows
private theorem box26837_6_gram5_run0_eq : (box26837_6_gram4_left.bind (run row26837Orientation.signs 1 0x6184)) = box26837_6_gram5_run0 := by decide +kernel

private theorem box26837_6_gram5_run : box26837_6_gram4_left.bind (run row26837Orientation.signs 1 0x6184) = box26837_6_gram5_run0 :=
  box26837_6_gram5_run0_eq

private def box26837_6_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram5_run0 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box26837_6_gram5_left : Option (Grid 12) := box26837_6_gram5_leftRows.map Grid.ofRows
private theorem box26837_6_gram5_left_eq : splitChild? row26837Orientation.signs box26837_6_gram5_run0 0 0 0 6 (160344178163677) false = box26837_6_gram5_left := by decide +kernel

private def box26837_6_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram5_run0 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box26837_6_gram5_right : Option (Grid 12) := box26837_6_gram5_rightRows.map Grid.ofRows
private theorem box26837_6_gram5_right_eq : splitChild? row26837Orientation.signs box26837_6_gram5_run0 0 0 0 6 (160344178163677) true = box26837_6_gram5_right := by decide +kernel

private def box26837_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram5_left.bind (run row26837Orientation.signs 10 0x95319180985098409540541085b6509390628610))).map Grid.toRows)
private def box26837_6_gram6_run0 : Option (Grid 12) := box26837_6_gram6_run0Rows.map Grid.ofRows
private theorem box26837_6_gram6_run0_eq : (box26837_6_gram5_left.bind (run row26837Orientation.signs 10 0x95319180985098409540541085b6509390628610)) = box26837_6_gram6_run0 := by decide +kernel

private theorem box26837_6_gram6_run : box26837_6_gram5_left.bind (run row26837Orientation.signs 10 0x95319180985098409540541085b6509390628610) = box26837_6_gram6_run0 :=
  box26837_6_gram6_run0_eq

def box26837_6_gram6 : Tree 12 := .close 10 0x95319180985098409540541085b6509390628610
private theorem box26837_6_gram6_checked : box26837_6_gram6.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram5_left = true :=
  Tree.checkToFrom_close_eq box26837_6_gram6_run (by decide +kernel)

private def box26837_6_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram5_right.bind (run row26837Orientation.signs 32 0x9532954052405410321050984296859493849854906292819541218052609840914085105410509882968594918490629081984090849854915492535481526085105093906292535260823032105064216061406120))).map Grid.toRows)
private def box26837_6_gram7_run0 : Option (Grid 12) := box26837_6_gram7_run0Rows.map Grid.ofRows
private theorem box26837_6_gram7_run0_eq : (box26837_6_gram5_right.bind (run row26837Orientation.signs 32 0x9532954052405410321050984296859493849854906292819541218052609840914085105410509882968594918490629081984090849854915492535481526085105093906292535260823032105064216061406120)) = box26837_6_gram7_run0 := by decide +kernel

private def box26837_6_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram7_run0.bind (run row26837Orientation.signs 11 0x95329540524054103210509842968594938498549062))).map Grid.toRows)
private def box26837_6_gram7_run32 : Option (Grid 12) := box26837_6_gram7_run32Rows.map Grid.ofRows
private theorem box26837_6_gram7_run32_eq : (box26837_6_gram7_run0.bind (run row26837Orientation.signs 11 0x95329540524054103210509842968594938498549062)) = box26837_6_gram7_run32 := by decide +kernel

private theorem box26837_6_gram7_run : box26837_6_gram5_right.bind (run row26837Orientation.signs 43 0x9532954052405410321050984296859493849854906292819541218052609840914085105410509882968594918490629081984090849854915492535481526085105093906292535260823032105064216061406120) = box26837_6_gram7_run32 :=
  run_from_eq row26837Orientation.signs 32 11 0x9532954052405410321050984296859493849854906292819541218052609840914085105410509882968594918490629081984090849854915492535481526085105093906292535260823032105064216061406120 box26837_6_gram7_run0_eq (box26837_6_gram7_run32_eq)

def box26837_6_gram7 : Tree 12 := .close 43 0x9532954052405410321050984296859493849854906292819541218052609840914085105410509882968594918490629081984090849854915492535481526085105093906292535260823032105064216061406120
private theorem box26837_6_gram7_checked : box26837_6_gram7.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram5_right = true :=
  Tree.checkToFrom_close_eq box26837_6_gram7_run (by decide +kernel)

def box26837_6_gram5 : Tree 12 := .split 1 0x6184 0 6 (160344178163677) box26837_6_gram6 box26837_6_gram7
private theorem box26837_6_gram5_checked : box26837_6_gram5.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram4_left = true :=
  Tree.checkToFrom_split_eq box26837_6_gram5_run box26837_6_gram5_left_eq box26837_6_gram5_right_eq box26837_6_gram6_checked box26837_6_gram7_checked

private theorem box26837_6_gram8_run : box26837_6_gram4_right.bind (run row26837Orientation.signs 0 0x0) = box26837_6_gram4_right :=
  run_from_zero row26837Orientation.signs 0 box26837_6_gram4_right

private def box26837_6_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram4_right 0 0 0 6 (160344178163677) false).map Grid.toRows)
private def box26837_6_gram8_left : Option (Grid 12) := box26837_6_gram8_leftRows.map Grid.ofRows
private theorem box26837_6_gram8_left_eq : splitChild? row26837Orientation.signs box26837_6_gram4_right 0 0 0 6 (160344178163677) false = box26837_6_gram8_left := by decide +kernel

private def box26837_6_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram4_right 0 0 0 6 (160344178163677) true).map Grid.toRows)
private def box26837_6_gram8_right : Option (Grid 12) := box26837_6_gram8_rightRows.map Grid.ofRows
private theorem box26837_6_gram8_right_eq : splitChild? row26837Orientation.signs box26837_6_gram4_right 0 0 0 6 (160344178163677) true = box26837_6_gram8_right := by decide +kernel

private def box26837_6_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram8_left.bind (run row26837Orientation.signs 10 0x9580984095408510541090849864509390628640))).map Grid.toRows)
private def box26837_6_gram9_run0 : Option (Grid 12) := box26837_6_gram9_run0Rows.map Grid.ofRows
private theorem box26837_6_gram9_run0_eq : (box26837_6_gram8_left.bind (run row26837Orientation.signs 10 0x9580984095408510541090849864509390628640)) = box26837_6_gram9_run0 := by decide +kernel

private theorem box26837_6_gram9_run : box26837_6_gram8_left.bind (run row26837Orientation.signs 10 0x9580984095408510541090849864509390628640) = box26837_6_gram9_run0 :=
  box26837_6_gram9_run0_eq

def box26837_6_gram9 : Tree 12 := .close 10 0x9580984095408510541090849864509390628640
private theorem box26837_6_gram9_checked : box26837_6_gram9.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram8_left = true :=
  Tree.checkToFrom_close_eq box26837_6_gram9_run (by decide +kernel)

private def box26837_6_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram8_right.bind (run row26837Orientation.signs 2 0x92535260))).map Grid.toRows)
private def box26837_6_gram10_run0 : Option (Grid 12) := box26837_6_gram10_run0Rows.map Grid.ofRows
private theorem box26837_6_gram10_run0_eq : (box26837_6_gram8_right.bind (run row26837Orientation.signs 2 0x92535260)) = box26837_6_gram10_run0 := by decide +kernel

private theorem box26837_6_gram10_run : box26837_6_gram8_right.bind (run row26837Orientation.signs 2 0x92535260) = box26837_6_gram10_run0 :=
  box26837_6_gram10_run0_eq

private def box26837_6_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram10_run0 0 0 4 6 (-67545793703079) false).map Grid.toRows)
private def box26837_6_gram10_left : Option (Grid 12) := box26837_6_gram10_leftRows.map Grid.ofRows
private theorem box26837_6_gram10_left_eq : splitChild? row26837Orientation.signs box26837_6_gram10_run0 0 0 4 6 (-67545793703079) false = box26837_6_gram10_left := by decide +kernel

private def box26837_6_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram10_run0 0 0 4 6 (-67545793703079) true).map Grid.toRows)
private def box26837_6_gram10_right : Option (Grid 12) := box26837_6_gram10_rightRows.map Grid.ofRows
private theorem box26837_6_gram10_right_eq : splitChild? row26837Orientation.signs box26837_6_gram10_run0 0 0 4 6 (-67545793703079) true = box26837_6_gram10_right := by decide +kernel

private theorem box26837_6_gram11_run : box26837_6_gram10_left.bind (run row26837Orientation.signs 0 0x0) = box26837_6_gram10_left :=
  run_from_zero row26837Orientation.signs 0 box26837_6_gram10_left

private def box26837_6_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram10_left 0 0 0 6 (183543774278826) false).map Grid.toRows)
private def box26837_6_gram11_left : Option (Grid 12) := box26837_6_gram11_leftRows.map Grid.ofRows
private theorem box26837_6_gram11_left_eq : splitChild? row26837Orientation.signs box26837_6_gram10_left 0 0 0 6 (183543774278826) false = box26837_6_gram11_left := by decide +kernel

private def box26837_6_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row26837Orientation.signs box26837_6_gram10_left 0 0 0 6 (183543774278826) true).map Grid.toRows)
private def box26837_6_gram11_right : Option (Grid 12) := box26837_6_gram11_rightRows.map Grid.ofRows
private theorem box26837_6_gram11_right_eq : splitChild? row26837Orientation.signs box26837_6_gram10_left 0 0 0 6 (183543774278826) true = box26837_6_gram11_right := by decide +kernel

private def box26837_6_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram11_left.bind (run row26837Orientation.signs 5 0x60949084986490628640))).map Grid.toRows)
private def box26837_6_gram12_run0 : Option (Grid 12) := box26837_6_gram12_run0Rows.map Grid.ofRows
private theorem box26837_6_gram12_run0_eq : (box26837_6_gram11_left.bind (run row26837Orientation.signs 5 0x60949084986490628640)) = box26837_6_gram12_run0 := by decide +kernel

private theorem box26837_6_gram12_run : box26837_6_gram11_left.bind (run row26837Orientation.signs 5 0x60949084986490628640) = box26837_6_gram12_run0 :=
  box26837_6_gram12_run0_eq

def box26837_6_gram12 : Tree 12 := .close 5 0x60949084986490628640
private theorem box26837_6_gram12_checked : box26837_6_gram12.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram11_left = true :=
  Tree.checkToFrom_close_eq box26837_6_gram12_run (by decide +kernel)

private def box26837_6_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram11_right.bind (run row26837Orientation.signs 18 0x328182413241423132802160824061408230642042103210429692535260216061406120))).map Grid.toRows)
private def box26837_6_gram13_run0 : Option (Grid 12) := box26837_6_gram13_run0Rows.map Grid.ofRows
private theorem box26837_6_gram13_run0_eq : (box26837_6_gram11_right.bind (run row26837Orientation.signs 18 0x328182413241423132802160824061408230642042103210429692535260216061406120)) = box26837_6_gram13_run0 := by decide +kernel

private theorem box26837_6_gram13_run : box26837_6_gram11_right.bind (run row26837Orientation.signs 18 0x328182413241423132802160824061408230642042103210429692535260216061406120) = box26837_6_gram13_run0 :=
  box26837_6_gram13_run0_eq

def box26837_6_gram13 : Tree 12 := .close 18 0x328182413241423132802160824061408230642042103210429692535260216061406120
private theorem box26837_6_gram13_checked : box26837_6_gram13.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram11_right = true :=
  Tree.checkToFrom_close_eq box26837_6_gram13_run (by decide +kernel)

def box26837_6_gram11 : Tree 12 := .split 0 0x0 0 6 (183543774278826) box26837_6_gram12 box26837_6_gram13
private theorem box26837_6_gram11_checked : box26837_6_gram11.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram10_left = true :=
  Tree.checkToFrom_split_eq box26837_6_gram11_run box26837_6_gram11_left_eq box26837_6_gram11_right_eq box26837_6_gram12_checked box26837_6_gram13_checked

private def box26837_6_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box26837_6_gram10_right.bind (run row26837Orientation.signs 14 0x90629231218082303296923121806340829691849084986463808640))).map Grid.toRows)
private def box26837_6_gram14_run0 : Option (Grid 12) := box26837_6_gram14_run0Rows.map Grid.ofRows
private theorem box26837_6_gram14_run0_eq : (box26837_6_gram10_right.bind (run row26837Orientation.signs 14 0x90629231218082303296923121806340829691849084986463808640)) = box26837_6_gram14_run0 := by decide +kernel

private theorem box26837_6_gram14_run : box26837_6_gram10_right.bind (run row26837Orientation.signs 14 0x90629231218082303296923121806340829691849084986463808640) = box26837_6_gram14_run0 :=
  box26837_6_gram14_run0_eq

def box26837_6_gram14 : Tree 12 := .close 14 0x90629231218082303296923121806340829691849084986463808640
private theorem box26837_6_gram14_checked : box26837_6_gram14.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram10_right = true :=
  Tree.checkToFrom_close_eq box26837_6_gram14_run (by decide +kernel)

def box26837_6_gram10 : Tree 12 := .split 2 0x92535260 4 6 (-67545793703079) box26837_6_gram11 box26837_6_gram14
private theorem box26837_6_gram10_checked : box26837_6_gram10.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram8_right = true :=
  Tree.checkToFrom_split_eq box26837_6_gram10_run box26837_6_gram10_left_eq box26837_6_gram10_right_eq box26837_6_gram11_checked box26837_6_gram14_checked

def box26837_6_gram8 : Tree 12 := .split 0 0x0 0 6 (160344178163677) box26837_6_gram9 box26837_6_gram10
private theorem box26837_6_gram8_checked : box26837_6_gram8.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram4_right = true :=
  Tree.checkToFrom_split_eq box26837_6_gram8_run box26837_6_gram8_left_eq box26837_6_gram8_right_eq box26837_6_gram9_checked box26837_6_gram10_checked

def box26837_6_gram4 : Tree 12 := .split 0 0x0 4 6 (-113944985933378) box26837_6_gram5 box26837_6_gram8
private theorem box26837_6_gram4_checked : box26837_6_gram4.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box26837_6_gram4_run box26837_6_gram4_left_eq box26837_6_gram4_right_eq box26837_6_gram5_checked box26837_6_gram8_checked

def box26837_6_gram0 : Tree 12 := .split 21 0x9253823032102130321050419031213032109154549121303210915490438043b5a25491804185312130 0 6 (113944985933378) box26837_6_gram1 box26837_6_gram4
private theorem box26837_6_gram0_checked : box26837_6_gram0.checkToFrom row26837Orientation.signs (fun _ => false) box26837_6_start = true :=
  Tree.checkToFrom_split_eq box26837_6_gram0_run box26837_6_gram0_left_eq box26837_6_gram0_right_eq box26837_6_gram1_checked box26837_6_gram4_checked

def box26837_6 : CoherenceTree 12 := .box box26837_6_gram0

theorem box26837_6_checked : box26837_6.withAngles row26837Pattern row26837Orientation.signs row26837Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row26837Pattern) (s := row26837Orientation.signs) (cuts := row26837Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box26837_6_gram0)
    box26837_6_start_eq box26837_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
