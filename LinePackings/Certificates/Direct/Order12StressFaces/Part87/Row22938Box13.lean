module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part87.Row22938Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22938 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22938_13_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22938Pattern row22938Cuts (208590549928640, 208959985835573)))).map Grid.toRows)
private def box22938_13_start : Option (Grid 12) := box22938_13_startRows.map Grid.ofRows
private theorem box22938_13_start_eq : (some (angleStart row22938Pattern row22938Cuts (208590549928640, 208959985835573))) = box22938_13_start := by decide +kernel

private def box22938_13_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_start.bind (run row22938Orientation.signs 7 0x2130321021303210216573822160))).map Grid.toRows)
private def box22938_13_gram0_run0 : Option (Grid 12) := box22938_13_gram0_run0Rows.map Grid.ofRows
private theorem box22938_13_gram0_run0_eq : (box22938_13_start.bind (run row22938Orientation.signs 7 0x2130321021303210216573822160)) = box22938_13_gram0_run0 := by decide +kernel

private theorem box22938_13_gram0_run : box22938_13_start.bind (run row22938Orientation.signs 7 0x2130321021303210216573822160) = box22938_13_gram0_run0 :=
  box22938_13_gram0_run0_eq

private def box22938_13_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram0_run0 0 0 4 5 (129913987454511) false).map Grid.toRows)
private def box22938_13_gram0_left : Option (Grid 12) := box22938_13_gram0_leftRows.map Grid.ofRows
private theorem box22938_13_gram0_left_eq : splitChild? row22938Orientation.signs box22938_13_gram0_run0 0 0 4 5 (129913987454511) false = box22938_13_gram0_left := by decide +kernel

private def box22938_13_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram0_run0 0 0 4 5 (129913987454511) true).map Grid.toRows)
private def box22938_13_gram0_right : Option (Grid 12) := box22938_13_gram0_rightRows.map Grid.ofRows
private theorem box22938_13_gram0_right_eq : splitChild? row22938Orientation.signs box22938_13_gram0_run0 0 0 4 5 (129913987454511) true = box22938_13_gram0_right := by decide +kernel

private def box22938_13_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram0_left.bind (run row22938Orientation.signs 7 0x5481954185325021923021303210))).map Grid.toRows)
private def box22938_13_gram1_run0 : Option (Grid 12) := box22938_13_gram1_run0Rows.map Grid.ofRows
private theorem box22938_13_gram1_run0_eq : (box22938_13_gram0_left.bind (run row22938Orientation.signs 7 0x5481954185325021923021303210)) = box22938_13_gram1_run0 := by decide +kernel

private theorem box22938_13_gram1_run : box22938_13_gram0_left.bind (run row22938Orientation.signs 7 0x5481954185325021923021303210) = box22938_13_gram1_run0 :=
  box22938_13_gram1_run0_eq

private def box22938_13_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram1_run0 0 0 4 5 (90391078450025) false).map Grid.toRows)
private def box22938_13_gram1_left : Option (Grid 12) := box22938_13_gram1_leftRows.map Grid.ofRows
private theorem box22938_13_gram1_left_eq : splitChild? row22938Orientation.signs box22938_13_gram1_run0 0 0 4 5 (90391078450025) false = box22938_13_gram1_left := by decide +kernel

private def box22938_13_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram1_run0 0 0 4 5 (90391078450025) true).map Grid.toRows)
private def box22938_13_gram1_right : Option (Grid 12) := box22938_13_gram1_rightRows.map Grid.ofRows
private theorem box22938_13_gram1_right_eq : splitChild? row22938Orientation.signs box22938_13_gram1_run0 0 0 4 5 (90391078450025) true = box22938_13_gram1_right := by decide +kernel

private def box22938_13_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram1_left.bind (run row22938Orientation.signs 15 0x43b9b354438253415431b4854285438284324285b8758451435142518541))).map Grid.toRows)
private def box22938_13_gram2_run0 : Option (Grid 12) := box22938_13_gram2_run0Rows.map Grid.ofRows
private theorem box22938_13_gram2_run0_eq : (box22938_13_gram1_left.bind (run row22938Orientation.signs 15 0x43b9b354438253415431b4854285438284324285b8758451435142518541)) = box22938_13_gram2_run0 := by decide +kernel

private theorem box22938_13_gram2_run : box22938_13_gram1_left.bind (run row22938Orientation.signs 15 0x43b9b354438253415431b4854285438284324285b8758451435142518541) = box22938_13_gram2_run0 :=
  box22938_13_gram2_run0_eq

def box22938_13_gram2 : Tree 12 := .close 15 0x43b9b354438253415431b4854285438284324285b8758451435142518541
private theorem box22938_13_gram2_checked : box22938_13_gram2.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram1_left = true :=
  Tree.checkToFrom_close_eq box22938_13_gram2_run (by decide +kernel)

private theorem box22938_13_gram3_run : box22938_13_gram1_right.bind (run row22938Orientation.signs 0 0x0) = box22938_13_gram1_right :=
  run_from_zero row22938Orientation.signs 0 box22938_13_gram1_right

private def box22938_13_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram1_right 0 0 0 5 (169941052359979) false).map Grid.toRows)
private def box22938_13_gram3_left : Option (Grid 12) := box22938_13_gram3_leftRows.map Grid.ofRows
private theorem box22938_13_gram3_left_eq : splitChild? row22938Orientation.signs box22938_13_gram1_right 0 0 0 5 (169941052359979) false = box22938_13_gram3_left := by decide +kernel

private def box22938_13_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram1_right 0 0 0 5 (169941052359979) true).map Grid.toRows)
private def box22938_13_gram3_right : Option (Grid 12) := box22938_13_gram3_rightRows.map Grid.ofRows
private theorem box22938_13_gram3_right_eq : splitChild? row22938Orientation.signs box22938_13_gram1_right 0 0 0 5 (169941052359979) true = box22938_13_gram3_right := by decide +kernel

private def box22938_13_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram3_left.bind (run row22938Orientation.signs 25 0x953232519231532191602160954021305320321092a797b521656152605250212160954021303210a2876052405150212150))).map Grid.toRows)
private def box22938_13_gram4_run0 : Option (Grid 12) := box22938_13_gram4_run0Rows.map Grid.ofRows
private theorem box22938_13_gram4_run0_eq : (box22938_13_gram3_left.bind (run row22938Orientation.signs 25 0x953232519231532191602160954021305320321092a797b521656152605250212160954021303210a2876052405150212150)) = box22938_13_gram4_run0 := by decide +kernel

private theorem box22938_13_gram4_run : box22938_13_gram3_left.bind (run row22938Orientation.signs 25 0x953232519231532191602160954021305320321092a797b521656152605250212160954021303210a2876052405150212150) = box22938_13_gram4_run0 :=
  box22938_13_gram4_run0_eq

def box22938_13_gram4 : Tree 12 := .close 25 0x953232519231532191602160954021305320321092a797b521656152605250212160954021303210a2876052405150212150
private theorem box22938_13_gram4_checked : box22938_13_gram4.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram3_left = true :=
  Tree.checkToFrom_close_eq box22938_13_gram4_run (by decide +kernel)

private def box22938_13_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram3_right.bind (run row22938Orientation.signs 13 0x85613210a287438261524251213032102160b065605240515310))).map Grid.toRows)
private def box22938_13_gram5_run0 : Option (Grid 12) := box22938_13_gram5_run0Rows.map Grid.ofRows
private theorem box22938_13_gram5_run0_eq : (box22938_13_gram3_right.bind (run row22938Orientation.signs 13 0x85613210a287438261524251213032102160b065605240515310)) = box22938_13_gram5_run0 := by decide +kernel

private theorem box22938_13_gram5_run : box22938_13_gram3_right.bind (run row22938Orientation.signs 13 0x85613210a287438261524251213032102160b065605240515310) = box22938_13_gram5_run0 :=
  box22938_13_gram5_run0_eq

private def box22938_13_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram5_run0 0 0 4 5 (110152532952268) false).map Grid.toRows)
private def box22938_13_gram5_left : Option (Grid 12) := box22938_13_gram5_leftRows.map Grid.ofRows
private theorem box22938_13_gram5_left_eq : splitChild? row22938Orientation.signs box22938_13_gram5_run0 0 0 4 5 (110152532952268) false = box22938_13_gram5_left := by decide +kernel

private def box22938_13_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram5_run0 0 0 4 5 (110152532952268) true).map Grid.toRows)
private def box22938_13_gram5_right : Option (Grid 12) := box22938_13_gram5_rightRows.map Grid.ofRows
private theorem box22938_13_gram5_right_eq : splitChild? row22938Orientation.signs box22938_13_gram5_run0 0 0 4 5 (110152532952268) true = box22938_13_gram5_right := by decide +kernel

private def box22938_13_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram5_left.bind (run row22938Orientation.signs 19 0x40b9b497b09797b574957095b065509295829852983292319540914092a797b5405185419540))).map Grid.toRows)
private def box22938_13_gram6_run0 : Option (Grid 12) := box22938_13_gram6_run0Rows.map Grid.ofRows
private theorem box22938_13_gram6_run0_eq : (box22938_13_gram5_left.bind (run row22938Orientation.signs 19 0x40b9b497b09797b574957095b065509295829852983292319540914092a797b5405185419540)) = box22938_13_gram6_run0 := by decide +kernel

private theorem box22938_13_gram6_run : box22938_13_gram5_left.bind (run row22938Orientation.signs 19 0x40b9b497b09797b574957095b065509295829852983292319540914092a797b5405185419540) = box22938_13_gram6_run0 :=
  box22938_13_gram6_run0_eq

def box22938_13_gram6 : Tree 12 := .close 19 0x40b9b497b09797b574957095b065509295829852983292319540914092a797b5405185419540
private theorem box22938_13_gram6_checked : box22938_13_gram6.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram5_left = true :=
  Tree.checkToFrom_close_eq box22938_13_gram6_run (by decide +kernel)

private def box22938_13_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram5_right.bind (run row22938Orientation.signs 29 0x541040b950b6b094b4539072b3957095b375b0759582983292a797b573959541923197b595829182983292a797b5954192319540914043514051))).map Grid.toRows)
private def box22938_13_gram7_run0 : Option (Grid 12) := box22938_13_gram7_run0Rows.map Grid.ofRows
private theorem box22938_13_gram7_run0_eq : (box22938_13_gram5_right.bind (run row22938Orientation.signs 29 0x541040b950b6b094b4539072b3957095b375b0759582983292a797b573959541923197b595829182983292a797b5954192319540914043514051)) = box22938_13_gram7_run0 := by decide +kernel

private theorem box22938_13_gram7_run : box22938_13_gram5_right.bind (run row22938Orientation.signs 29 0x541040b950b6b094b4539072b3957095b375b0759582983292a797b573959541923197b595829182983292a797b5954192319540914043514051) = box22938_13_gram7_run0 :=
  box22938_13_gram7_run0_eq

def box22938_13_gram7 : Tree 12 := .close 29 0x541040b950b6b094b4539072b3957095b375b0759582983292a797b573959541923197b595829182983292a797b5954192319540914043514051
private theorem box22938_13_gram7_checked : box22938_13_gram7.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram5_right = true :=
  Tree.checkToFrom_close_eq box22938_13_gram7_run (by decide +kernel)

def box22938_13_gram5 : Tree 12 := .split 13 0x85613210a287438261524251213032102160b065605240515310 4 5 (110152532952268) box22938_13_gram6 box22938_13_gram7
private theorem box22938_13_gram5_checked : box22938_13_gram5.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram3_right = true :=
  Tree.checkToFrom_split_eq box22938_13_gram5_run box22938_13_gram5_left_eq box22938_13_gram5_right_eq box22938_13_gram6_checked box22938_13_gram7_checked

def box22938_13_gram3 : Tree 12 := .split 0 0x0 0 5 (169941052359979) box22938_13_gram4 box22938_13_gram5
private theorem box22938_13_gram3_checked : box22938_13_gram3.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram1_right = true :=
  Tree.checkToFrom_split_eq box22938_13_gram3_run box22938_13_gram3_left_eq box22938_13_gram3_right_eq box22938_13_gram4_checked box22938_13_gram5_checked

def box22938_13_gram1 : Tree 12 := .split 7 0x5481954185325021923021303210 4 5 (90391078450025) box22938_13_gram2 box22938_13_gram3
private theorem box22938_13_gram1_checked : box22938_13_gram1.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram0_left = true :=
  Tree.checkToFrom_split_eq box22938_13_gram1_run box22938_13_gram1_left_eq box22938_13_gram1_right_eq box22938_13_gram2_checked box22938_13_gram3_checked

private def box22938_13_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram0_right.bind (run row22938Orientation.signs 17 0x50219230213032102160213032106052502121602130321061526052502121303210))).map Grid.toRows)
private def box22938_13_gram8_run0 : Option (Grid 12) := box22938_13_gram8_run0Rows.map Grid.ofRows
private theorem box22938_13_gram8_run0_eq : (box22938_13_gram0_right.bind (run row22938Orientation.signs 17 0x50219230213032102160213032106052502121602130321061526052502121303210)) = box22938_13_gram8_run0 := by decide +kernel

private theorem box22938_13_gram8_run : box22938_13_gram0_right.bind (run row22938Orientation.signs 17 0x50219230213032102160213032106052502121602130321061526052502121303210) = box22938_13_gram8_run0 :=
  box22938_13_gram8_run0_eq

private def box22938_13_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram8_run0 0 0 4 5 (169436986645042) false).map Grid.toRows)
private def box22938_13_gram8_left : Option (Grid 12) := box22938_13_gram8_leftRows.map Grid.ofRows
private theorem box22938_13_gram8_left_eq : splitChild? row22938Orientation.signs box22938_13_gram8_run0 0 0 4 5 (169436986645042) false = box22938_13_gram8_left := by decide +kernel

private def box22938_13_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram8_run0 0 0 4 5 (169436986645042) true).map Grid.toRows)
private def box22938_13_gram8_right : Option (Grid 12) := box22938_13_gram8_rightRows.map Grid.ofRows
private theorem box22938_13_gram8_right_eq : splitChild? row22938Orientation.signs box22938_13_gram8_run0 0 0 4 5 (169436986645042) true = box22938_13_gram8_right := by decide +kernel

private def box22938_13_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram8_left.bind (run row22938Orientation.signs 2 0x91404051))).map Grid.toRows)
private def box22938_13_gram9_run0 : Option (Grid 12) := box22938_13_gram9_run0Rows.map Grid.ofRows
private theorem box22938_13_gram9_run0_eq : (box22938_13_gram8_left.bind (run row22938Orientation.signs 2 0x91404051)) = box22938_13_gram9_run0 := by decide +kernel

private theorem box22938_13_gram9_run : box22938_13_gram8_left.bind (run row22938Orientation.signs 2 0x91404051) = box22938_13_gram9_run0 :=
  box22938_13_gram9_run0_eq

private def box22938_13_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram9_run0 0 0 0 5 (169941052359979) false).map Grid.toRows)
private def box22938_13_gram9_left : Option (Grid 12) := box22938_13_gram9_leftRows.map Grid.ofRows
private theorem box22938_13_gram9_left_eq : splitChild? row22938Orientation.signs box22938_13_gram9_run0 0 0 0 5 (169941052359979) false = box22938_13_gram9_left := by decide +kernel

private def box22938_13_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram9_run0 0 0 0 5 (169941052359979) true).map Grid.toRows)
private def box22938_13_gram9_right : Option (Grid 12) := box22938_13_gram9_rightRows.map Grid.ofRows
private theorem box22938_13_gram9_right_eq : splitChild? row22938Orientation.signs box22938_13_gram9_run0 0 0 0 5 (169941052359979) true = box22938_13_gram9_right := by decide +kernel

private def box22938_13_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram9_left.bind (run row22938Orientation.signs 18 0xb395b3656352532195402130532032102165615240519541502121602130321060522150))).map Grid.toRows)
private def box22938_13_gram10_run0 : Option (Grid 12) := box22938_13_gram10_run0Rows.map Grid.ofRows
private theorem box22938_13_gram10_run0_eq : (box22938_13_gram9_left.bind (run row22938Orientation.signs 18 0xb395b3656352532195402130532032102165615240519541502121602130321060522150)) = box22938_13_gram10_run0 := by decide +kernel

private theorem box22938_13_gram10_run : box22938_13_gram9_left.bind (run row22938Orientation.signs 18 0xb395b3656352532195402130532032102165615240519541502121602130321060522150) = box22938_13_gram10_run0 :=
  box22938_13_gram10_run0_eq

def box22938_13_gram10 : Tree 12 := .close 18 0xb395b3656352532195402130532032102165615240519541502121602130321060522150
private theorem box22938_13_gram10_checked : box22938_13_gram10.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram9_left = true :=
  Tree.checkToFrom_close_eq box22938_13_gram10_run (by decide +kernel)

private def box22938_13_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram9_right.bind (run row22938Orientation.signs 9 0xa287b2532130321043824251216060525310))).map Grid.toRows)
private def box22938_13_gram11_run0 : Option (Grid 12) := box22938_13_gram11_run0Rows.map Grid.ofRows
private theorem box22938_13_gram11_run0_eq : (box22938_13_gram9_right.bind (run row22938Orientation.signs 9 0xa287b2532130321043824251216060525310)) = box22938_13_gram11_run0 := by decide +kernel

private theorem box22938_13_gram11_run : box22938_13_gram9_right.bind (run row22938Orientation.signs 9 0xa287b2532130321043824251216060525310) = box22938_13_gram11_run0 :=
  box22938_13_gram11_run0_eq

private def box22938_13_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram11_run0 0 0 4 5 (149675487049776) false).map Grid.toRows)
private def box22938_13_gram11_left : Option (Grid 12) := box22938_13_gram11_leftRows.map Grid.ofRows
private theorem box22938_13_gram11_left_eq : splitChild? row22938Orientation.signs box22938_13_gram11_run0 0 0 4 5 (149675487049776) false = box22938_13_gram11_left := by decide +kernel

private def box22938_13_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram11_run0 0 0 4 5 (149675487049776) true).map Grid.toRows)
private def box22938_13_gram11_right : Option (Grid 12) := box22938_13_gram11_rightRows.map Grid.ofRows
private theorem box22938_13_gram11_right_eq : splitChild? row22938Orientation.signs box22938_13_gram11_run0 0 0 4 5 (149675487049776) true = box22938_13_gram11_right := by decide +kernel

private def box22938_13_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram11_left.bind (run row22938Orientation.signs 29 0x60b960b5b095b065b094b45343925092b372907296529240952092a7b09797b57395709595419540914097b59253425343514251405195419540))).map Grid.toRows)
private def box22938_13_gram12_run0 : Option (Grid 12) := box22938_13_gram12_run0Rows.map Grid.ofRows
private theorem box22938_13_gram12_run0_eq : (box22938_13_gram11_left.bind (run row22938Orientation.signs 29 0x60b960b5b095b065b094b45343925092b372907296529240952092a7b09797b57395709595419540914097b59253425343514251405195419540)) = box22938_13_gram12_run0 := by decide +kernel

private theorem box22938_13_gram12_run : box22938_13_gram11_left.bind (run row22938Orientation.signs 29 0x60b960b5b095b065b094b45343925092b372907296529240952092a7b09797b57395709595419540914097b59253425343514251405195419540) = box22938_13_gram12_run0 :=
  box22938_13_gram12_run0_eq

def box22938_13_gram12 : Tree 12 := .close 29 0x60b960b5b095b065b094b45343925092b372907296529240952092a7b09797b57395709595419540914097b59253425343514251405195419540
private theorem box22938_13_gram12_checked : box22938_13_gram12.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram11_left = true :=
  Tree.checkToFrom_close_eq box22938_13_gram12_run (by decide +kernel)

private def box22938_13_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram11_right.bind (run row22938Orientation.signs 2 0x64519541))).map Grid.toRows)
private def box22938_13_gram13_run0 : Option (Grid 12) := box22938_13_gram13_run0Rows.map Grid.ofRows
private theorem box22938_13_gram13_run0_eq : (box22938_13_gram11_right.bind (run row22938Orientation.signs 2 0x64519541)) = box22938_13_gram13_run0 := by decide +kernel

private theorem box22938_13_gram13_run : box22938_13_gram11_right.bind (run row22938Orientation.signs 2 0x64519541) = box22938_13_gram13_run0 :=
  box22938_13_gram13_run0_eq

private def box22938_13_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram13_run0 0 0 0 5 (189450519097776) false).map Grid.toRows)
private def box22938_13_gram13_left : Option (Grid 12) := box22938_13_gram13_leftRows.map Grid.ofRows
private theorem box22938_13_gram13_left_eq : splitChild? row22938Orientation.signs box22938_13_gram13_run0 0 0 0 5 (189450519097776) false = box22938_13_gram13_left := by decide +kernel

private def box22938_13_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram13_run0 0 0 0 5 (189450519097776) true).map Grid.toRows)
private def box22938_13_gram13_right : Option (Grid 12) := box22938_13_gram13_rightRows.map Grid.ofRows
private theorem box22938_13_gram13_right_eq : splitChild? row22938Orientation.signs box22938_13_gram13_run0 0 0 0 5 (189450519097776) true = box22938_13_gram13_right := by decide +kernel

private def box22938_13_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram13_left.bind (run row22938Orientation.signs 19 0x90b6b0767095b06576929652923196402130321092a797b59541216091436052435140515310))).map Grid.toRows)
private def box22938_13_gram14_run0 : Option (Grid 12) := box22938_13_gram14_run0Rows.map Grid.ofRows
private theorem box22938_13_gram14_run0_eq : (box22938_13_gram13_left.bind (run row22938Orientation.signs 19 0x90b6b0767095b06576929652923196402130321092a797b59541216091436052435140515310)) = box22938_13_gram14_run0 := by decide +kernel

private theorem box22938_13_gram14_run : box22938_13_gram13_left.bind (run row22938Orientation.signs 19 0x90b6b0767095b06576929652923196402130321092a797b59541216091436052435140515310) = box22938_13_gram14_run0 :=
  box22938_13_gram14_run0_eq

def box22938_13_gram14 : Tree 12 := .close 19 0x90b6b0767095b06576929652923196402130321092a797b59541216091436052435140515310
private theorem box22938_13_gram14_checked : box22938_13_gram14.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram13_left = true :=
  Tree.checkToFrom_close_eq box22938_13_gram14_run (by decide +kernel)

private def box22938_13_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram13_right.bind (run row22938Orientation.signs 11 0x5092905292a797b59253954343519541915095405310))).map Grid.toRows)
private def box22938_13_gram15_run0 : Option (Grid 12) := box22938_13_gram15_run0Rows.map Grid.ofRows
private theorem box22938_13_gram15_run0_eq : (box22938_13_gram13_right.bind (run row22938Orientation.signs 11 0x5092905292a797b59253954343519541915095405310)) = box22938_13_gram15_run0 := by decide +kernel

private theorem box22938_13_gram15_run : box22938_13_gram13_right.bind (run row22938Orientation.signs 11 0x5092905292a797b59253954343519541915095405310) = box22938_13_gram15_run0 :=
  box22938_13_gram15_run0_eq

def box22938_13_gram15 : Tree 12 := .close 11 0x5092905292a797b59253954343519541915095405310
private theorem box22938_13_gram15_checked : box22938_13_gram15.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram13_right = true :=
  Tree.checkToFrom_close_eq box22938_13_gram15_run (by decide +kernel)

def box22938_13_gram13 : Tree 12 := .split 2 0x64519541 0 5 (189450519097776) box22938_13_gram14 box22938_13_gram15
private theorem box22938_13_gram13_checked : box22938_13_gram13.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram11_right = true :=
  Tree.checkToFrom_split_eq box22938_13_gram13_run box22938_13_gram13_left_eq box22938_13_gram13_right_eq box22938_13_gram14_checked box22938_13_gram15_checked

def box22938_13_gram11 : Tree 12 := .split 9 0xa287b2532130321043824251216060525310 4 5 (149675487049776) box22938_13_gram12 box22938_13_gram13
private theorem box22938_13_gram11_checked : box22938_13_gram11.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram9_right = true :=
  Tree.checkToFrom_split_eq box22938_13_gram11_run box22938_13_gram11_left_eq box22938_13_gram11_right_eq box22938_13_gram12_checked box22938_13_gram13_checked

def box22938_13_gram9 : Tree 12 := .split 2 0x91404051 0 5 (169941052359979) box22938_13_gram10 box22938_13_gram11
private theorem box22938_13_gram9_checked : box22938_13_gram9.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram8_left = true :=
  Tree.checkToFrom_split_eq box22938_13_gram9_run box22938_13_gram9_left_eq box22938_13_gram9_right_eq box22938_13_gram10_checked box22938_13_gram11_checked

private def box22938_13_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram8_right.bind (run row22938Orientation.signs 3 0x426564514251))).map Grid.toRows)
private def box22938_13_gram16_run0 : Option (Grid 12) := box22938_13_gram16_run0Rows.map Grid.ofRows
private theorem box22938_13_gram16_run0_eq : (box22938_13_gram8_right.bind (run row22938Orientation.signs 3 0x426564514251)) = box22938_13_gram16_run0 := by decide +kernel

private theorem box22938_13_gram16_run : box22938_13_gram8_right.bind (run row22938Orientation.signs 3 0x426564514251) = box22938_13_gram16_run0 :=
  box22938_13_gram16_run0_eq

private def box22938_13_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram16_run0 0 0 0 5 (169941052359979) false).map Grid.toRows)
private def box22938_13_gram16_left : Option (Grid 12) := box22938_13_gram16_leftRows.map Grid.ofRows
private theorem box22938_13_gram16_left_eq : splitChild? row22938Orientation.signs box22938_13_gram16_run0 0 0 0 5 (169941052359979) false = box22938_13_gram16_left := by decide +kernel

private def box22938_13_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram16_run0 0 0 0 5 (169941052359979) true).map Grid.toRows)
private def box22938_13_gram16_right : Option (Grid 12) := box22938_13_gram16_rightRows.map Grid.ofRows
private theorem box22938_13_gram16_right_eq : splitChild? row22938Orientation.signs box22938_13_gram16_run0 0 0 0 5 (169941052359979) true = box22938_13_gram16_right := by decide +kernel

private def box22938_13_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram16_left.bind (run row22938Orientation.signs 32 0xb095b065b593b083b86380539543b89263526052983295328561b361826132519231532143215021816021602130532061206310321092b6b1652165b253615260529632803282618061425192315321502191602160964021305320612063103210216561526052405150212150))).map Grid.toRows)
private def box22938_13_gram17_run0 : Option (Grid 12) := box22938_13_gram17_run0Rows.map Grid.ofRows
private theorem box22938_13_gram17_run0_eq : (box22938_13_gram16_left.bind (run row22938Orientation.signs 32 0xb095b065b593b083b86380539543b89263526052983295328561b361826132519231532143215021816021602130532061206310321092b6b1652165b253615260529632803282618061425192315321502191602160964021305320612063103210216561526052405150212150)) = box22938_13_gram17_run0 := by decide +kernel

private def box22938_13_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram17_run0.bind (run row22938Orientation.signs 23 0xb095b065b593b083b86380539543b89263526052983295328561b361826132519231532143215021816021602130))).map Grid.toRows)
private def box22938_13_gram17_run32 : Option (Grid 12) := box22938_13_gram17_run32Rows.map Grid.ofRows
private theorem box22938_13_gram17_run32_eq : (box22938_13_gram17_run0.bind (run row22938Orientation.signs 23 0xb095b065b593b083b86380539543b89263526052983295328561b361826132519231532143215021816021602130)) = box22938_13_gram17_run32 := by decide +kernel

private theorem box22938_13_gram17_run : box22938_13_gram16_left.bind (run row22938Orientation.signs 55 0xb095b065b593b083b86380539543b89263526052983295328561b361826132519231532143215021816021602130532061206310321092b6b1652165b253615260529632803282618061425192315321502191602160964021305320612063103210216561526052405150212150) = box22938_13_gram17_run32 :=
  run_from_eq row22938Orientation.signs 32 23 0xb095b065b593b083b86380539543b89263526052983295328561b361826132519231532143215021816021602130532061206310321092b6b1652165b253615260529632803282618061425192315321502191602160964021305320612063103210216561526052405150212150 box22938_13_gram17_run0_eq (box22938_13_gram17_run32_eq)

def box22938_13_gram17 : Tree 12 := .close 55 0xb095b065b593b083b86380539543b89263526052983295328561b361826132519231532143215021816021602130532061206310321092b6b1652165b253615260529632803282618061425192315321502191602160964021305320612063103210216561526052405150212150
private theorem box22938_13_gram17_checked : box22938_13_gram17.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram16_left = true :=
  Tree.checkToFrom_close_eq box22938_13_gram17_run (by decide +kernel)

private def box22938_13_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram16_right.bind (run row22938Orientation.signs 12 0x432142534321213032104382423143902160605240515310))).map Grid.toRows)
private def box22938_13_gram18_run0 : Option (Grid 12) := box22938_13_gram18_run0Rows.map Grid.ofRows
private theorem box22938_13_gram18_run0_eq : (box22938_13_gram16_right.bind (run row22938Orientation.signs 12 0x432142534321213032104382423143902160605240515310)) = box22938_13_gram18_run0 := by decide +kernel

private theorem box22938_13_gram18_run : box22938_13_gram16_right.bind (run row22938Orientation.signs 12 0x432142534321213032104382423143902160605240515310) = box22938_13_gram18_run0 :=
  box22938_13_gram18_run0_eq

private def box22938_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram18_run0 0 0 4 5 (189198486240307) false).map Grid.toRows)
private def box22938_13_gram18_left : Option (Grid 12) := box22938_13_gram18_leftRows.map Grid.ofRows
private theorem box22938_13_gram18_left_eq : splitChild? row22938Orientation.signs box22938_13_gram18_run0 0 0 4 5 (189198486240307) false = box22938_13_gram18_left := by decide +kernel

private def box22938_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram18_run0 0 0 4 5 (189198486240307) true).map Grid.toRows)
private def box22938_13_gram18_right : Option (Grid 12) := box22938_13_gram18_rightRows.map Grid.ofRows
private theorem box22938_13_gram18_right_eq : splitChild? row22938Orientation.signs box22938_13_gram18_run0 0 0 4 5 (189198486240307) true = box22938_13_gram18_right := by decide +kernel

private def box22938_13_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram18_left.bind (run row22938Orientation.signs 2 0x91434351))).map Grid.toRows)
private def box22938_13_gram19_run0 : Option (Grid 12) := box22938_13_gram19_run0Rows.map Grid.ofRows
private theorem box22938_13_gram19_run0_eq : (box22938_13_gram18_left.bind (run row22938Orientation.signs 2 0x91434351)) = box22938_13_gram19_run0 := by decide +kernel

private theorem box22938_13_gram19_run : box22938_13_gram18_left.bind (run row22938Orientation.signs 2 0x91434351) = box22938_13_gram19_run0 :=
  box22938_13_gram19_run0_eq

private def box22938_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram19_run0 0 0 0 5 (189450519097776) false).map Grid.toRows)
private def box22938_13_gram19_left : Option (Grid 12) := box22938_13_gram19_leftRows.map Grid.ofRows
private theorem box22938_13_gram19_left_eq : splitChild? row22938Orientation.signs box22938_13_gram19_run0 0 0 0 5 (189450519097776) false = box22938_13_gram19_left := by decide +kernel

private def box22938_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22938Orientation.signs box22938_13_gram19_run0 0 0 0 5 (189450519097776) true).map Grid.toRows)
private def box22938_13_gram19_right : Option (Grid 12) := box22938_13_gram19_rightRows.map Grid.ofRows
private theorem box22938_13_gram19_right_eq : splitChild? row22938Orientation.signs box22938_13_gram19_run0 0 0 0 5 (189450519097776) true = box22938_13_gram19_right := by decide +kernel

private def box22938_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram19_left.bind (run row22938Orientation.signs 32 0x98b5b895b89298328532b8618561826195413210b29892b6b896b162983296329132813282619231964021306310321092b6b2539043615296328132826164519231439096402130631032106152213032102160b165605264514351405161505310))).map Grid.toRows)
private def box22938_13_gram20_run0 : Option (Grid 12) := box22938_13_gram20_run0Rows.map Grid.ofRows
private theorem box22938_13_gram20_run0_eq : (box22938_13_gram19_left.bind (run row22938Orientation.signs 32 0x98b5b895b89298328532b8618561826195413210b29892b6b896b162983296329132813282619231964021306310321092b6b2539043615296328132826164519231439096402130631032106152213032102160b165605264514351405161505310)) = box22938_13_gram20_run0 := by decide +kernel

private def box22938_13_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram20_run0.bind (run row22938Orientation.signs 17 0x98b5b895b89298328532b8618561826195413210b29892b6b896b162983296329132))).map Grid.toRows)
private def box22938_13_gram20_run32 : Option (Grid 12) := box22938_13_gram20_run32Rows.map Grid.ofRows
private theorem box22938_13_gram20_run32_eq : (box22938_13_gram20_run0.bind (run row22938Orientation.signs 17 0x98b5b895b89298328532b8618561826195413210b29892b6b896b162983296329132)) = box22938_13_gram20_run32 := by decide +kernel

private theorem box22938_13_gram20_run : box22938_13_gram19_left.bind (run row22938Orientation.signs 49 0x98b5b895b89298328532b8618561826195413210b29892b6b896b162983296329132813282619231964021306310321092b6b2539043615296328132826164519231439096402130631032106152213032102160b165605264514351405161505310) = box22938_13_gram20_run32 :=
  run_from_eq row22938Orientation.signs 32 17 0x98b5b895b89298328532b8618561826195413210b29892b6b896b162983296329132813282619231964021306310321092b6b2539043615296328132826164519231439096402130631032106152213032102160b165605264514351405161505310 box22938_13_gram20_run0_eq (box22938_13_gram20_run32_eq)

def box22938_13_gram20 : Tree 12 := .close 49 0x98b5b895b89298328532b8618561826195413210b29892b6b896b162983296329132813282619231964021306310321092b6b2539043615296328132826164519231439096402130631032106152213032102160b165605264514351405161505310
private theorem box22938_13_gram20_checked : box22938_13_gram20.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram19_left = true :=
  Tree.checkToFrom_close_eq box22938_13_gram20_run (by decide +kernel)

private def box22938_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram19_right.bind (run row22938Orientation.signs 14 0x30b6b395b095b0655094409395439043635260524351953195305310))).map Grid.toRows)
private def box22938_13_gram21_run0 : Option (Grid 12) := box22938_13_gram21_run0Rows.map Grid.ofRows
private theorem box22938_13_gram21_run0_eq : (box22938_13_gram19_right.bind (run row22938Orientation.signs 14 0x30b6b395b095b0655094409395439043635260524351953195305310)) = box22938_13_gram21_run0 := by decide +kernel

private theorem box22938_13_gram21_run : box22938_13_gram19_right.bind (run row22938Orientation.signs 14 0x30b6b395b095b0655094409395439043635260524351953195305310) = box22938_13_gram21_run0 :=
  box22938_13_gram21_run0_eq

def box22938_13_gram21 : Tree 12 := .close 14 0x30b6b395b095b0655094409395439043635260524351953195305310
private theorem box22938_13_gram21_checked : box22938_13_gram21.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram19_right = true :=
  Tree.checkToFrom_close_eq box22938_13_gram21_run (by decide +kernel)

def box22938_13_gram19 : Tree 12 := .split 2 0x91434351 0 5 (189450519097776) box22938_13_gram20 box22938_13_gram21
private theorem box22938_13_gram19_checked : box22938_13_gram19.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box22938_13_gram19_run box22938_13_gram19_left_eq box22938_13_gram19_right_eq box22938_13_gram20_checked box22938_13_gram21_checked

private def box22938_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22938_13_gram18_right.bind (run row22938Orientation.signs 14 0x94304310409390439041403143904310914340314390431043514051))).map Grid.toRows)
private def box22938_13_gram22_run0 : Option (Grid 12) := box22938_13_gram22_run0Rows.map Grid.ofRows
private theorem box22938_13_gram22_run0_eq : (box22938_13_gram18_right.bind (run row22938Orientation.signs 14 0x94304310409390439041403143904310914340314390431043514051)) = box22938_13_gram22_run0 := by decide +kernel

private theorem box22938_13_gram22_run : box22938_13_gram18_right.bind (run row22938Orientation.signs 14 0x94304310409390439041403143904310914340314390431043514051) = box22938_13_gram22_run0 :=
  box22938_13_gram22_run0_eq

def box22938_13_gram22 : Tree 12 := .close 14 0x94304310409390439041403143904310914340314390431043514051
private theorem box22938_13_gram22_checked : box22938_13_gram22.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram18_right = true :=
  Tree.checkToFrom_close_eq box22938_13_gram22_run (by decide +kernel)

def box22938_13_gram18 : Tree 12 := .split 12 0x432142534321213032104382423143902160605240515310 4 5 (189198486240307) box22938_13_gram19 box22938_13_gram22
private theorem box22938_13_gram18_checked : box22938_13_gram18.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram16_right = true :=
  Tree.checkToFrom_split_eq box22938_13_gram18_run box22938_13_gram18_left_eq box22938_13_gram18_right_eq box22938_13_gram19_checked box22938_13_gram22_checked

def box22938_13_gram16 : Tree 12 := .split 3 0x426564514251 0 5 (169941052359979) box22938_13_gram17 box22938_13_gram18
private theorem box22938_13_gram16_checked : box22938_13_gram16.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram8_right = true :=
  Tree.checkToFrom_split_eq box22938_13_gram16_run box22938_13_gram16_left_eq box22938_13_gram16_right_eq box22938_13_gram17_checked box22938_13_gram18_checked

def box22938_13_gram8 : Tree 12 := .split 17 0x50219230213032102160213032106052502121602130321061526052502121303210 4 5 (169436986645042) box22938_13_gram9 box22938_13_gram16
private theorem box22938_13_gram8_checked : box22938_13_gram8.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box22938_13_gram8_run box22938_13_gram8_left_eq box22938_13_gram8_right_eq box22938_13_gram9_checked box22938_13_gram16_checked

def box22938_13_gram0 : Tree 12 := .split 7 0x2130321021303210216573822160 4 5 (129913987454511) box22938_13_gram1 box22938_13_gram8
private theorem box22938_13_gram0_checked : box22938_13_gram0.checkToFrom row22938Orientation.signs (fun _ => false) box22938_13_start = true :=
  Tree.checkToFrom_split_eq box22938_13_gram0_run box22938_13_gram0_left_eq box22938_13_gram0_right_eq box22938_13_gram1_checked box22938_13_gram8_checked

def box22938_13 : CoherenceTree 12 := .box box22938_13_gram0

theorem box22938_13_checked : box22938_13.withAngles row22938Pattern row22938Orientation.signs row22938Cuts
    (fun _ _ => false) (208590549928640, 208959985835573) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22938Pattern) (s := row22938Orientation.signs) (cuts := row22938Cuts)
    (finish := (fun _ _ => false)) (b := (208590549928640, 208959985835573)) (t := box22938_13_gram0)
    box22938_13_start_eq box22938_13_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
