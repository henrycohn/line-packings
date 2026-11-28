module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part76.Row21513Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 21513 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box21513_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row21513Pattern row21513Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box21513_8_start : Option (Grid 12) := box21513_8_startRows.map Grid.ofRows
private theorem box21513_8_start_eq : (some (angleStart row21513Pattern row21513Cuts (206743370393976, 207112806300908))) = box21513_8_start := by decide +kernel

private def box21513_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_start.bind (run row21513Orientation.signs 20 0x21532130321021532130321021535432423121303210215342302130321021537382954121303210))).map Grid.toRows)
private def box21513_8_gram0_run0 : Option (Grid 12) := box21513_8_gram0_run0Rows.map Grid.ofRows
private theorem box21513_8_gram0_run0_eq : (box21513_8_start.bind (run row21513Orientation.signs 20 0x21532130321021532130321021535432423121303210215342302130321021537382954121303210)) = box21513_8_gram0_run0 := by decide +kernel

private theorem box21513_8_gram0_run : box21513_8_start.bind (run row21513Orientation.signs 20 0x21532130321021532130321021535432423121303210215342302130321021537382954121303210) = box21513_8_gram0_run0 :=
  box21513_8_gram0_run0_eq

private def box21513_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram0_run0 0 0 4 7 (-114671920349500) false).map Grid.toRows)
private def box21513_8_gram0_left : Option (Grid 12) := box21513_8_gram0_leftRows.map Grid.ofRows
private theorem box21513_8_gram0_left_eq : splitChild? row21513Orientation.signs box21513_8_gram0_run0 0 0 4 7 (-114671920349500) false = box21513_8_gram0_left := by decide +kernel

private def box21513_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram0_run0 0 0 4 7 (-114671920349500) true).map Grid.toRows)
private def box21513_8_gram0_right : Option (Grid 12) := box21513_8_gram0_rightRows.map Grid.ofRows
private theorem box21513_8_gram0_right_eq : splitChild? row21513Orientation.signs box21513_8_gram0_run0 0 0 4 7 (-114671920349500) true = box21513_8_gram0_right := by decide +kernel

private def box21513_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram0_left.bind (run row21513Orientation.signs 18 0x541050212130421032102153213032102153213032102153213032107194215321303210))).map Grid.toRows)
private def box21513_8_gram1_run0 : Option (Grid 12) := box21513_8_gram1_run0Rows.map Grid.ofRows
private theorem box21513_8_gram1_run0_eq : (box21513_8_gram0_left.bind (run row21513Orientation.signs 18 0x541050212130421032102153213032102153213032102153213032107194215321303210)) = box21513_8_gram1_run0 := by decide +kernel

private theorem box21513_8_gram1_run : box21513_8_gram0_left.bind (run row21513Orientation.signs 18 0x541050212130421032102153213032102153213032102153213032107194215321303210) = box21513_8_gram1_run0 :=
  box21513_8_gram1_run0_eq

private def box21513_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram1_run0 0 0 0 7 (117145109902677) false).map Grid.toRows)
private def box21513_8_gram1_left : Option (Grid 12) := box21513_8_gram1_leftRows.map Grid.ofRows
private theorem box21513_8_gram1_left_eq : splitChild? row21513Orientation.signs box21513_8_gram1_run0 0 0 0 7 (117145109902677) false = box21513_8_gram1_left := by decide +kernel

private def box21513_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram1_run0 0 0 0 7 (117145109902677) true).map Grid.toRows)
private def box21513_8_gram1_right : Option (Grid 12) := box21513_8_gram1_rightRows.map Grid.ofRows
private theorem box21513_8_gram1_right_eq : splitChild? row21513Orientation.signs box21513_8_gram1_run0 0 0 0 7 (117145109902677) true = box21513_8_gram1_right := by decide +kernel

private theorem box21513_8_gram2_run : box21513_8_gram1_left.bind (run row21513Orientation.signs 0 0x0) = box21513_8_gram1_left :=
  run_from_zero row21513Orientation.signs 0 box21513_8_gram1_left

private def box21513_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram1_left 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box21513_8_gram2_left : Option (Grid 12) := box21513_8_gram2_leftRows.map Grid.ofRows
private theorem box21513_8_gram2_left_eq : splitChild? row21513Orientation.signs box21513_8_gram1_left 0 0 4 7 (-160892363325204) false = box21513_8_gram2_left := by decide +kernel

private def box21513_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram1_left 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box21513_8_gram2_right : Option (Grid 12) := box21513_8_gram2_rightRows.map Grid.ofRows
private theorem box21513_8_gram2_right_eq : splitChild? row21513Orientation.signs box21513_8_gram1_left 0 0 4 7 (-160892363325204) true = box21513_8_gram2_right := by decide +kernel

private def box21513_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram2_left.bind (run row21513Orientation.signs 1 0x7194))).map Grid.toRows)
private def box21513_8_gram3_run0 : Option (Grid 12) := box21513_8_gram3_run0Rows.map Grid.ofRows
private theorem box21513_8_gram3_run0_eq : (box21513_8_gram2_left.bind (run row21513Orientation.signs 1 0x7194)) = box21513_8_gram3_run0 := by decide +kernel

private theorem box21513_8_gram3_run : box21513_8_gram2_left.bind (run row21513Orientation.signs 1 0x7194) = box21513_8_gram3_run0 :=
  box21513_8_gram3_run0_eq

private def box21513_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram3_run0 0 0 0 7 (72161261703562) false).map Grid.toRows)
private def box21513_8_gram3_left : Option (Grid 12) := box21513_8_gram3_leftRows.map Grid.ofRows
private theorem box21513_8_gram3_left_eq : splitChild? row21513Orientation.signs box21513_8_gram3_run0 0 0 0 7 (72161261703562) false = box21513_8_gram3_left := by decide +kernel

private def box21513_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram3_run0 0 0 0 7 (72161261703562) true).map Grid.toRows)
private def box21513_8_gram3_right : Option (Grid 12) := box21513_8_gram3_rightRows.map Grid.ofRows
private theorem box21513_8_gram3_right_eq : splitChild? row21513Orientation.signs box21513_8_gram3_run0 0 0 0 7 (72161261703562) true = box21513_8_gram3_right := by decide +kernel

private def box21513_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320))).map Grid.toRows)
private def box21513_8_gram4_run0 : Option (Grid 12) := box21513_8_gram4_run0Rows.map Grid.ofRows
private theorem box21513_8_gram4_run0_eq : (box21513_8_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320)) = box21513_8_gram4_run0 := by decide +kernel

private theorem box21513_8_gram4_run : box21513_8_gram3_left.bind (run row21513Orientation.signs 4 0x7541547071307320) = box21513_8_gram4_run0 :=
  box21513_8_gram4_run0_eq

def box21513_8_gram4 : Tree 12 := .close 4 0x7541547071307320
private theorem box21513_8_gram4_checked : box21513_8_gram4.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram4_run (by decide +kernel)

private theorem box21513_8_gram5_run : box21513_8_gram3_right.bind (run row21513Orientation.signs 0 0x0) = box21513_8_gram3_right :=
  run_from_zero row21513Orientation.signs 0 box21513_8_gram3_right

private def box21513_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram3_right 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box21513_8_gram5_left : Option (Grid 12) := box21513_8_gram5_leftRows.map Grid.ofRows
private theorem box21513_8_gram5_left_eq : splitChild? row21513Orientation.signs box21513_8_gram3_right 0 0 4 7 (-184002584813056) false = box21513_8_gram5_left := by decide +kernel

private def box21513_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram3_right 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box21513_8_gram5_right : Option (Grid 12) := box21513_8_gram5_rightRows.map Grid.ofRows
private theorem box21513_8_gram5_right_eq : splitChild? row21513Orientation.signs box21513_8_gram3_right 0 0 4 7 (-184002584813056) true = box21513_8_gram5_right := by decide +kernel

private def box21513_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram5_left.bind (run row21513Orientation.signs 10 0x7094907490729231903193419041917471947140))).map Grid.toRows)
private def box21513_8_gram6_run0 : Option (Grid 12) := box21513_8_gram6_run0Rows.map Grid.ofRows
private theorem box21513_8_gram6_run0_eq : (box21513_8_gram5_left.bind (run row21513Orientation.signs 10 0x7094907490729231903193419041917471947140)) = box21513_8_gram6_run0 := by decide +kernel

private theorem box21513_8_gram6_run : box21513_8_gram5_left.bind (run row21513Orientation.signs 10 0x7094907490729231903193419041917471947140) = box21513_8_gram6_run0 :=
  box21513_8_gram6_run0_eq

def box21513_8_gram6 : Tree 12 := .close 10 0x7094907490729231903193419041917471947140
private theorem box21513_8_gram6_checked : box21513_8_gram6.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram6_run (by decide +kernel)

private def box21513_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram5_right.bind (run row21513Orientation.signs 2 0x75415470))).map Grid.toRows)
private def box21513_8_gram7_run0 : Option (Grid 12) := box21513_8_gram7_run0Rows.map Grid.ofRows
private theorem box21513_8_gram7_run0_eq : (box21513_8_gram5_right.bind (run row21513Orientation.signs 2 0x75415470)) = box21513_8_gram7_run0 := by decide +kernel

private theorem box21513_8_gram7_run : box21513_8_gram5_right.bind (run row21513Orientation.signs 2 0x75415470) = box21513_8_gram7_run0 :=
  box21513_8_gram7_run0_eq

def box21513_8_gram7 : Tree 12 := .close 2 0x75415470
private theorem box21513_8_gram7_checked : box21513_8_gram7.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box21513_8_gram7_run (by decide +kernel)

def box21513_8_gram5 : Tree 12 := .split 0 0x0 4 7 (-184002584813056) box21513_8_gram6 box21513_8_gram7
private theorem box21513_8_gram5_checked : box21513_8_gram5.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box21513_8_gram5_run box21513_8_gram5_left_eq box21513_8_gram5_right_eq box21513_8_gram6_checked box21513_8_gram7_checked

def box21513_8_gram3 : Tree 12 := .split 1 0x7194 0 7 (72161261703562) box21513_8_gram4 box21513_8_gram5
private theorem box21513_8_gram3_checked : box21513_8_gram3.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box21513_8_gram3_run box21513_8_gram3_left_eq box21513_8_gram3_right_eq box21513_8_gram4_checked box21513_8_gram5_checked

private def box21513_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram2_right.bind (run row21513Orientation.signs 2 0x50415470))).map Grid.toRows)
private def box21513_8_gram8_run0 : Option (Grid 12) := box21513_8_gram8_run0Rows.map Grid.ofRows
private theorem box21513_8_gram8_run0_eq : (box21513_8_gram2_right.bind (run row21513Orientation.signs 2 0x50415470)) = box21513_8_gram8_run0 := by decide +kernel

private theorem box21513_8_gram8_run : box21513_8_gram2_right.bind (run row21513Orientation.signs 2 0x50415470) = box21513_8_gram8_run0 :=
  box21513_8_gram8_run0_eq

def box21513_8_gram8 : Tree 12 := .close 2 0x50415470
private theorem box21513_8_gram8_checked : box21513_8_gram8.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box21513_8_gram8_run (by decide +kernel)

def box21513_8_gram2 : Tree 12 := .split 0 0x0 4 7 (-160892363325204) box21513_8_gram3 box21513_8_gram8
private theorem box21513_8_gram2_checked : box21513_8_gram2.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box21513_8_gram2_run box21513_8_gram2_left_eq box21513_8_gram2_right_eq box21513_8_gram3_checked box21513_8_gram8_checked

private def box21513_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram1_right.bind (run row21513Orientation.signs 1 0x7320))).map Grid.toRows)
private def box21513_8_gram9_run0 : Option (Grid 12) := box21513_8_gram9_run0Rows.map Grid.ofRows
private theorem box21513_8_gram9_run0_eq : (box21513_8_gram1_right.bind (run row21513Orientation.signs 1 0x7320)) = box21513_8_gram9_run0 := by decide +kernel

private theorem box21513_8_gram9_run : box21513_8_gram1_right.bind (run row21513Orientation.signs 1 0x7320) = box21513_8_gram9_run0 :=
  box21513_8_gram9_run0_eq

private def box21513_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram9_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box21513_8_gram9_left : Option (Grid 12) := box21513_8_gram9_leftRows.map Grid.ofRows
private theorem box21513_8_gram9_left_eq : splitChild? row21513Orientation.signs box21513_8_gram9_run0 0 0 4 7 (-160892363325204) false = box21513_8_gram9_left := by decide +kernel

private def box21513_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram9_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box21513_8_gram9_right : Option (Grid 12) := box21513_8_gram9_rightRows.map Grid.ofRows
private theorem box21513_8_gram9_right_eq : splitChild? row21513Orientation.signs box21513_8_gram9_run0 0 0 4 7 (-160892363325204) true = box21513_8_gram9_right := by decide +kernel

private def box21513_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140))).map Grid.toRows)
private def box21513_8_gram10_run0 : Option (Grid 12) := box21513_8_gram10_run0Rows.map Grid.ofRows
private theorem box21513_8_gram10_run0_eq : (box21513_8_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140)) = box21513_8_gram10_run0 := by decide +kernel

private theorem box21513_8_gram10_run : box21513_8_gram9_left.bind (run row21513Orientation.signs 3 0x719491747140) = box21513_8_gram10_run0 :=
  box21513_8_gram10_run0_eq

private def box21513_8_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram10_run0 0 0 0 7 (161502649122242) false).map Grid.toRows)
private def box21513_8_gram10_left : Option (Grid 12) := box21513_8_gram10_leftRows.map Grid.ofRows
private theorem box21513_8_gram10_left_eq : splitChild? row21513Orientation.signs box21513_8_gram10_run0 0 0 0 7 (161502649122242) false = box21513_8_gram10_left := by decide +kernel

private def box21513_8_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram10_run0 0 0 0 7 (161502649122242) true).map Grid.toRows)
private def box21513_8_gram10_right : Option (Grid 12) := box21513_8_gram10_rightRows.map Grid.ofRows
private theorem box21513_8_gram10_right_eq : splitChild? row21513Orientation.signs box21513_8_gram10_run0 0 0 0 7 (161502649122242) true = box21513_8_gram10_right := by decide +kernel

private def box21513_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram10_left.bind (run row21513Orientation.signs 3 0x917475327340))).map Grid.toRows)
private def box21513_8_gram11_run0 : Option (Grid 12) := box21513_8_gram11_run0Rows.map Grid.ofRows
private theorem box21513_8_gram11_run0_eq : (box21513_8_gram10_left.bind (run row21513Orientation.signs 3 0x917475327340)) = box21513_8_gram11_run0 := by decide +kernel

private theorem box21513_8_gram11_run : box21513_8_gram10_left.bind (run row21513Orientation.signs 3 0x917475327340) = box21513_8_gram11_run0 :=
  box21513_8_gram11_run0_eq

private def box21513_8_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram11_run0 0 0 4 7 (-184002584813056) false).map Grid.toRows)
private def box21513_8_gram11_left : Option (Grid 12) := box21513_8_gram11_leftRows.map Grid.ofRows
private theorem box21513_8_gram11_left_eq : splitChild? row21513Orientation.signs box21513_8_gram11_run0 0 0 4 7 (-184002584813056) false = box21513_8_gram11_left := by decide +kernel

private def box21513_8_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram11_run0 0 0 4 7 (-184002584813056) true).map Grid.toRows)
private def box21513_8_gram11_right : Option (Grid 12) := box21513_8_gram11_rightRows.map Grid.ofRows
private theorem box21513_8_gram11_right_eq : splitChild? row21513Orientation.signs box21513_8_gram11_run0 0 0 4 7 (-184002584813056) true = box21513_8_gram11_right := by decide +kernel

private def box21513_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram11_left.bind (run row21513Orientation.signs 17 0x91309310914390439372907292819071934132404297917492817194917473407140))).map Grid.toRows)
private def box21513_8_gram12_run0 : Option (Grid 12) := box21513_8_gram12_run0Rows.map Grid.ofRows
private theorem box21513_8_gram12_run0_eq : (box21513_8_gram11_left.bind (run row21513Orientation.signs 17 0x91309310914390439372907292819071934132404297917492817194917473407140)) = box21513_8_gram12_run0 := by decide +kernel

private theorem box21513_8_gram12_run : box21513_8_gram11_left.bind (run row21513Orientation.signs 17 0x91309310914390439372907292819071934132404297917492817194917473407140) = box21513_8_gram12_run0 :=
  box21513_8_gram12_run0_eq

def box21513_8_gram12 : Tree 12 := .close 17 0x91309310914390439372907292819071934132404297917492817194917473407140
private theorem box21513_8_gram12_checked : box21513_8_gram12.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram11_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram12_run (by decide +kernel)

private def box21513_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram11_right.bind (run row21513Orientation.signs 13 0x4210429792742143928142313240429792759574917495717140))).map Grid.toRows)
private def box21513_8_gram13_run0 : Option (Grid 12) := box21513_8_gram13_run0Rows.map Grid.ofRows
private theorem box21513_8_gram13_run0_eq : (box21513_8_gram11_right.bind (run row21513Orientation.signs 13 0x4210429792742143928142313240429792759574917495717140)) = box21513_8_gram13_run0 := by decide +kernel

private theorem box21513_8_gram13_run : box21513_8_gram11_right.bind (run row21513Orientation.signs 13 0x4210429792742143928142313240429792759574917495717140) = box21513_8_gram13_run0 :=
  box21513_8_gram13_run0_eq

def box21513_8_gram13 : Tree 12 := .close 13 0x4210429792742143928142313240429792759574917495717140
private theorem box21513_8_gram13_checked : box21513_8_gram13.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram11_right = true :=
  Tree.checkToFrom_close_eq box21513_8_gram13_run (by decide +kernel)

def box21513_8_gram11 : Tree 12 := .split 3 0x917475327340 4 7 (-184002584813056) box21513_8_gram12 box21513_8_gram13
private theorem box21513_8_gram11_checked : box21513_8_gram11.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram10_left = true :=
  Tree.checkToFrom_split_eq box21513_8_gram11_run box21513_8_gram11_left_eq box21513_8_gram11_right_eq box21513_8_gram12_checked box21513_8_gram13_checked

private def box21513_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram10_right.bind (run row21513Orientation.signs 15 0x214042104297219792759574917454737453753295715371734073207120))).map Grid.toRows)
private def box21513_8_gram14_run0 : Option (Grid 12) := box21513_8_gram14_run0Rows.map Grid.ofRows
private theorem box21513_8_gram14_run0_eq : (box21513_8_gram10_right.bind (run row21513Orientation.signs 15 0x214042104297219792759574917454737453753295715371734073207120)) = box21513_8_gram14_run0 := by decide +kernel

private theorem box21513_8_gram14_run : box21513_8_gram10_right.bind (run row21513Orientation.signs 15 0x214042104297219792759574917454737453753295715371734073207120) = box21513_8_gram14_run0 :=
  box21513_8_gram14_run0_eq

def box21513_8_gram14 : Tree 12 := .close 15 0x214042104297219792759574917454737453753295715371734073207120
private theorem box21513_8_gram14_checked : box21513_8_gram14.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram10_right = true :=
  Tree.checkToFrom_close_eq box21513_8_gram14_run (by decide +kernel)

def box21513_8_gram10 : Tree 12 := .split 3 0x719491747140 0 7 (161502649122242) box21513_8_gram11 box21513_8_gram14
private theorem box21513_8_gram10_checked : box21513_8_gram10.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram9_left = true :=
  Tree.checkToFrom_split_eq box21513_8_gram10_run box21513_8_gram10_left_eq box21513_8_gram10_right_eq box21513_8_gram11_checked box21513_8_gram14_checked

private theorem box21513_8_gram15_run : box21513_8_gram9_right.bind (run row21513Orientation.signs 0 0x0) = box21513_8_gram9_right :=
  run_from_zero row21513Orientation.signs 0 box21513_8_gram9_right

private def box21513_8_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram9_right 0 0 0 7 (162128958101792) false).map Grid.toRows)
private def box21513_8_gram15_left : Option (Grid 12) := box21513_8_gram15_leftRows.map Grid.ofRows
private theorem box21513_8_gram15_left_eq : splitChild? row21513Orientation.signs box21513_8_gram9_right 0 0 0 7 (162128958101792) false = box21513_8_gram15_left := by decide +kernel

private def box21513_8_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram9_right 0 0 0 7 (162128958101792) true).map Grid.toRows)
private def box21513_8_gram15_right : Option (Grid 12) := box21513_8_gram15_rightRows.map Grid.ofRows
private theorem box21513_8_gram15_right_eq : splitChild? row21513Orientation.signs box21513_8_gram9_right 0 0 0 7 (162128958101792) true = box21513_8_gram15_right := by decide +kernel

private def box21513_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram15_left.bind (run row21513Orientation.signs 25 0x4297917421539281324021307120421042972153928132404210429791749281213071202153324042979281917471407120))).map Grid.toRows)
private def box21513_8_gram16_run0 : Option (Grid 12) := box21513_8_gram16_run0Rows.map Grid.ofRows
private theorem box21513_8_gram16_run0_eq : (box21513_8_gram15_left.bind (run row21513Orientation.signs 25 0x4297917421539281324021307120421042972153928132404210429791749281213071202153324042979281917471407120)) = box21513_8_gram16_run0 := by decide +kernel

private theorem box21513_8_gram16_run : box21513_8_gram15_left.bind (run row21513Orientation.signs 25 0x4297917421539281324021307120421042972153928132404210429791749281213071202153324042979281917471407120) = box21513_8_gram16_run0 :=
  box21513_8_gram16_run0_eq

private def box21513_8_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram16_run0 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box21513_8_gram16_left : Option (Grid 12) := box21513_8_gram16_leftRows.map Grid.ofRows
private theorem box21513_8_gram16_left_eq : splitChild? row21513Orientation.signs box21513_8_gram16_run0 0 0 4 7 (-137782141837352) false = box21513_8_gram16_left := by decide +kernel

private def box21513_8_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram16_run0 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box21513_8_gram16_right : Option (Grid 12) := box21513_8_gram16_rightRows.map Grid.ofRows
private theorem box21513_8_gram16_right_eq : splitChild? row21513Orientation.signs box21513_8_gram16_run0 0 0 4 7 (-137782141837352) true = box21513_8_gram16_right := by decide +kernel

private def box21513_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram16_left.bind (run row21513Orientation.signs 14 0x74204297704292812130429791749281427032407140213071204210))).map Grid.toRows)
private def box21513_8_gram17_run0 : Option (Grid 12) := box21513_8_gram17_run0Rows.map Grid.ofRows
private theorem box21513_8_gram17_run0_eq : (box21513_8_gram16_left.bind (run row21513Orientation.signs 14 0x74204297704292812130429791749281427032407140213071204210)) = box21513_8_gram17_run0 := by decide +kernel

private theorem box21513_8_gram17_run : box21513_8_gram16_left.bind (run row21513Orientation.signs 14 0x74204297704292812130429791749281427032407140213071204210) = box21513_8_gram17_run0 :=
  box21513_8_gram17_run0_eq

def box21513_8_gram17 : Tree 12 := .close 14 0x74204297704292812130429791749281427032407140213071204210
private theorem box21513_8_gram17_checked : box21513_8_gram17.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram16_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram17_run (by decide +kernel)

private def box21513_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram16_right.bind (run row21513Orientation.signs 7 0x4297927595749571427075407140))).map Grid.toRows)
private def box21513_8_gram18_run0 : Option (Grid 12) := box21513_8_gram18_run0Rows.map Grid.ofRows
private theorem box21513_8_gram18_run0_eq : (box21513_8_gram16_right.bind (run row21513Orientation.signs 7 0x4297927595749571427075407140)) = box21513_8_gram18_run0 := by decide +kernel

private theorem box21513_8_gram18_run : box21513_8_gram16_right.bind (run row21513Orientation.signs 7 0x4297927595749571427075407140) = box21513_8_gram18_run0 :=
  box21513_8_gram18_run0_eq

def box21513_8_gram18 : Tree 12 := .close 7 0x4297927595749571427075407140
private theorem box21513_8_gram18_checked : box21513_8_gram18.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram16_right = true :=
  Tree.checkToFrom_close_eq box21513_8_gram18_run (by decide +kernel)

def box21513_8_gram16 : Tree 12 := .split 25 0x4297917421539281324021307120421042972153928132404210429791749281213071202153324042979281917471407120 4 7 (-137782141837352) box21513_8_gram17 box21513_8_gram18
private theorem box21513_8_gram16_checked : box21513_8_gram16.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram15_left = true :=
  Tree.checkToFrom_split_eq box21513_8_gram16_run box21513_8_gram16_left_eq box21513_8_gram16_right_eq box21513_8_gram17_checked box21513_8_gram18_checked

private theorem box21513_8_gram19_run : box21513_8_gram15_right.bind (run row21513Orientation.signs 0 0x0) = box21513_8_gram15_right :=
  run_from_zero row21513Orientation.signs 0 box21513_8_gram15_right

private def box21513_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram15_right 0 0 4 7 (-137782141837352) false).map Grid.toRows)
private def box21513_8_gram19_left : Option (Grid 12) := box21513_8_gram19_leftRows.map Grid.ofRows
private theorem box21513_8_gram19_left_eq : splitChild? row21513Orientation.signs box21513_8_gram15_right 0 0 4 7 (-137782141837352) false = box21513_8_gram19_left := by decide +kernel

private def box21513_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram15_right 0 0 4 7 (-137782141837352) true).map Grid.toRows)
private def box21513_8_gram19_right : Option (Grid 12) := box21513_8_gram19_rightRows.map Grid.ofRows
private theorem box21513_8_gram19_right_eq : splitChild? row21513Orientation.signs box21513_8_gram15_right 0 0 4 7 (-137782141837352) true = box21513_8_gram19_right := by decide +kernel

private def box21513_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram19_left.bind (run row21513Orientation.signs 15 0x429792814231324042979275957491749571547171949174753273407140))).map Grid.toRows)
private def box21513_8_gram20_run0 : Option (Grid 12) := box21513_8_gram20_run0Rows.map Grid.ofRows
private theorem box21513_8_gram20_run0_eq : (box21513_8_gram19_left.bind (run row21513Orientation.signs 15 0x429792814231324042979275957491749571547171949174753273407140)) = box21513_8_gram20_run0 := by decide +kernel

private theorem box21513_8_gram20_run : box21513_8_gram19_left.bind (run row21513Orientation.signs 15 0x429792814231324042979275957491749571547171949174753273407140) = box21513_8_gram20_run0 :=
  box21513_8_gram20_run0_eq

def box21513_8_gram20 : Tree 12 := .close 15 0x429792814231324042979275957491749571547171949174753273407140
private theorem box21513_8_gram20_checked : box21513_8_gram20.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram20_run (by decide +kernel)

private def box21513_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram19_right.bind (run row21513Orientation.signs 5 0x21404297928191747140))).map Grid.toRows)
private def box21513_8_gram21_run0 : Option (Grid 12) := box21513_8_gram21_run0Rows.map Grid.ofRows
private theorem box21513_8_gram21_run0_eq : (box21513_8_gram19_right.bind (run row21513Orientation.signs 5 0x21404297928191747140)) = box21513_8_gram21_run0 := by decide +kernel

private theorem box21513_8_gram21_run : box21513_8_gram19_right.bind (run row21513Orientation.signs 5 0x21404297928191747140) = box21513_8_gram21_run0 :=
  box21513_8_gram21_run0_eq

def box21513_8_gram21 : Tree 12 := .close 5 0x21404297928191747140
private theorem box21513_8_gram21_checked : box21513_8_gram21.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box21513_8_gram21_run (by decide +kernel)

def box21513_8_gram19 : Tree 12 := .split 0 0x0 4 7 (-137782141837352) box21513_8_gram20 box21513_8_gram21
private theorem box21513_8_gram19_checked : box21513_8_gram19.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram15_right = true :=
  Tree.checkToFrom_split_eq box21513_8_gram19_run box21513_8_gram19_left_eq box21513_8_gram19_right_eq box21513_8_gram20_checked box21513_8_gram21_checked

def box21513_8_gram15 : Tree 12 := .split 0 0x0 0 7 (162128958101792) box21513_8_gram16 box21513_8_gram19
private theorem box21513_8_gram15_checked : box21513_8_gram15.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram9_right = true :=
  Tree.checkToFrom_split_eq box21513_8_gram15_run box21513_8_gram15_left_eq box21513_8_gram15_right_eq box21513_8_gram16_checked box21513_8_gram19_checked

def box21513_8_gram9 : Tree 12 := .split 1 0x7320 4 7 (-160892363325204) box21513_8_gram10 box21513_8_gram15
private theorem box21513_8_gram9_checked : box21513_8_gram9.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box21513_8_gram9_run box21513_8_gram9_left_eq box21513_8_gram9_right_eq box21513_8_gram10_checked box21513_8_gram15_checked

def box21513_8_gram1 : Tree 12 := .split 18 0x541050212130421032102153213032102153213032102153213032107194215321303210 0 7 (117145109902677) box21513_8_gram2 box21513_8_gram9
private theorem box21513_8_gram1_checked : box21513_8_gram1.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box21513_8_gram1_run box21513_8_gram1_left_eq box21513_8_gram1_right_eq box21513_8_gram2_checked box21513_8_gram9_checked

private def box21513_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram0_right.bind (run row21513Orientation.signs 7 0x7054541042102153502121303210))).map Grid.toRows)
private def box21513_8_gram22_run0 : Option (Grid 12) := box21513_8_gram22_run0Rows.map Grid.ofRows
private theorem box21513_8_gram22_run0_eq : (box21513_8_gram0_right.bind (run row21513Orientation.signs 7 0x7054541042102153502121303210)) = box21513_8_gram22_run0 := by decide +kernel

private theorem box21513_8_gram22_run : box21513_8_gram0_right.bind (run row21513Orientation.signs 7 0x7054541042102153502121303210) = box21513_8_gram22_run0 :=
  box21513_8_gram22_run0_eq

private def box21513_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram22_run0 0 0 0 7 (156178661973631) false).map Grid.toRows)
private def box21513_8_gram22_left : Option (Grid 12) := box21513_8_gram22_leftRows.map Grid.ofRows
private theorem box21513_8_gram22_left_eq : splitChild? row21513Orientation.signs box21513_8_gram22_run0 0 0 0 7 (156178661973631) false = box21513_8_gram22_left := by decide +kernel

private def box21513_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram22_run0 0 0 0 7 (156178661973631) true).map Grid.toRows)
private def box21513_8_gram22_right : Option (Grid 12) := box21513_8_gram22_rightRows.map Grid.ofRows
private theorem box21513_8_gram22_right_eq : splitChild? row21513Orientation.signs box21513_8_gram22_run0 0 0 0 7 (156178661973631) true = box21513_8_gram22_right := by decide +kernel

private def box21513_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram22_left.bind (run row21513Orientation.signs 2 0x54707540))).map Grid.toRows)
private def box21513_8_gram23_run0 : Option (Grid 12) := box21513_8_gram23_run0Rows.map Grid.ofRows
private theorem box21513_8_gram23_run0_eq : (box21513_8_gram22_left.bind (run row21513Orientation.signs 2 0x54707540)) = box21513_8_gram23_run0 := by decide +kernel

private theorem box21513_8_gram23_run : box21513_8_gram22_left.bind (run row21513Orientation.signs 2 0x54707540) = box21513_8_gram23_run0 :=
  box21513_8_gram23_run0_eq

def box21513_8_gram23 : Tree 12 := .close 2 0x54707540
private theorem box21513_8_gram23_checked : box21513_8_gram23.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram23_run (by decide +kernel)

private def box21513_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram22_right.bind (run row21513Orientation.signs 1 0x7120))).map Grid.toRows)
private def box21513_8_gram24_run0 : Option (Grid 12) := box21513_8_gram24_run0Rows.map Grid.ofRows
private theorem box21513_8_gram24_run0_eq : (box21513_8_gram22_right.bind (run row21513Orientation.signs 1 0x7120)) = box21513_8_gram24_run0 := by decide +kernel

private theorem box21513_8_gram24_run : box21513_8_gram22_right.bind (run row21513Orientation.signs 1 0x7120) = box21513_8_gram24_run0 :=
  box21513_8_gram24_run0_eq

private def box21513_8_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram24_run0 0 0 4 7 (-68451477373796) false).map Grid.toRows)
private def box21513_8_gram24_left : Option (Grid 12) := box21513_8_gram24_leftRows.map Grid.ofRows
private theorem box21513_8_gram24_left_eq : splitChild? row21513Orientation.signs box21513_8_gram24_run0 0 0 4 7 (-68451477373796) false = box21513_8_gram24_left := by decide +kernel

private def box21513_8_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram24_run0 0 0 4 7 (-68451477373796) true).map Grid.toRows)
private def box21513_8_gram24_right : Option (Grid 12) := box21513_8_gram24_rightRows.map Grid.ofRows
private theorem box21513_8_gram24_right_eq : splitChild? row21513Orientation.signs box21513_8_gram24_run0 0 0 4 7 (-68451477373796) true = box21513_8_gram24_right := by decide +kernel

private def box21513_8_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram24_left.bind (run row21513Orientation.signs 11 0x72404210429721437042324074204297928191747140))).map Grid.toRows)
private def box21513_8_gram25_run0 : Option (Grid 12) := box21513_8_gram25_run0Rows.map Grid.ofRows
private theorem box21513_8_gram25_run0_eq : (box21513_8_gram24_left.bind (run row21513Orientation.signs 11 0x72404210429721437042324074204297928191747140)) = box21513_8_gram25_run0 := by decide +kernel

private theorem box21513_8_gram25_run : box21513_8_gram24_left.bind (run row21513Orientation.signs 11 0x72404210429721437042324074204297928191747140) = box21513_8_gram25_run0 :=
  box21513_8_gram25_run0_eq

def box21513_8_gram25 : Tree 12 := .close 11 0x72404210429721437042324074204297928191747140
private theorem box21513_8_gram25_checked : box21513_8_gram25.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram24_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram25_run (by decide +kernel)

private def box21513_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram24_right.bind (run row21513Orientation.signs 2 0x54717140))).map Grid.toRows)
private def box21513_8_gram26_run0 : Option (Grid 12) := box21513_8_gram26_run0Rows.map Grid.ofRows
private theorem box21513_8_gram26_run0_eq : (box21513_8_gram24_right.bind (run row21513Orientation.signs 2 0x54717140)) = box21513_8_gram26_run0 := by decide +kernel

private theorem box21513_8_gram26_run : box21513_8_gram24_right.bind (run row21513Orientation.signs 2 0x54717140) = box21513_8_gram26_run0 :=
  box21513_8_gram26_run0_eq

private def box21513_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram26_run0 0 0 0 7 (181645734137269) false).map Grid.toRows)
private def box21513_8_gram26_left : Option (Grid 12) := box21513_8_gram26_leftRows.map Grid.ofRows
private theorem box21513_8_gram26_left_eq : splitChild? row21513Orientation.signs box21513_8_gram26_run0 0 0 0 7 (181645734137269) false = box21513_8_gram26_left := by decide +kernel

private def box21513_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram26_run0 0 0 0 7 (181645734137269) true).map Grid.toRows)
private def box21513_8_gram26_right : Option (Grid 12) := box21513_8_gram26_rightRows.map Grid.ofRows
private theorem box21513_8_gram26_right_eq : splitChild? row21513Orientation.signs box21513_8_gram26_run0 0 0 0 7 (181645734137269) true = box21513_8_gram26_right := by decide +kernel

private def box21513_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram26_left.bind (run row21513Orientation.signs 4 0x7052504154707540))).map Grid.toRows)
private def box21513_8_gram27_run0 : Option (Grid 12) := box21513_8_gram27_run0Rows.map Grid.ofRows
private theorem box21513_8_gram27_run0_eq : (box21513_8_gram26_left.bind (run row21513Orientation.signs 4 0x7052504154707540)) = box21513_8_gram27_run0 := by decide +kernel

private theorem box21513_8_gram27_run : box21513_8_gram26_left.bind (run row21513Orientation.signs 4 0x7052504154707540) = box21513_8_gram27_run0 :=
  box21513_8_gram27_run0_eq

def box21513_8_gram27 : Tree 12 := .close 4 0x7052504154707540
private theorem box21513_8_gram27_checked : box21513_8_gram27.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram26_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram27_run (by decide +kernel)

private theorem box21513_8_gram28_run : box21513_8_gram26_right.bind (run row21513Orientation.signs 0 0x0) = box21513_8_gram26_right :=
  run_from_zero row21513Orientation.signs 0 box21513_8_gram26_right

private def box21513_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram26_right 0 0 4 7 (-45341255885944) false).map Grid.toRows)
private def box21513_8_gram28_left : Option (Grid 12) := box21513_8_gram28_leftRows.map Grid.ofRows
private theorem box21513_8_gram28_left_eq : splitChild? row21513Orientation.signs box21513_8_gram26_right 0 0 4 7 (-45341255885944) false = box21513_8_gram28_left := by decide +kernel

private def box21513_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row21513Orientation.signs box21513_8_gram26_right 0 0 4 7 (-45341255885944) true).map Grid.toRows)
private def box21513_8_gram28_right : Option (Grid 12) := box21513_8_gram28_rightRows.map Grid.ofRows
private theorem box21513_8_gram28_right_eq : splitChild? row21513Orientation.signs box21513_8_gram26_right 0 0 4 7 (-45341255885944) true = box21513_8_gram28_right := by decide +kernel

private def box21513_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram28_left.bind (run row21513Orientation.signs 3 0x429792744270))).map Grid.toRows)
private def box21513_8_gram29_run0 : Option (Grid 12) := box21513_8_gram29_run0Rows.map Grid.ofRows
private theorem box21513_8_gram29_run0_eq : (box21513_8_gram28_left.bind (run row21513Orientation.signs 3 0x429792744270)) = box21513_8_gram29_run0 := by decide +kernel

private theorem box21513_8_gram29_run : box21513_8_gram28_left.bind (run row21513Orientation.signs 3 0x429792744270) = box21513_8_gram29_run0 :=
  box21513_8_gram29_run0_eq

def box21513_8_gram29 : Tree 12 := .close 3 0x429792744270
private theorem box21513_8_gram29_checked : box21513_8_gram29.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram28_left = true :=
  Tree.checkToFrom_close_eq box21513_8_gram29_run (by decide +kernel)

private def box21513_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box21513_8_gram28_right.bind (run row21513Orientation.signs 3 0x742042757540))).map Grid.toRows)
private def box21513_8_gram30_run0 : Option (Grid 12) := box21513_8_gram30_run0Rows.map Grid.ofRows
private theorem box21513_8_gram30_run0_eq : (box21513_8_gram28_right.bind (run row21513Orientation.signs 3 0x742042757540)) = box21513_8_gram30_run0 := by decide +kernel

private theorem box21513_8_gram30_run : box21513_8_gram28_right.bind (run row21513Orientation.signs 3 0x742042757540) = box21513_8_gram30_run0 :=
  box21513_8_gram30_run0_eq

def box21513_8_gram30 : Tree 12 := .close 3 0x742042757540
private theorem box21513_8_gram30_checked : box21513_8_gram30.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram28_right = true :=
  Tree.checkToFrom_close_eq box21513_8_gram30_run (by decide +kernel)

def box21513_8_gram28 : Tree 12 := .split 0 0x0 4 7 (-45341255885944) box21513_8_gram29 box21513_8_gram30
private theorem box21513_8_gram28_checked : box21513_8_gram28.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box21513_8_gram28_run box21513_8_gram28_left_eq box21513_8_gram28_right_eq box21513_8_gram29_checked box21513_8_gram30_checked

def box21513_8_gram26 : Tree 12 := .split 2 0x54717140 0 7 (181645734137269) box21513_8_gram27 box21513_8_gram28
private theorem box21513_8_gram26_checked : box21513_8_gram26.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram24_right = true :=
  Tree.checkToFrom_split_eq box21513_8_gram26_run box21513_8_gram26_left_eq box21513_8_gram26_right_eq box21513_8_gram27_checked box21513_8_gram28_checked

def box21513_8_gram24 : Tree 12 := .split 1 0x7120 4 7 (-68451477373796) box21513_8_gram25 box21513_8_gram26
private theorem box21513_8_gram24_checked : box21513_8_gram24.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram22_right = true :=
  Tree.checkToFrom_split_eq box21513_8_gram24_run box21513_8_gram24_left_eq box21513_8_gram24_right_eq box21513_8_gram25_checked box21513_8_gram26_checked

def box21513_8_gram22 : Tree 12 := .split 7 0x7054541042102153502121303210 0 7 (156178661973631) box21513_8_gram23 box21513_8_gram24
private theorem box21513_8_gram22_checked : box21513_8_gram22.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box21513_8_gram22_run box21513_8_gram22_left_eq box21513_8_gram22_right_eq box21513_8_gram23_checked box21513_8_gram24_checked

def box21513_8_gram0 : Tree 12 := .split 20 0x21532130321021532130321021535432423121303210215342302130321021537382954121303210 4 7 (-114671920349500) box21513_8_gram1 box21513_8_gram22
private theorem box21513_8_gram0_checked : box21513_8_gram0.checkToFrom row21513Orientation.signs (fun _ => false) box21513_8_start = true :=
  Tree.checkToFrom_split_eq box21513_8_gram0_run box21513_8_gram0_left_eq box21513_8_gram0_right_eq box21513_8_gram1_checked box21513_8_gram22_checked

def box21513_8 : CoherenceTree 12 := .box box21513_8_gram0

theorem box21513_8_checked : box21513_8.withAngles row21513Pattern row21513Orientation.signs row21513Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row21513Pattern) (s := row21513Orientation.signs) (cuts := row21513Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box21513_8_gram0)
    box21513_8_start_eq box21513_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
