module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part99.Row25292Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 25292 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box25292_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row25292Pattern row25292Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box25292_5_start : Option (Grid 12) := box25292_5_startRows.map Grid.ofRows
private theorem box25292_5_start_eq : (some (angleStart row25292Pattern row25292Cuts (205635062673177, 206004498580110))) = box25292_5_start := by decide +kernel

private def box25292_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_start.bind (run row25292Orientation.signs 16 0x3271924021303210327142802130748380739853904382713271876121303210))).map Grid.toRows)
private def box25292_5_gram0_run0 : Option (Grid 12) := box25292_5_gram0_run0Rows.map Grid.ofRows
private theorem box25292_5_gram0_run0_eq : (box25292_5_start.bind (run row25292Orientation.signs 16 0x3271924021303210327142802130748380739853904382713271876121303210)) = box25292_5_gram0_run0 := by decide +kernel

private theorem box25292_5_gram0_run : box25292_5_start.bind (run row25292Orientation.signs 16 0x3271924021303210327142802130748380739853904382713271876121303210) = box25292_5_gram0_run0 :=
  box25292_5_gram0_run0_eq

private def box25292_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram0_run0 0 0 0 9 (-58412348132601) false).map Grid.toRows)
private def box25292_5_gram0_left : Option (Grid 12) := box25292_5_gram0_leftRows.map Grid.ofRows
private theorem box25292_5_gram0_left_eq : splitChild? row25292Orientation.signs box25292_5_gram0_run0 0 0 0 9 (-58412348132601) false = box25292_5_gram0_left := by decide +kernel

private def box25292_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram0_run0 0 0 0 9 (-58412348132601) true).map Grid.toRows)
private def box25292_5_gram0_right : Option (Grid 12) := box25292_5_gram0_rightRows.map Grid.ofRows
private theorem box25292_5_gram0_right_eq : splitChild? row25292Orientation.signs box25292_5_gram0_run0 0 0 0 9 (-58412348132601) true = box25292_5_gram0_right := by decide +kernel

private def box25292_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram0_left.bind (run row25292Orientation.signs 15 0x964060749864608276219640213032109281327182619840914021303210))).map Grid.toRows)
private def box25292_5_gram1_run0 : Option (Grid 12) := box25292_5_gram1_run0Rows.map Grid.ofRows
private theorem box25292_5_gram1_run0_eq : (box25292_5_gram0_left.bind (run row25292Orientation.signs 15 0x964060749864608276219640213032109281327182619840914021303210)) = box25292_5_gram1_run0 := by decide +kernel

private theorem box25292_5_gram1_run : box25292_5_gram0_left.bind (run row25292Orientation.signs 15 0x964060749864608276219640213032109281327182619840914021303210) = box25292_5_gram1_run0 :=
  box25292_5_gram1_run0_eq

private def box25292_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram1_run0 0 0 0 9 (-101253902273378) false).map Grid.toRows)
private def box25292_5_gram1_left : Option (Grid 12) := box25292_5_gram1_leftRows.map Grid.ofRows
private theorem box25292_5_gram1_left_eq : splitChild? row25292Orientation.signs box25292_5_gram1_run0 0 0 0 9 (-101253902273378) false = box25292_5_gram1_left := by decide +kernel

private def box25292_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram1_run0 0 0 0 9 (-101253902273378) true).map Grid.toRows)
private def box25292_5_gram1_right : Option (Grid 12) := box25292_5_gram1_rightRows.map Grid.ofRows
private theorem box25292_5_gram1_right_eq : splitChild? row25292Orientation.signs box25292_5_gram1_run0 0 0 0 9 (-101253902273378) true = box25292_5_gram1_right := by decide +kernel

private def box25292_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram1_left.bind (run row25292Orientation.signs 2 0x90629640))).map Grid.toRows)
private def box25292_5_gram2_run0 : Option (Grid 12) := box25292_5_gram2_run0Rows.map Grid.ofRows
private theorem box25292_5_gram2_run0_eq : (box25292_5_gram1_left.bind (run row25292Orientation.signs 2 0x90629640)) = box25292_5_gram2_run0 := by decide +kernel

private theorem box25292_5_gram2_run : box25292_5_gram1_left.bind (run row25292Orientation.signs 2 0x90629640) = box25292_5_gram2_run0 :=
  box25292_5_gram2_run0_eq

def box25292_5_gram2 : Tree 12 := .close 2 0x90629640
private theorem box25292_5_gram2_checked : box25292_5_gram2.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram1_left = true :=
  Tree.checkToFrom_close_eq box25292_5_gram2_run (by decide +kernel)

private def box25292_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram1_right.bind (run row25292Orientation.signs 32 0x4276619476212180964061946074807370438761826176212180964061946074748380738761826176212180964061946074826176212180964061946074704382617621218096406074748380738761826176216194218096406074704382617621218074838073876182616194914091309340))).map Grid.toRows)
private def box25292_5_gram3_run0 : Option (Grid 12) := box25292_5_gram3_run0Rows.map Grid.ofRows
private theorem box25292_5_gram3_run0_eq : (box25292_5_gram1_right.bind (run row25292Orientation.signs 32 0x4276619476212180964061946074807370438761826176212180964061946074748380738761826176212180964061946074826176212180964061946074704382617621218096406074748380738761826176216194218096406074704382617621218074838073876182616194914091309340)) = box25292_5_gram3_run0 := by decide +kernel

private def box25292_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram3_run0.bind (run row25292Orientation.signs 26 0x42766194762121809640619460748073704387618261762121809640619460747483807387618261762121809640619460748261))).map Grid.toRows)
private def box25292_5_gram3_run32 : Option (Grid 12) := box25292_5_gram3_run32Rows.map Grid.ofRows
private theorem box25292_5_gram3_run32_eq : (box25292_5_gram3_run0.bind (run row25292Orientation.signs 26 0x42766194762121809640619460748073704387618261762121809640619460747483807387618261762121809640619460748261)) = box25292_5_gram3_run32 := by decide +kernel

private theorem box25292_5_gram3_run : box25292_5_gram1_right.bind (run row25292Orientation.signs 58 0x4276619476212180964061946074807370438761826176212180964061946074748380738761826176212180964061946074826176212180964061946074704382617621218096406074748380738761826176216194218096406074704382617621218074838073876182616194914091309340) = box25292_5_gram3_run32 :=
  run_from_eq row25292Orientation.signs 32 26 0x4276619476212180964061946074807370438761826176212180964061946074748380738761826176212180964061946074826176212180964061946074704382617621218096406074748380738761826176216194218096406074704382617621218074838073876182616194914091309340 box25292_5_gram3_run0_eq (box25292_5_gram3_run32_eq)

private def box25292_5_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram3_run32 0 0 2 4 (-95431028145487) false).map Grid.toRows)
private def box25292_5_gram3_left : Option (Grid 12) := box25292_5_gram3_leftRows.map Grid.ofRows
private theorem box25292_5_gram3_left_eq : splitChild? row25292Orientation.signs box25292_5_gram3_run32 0 0 2 4 (-95431028145487) false = box25292_5_gram3_left := by decide +kernel

private def box25292_5_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram3_run32 0 0 2 4 (-95431028145487) true).map Grid.toRows)
private def box25292_5_gram3_right : Option (Grid 12) := box25292_5_gram3_rightRows.map Grid.ofRows
private theorem box25292_5_gram3_right_eq : splitChild? row25292Orientation.signs box25292_5_gram3_run32 0 0 2 4 (-95431028145487) true = box25292_5_gram3_right := by decide +kernel

private def box25292_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram3_left.bind (run row25292Orientation.signs 32 0x329092809340324098309320321042768093807390629642604282618721762192809840964032402140982042766174607474838073327182618721762192802140))).map Grid.toRows)
private def box25292_5_gram4_run0 : Option (Grid 12) := box25292_5_gram4_run0Rows.map Grid.ofRows
private theorem box25292_5_gram4_run0_eq : (box25292_5_gram3_left.bind (run row25292Orientation.signs 32 0x329092809340324098309320321042768093807390629642604282618721762192809840964032402140982042766174607474838073327182618721762192802140)) = box25292_5_gram4_run0 := by decide +kernel

private def box25292_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram4_run0.bind (run row25292Orientation.signs 1 0x3290))).map Grid.toRows)
private def box25292_5_gram4_run32 : Option (Grid 12) := box25292_5_gram4_run32Rows.map Grid.ofRows
private theorem box25292_5_gram4_run32_eq : (box25292_5_gram4_run0.bind (run row25292Orientation.signs 1 0x3290)) = box25292_5_gram4_run32 := by decide +kernel

private theorem box25292_5_gram4_run : box25292_5_gram3_left.bind (run row25292Orientation.signs 33 0x329092809340324098309320321042768093807390629642604282618721762192809840964032402140982042766174607474838073327182618721762192802140) = box25292_5_gram4_run32 :=
  run_from_eq row25292Orientation.signs 32 1 0x329092809340324098309320321042768093807390629642604282618721762192809840964032402140982042766174607474838073327182618721762192802140 box25292_5_gram4_run0_eq (box25292_5_gram4_run32_eq)

def box25292_5_gram4 : Tree 12 := .close 33 0x329092809340324098309320321042768093807390629642604282618721762192809840964032402140982042766174607474838073327182618721762192802140
private theorem box25292_5_gram4_checked : box25292_5_gram4.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram3_left = true :=
  Tree.checkToFrom_close_eq box25292_5_gram4_run (by decide +kernel)

private def box25292_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram3_right.bind (run row25292Orientation.signs 1 0x8240))).map Grid.toRows)
private def box25292_5_gram5_run0 : Option (Grid 12) := box25292_5_gram5_run0Rows.map Grid.ofRows
private theorem box25292_5_gram5_run0_eq : (box25292_5_gram3_right.bind (run row25292Orientation.signs 1 0x8240)) = box25292_5_gram5_run0 := by decide +kernel

private theorem box25292_5_gram5_run : box25292_5_gram3_right.bind (run row25292Orientation.signs 1 0x8240) = box25292_5_gram5_run0 :=
  box25292_5_gram5_run0_eq

def box25292_5_gram5 : Tree 12 := .close 1 0x8240
private theorem box25292_5_gram5_checked : box25292_5_gram5.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram3_right = true :=
  Tree.checkToFrom_close_eq box25292_5_gram5_run (by decide +kernel)

def box25292_5_gram3 : Tree 12 := .split 58 0x4276619476212180964061946074807370438761826176212180964061946074748380738761826176212180964061946074826176212180964061946074704382617621218096406074748380738761826176216194218096406074704382617621218074838073876182616194914091309340 2 4 (-95431028145487) box25292_5_gram4 box25292_5_gram5
private theorem box25292_5_gram3_checked : box25292_5_gram3.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box25292_5_gram3_run box25292_5_gram3_left_eq box25292_5_gram3_right_eq box25292_5_gram4_checked box25292_5_gram5_checked

def box25292_5_gram1 : Tree 12 := .split 15 0x964060749864608276219640213032109281327182619840914021303210 0 9 (-101253902273378) box25292_5_gram2 box25292_5_gram3
private theorem box25292_5_gram1_checked : box25292_5_gram1.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box25292_5_gram1_run box25292_5_gram1_left_eq box25292_5_gram1_right_eq box25292_5_gram2_checked box25292_5_gram3_checked

private def box25292_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram0_right.bind (run row25292Orientation.signs 19 0x6074762121303210327121303210327121303210327121303210327190419140913021303210))).map Grid.toRows)
private def box25292_5_gram6_run0 : Option (Grid 12) := box25292_5_gram6_run0Rows.map Grid.ofRows
private theorem box25292_5_gram6_run0_eq : (box25292_5_gram0_right.bind (run row25292Orientation.signs 19 0x6074762121303210327121303210327121303210327121303210327190419140913021303210)) = box25292_5_gram6_run0 := by decide +kernel

private theorem box25292_5_gram6_run : box25292_5_gram0_right.bind (run row25292Orientation.signs 19 0x6074762121303210327121303210327121303210327121303210327190419140913021303210) = box25292_5_gram6_run0 :=
  box25292_5_gram6_run0_eq

private def box25292_5_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram6_run0 0 0 0 9 (-15982186567525) false).map Grid.toRows)
private def box25292_5_gram6_left : Option (Grid 12) := box25292_5_gram6_leftRows.map Grid.ofRows
private theorem box25292_5_gram6_left_eq : splitChild? row25292Orientation.signs box25292_5_gram6_run0 0 0 0 9 (-15982186567525) false = box25292_5_gram6_left := by decide +kernel

private def box25292_5_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram6_run0 0 0 0 9 (-15982186567525) true).map Grid.toRows)
private def box25292_5_gram6_right : Option (Grid 12) := box25292_5_gram6_rightRows.map Grid.ofRows
private theorem box25292_5_gram6_right_eq : splitChild? row25292Orientation.signs box25292_5_gram6_run0 0 0 0 9 (-15982186567525) true = box25292_5_gram6_right := by decide +kernel

private def box25292_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram6_left.bind (run row25292Orientation.signs 32 0x4276619476212180964060748261762161949640b274607474837043608287618261762121806194748380738761826121809640619460747483807370438761826176212180964061946074748380738761826176212180964061946074748380737043876182617621218096406194607474838073876182617621218096406194607482617621218096405210607474838073876182617621619496409140))).map Grid.toRows)
private def box25292_5_gram7_run0 : Option (Grid 12) := box25292_5_gram7_run0Rows.map Grid.ofRows
private theorem box25292_5_gram7_run0_eq : (box25292_5_gram6_left.bind (run row25292Orientation.signs 32 0x4276619476212180964060748261762161949640b274607474837043608287618261762121806194748380738761826121809640619460747483807370438761826176212180964061946074748380738761826176212180964061946074748380737043876182617621218096406194607474838073876182617621218096406194607482617621218096405210607474838073876182617621619496409140)) = box25292_5_gram7_run0 := by decide +kernel

private def box25292_5_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram7_run0.bind (run row25292Orientation.signs 32 0x4276619476212180964060748261762161949640b2746074748370436082876182617621218061947483807387618261218096406194607474838073704387618261762121809640619460747483807387618261762121809640619460747483))).map Grid.toRows)
private def box25292_5_gram7_run32 : Option (Grid 12) := box25292_5_gram7_run32Rows.map Grid.ofRows
private theorem box25292_5_gram7_run32_eq : (box25292_5_gram7_run0.bind (run row25292Orientation.signs 32 0x4276619476212180964060748261762161949640b2746074748370436082876182617621218061947483807387618261218096406194607474838073704387618261762121809640619460747483807387618261762121809640619460747483)) = box25292_5_gram7_run32 := by decide +kernel

private def box25292_5_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram7_run32.bind (run row25292Orientation.signs 16 0x4276619476212180964060748261762161949640b27460747483704360828761))).map Grid.toRows)
private def box25292_5_gram7_run64 : Option (Grid 12) := box25292_5_gram7_run64Rows.map Grid.ofRows
private theorem box25292_5_gram7_run64_eq : (box25292_5_gram7_run32.bind (run row25292Orientation.signs 16 0x4276619476212180964060748261762161949640b27460747483704360828761)) = box25292_5_gram7_run64 := by decide +kernel

private theorem box25292_5_gram7_run : box25292_5_gram6_left.bind (run row25292Orientation.signs 80 0x4276619476212180964060748261762161949640b274607474837043608287618261762121806194748380738761826121809640619460747483807370438761826176212180964061946074748380738761826176212180964061946074748380737043876182617621218096406194607474838073876182617621218096406194607482617621218096405210607474838073876182617621619496409140) = box25292_5_gram7_run64 :=
  run_from_eq row25292Orientation.signs 32 48 0x4276619476212180964060748261762161949640b274607474837043608287618261762121806194748380738761826121809640619460747483807370438761826176212180964061946074748380738761826176212180964061946074748380737043876182617621218096406194607474838073876182617621218096406194607482617621218096405210607474838073876182617621619496409140 box25292_5_gram7_run0_eq (run_from_eq row25292Orientation.signs 32 16 0x4276619476212180964060748261762161949640b2746074748370436082876182617621218061947483807387618261218096406194607474838073704387618261762121809640619460747483807387618261762121809640619460747483 box25292_5_gram7_run32_eq (box25292_5_gram7_run64_eq))

private def box25292_5_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram7_run64 0 0 2 4 (-95536185604414) false).map Grid.toRows)
private def box25292_5_gram7_left : Option (Grid 12) := box25292_5_gram7_leftRows.map Grid.ofRows
private theorem box25292_5_gram7_left_eq : splitChild? row25292Orientation.signs box25292_5_gram7_run64 0 0 2 4 (-95536185604414) false = box25292_5_gram7_left := by decide +kernel

private def box25292_5_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram7_run64 0 0 2 4 (-95536185604414) true).map Grid.toRows)
private def box25292_5_gram7_right : Option (Grid 12) := box25292_5_gram7_rightRows.map Grid.ofRows
private theorem box25292_5_gram7_right_eq : splitChild? row25292Orientation.signs box25292_5_gram7_run64 0 0 2 4 (-95536185604414) true = box25292_5_gram7_right := by decide +kernel

private def box25292_5_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram7_left.bind (run row25292Orientation.signs 32 0x42766082604282617621324021303210427661747621324021303210427661747621b19092809840324021404276b2746174607474838073b0728261872176212140))).map Grid.toRows)
private def box25292_5_gram8_run0 : Option (Grid 12) := box25292_5_gram8_run0Rows.map Grid.ofRows
private theorem box25292_5_gram8_run0_eq : (box25292_5_gram7_left.bind (run row25292Orientation.signs 32 0x42766082604282617621324021303210427661747621324021303210427661747621b19092809840324021404276b2746174607474838073b0728261872176212140)) = box25292_5_gram8_run0 := by decide +kernel

private def box25292_5_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram8_run0.bind (run row25292Orientation.signs 1 0x4276))).map Grid.toRows)
private def box25292_5_gram8_run32 : Option (Grid 12) := box25292_5_gram8_run32Rows.map Grid.ofRows
private theorem box25292_5_gram8_run32_eq : (box25292_5_gram8_run0.bind (run row25292Orientation.signs 1 0x4276)) = box25292_5_gram8_run32 := by decide +kernel

private theorem box25292_5_gram8_run : box25292_5_gram7_left.bind (run row25292Orientation.signs 33 0x42766082604282617621324021303210427661747621324021303210427661747621b19092809840324021404276b2746174607474838073b0728261872176212140) = box25292_5_gram8_run32 :=
  run_from_eq row25292Orientation.signs 32 1 0x42766082604282617621324021303210427661747621324021303210427661747621b19092809840324021404276b2746174607474838073b0728261872176212140 box25292_5_gram8_run0_eq (box25292_5_gram8_run32_eq)

private def box25292_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram8_run32 0 0 0 9 (-37197267350063) false).map Grid.toRows)
private def box25292_5_gram8_left : Option (Grid 12) := box25292_5_gram8_leftRows.map Grid.ofRows
private theorem box25292_5_gram8_left_eq : splitChild? row25292Orientation.signs box25292_5_gram8_run32 0 0 0 9 (-37197267350063) false = box25292_5_gram8_left := by decide +kernel

private def box25292_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row25292Orientation.signs box25292_5_gram8_run32 0 0 0 9 (-37197267350063) true).map Grid.toRows)
private def box25292_5_gram8_right : Option (Grid 12) := box25292_5_gram8_rightRows.map Grid.ofRows
private theorem box25292_5_gram8_right_eq : splitChild? row25292Orientation.signs box25292_5_gram8_run32 0 0 0 9 (-37197267350063) true = box25292_5_gram8_right := by decide +kernel

private def box25292_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram8_left.bind (run row25292Orientation.signs 25 0xb176b195b532b691b341534176215421329021309320b176b1a5a185b69461945293b6925491329096409340924091409230))).map Grid.toRows)
private def box25292_5_gram9_run0 : Option (Grid 12) := box25292_5_gram9_run0Rows.map Grid.ofRows
private theorem box25292_5_gram9_run0_eq : (box25292_5_gram8_left.bind (run row25292Orientation.signs 25 0xb176b195b532b691b341534176215421329021309320b176b1a5a185b69461945293b6925491329096409340924091409230)) = box25292_5_gram9_run0 := by decide +kernel

private theorem box25292_5_gram9_run : box25292_5_gram8_left.bind (run row25292Orientation.signs 25 0xb176b195b532b691b341534176215421329021309320b176b1a5a185b69461945293b6925491329096409340924091409230) = box25292_5_gram9_run0 :=
  box25292_5_gram9_run0_eq

def box25292_5_gram9 : Tree 12 := .close 25 0xb176b195b532b691b341534176215421329021309320b176b1a5a185b69461945293b6925491329096409340924091409230
private theorem box25292_5_gram9_checked : box25292_5_gram9.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram8_left = true :=
  Tree.checkToFrom_close_eq box25292_5_gram9_run (by decide +kernel)

private def box25292_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram8_right.bind (run row25292Orientation.signs 32 0x95b1b591b540b176b694b1946194b674b07450417621b490549096402130321074b9b49761949764b09350936082b072604282619741964093403240914021303210))).map Grid.toRows)
private def box25292_5_gram10_run0 : Option (Grid 12) := box25292_5_gram10_run0Rows.map Grid.ofRows
private theorem box25292_5_gram10_run0_eq : (box25292_5_gram8_right.bind (run row25292Orientation.signs 32 0x95b1b591b540b176b694b1946194b674b07450417621b490549096402130321074b9b49761949764b09350936082b072604282619741964093403240914021303210)) = box25292_5_gram10_run0 := by decide +kernel

private def box25292_5_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram10_run0.bind (run row25292Orientation.signs 1 0x95b1))).map Grid.toRows)
private def box25292_5_gram10_run32 : Option (Grid 12) := box25292_5_gram10_run32Rows.map Grid.ofRows
private theorem box25292_5_gram10_run32_eq : (box25292_5_gram10_run0.bind (run row25292Orientation.signs 1 0x95b1)) = box25292_5_gram10_run32 := by decide +kernel

private theorem box25292_5_gram10_run : box25292_5_gram8_right.bind (run row25292Orientation.signs 33 0x95b1b591b540b176b694b1946194b674b07450417621b490549096402130321074b9b49761949764b09350936082b072604282619741964093403240914021303210) = box25292_5_gram10_run32 :=
  run_from_eq row25292Orientation.signs 32 1 0x95b1b591b540b176b694b1946194b674b07450417621b490549096402130321074b9b49761949764b09350936082b072604282619741964093403240914021303210 box25292_5_gram10_run0_eq (box25292_5_gram10_run32_eq)

def box25292_5_gram10 : Tree 12 := .close 33 0x95b1b591b540b176b694b1946194b674b07450417621b490549096402130321074b9b49761949764b09350936082b072604282619741964093403240914021303210
private theorem box25292_5_gram10_checked : box25292_5_gram10.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram8_right = true :=
  Tree.checkToFrom_close_eq box25292_5_gram10_run (by decide +kernel)

def box25292_5_gram8 : Tree 12 := .split 33 0x42766082604282617621324021303210427661747621324021303210427661747621b19092809840324021404276b2746174607474838073b0728261872176212140 0 9 (-37197267350063) box25292_5_gram9 box25292_5_gram10
private theorem box25292_5_gram8_checked : box25292_5_gram8.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram7_left = true :=
  Tree.checkToFrom_split_eq box25292_5_gram8_run box25292_5_gram8_left_eq box25292_5_gram8_right_eq box25292_5_gram9_checked box25292_5_gram10_checked

private def box25292_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram7_right.bind (run row25292Orientation.signs 1 0x8240))).map Grid.toRows)
private def box25292_5_gram11_run0 : Option (Grid 12) := box25292_5_gram11_run0Rows.map Grid.ofRows
private theorem box25292_5_gram11_run0_eq : (box25292_5_gram7_right.bind (run row25292Orientation.signs 1 0x8240)) = box25292_5_gram11_run0 := by decide +kernel

private theorem box25292_5_gram11_run : box25292_5_gram7_right.bind (run row25292Orientation.signs 1 0x8240) = box25292_5_gram11_run0 :=
  box25292_5_gram11_run0_eq

def box25292_5_gram11 : Tree 12 := .close 1 0x8240
private theorem box25292_5_gram11_checked : box25292_5_gram11.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram7_right = true :=
  Tree.checkToFrom_close_eq box25292_5_gram11_run (by decide +kernel)

def box25292_5_gram7 : Tree 12 := .split 80 0x4276619476212180964060748261762161949640b274607474837043608287618261762121806194748380738761826121809640619460747483807370438761826176212180964061946074748380738761826176212180964061946074748380737043876182617621218096406194607474838073876182617621218096406194607482617621218096405210607474838073876182617621619496409140 2 4 (-95536185604414) box25292_5_gram8 box25292_5_gram11
private theorem box25292_5_gram7_checked : box25292_5_gram7.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram6_left = true :=
  Tree.checkToFrom_split_eq box25292_5_gram7_run box25292_5_gram7_left_eq box25292_5_gram7_right_eq box25292_5_gram8_checked box25292_5_gram11_checked

private def box25292_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box25292_5_gram6_right.bind (run row25292Orientation.signs 30 0x91a5a174a471a761a451a980a480a486a195a681a081a951a980a195a081a980a185a0818510a1858543a05150418510549350935491984093409140))).map Grid.toRows)
private def box25292_5_gram12_run0 : Option (Grid 12) := box25292_5_gram12_run0Rows.map Grid.ofRows
private theorem box25292_5_gram12_run0_eq : (box25292_5_gram6_right.bind (run row25292Orientation.signs 30 0x91a5a174a471a761a451a980a480a486a195a681a081a951a980a195a081a980a185a0818510a1858543a05150418510549350935491984093409140)) = box25292_5_gram12_run0 := by decide +kernel

private theorem box25292_5_gram12_run : box25292_5_gram6_right.bind (run row25292Orientation.signs 30 0x91a5a174a471a761a451a980a480a486a195a681a081a951a980a195a081a980a185a0818510a1858543a05150418510549350935491984093409140) = box25292_5_gram12_run0 :=
  box25292_5_gram12_run0_eq

def box25292_5_gram12 : Tree 12 := .close 30 0x91a5a174a471a761a451a980a480a486a195a681a081a951a980a195a081a980a185a0818510a1858543a05150418510549350935491984093409140
private theorem box25292_5_gram12_checked : box25292_5_gram12.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram6_right = true :=
  Tree.checkToFrom_close_eq box25292_5_gram12_run (by decide +kernel)

def box25292_5_gram6 : Tree 12 := .split 19 0x6074762121303210327121303210327121303210327121303210327190419140913021303210 0 9 (-15982186567525) box25292_5_gram7 box25292_5_gram12
private theorem box25292_5_gram6_checked : box25292_5_gram6.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box25292_5_gram6_run box25292_5_gram6_left_eq box25292_5_gram6_right_eq box25292_5_gram7_checked box25292_5_gram12_checked

def box25292_5_gram0 : Tree 12 := .split 16 0x3271924021303210327142802130748380739853904382713271876121303210 0 9 (-58412348132601) box25292_5_gram1 box25292_5_gram6
private theorem box25292_5_gram0_checked : box25292_5_gram0.checkToFrom row25292Orientation.signs (fun _ => false) box25292_5_start = true :=
  Tree.checkToFrom_split_eq box25292_5_gram0_run box25292_5_gram0_left_eq box25292_5_gram0_right_eq box25292_5_gram1_checked box25292_5_gram6_checked

def box25292_5 : CoherenceTree 12 := .box box25292_5_gram0

theorem box25292_5_checked : box25292_5.withAngles row25292Pattern row25292Orientation.signs row25292Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row25292Pattern) (s := row25292Orientation.signs) (cuts := row25292Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box25292_5_gram0)
    box25292_5_start_eq box25292_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
