module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part23.Row11133Box13.Bounds

/-! # Gram checks for row 11133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11133_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631))).map Grid.toRows)
private def box11133_13_gram48_run0 : Option (Grid 12) := box11133_13_gram48_run0Rows.map Grid.ofRows
private theorem box11133_13_gram48_run0_eq : (box11133_13_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631)) = box11133_13_gram48_run0 := by decide +kernel

private theorem box11133_13_gram48_run : box11133_13_gram0_right.bind (run row11133Orientation.signs 3 0x8496a3428631) = box11133_13_gram48_run0 :=
  box11133_13_gram48_run0_eq

private def box11133_13_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram48_run0 0 0 3 4 (73732200647279) false).map Grid.toRows)
private def box11133_13_gram48_left : Option (Grid 12) := box11133_13_gram48_leftRows.map Grid.ofRows
private theorem box11133_13_gram48_left_eq : splitChild? row11133Orientation.signs box11133_13_gram48_run0 0 0 3 4 (73732200647279) false = box11133_13_gram48_left := by decide +kernel

private def box11133_13_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram48_run0 0 0 3 4 (73732200647279) true).map Grid.toRows)
private def box11133_13_gram48_right : Option (Grid 12) := box11133_13_gram48_rightRows.map Grid.ofRows
private theorem box11133_13_gram48_right_eq : splitChild? row11133Orientation.signs box11133_13_gram48_run0 0 0 3 4 (73732200647279) true = box11133_13_gram48_right := by decide +kernel

private def box11133_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram48_left.bind (run row11133Orientation.signs 8 0x32102130321090832130639493643264))).map Grid.toRows)
private def box11133_13_gram49_run0 : Option (Grid 12) := box11133_13_gram49_run0Rows.map Grid.ofRows
private theorem box11133_13_gram49_run0_eq : (box11133_13_gram48_left.bind (run row11133Orientation.signs 8 0x32102130321090832130639493643264)) = box11133_13_gram49_run0 := by decide +kernel

private theorem box11133_13_gram49_run : box11133_13_gram48_left.bind (run row11133Orientation.signs 8 0x32102130321090832130639493643264) = box11133_13_gram49_run0 :=
  box11133_13_gram49_run0_eq

private def box11133_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram49_run0 0 0 3 6 (137439122353125) false).map Grid.toRows)
private def box11133_13_gram49_left : Option (Grid 12) := box11133_13_gram49_leftRows.map Grid.ofRows
private theorem box11133_13_gram49_left_eq : splitChild? row11133Orientation.signs box11133_13_gram49_run0 0 0 3 6 (137439122353125) false = box11133_13_gram49_left := by decide +kernel

private def box11133_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram49_run0 0 0 3 6 (137439122353125) true).map Grid.toRows)
private def box11133_13_gram49_right : Option (Grid 12) := box11133_13_gram49_rightRows.map Grid.ofRows
private theorem box11133_13_gram49_right_eq : splitChild? row11133Orientation.signs box11133_13_gram49_run0 0 0 3 6 (137439122353125) true = box11133_13_gram49_right := by decide +kernel

private theorem box11133_13_gram50_run : box11133_13_gram49_left.bind (run row11133Orientation.signs 0 0x0) = box11133_13_gram49_left :=
  run_from_zero row11133Orientation.signs 0 box11133_13_gram49_left

private def box11133_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram49_left 0 0 3 4 (50707246374803) false).map Grid.toRows)
private def box11133_13_gram50_left : Option (Grid 12) := box11133_13_gram50_leftRows.map Grid.ofRows
private theorem box11133_13_gram50_left_eq : splitChild? row11133Orientation.signs box11133_13_gram49_left 0 0 3 4 (50707246374803) false = box11133_13_gram50_left := by decide +kernel

private def box11133_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram49_left 0 0 3 4 (50707246374803) true).map Grid.toRows)
private def box11133_13_gram50_right : Option (Grid 12) := box11133_13_gram50_rightRows.map Grid.ofRows
private theorem box11133_13_gram50_right_eq : splitChild? row11133Orientation.signs box11133_13_gram49_left 0 0 3 4 (50707246374803) true = box11133_13_gram50_right := by decide +kernel

private def box11133_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram50_left.bind (run row11133Orientation.signs 6 0x956232109243213032644031))).map Grid.toRows)
private def box11133_13_gram51_run0 : Option (Grid 12) := box11133_13_gram51_run0Rows.map Grid.ofRows
private theorem box11133_13_gram51_run0_eq : (box11133_13_gram50_left.bind (run row11133Orientation.signs 6 0x956232109243213032644031)) = box11133_13_gram51_run0 := by decide +kernel

private theorem box11133_13_gram51_run : box11133_13_gram50_left.bind (run row11133Orientation.signs 6 0x956232109243213032644031) = box11133_13_gram51_run0 :=
  box11133_13_gram51_run0_eq

private def box11133_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram51_run0 0 0 3 6 (124939311285451) false).map Grid.toRows)
private def box11133_13_gram51_left : Option (Grid 12) := box11133_13_gram51_leftRows.map Grid.ofRows
private theorem box11133_13_gram51_left_eq : splitChild? row11133Orientation.signs box11133_13_gram51_run0 0 0 3 6 (124939311285451) false = box11133_13_gram51_left := by decide +kernel

private def box11133_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram51_run0 0 0 3 6 (124939311285451) true).map Grid.toRows)
private def box11133_13_gram51_right : Option (Grid 12) := box11133_13_gram51_rightRows.map Grid.ofRows
private theorem box11133_13_gram51_right_eq : splitChild? row11133Orientation.signs box11133_13_gram51_run0 0 0 3 6 (124939311285451) true = box11133_13_gram51_right := by decide +kernel

private def box11133_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram51_left.bind (run row11133Orientation.signs 2 0x74327263))).map Grid.toRows)
private def box11133_13_gram52_run0 : Option (Grid 12) := box11133_13_gram52_run0Rows.map Grid.ofRows
private theorem box11133_13_gram52_run0_eq : (box11133_13_gram51_left.bind (run row11133Orientation.signs 2 0x74327263)) = box11133_13_gram52_run0 := by decide +kernel

private theorem box11133_13_gram52_run : box11133_13_gram51_left.bind (run row11133Orientation.signs 2 0x74327263) = box11133_13_gram52_run0 :=
  box11133_13_gram52_run0_eq

private def box11133_13_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram52_run0 0 0 3 4 (39194769238565) false).map Grid.toRows)
private def box11133_13_gram52_left : Option (Grid 12) := box11133_13_gram52_leftRows.map Grid.ofRows
private theorem box11133_13_gram52_left_eq : splitChild? row11133Orientation.signs box11133_13_gram52_run0 0 0 3 4 (39194769238565) false = box11133_13_gram52_left := by decide +kernel

private def box11133_13_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram52_run0 0 0 3 4 (39194769238565) true).map Grid.toRows)
private def box11133_13_gram52_right : Option (Grid 12) := box11133_13_gram52_rightRows.map Grid.ofRows
private theorem box11133_13_gram52_right_eq : splitChild? row11133Orientation.signs box11133_13_gram52_run0 0 0 3 4 (39194769238565) true = box11133_13_gram52_right := by decide +kernel

private def box11133_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram52_left.bind (run row11133Orientation.signs 15 0x3210a39721303210a964a64321303210a397213097649364326474634031))).map Grid.toRows)
private def box11133_13_gram53_run0 : Option (Grid 12) := box11133_13_gram53_run0Rows.map Grid.ofRows
private theorem box11133_13_gram53_run0_eq : (box11133_13_gram52_left.bind (run row11133Orientation.signs 15 0x3210a39721303210a964a64321303210a397213097649364326474634031)) = box11133_13_gram53_run0 := by decide +kernel

private theorem box11133_13_gram53_run : box11133_13_gram52_left.bind (run row11133Orientation.signs 15 0x3210a39721303210a964a64321303210a397213097649364326474634031) = box11133_13_gram53_run0 :=
  box11133_13_gram53_run0_eq

private def box11133_13_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram53_run0 0 0 3 6 (118689405751614) false).map Grid.toRows)
private def box11133_13_gram53_left : Option (Grid 12) := box11133_13_gram53_leftRows.map Grid.ofRows
private theorem box11133_13_gram53_left_eq : splitChild? row11133Orientation.signs box11133_13_gram53_run0 0 0 3 6 (118689405751614) false = box11133_13_gram53_left := by decide +kernel

private def box11133_13_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11133Orientation.signs box11133_13_gram53_run0 0 0 3 6 (118689405751614) true).map Grid.toRows)
private def box11133_13_gram53_right : Option (Grid 12) := box11133_13_gram53_rightRows.map Grid.ofRows
private theorem box11133_13_gram53_right_eq : splitChild? row11133Orientation.signs box11133_13_gram53_run0 0 0 3 6 (118689405751614) true = box11133_13_gram53_right := by decide +kernel

private def box11133_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram53_left.bind (run row11133Orientation.signs 32 0xb1a2a142b13242302130321032bab398b9a7a397a2b5b2a5a9649764a643b243b7a274a2b742a342b1422170321072bab398a397a2b5b2a5b943b243b7422170b398a2b572634263b943b243b3423210b398b9a7b2a5a964a263a643b7422170a397b2a5a964976493647463a263726342637063a6436043))).map Grid.toRows)
private def box11133_13_gram54_run0 : Option (Grid 12) := box11133_13_gram54_run0Rows.map Grid.ofRows
private theorem box11133_13_gram54_run0_eq : (box11133_13_gram53_left.bind (run row11133Orientation.signs 32 0xb1a2a142b13242302130321032bab398b9a7a397a2b5b2a5a9649764a643b243b7a274a2b742a342b1422170321072bab398a397a2b5b2a5b943b243b7422170b398a2b572634263b943b243b3423210b398b9a7b2a5a964a263a643b7422170a397b2a5a964976493647463a263726342637063a6436043)) = box11133_13_gram54_run0 := by decide +kernel

private def box11133_13_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram54_run0.bind (run row11133Orientation.signs 28 0xb1a2a142b13242302130321032bab398b9a7a397a2b5b2a5a9649764a643b243b7a274a2b742a342b1422170321072bab398a397a2b5b2a5))).map Grid.toRows)
private def box11133_13_gram54_run32 : Option (Grid 12) := box11133_13_gram54_run32Rows.map Grid.ofRows
private theorem box11133_13_gram54_run32_eq : (box11133_13_gram54_run0.bind (run row11133Orientation.signs 28 0xb1a2a142b13242302130321032bab398b9a7a397a2b5b2a5a9649764a643b243b7a274a2b742a342b1422170321072bab398a397a2b5b2a5)) = box11133_13_gram54_run32 := by decide +kernel

private theorem box11133_13_gram54_run : box11133_13_gram53_left.bind (run row11133Orientation.signs 60 0xb1a2a142b13242302130321032bab398b9a7a397a2b5b2a5a9649764a643b243b7a274a2b742a342b1422170321072bab398a397a2b5b2a5b943b243b7422170b398a2b572634263b943b243b3423210b398b9a7b2a5a964a263a643b7422170a397b2a5a964976493647463a263726342637063a6436043) = box11133_13_gram54_run32 :=
  run_from_eq row11133Orientation.signs 32 28 0xb1a2a142b13242302130321032bab398b9a7a397a2b5b2a5a9649764a643b243b7a274a2b742a342b1422170321072bab398a397a2b5b2a5b943b243b7422170b398a2b572634263b943b243b3423210b398b9a7b2a5a964a263a643b7422170a397b2a5a964976493647463a263726342637063a6436043 box11133_13_gram54_run0_eq (box11133_13_gram54_run32_eq)

def box11133_13_gram54 : Tree 12 := .close 60 0xb1a2a142b13242302130321032bab398b9a7a397a2b5b2a5a9649764a643b243b7a274a2b742a342b1422170321072bab398a397a2b5b2a5b943b243b7422170b398a2b572634263b943b243b3423210b398b9a7b2a5a964a263a643b7422170a397b2a5a964976493647463a263726342637063a6436043
private theorem box11133_13_gram54_checked : box11133_13_gram54.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram53_left = true :=
  Tree.checkToFrom_close_eq box11133_13_gram54_run (by decide +kernel)

private def box11133_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram53_right.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a397b2a5a9649764a643b7a274a2a342a2b5b2a57263b2433210b398b9a7a2b5b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a59764936432647463a26372634263a643))).map Grid.toRows)
private def box11133_13_gram55_run0 : Option (Grid 12) := box11133_13_gram55_run0Rows.map Grid.ofRows
private theorem box11133_13_gram55_run0_eq : (box11133_13_gram53_right.bind (run row11133Orientation.signs 32 0x312032bab398b9a7a397b2a5a9649764a643b7a274a2a342a2b5b2a57263b2433210b398b9a7a2b5b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a59764936432647463a26372634263a643)) = box11133_13_gram55_run0 := by decide +kernel

private def box11133_13_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram55_run0.bind (run row11133Orientation.signs 11 0x312032bab398b9a7a397b2a5a9649764a643b7a274a2))).map Grid.toRows)
private def box11133_13_gram55_run32 : Option (Grid 12) := box11133_13_gram55_run32Rows.map Grid.ofRows
private theorem box11133_13_gram55_run32_eq : (box11133_13_gram55_run0.bind (run row11133Orientation.signs 11 0x312032bab398b9a7a397b2a5a9649764a643b7a274a2)) = box11133_13_gram55_run32 := by decide +kernel

private theorem box11133_13_gram55_run : box11133_13_gram53_right.bind (run row11133Orientation.signs 43 0x312032bab398b9a7a397b2a5a9649764a643b7a274a2a342a2b5b2a57263b2433210b398b9a7a2b5b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a59764936432647463a26372634263a643) = box11133_13_gram55_run32 :=
  run_from_eq row11133Orientation.signs 32 11 0x312032bab398b9a7a397b2a5a9649764a643b7a274a2a342a2b5b2a57263b2433210b398b9a7a2b5b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a59764936432647463a26372634263a643 box11133_13_gram55_run0_eq (box11133_13_gram55_run32_eq)

def box11133_13_gram55 : Tree 12 := .close 43 0x312032bab398b9a7a397b2a5a9649764a643b7a274a2a342a2b5b2a57263b2433210b398b9a7a2b5b243b74221303210b398b9a7b2a5a964a2637263a643b7422130a397b2a59764936432647463a26372634263a643
private theorem box11133_13_gram55_checked : box11133_13_gram55.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram53_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram55_run (by decide +kernel)

def box11133_13_gram53 : Tree 12 := .split 15 0x3210a39721303210a964a64321303210a397213097649364326474634031 3 6 (118689405751614) box11133_13_gram54 box11133_13_gram55
private theorem box11133_13_gram53_checked : box11133_13_gram53.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram52_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram53_run box11133_13_gram53_left_eq box11133_13_gram53_right_eq box11133_13_gram54_checked box11133_13_gram55_checked

private def box11133_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram52_right.bind (run row11133Orientation.signs 23 0x327572637253536263426532324042305320432065a753a7a397509797649364326474637063a643904360434031))).map Grid.toRows)
private def box11133_13_gram56_run0 : Option (Grid 12) := box11133_13_gram56_run0Rows.map Grid.ofRows
private theorem box11133_13_gram56_run0_eq : (box11133_13_gram52_right.bind (run row11133Orientation.signs 23 0x327572637253536263426532324042305320432065a753a7a397509797649364326474637063a643904360434031)) = box11133_13_gram56_run0 := by decide +kernel

private theorem box11133_13_gram56_run : box11133_13_gram52_right.bind (run row11133Orientation.signs 23 0x327572637253536263426532324042305320432065a753a7a397509797649364326474637063a643904360434031) = box11133_13_gram56_run0 :=
  box11133_13_gram56_run0_eq

def box11133_13_gram56 : Tree 12 := .close 23 0x327572637253536263426532324042305320432065a753a7a397509797649364326474637063a643904360434031
private theorem box11133_13_gram56_checked : box11133_13_gram56.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram52_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram56_run (by decide +kernel)

def box11133_13_gram52 : Tree 12 := .split 2 0x74327263 3 4 (39194769238565) box11133_13_gram53 box11133_13_gram56
private theorem box11133_13_gram52_checked : box11133_13_gram52.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram51_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram52_run box11133_13_gram52_left_eq box11133_13_gram52_right_eq box11133_13_gram53_checked box11133_13_gram56_checked

private def box11133_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram51_right.bind (run row11133Orientation.signs 32 0x6052653265736073507270525376726370636052653253203210537650727052653253615021213053203210509772637063654351729062514271326032213053203210726342632130321090435042213093643264))).map Grid.toRows)
private def box11133_13_gram57_run0 : Option (Grid 12) := box11133_13_gram57_run0Rows.map Grid.ofRows
private theorem box11133_13_gram57_run0_eq : (box11133_13_gram51_right.bind (run row11133Orientation.signs 32 0x6052653265736073507270525376726370636052653253203210537650727052653253615021213053203210509772637063654351729062514271326032213053203210726342632130321090435042213093643264)) = box11133_13_gram57_run0 := by decide +kernel

private def box11133_13_gram57_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram57_run0.bind (run row11133Orientation.signs 11 0x60526532657360735072705253767263706360526532))).map Grid.toRows)
private def box11133_13_gram57_run32 : Option (Grid 12) := box11133_13_gram57_run32Rows.map Grid.ofRows
private theorem box11133_13_gram57_run32_eq : (box11133_13_gram57_run0.bind (run row11133Orientation.signs 11 0x60526532657360735072705253767263706360526532)) = box11133_13_gram57_run32 := by decide +kernel

private theorem box11133_13_gram57_run : box11133_13_gram51_right.bind (run row11133Orientation.signs 43 0x6052653265736073507270525376726370636052653253203210537650727052653253615021213053203210509772637063654351729062514271326032213053203210726342632130321090435042213093643264) = box11133_13_gram57_run32 :=
  run_from_eq row11133Orientation.signs 32 11 0x6052653265736073507270525376726370636052653253203210537650727052653253615021213053203210509772637063654351729062514271326032213053203210726342632130321090435042213093643264 box11133_13_gram57_run0_eq (box11133_13_gram57_run32_eq)

def box11133_13_gram57 : Tree 12 := .close 43 0x6052653265736073507270525376726370636052653253203210537650727052653253615021213053203210509772637063654351729062514271326032213053203210726342632130321090435042213093643264
private theorem box11133_13_gram57_checked : box11133_13_gram57.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram57_run (by decide +kernel)

def box11133_13_gram51 : Tree 12 := .split 6 0x956232109243213032644031 3 6 (124939311285451) box11133_13_gram52 box11133_13_gram57
private theorem box11133_13_gram51_checked : box11133_13_gram51.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram51_run box11133_13_gram51_left_eq box11133_13_gram51_right_eq box11133_13_gram52_checked box11133_13_gram57_checked

private def box11133_13_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram50_right.bind (run row11133Orientation.signs 3 0x432032644031))).map Grid.toRows)
private def box11133_13_gram58_run0 : Option (Grid 12) := box11133_13_gram58_run0Rows.map Grid.ofRows
private theorem box11133_13_gram58_run0_eq : (box11133_13_gram50_right.bind (run row11133Orientation.signs 3 0x432032644031)) = box11133_13_gram58_run0 := by decide +kernel

private theorem box11133_13_gram58_run : box11133_13_gram50_right.bind (run row11133Orientation.signs 3 0x432032644031) = box11133_13_gram58_run0 :=
  box11133_13_gram58_run0_eq

def box11133_13_gram58 : Tree 12 := .close 3 0x432032644031
private theorem box11133_13_gram58_checked : box11133_13_gram58.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram50_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram58_run (by decide +kernel)

def box11133_13_gram50 : Tree 12 := .split 0 0x0 3 4 (50707246374803) box11133_13_gram51 box11133_13_gram58
private theorem box11133_13_gram50_checked : box11133_13_gram50.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram50_run box11133_13_gram50_left_eq box11133_13_gram50_right_eq box11133_13_gram51_checked box11133_13_gram58_checked

private def box11133_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram49_right.bind (run row11133Orientation.signs 32 0x75327261532032105376507661943264726370634362916265326132603221305320321053a7a39750976394936432647063904395629062506260329241403143212130321065a793643264608391632163a643))).map Grid.toRows)
private def box11133_13_gram59_run0 : Option (Grid 12) := box11133_13_gram59_run0Rows.map Grid.ofRows
private theorem box11133_13_gram59_run0_eq : (box11133_13_gram49_right.bind (run row11133Orientation.signs 32 0x75327261532032105376507661943264726370634362916265326132603221305320321053a7a39750976394936432647063904395629062506260329241403143212130321065a793643264608391632163a643)) = box11133_13_gram59_run0 := by decide +kernel

private def box11133_13_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram59_run0.bind (run row11133Orientation.signs 10 0x7532726153203210537650766194326472637063))).map Grid.toRows)
private def box11133_13_gram59_run32 : Option (Grid 12) := box11133_13_gram59_run32Rows.map Grid.ofRows
private theorem box11133_13_gram59_run32_eq : (box11133_13_gram59_run0.bind (run row11133Orientation.signs 10 0x7532726153203210537650766194326472637063)) = box11133_13_gram59_run32 := by decide +kernel

private theorem box11133_13_gram59_run : box11133_13_gram49_right.bind (run row11133Orientation.signs 42 0x75327261532032105376507661943264726370634362916265326132603221305320321053a7a39750976394936432647063904395629062506260329241403143212130321065a793643264608391632163a643) = box11133_13_gram59_run32 :=
  run_from_eq row11133Orientation.signs 32 10 0x75327261532032105376507661943264726370634362916265326132603221305320321053a7a39750976394936432647063904395629062506260329241403143212130321065a793643264608391632163a643 box11133_13_gram59_run0_eq (box11133_13_gram59_run32_eq)

def box11133_13_gram59 : Tree 12 := .close 42 0x75327261532032105376507661943264726370634362916265326132603221305320321053a7a39750976394936432647063904395629062506260329241403143212130321065a793643264608391632163a643
private theorem box11133_13_gram59_checked : box11133_13_gram59.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram59_run (by decide +kernel)

def box11133_13_gram49 : Tree 12 := .split 8 0x32102130321090832130639493643264 3 6 (137439122353125) box11133_13_gram50 box11133_13_gram59
private theorem box11133_13_gram49_checked : box11133_13_gram49.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram48_left = true :=
  Tree.checkToFrom_split_eq box11133_13_gram49_run box11133_13_gram49_left_eq box11133_13_gram49_right_eq box11133_13_gram50_checked box11133_13_gram59_checked

private def box11133_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11133_13_gram48_right.bind (run row11133Orientation.signs 4 0x6498849686948463))).map Grid.toRows)
private def box11133_13_gram60_run0 : Option (Grid 12) := box11133_13_gram60_run0Rows.map Grid.ofRows
private theorem box11133_13_gram60_run0_eq : (box11133_13_gram48_right.bind (run row11133Orientation.signs 4 0x6498849686948463)) = box11133_13_gram60_run0 := by decide +kernel

private theorem box11133_13_gram60_run : box11133_13_gram48_right.bind (run row11133Orientation.signs 4 0x6498849686948463) = box11133_13_gram60_run0 :=
  box11133_13_gram60_run0_eq

def box11133_13_gram60 : Tree 12 := .close 4 0x6498849686948463
private theorem box11133_13_gram60_checked : box11133_13_gram60.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram48_right = true :=
  Tree.checkToFrom_close_eq box11133_13_gram60_run (by decide +kernel)

def box11133_13_gram48 : Tree 12 := .split 3 0x8496a3428631 3 4 (73732200647279) box11133_13_gram49 box11133_13_gram60
theorem box11133_13_gram48_checked : box11133_13_gram48.checkToFrom row11133Orientation.signs (fun _ => false) box11133_13_gram0_right = true :=
  Tree.checkToFrom_split_eq box11133_13_gram48_run box11133_13_gram48_left_eq box11133_13_gram48_right_eq box11133_13_gram49_checked box11133_13_gram60_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
