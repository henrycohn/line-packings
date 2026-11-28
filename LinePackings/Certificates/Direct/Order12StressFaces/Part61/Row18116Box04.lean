module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part61.Row18116Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 18116 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box18116_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row18116Pattern row18116Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box18116_4_start : Option (Grid 12) := box18116_4_startRows.map Grid.ofRows
private theorem box18116_4_start_eq : (some (angleStart row18116Pattern row18116Cuts (205265626766245, 205635062673177))) = box18116_4_start := by decide +kernel

private def box18116_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_start.bind (run row18116Orientation.signs 24 0x21303210215332102153213032102153423121303210215354a142302130321021539043837132518041723021303210))).map Grid.toRows)
private def box18116_4_gram0_run0 : Option (Grid 12) := box18116_4_gram0_run0Rows.map Grid.ofRows
private theorem box18116_4_gram0_run0_eq : (box18116_4_start.bind (run row18116Orientation.signs 24 0x21303210215332102153213032102153423121303210215354a142302130321021539043837132518041723021303210)) = box18116_4_gram0_run0 := by decide +kernel

private theorem box18116_4_gram0_run : box18116_4_start.bind (run row18116Orientation.signs 24 0x21303210215332102153213032102153423121303210215354a142302130321021539043837132518041723021303210) = box18116_4_gram0_run0 :=
  box18116_4_gram0_run0_eq

private def box18116_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_4_gram0_run0 0 0 4 6 (-118672753043192) false).map Grid.toRows)
private def box18116_4_gram0_left : Option (Grid 12) := box18116_4_gram0_leftRows.map Grid.ofRows
private theorem box18116_4_gram0_left_eq : splitChild? row18116Orientation.signs box18116_4_gram0_run0 0 0 4 6 (-118672753043192) false = box18116_4_gram0_left := by decide +kernel

private def box18116_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_4_gram0_run0 0 0 4 6 (-118672753043192) true).map Grid.toRows)
private def box18116_4_gram0_right : Option (Grid 12) := box18116_4_gram0_rightRows.map Grid.ofRows
private theorem box18116_4_gram0_right_eq : splitChild? row18116Orientation.signs box18116_4_gram0_run0 0 0 4 6 (-118672753043192) true = box18116_4_gram0_right := by decide +kernel

private def box18116_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram0_left.bind (run row18116Orientation.signs 20 0x60525021213054104210321021535021213032102153213032102153213032106384215321303210))).map Grid.toRows)
private def box18116_4_gram1_run0 : Option (Grid 12) := box18116_4_gram1_run0Rows.map Grid.ofRows
private theorem box18116_4_gram1_run0_eq : (box18116_4_gram0_left.bind (run row18116Orientation.signs 20 0x60525021213054104210321021535021213032102153213032102153213032106384215321303210)) = box18116_4_gram1_run0 := by decide +kernel

private theorem box18116_4_gram1_run : box18116_4_gram0_left.bind (run row18116Orientation.signs 20 0x60525021213054104210321021535021213032102153213032102153213032106384215321303210) = box18116_4_gram1_run0 :=
  box18116_4_gram1_run0_eq

private def box18116_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_4_gram1_run0 0 0 0 6 (99584175181228) false).map Grid.toRows)
private def box18116_4_gram1_left : Option (Grid 12) := box18116_4_gram1_leftRows.map Grid.ofRows
private theorem box18116_4_gram1_left_eq : splitChild? row18116Orientation.signs box18116_4_gram1_run0 0 0 0 6 (99584175181228) false = box18116_4_gram1_left := by decide +kernel

private def box18116_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_4_gram1_run0 0 0 0 6 (99584175181228) true).map Grid.toRows)
private def box18116_4_gram1_right : Option (Grid 12) := box18116_4_gram1_rightRows.map Grid.ofRows
private theorem box18116_4_gram1_right_eq : splitChild? row18116Orientation.signs box18116_4_gram1_run0 0 0 0 6 (99584175181228) true = box18116_4_gram1_right := by decide +kernel

private def box18116_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram1_left.bind (run row18116Orientation.signs 1 0x6390))).map Grid.toRows)
private def box18116_4_gram2_run0 : Option (Grid 12) := box18116_4_gram2_run0Rows.map Grid.ofRows
private theorem box18116_4_gram2_run0_eq : (box18116_4_gram1_left.bind (run row18116Orientation.signs 1 0x6390)) = box18116_4_gram2_run0 := by decide +kernel

private theorem box18116_4_gram2_run : box18116_4_gram1_left.bind (run row18116Orientation.signs 1 0x6390) = box18116_4_gram2_run0 :=
  box18116_4_gram2_run0_eq

private def box18116_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_4_gram2_run0 0 0 4 6 (-162153907858185) false).map Grid.toRows)
private def box18116_4_gram2_left : Option (Grid 12) := box18116_4_gram2_leftRows.map Grid.ofRows
private theorem box18116_4_gram2_left_eq : splitChild? row18116Orientation.signs box18116_4_gram2_run0 0 0 4 6 (-162153907858185) false = box18116_4_gram2_left := by decide +kernel

private def box18116_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_4_gram2_run0 0 0 4 6 (-162153907858185) true).map Grid.toRows)
private def box18116_4_gram2_right : Option (Grid 12) := box18116_4_gram2_rightRows.map Grid.ofRows
private theorem box18116_4_gram2_right_eq : splitChild? row18116Orientation.signs box18116_4_gram2_run0 0 0 4 6 (-162153907858185) true = box18116_4_gram2_right := by decide +kernel

private def box18116_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram2_left.bind (run row18116Orientation.signs 11 0x80648062823164808340809660949084986490648064))).map Grid.toRows)
private def box18116_4_gram3_run0 : Option (Grid 12) := box18116_4_gram3_run0Rows.map Grid.ofRows
private theorem box18116_4_gram3_run0_eq : (box18116_4_gram2_left.bind (run row18116Orientation.signs 11 0x80648062823164808340809660949084986490648064)) = box18116_4_gram3_run0 := by decide +kernel

private theorem box18116_4_gram3_run : box18116_4_gram2_left.bind (run row18116Orientation.signs 11 0x80648062823164808340809660949084986490648064) = box18116_4_gram3_run0 :=
  box18116_4_gram3_run0_eq

def box18116_4_gram3 : Tree 12 := .close 11 0x80648062823164808340809660949084986490648064
private theorem box18116_4_gram3_checked : box18116_4_gram3.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_gram2_left = true :=
  Tree.checkToFrom_close_eq box18116_4_gram3_run (by decide +kernel)

private def box18116_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram2_right.bind (run row18116Orientation.signs 10 0x4086807660848064706460438062635260526540))).map Grid.toRows)
private def box18116_4_gram4_run0 : Option (Grid 12) := box18116_4_gram4_run0Rows.map Grid.ofRows
private theorem box18116_4_gram4_run0_eq : (box18116_4_gram2_right.bind (run row18116Orientation.signs 10 0x4086807660848064706460438062635260526540)) = box18116_4_gram4_run0 := by decide +kernel

private theorem box18116_4_gram4_run : box18116_4_gram2_right.bind (run row18116Orientation.signs 10 0x4086807660848064706460438062635260526540) = box18116_4_gram4_run0 :=
  box18116_4_gram4_run0_eq

def box18116_4_gram4 : Tree 12 := .close 10 0x4086807660848064706460438062635260526540
private theorem box18116_4_gram4_checked : box18116_4_gram4.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box18116_4_gram4_run (by decide +kernel)

def box18116_4_gram2 : Tree 12 := .split 1 0x6390 4 6 (-162153907858185) box18116_4_gram3 box18116_4_gram4
private theorem box18116_4_gram2_checked : box18116_4_gram2.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box18116_4_gram2_run box18116_4_gram2_left_eq box18116_4_gram2_right_eq box18116_4_gram3_checked box18116_4_gram4_checked

private def box18116_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram1_right.bind (run row18116Orientation.signs 6 0x541050626152653263406320))).map Grid.toRows)
private def box18116_4_gram5_run0 : Option (Grid 12) := box18116_4_gram5_run0Rows.map Grid.ofRows
private theorem box18116_4_gram5_run0_eq : (box18116_4_gram1_right.bind (run row18116Orientation.signs 6 0x541050626152653263406320)) = box18116_4_gram5_run0 := by decide +kernel

private theorem box18116_4_gram5_run : box18116_4_gram1_right.bind (run row18116Orientation.signs 6 0x541050626152653263406320) = box18116_4_gram5_run0 :=
  box18116_4_gram5_run0_eq

private def box18116_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_4_gram5_run0 0 0 4 6 (-162153907858185) false).map Grid.toRows)
private def box18116_4_gram5_left : Option (Grid 12) := box18116_4_gram5_leftRows.map Grid.ofRows
private theorem box18116_4_gram5_left_eq : splitChild? row18116Orientation.signs box18116_4_gram5_run0 0 0 4 6 (-162153907858185) false = box18116_4_gram5_left := by decide +kernel

private def box18116_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row18116Orientation.signs box18116_4_gram5_run0 0 0 4 6 (-162153907858185) true).map Grid.toRows)
private def box18116_4_gram5_right : Option (Grid 12) := box18116_4_gram5_rightRows.map Grid.ofRows
private theorem box18116_4_gram5_right_eq : splitChild? row18116Orientation.signs box18116_4_gram5_run0 0 0 4 6 (-162153907858185) true = box18116_4_gram5_right := by decide +kernel

private def box18116_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram5_left.bind (run row18116Orientation.signs 14 0x21402130428621438271428682933240428682939263726363949864))).map Grid.toRows)
private def box18116_4_gram6_run0 : Option (Grid 12) := box18116_4_gram6_run0Rows.map Grid.ofRows
private theorem box18116_4_gram6_run0_eq : (box18116_4_gram5_left.bind (run row18116Orientation.signs 14 0x21402130428621438271428682933240428682939263726363949864)) = box18116_4_gram6_run0 := by decide +kernel

private theorem box18116_4_gram6_run : box18116_4_gram5_left.bind (run row18116Orientation.signs 14 0x21402130428621438271428682933240428682939263726363949864) = box18116_4_gram6_run0 :=
  box18116_4_gram6_run0_eq

def box18116_4_gram6 : Tree 12 := .close 14 0x21402130428621438271428682933240428682939263726363949864
private theorem box18116_4_gram6_checked : box18116_4_gram6.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box18116_4_gram6_run (by decide +kernel)

private def box18116_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram5_right.bind (run row18116Orientation.signs 32 0x42104286218682767261619472636152653276816371918661946354615265326371918661946152653263719186619461526532637191866194918661949186619491849864))).map Grid.toRows)
private def box18116_4_gram7_run0 : Option (Grid 12) := box18116_4_gram7_run0Rows.map Grid.ofRows
private theorem box18116_4_gram7_run0_eq : (box18116_4_gram5_right.bind (run row18116Orientation.signs 32 0x42104286218682767261619472636152653276816371918661946354615265326371918661946152653263719186619461526532637191866194918661949186619491849864)) = box18116_4_gram7_run0 := by decide +kernel

private def box18116_4_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram7_run0.bind (run row18116Orientation.signs 3 0x421042862186))).map Grid.toRows)
private def box18116_4_gram7_run32 : Option (Grid 12) := box18116_4_gram7_run32Rows.map Grid.ofRows
private theorem box18116_4_gram7_run32_eq : (box18116_4_gram7_run0.bind (run row18116Orientation.signs 3 0x421042862186)) = box18116_4_gram7_run32 := by decide +kernel

private theorem box18116_4_gram7_run : box18116_4_gram5_right.bind (run row18116Orientation.signs 35 0x42104286218682767261619472636152653276816371918661946354615265326371918661946152653263719186619461526532637191866194918661949186619491849864) = box18116_4_gram7_run32 :=
  run_from_eq row18116Orientation.signs 32 3 0x42104286218682767261619472636152653276816371918661946354615265326371918661946152653263719186619461526532637191866194918661949186619491849864 box18116_4_gram7_run0_eq (box18116_4_gram7_run32_eq)

def box18116_4_gram7 : Tree 12 := .close 35 0x42104286218682767261619472636152653276816371918661946354615265326371918661946152653263719186619461526532637191866194918661949186619491849864
private theorem box18116_4_gram7_checked : box18116_4_gram7.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box18116_4_gram7_run (by decide +kernel)

def box18116_4_gram5 : Tree 12 := .split 6 0x541050626152653263406320 4 6 (-162153907858185) box18116_4_gram6 box18116_4_gram7
private theorem box18116_4_gram5_checked : box18116_4_gram5.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box18116_4_gram5_run box18116_4_gram5_left_eq box18116_4_gram5_right_eq box18116_4_gram6_checked box18116_4_gram7_checked

def box18116_4_gram1 : Tree 12 := .split 20 0x60525021213054104210321021535021213032102153213032102153213032106384215321303210 0 6 (99584175181228) box18116_4_gram2 box18116_4_gram5
private theorem box18116_4_gram1_checked : box18116_4_gram1.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box18116_4_gram1_run box18116_4_gram1_left_eq box18116_4_gram1_right_eq box18116_4_gram2_checked box18116_4_gram5_checked

private def box18116_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box18116_4_gram0_right.bind (run row18116Orientation.signs 26 0x642042104296928660a4a0548271a051a0417230a187a7647064a1547263541064976397749697867486a6946394986460525021))).map Grid.toRows)
private def box18116_4_gram8_run0 : Option (Grid 12) := box18116_4_gram8_run0Rows.map Grid.ofRows
private theorem box18116_4_gram8_run0_eq : (box18116_4_gram0_right.bind (run row18116Orientation.signs 26 0x642042104296928660a4a0548271a051a0417230a187a7647064a1547263541064976397749697867486a6946394986460525021)) = box18116_4_gram8_run0 := by decide +kernel

private theorem box18116_4_gram8_run : box18116_4_gram0_right.bind (run row18116Orientation.signs 26 0x642042104296928660a4a0548271a051a0417230a187a7647064a1547263541064976397749697867486a6946394986460525021) = box18116_4_gram8_run0 :=
  box18116_4_gram8_run0_eq

def box18116_4_gram8 : Tree 12 := .close 26 0x642042104296928660a4a0548271a051a0417230a187a7647064a1547263541064976397749697867486a6946394986460525021
private theorem box18116_4_gram8_checked : box18116_4_gram8.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_gram0_right = true :=
  Tree.checkToFrom_close_eq box18116_4_gram8_run (by decide +kernel)

def box18116_4_gram0 : Tree 12 := .split 24 0x21303210215332102153213032102153423121303210215354a142302130321021539043837132518041723021303210 4 6 (-118672753043192) box18116_4_gram1 box18116_4_gram8
private theorem box18116_4_gram0_checked : box18116_4_gram0.checkToFrom row18116Orientation.signs (fun _ => false) box18116_4_start = true :=
  Tree.checkToFrom_split_eq box18116_4_gram0_run box18116_4_gram0_left_eq box18116_4_gram0_right_eq box18116_4_gram1_checked box18116_4_gram8_checked

def box18116_4 : CoherenceTree 12 := .box box18116_4_gram0

theorem box18116_4_checked : box18116_4.withAngles row18116Pattern row18116Orientation.signs row18116Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row18116Pattern) (s := row18116Orientation.signs) (cuts := row18116Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box18116_4_gram0)
    box18116_4_start_eq box18116_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
