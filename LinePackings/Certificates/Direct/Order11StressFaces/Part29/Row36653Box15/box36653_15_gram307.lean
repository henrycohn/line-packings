module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box15.Bounds

/-! # Gram checks for row 36653 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_15_gram307_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram306_left.bind (run row36653Orientation.signs 6 0x6052438065a854a840854051))).map Grid.toRows)
private def box36653_15_gram307_run0 : Option (Grid 11) := box36653_15_gram307_run0Rows.map Grid.ofRows
private theorem box36653_15_gram307_run0_eq : (box36653_15_gram306_left.bind (run row36653Orientation.signs 6 0x6052438065a854a840854051)) = box36653_15_gram307_run0 := by decide +kernel

private theorem box36653_15_gram307_run : box36653_15_gram306_left.bind (run row36653Orientation.signs 6 0x6052438065a854a840854051) = box36653_15_gram307_run0 :=
  box36653_15_gram307_run0_eq

private def box36653_15_gram307_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram307_run0 0 0 0 5 (176538294099918) false).map Grid.toRows)
private def box36653_15_gram307_left : Option (Grid 11) := box36653_15_gram307_leftRows.map Grid.ofRows
private theorem box36653_15_gram307_left_eq : splitChild? row36653Orientation.signs box36653_15_gram307_run0 0 0 0 5 (176538294099918) false = box36653_15_gram307_left := by decide +kernel

private def box36653_15_gram307_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram307_run0 0 0 0 5 (176538294099918) true).map Grid.toRows)
private def box36653_15_gram307_right : Option (Grid 11) := box36653_15_gram307_rightRows.map Grid.ofRows
private theorem box36653_15_gram307_right_eq : splitChild? row36653Orientation.signs box36653_15_gram307_run0 0 0 0 5 (176538294099918) true = box36653_15_gram307_right := by decide +kernel

private def box36653_15_gram308_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram307_left.bind (run row36653Orientation.signs 8 0x645065206120605265206184605281502150))).map Grid.toRows)
private def box36653_15_gram308_run0 : Option (Grid 11) := box36653_15_gram308_run0Rows.map Grid.ofRows
private theorem box36653_15_gram308_run0_eq : (box36653_15_gram307_left.bind (run row36653Orientation.signs 8 0x645065206120605265206184605281502150)) = box36653_15_gram308_run0 := by decide +kernel

private def box36653_15_gram308_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram308_run0.bind (run row36653Orientation.signs 1 0x6450))).map Grid.toRows)
private def box36653_15_gram308_run8 : Option (Grid 11) := box36653_15_gram308_run8Rows.map Grid.ofRows
private theorem box36653_15_gram308_run8_eq : (box36653_15_gram308_run0.bind (run row36653Orientation.signs 1 0x6450)) = box36653_15_gram308_run8 := by decide +kernel

private theorem box36653_15_gram308_run : box36653_15_gram307_left.bind (run row36653Orientation.signs 9 0x645065206120605265206184605281502150) = box36653_15_gram308_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x645065206120605265206184605281502150 box36653_15_gram308_run0_eq (box36653_15_gram308_run8_eq)

private def box36653_15_gram308_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram308_run8 0 0 0 8 (78309170554478) false).map Grid.toRows)
private def box36653_15_gram308_left : Option (Grid 11) := box36653_15_gram308_leftRows.map Grid.ofRows
private theorem box36653_15_gram308_left_eq : splitChild? row36653Orientation.signs box36653_15_gram308_run8 0 0 0 8 (78309170554478) false = box36653_15_gram308_left := by decide +kernel

private def box36653_15_gram308_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_15_gram308_run8 0 0 0 8 (78309170554478) true).map Grid.toRows)
private def box36653_15_gram308_right : Option (Grid 11) := box36653_15_gram308_rightRows.map Grid.ofRows
private theorem box36653_15_gram308_right_eq : splitChild? row36653Orientation.signs box36653_15_gram308_run8 0 0 0 8 (78309170554478) true = box36653_15_gram308_right := by decide +kernel

private def box36653_15_gram309_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram308_left.bind (run row36653Orientation.signs 8 0x4086608480646052405164806430541040864051))).map Grid.toRows)
private def box36653_15_gram309_run0 : Option (Grid 11) := box36653_15_gram309_run0Rows.map Grid.ofRows
private theorem box36653_15_gram309_run0_eq : (box36653_15_gram308_left.bind (run row36653Orientation.signs 8 0x4086608480646052405164806430541040864051)) = box36653_15_gram309_run0 := by decide +kernel

private def box36653_15_gram309_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram309_run0.bind (run row36653Orientation.signs 2 0x40866084))).map Grid.toRows)
private def box36653_15_gram309_run8 : Option (Grid 11) := box36653_15_gram309_run8Rows.map Grid.ofRows
private theorem box36653_15_gram309_run8_eq : (box36653_15_gram309_run0.bind (run row36653Orientation.signs 2 0x40866084)) = box36653_15_gram309_run8 := by decide +kernel

private theorem box36653_15_gram309_run : box36653_15_gram308_left.bind (run row36653Orientation.signs 10 0x4086608480646052405164806430541040864051) = box36653_15_gram309_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4086608480646052405164806430541040864051 box36653_15_gram309_run0_eq (box36653_15_gram309_run8_eq)

def box36653_15_gram309 : Tree 11 := .close 10 0x4086608480646052405164806430541040864051
private theorem box36653_15_gram309_checked : box36653_15_gram309.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram308_left = true :=
  Tree.checkToFrom_close_eq box36653_15_gram309_run (by decide +kernel)

private def box36653_15_gram310_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram308_right.bind (run row36653Orientation.signs 8 0x408660524051643165805480438031808150))).map Grid.toRows)
private def box36653_15_gram310_run0 : Option (Grid 11) := box36653_15_gram310_run0Rows.map Grid.ofRows
private theorem box36653_15_gram310_run0_eq : (box36653_15_gram308_right.bind (run row36653Orientation.signs 8 0x408660524051643165805480438031808150)) = box36653_15_gram310_run0 := by decide +kernel

private def box36653_15_gram310_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram310_run0.bind (run row36653Orientation.signs 1 0x4086))).map Grid.toRows)
private def box36653_15_gram310_run8 : Option (Grid 11) := box36653_15_gram310_run8Rows.map Grid.ofRows
private theorem box36653_15_gram310_run8_eq : (box36653_15_gram310_run0.bind (run row36653Orientation.signs 1 0x4086)) = box36653_15_gram310_run8 := by decide +kernel

private theorem box36653_15_gram310_run : box36653_15_gram308_right.bind (run row36653Orientation.signs 9 0x408660524051643165805480438031808150) = box36653_15_gram310_run8 :=
  run_from_eq row36653Orientation.signs 8 1 0x408660524051643165805480438031808150 box36653_15_gram310_run0_eq (box36653_15_gram310_run8_eq)

def box36653_15_gram310 : Tree 11 := .close 9 0x408660524051643165805480438031808150
private theorem box36653_15_gram310_checked : box36653_15_gram310.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram308_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram310_run (by decide +kernel)

def box36653_15_gram308 : Tree 11 := .split 9 0x645065206120605265206184605281502150 0 8 (78309170554478) box36653_15_gram309 box36653_15_gram310
private theorem box36653_15_gram308_checked : box36653_15_gram308.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram307_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram308_run box36653_15_gram308_left_eq box36653_15_gram308_right_eq box36653_15_gram309_checked box36653_15_gram310_checked

private def box36653_15_gram311_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram307_right.bind (run row36653Orientation.signs 8 0x60848054405164806430541040856052405165806520))).map Grid.toRows)
private def box36653_15_gram311_run0 : Option (Grid 11) := box36653_15_gram311_run0Rows.map Grid.ofRows
private theorem box36653_15_gram311_run0_eq : (box36653_15_gram307_right.bind (run row36653Orientation.signs 8 0x60848054405164806430541040856052405165806520)) = box36653_15_gram311_run0 := by decide +kernel

private def box36653_15_gram311_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_15_gram311_run0.bind (run row36653Orientation.signs 3 0x608480544051))).map Grid.toRows)
private def box36653_15_gram311_run8 : Option (Grid 11) := box36653_15_gram311_run8Rows.map Grid.ofRows
private theorem box36653_15_gram311_run8_eq : (box36653_15_gram311_run0.bind (run row36653Orientation.signs 3 0x608480544051)) = box36653_15_gram311_run8 := by decide +kernel

private theorem box36653_15_gram311_run : box36653_15_gram307_right.bind (run row36653Orientation.signs 11 0x60848054405164806430541040856052405165806520) = box36653_15_gram311_run8 :=
  run_from_eq row36653Orientation.signs 8 3 0x60848054405164806430541040856052405165806520 box36653_15_gram311_run0_eq (box36653_15_gram311_run8_eq)

def box36653_15_gram311 : Tree 11 := .close 11 0x60848054405164806430541040856052405165806520
private theorem box36653_15_gram311_checked : box36653_15_gram311.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram307_right = true :=
  Tree.checkToFrom_close_eq box36653_15_gram311_run (by decide +kernel)

def box36653_15_gram307 : Tree 11 := .split 6 0x6052438065a854a840854051 0 5 (176538294099918) box36653_15_gram308 box36653_15_gram311
theorem box36653_15_gram307_checked : box36653_15_gram307.checkToFrom row36653Orientation.signs (fun _ => false) box36653_15_gram306_left = true :=
  Tree.checkToFrom_split_eq box36653_15_gram307_run box36653_15_gram307_left_eq box36653_15_gram307_right_eq box36653_15_gram308_checked box36653_15_gram311_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
