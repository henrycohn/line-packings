module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box13.Bounds

/-! # Gram checks for row 36653 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_13_gram267_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram266_left.bind (run row36653Orientation.signs 5 0x6052405165a854a84085))).map Grid.toRows)
private def box36653_13_gram267_run0 : Option (Grid 11) := box36653_13_gram267_run0Rows.map Grid.ofRows
private theorem box36653_13_gram267_run0_eq : (box36653_13_gram266_left.bind (run row36653Orientation.signs 5 0x6052405165a854a84085)) = box36653_13_gram267_run0 := by decide +kernel

private theorem box36653_13_gram267_run : box36653_13_gram266_left.bind (run row36653Orientation.signs 5 0x6052405165a854a84085) = box36653_13_gram267_run0 :=
  box36653_13_gram267_run0_eq

private def box36653_13_gram267_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram267_run0 0 0 0 5 (175480232555112) false).map Grid.toRows)
private def box36653_13_gram267_left : Option (Grid 11) := box36653_13_gram267_leftRows.map Grid.ofRows
private theorem box36653_13_gram267_left_eq : splitChild? row36653Orientation.signs box36653_13_gram267_run0 0 0 0 5 (175480232555112) false = box36653_13_gram267_left := by decide +kernel

private def box36653_13_gram267_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram267_run0 0 0 0 5 (175480232555112) true).map Grid.toRows)
private def box36653_13_gram267_right : Option (Grid 11) := box36653_13_gram267_rightRows.map Grid.ofRows
private theorem box36653_13_gram267_right_eq : splitChild? row36653Orientation.signs box36653_13_gram267_run0 0 0 0 5 (175480232555112) true = box36653_13_gram267_right := by decide +kernel

private def box36653_13_gram268_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram267_left.bind (run row36653Orientation.signs 8 0x6052645065206120605265206184605281502150))).map Grid.toRows)
private def box36653_13_gram268_run0 : Option (Grid 11) := box36653_13_gram268_run0Rows.map Grid.ofRows
private theorem box36653_13_gram268_run0_eq : (box36653_13_gram267_left.bind (run row36653Orientation.signs 8 0x6052645065206120605265206184605281502150)) = box36653_13_gram268_run0 := by decide +kernel

private def box36653_13_gram268_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram268_run0.bind (run row36653Orientation.signs 2 0x60526450))).map Grid.toRows)
private def box36653_13_gram268_run8 : Option (Grid 11) := box36653_13_gram268_run8Rows.map Grid.ofRows
private theorem box36653_13_gram268_run8_eq : (box36653_13_gram268_run0.bind (run row36653Orientation.signs 2 0x60526450)) = box36653_13_gram268_run8 := by decide +kernel

private theorem box36653_13_gram268_run : box36653_13_gram267_left.bind (run row36653Orientation.signs 10 0x6052645065206120605265206184605281502150) = box36653_13_gram268_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x6052645065206120605265206184605281502150 box36653_13_gram268_run0_eq (box36653_13_gram268_run8_eq)

private def box36653_13_gram268_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram268_run8 0 0 0 8 (76457783358413) false).map Grid.toRows)
private def box36653_13_gram268_left : Option (Grid 11) := box36653_13_gram268_leftRows.map Grid.ofRows
private theorem box36653_13_gram268_left_eq : splitChild? row36653Orientation.signs box36653_13_gram268_run8 0 0 0 8 (76457783358413) false = box36653_13_gram268_left := by decide +kernel

private def box36653_13_gram268_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_13_gram268_run8 0 0 0 8 (76457783358413) true).map Grid.toRows)
private def box36653_13_gram268_right : Option (Grid 11) := box36653_13_gram268_rightRows.map Grid.ofRows
private theorem box36653_13_gram268_right_eq : splitChild? row36653Orientation.signs box36653_13_gram268_run8 0 0 0 8 (76457783358413) true = box36653_13_gram268_right := by decide +kernel

private def box36653_13_gram269_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram268_left.bind (run row36653Orientation.signs 6 0x806440516480643054104086))).map Grid.toRows)
private def box36653_13_gram269_run0 : Option (Grid 11) := box36653_13_gram269_run0Rows.map Grid.ofRows
private theorem box36653_13_gram269_run0_eq : (box36653_13_gram268_left.bind (run row36653Orientation.signs 6 0x806440516480643054104086)) = box36653_13_gram269_run0 := by decide +kernel

private theorem box36653_13_gram269_run : box36653_13_gram268_left.bind (run row36653Orientation.signs 6 0x806440516480643054104086) = box36653_13_gram269_run0 :=
  box36653_13_gram269_run0_eq

def box36653_13_gram269 : Tree 11 := .close 6 0x806440516480643054104086
private theorem box36653_13_gram269_checked : box36653_13_gram269.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram268_left = true :=
  Tree.checkToFrom_close_eq box36653_13_gram269_run (by decide +kernel)

private def box36653_13_gram270_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram268_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150))).map Grid.toRows)
private def box36653_13_gram270_run0 : Option (Grid 11) := box36653_13_gram270_run0Rows.map Grid.ofRows
private theorem box36653_13_gram270_run0_eq : (box36653_13_gram268_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150)) = box36653_13_gram270_run0 := by decide +kernel

private theorem box36653_13_gram270_run : box36653_13_gram268_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150) = box36653_13_gram270_run0 :=
  box36653_13_gram270_run0_eq

def box36653_13_gram270 : Tree 11 := .close 8 0x50414086605264316580438031808150
private theorem box36653_13_gram270_checked : box36653_13_gram270.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram268_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram270_run (by decide +kernel)

def box36653_13_gram268 : Tree 11 := .split 10 0x6052645065206120605265206184605281502150 0 8 (76457783358413) box36653_13_gram269 box36653_13_gram270
private theorem box36653_13_gram268_checked : box36653_13_gram268.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram267_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram268_run box36653_13_gram268_left_eq box36653_13_gram268_right_eq box36653_13_gram269_checked box36653_13_gram270_checked

private def box36653_13_gram271_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram267_right.bind (run row36653Orientation.signs 8 0x4086608460524051648064506520541040856052405165806520))).map Grid.toRows)
private def box36653_13_gram271_run0 : Option (Grid 11) := box36653_13_gram271_run0Rows.map Grid.ofRows
private theorem box36653_13_gram271_run0_eq : (box36653_13_gram267_right.bind (run row36653Orientation.signs 8 0x4086608460524051648064506520541040856052405165806520)) = box36653_13_gram271_run0 := by decide +kernel

private def box36653_13_gram271_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_13_gram271_run0.bind (run row36653Orientation.signs 5 0x40866084605240516480))).map Grid.toRows)
private def box36653_13_gram271_run8 : Option (Grid 11) := box36653_13_gram271_run8Rows.map Grid.ofRows
private theorem box36653_13_gram271_run8_eq : (box36653_13_gram271_run0.bind (run row36653Orientation.signs 5 0x40866084605240516480)) = box36653_13_gram271_run8 := by decide +kernel

private theorem box36653_13_gram271_run : box36653_13_gram267_right.bind (run row36653Orientation.signs 13 0x4086608460524051648064506520541040856052405165806520) = box36653_13_gram271_run8 :=
  run_from_eq row36653Orientation.signs 8 5 0x4086608460524051648064506520541040856052405165806520 box36653_13_gram271_run0_eq (box36653_13_gram271_run8_eq)

def box36653_13_gram271 : Tree 11 := .close 13 0x4086608460524051648064506520541040856052405165806520
private theorem box36653_13_gram271_checked : box36653_13_gram271.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram267_right = true :=
  Tree.checkToFrom_close_eq box36653_13_gram271_run (by decide +kernel)

def box36653_13_gram267 : Tree 11 := .split 5 0x6052405165a854a84085 0 5 (175480232555112) box36653_13_gram268 box36653_13_gram271
theorem box36653_13_gram267_checked : box36653_13_gram267.checkToFrom row36653Orientation.signs (fun _ => false) box36653_13_gram266_left = true :=
  Tree.checkToFrom_split_eq box36653_13_gram267_run box36653_13_gram267_left_eq box36653_13_gram267_right_eq box36653_13_gram268_checked box36653_13_gram271_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
