module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box12.Bounds

/-! # Gram checks for row 36653 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_12_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram248_left.bind (run row36653Orientation.signs 8 0x605265206052652060524380405165a854a84085))).map Grid.toRows)
private def box36653_12_gram249_run0 : Option (Grid 11) := box36653_12_gram249_run0Rows.map Grid.ofRows
private theorem box36653_12_gram249_run0_eq : (box36653_12_gram248_left.bind (run row36653Orientation.signs 8 0x605265206052652060524380405165a854a84085)) = box36653_12_gram249_run0 := by decide +kernel

private def box36653_12_gram249_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram249_run0.bind (run row36653Orientation.signs 2 0x60526520))).map Grid.toRows)
private def box36653_12_gram249_run8 : Option (Grid 11) := box36653_12_gram249_run8Rows.map Grid.ofRows
private theorem box36653_12_gram249_run8_eq : (box36653_12_gram249_run0.bind (run row36653Orientation.signs 2 0x60526520)) = box36653_12_gram249_run8 := by decide +kernel

private theorem box36653_12_gram249_run : box36653_12_gram248_left.bind (run row36653Orientation.signs 10 0x605265206052652060524380405165a854a84085) = box36653_12_gram249_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x605265206052652060524380405165a854a84085 box36653_12_gram249_run0_eq (box36653_12_gram249_run8_eq)

private def box36653_12_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram249_run8 0 0 0 5 (174951694146125) false).map Grid.toRows)
private def box36653_12_gram249_left : Option (Grid 11) := box36653_12_gram249_leftRows.map Grid.ofRows
private theorem box36653_12_gram249_left_eq : splitChild? row36653Orientation.signs box36653_12_gram249_run8 0 0 0 5 (174951694146125) false = box36653_12_gram249_left := by decide +kernel

private def box36653_12_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram249_run8 0 0 0 5 (174951694146125) true).map Grid.toRows)
private def box36653_12_gram249_right : Option (Grid 11) := box36653_12_gram249_rightRows.map Grid.ofRows
private theorem box36653_12_gram249_right_eq : splitChild? row36653Orientation.signs box36653_12_gram249_run8 0 0 0 5 (174951694146125) true = box36653_12_gram249_right := by decide +kernel

private def box36653_12_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram249_left.bind (run row36653Orientation.signs 8 0x60526450652061206184605281502150))).map Grid.toRows)
private def box36653_12_gram250_run0 : Option (Grid 11) := box36653_12_gram250_run0Rows.map Grid.ofRows
private theorem box36653_12_gram250_run0_eq : (box36653_12_gram249_left.bind (run row36653Orientation.signs 8 0x60526450652061206184605281502150)) = box36653_12_gram250_run0 := by decide +kernel

private theorem box36653_12_gram250_run : box36653_12_gram249_left.bind (run row36653Orientation.signs 8 0x60526450652061206184605281502150) = box36653_12_gram250_run0 :=
  box36653_12_gram250_run0_eq

private def box36653_12_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram250_run0 0 0 0 8 (75534551577465) false).map Grid.toRows)
private def box36653_12_gram250_left : Option (Grid 11) := box36653_12_gram250_leftRows.map Grid.ofRows
private theorem box36653_12_gram250_left_eq : splitChild? row36653Orientation.signs box36653_12_gram250_run0 0 0 0 8 (75534551577465) false = box36653_12_gram250_left := by decide +kernel

private def box36653_12_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_12_gram250_run0 0 0 0 8 (75534551577465) true).map Grid.toRows)
private def box36653_12_gram250_right : Option (Grid 11) := box36653_12_gram250_rightRows.map Grid.ofRows
private theorem box36653_12_gram250_right_eq : splitChild? row36653Orientation.signs box36653_12_gram250_run0 0 0 0 8 (75534551577465) true = box36653_12_gram250_right := by decide +kernel

private def box36653_12_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram250_left.bind (run row36653Orientation.signs 4 0x8064648064304086))).map Grid.toRows)
private def box36653_12_gram251_run0 : Option (Grid 11) := box36653_12_gram251_run0Rows.map Grid.ofRows
private theorem box36653_12_gram251_run0_eq : (box36653_12_gram250_left.bind (run row36653Orientation.signs 4 0x8064648064304086)) = box36653_12_gram251_run0 := by decide +kernel

private theorem box36653_12_gram251_run : box36653_12_gram250_left.bind (run row36653Orientation.signs 4 0x8064648064304086) = box36653_12_gram251_run0 :=
  box36653_12_gram251_run0_eq

def box36653_12_gram251 : Tree 11 := .close 4 0x8064648064304086
private theorem box36653_12_gram251_checked : box36653_12_gram251.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram250_left = true :=
  Tree.checkToFrom_close_eq box36653_12_gram251_run (by decide +kernel)

private def box36653_12_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram250_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150))).map Grid.toRows)
private def box36653_12_gram252_run0 : Option (Grid 11) := box36653_12_gram252_run0Rows.map Grid.ofRows
private theorem box36653_12_gram252_run0_eq : (box36653_12_gram250_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150)) = box36653_12_gram252_run0 := by decide +kernel

private theorem box36653_12_gram252_run : box36653_12_gram250_right.bind (run row36653Orientation.signs 8 0x50414086605264316580438031808150) = box36653_12_gram252_run0 :=
  box36653_12_gram252_run0_eq

def box36653_12_gram252 : Tree 11 := .close 8 0x50414086605264316580438031808150
private theorem box36653_12_gram252_checked : box36653_12_gram252.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram250_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram252_run (by decide +kernel)

def box36653_12_gram250 : Tree 11 := .split 8 0x60526450652061206184605281502150 0 8 (75534551577465) box36653_12_gram251 box36653_12_gram252
private theorem box36653_12_gram250_checked : box36653_12_gram250.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram249_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram250_run box36653_12_gram250_left_eq box36653_12_gram250_right_eq box36653_12_gram251_checked box36653_12_gram252_checked

private def box36653_12_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram249_right.bind (run row36653Orientation.signs 8 0x40866084605240516480643065205410408560524051658054806520))).map Grid.toRows)
private def box36653_12_gram253_run0 : Option (Grid 11) := box36653_12_gram253_run0Rows.map Grid.ofRows
private theorem box36653_12_gram253_run0_eq : (box36653_12_gram249_right.bind (run row36653Orientation.signs 8 0x40866084605240516480643065205410408560524051658054806520)) = box36653_12_gram253_run0 := by decide +kernel

private def box36653_12_gram253_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_12_gram253_run0.bind (run row36653Orientation.signs 6 0x408660846052405164806430))).map Grid.toRows)
private def box36653_12_gram253_run8 : Option (Grid 11) := box36653_12_gram253_run8Rows.map Grid.ofRows
private theorem box36653_12_gram253_run8_eq : (box36653_12_gram253_run0.bind (run row36653Orientation.signs 6 0x408660846052405164806430)) = box36653_12_gram253_run8 := by decide +kernel

private theorem box36653_12_gram253_run : box36653_12_gram249_right.bind (run row36653Orientation.signs 14 0x40866084605240516480643065205410408560524051658054806520) = box36653_12_gram253_run8 :=
  run_from_eq row36653Orientation.signs 8 6 0x40866084605240516480643065205410408560524051658054806520 box36653_12_gram253_run0_eq (box36653_12_gram253_run8_eq)

def box36653_12_gram253 : Tree 11 := .close 14 0x40866084605240516480643065205410408560524051658054806520
private theorem box36653_12_gram253_checked : box36653_12_gram253.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram249_right = true :=
  Tree.checkToFrom_close_eq box36653_12_gram253_run (by decide +kernel)

def box36653_12_gram249 : Tree 11 := .split 10 0x605265206052652060524380405165a854a84085 0 5 (174951694146125) box36653_12_gram250 box36653_12_gram253
theorem box36653_12_gram249_checked : box36653_12_gram249.checkToFrom row36653Orientation.signs (fun _ => false) box36653_12_gram248_left = true :=
  Tree.checkToFrom_split_eq box36653_12_gram249_run box36653_12_gram249_left_eq box36653_12_gram249_right_eq box36653_12_gram250_checked box36653_12_gram253_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
