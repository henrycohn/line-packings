module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box23.Bounds

/-! # Gram checks for row 27686 on coherence interval 23

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_23_gram2110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2070_right.bind (run row27686Orientation.signs 9 0x827321303210213032102130437132717531))).map Grid.toRows)
private def box27686_23_gram2110_run0 : Option (Grid 12) := box27686_23_gram2110_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2110_run0_eq : (box27686_23_gram2070_right.bind (run row27686Orientation.signs 9 0x827321303210213032102130437132717531)) = box27686_23_gram2110_run0 := by decide +kernel

private theorem box27686_23_gram2110_run : box27686_23_gram2070_right.bind (run row27686Orientation.signs 9 0x827321303210213032102130437132717531) = box27686_23_gram2110_run0 :=
  box27686_23_gram2110_run0_eq

private def box27686_23_gram2110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2110_run0 0 0 1 10 (94359057447178) false).map Grid.toRows)
private def box27686_23_gram2110_left : Option (Grid 12) := box27686_23_gram2110_leftRows.map Grid.ofRows
private theorem box27686_23_gram2110_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2110_run0 0 0 1 10 (94359057447178) false = box27686_23_gram2110_left := by decide +kernel

private def box27686_23_gram2110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2110_run0 0 0 1 10 (94359057447178) true).map Grid.toRows)
private def box27686_23_gram2110_right : Option (Grid 12) := box27686_23_gram2110_rightRows.map Grid.ofRows
private theorem box27686_23_gram2110_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2110_run0 0 0 1 10 (94359057447178) true = box27686_23_gram2110_right := by decide +kernel

private def box27686_23_gram2111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2110_left.bind (run row27686Orientation.signs 7 0x9173974191747183817387a19731))).map Grid.toRows)
private def box27686_23_gram2111_run0 : Option (Grid 12) := box27686_23_gram2111_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2111_run0_eq : (box27686_23_gram2110_left.bind (run row27686Orientation.signs 7 0x9173974191747183817387a19731)) = box27686_23_gram2111_run0 := by decide +kernel

private theorem box27686_23_gram2111_run : box27686_23_gram2110_left.bind (run row27686Orientation.signs 7 0x9173974191747183817387a19731) = box27686_23_gram2111_run0 :=
  box27686_23_gram2111_run0_eq

def box27686_23_gram2111 : Tree 12 := .close 7 0x9173974191747183817387a19731
private theorem box27686_23_gram2111_checked : box27686_23_gram2111.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2110_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2111_run (by decide +kernel)

private def box27686_23_gram2112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2110_right.bind (run row27686Orientation.signs 6 0x87a19231914387a282a1a271))).map Grid.toRows)
private def box27686_23_gram2112_run0 : Option (Grid 12) := box27686_23_gram2112_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2112_run0_eq : (box27686_23_gram2110_right.bind (run row27686Orientation.signs 6 0x87a19231914387a282a1a271)) = box27686_23_gram2112_run0 := by decide +kernel

private theorem box27686_23_gram2112_run : box27686_23_gram2110_right.bind (run row27686Orientation.signs 6 0x87a19231914387a282a1a271) = box27686_23_gram2112_run0 :=
  box27686_23_gram2112_run0_eq

private def box27686_23_gram2112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2112_run0 0 0 1 7 (-40029183725172) false).map Grid.toRows)
private def box27686_23_gram2112_left : Option (Grid 12) := box27686_23_gram2112_leftRows.map Grid.ofRows
private theorem box27686_23_gram2112_left_eq : splitChild? row27686Orientation.signs box27686_23_gram2112_run0 0 0 1 7 (-40029183725172) false = box27686_23_gram2112_left := by decide +kernel

private def box27686_23_gram2112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_23_gram2112_run0 0 0 1 7 (-40029183725172) true).map Grid.toRows)
private def box27686_23_gram2112_right : Option (Grid 12) := box27686_23_gram2112_rightRows.map Grid.ofRows
private theorem box27686_23_gram2112_right_eq : splitChild? row27686Orientation.signs box27686_23_gram2112_run0 0 0 1 7 (-40029183725172) true = box27686_23_gram2112_right := by decide +kernel

private def box27686_23_gram2113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2112_left.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_23_gram2113_run0 : Option (Grid 12) := box27686_23_gram2113_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2113_run0_eq : (box27686_23_gram2112_left.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_23_gram2113_run0 := by decide +kernel

private theorem box27686_23_gram2113_run : box27686_23_gram2112_left.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_23_gram2113_run0 :=
  box27686_23_gram2113_run0_eq

def box27686_23_gram2113 : Tree 12 := .close 2 0x71a57531
private theorem box27686_23_gram2113_checked : box27686_23_gram2113.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2112_left = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2113_run (by decide +kernel)

private def box27686_23_gram2114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2112_right.bind (run row27686Orientation.signs 32 0xa098809798b69675a0739043a072a971967186717621a32186b9967561757093987196719571a941974197317621807391437692615275a152a14371a27192715271974197317031))).map Grid.toRows)
private def box27686_23_gram2114_run0 : Option (Grid 12) := box27686_23_gram2114_run0Rows.map Grid.ofRows
private theorem box27686_23_gram2114_run0_eq : (box27686_23_gram2112_right.bind (run row27686Orientation.signs 32 0xa098809798b69675a0739043a072a971967186717621a32186b9967561757093987196719571a941974197317621807391437692615275a152a14371a27192715271974197317031)) = box27686_23_gram2114_run0 := by decide +kernel

private def box27686_23_gram2114_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_23_gram2114_run0.bind (run row27686Orientation.signs 4 0xa098809798b69675))).map Grid.toRows)
private def box27686_23_gram2114_run32 : Option (Grid 12) := box27686_23_gram2114_run32Rows.map Grid.ofRows
private theorem box27686_23_gram2114_run32_eq : (box27686_23_gram2114_run0.bind (run row27686Orientation.signs 4 0xa098809798b69675)) = box27686_23_gram2114_run32 := by decide +kernel

private theorem box27686_23_gram2114_run : box27686_23_gram2112_right.bind (run row27686Orientation.signs 36 0xa098809798b69675a0739043a072a971967186717621a32186b9967561757093987196719571a941974197317621807391437692615275a152a14371a27192715271974197317031) = box27686_23_gram2114_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0xa098809798b69675a0739043a072a971967186717621a32186b9967561757093987196719571a941974197317621807391437692615275a152a14371a27192715271974197317031 box27686_23_gram2114_run0_eq (box27686_23_gram2114_run32_eq)

def box27686_23_gram2114 : Tree 12 := .close 36 0xa098809798b69675a0739043a072a971967186717621a32186b9967561757093987196719571a941974197317621807391437692615275a152a14371a27192715271974197317031
private theorem box27686_23_gram2114_checked : box27686_23_gram2114.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2112_right = true :=
  Tree.checkToFrom_close_eq box27686_23_gram2114_run (by decide +kernel)

def box27686_23_gram2112 : Tree 12 := .split 6 0x87a19231914387a282a1a271 1 7 (-40029183725172) box27686_23_gram2113 box27686_23_gram2114
private theorem box27686_23_gram2112_checked : box27686_23_gram2112.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2110_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2112_run box27686_23_gram2112_left_eq box27686_23_gram2112_right_eq box27686_23_gram2113_checked box27686_23_gram2114_checked

def box27686_23_gram2110 : Tree 12 := .split 9 0x827321303210213032102130437132717531 1 10 (94359057447178) box27686_23_gram2111 box27686_23_gram2112
theorem box27686_23_gram2110_checked : box27686_23_gram2110.checkToFrom row27686Orientation.signs (fun _ => false) box27686_23_gram2070_right = true :=
  Tree.checkToFrom_split_eq box27686_23_gram2110_run box27686_23_gram2110_left_eq box27686_23_gram2110_right_eq box27686_23_gram2111_checked box27686_23_gram2112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
