module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box29.Bounds

/-! # Gram checks for row 30328 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_29_gram772_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram710_right.bind (run row30328Orientation.signs 1 0x65a7))).map Grid.toRows)
private def box30328_29_gram772_run0 : Option (Grid 12) := box30328_29_gram772_run0Rows.map Grid.ofRows
private theorem box30328_29_gram772_run0_eq : (box30328_29_gram710_right.bind (run row30328Orientation.signs 1 0x65a7)) = box30328_29_gram772_run0 := by decide +kernel

private theorem box30328_29_gram772_run : box30328_29_gram710_right.bind (run row30328Orientation.signs 1 0x65a7) = box30328_29_gram772_run0 :=
  box30328_29_gram772_run0_eq

private def box30328_29_gram772_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram772_run0 0 0 0 5 (164328847472839) false).map Grid.toRows)
private def box30328_29_gram772_left : Option (Grid 12) := box30328_29_gram772_leftRows.map Grid.ofRows
private theorem box30328_29_gram772_left_eq : splitChild? row30328Orientation.signs box30328_29_gram772_run0 0 0 0 5 (164328847472839) false = box30328_29_gram772_left := by decide +kernel

private def box30328_29_gram772_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram772_run0 0 0 0 5 (164328847472839) true).map Grid.toRows)
private def box30328_29_gram772_right : Option (Grid 12) := box30328_29_gram772_rightRows.map Grid.ofRows
private theorem box30328_29_gram772_right_eq : splitChild? row30328Orientation.signs box30328_29_gram772_run0 0 0 0 5 (164328847472839) true = box30328_29_gram772_right := by decide +kernel

private theorem box30328_29_gram773_run : box30328_29_gram772_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram772_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram772_left

private def box30328_29_gram773_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram772_left 0 0 0 7 (164328847472839) false).map Grid.toRows)
private def box30328_29_gram773_left : Option (Grid 12) := box30328_29_gram773_leftRows.map Grid.ofRows
private theorem box30328_29_gram773_left_eq : splitChild? row30328Orientation.signs box30328_29_gram772_left 0 0 0 7 (164328847472839) false = box30328_29_gram773_left := by decide +kernel

private def box30328_29_gram773_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram772_left 0 0 0 7 (164328847472839) true).map Grid.toRows)
private def box30328_29_gram773_right : Option (Grid 12) := box30328_29_gram773_rightRows.map Grid.ofRows
private theorem box30328_29_gram773_right_eq : splitChild? row30328Orientation.signs box30328_29_gram772_left 0 0 0 7 (164328847472839) true = box30328_29_gram773_right := by decide +kernel

private theorem box30328_29_gram774_run : box30328_29_gram773_left.bind (run row30328Orientation.signs 0 0x0) = box30328_29_gram773_left :=
  run_from_zero row30328Orientation.signs 0 box30328_29_gram773_left

private def box30328_29_gram774_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram773_left 0 0 5 7 (-92350290901830) false).map Grid.toRows)
private def box30328_29_gram774_left : Option (Grid 12) := box30328_29_gram774_leftRows.map Grid.ofRows
private theorem box30328_29_gram774_left_eq : splitChild? row30328Orientation.signs box30328_29_gram773_left 0 0 5 7 (-92350290901830) false = box30328_29_gram774_left := by decide +kernel

private def box30328_29_gram774_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram773_left 0 0 5 7 (-92350290901830) true).map Grid.toRows)
private def box30328_29_gram774_right : Option (Grid 12) := box30328_29_gram774_rightRows.map Grid.ofRows
private theorem box30328_29_gram774_right_eq : splitChild? row30328Orientation.signs box30328_29_gram773_left 0 0 5 7 (-92350290901830) true = box30328_29_gram774_right := by decide +kernel

private def box30328_29_gram775_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram774_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_29_gram775_run0 : Option (Grid 12) := box30328_29_gram775_run0Rows.map Grid.ofRows
private theorem box30328_29_gram775_run0_eq : (box30328_29_gram774_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75)) = box30328_29_gram775_run0 := by decide +kernel

private theorem box30328_29_gram775_run : box30328_29_gram774_left.bind (run row30328Orientation.signs 7 0x80738765605265b7b3a7b2a6ba75) = box30328_29_gram775_run0 :=
  box30328_29_gram775_run0_eq

private def box30328_29_gram775_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram775_run0 0 0 0 5 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram775_left : Option (Grid 12) := box30328_29_gram775_leftRows.map Grid.ofRows
private theorem box30328_29_gram775_left_eq : splitChild? row30328Orientation.signs box30328_29_gram775_run0 0 0 0 5 (141828560338006) false = box30328_29_gram775_left := by decide +kernel

private def box30328_29_gram775_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram775_run0 0 0 0 5 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram775_right : Option (Grid 12) := box30328_29_gram775_rightRows.map Grid.ofRows
private theorem box30328_29_gram775_right_eq : splitChild? row30328Orientation.signs box30328_29_gram775_run0 0 0 0 5 (141828560338006) true = box30328_29_gram775_right := by decide +kernel

private def box30328_29_gram776_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram775_left.bind (run row30328Orientation.signs 3 0x82b6b0528650))).map Grid.toRows)
private def box30328_29_gram776_run0 : Option (Grid 12) := box30328_29_gram776_run0Rows.map Grid.ofRows
private theorem box30328_29_gram776_run0_eq : (box30328_29_gram775_left.bind (run row30328Orientation.signs 3 0x82b6b0528650)) = box30328_29_gram776_run0 := by decide +kernel

private theorem box30328_29_gram776_run : box30328_29_gram775_left.bind (run row30328Orientation.signs 3 0x82b6b0528650) = box30328_29_gram776_run0 :=
  box30328_29_gram776_run0_eq

private def box30328_29_gram776_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram776_run0 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram776_left : Option (Grid 12) := box30328_29_gram776_leftRows.map Grid.ofRows
private theorem box30328_29_gram776_left_eq : splitChild? row30328Orientation.signs box30328_29_gram776_run0 0 0 0 7 (141828560338006) false = box30328_29_gram776_left := by decide +kernel

private def box30328_29_gram776_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram776_run0 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram776_right : Option (Grid 12) := box30328_29_gram776_rightRows.map Grid.ofRows
private theorem box30328_29_gram776_right_eq : splitChild? row30328Orientation.signs box30328_29_gram776_run0 0 0 0 7 (141828560338006) true = box30328_29_gram776_right := by decide +kernel

private def box30328_29_gram777_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram776_left.bind (run row30328Orientation.signs 18 0x605353626352605263b853b76587b38786758730805282b6867587308052825082303270))).map Grid.toRows)
private def box30328_29_gram777_run0 : Option (Grid 12) := box30328_29_gram777_run0Rows.map Grid.ofRows
private theorem box30328_29_gram777_run0_eq : (box30328_29_gram776_left.bind (run row30328Orientation.signs 18 0x605353626352605263b853b76587b38786758730805282b6867587308052825082303270)) = box30328_29_gram777_run0 := by decide +kernel

private theorem box30328_29_gram777_run : box30328_29_gram776_left.bind (run row30328Orientation.signs 18 0x605353626352605263b853b76587b38786758730805282b6867587308052825082303270) = box30328_29_gram777_run0 :=
  box30328_29_gram777_run0_eq

def box30328_29_gram777 : Tree 12 := .close 18 0x605353626352605263b853b76587b38786758730805282b6867587308052825082303270
private theorem box30328_29_gram777_checked : box30328_29_gram777.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram776_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram777_run (by decide +kernel)

private def box30328_29_gram778_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram776_right.bind (run row30328Orientation.signs 32 0x76323280327072608250763063b860b8b3878276b083805286b086a0a870a830873082b6b3a5a372a07260728052a8b0865082508230532053a7b0a772a6a0738073a672a372a072607232707230))).map Grid.toRows)
private def box30328_29_gram778_run0 : Option (Grid 12) := box30328_29_gram778_run0Rows.map Grid.ofRows
private theorem box30328_29_gram778_run0_eq : (box30328_29_gram776_right.bind (run row30328Orientation.signs 32 0x76323280327072608250763063b860b8b3878276b083805286b086a0a870a830873082b6b3a5a372a07260728052a8b0865082508230532053a7b0a772a6a0738073a672a372a072607232707230)) = box30328_29_gram778_run0 := by decide +kernel

private def box30328_29_gram778_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram778_run0.bind (run row30328Orientation.signs 7 0x76323280327072608250763063b8))).map Grid.toRows)
private def box30328_29_gram778_run32 : Option (Grid 12) := box30328_29_gram778_run32Rows.map Grid.ofRows
private theorem box30328_29_gram778_run32_eq : (box30328_29_gram778_run0.bind (run row30328Orientation.signs 7 0x76323280327072608250763063b8)) = box30328_29_gram778_run32 := by decide +kernel

private theorem box30328_29_gram778_run : box30328_29_gram776_right.bind (run row30328Orientation.signs 39 0x76323280327072608250763063b860b8b3878276b083805286b086a0a870a830873082b6b3a5a372a07260728052a8b0865082508230532053a7b0a772a6a0738073a672a372a072607232707230) = box30328_29_gram778_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x76323280327072608250763063b860b8b3878276b083805286b086a0a870a830873082b6b3a5a372a07260728052a8b0865082508230532053a7b0a772a6a0738073a672a372a072607232707230 box30328_29_gram778_run0_eq (box30328_29_gram778_run32_eq)

def box30328_29_gram778 : Tree 12 := .close 39 0x76323280327072608250763063b860b8b3878276b083805286b086a0a870a830873082b6b3a5a372a07260728052a8b0865082508230532053a7b0a772a6a0738073a672a372a072607232707230
private theorem box30328_29_gram778_checked : box30328_29_gram778.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram776_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram778_run (by decide +kernel)

def box30328_29_gram776 : Tree 12 := .split 3 0x82b6b0528650 0 7 (141828560338006) box30328_29_gram777 box30328_29_gram778
private theorem box30328_29_gram776_checked : box30328_29_gram776.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram775_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram776_run box30328_29_gram776_left_eq box30328_29_gram776_right_eq box30328_29_gram777_checked box30328_29_gram778_checked

private def box30328_29_gram779_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram775_right.bind (run row30328Orientation.signs 3 0x82b686506052))).map Grid.toRows)
private def box30328_29_gram779_run0 : Option (Grid 12) := box30328_29_gram779_run0Rows.map Grid.ofRows
private theorem box30328_29_gram779_run0_eq : (box30328_29_gram775_right.bind (run row30328Orientation.signs 3 0x82b686506052)) = box30328_29_gram779_run0 := by decide +kernel

private theorem box30328_29_gram779_run : box30328_29_gram775_right.bind (run row30328Orientation.signs 3 0x82b686506052) = box30328_29_gram779_run0 :=
  box30328_29_gram779_run0_eq

private def box30328_29_gram779_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram779_run0 0 0 0 7 (141828560338006) false).map Grid.toRows)
private def box30328_29_gram779_left : Option (Grid 12) := box30328_29_gram779_leftRows.map Grid.ofRows
private theorem box30328_29_gram779_left_eq : splitChild? row30328Orientation.signs box30328_29_gram779_run0 0 0 0 7 (141828560338006) false = box30328_29_gram779_left := by decide +kernel

private def box30328_29_gram779_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram779_run0 0 0 0 7 (141828560338006) true).map Grid.toRows)
private def box30328_29_gram779_right : Option (Grid 12) := box30328_29_gram779_rightRows.map Grid.ofRows
private theorem box30328_29_gram779_right_eq : splitChild? row30328Orientation.signs box30328_29_gram779_run0 0 0 0 7 (141828560338006) true = box30328_29_gram779_right := by decide +kernel

private def box30328_29_gram780_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram779_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270))).map Grid.toRows)
private def box30328_29_gram780_run0 : Option (Grid 12) := box30328_29_gram780_run0Rows.map Grid.ofRows
private theorem box30328_29_gram780_run0_eq : (box30328_29_gram779_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270)) = box30328_29_gram780_run0 := by decide +kernel

private theorem box30328_29_gram780_run : box30328_29_gram779_left.bind (run row30328Orientation.signs 9 0x763063b8b387867587308052825082303270) = box30328_29_gram780_run0 :=
  box30328_29_gram780_run0_eq

def box30328_29_gram780 : Tree 12 := .close 9 0x763063b8b387867587308052825082303270
private theorem box30328_29_gram780_checked : box30328_29_gram780.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram779_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram780_run (by decide +kernel)

private def box30328_29_gram781_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram779_right.bind (run row30328Orientation.signs 19 0x827676858675876582508730652060b8b0528052865082508230b2a672a68073a67232707230))).map Grid.toRows)
private def box30328_29_gram781_run0 : Option (Grid 12) := box30328_29_gram781_run0Rows.map Grid.ofRows
private theorem box30328_29_gram781_run0_eq : (box30328_29_gram779_right.bind (run row30328Orientation.signs 19 0x827676858675876582508730652060b8b0528052865082508230b2a672a68073a67232707230)) = box30328_29_gram781_run0 := by decide +kernel

private theorem box30328_29_gram781_run : box30328_29_gram779_right.bind (run row30328Orientation.signs 19 0x827676858675876582508730652060b8b0528052865082508230b2a672a68073a67232707230) = box30328_29_gram781_run0 :=
  box30328_29_gram781_run0_eq

def box30328_29_gram781 : Tree 12 := .close 19 0x827676858675876582508730652060b8b0528052865082508230b2a672a68073a67232707230
private theorem box30328_29_gram781_checked : box30328_29_gram781.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram779_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram781_run (by decide +kernel)

def box30328_29_gram779 : Tree 12 := .split 3 0x82b686506052 0 7 (141828560338006) box30328_29_gram780 box30328_29_gram781
private theorem box30328_29_gram779_checked : box30328_29_gram779.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram775_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram779_run box30328_29_gram779_left_eq box30328_29_gram779_right_eq box30328_29_gram780_checked box30328_29_gram781_checked

def box30328_29_gram775 : Tree 12 := .split 7 0x80738765605265b7b3a7b2a6ba75 0 5 (141828560338006) box30328_29_gram776 box30328_29_gram779
private theorem box30328_29_gram775_checked : box30328_29_gram775.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram774_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram775_run box30328_29_gram775_left_eq box30328_29_gram775_right_eq box30328_29_gram776_checked box30328_29_gram779_checked

private def box30328_29_gram782_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram774_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_29_gram782_run0 : Option (Grid 12) := box30328_29_gram782_run0Rows.map Grid.ofRows
private theorem box30328_29_gram782_run0_eq : (box30328_29_gram774_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_29_gram782_run0 := by decide +kernel

private theorem box30328_29_gram782_run : box30328_29_gram774_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_29_gram782_run0 :=
  box30328_29_gram782_run0_eq

def box30328_29_gram782 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_29_gram782_checked : box30328_29_gram782.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram774_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram782_run (by decide +kernel)

def box30328_29_gram774 : Tree 12 := .split 0 0x0 5 7 (-92350290901830) box30328_29_gram775 box30328_29_gram782
private theorem box30328_29_gram774_checked : box30328_29_gram774.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram773_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram774_run box30328_29_gram774_left_eq box30328_29_gram774_right_eq box30328_29_gram775_checked box30328_29_gram782_checked

private def box30328_29_gram783_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram773_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230))).map Grid.toRows)
private def box30328_29_gram783_run0 : Option (Grid 12) := box30328_29_gram783_run0Rows.map Grid.ofRows
private theorem box30328_29_gram783_run0_eq : (box30328_29_gram773_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230)) = box30328_29_gram783_run0 := by decide +kernel

private theorem box30328_29_gram783_run : box30328_29_gram773_right.bind (run row30328Orientation.signs 5 0x723032a7a37232707230) = box30328_29_gram783_run0 :=
  box30328_29_gram783_run0_eq

def box30328_29_gram783 : Tree 12 := .close 5 0x723032a7a37232707230
private theorem box30328_29_gram783_checked : box30328_29_gram783.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram773_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram783_run (by decide +kernel)

def box30328_29_gram773 : Tree 12 := .split 0 0x0 0 7 (164328847472839) box30328_29_gram774 box30328_29_gram783
private theorem box30328_29_gram773_checked : box30328_29_gram773.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram772_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram773_run box30328_29_gram773_left_eq box30328_29_gram773_right_eq box30328_29_gram774_checked box30328_29_gram783_checked

private def box30328_29_gram784_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram772_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052))).map Grid.toRows)
private def box30328_29_gram784_run0 : Option (Grid 12) := box30328_29_gram784_run0Rows.map Grid.ofRows
private theorem box30328_29_gram784_run0_eq : (box30328_29_gram772_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052)) = box30328_29_gram784_run0 := by decide +kernel

private theorem box30328_29_gram784_run : box30328_29_gram772_right.bind (run row30328Orientation.signs 4 0x70a3a3723270a052) = box30328_29_gram784_run0 :=
  box30328_29_gram784_run0_eq

private def box30328_29_gram784_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram784_run0 0 0 0 7 (159646874228678) false).map Grid.toRows)
private def box30328_29_gram784_left : Option (Grid 12) := box30328_29_gram784_leftRows.map Grid.ofRows
private theorem box30328_29_gram784_left_eq : splitChild? row30328Orientation.signs box30328_29_gram784_run0 0 0 0 7 (159646874228678) false = box30328_29_gram784_left := by decide +kernel

private def box30328_29_gram784_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram784_run0 0 0 0 7 (159646874228678) true).map Grid.toRows)
private def box30328_29_gram784_right : Option (Grid 12) := box30328_29_gram784_rightRows.map Grid.ofRows
private theorem box30328_29_gram784_right_eq : splitChild? row30328Orientation.signs box30328_29_gram784_run0 0 0 0 7 (159646874228678) true = box30328_29_gram784_right := by decide +kernel

private def box30328_29_gram785_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram784_left.bind (run row30328Orientation.signs 1 0x3270))).map Grid.toRows)
private def box30328_29_gram785_run0 : Option (Grid 12) := box30328_29_gram785_run0Rows.map Grid.ofRows
private theorem box30328_29_gram785_run0_eq : (box30328_29_gram784_left.bind (run row30328Orientation.signs 1 0x3270)) = box30328_29_gram785_run0 := by decide +kernel

private theorem box30328_29_gram785_run : box30328_29_gram784_left.bind (run row30328Orientation.signs 1 0x3270) = box30328_29_gram785_run0 :=
  box30328_29_gram785_run0_eq

private def box30328_29_gram785_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram785_run0 0 0 5 7 (-92350290901830) false).map Grid.toRows)
private def box30328_29_gram785_left : Option (Grid 12) := box30328_29_gram785_leftRows.map Grid.ofRows
private theorem box30328_29_gram785_left_eq : splitChild? row30328Orientation.signs box30328_29_gram785_run0 0 0 5 7 (-92350290901830) false = box30328_29_gram785_left := by decide +kernel

private def box30328_29_gram785_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram785_run0 0 0 5 7 (-92350290901830) true).map Grid.toRows)
private def box30328_29_gram785_right : Option (Grid 12) := box30328_29_gram785_rightRows.map Grid.ofRows
private theorem box30328_29_gram785_right_eq : splitChild? row30328Orientation.signs box30328_29_gram785_run0 0 0 5 7 (-92350290901830) true = box30328_29_gram785_right := by decide +kernel

private def box30328_29_gram786_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram785_left.bind (run row30328Orientation.signs 10 0x8073a8b782b686758765605265b7b3a7b2a6ba75))).map Grid.toRows)
private def box30328_29_gram786_run0 : Option (Grid 12) := box30328_29_gram786_run0Rows.map Grid.ofRows
private theorem box30328_29_gram786_run0_eq : (box30328_29_gram785_left.bind (run row30328Orientation.signs 10 0x8073a8b782b686758765605265b7b3a7b2a6ba75)) = box30328_29_gram786_run0 := by decide +kernel

private theorem box30328_29_gram786_run : box30328_29_gram785_left.bind (run row30328Orientation.signs 10 0x8073a8b782b686758765605265b7b3a7b2a6ba75) = box30328_29_gram786_run0 :=
  box30328_29_gram786_run0_eq

private def box30328_29_gram786_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram786_run0 0 0 0 5 (186829134607672) false).map Grid.toRows)
private def box30328_29_gram786_left : Option (Grid 12) := box30328_29_gram786_leftRows.map Grid.ofRows
private theorem box30328_29_gram786_left_eq : splitChild? row30328Orientation.signs box30328_29_gram786_run0 0 0 0 5 (186829134607672) false = box30328_29_gram786_left := by decide +kernel

private def box30328_29_gram786_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram786_run0 0 0 0 5 (186829134607672) true).map Grid.toRows)
private def box30328_29_gram786_right : Option (Grid 12) := box30328_29_gram786_rightRows.map Grid.ofRows
private theorem box30328_29_gram786_right_eq : splitChild? row30328Orientation.signs box30328_29_gram786_run0 0 0 0 5 (186829134607672) true = box30328_29_gram786_right := by decide +kernel

private def box30328_29_gram787_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram786_left.bind (run row30328Orientation.signs 4 0x637232a0a3726052))).map Grid.toRows)
private def box30328_29_gram787_run0 : Option (Grid 12) := box30328_29_gram787_run0Rows.map Grid.ofRows
private theorem box30328_29_gram787_run0_eq : (box30328_29_gram786_left.bind (run row30328Orientation.signs 4 0x637232a0a3726052)) = box30328_29_gram787_run0 := by decide +kernel

private theorem box30328_29_gram787_run : box30328_29_gram786_left.bind (run row30328Orientation.signs 4 0x637232a0a3726052) = box30328_29_gram787_run0 :=
  box30328_29_gram787_run0_eq

private def box30328_29_gram787_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram787_run0 0 0 0 7 (139487573715925) false).map Grid.toRows)
private def box30328_29_gram787_left : Option (Grid 12) := box30328_29_gram787_leftRows.map Grid.ofRows
private theorem box30328_29_gram787_left_eq : splitChild? row30328Orientation.signs box30328_29_gram787_run0 0 0 0 7 (139487573715925) false = box30328_29_gram787_left := by decide +kernel

private def box30328_29_gram787_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_29_gram787_run0 0 0 0 7 (139487573715925) true).map Grid.toRows)
private def box30328_29_gram787_right : Option (Grid 12) := box30328_29_gram787_rightRows.map Grid.ofRows
private theorem box30328_29_gram787_right_eq : splitChild? row30328Orientation.signs box30328_29_gram787_run0 0 0 0 7 (139487573715925) true = box30328_29_gram787_right := by decide +kernel

private def box30328_29_gram788_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram787_left.bind (run row30328Orientation.signs 24 0x60736052652063b86587b3878675876560738730652063b8b3768673607380528250823063b882b6b376867063703270))).map Grid.toRows)
private def box30328_29_gram788_run0 : Option (Grid 12) := box30328_29_gram788_run0Rows.map Grid.ofRows
private theorem box30328_29_gram788_run0_eq : (box30328_29_gram787_left.bind (run row30328Orientation.signs 24 0x60736052652063b86587b3878675876560738730652063b8b3768673607380528250823063b882b6b376867063703270)) = box30328_29_gram788_run0 := by decide +kernel

private theorem box30328_29_gram788_run : box30328_29_gram787_left.bind (run row30328Orientation.signs 24 0x60736052652063b86587b3878675876560738730652063b8b3768673607380528250823063b882b6b376867063703270) = box30328_29_gram788_run0 :=
  box30328_29_gram788_run0_eq

def box30328_29_gram788 : Tree 12 := .close 24 0x60736052652063b86587b3878675876560738730652063b8b3768673607380528250823063b882b6b376867063703270
private theorem box30328_29_gram788_checked : box30328_29_gram788.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram787_left = true :=
  Tree.checkToFrom_close_eq box30328_29_gram788_run (by decide +kernel)

private def box30328_29_gram789_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram787_right.bind (run row30328Orientation.signs 17 0x8073805287a0a860a850a83082b6805286a082508273a0738073a672a37232707230))).map Grid.toRows)
private def box30328_29_gram789_run0 : Option (Grid 12) := box30328_29_gram789_run0Rows.map Grid.ofRows
private theorem box30328_29_gram789_run0_eq : (box30328_29_gram787_right.bind (run row30328Orientation.signs 17 0x8073805287a0a860a850a83082b6805286a082508273a0738073a672a37232707230)) = box30328_29_gram789_run0 := by decide +kernel

private theorem box30328_29_gram789_run : box30328_29_gram787_right.bind (run row30328Orientation.signs 17 0x8073805287a0a860a850a83082b6805286a082508273a0738073a672a37232707230) = box30328_29_gram789_run0 :=
  box30328_29_gram789_run0_eq

def box30328_29_gram789 : Tree 12 := .close 17 0x8073805287a0a860a850a83082b6805286a082508273a0738073a672a37232707230
private theorem box30328_29_gram789_checked : box30328_29_gram789.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram787_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram789_run (by decide +kernel)

def box30328_29_gram787 : Tree 12 := .split 4 0x637232a0a3726052 0 7 (139487573715925) box30328_29_gram788 box30328_29_gram789
private theorem box30328_29_gram787_checked : box30328_29_gram787.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram786_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram787_run box30328_29_gram787_left_eq box30328_29_gram787_right_eq box30328_29_gram788_checked box30328_29_gram789_checked

private def box30328_29_gram790_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram786_right.bind (run row30328Orientation.signs 32 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6867587658073805265a082a0ba60a850873082b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a052))).map Grid.toRows)
private def box30328_29_gram790_run0 : Option (Grid 12) := box30328_29_gram790_run0Rows.map Grid.ofRows
private theorem box30328_29_gram790_run0_eq : (box30328_29_gram786_right.bind (run row30328Orientation.signs 32 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6867587658073805265a082a0ba60a850873082b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a052)) = box30328_29_gram790_run0 := by decide +kernel

private def box30328_29_gram790_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram790_run0.bind (run row30328Orientation.signs 17 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6867587658073))).map Grid.toRows)
private def box30328_29_gram790_run32 : Option (Grid 12) := box30328_29_gram790_run32Rows.map Grid.ofRows
private theorem box30328_29_gram790_run32_eq : (box30328_29_gram790_run0.bind (run row30328Orientation.signs 17 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6867587658073)) = box30328_29_gram790_run32 := by decide +kernel

private theorem box30328_29_gram790_run : box30328_29_gram786_right.bind (run row30328Orientation.signs 49 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6867587658073805265a082a0ba60a850873082b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a052) = box30328_29_gram790_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6867587658073805265a082a0ba60a850873082b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a052 box30328_29_gram790_run0_eq (box30328_29_gram790_run32_eq)

def box30328_29_gram790 : Tree 12 := .close 49 0x5280852082b68675876580736582805282a0a860a8508730a8b782b6867587658073805265a082a0ba60a850873082b687658073a0528052605286a065a082a0a8508230a8b782b6a2b5867587658073605265a0ba60b0768765605265a0b052a052
private theorem box30328_29_gram790_checked : box30328_29_gram790.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram786_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram790_run (by decide +kernel)

def box30328_29_gram786 : Tree 12 := .split 10 0x8073a8b782b686758765605265b7b3a7b2a6ba75 0 5 (186829134607672) box30328_29_gram787 box30328_29_gram790
private theorem box30328_29_gram786_checked : box30328_29_gram786.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram785_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram786_run box30328_29_gram786_left_eq box30328_29_gram786_right_eq box30328_29_gram787_checked box30328_29_gram790_checked

private def box30328_29_gram791_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram785_right.bind (run row30328Orientation.signs 2 0xb0a6ba75))).map Grid.toRows)
private def box30328_29_gram791_run0 : Option (Grid 12) := box30328_29_gram791_run0Rows.map Grid.ofRows
private theorem box30328_29_gram791_run0_eq : (box30328_29_gram785_right.bind (run row30328Orientation.signs 2 0xb0a6ba75)) = box30328_29_gram791_run0 := by decide +kernel

private theorem box30328_29_gram791_run : box30328_29_gram785_right.bind (run row30328Orientation.signs 2 0xb0a6ba75) = box30328_29_gram791_run0 :=
  box30328_29_gram791_run0_eq

def box30328_29_gram791 : Tree 12 := .close 2 0xb0a6ba75
private theorem box30328_29_gram791_checked : box30328_29_gram791.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram785_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram791_run (by decide +kernel)

def box30328_29_gram785 : Tree 12 := .split 1 0x3270 5 7 (-92350290901830) box30328_29_gram786 box30328_29_gram791
private theorem box30328_29_gram785_checked : box30328_29_gram785.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram784_left = true :=
  Tree.checkToFrom_split_eq box30328_29_gram785_run box30328_29_gram785_left_eq box30328_29_gram785_right_eq box30328_29_gram786_checked box30328_29_gram791_checked

private def box30328_29_gram792_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_29_gram784_right.bind (run row30328Orientation.signs 6 0xa32032a7a073a37232707230))).map Grid.toRows)
private def box30328_29_gram792_run0 : Option (Grid 12) := box30328_29_gram792_run0Rows.map Grid.ofRows
private theorem box30328_29_gram792_run0_eq : (box30328_29_gram784_right.bind (run row30328Orientation.signs 6 0xa32032a7a073a37232707230)) = box30328_29_gram792_run0 := by decide +kernel

private theorem box30328_29_gram792_run : box30328_29_gram784_right.bind (run row30328Orientation.signs 6 0xa32032a7a073a37232707230) = box30328_29_gram792_run0 :=
  box30328_29_gram792_run0_eq

def box30328_29_gram792 : Tree 12 := .close 6 0xa32032a7a073a37232707230
private theorem box30328_29_gram792_checked : box30328_29_gram792.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram784_right = true :=
  Tree.checkToFrom_close_eq box30328_29_gram792_run (by decide +kernel)

def box30328_29_gram784 : Tree 12 := .split 4 0x70a3a3723270a052 0 7 (159646874228678) box30328_29_gram785 box30328_29_gram792
private theorem box30328_29_gram784_checked : box30328_29_gram784.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram772_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram784_run box30328_29_gram784_left_eq box30328_29_gram784_right_eq box30328_29_gram785_checked box30328_29_gram792_checked

def box30328_29_gram772 : Tree 12 := .split 1 0x65a7 0 5 (164328847472839) box30328_29_gram773 box30328_29_gram784
theorem box30328_29_gram772_checked : box30328_29_gram772.checkToFrom row30328Orientation.signs (fun _ => false) box30328_29_gram710_right = true :=
  Tree.checkToFrom_split_eq box30328_29_gram772_run box30328_29_gram772_left_eq box30328_29_gram772_right_eq box30328_29_gram773_checked box30328_29_gram784_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
