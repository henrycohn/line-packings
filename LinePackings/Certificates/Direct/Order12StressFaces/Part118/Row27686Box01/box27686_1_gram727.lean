module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_1_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram673_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_1_gram727_run0 : Option (Grid 12) := box27686_1_gram727_run0Rows.map Grid.ofRows
private theorem box27686_1_gram727_run0_eq : (box27686_1_gram673_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_1_gram727_run0 := by decide +kernel

private theorem box27686_1_gram727_run : box27686_1_gram673_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_1_gram727_run0 :=
  box27686_1_gram727_run0_eq

private def box27686_1_gram727_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram727_run0 0 0 3 7 (82722108124927) false).map Grid.toRows)
private def box27686_1_gram727_left : Option (Grid 12) := box27686_1_gram727_leftRows.map Grid.ofRows
private theorem box27686_1_gram727_left_eq : splitChild? row27686Orientation.signs box27686_1_gram727_run0 0 0 3 7 (82722108124927) false = box27686_1_gram727_left := by decide +kernel

private def box27686_1_gram727_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram727_run0 0 0 3 7 (82722108124927) true).map Grid.toRows)
private def box27686_1_gram727_right : Option (Grid 12) := box27686_1_gram727_rightRows.map Grid.ofRows
private theorem box27686_1_gram727_right_eq : splitChild? row27686Orientation.signs box27686_1_gram727_run0 0 0 3 7 (82722108124927) true = box27686_1_gram727_right := by decide +kernel

private def box27686_1_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram727_left.bind (run row27686Orientation.signs 13 0x21a7a2732130321021a7a27332a02130a273a0313270a0727031))).map Grid.toRows)
private def box27686_1_gram728_run0 : Option (Grid 12) := box27686_1_gram728_run0Rows.map Grid.ofRows
private theorem box27686_1_gram728_run0_eq : (box27686_1_gram727_left.bind (run row27686Orientation.signs 13 0x21a7a2732130321021a7a27332a02130a273a0313270a0727031)) = box27686_1_gram728_run0 := by decide +kernel

private theorem box27686_1_gram728_run : box27686_1_gram727_left.bind (run row27686Orientation.signs 13 0x21a7a2732130321021a7a27332a02130a273a0313270a0727031) = box27686_1_gram728_run0 :=
  box27686_1_gram728_run0_eq

private def box27686_1_gram728_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram728_run0 0 0 1 7 (-40736996557810) false).map Grid.toRows)
private def box27686_1_gram728_left : Option (Grid 12) := box27686_1_gram728_leftRows.map Grid.ofRows
private theorem box27686_1_gram728_left_eq : splitChild? row27686Orientation.signs box27686_1_gram728_run0 0 0 1 7 (-40736996557810) false = box27686_1_gram728_left := by decide +kernel

private def box27686_1_gram728_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram728_run0 0 0 1 7 (-40736996557810) true).map Grid.toRows)
private def box27686_1_gram728_right : Option (Grid 12) := box27686_1_gram728_rightRows.map Grid.ofRows
private theorem box27686_1_gram728_right_eq : splitChild? row27686Orientation.signs box27686_1_gram728_run0 0 0 1 7 (-40736996557810) true = box27686_1_gram728_right := by decide +kernel

private theorem box27686_1_gram729_run : box27686_1_gram728_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram728_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram728_left

private def box27686_1_gram729_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram728_left 0 0 1 10 (171153771308737) false).map Grid.toRows)
private def box27686_1_gram729_left : Option (Grid 12) := box27686_1_gram729_leftRows.map Grid.ofRows
private theorem box27686_1_gram729_left_eq : splitChild? row27686Orientation.signs box27686_1_gram728_left 0 0 1 10 (171153771308737) false = box27686_1_gram729_left := by decide +kernel

private def box27686_1_gram729_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram728_left 0 0 1 10 (171153771308737) true).map Grid.toRows)
private def box27686_1_gram729_right : Option (Grid 12) := box27686_1_gram729_rightRows.map Grid.ofRows
private theorem box27686_1_gram729_right_eq : splitChild? row27686Orientation.signs box27686_1_gram728_left 0 0 1 10 (171153771308737) true = box27686_1_gram729_right := by decide +kernel

private def box27686_1_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram729_left.bind (run row27686Orientation.signs 21 0x21a7a2732173321021a7a2732173321021a7a273a051321021a7a27350737051321021a7a27375a13210))).map Grid.toRows)
private def box27686_1_gram730_run0 : Option (Grid 12) := box27686_1_gram730_run0Rows.map Grid.ofRows
private theorem box27686_1_gram730_run0_eq : (box27686_1_gram729_left.bind (run row27686Orientation.signs 21 0x21a7a2732173321021a7a2732173321021a7a273a051321021a7a27350737051321021a7a27375a13210)) = box27686_1_gram730_run0 := by decide +kernel

private theorem box27686_1_gram730_run : box27686_1_gram729_left.bind (run row27686Orientation.signs 21 0x21a7a2732173321021a7a2732173321021a7a273a051321021a7a27350737051321021a7a27375a13210) = box27686_1_gram730_run0 :=
  box27686_1_gram730_run0_eq

private def box27686_1_gram730_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram730_run0 0 0 3 7 (70578587032875) false).map Grid.toRows)
private def box27686_1_gram730_left : Option (Grid 12) := box27686_1_gram730_leftRows.map Grid.ofRows
private theorem box27686_1_gram730_left_eq : splitChild? row27686Orientation.signs box27686_1_gram730_run0 0 0 3 7 (70578587032875) false = box27686_1_gram730_left := by decide +kernel

private def box27686_1_gram730_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram730_run0 0 0 3 7 (70578587032875) true).map Grid.toRows)
private def box27686_1_gram730_right : Option (Grid 12) := box27686_1_gram730_rightRows.map Grid.ofRows
private theorem box27686_1_gram730_right_eq : splitChild? row27686Orientation.signs box27686_1_gram730_run0 0 0 3 7 (70578587032875) true = box27686_1_gram730_right := by decide +kernel

private def box27686_1_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram730_left.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210))).map Grid.toRows)
private def box27686_1_gram731_run0 : Option (Grid 12) := box27686_1_gram731_run0Rows.map Grid.ofRows
private theorem box27686_1_gram731_run0_eq : (box27686_1_gram730_left.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210)) = box27686_1_gram731_run0 := by decide +kernel

private theorem box27686_1_gram731_run : box27686_1_gram730_left.bind (run row27686Orientation.signs 17 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210) = box27686_1_gram731_run0 :=
  box27686_1_gram731_run0_eq

def box27686_1_gram731 : Tree 12 := .close 17 0x312032a721a7a273a372a32132a02130321032a721a7a2732173a072a37170313210
private theorem box27686_1_gram731_checked : box27686_1_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram730_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram731_run (by decide +kernel)

private def box27686_1_gram732_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram730_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210))).map Grid.toRows)
private def box27686_1_gram732_run0 : Option (Grid 12) := box27686_1_gram732_run0Rows.map Grid.ofRows
private theorem box27686_1_gram732_run0_eq : (box27686_1_gram730_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210)) = box27686_1_gram732_run0 := by decide +kernel

private theorem box27686_1_gram732_run : box27686_1_gram730_right.bind (run row27686Orientation.signs 7 0x312032a721a7a273a372a3713210) = box27686_1_gram732_run0 :=
  box27686_1_gram732_run0_eq

def box27686_1_gram732 : Tree 12 := .close 7 0x312032a721a7a273a372a3713210
private theorem box27686_1_gram732_checked : box27686_1_gram732.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram730_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram732_run (by decide +kernel)

def box27686_1_gram730 : Tree 12 := .split 21 0x21a7a2732173321021a7a2732173321021a7a273a051321021a7a27350737051321021a7a27375a13210 3 7 (70578587032875) box27686_1_gram731 box27686_1_gram732
private theorem box27686_1_gram730_checked : box27686_1_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram729_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram730_run box27686_1_gram730_left_eq box27686_1_gram730_right_eq box27686_1_gram731_checked box27686_1_gram732_checked

private def box27686_1_gram733_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram729_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210))).map Grid.toRows)
private def box27686_1_gram733_run0 : Option (Grid 12) := box27686_1_gram733_run0Rows.map Grid.ofRows
private theorem box27686_1_gram733_run0_eq : (box27686_1_gram729_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210)) = box27686_1_gram733_run0 := by decide +kernel

private theorem box27686_1_gram733_run : box27686_1_gram729_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210) = box27686_1_gram733_run0 :=
  box27686_1_gram733_run0_eq

def box27686_1_gram733 : Tree 12 := .close 6 0x312032a721a7a273a3713210
private theorem box27686_1_gram733_checked : box27686_1_gram733.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram729_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram733_run (by decide +kernel)

def box27686_1_gram729 : Tree 12 := .split 0 0x0 1 10 (171153771308737) box27686_1_gram730 box27686_1_gram733
private theorem box27686_1_gram729_checked : box27686_1_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram728_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram729_run box27686_1_gram729_left_eq box27686_1_gram729_right_eq box27686_1_gram730_checked box27686_1_gram733_checked

private def box27686_1_gram734_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram728_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210))).map Grid.toRows)
private def box27686_1_gram734_run0 : Option (Grid 12) := box27686_1_gram734_run0Rows.map Grid.ofRows
private theorem box27686_1_gram734_run0_eq : (box27686_1_gram728_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210)) = box27686_1_gram734_run0 := by decide +kernel

private theorem box27686_1_gram734_run : box27686_1_gram728_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210) = box27686_1_gram734_run0 :=
  box27686_1_gram734_run0_eq

def box27686_1_gram734 : Tree 12 := .close 6 0x312032a721a7a273a3713210
private theorem box27686_1_gram734_checked : box27686_1_gram734.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram728_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram734_run (by decide +kernel)

def box27686_1_gram728 : Tree 12 := .split 13 0x21a7a2732130321021a7a27332a02130a273a0313270a0727031 1 7 (-40736996557810) box27686_1_gram729 box27686_1_gram734
private theorem box27686_1_gram728_checked : box27686_1_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram727_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram728_run box27686_1_gram728_left_eq box27686_1_gram728_right_eq box27686_1_gram729_checked box27686_1_gram734_checked

private def box27686_1_gram735_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram727_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a3212130321021a7a273327121303210213032a7a273))).map Grid.toRows)
private def box27686_1_gram735_run0 : Option (Grid 12) := box27686_1_gram735_run0Rows.map Grid.ofRows
private theorem box27686_1_gram735_run0_eq : (box27686_1_gram727_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a3212130321021a7a273327121303210213032a7a273)) = box27686_1_gram735_run0 := by decide +kernel

private theorem box27686_1_gram735_run : box27686_1_gram727_right.bind (run row27686Orientation.signs 15 0x321021a7a273a372a3212130321021a7a273327121303210213032a7a273) = box27686_1_gram735_run0 :=
  box27686_1_gram735_run0_eq

def box27686_1_gram735 : Tree 12 := .close 15 0x321021a7a273a372a3212130321021a7a273327121303210213032a7a273
private theorem box27686_1_gram735_checked : box27686_1_gram735.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram727_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram735_run (by decide +kernel)

def box27686_1_gram727 : Tree 12 := .split 1 0xa351 3 7 (82722108124927) box27686_1_gram728 box27686_1_gram735
theorem box27686_1_gram727_checked : box27686_1_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram673_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram727_run box27686_1_gram727_left_eq box27686_1_gram727_right_eq box27686_1_gram728_checked box27686_1_gram735_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
