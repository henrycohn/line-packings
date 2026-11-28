module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box00.Bounds

/-! # Gram checks for row 27686 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_0_gram723_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram669_right.bind (run row27686Orientation.signs 1 0xa351))).map Grid.toRows)
private def box27686_0_gram723_run0 : Option (Grid 12) := box27686_0_gram723_run0Rows.map Grid.ofRows
private theorem box27686_0_gram723_run0_eq : (box27686_0_gram669_right.bind (run row27686Orientation.signs 1 0xa351)) = box27686_0_gram723_run0 := by decide +kernel

private theorem box27686_0_gram723_run : box27686_0_gram669_right.bind (run row27686Orientation.signs 1 0xa351) = box27686_0_gram723_run0 :=
  box27686_0_gram723_run0_eq

private def box27686_0_gram723_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram723_run0 0 0 3 7 (82405307794004) false).map Grid.toRows)
private def box27686_0_gram723_left : Option (Grid 12) := box27686_0_gram723_leftRows.map Grid.ofRows
private theorem box27686_0_gram723_left_eq : splitChild? row27686Orientation.signs box27686_0_gram723_run0 0 0 3 7 (82405307794004) false = box27686_0_gram723_left := by decide +kernel

private def box27686_0_gram723_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram723_run0 0 0 3 7 (82405307794004) true).map Grid.toRows)
private def box27686_0_gram723_right : Option (Grid 12) := box27686_0_gram723_rightRows.map Grid.ofRows
private theorem box27686_0_gram723_right_eq : splitChild? row27686Orientation.signs box27686_0_gram723_run0 0 0 3 7 (82405307794004) true = box27686_0_gram723_right := by decide +kernel

private def box27686_0_gram724_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram723_left.bind (run row27686Orientation.signs 9 0x21a7a273213032a0a273a0313270a0727031))).map Grid.toRows)
private def box27686_0_gram724_run0 : Option (Grid 12) := box27686_0_gram724_run0Rows.map Grid.ofRows
private theorem box27686_0_gram724_run0_eq : (box27686_0_gram723_left.bind (run row27686Orientation.signs 9 0x21a7a273213032a0a273a0313270a0727031)) = box27686_0_gram724_run0 := by decide +kernel

private theorem box27686_0_gram724_run : box27686_0_gram723_left.bind (run row27686Orientation.signs 9 0x21a7a273213032a0a273a0313270a0727031) = box27686_0_gram724_run0 :=
  box27686_0_gram724_run0_eq

private def box27686_0_gram724_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram724_run0 0 0 1 7 (-40301365950361) false).map Grid.toRows)
private def box27686_0_gram724_left : Option (Grid 12) := box27686_0_gram724_leftRows.map Grid.ofRows
private theorem box27686_0_gram724_left_eq : splitChild? row27686Orientation.signs box27686_0_gram724_run0 0 0 1 7 (-40301365950361) false = box27686_0_gram724_left := by decide +kernel

private def box27686_0_gram724_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram724_run0 0 0 1 7 (-40301365950361) true).map Grid.toRows)
private def box27686_0_gram724_right : Option (Grid 12) := box27686_0_gram724_rightRows.map Grid.ofRows
private theorem box27686_0_gram724_right_eq : splitChild? row27686Orientation.signs box27686_0_gram724_run0 0 0 1 7 (-40301365950361) true = box27686_0_gram724_right := by decide +kernel

private def box27686_0_gram725_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram724_left.bind (run row27686Orientation.signs 1 0xa371))).map Grid.toRows)
private def box27686_0_gram725_run0 : Option (Grid 12) := box27686_0_gram725_run0Rows.map Grid.ofRows
private theorem box27686_0_gram725_run0_eq : (box27686_0_gram724_left.bind (run row27686Orientation.signs 1 0xa371)) = box27686_0_gram725_run0 := by decide +kernel

private theorem box27686_0_gram725_run : box27686_0_gram724_left.bind (run row27686Orientation.signs 1 0xa371) = box27686_0_gram725_run0 :=
  box27686_0_gram725_run0_eq

private def box27686_0_gram725_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram725_run0 0 0 1 10 (170788038777288) false).map Grid.toRows)
private def box27686_0_gram725_left : Option (Grid 12) := box27686_0_gram725_leftRows.map Grid.ofRows
private theorem box27686_0_gram725_left_eq : splitChild? row27686Orientation.signs box27686_0_gram725_run0 0 0 1 10 (170788038777288) false = box27686_0_gram725_left := by decide +kernel

private def box27686_0_gram725_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram725_run0 0 0 1 10 (170788038777288) true).map Grid.toRows)
private def box27686_0_gram725_right : Option (Grid 12) := box27686_0_gram725_rightRows.map Grid.ofRows
private theorem box27686_0_gram725_right_eq : splitChild? row27686Orientation.signs box27686_0_gram725_run0 0 0 1 10 (170788038777288) true = box27686_0_gram725_right := by decide +kernel

private def box27686_0_gram726_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram725_left.bind (run row27686Orientation.signs 32 0x21a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a1))).map Grid.toRows)
private def box27686_0_gram726_run0 : Option (Grid 12) := box27686_0_gram726_run0Rows.map Grid.ofRows
private theorem box27686_0_gram726_run0_eq : (box27686_0_gram725_left.bind (run row27686Orientation.signs 32 0x21a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a1)) = box27686_0_gram726_run0 := by decide +kernel

private def box27686_0_gram726_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram726_run0.bind (run row27686Orientation.signs 22 0x21a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a273))).map Grid.toRows)
private def box27686_0_gram726_run32 : Option (Grid 12) := box27686_0_gram726_run32Rows.map Grid.ofRows
private theorem box27686_0_gram726_run32_eq : (box27686_0_gram726_run0.bind (run row27686Orientation.signs 22 0x21a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a273)) = box27686_0_gram726_run32 := by decide +kernel

private theorem box27686_0_gram726_run : box27686_0_gram725_left.bind (run row27686Orientation.signs 54 0x21a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a1) = box27686_0_gram726_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x21a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a1 box27686_0_gram726_run0_eq (box27686_0_gram726_run32_eq)

private def box27686_0_gram726_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram726_run32 0 0 3 7 (70248578464206) false).map Grid.toRows)
private def box27686_0_gram726_left : Option (Grid 12) := box27686_0_gram726_leftRows.map Grid.ofRows
private theorem box27686_0_gram726_left_eq : splitChild? row27686Orientation.signs box27686_0_gram726_run32 0 0 3 7 (70248578464206) false = box27686_0_gram726_left := by decide +kernel

private def box27686_0_gram726_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_0_gram726_run32 0 0 3 7 (70248578464206) true).map Grid.toRows)
private def box27686_0_gram726_right : Option (Grid 12) := box27686_0_gram726_rightRows.map Grid.ofRows
private theorem box27686_0_gram726_right_eq : splitChild? row27686Orientation.signs box27686_0_gram726_run32 0 0 3 7 (70248578464206) true = box27686_0_gram726_right := by decide +kernel

private def box27686_0_gram727_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram726_left.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a32132a02130321032a721a7a2732173a372a072a37170313210))).map Grid.toRows)
private def box27686_0_gram727_run0 : Option (Grid 12) := box27686_0_gram727_run0Rows.map Grid.ofRows
private theorem box27686_0_gram727_run0_eq : (box27686_0_gram726_left.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a32132a02130321032a721a7a2732173a372a072a37170313210)) = box27686_0_gram727_run0 := by decide +kernel

private theorem box27686_0_gram727_run : box27686_0_gram726_left.bind (run row27686Orientation.signs 18 0x321032a721a7a273a372a32132a02130321032a721a7a2732173a372a072a37170313210) = box27686_0_gram727_run0 :=
  box27686_0_gram727_run0_eq

def box27686_0_gram727 : Tree 12 := .close 18 0x321032a721a7a273a372a32132a02130321032a721a7a2732173a372a072a37170313210
private theorem box27686_0_gram727_checked : box27686_0_gram727.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram726_left = true :=
  Tree.checkToFrom_close_eq box27686_0_gram727_run (by decide +kernel)

private def box27686_0_gram728_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram726_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a372))).map Grid.toRows)
private def box27686_0_gram728_run0 : Option (Grid 12) := box27686_0_gram728_run0Rows.map Grid.ofRows
private theorem box27686_0_gram728_run0_eq : (box27686_0_gram726_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a372)) = box27686_0_gram728_run0 := by decide +kernel

private theorem box27686_0_gram728_run : box27686_0_gram726_right.bind (run row27686Orientation.signs 5 0x312032a721a7a273a372) = box27686_0_gram728_run0 :=
  box27686_0_gram728_run0_eq

def box27686_0_gram728 : Tree 12 := .close 5 0x312032a721a7a273a372
private theorem box27686_0_gram728_checked : box27686_0_gram728.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram726_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram728_run (by decide +kernel)

def box27686_0_gram726 : Tree 12 := .split 54 0x21a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173a372321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a2732173321021a7a273a0515031321021a7a273507353717051321021a7a27375a1 3 7 (70248578464206) box27686_0_gram727 box27686_0_gram728
private theorem box27686_0_gram726_checked : box27686_0_gram726.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram725_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram726_run box27686_0_gram726_left_eq box27686_0_gram726_right_eq box27686_0_gram727_checked box27686_0_gram728_checked

private def box27686_0_gram729_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram725_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210))).map Grid.toRows)
private def box27686_0_gram729_run0 : Option (Grid 12) := box27686_0_gram729_run0Rows.map Grid.ofRows
private theorem box27686_0_gram729_run0_eq : (box27686_0_gram725_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210)) = box27686_0_gram729_run0 := by decide +kernel

private theorem box27686_0_gram729_run : box27686_0_gram725_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210) = box27686_0_gram729_run0 :=
  box27686_0_gram729_run0_eq

def box27686_0_gram729 : Tree 12 := .close 6 0x312032a721a7a273a3713210
private theorem box27686_0_gram729_checked : box27686_0_gram729.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram725_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram729_run (by decide +kernel)

def box27686_0_gram725 : Tree 12 := .split 1 0xa371 1 10 (170788038777288) box27686_0_gram726 box27686_0_gram729
private theorem box27686_0_gram725_checked : box27686_0_gram725.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram724_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram725_run box27686_0_gram725_left_eq box27686_0_gram725_right_eq box27686_0_gram726_checked box27686_0_gram729_checked

private def box27686_0_gram730_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram724_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210))).map Grid.toRows)
private def box27686_0_gram730_run0 : Option (Grid 12) := box27686_0_gram730_run0Rows.map Grid.ofRows
private theorem box27686_0_gram730_run0_eq : (box27686_0_gram724_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210)) = box27686_0_gram730_run0 := by decide +kernel

private theorem box27686_0_gram730_run : box27686_0_gram724_right.bind (run row27686Orientation.signs 6 0x312032a721a7a273a3713210) = box27686_0_gram730_run0 :=
  box27686_0_gram730_run0_eq

def box27686_0_gram730 : Tree 12 := .close 6 0x312032a721a7a273a3713210
private theorem box27686_0_gram730_checked : box27686_0_gram730.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram724_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram730_run (by decide +kernel)

def box27686_0_gram724 : Tree 12 := .split 9 0x21a7a273213032a0a273a0313270a0727031 1 7 (-40301365950361) box27686_0_gram725 box27686_0_gram730
private theorem box27686_0_gram724_checked : box27686_0_gram724.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram723_left = true :=
  Tree.checkToFrom_split_eq box27686_0_gram724_run box27686_0_gram724_left_eq box27686_0_gram724_right_eq box27686_0_gram725_checked box27686_0_gram730_checked

private def box27686_0_gram731_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_0_gram723_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a273327121303210213032a7a273))).map Grid.toRows)
private def box27686_0_gram731_run0 : Option (Grid 12) := box27686_0_gram731_run0Rows.map Grid.ofRows
private theorem box27686_0_gram731_run0_eq : (box27686_0_gram723_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a273327121303210213032a7a273)) = box27686_0_gram731_run0 := by decide +kernel

private theorem box27686_0_gram731_run : box27686_0_gram723_right.bind (run row27686Orientation.signs 14 0x321021a7a273a3722130321021a7a273327121303210213032a7a273) = box27686_0_gram731_run0 :=
  box27686_0_gram731_run0_eq

def box27686_0_gram731 : Tree 12 := .close 14 0x321021a7a273a3722130321021a7a273327121303210213032a7a273
private theorem box27686_0_gram731_checked : box27686_0_gram731.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram723_right = true :=
  Tree.checkToFrom_close_eq box27686_0_gram731_run (by decide +kernel)

def box27686_0_gram723 : Tree 12 := .split 1 0xa351 3 7 (82405307794004) box27686_0_gram724 box27686_0_gram731
theorem box27686_0_gram723_checked : box27686_0_gram723.checkToFrom row27686Orientation.signs (fun _ => false) box27686_0_gram669_right = true :=
  Tree.checkToFrom_split_eq box27686_0_gram723_run box27686_0_gram723_left_eq box27686_0_gram723_right_eq box27686_0_gram724_checked box27686_0_gram731_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
