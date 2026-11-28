module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part123.Row27919Box02.Bounds

/-! # Gram checks for row 27919 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27919_2_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram26_right.bind (run row27919Orientation.signs 1 0xb753))).map Grid.toRows)
private def box27919_2_gram106_run0 : Option (Grid 12) := box27919_2_gram106_run0Rows.map Grid.ofRows
private theorem box27919_2_gram106_run0_eq : (box27919_2_gram26_right.bind (run row27919Orientation.signs 1 0xb753)) = box27919_2_gram106_run0 := by decide +kernel

private theorem box27919_2_gram106_run : box27919_2_gram26_right.bind (run row27919Orientation.signs 1 0xb753) = box27919_2_gram106_run0 :=
  box27919_2_gram106_run0_eq

private def box27919_2_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram106_run0 0 0 1 7 (-63039195157743) false).map Grid.toRows)
private def box27919_2_gram106_left : Option (Grid 12) := box27919_2_gram106_leftRows.map Grid.ofRows
private theorem box27919_2_gram106_left_eq : splitChild? row27919Orientation.signs box27919_2_gram106_run0 0 0 1 7 (-63039195157743) false = box27919_2_gram106_left := by decide +kernel

private def box27919_2_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram106_run0 0 0 1 7 (-63039195157743) true).map Grid.toRows)
private def box27919_2_gram106_right : Option (Grid 12) := box27919_2_gram106_rightRows.map Grid.ofRows
private theorem box27919_2_gram106_right_eq : splitChild? row27919Orientation.signs box27919_2_gram106_run0 0 0 1 7 (-63039195157743) true = box27919_2_gram106_right := by decide +kernel

private def box27919_2_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram106_left.bind (run row27919Orientation.signs 14 0x32109875978398539753732121303210827185412130321054713271))).map Grid.toRows)
private def box27919_2_gram107_run0 : Option (Grid 12) := box27919_2_gram107_run0Rows.map Grid.ofRows
private theorem box27919_2_gram107_run0_eq : (box27919_2_gram106_left.bind (run row27919Orientation.signs 14 0x32109875978398539753732121303210827185412130321054713271)) = box27919_2_gram107_run0 := by decide +kernel

private theorem box27919_2_gram107_run : box27919_2_gram106_left.bind (run row27919Orientation.signs 14 0x32109875978398539753732121303210827185412130321054713271) = box27919_2_gram107_run0 :=
  box27919_2_gram107_run0_eq

private def box27919_2_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram107_run0 0 0 1 7 (-84160236720769) false).map Grid.toRows)
private def box27919_2_gram107_left : Option (Grid 12) := box27919_2_gram107_leftRows.map Grid.ofRows
private theorem box27919_2_gram107_left_eq : splitChild? row27919Orientation.signs box27919_2_gram107_run0 0 0 1 7 (-84160236720769) false = box27919_2_gram107_left := by decide +kernel

private def box27919_2_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram107_run0 0 0 1 7 (-84160236720769) true).map Grid.toRows)
private def box27919_2_gram107_right : Option (Grid 12) := box27919_2_gram107_rightRows.map Grid.ofRows
private theorem box27919_2_gram107_right_eq : splitChild? row27919Orientation.signs box27919_2_gram107_run0 0 0 1 7 (-84160236720769) true = box27919_2_gram107_right := by decide +kernel

private def box27919_2_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram107_left.bind (run row27919Orientation.signs 1 0x3271))).map Grid.toRows)
private def box27919_2_gram108_run0 : Option (Grid 12) := box27919_2_gram108_run0Rows.map Grid.ofRows
private theorem box27919_2_gram108_run0_eq : (box27919_2_gram107_left.bind (run row27919Orientation.signs 1 0x3271)) = box27919_2_gram108_run0 := by decide +kernel

private theorem box27919_2_gram108_run : box27919_2_gram107_left.bind (run row27919Orientation.signs 1 0x3271) = box27919_2_gram108_run0 :=
  box27919_2_gram108_run0_eq

def box27919_2_gram108 : Tree 12 := .close 1 0x3271
private theorem box27919_2_gram108_checked : box27919_2_gram108.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram107_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram108_run (by decide +kernel)

private def box27919_2_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram107_right.bind (run row27919Orientation.signs 1 0x9783))).map Grid.toRows)
private def box27919_2_gram109_run0 : Option (Grid 12) := box27919_2_gram109_run0Rows.map Grid.ofRows
private theorem box27919_2_gram109_run0_eq : (box27919_2_gram107_right.bind (run row27919Orientation.signs 1 0x9783)) = box27919_2_gram109_run0 := by decide +kernel

private theorem box27919_2_gram109_run : box27919_2_gram107_right.bind (run row27919Orientation.signs 1 0x9783) = box27919_2_gram109_run0 :=
  box27919_2_gram109_run0_eq

private def box27919_2_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram109_run0 0 0 3 7 (130131801799844) false).map Grid.toRows)
private def box27919_2_gram109_left : Option (Grid 12) := box27919_2_gram109_leftRows.map Grid.ofRows
private theorem box27919_2_gram109_left_eq : splitChild? row27919Orientation.signs box27919_2_gram109_run0 0 0 3 7 (130131801799844) false = box27919_2_gram109_left := by decide +kernel

private def box27919_2_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27919Orientation.signs box27919_2_gram109_run0 0 0 3 7 (130131801799844) true).map Grid.toRows)
private def box27919_2_gram109_right : Option (Grid 12) := box27919_2_gram109_rightRows.map Grid.ofRows
private theorem box27919_2_gram109_right_eq : splitChild? row27919Orientation.signs box27919_2_gram109_run0 0 0 3 7 (130131801799844) true = box27919_2_gram109_right := by decide +kernel

private def box27919_2_gram110_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram109_left.bind (run row27919Orientation.signs 18 0x21b6b175b75361826152b281b397b175618481939173b7536582b3979175978398738273))).map Grid.toRows)
private def box27919_2_gram110_run0 : Option (Grid 12) := box27919_2_gram110_run0Rows.map Grid.ofRows
private theorem box27919_2_gram110_run0_eq : (box27919_2_gram109_left.bind (run row27919Orientation.signs 18 0x21b6b175b75361826152b281b397b175618481939173b7536582b3979175978398738273)) = box27919_2_gram110_run0 := by decide +kernel

private theorem box27919_2_gram110_run : box27919_2_gram109_left.bind (run row27919Orientation.signs 18 0x21b6b175b75361826152b281b397b175618481939173b7536582b3979175978398738273) = box27919_2_gram110_run0 :=
  box27919_2_gram110_run0_eq

def box27919_2_gram110 : Tree 12 := .close 18 0x21b6b175b75361826152b281b397b175618481939173b7536582b3979175978398738273
private theorem box27919_2_gram110_checked : box27919_2_gram110.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram109_left = true :=
  Tree.checkToFrom_close_eq box27919_2_gram110_run (by decide +kernel)

private def box27919_2_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram109_right.bind (run row27919Orientation.signs 3 0x321021733271))).map Grid.toRows)
private def box27919_2_gram111_run0 : Option (Grid 12) := box27919_2_gram111_run0Rows.map Grid.ofRows
private theorem box27919_2_gram111_run0_eq : (box27919_2_gram109_right.bind (run row27919Orientation.signs 3 0x321021733271)) = box27919_2_gram111_run0 := by decide +kernel

private theorem box27919_2_gram111_run : box27919_2_gram109_right.bind (run row27919Orientation.signs 3 0x321021733271) = box27919_2_gram111_run0 :=
  box27919_2_gram111_run0_eq

def box27919_2_gram111 : Tree 12 := .close 3 0x321021733271
private theorem box27919_2_gram111_checked : box27919_2_gram111.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram109_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram111_run (by decide +kernel)

def box27919_2_gram109 : Tree 12 := .split 1 0x9783 3 7 (130131801799844) box27919_2_gram110 box27919_2_gram111
private theorem box27919_2_gram109_checked : box27919_2_gram109.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram107_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram109_run box27919_2_gram109_left_eq box27919_2_gram109_right_eq box27919_2_gram110_checked box27919_2_gram111_checked

def box27919_2_gram107 : Tree 12 := .split 14 0x32109875978398539753732121303210827185412130321054713271 1 7 (-84160236720769) box27919_2_gram108 box27919_2_gram109
private theorem box27919_2_gram107_checked : box27919_2_gram107.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram106_left = true :=
  Tree.checkToFrom_split_eq box27919_2_gram107_run box27919_2_gram107_left_eq box27919_2_gram107_right_eq box27919_2_gram108_checked box27919_2_gram109_checked

private def box27919_2_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram106_right.bind (run row27919Orientation.signs 32 0x40755074708340835043806282716021435021303210618243718271327173215021213032106175715465828571547182712130321071545471327121303210715454717154547132718541215071545471))).map Grid.toRows)
private def box27919_2_gram112_run0 : Option (Grid 12) := box27919_2_gram112_run0Rows.map Grid.ofRows
private theorem box27919_2_gram112_run0_eq : (box27919_2_gram106_right.bind (run row27919Orientation.signs 32 0x40755074708340835043806282716021435021303210618243718271327173215021213032106175715465828571547182712130321071545471327121303210715454717154547132718541215071545471)) = box27919_2_gram112_run0 := by decide +kernel

private def box27919_2_gram112_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27919_2_gram112_run0.bind (run row27919Orientation.signs 9 0x407550747083408350438062827160214350))).map Grid.toRows)
private def box27919_2_gram112_run32 : Option (Grid 12) := box27919_2_gram112_run32Rows.map Grid.ofRows
private theorem box27919_2_gram112_run32_eq : (box27919_2_gram112_run0.bind (run row27919Orientation.signs 9 0x407550747083408350438062827160214350)) = box27919_2_gram112_run32 := by decide +kernel

private theorem box27919_2_gram112_run : box27919_2_gram106_right.bind (run row27919Orientation.signs 41 0x40755074708340835043806282716021435021303210618243718271327173215021213032106175715465828571547182712130321071545471327121303210715454717154547132718541215071545471) = box27919_2_gram112_run32 :=
  run_from_eq row27919Orientation.signs 32 9 0x40755074708340835043806282716021435021303210618243718271327173215021213032106175715465828571547182712130321071545471327121303210715454717154547132718541215071545471 box27919_2_gram112_run0_eq (box27919_2_gram112_run32_eq)

def box27919_2_gram112 : Tree 12 := .close 41 0x40755074708340835043806282716021435021303210618243718271327173215021213032106175715465828571547182712130321071545471327121303210715454717154547132718541215071545471
private theorem box27919_2_gram112_checked : box27919_2_gram112.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram106_right = true :=
  Tree.checkToFrom_close_eq box27919_2_gram112_run (by decide +kernel)

def box27919_2_gram106 : Tree 12 := .split 1 0xb753 1 7 (-63039195157743) box27919_2_gram107 box27919_2_gram112
theorem box27919_2_gram106_checked : box27919_2_gram106.checkToFrom row27919Orientation.signs (fun _ => false) box27919_2_gram26_right = true :=
  Tree.checkToFrom_split_eq box27919_2_gram106_run box27919_2_gram106_left_eq box27919_2_gram106_right_eq box27919_2_gram107_checked box27919_2_gram112_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
