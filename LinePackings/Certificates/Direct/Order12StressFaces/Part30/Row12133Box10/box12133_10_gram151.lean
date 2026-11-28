module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box10.Bounds

/-! # Gram checks for row 12133 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_10_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram141_right.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_10_gram151_run0 : Option (Grid 12) := box12133_10_gram151_run0Rows.map Grid.ofRows
private theorem box12133_10_gram151_run0_eq : (box12133_10_gram141_right.bind (run row12133Orientation.signs 1 0xb498)) = box12133_10_gram151_run0 := by decide +kernel

private theorem box12133_10_gram151_run : box12133_10_gram141_right.bind (run row12133Orientation.signs 1 0xb498) = box12133_10_gram151_run0 :=
  box12133_10_gram151_run0_eq

private def box12133_10_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram151_run0 0 0 1 10 (47336463770565) false).map Grid.toRows)
private def box12133_10_gram151_left : Option (Grid 12) := box12133_10_gram151_leftRows.map Grid.ofRows
private theorem box12133_10_gram151_left_eq : splitChild? row12133Orientation.signs box12133_10_gram151_run0 0 0 1 10 (47336463770565) false = box12133_10_gram151_left := by decide +kernel

private def box12133_10_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram151_run0 0 0 1 10 (47336463770565) true).map Grid.toRows)
private def box12133_10_gram151_right : Option (Grid 12) := box12133_10_gram151_rightRows.map Grid.ofRows
private theorem box12133_10_gram151_right_eq : splitChild? row12133Orientation.signs box12133_10_gram151_run0 0 0 1 10 (47336463770565) true = box12133_10_gram151_right := by decide +kernel

private def box12133_10_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram151_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_10_gram152_run0 : Option (Grid 12) := box12133_10_gram152_run0Rows.map Grid.ofRows
private theorem box12133_10_gram152_run0_eq : (box12133_10_gram151_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_10_gram152_run0 := by decide +kernel

private theorem box12133_10_gram152_run : box12133_10_gram151_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_10_gram152_run0 :=
  box12133_10_gram152_run0_eq

private def box12133_10_gram152_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram152_run0 0 0 1 8 (185444990900470) false).map Grid.toRows)
private def box12133_10_gram152_left : Option (Grid 12) := box12133_10_gram152_leftRows.map Grid.ofRows
private theorem box12133_10_gram152_left_eq : splitChild? row12133Orientation.signs box12133_10_gram152_run0 0 0 1 8 (185444990900470) false = box12133_10_gram152_left := by decide +kernel

private def box12133_10_gram152_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram152_run0 0 0 1 8 (185444990900470) true).map Grid.toRows)
private def box12133_10_gram152_right : Option (Grid 12) := box12133_10_gram152_rightRows.map Grid.ofRows
private theorem box12133_10_gram152_right_eq : splitChild? row12133Orientation.signs box12133_10_gram152_run0 0 0 1 8 (185444990900470) true = box12133_10_gram152_right := by decide +kernel

private def box12133_10_gram153_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram152_left.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_10_gram153_run0 : Option (Grid 12) := box12133_10_gram153_run0Rows.map Grid.ofRows
private theorem box12133_10_gram153_run0_eq : (box12133_10_gram152_left.bind (run row12133Orientation.signs 1 0x8031)) = box12133_10_gram153_run0 := by decide +kernel

private theorem box12133_10_gram153_run : box12133_10_gram152_left.bind (run row12133Orientation.signs 1 0x8031) = box12133_10_gram153_run0 :=
  box12133_10_gram153_run0_eq

private def box12133_10_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram153_run0 0 0 4 8 (83483855453617) false).map Grid.toRows)
private def box12133_10_gram153_left : Option (Grid 12) := box12133_10_gram153_leftRows.map Grid.ofRows
private theorem box12133_10_gram153_left_eq : splitChild? row12133Orientation.signs box12133_10_gram153_run0 0 0 4 8 (83483855453617) false = box12133_10_gram153_left := by decide +kernel

private def box12133_10_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram153_run0 0 0 4 8 (83483855453617) true).map Grid.toRows)
private def box12133_10_gram153_right : Option (Grid 12) := box12133_10_gram153_rightRows.map Grid.ofRows
private theorem box12133_10_gram153_right_eq : splitChild? row12133Orientation.signs box12133_10_gram153_run0 0 0 4 8 (83483855453617) true = box12133_10_gram153_right := by decide +kernel

private def box12133_10_gram154_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram153_left.bind (run row12133Orientation.signs 15 0x5183b5805398b3849384b04343b1b731ba84b384b184b498b19843814081))).map Grid.toRows)
private def box12133_10_gram154_run0 : Option (Grid 12) := box12133_10_gram154_run0Rows.map Grid.ofRows
private theorem box12133_10_gram154_run0_eq : (box12133_10_gram153_left.bind (run row12133Orientation.signs 15 0x5183b5805398b3849384b04343b1b731ba84b384b184b498b19843814081)) = box12133_10_gram154_run0 := by decide +kernel

private theorem box12133_10_gram154_run : box12133_10_gram153_left.bind (run row12133Orientation.signs 15 0x5183b5805398b3849384b04343b1b731ba84b384b184b498b19843814081) = box12133_10_gram154_run0 :=
  box12133_10_gram154_run0_eq

private def box12133_10_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram154_run0 0 0 1 10 (35871091317407) false).map Grid.toRows)
private def box12133_10_gram154_left : Option (Grid 12) := box12133_10_gram154_leftRows.map Grid.ofRows
private theorem box12133_10_gram154_left_eq : splitChild? row12133Orientation.signs box12133_10_gram154_run0 0 0 1 10 (35871091317407) false = box12133_10_gram154_left := by decide +kernel

private def box12133_10_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram154_run0 0 0 1 10 (35871091317407) true).map Grid.toRows)
private def box12133_10_gram154_right : Option (Grid 12) := box12133_10_gram154_rightRows.map Grid.ofRows
private theorem box12133_10_gram154_right_eq : splitChild? row12133Orientation.signs box12133_10_gram154_run0 0 0 1 10 (35871091317407) true = box12133_10_gram154_right := by decide +kernel

private def box12133_10_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram154_left.bind (run row12133Orientation.signs 7 0xa3b487b3b7a142a1ba71ba51ba41))).map Grid.toRows)
private def box12133_10_gram155_run0 : Option (Grid 12) := box12133_10_gram155_run0Rows.map Grid.ofRows
private theorem box12133_10_gram155_run0_eq : (box12133_10_gram154_left.bind (run row12133Orientation.signs 7 0xa3b487b3b7a142a1ba71ba51ba41)) = box12133_10_gram155_run0 := by decide +kernel

private theorem box12133_10_gram155_run : box12133_10_gram154_left.bind (run row12133Orientation.signs 7 0xa3b487b3b7a142a1ba71ba51ba41) = box12133_10_gram155_run0 :=
  box12133_10_gram155_run0_eq

private def box12133_10_gram155_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram155_run0 0 0 1 8 (174241647293318) false).map Grid.toRows)
private def box12133_10_gram155_left : Option (Grid 12) := box12133_10_gram155_leftRows.map Grid.ofRows
private theorem box12133_10_gram155_left_eq : splitChild? row12133Orientation.signs box12133_10_gram155_run0 0 0 1 8 (174241647293318) false = box12133_10_gram155_left := by decide +kernel

private def box12133_10_gram155_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram155_run0 0 0 1 8 (174241647293318) true).map Grid.toRows)
private def box12133_10_gram155_right : Option (Grid 12) := box12133_10_gram155_rightRows.map Grid.ofRows
private theorem box12133_10_gram155_right_eq : splitChild? row12133Orientation.signs box12133_10_gram155_run0 0 0 1 8 (174241647293318) true = box12133_10_gram155_right := by decide +kernel

private def box12133_10_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram155_left.bind (run row12133Orientation.signs 18 0x40b8b07660b37083b7a187a1a871ba51b731b1989184b08487a3a3b14081a871a8418031))).map Grid.toRows)
private def box12133_10_gram156_run0 : Option (Grid 12) := box12133_10_gram156_run0Rows.map Grid.ofRows
private theorem box12133_10_gram156_run0_eq : (box12133_10_gram155_left.bind (run row12133Orientation.signs 18 0x40b8b07660b37083b7a187a1a871ba51b731b1989184b08487a3a3b14081a871a8418031)) = box12133_10_gram156_run0 := by decide +kernel

private theorem box12133_10_gram156_run : box12133_10_gram155_left.bind (run row12133Orientation.signs 18 0x40b8b07660b37083b7a187a1a871ba51b731b1989184b08487a3a3b14081a871a8418031) = box12133_10_gram156_run0 :=
  box12133_10_gram156_run0_eq

def box12133_10_gram156 : Tree 12 := .close 18 0x40b8b07660b37083b7a187a1a871ba51b731b1989184b08487a3a3b14081a871a8418031
private theorem box12133_10_gram156_checked : box12133_10_gram156.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram155_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram156_run (by decide +kernel)

private def box12133_10_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram155_right.bind (run row12133Orientation.signs 21 0xb0626032b23121303210b08421b332402140421042b33240213042b332404210403143b1b18440818031))).map Grid.toRows)
private def box12133_10_gram157_run0 : Option (Grid 12) := box12133_10_gram157_run0Rows.map Grid.ofRows
private theorem box12133_10_gram157_run0_eq : (box12133_10_gram155_right.bind (run row12133Orientation.signs 21 0xb0626032b23121303210b08421b332402140421042b33240213042b332404210403143b1b18440818031)) = box12133_10_gram157_run0 := by decide +kernel

private theorem box12133_10_gram157_run : box12133_10_gram155_right.bind (run row12133Orientation.signs 21 0xb0626032b23121303210b08421b332402140421042b33240213042b332404210403143b1b18440818031) = box12133_10_gram157_run0 :=
  box12133_10_gram157_run0_eq

def box12133_10_gram157 : Tree 12 := .close 21 0xb0626032b23121303210b08421b332402140421042b33240213042b332404210403143b1b18440818031
private theorem box12133_10_gram157_checked : box12133_10_gram157.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram155_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram157_run (by decide +kernel)

def box12133_10_gram155 : Tree 12 := .split 7 0xa3b487b3b7a142a1ba71ba51ba41 1 8 (174241647293318) box12133_10_gram156 box12133_10_gram157
private theorem box12133_10_gram155_checked : box12133_10_gram155.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram154_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram155_run box12133_10_gram155_left_eq box12133_10_gram155_right_eq box12133_10_gram156_checked box12133_10_gram157_checked

private def box12133_10_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram154_right.bind (run row12133Orientation.signs 19 0x51a454b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba85b5a151a454b8b5a1ba85ba84a841))).map Grid.toRows)
private def box12133_10_gram158_run0 : Option (Grid 12) := box12133_10_gram158_run0Rows.map Grid.ofRows
private theorem box12133_10_gram158_run0_eq : (box12133_10_gram154_right.bind (run row12133Orientation.signs 19 0x51a454b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba85b5a151a454b8b5a1ba85ba84a841)) = box12133_10_gram158_run0 := by decide +kernel

private theorem box12133_10_gram158_run : box12133_10_gram154_right.bind (run row12133Orientation.signs 19 0x51a454b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba85b5a151a454b8b5a1ba85ba84a841) = box12133_10_gram158_run0 :=
  box12133_10_gram158_run0_eq

private def box12133_10_gram158_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram158_run0 0 0 1 8 (174241647293318) false).map Grid.toRows)
private def box12133_10_gram158_left : Option (Grid 12) := box12133_10_gram158_leftRows.map Grid.ofRows
private theorem box12133_10_gram158_left_eq : splitChild? row12133Orientation.signs box12133_10_gram158_run0 0 0 1 8 (174241647293318) false = box12133_10_gram158_left := by decide +kernel

private def box12133_10_gram158_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram158_run0 0 0 1 8 (174241647293318) true).map Grid.toRows)
private def box12133_10_gram158_right : Option (Grid 12) := box12133_10_gram158_rightRows.map Grid.ofRows
private theorem box12133_10_gram158_right_eq : splitChild? row12133Orientation.signs box12133_10_gram158_run0 0 0 1 8 (174241647293318) true = box12133_10_gram158_right := by decide +kernel

private def box12133_10_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram158_left.bind (run row12133Orientation.signs 21 0x40b8b07670b36072b7a1b731b19872b6ba859184b08470b3b043b7a1b2a143814081ba51a251a8418031))).map Grid.toRows)
private def box12133_10_gram159_run0 : Option (Grid 12) := box12133_10_gram159_run0Rows.map Grid.ofRows
private theorem box12133_10_gram159_run0_eq : (box12133_10_gram158_left.bind (run row12133Orientation.signs 21 0x40b8b07670b36072b7a1b731b19872b6ba859184b08470b3b043b7a1b2a143814081ba51a251a8418031)) = box12133_10_gram159_run0 := by decide +kernel

private theorem box12133_10_gram159_run : box12133_10_gram158_left.bind (run row12133Orientation.signs 21 0x40b8b07670b36072b7a1b731b19872b6ba859184b08470b3b043b7a1b2a143814081ba51a251a8418031) = box12133_10_gram159_run0 :=
  box12133_10_gram159_run0_eq

def box12133_10_gram159 : Tree 12 := .close 21 0x40b8b07670b36072b7a1b731b19872b6ba859184b08470b3b043b7a1b2a143814081ba51a251a8418031
private theorem box12133_10_gram159_checked : box12133_10_gram159.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram158_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram159_run (by decide +kernel)

private def box12133_10_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram158_right.bind (run row12133Orientation.signs 32 0x60b26072b2a172a1a271a2512130321021b772b6b7a6ba85a8b451a470b3b04343b1b7a1b2a1a251ba41403154b8b198a6b7ba85ba84b38491845183b5a143814081a841))).map Grid.toRows)
private def box12133_10_gram160_run0 : Option (Grid 12) := box12133_10_gram160_run0Rows.map Grid.ofRows
private theorem box12133_10_gram160_run0_eq : (box12133_10_gram158_right.bind (run row12133Orientation.signs 32 0x60b26072b2a172a1a271a2512130321021b772b6b7a6ba85a8b451a470b3b04343b1b7a1b2a1a251ba41403154b8b198a6b7ba85ba84b38491845183b5a143814081a841)) = box12133_10_gram160_run0 := by decide +kernel

private def box12133_10_gram160_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram160_run0.bind (run row12133Orientation.signs 2 0x60b26072))).map Grid.toRows)
private def box12133_10_gram160_run32 : Option (Grid 12) := box12133_10_gram160_run32Rows.map Grid.ofRows
private theorem box12133_10_gram160_run32_eq : (box12133_10_gram160_run0.bind (run row12133Orientation.signs 2 0x60b26072)) = box12133_10_gram160_run32 := by decide +kernel

private theorem box12133_10_gram160_run : box12133_10_gram158_right.bind (run row12133Orientation.signs 34 0x60b26072b2a172a1a271a2512130321021b772b6b7a6ba85a8b451a470b3b04343b1b7a1b2a1a251ba41403154b8b198a6b7ba85ba84b38491845183b5a143814081a841) = box12133_10_gram160_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0x60b26072b2a172a1a271a2512130321021b772b6b7a6ba85a8b451a470b3b04343b1b7a1b2a1a251ba41403154b8b198a6b7ba85ba84b38491845183b5a143814081a841 box12133_10_gram160_run0_eq (box12133_10_gram160_run32_eq)

def box12133_10_gram160 : Tree 12 := .close 34 0x60b26072b2a172a1a271a2512130321021b772b6b7a6ba85a8b451a470b3b04343b1b7a1b2a1a251ba41403154b8b198a6b7ba85ba84b38491845183b5a143814081a841
private theorem box12133_10_gram160_checked : box12133_10_gram160.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram158_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram160_run (by decide +kernel)

def box12133_10_gram158 : Tree 12 := .split 19 0x51a454b8b5a1ba5151a454b8b5a1ba5151a454b8b5a1ba85b5a151a454b8b5a1ba85ba84a841 1 8 (174241647293318) box12133_10_gram159 box12133_10_gram160
private theorem box12133_10_gram158_checked : box12133_10_gram158.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram154_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram158_run box12133_10_gram158_left_eq box12133_10_gram158_right_eq box12133_10_gram159_checked box12133_10_gram160_checked

def box12133_10_gram154 : Tree 12 := .split 15 0x5183b5805398b3849384b04343b1b731ba84b384b184b498b19843814081 1 10 (35871091317407) box12133_10_gram155 box12133_10_gram158
private theorem box12133_10_gram154_checked : box12133_10_gram154.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram153_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram154_run box12133_10_gram154_left_eq box12133_10_gram154_right_eq box12133_10_gram155_checked box12133_10_gram158_checked

private def box12133_10_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram153_right.bind (run row12133Orientation.signs 30 0xba51a6b787b45183b04343b1b7a1ba515398b3849384518343b1b5805398b3849384b08474b143b1ba71ba41b731b498b198ba84b384918443814081))).map Grid.toRows)
private def box12133_10_gram161_run0 : Option (Grid 12) := box12133_10_gram161_run0Rows.map Grid.ofRows
private theorem box12133_10_gram161_run0_eq : (box12133_10_gram153_right.bind (run row12133Orientation.signs 30 0xba51a6b787b45183b04343b1b7a1ba515398b3849384518343b1b5805398b3849384b08474b143b1ba71ba41b731b498b198ba84b384918443814081)) = box12133_10_gram161_run0 := by decide +kernel

private theorem box12133_10_gram161_run : box12133_10_gram153_right.bind (run row12133Orientation.signs 30 0xba51a6b787b45183b04343b1b7a1ba515398b3849384518343b1b5805398b3849384b08474b143b1ba71ba41b731b498b198ba84b384918443814081) = box12133_10_gram161_run0 :=
  box12133_10_gram161_run0_eq

private def box12133_10_gram161_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram161_run0 0 0 1 10 (35871091317407) false).map Grid.toRows)
private def box12133_10_gram161_left : Option (Grid 12) := box12133_10_gram161_leftRows.map Grid.ofRows
private theorem box12133_10_gram161_left_eq : splitChild? row12133Orientation.signs box12133_10_gram161_run0 0 0 1 10 (35871091317407) false = box12133_10_gram161_left := by decide +kernel

private def box12133_10_gram161_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram161_run0 0 0 1 10 (35871091317407) true).map Grid.toRows)
private def box12133_10_gram161_right : Option (Grid 12) := box12133_10_gram161_rightRows.map Grid.ofRows
private theorem box12133_10_gram161_right_eq : splitChild? row12133Orientation.signs box12133_10_gram161_run0 0 0 1 10 (35871091317407) true = box12133_10_gram161_right := by decide +kernel

private def box12133_10_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram161_left.bind (run row12133Orientation.signs 31 0x60b26072b0626032b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a1b5a175a1a871b271ba51518772b67083b7a187a175a1b2a1ba71a871a841))).map Grid.toRows)
private def box12133_10_gram162_run0 : Option (Grid 12) := box12133_10_gram162_run0Rows.map Grid.ofRows
private theorem box12133_10_gram162_run0_eq : (box12133_10_gram161_left.bind (run row12133Orientation.signs 31 0x60b26072b0626032b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a1b5a175a1a871b271ba51518772b67083b7a187a175a1b2a1ba71a871a841)) = box12133_10_gram162_run0 := by decide +kernel

private theorem box12133_10_gram162_run : box12133_10_gram161_left.bind (run row12133Orientation.signs 31 0x60b26072b0626032b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a1b5a175a1a871b271ba51518772b67083b7a187a175a1b2a1ba71a871a841) = box12133_10_gram162_run0 :=
  box12133_10_gram162_run0_eq

def box12133_10_gram162 : Tree 12 := .close 31 0x60b26072b0626032b2a1ba71a2512130321021b7518772b6b7a6ba85ba84b7a1b5a175a1a871b271ba51518772b67083b7a187a175a1b2a1ba71a871a841
private theorem box12133_10_gram162_checked : box12133_10_gram162.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram161_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram162_run (by decide +kernel)

private def box12133_10_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram161_right.bind (run row12133Orientation.signs 32 0xb043b06243b140b1b2312140b1302130321021b7b08442b340b36072b062b231b7212130321072b66072b2312130321021b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841))).map Grid.toRows)
private def box12133_10_gram163_run0 : Option (Grid 12) := box12133_10_gram163_run0Rows.map Grid.ofRows
private theorem box12133_10_gram163_run0_eq : (box12133_10_gram161_right.bind (run row12133Orientation.signs 32 0xb043b06243b140b1b2312140b1302130321021b7b08442b340b36072b062b231b7212130321072b66072b2312130321021b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841)) = box12133_10_gram163_run0 := by decide +kernel

private def box12133_10_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram163_run0.bind (run row12133Orientation.signs 11 0xb043b06243b140b1b2312140b1302130321021b7b084))).map Grid.toRows)
private def box12133_10_gram163_run32 : Option (Grid 12) := box12133_10_gram163_run32Rows.map Grid.ofRows
private theorem box12133_10_gram163_run32_eq : (box12133_10_gram163_run0.bind (run row12133Orientation.signs 11 0xb043b06243b140b1b2312140b1302130321021b7b084)) = box12133_10_gram163_run32 := by decide +kernel

private theorem box12133_10_gram163_run : box12133_10_gram161_right.bind (run row12133Orientation.signs 43 0xb043b06243b140b1b2312140b1302130321021b7b08442b340b36072b062b231b7212130321072b66072b2312130321021b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841) = box12133_10_gram163_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0xb043b06243b140b1b2312140b1302130321021b7b08442b340b36072b062b231b7212130321072b66072b2312130321021b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841 box12133_10_gram163_run0_eq (box12133_10_gram163_run32_eq)

def box12133_10_gram163 : Tree 12 := .close 43 0xb043b06243b140b1b2312140b1302130321021b7b08442b340b36072b062b231b7212130321072b66072b2312130321021b772b6b7a6b271a6b772b6b7a670b3b7a1b271a6b772b6b7a6ba85b7a1b5a1b2a1ba41a841
private theorem box12133_10_gram163_checked : box12133_10_gram163.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram161_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram163_run (by decide +kernel)

def box12133_10_gram161 : Tree 12 := .split 30 0xba51a6b787b45183b04343b1b7a1ba515398b3849384518343b1b5805398b3849384b08474b143b1ba71ba41b731b498b198ba84b384918443814081 1 10 (35871091317407) box12133_10_gram162 box12133_10_gram163
private theorem box12133_10_gram161_checked : box12133_10_gram161.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram153_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram161_run box12133_10_gram161_left_eq box12133_10_gram161_right_eq box12133_10_gram162_checked box12133_10_gram163_checked

def box12133_10_gram153 : Tree 12 := .split 1 0x8031 4 8 (83483855453617) box12133_10_gram154 box12133_10_gram161
private theorem box12133_10_gram153_checked : box12133_10_gram153.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram152_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram153_run box12133_10_gram153_left_eq box12133_10_gram153_right_eq box12133_10_gram154_checked box12133_10_gram161_checked

private def box12133_10_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram152_right.bind (run row12133Orientation.signs 8 0x43b190414031b1989184438140818031))).map Grid.toRows)
private def box12133_10_gram164_run0 : Option (Grid 12) := box12133_10_gram164_run0Rows.map Grid.ofRows
private theorem box12133_10_gram164_run0_eq : (box12133_10_gram152_right.bind (run row12133Orientation.signs 8 0x43b190414031b1989184438140818031)) = box12133_10_gram164_run0 := by decide +kernel

private theorem box12133_10_gram164_run : box12133_10_gram152_right.bind (run row12133Orientation.signs 8 0x43b190414031b1989184438140818031) = box12133_10_gram164_run0 :=
  box12133_10_gram164_run0_eq

private def box12133_10_gram164_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram164_run0 0 0 4 8 (83483855453617) false).map Grid.toRows)
private def box12133_10_gram164_left : Option (Grid 12) := box12133_10_gram164_leftRows.map Grid.ofRows
private theorem box12133_10_gram164_left_eq : splitChild? row12133Orientation.signs box12133_10_gram164_run0 0 0 4 8 (83483855453617) false = box12133_10_gram164_left := by decide +kernel

private def box12133_10_gram164_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram164_run0 0 0 4 8 (83483855453617) true).map Grid.toRows)
private def box12133_10_gram164_right : Option (Grid 12) := box12133_10_gram164_rightRows.map Grid.ofRows
private theorem box12133_10_gram164_right_eq : splitChild? row12133Orientation.signs box12133_10_gram164_run0 0 0 4 8 (83483855453617) true = box12133_10_gram164_right := by decide +kernel

private def box12133_10_gram165_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram164_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321063b421b3b04343b1324021304210b19864a742b34031324074304210b38470b340838143b04343b180314031b198b384814343b164b9b498b198b38491848143))).map Grid.toRows)
private def box12133_10_gram165_run0 : Option (Grid 12) := box12133_10_gram165_run0Rows.map Grid.ofRows
private theorem box12133_10_gram165_run0_eq : (box12133_10_gram164_left.bind (run row12133Orientation.signs 32 0xb0626032b2312130321063b421b3b04343b1324021304210b19864a742b34031324074304210b38470b340838143b04343b180314031b198b384814343b164b9b498b198b38491848143)) = box12133_10_gram165_run0 := by decide +kernel

private def box12133_10_gram165_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram165_run0.bind (run row12133Orientation.signs 5 0xb0626032b23121303210))).map Grid.toRows)
private def box12133_10_gram165_run32 : Option (Grid 12) := box12133_10_gram165_run32Rows.map Grid.ofRows
private theorem box12133_10_gram165_run32_eq : (box12133_10_gram165_run0.bind (run row12133Orientation.signs 5 0xb0626032b23121303210)) = box12133_10_gram165_run32 := by decide +kernel

private theorem box12133_10_gram165_run : box12133_10_gram164_left.bind (run row12133Orientation.signs 37 0xb0626032b2312130321063b421b3b04343b1324021304210b19864a742b34031324074304210b38470b340838143b04343b180314031b198b384814343b164b9b498b198b38491848143) = box12133_10_gram165_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb0626032b2312130321063b421b3b04343b1324021304210b19864a742b34031324074304210b38470b340838143b04343b180314031b198b384814343b164b9b498b198b38491848143 box12133_10_gram165_run0_eq (box12133_10_gram165_run32_eq)

def box12133_10_gram165 : Tree 12 := .close 37 0xb0626032b2312130321063b421b3b04343b1324021304210b19864a742b34031324074304210b38470b340838143b04343b180314031b198b384814343b164b9b498b198b38491848143
private theorem box12133_10_gram165_checked : box12133_10_gram165.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram164_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram165_run (by decide +kernel)

private def box12133_10_gram166_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram164_right.bind (run row12133Orientation.signs 13 0x4031b580b04343b140315398b384938443b1b498b198b3849184))).map Grid.toRows)
private def box12133_10_gram166_run0 : Option (Grid 12) := box12133_10_gram166_run0Rows.map Grid.ofRows
private theorem box12133_10_gram166_run0_eq : (box12133_10_gram164_right.bind (run row12133Orientation.signs 13 0x4031b580b04343b140315398b384938443b1b498b198b3849184)) = box12133_10_gram166_run0 := by decide +kernel

private theorem box12133_10_gram166_run : box12133_10_gram164_right.bind (run row12133Orientation.signs 13 0x4031b580b04343b140315398b384938443b1b498b198b3849184) = box12133_10_gram166_run0 :=
  box12133_10_gram166_run0_eq

private def box12133_10_gram166_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram166_run0 0 0 1 10 (35871091317407) false).map Grid.toRows)
private def box12133_10_gram166_left : Option (Grid 12) := box12133_10_gram166_leftRows.map Grid.ofRows
private theorem box12133_10_gram166_left_eq : splitChild? row12133Orientation.signs box12133_10_gram166_run0 0 0 1 10 (35871091317407) false = box12133_10_gram166_left := by decide +kernel

private def box12133_10_gram166_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram166_run0 0 0 1 10 (35871091317407) true).map Grid.toRows)
private def box12133_10_gram166_right : Option (Grid 12) := box12133_10_gram166_rightRows.map Grid.ofRows
private theorem box12133_10_gram166_right_eq : splitChild? row12133Orientation.signs box12133_10_gram166_run0 0 0 1 10 (35871091317407) true = box12133_10_gram166_right := by decide +kernel

private def box12133_10_gram167_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram166_left.bind (run row12133Orientation.signs 4 0xa210ba8442a1a041))).map Grid.toRows)
private def box12133_10_gram167_run0 : Option (Grid 12) := box12133_10_gram167_run0Rows.map Grid.ofRows
private theorem box12133_10_gram167_run0_eq : (box12133_10_gram166_left.bind (run row12133Orientation.signs 4 0xa210ba8442a1a041)) = box12133_10_gram167_run0 := by decide +kernel

private theorem box12133_10_gram167_run : box12133_10_gram166_left.bind (run row12133Orientation.signs 4 0xa210ba8442a1a041) = box12133_10_gram167_run0 :=
  box12133_10_gram167_run0_eq

private def box12133_10_gram167_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram167_run0 0 0 1 8 (196648334507622) false).map Grid.toRows)
private def box12133_10_gram167_left : Option (Grid 12) := box12133_10_gram167_leftRows.map Grid.ofRows
private theorem box12133_10_gram167_left_eq : splitChild? row12133Orientation.signs box12133_10_gram167_run0 0 0 1 8 (196648334507622) false = box12133_10_gram167_left := by decide +kernel

private def box12133_10_gram167_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram167_run0 0 0 1 8 (196648334507622) true).map Grid.toRows)
private def box12133_10_gram167_right : Option (Grid 12) := box12133_10_gram167_rightRows.map Grid.ofRows
private theorem box12133_10_gram167_right_eq : splitChild? row12133Orientation.signs box12133_10_gram167_run0 0 0 1 8 (196648334507622) true = box12133_10_gram167_right := by decide +kernel

private def box12133_10_gram168_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram167_left.bind (run row12133Orientation.signs 32 0xb062b231324021402130421042b3b043607232402130421072b642b3b7a170a1b271ba51a041403132402130421072b632955183a073a3b143b1b7a1b271ba51403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51ba41b731958053809280b1985198509891849084518340818031))).map Grid.toRows)
private def box12133_10_gram168_run0 : Option (Grid 12) := box12133_10_gram168_run0Rows.map Grid.ofRows
private theorem box12133_10_gram168_run0_eq : (box12133_10_gram167_left.bind (run row12133Orientation.signs 32 0xb062b231324021402130421042b3b043607232402130421072b642b3b7a170a1b271ba51a041403132402130421072b632955183a073a3b143b1b7a1b271ba51403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51ba41b731958053809280b1985198509891849084518340818031)) = box12133_10_gram168_run0 := by decide +kernel

private def box12133_10_gram168_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram168_run0.bind (run row12133Orientation.signs 28 0xb062b231324021402130421042b3b043607232402130421072b642b3b7a170a1b271ba51a041403132402130421072b632955183a073a3b1))).map Grid.toRows)
private def box12133_10_gram168_run32 : Option (Grid 12) := box12133_10_gram168_run32Rows.map Grid.ofRows
private theorem box12133_10_gram168_run32_eq : (box12133_10_gram168_run0.bind (run row12133Orientation.signs 28 0xb062b231324021402130421042b3b043607232402130421072b642b3b7a170a1b271ba51a041403132402130421072b632955183a073a3b1)) = box12133_10_gram168_run32 := by decide +kernel

private theorem box12133_10_gram168_run : box12133_10_gram167_left.bind (run row12133Orientation.signs 60 0xb062b231324021402130421042b3b043607232402130421072b642b3b7a170a1b271ba51a041403132402130421072b632955183a073a3b143b1b7a1b271ba51403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51ba41b731958053809280b1985198509891849084518340818031) = box12133_10_gram168_run32 :=
  run_from_eq row12133Orientation.signs 32 28 0xb062b231324021402130421042b3b043607232402130421072b642b3b7a170a1b271ba51a041403132402130421072b632955183a073a3b143b1b7a1b271ba51403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51ba41b731958053809280b1985198509891849084518340818031 box12133_10_gram168_run0_eq (box12133_10_gram168_run32_eq)

def box12133_10_gram168 : Tree 12 := .close 60 0xb062b231324021402130421042b3b043607232402130421072b642b3b7a170a1b271ba51a041403132402130421072b632955183a073a3b143b1b7a1b271ba51403121305398519872b63295b384938470b3518343b1b7a1b2a1ba71ba51ba41b731958053809280b1985198509891849084518340818031
private theorem box12133_10_gram168_checked : box12133_10_gram168.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram167_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram168_run (by decide +kernel)

private def box12133_10_gram169_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram167_right.bind (run row12133Orientation.signs 22 0xb062609565b2b23121303210509821b332404210b38442b343b1215032404210b19851989184908440838031))).map Grid.toRows)
private def box12133_10_gram169_run0 : Option (Grid 12) := box12133_10_gram169_run0Rows.map Grid.ofRows
private theorem box12133_10_gram169_run0_eq : (box12133_10_gram167_right.bind (run row12133Orientation.signs 22 0xb062609565b2b23121303210509821b332404210b38442b343b1215032404210b19851989184908440838031)) = box12133_10_gram169_run0 := by decide +kernel

private theorem box12133_10_gram169_run : box12133_10_gram167_right.bind (run row12133Orientation.signs 22 0xb062609565b2b23121303210509821b332404210b38442b343b1215032404210b19851989184908440838031) = box12133_10_gram169_run0 :=
  box12133_10_gram169_run0_eq

def box12133_10_gram169 : Tree 12 := .close 22 0xb062609565b2b23121303210509821b332404210b38442b343b1215032404210b19851989184908440838031
private theorem box12133_10_gram169_checked : box12133_10_gram169.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram167_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram169_run (by decide +kernel)

def box12133_10_gram167 : Tree 12 := .split 4 0xa210ba8442a1a041 1 8 (196648334507622) box12133_10_gram168 box12133_10_gram169
private theorem box12133_10_gram167_checked : box12133_10_gram167.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram166_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram167_run box12133_10_gram167_left_eq box12133_10_gram167_right_eq box12133_10_gram168_checked box12133_10_gram169_checked

private def box12133_10_gram170_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram166_right.bind (run row12133Orientation.signs 32 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba412130321054b821b772b6b7a6b1a451a45183b7a1b5a1b27154b85398a6b772b6b7a6ba85a8b4b1a451a4938443b1b7a1b5a1b2a1ba41213054b83295ba85a8b4b1a451a45183b580928054b85398a6b7ba85a8b4ba85a8b4b38493849084b04343b1b7a14031b580ba85a8b4b1a4b384b04343b1ba85a8b4b1a4ba85ba84a841))).map Grid.toRows)
private def box12133_10_gram170_run0 : Option (Grid 12) := box12133_10_gram170_run0Rows.map Grid.ofRows
private theorem box12133_10_gram170_run0_eq : (box12133_10_gram166_right.bind (run row12133Orientation.signs 32 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba412130321054b821b772b6b7a6b1a451a45183b7a1b5a1b27154b85398a6b772b6b7a6ba85a8b4b1a451a4938443b1b7a1b5a1b2a1ba41213054b83295ba85a8b4b1a451a45183b580928054b85398a6b7ba85a8b4ba85a8b4b38493849084b04343b1b7a14031b580ba85a8b4b1a4b384b04343b1ba85a8b4b1a4ba85ba84a841)) = box12133_10_gram170_run0 := by decide +kernel

private def box12133_10_gram170_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram170_run0.bind (run row12133Orientation.signs 32 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba412130321054b821b772b6b7a6b1a451a45183b7a1b5a1b27154b85398a6b772b6b7a6ba85a8b4b1a451a4938443b1b7a1b5a1b2a1ba41213054b83295ba85a8b4))).map Grid.toRows)
private def box12133_10_gram170_run32 : Option (Grid 12) := box12133_10_gram170_run32Rows.map Grid.ofRows
private theorem box12133_10_gram170_run32_eq : (box12133_10_gram170_run0.bind (run row12133Orientation.signs 32 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba412130321054b821b772b6b7a6b1a451a45183b7a1b5a1b27154b85398a6b772b6b7a6ba85a8b4b1a451a4938443b1b7a1b5a1b2a1ba41213054b83295ba85a8b4)) = box12133_10_gram170_run32 := by decide +kernel

private def box12133_10_gram170_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram170_run32.bind (run row12133Orientation.signs 19 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba41))).map Grid.toRows)
private def box12133_10_gram170_run64 : Option (Grid 12) := box12133_10_gram170_run64Rows.map Grid.ofRows
private theorem box12133_10_gram170_run64_eq : (box12133_10_gram170_run32.bind (run row12133Orientation.signs 19 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba41)) = box12133_10_gram170_run64 := by decide +kernel

private theorem box12133_10_gram170_run : box12133_10_gram166_right.bind (run row12133Orientation.signs 83 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba412130321054b821b772b6b7a6b1a451a45183b7a1b5a1b27154b85398a6b772b6b7a6ba85a8b4b1a451a4938443b1b7a1b5a1b2a1ba41213054b83295ba85a8b4b1a451a45183b580928054b85398a6b7ba85a8b4ba85a8b4b38493849084b04343b1b7a14031b580ba85a8b4b1a4b384b04343b1ba85a8b4b1a4ba85ba84a841) = box12133_10_gram170_run64 :=
  run_from_eq row12133Orientation.signs 32 51 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba412130321054b821b772b6b7a6b1a451a45183b7a1b5a1b27154b85398a6b772b6b7a6ba85a8b4b1a451a4938443b1b7a1b5a1b2a1ba41213054b83295ba85a8b4b1a451a45183b580928054b85398a6b7ba85a8b4ba85a8b4b38493849084b04343b1b7a14031b580ba85a8b4b1a4b384b04343b1ba85a8b4b1a4ba85ba84a841 box12133_10_gram170_run0_eq (run_from_eq row12133Orientation.signs 32 19 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba412130321054b821b772b6b7a6b1a451a45183b7a1b5a1b27154b85398a6b772b6b7a6ba85a8b4b1a451a4938443b1b7a1b5a1b2a1ba41213054b83295ba85a8b4 box12133_10_gram170_run32_eq (box12133_10_gram170_run64_eq))

def box12133_10_gram170 : Tree 12 := .close 83 0xb32121303210b1a421b3ba512130321021b772b6b7a6b1a451a4b38443b1b7a1b271ba51ba412130321054b821b772b6b7a6b1a451a45183b7a1b5a1b27154b85398a6b772b6b7a6ba85a8b4b1a451a4938443b1b7a1b5a1b2a1ba41213054b83295ba85a8b4b1a451a45183b580928054b85398a6b7ba85a8b4ba85a8b4b38493849084b04343b1b7a14031b580ba85a8b4b1a4b384b04343b1ba85a8b4b1a4ba85ba84a841
private theorem box12133_10_gram170_checked : box12133_10_gram170.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram166_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram170_run (by decide +kernel)

def box12133_10_gram166 : Tree 12 := .split 13 0x4031b580b04343b140315398b384938443b1b498b198b3849184 1 10 (35871091317407) box12133_10_gram167 box12133_10_gram170
private theorem box12133_10_gram166_checked : box12133_10_gram166.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram164_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram166_run box12133_10_gram166_left_eq box12133_10_gram166_right_eq box12133_10_gram167_checked box12133_10_gram170_checked

def box12133_10_gram164 : Tree 12 := .split 8 0x43b190414031b1989184438140818031 4 8 (83483855453617) box12133_10_gram165 box12133_10_gram166
private theorem box12133_10_gram164_checked : box12133_10_gram164.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram152_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram164_run box12133_10_gram164_left_eq box12133_10_gram164_right_eq box12133_10_gram165_checked box12133_10_gram166_checked

def box12133_10_gram152 : Tree 12 := .split 1 0x42a1 1 8 (185444990900470) box12133_10_gram153 box12133_10_gram164
private theorem box12133_10_gram152_checked : box12133_10_gram152.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram151_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram152_run box12133_10_gram152_left_eq box12133_10_gram152_right_eq box12133_10_gram153_checked box12133_10_gram164_checked

private theorem box12133_10_gram171_run : box12133_10_gram151_right.bind (run row12133Orientation.signs 0 0x0) = box12133_10_gram151_right :=
  run_from_zero row12133Orientation.signs 0 box12133_10_gram151_right

private def box12133_10_gram171_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram151_right 0 0 1 8 (185444990900470) false).map Grid.toRows)
private def box12133_10_gram171_left : Option (Grid 12) := box12133_10_gram171_leftRows.map Grid.ofRows
private theorem box12133_10_gram171_left_eq : splitChild? row12133Orientation.signs box12133_10_gram151_right 0 0 1 8 (185444990900470) false = box12133_10_gram171_left := by decide +kernel

private def box12133_10_gram171_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram151_right 0 0 1 8 (185444990900470) true).map Grid.toRows)
private def box12133_10_gram171_right : Option (Grid 12) := box12133_10_gram171_rightRows.map Grid.ofRows
private theorem box12133_10_gram171_right_eq : splitChild? row12133Orientation.signs box12133_10_gram151_right 0 0 1 8 (185444990900470) true = box12133_10_gram171_right := by decide +kernel

private def box12133_10_gram172_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram171_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031))).map Grid.toRows)
private def box12133_10_gram172_run0 : Option (Grid 12) := box12133_10_gram172_run0Rows.map Grid.ofRows
private theorem box12133_10_gram172_run0_eq : (box12133_10_gram171_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031)) = box12133_10_gram172_run0 := by decide +kernel

private theorem box12133_10_gram172_run : box12133_10_gram171_left.bind (run row12133Orientation.signs 5 0xb580b084403143818031) = box12133_10_gram172_run0 :=
  box12133_10_gram172_run0_eq

private def box12133_10_gram172_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram172_run0 0 0 4 8 (83483855453617) false).map Grid.toRows)
private def box12133_10_gram172_left : Option (Grid 12) := box12133_10_gram172_leftRows.map Grid.ofRows
private theorem box12133_10_gram172_left_eq : splitChild? row12133Orientation.signs box12133_10_gram172_run0 0 0 4 8 (83483855453617) false = box12133_10_gram172_left := by decide +kernel

private def box12133_10_gram172_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram172_run0 0 0 4 8 (83483855453617) true).map Grid.toRows)
private def box12133_10_gram172_right : Option (Grid 12) := box12133_10_gram172_rightRows.map Grid.ofRows
private theorem box12133_10_gram172_right_eq : splitChild? row12133Orientation.signs box12133_10_gram172_run0 0 0 4 8 (83483855453617) true = box12133_10_gram172_right := by decide +kernel

private def box12133_10_gram173_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram172_left.bind (run row12133Orientation.signs 28 0xb3212130321021bab1a4b2a1ba51a25151a454b8b5a1ba41ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841))).map Grid.toRows)
private def box12133_10_gram173_run0 : Option (Grid 12) := box12133_10_gram173_run0Rows.map Grid.ofRows
private theorem box12133_10_gram173_run0_eq : (box12133_10_gram172_left.bind (run row12133Orientation.signs 28 0xb3212130321021bab1a4b2a1ba51a25151a454b8b5a1ba41ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841)) = box12133_10_gram173_run0 := by decide +kernel

private theorem box12133_10_gram173_run : box12133_10_gram172_left.bind (run row12133Orientation.signs 28 0xb3212130321021bab1a4b2a1ba51a25151a454b8b5a1ba41ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841) = box12133_10_gram173_run0 :=
  box12133_10_gram173_run0_eq

def box12133_10_gram173 : Tree 12 := .close 28 0xb3212130321021bab1a4b2a1ba51a25151a454b8b5a1ba41ba8551a4b384b1845183b58054b8b4985398b198ba849384b08443814081a841
private theorem box12133_10_gram173_checked : box12133_10_gram173.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram172_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram173_run (by decide +kernel)

private def box12133_10_gram174_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram172_right.bind (run row12133Orientation.signs 32 0xb3212130b120321021b772b6b7a6b1a4b384b05243b1b7a1b5a1b2a1ba51a251ba41b1a451a4b384518354b85398a6b7b7a6ba85a8b4938443b1b7a1b5a1ba5151a4b384518354b85398a6b7b5a19384b0845183508343b1ba41b4985398b198ba85ba84b3849384918443814081a841))).map Grid.toRows)
private def box12133_10_gram174_run0 : Option (Grid 12) := box12133_10_gram174_run0Rows.map Grid.ofRows
private theorem box12133_10_gram174_run0_eq : (box12133_10_gram172_right.bind (run row12133Orientation.signs 32 0xb3212130b120321021b772b6b7a6b1a4b384b05243b1b7a1b5a1b2a1ba51a251ba41b1a451a4b384518354b85398a6b7b7a6ba85a8b4938443b1b7a1b5a1ba5151a4b384518354b85398a6b7b5a19384b0845183508343b1ba41b4985398b198ba85ba84b3849384918443814081a841)) = box12133_10_gram174_run0 := by decide +kernel

private def box12133_10_gram174_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram174_run0.bind (run row12133Orientation.signs 24 0xb3212130b120321021b772b6b7a6b1a4b384b05243b1b7a1b5a1b2a1ba51a251ba41b1a451a4b384518354b85398a6b7))).map Grid.toRows)
private def box12133_10_gram174_run32 : Option (Grid 12) := box12133_10_gram174_run32Rows.map Grid.ofRows
private theorem box12133_10_gram174_run32_eq : (box12133_10_gram174_run0.bind (run row12133Orientation.signs 24 0xb3212130b120321021b772b6b7a6b1a4b384b05243b1b7a1b5a1b2a1ba51a251ba41b1a451a4b384518354b85398a6b7)) = box12133_10_gram174_run32 := by decide +kernel

private theorem box12133_10_gram174_run : box12133_10_gram172_right.bind (run row12133Orientation.signs 56 0xb3212130b120321021b772b6b7a6b1a4b384b05243b1b7a1b5a1b2a1ba51a251ba41b1a451a4b384518354b85398a6b7b7a6ba85a8b4938443b1b7a1b5a1ba5151a4b384518354b85398a6b7b5a19384b0845183508343b1ba41b4985398b198ba85ba84b3849384918443814081a841) = box12133_10_gram174_run32 :=
  run_from_eq row12133Orientation.signs 32 24 0xb3212130b120321021b772b6b7a6b1a4b384b05243b1b7a1b5a1b2a1ba51a251ba41b1a451a4b384518354b85398a6b7b7a6ba85a8b4938443b1b7a1b5a1ba5151a4b384518354b85398a6b7b5a19384b0845183508343b1ba41b4985398b198ba85ba84b3849384918443814081a841 box12133_10_gram174_run0_eq (box12133_10_gram174_run32_eq)

def box12133_10_gram174 : Tree 12 := .close 56 0xb3212130b120321021b772b6b7a6b1a4b384b05243b1b7a1b5a1b2a1ba51a251ba41b1a451a4b384518354b85398a6b7b7a6ba85a8b4938443b1b7a1b5a1ba5151a4b384518354b85398a6b7b5a19384b0845183508343b1ba41b4985398b198ba85ba84b3849384918443814081a841
private theorem box12133_10_gram174_checked : box12133_10_gram174.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram172_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram174_run (by decide +kernel)

def box12133_10_gram172 : Tree 12 := .split 5 0xb580b084403143818031 4 8 (83483855453617) box12133_10_gram173 box12133_10_gram174
private theorem box12133_10_gram172_checked : box12133_10_gram172.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram171_left = true :=
  Tree.checkToFrom_split_eq box12133_10_gram172_run box12133_10_gram172_left_eq box12133_10_gram172_right_eq box12133_10_gram173_checked box12133_10_gram174_checked

private def box12133_10_gram175_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram171_right.bind (run row12133Orientation.signs 14 0x51a454b8b580b0434031b38443b19041b198b3849184408343818031))).map Grid.toRows)
private def box12133_10_gram175_run0 : Option (Grid 12) := box12133_10_gram175_run0Rows.map Grid.ofRows
private theorem box12133_10_gram175_run0_eq : (box12133_10_gram171_right.bind (run row12133Orientation.signs 14 0x51a454b8b580b0434031b38443b19041b198b3849184408343818031)) = box12133_10_gram175_run0 := by decide +kernel

private theorem box12133_10_gram175_run : box12133_10_gram171_right.bind (run row12133Orientation.signs 14 0x51a454b8b580b0434031b38443b19041b198b3849184408343818031) = box12133_10_gram175_run0 :=
  box12133_10_gram175_run0_eq

private def box12133_10_gram175_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram175_run0 0 0 4 8 (83483855453617) false).map Grid.toRows)
private def box12133_10_gram175_left : Option (Grid 12) := box12133_10_gram175_leftRows.map Grid.ofRows
private theorem box12133_10_gram175_left_eq : splitChild? row12133Orientation.signs box12133_10_gram175_run0 0 0 4 8 (83483855453617) false = box12133_10_gram175_left := by decide +kernel

private def box12133_10_gram175_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_10_gram175_run0 0 0 4 8 (83483855453617) true).map Grid.toRows)
private def box12133_10_gram175_right : Option (Grid 12) := box12133_10_gram175_rightRows.map Grid.ofRows
private theorem box12133_10_gram175_right_eq : splitChild? row12133Orientation.signs box12133_10_gram175_run0 0 0 4 8 (83483855453617) true = box12133_10_gram175_right := by decide +kernel

private def box12133_10_gram176_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram175_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1ba51a251ba41b03150a951b85098a1b4a0b4b1a451a4b38490844083b043ba51a0418031403154b8b1985198ba8551a4ba944083814343b1a941a8418031b58054b8b498b1989184b0848143))).map Grid.toRows)
private def box12133_10_gram176_run0 : Option (Grid 12) := box12133_10_gram176_run0Rows.map Grid.ofRows
private theorem box12133_10_gram176_run0_eq : (box12133_10_gram175_left.bind (run row12133Orientation.signs 32 0xb052b5a1b2a1ba51a251ba41b03150a951b85098a1b4a0b4b1a451a4b38490844083b043ba51a0418031403154b8b1985198ba8551a4ba944083814343b1a941a8418031b58054b8b498b1989184b0848143)) = box12133_10_gram176_run0 := by decide +kernel

private def box12133_10_gram176_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram176_run0.bind (run row12133Orientation.signs 9 0xb052b5a1b2a1ba51a251ba41b03150a951b8))).map Grid.toRows)
private def box12133_10_gram176_run32 : Option (Grid 12) := box12133_10_gram176_run32Rows.map Grid.ofRows
private theorem box12133_10_gram176_run32_eq : (box12133_10_gram176_run0.bind (run row12133Orientation.signs 9 0xb052b5a1b2a1ba51a251ba41b03150a951b8)) = box12133_10_gram176_run32 := by decide +kernel

private theorem box12133_10_gram176_run : box12133_10_gram175_left.bind (run row12133Orientation.signs 41 0xb052b5a1b2a1ba51a251ba41b03150a951b85098a1b4a0b4b1a451a4b38490844083b043ba51a0418031403154b8b1985198ba8551a4ba944083814343b1a941a8418031b58054b8b498b1989184b0848143) = box12133_10_gram176_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0xb052b5a1b2a1ba51a251ba41b03150a951b85098a1b4a0b4b1a451a4b38490844083b043ba51a0418031403154b8b1985198ba8551a4ba944083814343b1a941a8418031b58054b8b498b1989184b0848143 box12133_10_gram176_run0_eq (box12133_10_gram176_run32_eq)

def box12133_10_gram176 : Tree 12 := .close 41 0xb052b5a1b2a1ba51a251ba41b03150a951b85098a1b4a0b4b1a451a4b38490844083b043ba51a0418031403154b8b1985198ba8551a4ba944083814343b1a941a8418031b58054b8b498b1989184b0848143
private theorem box12133_10_gram176_checked : box12133_10_gram176.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram175_left = true :=
  Tree.checkToFrom_close_eq box12133_10_gram176_run (by decide +kernel)

private def box12133_10_gram177_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram175_right.bind (run row12133Orientation.signs 32 0xba51ba4151ba51a995b891b8b198ba85a9b4a8b4a1b481b4b1a451a4b5a1ba51a951ba4154b8a1b4b1a451a45183b5a154b85398ba85a8b4b1a451a4938443b1b5a1ba4154b8ba85a8b4b1a4ba84b384b580b498b1985198ba859184b084a841))).map Grid.toRows)
private def box12133_10_gram177_run0 : Option (Grid 12) := box12133_10_gram177_run0Rows.map Grid.ofRows
private theorem box12133_10_gram177_run0_eq : (box12133_10_gram175_right.bind (run row12133Orientation.signs 32 0xba51ba4151ba51a995b891b8b198ba85a9b4a8b4a1b481b4b1a451a4b5a1ba51a951ba4154b8a1b4b1a451a45183b5a154b85398ba85a8b4b1a451a4938443b1b5a1ba4154b8ba85a8b4b1a4ba84b384b580b498b1985198ba859184b084a841)) = box12133_10_gram177_run0 := by decide +kernel

private def box12133_10_gram177_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_10_gram177_run0.bind (run row12133Orientation.signs 16 0xba51ba4151ba51a995b891b8b198ba85a9b4a8b4a1b481b4b1a451a4b5a1ba51))).map Grid.toRows)
private def box12133_10_gram177_run32 : Option (Grid 12) := box12133_10_gram177_run32Rows.map Grid.ofRows
private theorem box12133_10_gram177_run32_eq : (box12133_10_gram177_run0.bind (run row12133Orientation.signs 16 0xba51ba4151ba51a995b891b8b198ba85a9b4a8b4a1b481b4b1a451a4b5a1ba51)) = box12133_10_gram177_run32 := by decide +kernel

private theorem box12133_10_gram177_run : box12133_10_gram175_right.bind (run row12133Orientation.signs 48 0xba51ba4151ba51a995b891b8b198ba85a9b4a8b4a1b481b4b1a451a4b5a1ba51a951ba4154b8a1b4b1a451a45183b5a154b85398ba85a8b4b1a451a4938443b1b5a1ba4154b8ba85a8b4b1a4ba84b384b580b498b1985198ba859184b084a841) = box12133_10_gram177_run32 :=
  run_from_eq row12133Orientation.signs 32 16 0xba51ba4151ba51a995b891b8b198ba85a9b4a8b4a1b481b4b1a451a4b5a1ba51a951ba4154b8a1b4b1a451a45183b5a154b85398ba85a8b4b1a451a4938443b1b5a1ba4154b8ba85a8b4b1a4ba84b384b580b498b1985198ba859184b084a841 box12133_10_gram177_run0_eq (box12133_10_gram177_run32_eq)

def box12133_10_gram177 : Tree 12 := .close 48 0xba51ba4151ba51a995b891b8b198ba85a9b4a8b4a1b481b4b1a451a4b5a1ba51a951ba4154b8a1b4b1a451a45183b5a154b85398ba85a8b4b1a451a4938443b1b5a1ba4154b8ba85a8b4b1a4ba84b384b580b498b1985198ba859184b084a841
private theorem box12133_10_gram177_checked : box12133_10_gram177.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram175_right = true :=
  Tree.checkToFrom_close_eq box12133_10_gram177_run (by decide +kernel)

def box12133_10_gram175 : Tree 12 := .split 14 0x51a454b8b580b0434031b38443b19041b198b3849184408343818031 4 8 (83483855453617) box12133_10_gram176 box12133_10_gram177
private theorem box12133_10_gram175_checked : box12133_10_gram175.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram171_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram175_run box12133_10_gram175_left_eq box12133_10_gram175_right_eq box12133_10_gram176_checked box12133_10_gram177_checked

def box12133_10_gram171 : Tree 12 := .split 0 0x0 1 8 (185444990900470) box12133_10_gram172 box12133_10_gram175
private theorem box12133_10_gram171_checked : box12133_10_gram171.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram151_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram171_run box12133_10_gram171_left_eq box12133_10_gram171_right_eq box12133_10_gram172_checked box12133_10_gram175_checked

def box12133_10_gram151 : Tree 12 := .split 1 0xb498 1 10 (47336463770565) box12133_10_gram152 box12133_10_gram171
theorem box12133_10_gram151_checked : box12133_10_gram151.checkToFrom row12133Orientation.signs (fun _ => false) box12133_10_gram141_right = true :=
  Tree.checkToFrom_split_eq box12133_10_gram151_run box12133_10_gram151_left_eq box12133_10_gram151_right_eq box12133_10_gram152_checked box12133_10_gram171_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
