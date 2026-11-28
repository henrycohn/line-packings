module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box03.Bounds

/-! # Gram checks for row 19941 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_3_gram105_run : box19941_3_gram1_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram1_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram1_right

private def box19941_3_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram1_right 0 0 4 11 (109871822293413) false).map Grid.toRows)
private def box19941_3_gram105_left : Option (Grid 12) := box19941_3_gram105_leftRows.map Grid.ofRows
private theorem box19941_3_gram105_left_eq : splitChild? row19941Orientation.signs box19941_3_gram1_right 0 0 4 11 (109871822293413) false = box19941_3_gram105_left := by decide +kernel

private def box19941_3_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram1_right 0 0 4 11 (109871822293413) true).map Grid.toRows)
private def box19941_3_gram105_right : Option (Grid 12) := box19941_3_gram105_rightRows.map Grid.ofRows
private theorem box19941_3_gram105_right_eq : splitChild? row19941Orientation.signs box19941_3_gram1_right 0 0 4 11 (109871822293413) true = box19941_3_gram105_right := by decide +kernel

private theorem box19941_3_gram106_run : box19941_3_gram105_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram105_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram105_left

private def box19941_3_gram106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram105_left 0 0 3 11 (-62544355963931) false).map Grid.toRows)
private def box19941_3_gram106_left : Option (Grid 12) := box19941_3_gram106_leftRows.map Grid.ofRows
private theorem box19941_3_gram106_left_eq : splitChild? row19941Orientation.signs box19941_3_gram105_left 0 0 3 11 (-62544355963931) false = box19941_3_gram106_left := by decide +kernel

private def box19941_3_gram106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram105_left 0 0 3 11 (-62544355963931) true).map Grid.toRows)
private def box19941_3_gram106_right : Option (Grid 12) := box19941_3_gram106_rightRows.map Grid.ofRows
private theorem box19941_3_gram106_right_eq : splitChild? row19941Orientation.signs box19941_3_gram105_left 0 0 3 11 (-62544355963931) true = box19941_3_gram106_right := by decide +kernel

private theorem box19941_3_gram107_run : box19941_3_gram106_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram106_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram106_left

private def box19941_3_gram107_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram106_left 0 0 1 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram107_left : Option (Grid 12) := box19941_3_gram107_leftRows.map Grid.ofRows
private theorem box19941_3_gram107_left_eq : splitChild? row19941Orientation.signs box19941_3_gram106_left 0 0 1 11 (62544355963930) false = box19941_3_gram107_left := by decide +kernel

private def box19941_3_gram107_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram106_left 0 0 1 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram107_right : Option (Grid 12) := box19941_3_gram107_rightRows.map Grid.ofRows
private theorem box19941_3_gram107_right_eq : splitChild? row19941Orientation.signs box19941_3_gram106_left 0 0 1 11 (62544355963930) true = box19941_3_gram107_right := by decide +kernel

private def box19941_3_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram107_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_3_gram108_run0 : Option (Grid 12) := box19941_3_gram108_run0Rows.map Grid.ofRows
private theorem box19941_3_gram108_run0_eq : (box19941_3_gram107_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_3_gram108_run0 := by decide +kernel

private theorem box19941_3_gram108_run : box19941_3_gram107_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_3_gram108_run0 :=
  box19941_3_gram108_run0_eq

def box19941_3_gram108 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_3_gram108_checked : box19941_3_gram108.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram107_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram108_run (by decide +kernel)

private theorem box19941_3_gram109_run : box19941_3_gram107_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram107_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram107_right

private def box19941_3_gram109_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram107_right 0 0 4 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram109_left : Option (Grid 12) := box19941_3_gram109_leftRows.map Grid.ofRows
private theorem box19941_3_gram109_left_eq : splitChild? row19941Orientation.signs box19941_3_gram107_right 0 0 4 11 (62544355963930) false = box19941_3_gram109_left := by decide +kernel

private def box19941_3_gram109_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram107_right 0 0 4 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram109_right : Option (Grid 12) := box19941_3_gram109_rightRows.map Grid.ofRows
private theorem box19941_3_gram109_right_eq : splitChild? row19941Orientation.signs box19941_3_gram107_right 0 0 4 11 (62544355963930) true = box19941_3_gram109_right := by decide +kernel

private theorem box19941_3_gram110_run : box19941_3_gram109_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram109_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram109_left

private def box19941_3_gram110_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram109_left 0 0 1 11 (86208089128671) false).map Grid.toRows)
private def box19941_3_gram110_left : Option (Grid 12) := box19941_3_gram110_leftRows.map Grid.ofRows
private theorem box19941_3_gram110_left_eq : splitChild? row19941Orientation.signs box19941_3_gram109_left 0 0 1 11 (86208089128671) false = box19941_3_gram110_left := by decide +kernel

private def box19941_3_gram110_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram109_left 0 0 1 11 (86208089128671) true).map Grid.toRows)
private def box19941_3_gram110_right : Option (Grid 12) := box19941_3_gram110_rightRows.map Grid.ofRows
private theorem box19941_3_gram110_right_eq : splitChild? row19941Orientation.signs box19941_3_gram109_left 0 0 1 11 (86208089128671) true = box19941_3_gram110_right := by decide +kernel

private def box19941_3_gram111_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram110_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251))).map Grid.toRows)
private def box19941_3_gram111_run0 : Option (Grid 12) := box19941_3_gram111_run0Rows.map Grid.ofRows
private theorem box19941_3_gram111_run0_eq : (box19941_3_gram110_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251)) = box19941_3_gram111_run0 := by decide +kernel

private theorem box19941_3_gram111_run : box19941_3_gram110_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251) = box19941_3_gram111_run0 :=
  box19941_3_gram111_run0_eq

def box19941_3_gram111 : Tree 12 := .close 8 0x536232b1b2512130321021b5b253b251
private theorem box19941_3_gram111_checked : box19941_3_gram111.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram110_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram111_run (by decide +kernel)

private def box19941_3_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram110_right.bind (run row19941Orientation.signs 9 0xa2b5a3414351a5b4a1b4b25354b1b251b051))).map Grid.toRows)
private def box19941_3_gram112_run0 : Option (Grid 12) := box19941_3_gram112_run0Rows.map Grid.ofRows
private theorem box19941_3_gram112_run0_eq : (box19941_3_gram110_right.bind (run row19941Orientation.signs 9 0xa2b5a3414351a5b4a1b4b25354b1b251b051)) = box19941_3_gram112_run0 := by decide +kernel

private theorem box19941_3_gram112_run : box19941_3_gram110_right.bind (run row19941Orientation.signs 9 0xa2b5a3414351a5b4a1b4b25354b1b251b051) = box19941_3_gram112_run0 :=
  box19941_3_gram112_run0_eq

private def box19941_3_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram112_run0 0 0 3 11 (-86208089128673) false).map Grid.toRows)
private def box19941_3_gram112_left : Option (Grid 12) := box19941_3_gram112_leftRows.map Grid.ofRows
private theorem box19941_3_gram112_left_eq : splitChild? row19941Orientation.signs box19941_3_gram112_run0 0 0 3 11 (-86208089128673) false = box19941_3_gram112_left := by decide +kernel

private def box19941_3_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram112_run0 0 0 3 11 (-86208089128673) true).map Grid.toRows)
private def box19941_3_gram112_right : Option (Grid 12) := box19941_3_gram112_rightRows.map Grid.ofRows
private theorem box19941_3_gram112_right_eq : splitChild? row19941Orientation.signs box19941_3_gram112_run0 0 0 3 11 (-86208089128673) true = box19941_3_gram112_right := by decide +kernel

private def box19941_3_gram113_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram112_left.bind (run row19941Orientation.signs 32 0xba63b653a65363b2a362653263b060b4b632b62063203210b6a760b4b073b253605250b1b73021303210b6a721b570b4b073b253a632b730213063203210a27621b574a570b4b754a2b372b3b073a653b25372537051321075ba74a5b754a5b36052a532753265325021743021306320321021b5a2b372b3b253))).map Grid.toRows)
private def box19941_3_gram113_run0 : Option (Grid 12) := box19941_3_gram113_run0Rows.map Grid.ofRows
private theorem box19941_3_gram113_run0_eq : (box19941_3_gram112_left.bind (run row19941Orientation.signs 32 0xba63b653a65363b2a362653263b060b4b632b62063203210b6a760b4b073b253605250b1b73021303210b6a721b570b4b073b253a632b730213063203210a27621b574a570b4b754a2b372b3b073a653b25372537051321075ba74a5b754a5b36052a532753265325021743021306320321021b5a2b372b3b253)) = box19941_3_gram113_run0 := by decide +kernel

private def box19941_3_gram113_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram113_run0.bind (run row19941Orientation.signs 29 0xba63b653a65363b2a362653263b060b4b632b62063203210b6a760b4b073b253605250b1b73021303210b6a721b570b4b073b253a632b7302130))).map Grid.toRows)
private def box19941_3_gram113_run32 : Option (Grid 12) := box19941_3_gram113_run32Rows.map Grid.ofRows
private theorem box19941_3_gram113_run32_eq : (box19941_3_gram113_run0.bind (run row19941Orientation.signs 29 0xba63b653a65363b2a362653263b060b4b632b62063203210b6a760b4b073b253605250b1b73021303210b6a721b570b4b073b253a632b7302130)) = box19941_3_gram113_run32 := by decide +kernel

private theorem box19941_3_gram113_run : box19941_3_gram112_left.bind (run row19941Orientation.signs 61 0xba63b653a65363b2a362653263b060b4b632b62063203210b6a760b4b073b253605250b1b73021303210b6a721b570b4b073b253a632b730213063203210a27621b574a570b4b754a2b372b3b073a653b25372537051321075ba74a5b754a5b36052a532753265325021743021306320321021b5a2b372b3b253) = box19941_3_gram113_run32 :=
  run_from_eq row19941Orientation.signs 32 29 0xba63b653a65363b2a362653263b060b4b632b62063203210b6a760b4b073b253605250b1b73021303210b6a721b570b4b073b253a632b730213063203210a27621b574a570b4b754a2b372b3b073a653b25372537051321075ba74a5b754a5b36052a532753265325021743021306320321021b5a2b372b3b253 box19941_3_gram113_run0_eq (box19941_3_gram113_run32_eq)

def box19941_3_gram113 : Tree 12 := .close 61 0xba63b653a65363b2a362653263b060b4b632b62063203210b6a760b4b073b253605250b1b73021303210b6a721b570b4b073b253a632b730213063203210a27621b574a570b4b754a2b372b3b073a653b25372537051321075ba74a5b754a5b36052a532753265325021743021306320321021b5a2b372b3b253
private theorem box19941_3_gram113_checked : box19941_3_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram112_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram113_run (by decide +kernel)

private def box19941_3_gram114_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram112_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b3b253215353b1))).map Grid.toRows)
private def box19941_3_gram114_run0 : Option (Grid 12) := box19941_3_gram114_run0Rows.map Grid.ofRows
private theorem box19941_3_gram114_run0_eq : (box19941_3_gram112_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b3b253215353b1)) = box19941_3_gram114_run0 := by decide +kernel

private theorem box19941_3_gram114_run : box19941_3_gram112_right.bind (run row19941Orientation.signs 8 0xb251b2312130321021b3b253215353b1) = box19941_3_gram114_run0 :=
  box19941_3_gram114_run0_eq

def box19941_3_gram114 : Tree 12 := .close 8 0xb251b2312130321021b3b253215353b1
private theorem box19941_3_gram114_checked : box19941_3_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram112_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram114_run (by decide +kernel)

def box19941_3_gram112 : Tree 12 := .split 9 0xa2b5a3414351a5b4a1b4b25354b1b251b051 3 11 (-86208089128673) box19941_3_gram113 box19941_3_gram114
private theorem box19941_3_gram112_checked : box19941_3_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram110_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram112_run box19941_3_gram112_left_eq box19941_3_gram112_right_eq box19941_3_gram113_checked box19941_3_gram114_checked

def box19941_3_gram110 : Tree 12 := .split 0 0x0 1 11 (86208089128671) box19941_3_gram111 box19941_3_gram112
private theorem box19941_3_gram110_checked : box19941_3_gram110.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram109_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram110_run box19941_3_gram110_left_eq box19941_3_gram110_right_eq box19941_3_gram111_checked box19941_3_gram112_checked

private theorem box19941_3_gram115_run : box19941_3_gram109_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram109_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram109_right

private def box19941_3_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram109_right 0 0 1 11 (86208089128671) false).map Grid.toRows)
private def box19941_3_gram115_left : Option (Grid 12) := box19941_3_gram115_leftRows.map Grid.ofRows
private theorem box19941_3_gram115_left_eq : splitChild? row19941Orientation.signs box19941_3_gram109_right 0 0 1 11 (86208089128671) false = box19941_3_gram115_left := by decide +kernel

private def box19941_3_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram109_right 0 0 1 11 (86208089128671) true).map Grid.toRows)
private def box19941_3_gram115_right : Option (Grid 12) := box19941_3_gram115_rightRows.map Grid.ofRows
private theorem box19941_3_gram115_right_eq : splitChild? row19941Orientation.signs box19941_3_gram109_right 0 0 1 11 (86208089128671) true = box19941_3_gram115_right := by decide +kernel

private def box19941_3_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram115_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251))).map Grid.toRows)
private def box19941_3_gram116_run0 : Option (Grid 12) := box19941_3_gram116_run0Rows.map Grid.ofRows
private theorem box19941_3_gram116_run0_eq : (box19941_3_gram115_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251)) = box19941_3_gram116_run0 := by decide +kernel

private theorem box19941_3_gram116_run : box19941_3_gram115_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251) = box19941_3_gram116_run0 :=
  box19941_3_gram116_run0_eq

def box19941_3_gram116 : Tree 12 := .close 8 0x536232b1b2512130321021b5b253b251
private theorem box19941_3_gram116_checked : box19941_3_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram115_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram116_run (by decide +kernel)

private def box19941_3_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram115_right.bind (run row19941Orientation.signs 31 0x74bab7212130321021b570b4b073b253725372b1b7212130321021b570b4b25372532130321074baa5b1b051b72150212130321021b5a1b4b25354b1b251))).map Grid.toRows)
private def box19941_3_gram117_run0 : Option (Grid 12) := box19941_3_gram117_run0Rows.map Grid.ofRows
private theorem box19941_3_gram117_run0_eq : (box19941_3_gram115_right.bind (run row19941Orientation.signs 31 0x74bab7212130321021b570b4b073b253725372b1b7212130321021b570b4b25372532130321074baa5b1b051b72150212130321021b5a1b4b25354b1b251)) = box19941_3_gram117_run0 := by decide +kernel

private theorem box19941_3_gram117_run : box19941_3_gram115_right.bind (run row19941Orientation.signs 31 0x74bab7212130321021b570b4b073b253725372b1b7212130321021b570b4b25372532130321074baa5b1b051b72150212130321021b5a1b4b25354b1b251) = box19941_3_gram117_run0 :=
  box19941_3_gram117_run0_eq

private def box19941_3_gram117_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram117_run0 0 0 3 11 (-86208089128673) false).map Grid.toRows)
private def box19941_3_gram117_left : Option (Grid 12) := box19941_3_gram117_leftRows.map Grid.ofRows
private theorem box19941_3_gram117_left_eq : splitChild? row19941Orientation.signs box19941_3_gram117_run0 0 0 3 11 (-86208089128673) false = box19941_3_gram117_left := by decide +kernel

private def box19941_3_gram117_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram117_run0 0 0 3 11 (-86208089128673) true).map Grid.toRows)
private def box19941_3_gram117_right : Option (Grid 12) := box19941_3_gram117_rightRows.map Grid.ofRows
private theorem box19941_3_gram117_right_eq : splitChild? row19941Orientation.signs box19941_3_gram117_run0 0 0 3 11 (-86208089128673) true = box19941_3_gram117_right := by decide +kernel

private def box19941_3_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram117_left.bind (run row19941Orientation.signs 32 0x63b563a5a3756375a5b375b35362b6326532b671b741632061203210b6a765a721b575b4a5b3a653b2536052653250b1632074baa3b7a5b3b073605250b1b74174baa3b770b4b73074ba70b4b073b731))).map Grid.toRows)
private def box19941_3_gram118_run0 : Option (Grid 12) := box19941_3_gram118_run0Rows.map Grid.ofRows
private theorem box19941_3_gram118_run0_eq : (box19941_3_gram117_left.bind (run row19941Orientation.signs 32 0x63b563a5a3756375a5b375b35362b6326532b671b741632061203210b6a765a721b575b4a5b3a653b2536052653250b1632074baa3b7a5b3b073605250b1b74174baa3b770b4b73074ba70b4b073b731)) = box19941_3_gram118_run0 := by decide +kernel

private def box19941_3_gram118_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram118_run0.bind (run row19941Orientation.signs 8 0x63b563a5a3756375a5b375b35362b632))).map Grid.toRows)
private def box19941_3_gram118_run32 : Option (Grid 12) := box19941_3_gram118_run32Rows.map Grid.ofRows
private theorem box19941_3_gram118_run32_eq : (box19941_3_gram118_run0.bind (run row19941Orientation.signs 8 0x63b563a5a3756375a5b375b35362b632)) = box19941_3_gram118_run32 := by decide +kernel

private theorem box19941_3_gram118_run : box19941_3_gram117_left.bind (run row19941Orientation.signs 40 0x63b563a5a3756375a5b375b35362b6326532b671b741632061203210b6a765a721b575b4a5b3a653b2536052653250b1632074baa3b7a5b3b073605250b1b74174baa3b770b4b73074ba70b4b073b731) = box19941_3_gram118_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x63b563a5a3756375a5b375b35362b6326532b671b741632061203210b6a765a721b575b4a5b3a653b2536052653250b1632074baa3b7a5b3b073605250b1b74174baa3b770b4b73074ba70b4b073b731 box19941_3_gram118_run0_eq (box19941_3_gram118_run32_eq)

def box19941_3_gram118 : Tree 12 := .close 40 0x63b563a5a3756375a5b375b35362b6326532b671b741632061203210b6a765a721b575b4a5b3a653b2536052653250b1632074baa3b7a5b3b073605250b1b74174baa3b770b4b73074ba70b4b073b731
private theorem box19941_3_gram118_checked : box19941_3_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram117_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram118_run (by decide +kernel)

private def box19941_3_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram117_right.bind (run row19941Orientation.signs 6 0xb251b2312130321021b3b253))).map Grid.toRows)
private def box19941_3_gram119_run0 : Option (Grid 12) := box19941_3_gram119_run0Rows.map Grid.ofRows
private theorem box19941_3_gram119_run0_eq : (box19941_3_gram117_right.bind (run row19941Orientation.signs 6 0xb251b2312130321021b3b253)) = box19941_3_gram119_run0 := by decide +kernel

private theorem box19941_3_gram119_run : box19941_3_gram117_right.bind (run row19941Orientation.signs 6 0xb251b2312130321021b3b253) = box19941_3_gram119_run0 :=
  box19941_3_gram119_run0_eq

def box19941_3_gram119 : Tree 12 := .close 6 0xb251b2312130321021b3b253
private theorem box19941_3_gram119_checked : box19941_3_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram117_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram119_run (by decide +kernel)

def box19941_3_gram117 : Tree 12 := .split 31 0x74bab7212130321021b570b4b073b253725372b1b7212130321021b570b4b25372532130321074baa5b1b051b72150212130321021b5a1b4b25354b1b251 3 11 (-86208089128673) box19941_3_gram118 box19941_3_gram119
private theorem box19941_3_gram117_checked : box19941_3_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram115_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram117_run box19941_3_gram117_left_eq box19941_3_gram117_right_eq box19941_3_gram118_checked box19941_3_gram119_checked

def box19941_3_gram115 : Tree 12 := .split 0 0x0 1 11 (86208089128671) box19941_3_gram116 box19941_3_gram117
private theorem box19941_3_gram115_checked : box19941_3_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram109_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram115_run box19941_3_gram115_left_eq box19941_3_gram115_right_eq box19941_3_gram116_checked box19941_3_gram117_checked

def box19941_3_gram109 : Tree 12 := .split 0 0x0 4 11 (62544355963930) box19941_3_gram110 box19941_3_gram115
private theorem box19941_3_gram109_checked : box19941_3_gram109.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram107_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram109_run box19941_3_gram109_left_eq box19941_3_gram109_right_eq box19941_3_gram110_checked box19941_3_gram115_checked

def box19941_3_gram107 : Tree 12 := .split 0 0x0 1 11 (62544355963930) box19941_3_gram108 box19941_3_gram109
private theorem box19941_3_gram107_checked : box19941_3_gram107.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram106_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram107_run box19941_3_gram107_left_eq box19941_3_gram107_right_eq box19941_3_gram108_checked box19941_3_gram109_checked

private def box19941_3_gram120_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram106_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_3_gram120_run0 : Option (Grid 12) := box19941_3_gram120_run0Rows.map Grid.ofRows
private theorem box19941_3_gram120_run0_eq : (box19941_3_gram106_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_3_gram120_run0 := by decide +kernel

private theorem box19941_3_gram120_run : box19941_3_gram106_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_3_gram120_run0 :=
  box19941_3_gram120_run0_eq

def box19941_3_gram120 : Tree 12 := .close 2 0xb352b231
private theorem box19941_3_gram120_checked : box19941_3_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram106_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram120_run (by decide +kernel)

def box19941_3_gram106 : Tree 12 := .split 0 0x0 3 11 (-62544355963931) box19941_3_gram107 box19941_3_gram120
private theorem box19941_3_gram106_checked : box19941_3_gram106.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram105_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram106_run box19941_3_gram106_left_eq box19941_3_gram106_right_eq box19941_3_gram107_checked box19941_3_gram120_checked

private theorem box19941_3_gram121_run : box19941_3_gram105_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram105_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram105_right

private def box19941_3_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram105_right 0 0 3 11 (-62544355963931) false).map Grid.toRows)
private def box19941_3_gram121_left : Option (Grid 12) := box19941_3_gram121_leftRows.map Grid.ofRows
private theorem box19941_3_gram121_left_eq : splitChild? row19941Orientation.signs box19941_3_gram105_right 0 0 3 11 (-62544355963931) false = box19941_3_gram121_left := by decide +kernel

private def box19941_3_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram105_right 0 0 3 11 (-62544355963931) true).map Grid.toRows)
private def box19941_3_gram121_right : Option (Grid 12) := box19941_3_gram121_rightRows.map Grid.ofRows
private theorem box19941_3_gram121_right_eq : splitChild? row19941Orientation.signs box19941_3_gram105_right 0 0 3 11 (-62544355963931) true = box19941_3_gram121_right := by decide +kernel

private theorem box19941_3_gram122_run : box19941_3_gram121_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram121_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram121_left

private def box19941_3_gram122_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram121_left 0 0 4 11 (157199288622896) false).map Grid.toRows)
private def box19941_3_gram122_left : Option (Grid 12) := box19941_3_gram122_leftRows.map Grid.ofRows
private theorem box19941_3_gram122_left_eq : splitChild? row19941Orientation.signs box19941_3_gram121_left 0 0 4 11 (157199288622896) false = box19941_3_gram122_left := by decide +kernel

private def box19941_3_gram122_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram121_left 0 0 4 11 (157199288622896) true).map Grid.toRows)
private def box19941_3_gram122_right : Option (Grid 12) := box19941_3_gram122_rightRows.map Grid.ofRows
private theorem box19941_3_gram122_right_eq : splitChild? row19941Orientation.signs box19941_3_gram121_left 0 0 4 11 (157199288622896) true = box19941_3_gram122_right := by decide +kernel

private theorem box19941_3_gram123_run : box19941_3_gram122_left.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram122_left :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram122_left

private def box19941_3_gram123_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram122_left 0 0 1 11 (62544355963930) false).map Grid.toRows)
private def box19941_3_gram123_left : Option (Grid 12) := box19941_3_gram123_leftRows.map Grid.ofRows
private theorem box19941_3_gram123_left_eq : splitChild? row19941Orientation.signs box19941_3_gram122_left 0 0 1 11 (62544355963930) false = box19941_3_gram123_left := by decide +kernel

private def box19941_3_gram123_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram122_left 0 0 1 11 (62544355963930) true).map Grid.toRows)
private def box19941_3_gram123_right : Option (Grid 12) := box19941_3_gram123_rightRows.map Grid.ofRows
private theorem box19941_3_gram123_right_eq : splitChild? row19941Orientation.signs box19941_3_gram122_left 0 0 1 11 (62544355963930) true = box19941_3_gram123_right := by decide +kernel

private def box19941_3_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram123_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_3_gram124_run0 : Option (Grid 12) := box19941_3_gram124_run0Rows.map Grid.ofRows
private theorem box19941_3_gram124_run0_eq : (box19941_3_gram123_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_3_gram124_run0 := by decide +kernel

private theorem box19941_3_gram124_run : box19941_3_gram123_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_3_gram124_run0 :=
  box19941_3_gram124_run0_eq

def box19941_3_gram124 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_3_gram124_checked : box19941_3_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram123_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram124_run (by decide +kernel)

private theorem box19941_3_gram125_run : box19941_3_gram123_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram123_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram123_right

private def box19941_3_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram123_right 0 0 1 11 (86208089128671) false).map Grid.toRows)
private def box19941_3_gram125_left : Option (Grid 12) := box19941_3_gram125_leftRows.map Grid.ofRows
private theorem box19941_3_gram125_left_eq : splitChild? row19941Orientation.signs box19941_3_gram123_right 0 0 1 11 (86208089128671) false = box19941_3_gram125_left := by decide +kernel

private def box19941_3_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram123_right 0 0 1 11 (86208089128671) true).map Grid.toRows)
private def box19941_3_gram125_right : Option (Grid 12) := box19941_3_gram125_rightRows.map Grid.ofRows
private theorem box19941_3_gram125_right_eq : splitChild? row19941Orientation.signs box19941_3_gram123_right 0 0 1 11 (86208089128671) true = box19941_3_gram125_right := by decide +kernel

private def box19941_3_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram125_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251))).map Grid.toRows)
private def box19941_3_gram126_run0 : Option (Grid 12) := box19941_3_gram126_run0Rows.map Grid.ofRows
private theorem box19941_3_gram126_run0_eq : (box19941_3_gram125_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251)) = box19941_3_gram126_run0 := by decide +kernel

private theorem box19941_3_gram126_run : box19941_3_gram125_left.bind (run row19941Orientation.signs 8 0x536232b1b2512130321021b5b253b251) = box19941_3_gram126_run0 :=
  box19941_3_gram126_run0_eq

def box19941_3_gram126 : Tree 12 := .close 8 0x536232b1b2512130321021b5b253b251
private theorem box19941_3_gram126_checked : box19941_3_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram125_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram126_run (by decide +kernel)

private def box19941_3_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram125_right.bind (run row19941Orientation.signs 7 0xb7a474b1b74174bab721b253b251))).map Grid.toRows)
private def box19941_3_gram127_run0 : Option (Grid 12) := box19941_3_gram127_run0Rows.map Grid.ofRows
private theorem box19941_3_gram127_run0_eq : (box19941_3_gram125_right.bind (run row19941Orientation.signs 7 0xb7a474b1b74174bab721b253b251)) = box19941_3_gram127_run0 := by decide +kernel

private theorem box19941_3_gram127_run : box19941_3_gram125_right.bind (run row19941Orientation.signs 7 0xb7a474b1b74174bab721b253b251) = box19941_3_gram127_run0 :=
  box19941_3_gram127_run0_eq

def box19941_3_gram127 : Tree 12 := .close 7 0xb7a474b1b74174bab721b253b251
private theorem box19941_3_gram127_checked : box19941_3_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram125_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram127_run (by decide +kernel)

def box19941_3_gram125 : Tree 12 := .split 0 0x0 1 11 (86208089128671) box19941_3_gram126 box19941_3_gram127
private theorem box19941_3_gram125_checked : box19941_3_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram123_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram125_run box19941_3_gram125_left_eq box19941_3_gram125_right_eq box19941_3_gram126_checked box19941_3_gram127_checked

def box19941_3_gram123 : Tree 12 := .split 0 0x0 1 11 (62544355963930) box19941_3_gram124 box19941_3_gram125
private theorem box19941_3_gram123_checked : box19941_3_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram122_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram123_run box19941_3_gram123_left_eq box19941_3_gram123_right_eq box19941_3_gram124_checked box19941_3_gram125_checked

private theorem box19941_3_gram128_run : box19941_3_gram122_right.bind (run row19941Orientation.signs 0 0x0) = box19941_3_gram122_right :=
  run_from_zero row19941Orientation.signs 0 box19941_3_gram122_right

private def box19941_3_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram122_right 0 0 1 11 (66611726483044) false).map Grid.toRows)
private def box19941_3_gram128_left : Option (Grid 12) := box19941_3_gram128_leftRows.map Grid.ofRows
private theorem box19941_3_gram128_left_eq : splitChild? row19941Orientation.signs box19941_3_gram122_right 0 0 1 11 (66611726483044) false = box19941_3_gram128_left := by decide +kernel

private def box19941_3_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_3_gram122_right 0 0 1 11 (66611726483044) true).map Grid.toRows)
private def box19941_3_gram128_right : Option (Grid 12) := box19941_3_gram128_rightRows.map Grid.ofRows
private theorem box19941_3_gram128_right_eq : splitChild? row19941Orientation.signs box19941_3_gram122_right 0 0 1 11 (66611726483044) true = box19941_3_gram128_right := by decide +kernel

private def box19941_3_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram128_left.bind (run row19941Orientation.signs 3 0x312032b5b231))).map Grid.toRows)
private def box19941_3_gram129_run0 : Option (Grid 12) := box19941_3_gram129_run0Rows.map Grid.ofRows
private theorem box19941_3_gram129_run0_eq : (box19941_3_gram128_left.bind (run row19941Orientation.signs 3 0x312032b5b231)) = box19941_3_gram129_run0 := by decide +kernel

private theorem box19941_3_gram129_run : box19941_3_gram128_left.bind (run row19941Orientation.signs 3 0x312032b5b231) = box19941_3_gram129_run0 :=
  box19941_3_gram129_run0_eq

def box19941_3_gram129 : Tree 12 := .close 3 0x312032b5b231
private theorem box19941_3_gram129_checked : box19941_3_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram128_left = true :=
  Tree.checkToFrom_close_eq box19941_3_gram129_run (by decide +kernel)

private def box19941_3_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram128_right.bind (run row19941Orientation.signs 20 0x715275b172b1b7a17251754174ba71bab1a7b7a4b74174bab7212130321021b5a1b4b25354b1b251))).map Grid.toRows)
private def box19941_3_gram130_run0 : Option (Grid 12) := box19941_3_gram130_run0Rows.map Grid.ofRows
private theorem box19941_3_gram130_run0_eq : (box19941_3_gram128_right.bind (run row19941Orientation.signs 20 0x715275b172b1b7a17251754174ba71bab1a7b7a4b74174bab7212130321021b5a1b4b25354b1b251)) = box19941_3_gram130_run0 := by decide +kernel

private theorem box19941_3_gram130_run : box19941_3_gram128_right.bind (run row19941Orientation.signs 20 0x715275b172b1b7a17251754174ba71bab1a7b7a4b74174bab7212130321021b5a1b4b25354b1b251) = box19941_3_gram130_run0 :=
  box19941_3_gram130_run0_eq

def box19941_3_gram130 : Tree 12 := .close 20 0x715275b172b1b7a17251754174ba71bab1a7b7a4b74174bab7212130321021b5a1b4b25354b1b251
private theorem box19941_3_gram130_checked : box19941_3_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram128_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram130_run (by decide +kernel)

def box19941_3_gram128 : Tree 12 := .split 0 0x0 1 11 (66611726483044) box19941_3_gram129 box19941_3_gram130
private theorem box19941_3_gram128_checked : box19941_3_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram122_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram128_run box19941_3_gram128_left_eq box19941_3_gram128_right_eq box19941_3_gram129_checked box19941_3_gram130_checked

def box19941_3_gram122 : Tree 12 := .split 0 0x0 4 11 (157199288622896) box19941_3_gram123 box19941_3_gram128
private theorem box19941_3_gram122_checked : box19941_3_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram121_left = true :=
  Tree.checkToFrom_split_eq box19941_3_gram122_run box19941_3_gram122_left_eq box19941_3_gram122_right_eq box19941_3_gram123_checked box19941_3_gram128_checked

private def box19941_3_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_3_gram121_right.bind (run row19941Orientation.signs 2 0xb352b231))).map Grid.toRows)
private def box19941_3_gram131_run0 : Option (Grid 12) := box19941_3_gram131_run0Rows.map Grid.ofRows
private theorem box19941_3_gram131_run0_eq : (box19941_3_gram121_right.bind (run row19941Orientation.signs 2 0xb352b231)) = box19941_3_gram131_run0 := by decide +kernel

private theorem box19941_3_gram131_run : box19941_3_gram121_right.bind (run row19941Orientation.signs 2 0xb352b231) = box19941_3_gram131_run0 :=
  box19941_3_gram131_run0_eq

def box19941_3_gram131 : Tree 12 := .close 2 0xb352b231
private theorem box19941_3_gram131_checked : box19941_3_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_3_gram131_run (by decide +kernel)

def box19941_3_gram121 : Tree 12 := .split 0 0x0 3 11 (-62544355963931) box19941_3_gram122 box19941_3_gram131
private theorem box19941_3_gram121_checked : box19941_3_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram105_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram121_run box19941_3_gram121_left_eq box19941_3_gram121_right_eq box19941_3_gram122_checked box19941_3_gram131_checked

def box19941_3_gram105 : Tree 12 := .split 0 0x0 4 11 (109871822293413) box19941_3_gram106 box19941_3_gram121
theorem box19941_3_gram105_checked : box19941_3_gram105.checkToFrom row19941Orientation.signs (fun _ => false) box19941_3_gram1_right = true :=
  Tree.checkToFrom_split_eq box19941_3_gram105_run box19941_3_gram105_left_eq box19941_3_gram105_right_eq box19941_3_gram106_checked box19941_3_gram121_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
