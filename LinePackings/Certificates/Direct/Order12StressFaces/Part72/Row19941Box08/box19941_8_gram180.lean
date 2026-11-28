module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box08.Bounds

/-! # Gram checks for row 19941 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_8_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram0_right.bind (run row19941Orientation.signs 25 0x6571725361538230213032102153213063206120321021536052502121303210215375326032213032102153b35121303210))).map Grid.toRows)
private def box19941_8_gram180_run0 : Option (Grid 12) := box19941_8_gram180_run0Rows.map Grid.ofRows
private theorem box19941_8_gram180_run0_eq : (box19941_8_gram0_right.bind (run row19941Orientation.signs 25 0x6571725361538230213032102153213063206120321021536052502121303210215375326032213032102153b35121303210)) = box19941_8_gram180_run0 := by decide +kernel

private theorem box19941_8_gram180_run : box19941_8_gram0_right.bind (run row19941Orientation.signs 25 0x6571725361538230213032102153213063206120321021536052502121303210215375326032213032102153b35121303210) = box19941_8_gram180_run0 :=
  box19941_8_gram180_run0_eq

private def box19941_8_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram180_run0 0 0 4 11 (111677642323810) false).map Grid.toRows)
private def box19941_8_gram180_left : Option (Grid 12) := box19941_8_gram180_leftRows.map Grid.ofRows
private theorem box19941_8_gram180_left_eq : splitChild? row19941Orientation.signs box19941_8_gram180_run0 0 0 4 11 (111677642323810) false = box19941_8_gram180_left := by decide +kernel

private def box19941_8_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram180_run0 0 0 4 11 (111677642323810) true).map Grid.toRows)
private def box19941_8_gram180_right : Option (Grid 12) := box19941_8_gram180_rightRows.map Grid.ofRows
private theorem box19941_8_gram180_right_eq : splitChild? row19941Orientation.signs box19941_8_gram180_run0 0 0 4 11 (111677642323810) true = box19941_8_gram180_right := by decide +kernel

private theorem box19941_8_gram181_run : box19941_8_gram180_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram180_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram180_left

private def box19941_8_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram180_left 0 0 3 11 (-81192799184421) false).map Grid.toRows)
private def box19941_8_gram181_left : Option (Grid 12) := box19941_8_gram181_leftRows.map Grid.ofRows
private theorem box19941_8_gram181_left_eq : splitChild? row19941Orientation.signs box19941_8_gram180_left 0 0 3 11 (-81192799184421) false = box19941_8_gram181_left := by decide +kernel

private def box19941_8_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram180_left 0 0 3 11 (-81192799184421) true).map Grid.toRows)
private def box19941_8_gram181_right : Option (Grid 12) := box19941_8_gram181_rightRows.map Grid.ofRows
private theorem box19941_8_gram181_right_eq : splitChild? row19941Orientation.signs box19941_8_gram180_left 0 0 3 11 (-81192799184421) true = box19941_8_gram181_right := by decide +kernel

private def box19941_8_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram181_left.bind (run row19941Orientation.signs 1 0xb251))).map Grid.toRows)
private def box19941_8_gram182_run0 : Option (Grid 12) := box19941_8_gram182_run0Rows.map Grid.ofRows
private theorem box19941_8_gram182_run0_eq : (box19941_8_gram181_left.bind (run row19941Orientation.signs 1 0xb251)) = box19941_8_gram182_run0 := by decide +kernel

private theorem box19941_8_gram182_run : box19941_8_gram181_left.bind (run row19941Orientation.signs 1 0xb251) = box19941_8_gram182_run0 :=
  box19941_8_gram182_run0_eq

private def box19941_8_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram182_run0 0 0 4 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram182_left : Option (Grid 12) := box19941_8_gram182_leftRows.map Grid.ofRows
private theorem box19941_8_gram182_left_eq : splitChild? row19941Orientation.signs box19941_8_gram182_run0 0 0 4 11 (64791291125860) false = box19941_8_gram182_left := by decide +kernel

private def box19941_8_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram182_run0 0 0 4 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram182_right : Option (Grid 12) := box19941_8_gram182_rightRows.map Grid.ofRows
private theorem box19941_8_gram182_right_eq : splitChild? row19941Orientation.signs box19941_8_gram182_run0 0 0 4 11 (64791291125860) true = box19941_8_gram182_right := by decide +kernel

private def box19941_8_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram182_left.bind (run row19941Orientation.signs 2 0xa1b4b041))).map Grid.toRows)
private def box19941_8_gram183_run0 : Option (Grid 12) := box19941_8_gram183_run0Rows.map Grid.ofRows
private theorem box19941_8_gram183_run0_eq : (box19941_8_gram182_left.bind (run row19941Orientation.signs 2 0xa1b4b041)) = box19941_8_gram183_run0 := by decide +kernel

private theorem box19941_8_gram183_run : box19941_8_gram182_left.bind (run row19941Orientation.signs 2 0xa1b4b041) = box19941_8_gram183_run0 :=
  box19941_8_gram183_run0_eq

private def box19941_8_gram183_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram183_run0 0 0 1 11 (147073000278941) false).map Grid.toRows)
private def box19941_8_gram183_left : Option (Grid 12) := box19941_8_gram183_leftRows.map Grid.ofRows
private theorem box19941_8_gram183_left_eq : splitChild? row19941Orientation.signs box19941_8_gram183_run0 0 0 1 11 (147073000278941) false = box19941_8_gram183_left := by decide +kernel

private def box19941_8_gram183_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram183_run0 0 0 1 11 (147073000278941) true).map Grid.toRows)
private def box19941_8_gram183_right : Option (Grid 12) := box19941_8_gram183_rightRows.map Grid.ofRows
private theorem box19941_8_gram183_right_eq : splitChild? row19941Orientation.signs box19941_8_gram183_run0 0 0 1 11 (147073000278941) true = box19941_8_gram183_right := by decide +kernel

private def box19941_8_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram183_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731))).map Grid.toRows)
private def box19941_8_gram184_run0 : Option (Grid 12) := box19941_8_gram184_run0Rows.map Grid.ofRows
private theorem box19941_8_gram184_run0_eq : (box19941_8_gram183_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731)) = box19941_8_gram184_run0 := by decide +kernel

private theorem box19941_8_gram184_run : box19941_8_gram183_left.bind (run row19941Orientation.signs 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731) = box19941_8_gram184_run0 :=
  box19941_8_gram184_run0_eq

private def box19941_8_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram184_run0 0 0 3 11 (-107020218823531) false).map Grid.toRows)
private def box19941_8_gram184_left : Option (Grid 12) := box19941_8_gram184_leftRows.map Grid.ofRows
private theorem box19941_8_gram184_left_eq : splitChild? row19941Orientation.signs box19941_8_gram184_run0 0 0 3 11 (-107020218823531) false = box19941_8_gram184_left := by decide +kernel

private def box19941_8_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram184_run0 0 0 3 11 (-107020218823531) true).map Grid.toRows)
private def box19941_8_gram184_right : Option (Grid 12) := box19941_8_gram184_rightRows.map Grid.ofRows
private theorem box19941_8_gram184_right_eq : splitChild? row19941Orientation.signs box19941_8_gram184_run0 0 0 3 11 (-107020218823531) true = box19941_8_gram184_right := by decide +kernel

private def box19941_8_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram184_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram185_run0 : Option (Grid 12) := box19941_8_gram185_run0Rows.map Grid.ofRows
private theorem box19941_8_gram185_run0_eq : (box19941_8_gram184_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram185_run0 := by decide +kernel

private theorem box19941_8_gram185_run : box19941_8_gram184_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram185_run0 :=
  box19941_8_gram185_run0_eq

def box19941_8_gram185 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram185_checked : box19941_8_gram185.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram184_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram185_run (by decide +kernel)

private def box19941_8_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram184_right.bind (run row19941Orientation.signs 8 0xa0b375baa054a5b3a532a032a2b3b253))).map Grid.toRows)
private def box19941_8_gram186_run0 : Option (Grid 12) := box19941_8_gram186_run0Rows.map Grid.ofRows
private theorem box19941_8_gram186_run0_eq : (box19941_8_gram184_right.bind (run row19941Orientation.signs 8 0xa0b375baa054a5b3a532a032a2b3b253)) = box19941_8_gram186_run0 := by decide +kernel

private theorem box19941_8_gram186_run : box19941_8_gram184_right.bind (run row19941Orientation.signs 8 0xa0b375baa054a5b3a532a032a2b3b253) = box19941_8_gram186_run0 :=
  box19941_8_gram186_run0_eq

private def box19941_8_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram186_run0 0 0 4 11 (41348115526885) false).map Grid.toRows)
private def box19941_8_gram186_left : Option (Grid 12) := box19941_8_gram186_leftRows.map Grid.ofRows
private theorem box19941_8_gram186_left_eq : splitChild? row19941Orientation.signs box19941_8_gram186_run0 0 0 4 11 (41348115526885) false = box19941_8_gram186_left := by decide +kernel

private def box19941_8_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram186_run0 0 0 4 11 (41348115526885) true).map Grid.toRows)
private def box19941_8_gram186_right : Option (Grid 12) := box19941_8_gram186_rightRows.map Grid.ofRows
private theorem box19941_8_gram186_right_eq : splitChild? row19941Orientation.signs box19941_8_gram186_run0 0 0 4 11 (41348115526885) true = box19941_8_gram186_right := by decide +kernel

private def box19941_8_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram186_left.bind (run row19941Orientation.signs 14 0xa27672a3a653a2537253653253a1a351a531a13075baa5b4a1b4a0b4))).map Grid.toRows)
private def box19941_8_gram187_run0 : Option (Grid 12) := box19941_8_gram187_run0Rows.map Grid.ofRows
private theorem box19941_8_gram187_run0_eq : (box19941_8_gram186_left.bind (run row19941Orientation.signs 14 0xa27672a3a653a2537253653253a1a351a531a13075baa5b4a1b4a0b4)) = box19941_8_gram187_run0 := by decide +kernel

private theorem box19941_8_gram187_run : box19941_8_gram186_left.bind (run row19941Orientation.signs 14 0xa27672a3a653a2537253653253a1a351a531a13075baa5b4a1b4a0b4) = box19941_8_gram187_run0 :=
  box19941_8_gram187_run0_eq

def box19941_8_gram187 : Tree 12 := .close 14 0xa27672a3a653a2537253653253a1a351a531a13075baa5b4a1b4a0b4
private theorem box19941_8_gram187_checked : box19941_8_gram187.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram186_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram187_run (by decide +kernel)

private def box19941_8_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram186_right.bind (run row19941Orientation.signs 29 0x74bab75474ba75b4b7546532632074ba75b4b754605274a575b450b4b073a6536532a341632074a575b470b4b7546052435174a5a5b450b454b1))).map Grid.toRows)
private def box19941_8_gram188_run0 : Option (Grid 12) := box19941_8_gram188_run0Rows.map Grid.ofRows
private theorem box19941_8_gram188_run0_eq : (box19941_8_gram186_right.bind (run row19941Orientation.signs 29 0x74bab75474ba75b4b7546532632074ba75b4b754605274a575b450b4b073a6536532a341632074a575b470b4b7546052435174a5a5b450b454b1)) = box19941_8_gram188_run0 := by decide +kernel

private theorem box19941_8_gram188_run : box19941_8_gram186_right.bind (run row19941Orientation.signs 29 0x74bab75474ba75b4b7546532632074ba75b4b754605274a575b450b4b073a6536532a341632074a575b470b4b7546052435174a5a5b450b454b1) = box19941_8_gram188_run0 :=
  box19941_8_gram188_run0_eq

private def box19941_8_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram188_run0 0 0 1 11 (129375321301375) false).map Grid.toRows)
private def box19941_8_gram188_left : Option (Grid 12) := box19941_8_gram188_leftRows.map Grid.ofRows
private theorem box19941_8_gram188_left_eq : splitChild? row19941Orientation.signs box19941_8_gram188_run0 0 0 1 11 (129375321301375) false = box19941_8_gram188_left := by decide +kernel

private def box19941_8_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram188_run0 0 0 1 11 (129375321301375) true).map Grid.toRows)
private def box19941_8_gram188_right : Option (Grid 12) := box19941_8_gram188_rightRows.map Grid.ofRows
private theorem box19941_8_gram188_right_eq : splitChild? row19941Orientation.signs box19941_8_gram188_run0 0 0 1 11 (129375321301375) true = box19941_8_gram188_right := by decide +kernel

private def box19941_8_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram188_left.bind (run row19941Orientation.signs 24 0x63a5a6756375a36575b4a5b3a653745353626532a34165a7637575b4b7546532435174ba6375a5b475b4a1b4b75454b1))).map Grid.toRows)
private def box19941_8_gram189_run0 : Option (Grid 12) := box19941_8_gram189_run0Rows.map Grid.ofRows
private theorem box19941_8_gram189_run0_eq : (box19941_8_gram188_left.bind (run row19941Orientation.signs 24 0x63a5a6756375a36575b4a5b3a653745353626532a34165a7637575b4b7546532435174ba6375a5b475b4a1b4b75454b1)) = box19941_8_gram189_run0 := by decide +kernel

private theorem box19941_8_gram189_run : box19941_8_gram188_left.bind (run row19941Orientation.signs 24 0x63a5a6756375a36575b4a5b3a653745353626532a34165a7637575b4b7546532435174ba6375a5b475b4a1b4b75454b1) = box19941_8_gram189_run0 :=
  box19941_8_gram189_run0_eq

def box19941_8_gram189 : Tree 12 := .close 24 0x63a5a6756375a36575b4a5b3a653745353626532a34165a7637575b4b7546532435174ba6375a5b475b4a1b4b75454b1
private theorem box19941_8_gram189_checked : box19941_8_gram189.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram188_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram189_run (by decide +kernel)

private def box19941_8_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram188_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram190_run0 : Option (Grid 12) := box19941_8_gram190_run0Rows.map Grid.ofRows
private theorem box19941_8_gram190_run0_eq : (box19941_8_gram188_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram190_run0 := by decide +kernel

private theorem box19941_8_gram190_run : box19941_8_gram188_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram190_run0 :=
  box19941_8_gram190_run0_eq

def box19941_8_gram190 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram190_checked : box19941_8_gram190.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram188_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram190_run (by decide +kernel)

def box19941_8_gram188 : Tree 12 := .split 29 0x74bab75474ba75b4b7546532632074ba75b4b754605274a575b450b4b073a6536532a341632074a575b470b4b7546052435174a5a5b450b454b1 1 11 (129375321301375) box19941_8_gram189 box19941_8_gram190
private theorem box19941_8_gram188_checked : box19941_8_gram188.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram186_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram188_run box19941_8_gram188_left_eq box19941_8_gram188_right_eq box19941_8_gram189_checked box19941_8_gram190_checked

def box19941_8_gram186 : Tree 12 := .split 8 0xa0b375baa054a5b3a532a032a2b3b253 4 11 (41348115526885) box19941_8_gram187 box19941_8_gram188
private theorem box19941_8_gram186_checked : box19941_8_gram186.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram184_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram186_run box19941_8_gram186_left_eq box19941_8_gram186_right_eq box19941_8_gram187_checked box19941_8_gram188_checked

def box19941_8_gram184 : Tree 12 := .split 10 0xa34174304351a2b5a5b4a5b154b1b251b051b731 3 11 (-107020218823531) box19941_8_gram185 box19941_8_gram186
private theorem box19941_8_gram184_checked : box19941_8_gram184.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram183_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram184_run box19941_8_gram184_left_eq box19941_8_gram184_right_eq box19941_8_gram185_checked box19941_8_gram186_checked

private def box19941_8_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram183_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram191_run0 : Option (Grid 12) := box19941_8_gram191_run0Rows.map Grid.ofRows
private theorem box19941_8_gram191_run0_eq : (box19941_8_gram183_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram191_run0 := by decide +kernel

private theorem box19941_8_gram191_run : box19941_8_gram183_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram191_run0 :=
  box19941_8_gram191_run0_eq

def box19941_8_gram191 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram191_checked : box19941_8_gram191.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram183_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram191_run (by decide +kernel)

def box19941_8_gram183 : Tree 12 := .split 2 0xa1b4b041 1 11 (147073000278941) box19941_8_gram184 box19941_8_gram191
private theorem box19941_8_gram183_checked : box19941_8_gram183.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram182_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram183_run box19941_8_gram183_left_eq box19941_8_gram183_right_eq box19941_8_gram184_checked box19941_8_gram191_checked

private theorem box19941_8_gram192_run : box19941_8_gram182_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram182_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram182_right

private def box19941_8_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram182_right 0 0 1 11 (145386579318104) false).map Grid.toRows)
private def box19941_8_gram192_left : Option (Grid 12) := box19941_8_gram192_leftRows.map Grid.ofRows
private theorem box19941_8_gram192_left_eq : splitChild? row19941Orientation.signs box19941_8_gram182_right 0 0 1 11 (145386579318104) false = box19941_8_gram192_left := by decide +kernel

private def box19941_8_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram182_right 0 0 1 11 (145386579318104) true).map Grid.toRows)
private def box19941_8_gram192_right : Option (Grid 12) := box19941_8_gram192_rightRows.map Grid.ofRows
private theorem box19941_8_gram192_right_eq : splitChild? row19941Orientation.signs box19941_8_gram182_right 0 0 1 11 (145386579318104) true = box19941_8_gram192_right := by decide +kernel

private def box19941_8_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram192_left.bind (run row19941Orientation.signs 8 0xb073b34170b4435174ba54b1b051b731))).map Grid.toRows)
private def box19941_8_gram193_run0 : Option (Grid 12) := box19941_8_gram193_run0Rows.map Grid.ofRows
private theorem box19941_8_gram193_run0_eq : (box19941_8_gram192_left.bind (run row19941Orientation.signs 8 0xb073b34170b4435174ba54b1b051b731)) = box19941_8_gram193_run0 := by decide +kernel

private theorem box19941_8_gram193_run : box19941_8_gram192_left.bind (run row19941Orientation.signs 8 0xb073b34170b4435174ba54b1b051b731) = box19941_8_gram193_run0 :=
  box19941_8_gram193_run0_eq

private def box19941_8_gram193_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram193_run0 0 0 4 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram193_left : Option (Grid 12) := box19941_8_gram193_leftRows.map Grid.ofRows
private theorem box19941_8_gram193_left_eq : splitChild? row19941Orientation.signs box19941_8_gram193_run0 0 0 4 11 (88234466724835) false = box19941_8_gram193_left := by decide +kernel

private def box19941_8_gram193_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram193_run0 0 0 4 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram193_right : Option (Grid 12) := box19941_8_gram193_rightRows.map Grid.ofRows
private theorem box19941_8_gram193_right_eq : splitChild? row19941Orientation.signs box19941_8_gram193_run0 0 0 4 11 (88234466724835) true = box19941_8_gram193_right := by decide +kernel

private def box19941_8_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram193_left.bind (run row19941Orientation.signs 2 0x75b4a354))).map Grid.toRows)
private def box19941_8_gram194_run0 : Option (Grid 12) := box19941_8_gram194_run0Rows.map Grid.ofRows
private theorem box19941_8_gram194_run0_eq : (box19941_8_gram193_left.bind (run row19941Orientation.signs 2 0x75b4a354)) = box19941_8_gram194_run0 := by decide +kernel

private theorem box19941_8_gram194_run : box19941_8_gram193_left.bind (run row19941Orientation.signs 2 0x75b4a354) = box19941_8_gram194_run0 :=
  box19941_8_gram194_run0_eq

private def box19941_8_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram194_run0 0 0 1 11 (128532110820957) false).map Grid.toRows)
private def box19941_8_gram194_left : Option (Grid 12) := box19941_8_gram194_leftRows.map Grid.ofRows
private theorem box19941_8_gram194_left_eq : splitChild? row19941Orientation.signs box19941_8_gram194_run0 0 0 1 11 (128532110820957) false = box19941_8_gram194_left := by decide +kernel

private def box19941_8_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram194_run0 0 0 1 11 (128532110820957) true).map Grid.toRows)
private def box19941_8_gram194_right : Option (Grid 12) := box19941_8_gram194_rightRows.map Grid.ofRows
private theorem box19941_8_gram194_right_eq : splitChild? row19941Orientation.signs box19941_8_gram194_run0 0 0 1 11 (128532110820957) true = box19941_8_gram194_right := by decide +kernel

private def box19941_8_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram194_left.bind (run row19941Orientation.signs 15 0x5362635265a7637575b4a6536532632074baa375a5b4b754605254b150b1))).map Grid.toRows)
private def box19941_8_gram195_run0 : Option (Grid 12) := box19941_8_gram195_run0Rows.map Grid.ofRows
private theorem box19941_8_gram195_run0_eq : (box19941_8_gram194_left.bind (run row19941Orientation.signs 15 0x5362635265a7637575b4a6536532632074baa375a5b4b754605254b150b1)) = box19941_8_gram195_run0 := by decide +kernel

private theorem box19941_8_gram195_run : box19941_8_gram194_left.bind (run row19941Orientation.signs 15 0x5362635265a7637575b4a6536532632074baa375a5b4b754605254b150b1) = box19941_8_gram195_run0 :=
  box19941_8_gram195_run0_eq

def box19941_8_gram195 : Tree 12 := .close 15 0x5362635265a7637575b4a6536532632074baa375a5b4b754605254b150b1
private theorem box19941_8_gram195_checked : box19941_8_gram195.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram194_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram195_run (by decide +kernel)

private def box19941_8_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram194_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram196_run0 : Option (Grid 12) := box19941_8_gram196_run0Rows.map Grid.ofRows
private theorem box19941_8_gram196_run0_eq : (box19941_8_gram194_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram196_run0 := by decide +kernel

private theorem box19941_8_gram196_run : box19941_8_gram194_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram196_run0 :=
  box19941_8_gram196_run0_eq

def box19941_8_gram196 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram196_checked : box19941_8_gram196.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram194_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram196_run (by decide +kernel)

def box19941_8_gram194 : Tree 12 := .split 2 0x75b4a354 1 11 (128532110820957) box19941_8_gram195 box19941_8_gram196
private theorem box19941_8_gram194_checked : box19941_8_gram194.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram193_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram194_run box19941_8_gram194_left_eq box19941_8_gram194_right_eq box19941_8_gram195_checked box19941_8_gram196_checked

private def box19941_8_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram193_right.bind (run row19941Orientation.signs 32 0x653263b0b69063203210b6a765a775b4a674a5b32153536290626052653292b19081b741904164b074ba65a764a775b4b974a674917465b2b671b74164b074baa3b7b6a797b491a4a974a67481b3b073b253b671b741b34174ba4351b74174baa5b4a1b454b1b741))).map Grid.toRows)
private def box19941_8_gram197_run0 : Option (Grid 12) := box19941_8_gram197_run0Rows.map Grid.ofRows
private theorem box19941_8_gram197_run0_eq : (box19941_8_gram193_right.bind (run row19941Orientation.signs 32 0x653263b0b69063203210b6a765a775b4a674a5b32153536290626052653292b19081b741904164b074ba65a764a775b4b974a674917465b2b671b74164b074baa3b7b6a797b491a4a974a67481b3b073b253b671b741b34174ba4351b74174baa5b4a1b454b1b741)) = box19941_8_gram197_run0 := by decide +kernel

private def box19941_8_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram197_run0.bind (run row19941Orientation.signs 20 0x653263b0b69063203210b6a765a775b4a674a5b32153536290626052653292b19081b741904164b0))).map Grid.toRows)
private def box19941_8_gram197_run32 : Option (Grid 12) := box19941_8_gram197_run32Rows.map Grid.ofRows
private theorem box19941_8_gram197_run32_eq : (box19941_8_gram197_run0.bind (run row19941Orientation.signs 20 0x653263b0b69063203210b6a765a775b4a674a5b32153536290626052653292b19081b741904164b0)) = box19941_8_gram197_run32 := by decide +kernel

private theorem box19941_8_gram197_run : box19941_8_gram193_right.bind (run row19941Orientation.signs 52 0x653263b0b69063203210b6a765a775b4a674a5b32153536290626052653292b19081b741904164b074ba65a764a775b4b974a674917465b2b671b74164b074baa3b7b6a797b491a4a974a67481b3b073b253b671b741b34174ba4351b74174baa5b4a1b454b1b741) = box19941_8_gram197_run32 :=
  run_from_eq row19941Orientation.signs 32 20 0x653263b0b69063203210b6a765a775b4a674a5b32153536290626052653292b19081b741904164b074ba65a764a775b4b974a674917465b2b671b74164b074baa3b7b6a797b491a4a974a67481b3b073b253b671b741b34174ba4351b74174baa5b4a1b454b1b741 box19941_8_gram197_run0_eq (box19941_8_gram197_run32_eq)

def box19941_8_gram197 : Tree 12 := .close 52 0x653263b0b69063203210b6a765a775b4a674a5b32153536290626052653292b19081b741904164b074ba65a764a775b4b974a674917465b2b671b74164b074baa3b7b6a797b491a4a974a67481b3b073b253b671b741b34174ba4351b74174baa5b4a1b454b1b741
private theorem box19941_8_gram197_checked : box19941_8_gram197.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram193_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram197_run (by decide +kernel)

def box19941_8_gram193 : Tree 12 := .split 8 0xb073b34170b4435174ba54b1b051b731 4 11 (88234466724835) box19941_8_gram194 box19941_8_gram197
private theorem box19941_8_gram193_checked : box19941_8_gram193.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram192_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram193_run box19941_8_gram193_left_eq box19941_8_gram193_right_eq box19941_8_gram194_checked box19941_8_gram197_checked

private def box19941_8_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram192_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram198_run0 : Option (Grid 12) := box19941_8_gram198_run0Rows.map Grid.ofRows
private theorem box19941_8_gram198_run0_eq : (box19941_8_gram192_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram198_run0 := by decide +kernel

private theorem box19941_8_gram198_run : box19941_8_gram192_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram198_run0 :=
  box19941_8_gram198_run0_eq

def box19941_8_gram198 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram198_checked : box19941_8_gram198.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram192_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram198_run (by decide +kernel)

def box19941_8_gram192 : Tree 12 := .split 0 0x0 1 11 (145386579318104) box19941_8_gram193 box19941_8_gram198
private theorem box19941_8_gram192_checked : box19941_8_gram192.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram182_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram192_run box19941_8_gram192_left_eq box19941_8_gram192_right_eq box19941_8_gram193_checked box19941_8_gram198_checked

def box19941_8_gram182 : Tree 12 := .split 1 0xb251 4 11 (64791291125860) box19941_8_gram183 box19941_8_gram192
private theorem box19941_8_gram182_checked : box19941_8_gram182.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram181_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram182_run box19941_8_gram182_left_eq box19941_8_gram182_right_eq box19941_8_gram183_checked box19941_8_gram192_checked

private def box19941_8_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram181_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253))).map Grid.toRows)
private def box19941_8_gram199_run0 : Option (Grid 12) := box19941_8_gram199_run0Rows.map Grid.ofRows
private theorem box19941_8_gram199_run0_eq : (box19941_8_gram181_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253)) = box19941_8_gram199_run0 := by decide +kernel

private theorem box19941_8_gram199_run : box19941_8_gram181_right.bind (run row19941Orientation.signs 3 0xa2b5b083b253) = box19941_8_gram199_run0 :=
  box19941_8_gram199_run0_eq

private def box19941_8_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram199_run0 0 0 1 11 (158563993521760) false).map Grid.toRows)
private def box19941_8_gram199_left : Option (Grid 12) := box19941_8_gram199_leftRows.map Grid.ofRows
private theorem box19941_8_gram199_left_eq : splitChild? row19941Orientation.signs box19941_8_gram199_run0 0 0 1 11 (158563993521760) false = box19941_8_gram199_left := by decide +kernel

private def box19941_8_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram199_run0 0 0 1 11 (158563993521760) true).map Grid.toRows)
private def box19941_8_gram199_right : Option (Grid 12) := box19941_8_gram199_rightRows.map Grid.ofRows
private theorem box19941_8_gram199_right_eq : splitChild? row19941Orientation.signs box19941_8_gram199_run0 0 0 1 11 (158563993521760) true = box19941_8_gram199_right := by decide +kernel

private def box19941_8_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram199_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_8_gram200_run0 : Option (Grid 12) := box19941_8_gram200_run0Rows.map Grid.ofRows
private theorem box19941_8_gram200_run0_eq : (box19941_8_gram199_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_8_gram200_run0 := by decide +kernel

private theorem box19941_8_gram200_run : box19941_8_gram199_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_8_gram200_run0 :=
  box19941_8_gram200_run0_eq

private def box19941_8_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram200_run0 0 0 4 11 (64791291125860) false).map Grid.toRows)
private def box19941_8_gram200_left : Option (Grid 12) := box19941_8_gram200_leftRows.map Grid.ofRows
private theorem box19941_8_gram200_left_eq : splitChild? row19941Orientation.signs box19941_8_gram200_run0 0 0 4 11 (64791291125860) false = box19941_8_gram200_left := by decide +kernel

private def box19941_8_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram200_run0 0 0 4 11 (64791291125860) true).map Grid.toRows)
private def box19941_8_gram200_right : Option (Grid 12) := box19941_8_gram200_rightRows.map Grid.ofRows
private theorem box19941_8_gram200_right_eq : splitChild? row19941Orientation.signs box19941_8_gram200_run0 0 0 4 11 (64791291125860) true = box19941_8_gram200_right := by decide +kernel

private def box19941_8_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram200_left.bind (run row19941Orientation.signs 31 0x32a6a675637575b4b754a5b3b7a3a653a2536532a35163206052504175ba54bab4a574a5a5b475b475a4b754b354a5b354b3a341743143ba43b5a1b454b1))).map Grid.toRows)
private def box19941_8_gram201_run0 : Option (Grid 12) := box19941_8_gram201_run0Rows.map Grid.ofRows
private theorem box19941_8_gram201_run0_eq : (box19941_8_gram200_left.bind (run row19941Orientation.signs 31 0x32a6a675637575b4b754a5b3b7a3a653a2536532a35163206052504175ba54bab4a574a5a5b475b475a4b754b354a5b354b3a341743143ba43b5a1b454b1)) = box19941_8_gram201_run0 := by decide +kernel

private theorem box19941_8_gram201_run : box19941_8_gram200_left.bind (run row19941Orientation.signs 31 0x32a6a675637575b4b754a5b3b7a3a653a2536532a35163206052504175ba54bab4a574a5a5b475b475a4b754b354a5b354b3a341743143ba43b5a1b454b1) = box19941_8_gram201_run0 :=
  box19941_8_gram201_run0_eq

def box19941_8_gram201 : Tree 12 := .close 31 0x32a6a675637575b4b754a5b3b7a3a653a2536532a35163206052504175ba54bab4a574a5a5b475b475a4b754b354a5b354b3a341743143ba43b5a1b454b1
private theorem box19941_8_gram201_checked : box19941_8_gram201.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram200_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram201_run (by decide +kernel)

private theorem box19941_8_gram202_run : box19941_8_gram200_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram200_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram200_right

private def box19941_8_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram200_right 0 0 3 11 (-49548869556166) false).map Grid.toRows)
private def box19941_8_gram202_left : Option (Grid 12) := box19941_8_gram202_leftRows.map Grid.ofRows
private theorem box19941_8_gram202_left_eq : splitChild? row19941Orientation.signs box19941_8_gram200_right 0 0 3 11 (-49548869556166) false = box19941_8_gram202_left := by decide +kernel

private def box19941_8_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram200_right 0 0 3 11 (-49548869556166) true).map Grid.toRows)
private def box19941_8_gram202_right : Option (Grid 12) := box19941_8_gram202_rightRows.map Grid.ofRows
private theorem box19941_8_gram202_right_eq : splitChild? row19941Orientation.signs box19941_8_gram200_right 0 0 3 11 (-49548869556166) true = box19941_8_gram202_right := by decide +kernel

private theorem box19941_8_gram203_run : box19941_8_gram202_left.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram202_left :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram202_left

private def box19941_8_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram202_left 0 0 1 11 (135120817922785) false).map Grid.toRows)
private def box19941_8_gram203_left : Option (Grid 12) := box19941_8_gram203_leftRows.map Grid.ofRows
private theorem box19941_8_gram203_left_eq : splitChild? row19941Orientation.signs box19941_8_gram202_left 0 0 1 11 (135120817922785) false = box19941_8_gram203_left := by decide +kernel

private def box19941_8_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram202_left 0 0 1 11 (135120817922785) true).map Grid.toRows)
private def box19941_8_gram203_right : Option (Grid 12) := box19941_8_gram203_rightRows.map Grid.ofRows
private theorem box19941_8_gram203_right_eq : splitChild? row19941Orientation.signs box19941_8_gram202_left 0 0 1 11 (135120817922785) true = box19941_8_gram203_right := by decide +kernel

private def box19941_8_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram203_left.bind (run row19941Orientation.signs 32 0x53626320321065a775b4a5b3a653605265325021b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074ba21b5a354b25370814351754181b0a5b454b1b051b721))).map Grid.toRows)
private def box19941_8_gram204_run0 : Option (Grid 12) := box19941_8_gram204_run0Rows.map Grid.ofRows
private theorem box19941_8_gram204_run0_eq : (box19941_8_gram203_left.bind (run row19941Orientation.signs 32 0x53626320321065a775b4a5b3a653605265325021b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074ba21b5a354b25370814351754181b0a5b454b1b051b721)) = box19941_8_gram204_run0 := by decide +kernel

private def box19941_8_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram204_run0.bind (run row19941Orientation.signs 5 0x53626320321065a775b4))).map Grid.toRows)
private def box19941_8_gram204_run32 : Option (Grid 12) := box19941_8_gram204_run32Rows.map Grid.ofRows
private theorem box19941_8_gram204_run32_eq : (box19941_8_gram204_run0.bind (run row19941Orientation.signs 5 0x53626320321065a775b4)) = box19941_8_gram204_run32 := by decide +kernel

private theorem box19941_8_gram204_run : box19941_8_gram203_left.bind (run row19941Orientation.signs 37 0x53626320321065a775b4a5b3a653605265325021b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074ba21b5a354b25370814351754181b0a5b454b1b051b721) = box19941_8_gram204_run32 :=
  run_from_eq row19941Orientation.signs 32 5 0x53626320321065a775b4a5b3a653605265325021b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074ba21b5a354b25370814351754181b0a5b454b1b051b721 box19941_8_gram204_run0_eq (box19941_8_gram204_run32_eq)

def box19941_8_gram204 : Tree 12 := .close 37 0x53626320321065a775b4a5b3a653605265325021b73021306320321074ba21b570b4a354a5b3b25360525021b7302130321074ba21b5a354b25370814351754181b0a5b454b1b051b721
private theorem box19941_8_gram204_checked : box19941_8_gram204.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram203_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram204_run (by decide +kernel)

private def box19941_8_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram203_right.bind (run row19941Orientation.signs 26 0xb08181b074a575b4a5b374a5a37575b4a5b374a5a37575b4a5b3b08174baa3544351b730a5b481b354b17081b051b041b73181b0))).map Grid.toRows)
private def box19941_8_gram205_run0 : Option (Grid 12) := box19941_8_gram205_run0Rows.map Grid.ofRows
private theorem box19941_8_gram205_run0_eq : (box19941_8_gram203_right.bind (run row19941Orientation.signs 26 0xb08181b074a575b4a5b374a5a37575b4a5b374a5a37575b4a5b3b08174baa3544351b730a5b481b354b17081b051b041b73181b0)) = box19941_8_gram205_run0 := by decide +kernel

private theorem box19941_8_gram205_run : box19941_8_gram203_right.bind (run row19941Orientation.signs 26 0xb08181b074a575b4a5b374a5a37575b4a5b374a5a37575b4a5b3b08174baa3544351b730a5b481b354b17081b051b041b73181b0) = box19941_8_gram205_run0 :=
  box19941_8_gram205_run0_eq

private def box19941_8_gram205_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram205_run0 0 0 4 11 (88234466724835) false).map Grid.toRows)
private def box19941_8_gram205_left : Option (Grid 12) := box19941_8_gram205_leftRows.map Grid.ofRows
private theorem box19941_8_gram205_left_eq : splitChild? row19941Orientation.signs box19941_8_gram205_run0 0 0 4 11 (88234466724835) false = box19941_8_gram205_left := by decide +kernel

private def box19941_8_gram205_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram205_run0 0 0 4 11 (88234466724835) true).map Grid.toRows)
private def box19941_8_gram205_right : Option (Grid 12) := box19941_8_gram205_rightRows.map Grid.ofRows
private theorem box19941_8_gram205_right_eq : splitChild? row19941Orientation.signs box19941_8_gram205_run0 0 0 4 11 (88234466724835) true = box19941_8_gram205_right := by decide +kernel

private def box19941_8_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram205_left.bind (run row19941Orientation.signs 9 0x30626352605265a7a6536532652050b4b041))).map Grid.toRows)
private def box19941_8_gram206_run0 : Option (Grid 12) := box19941_8_gram206_run0Rows.map Grid.ofRows
private theorem box19941_8_gram206_run0_eq : (box19941_8_gram205_left.bind (run row19941Orientation.signs 9 0x30626352605265a7a6536532652050b4b041)) = box19941_8_gram206_run0 := by decide +kernel

private theorem box19941_8_gram206_run : box19941_8_gram205_left.bind (run row19941Orientation.signs 9 0x30626352605265a7a6536532652050b4b041) = box19941_8_gram206_run0 :=
  box19941_8_gram206_run0_eq

def box19941_8_gram206 : Tree 12 := .close 9 0x30626352605265a7a6536532652050b4b041
private theorem box19941_8_gram206_checked : box19941_8_gram206.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram205_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram206_run (by decide +kernel)

private def box19941_8_gram207_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram205_right.bind (run row19941Orientation.signs 32 0x63206310321060736153215363b2536263526052b671b6a765a775b4a674a5b3b74164b074bab6a7a37575b4a674b754a5b370b3b671b74164b074bab6a7a37575b470b4a674b754b671b741403174ba43ba75b4b75454b1))).map Grid.toRows)
private def box19941_8_gram207_run0 : Option (Grid 12) := box19941_8_gram207_run0Rows.map Grid.ofRows
private theorem box19941_8_gram207_run0_eq : (box19941_8_gram205_right.bind (run row19941Orientation.signs 32 0x63206310321060736153215363b2536263526052b671b6a765a775b4a674a5b3b74164b074bab6a7a37575b4a674b754a5b370b3b671b74164b074bab6a7a37575b470b4a674b754b671b741403174ba43ba75b4b75454b1)) = box19941_8_gram207_run0 := by decide +kernel

private def box19941_8_gram207_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram207_run0.bind (run row19941Orientation.signs 12 0x63206310321060736153215363b2536263526052b671b6a7))).map Grid.toRows)
private def box19941_8_gram207_run32 : Option (Grid 12) := box19941_8_gram207_run32Rows.map Grid.ofRows
private theorem box19941_8_gram207_run32_eq : (box19941_8_gram207_run0.bind (run row19941Orientation.signs 12 0x63206310321060736153215363b2536263526052b671b6a7)) = box19941_8_gram207_run32 := by decide +kernel

private theorem box19941_8_gram207_run : box19941_8_gram205_right.bind (run row19941Orientation.signs 44 0x63206310321060736153215363b2536263526052b671b6a765a775b4a674a5b3b74164b074bab6a7a37575b4a674b754a5b370b3b671b74164b074bab6a7a37575b470b4a674b754b671b741403174ba43ba75b4b75454b1) = box19941_8_gram207_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x63206310321060736153215363b2536263526052b671b6a765a775b4a674a5b3b74164b074bab6a7a37575b4a674b754a5b370b3b671b74164b074bab6a7a37575b470b4a674b754b671b741403174ba43ba75b4b75454b1 box19941_8_gram207_run0_eq (box19941_8_gram207_run32_eq)

def box19941_8_gram207 : Tree 12 := .close 44 0x63206310321060736153215363b2536263526052b671b6a765a775b4a674a5b3b74164b074bab6a7a37575b4a674b754a5b370b3b671b74164b074bab6a7a37575b470b4a674b754b671b741403174ba43ba75b4b75454b1
private theorem box19941_8_gram207_checked : box19941_8_gram207.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram205_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram207_run (by decide +kernel)

def box19941_8_gram205 : Tree 12 := .split 26 0xb08181b074a575b4a5b374a5a37575b4a5b374a5a37575b4a5b3b08174baa3544351b730a5b481b354b17081b051b041b73181b0 4 11 (88234466724835) box19941_8_gram206 box19941_8_gram207
private theorem box19941_8_gram205_checked : box19941_8_gram205.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram203_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram205_run box19941_8_gram205_left_eq box19941_8_gram205_right_eq box19941_8_gram206_checked box19941_8_gram207_checked

def box19941_8_gram203 : Tree 12 := .split 0 0x0 1 11 (135120817922785) box19941_8_gram204 box19941_8_gram205
private theorem box19941_8_gram203_checked : box19941_8_gram203.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram202_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram203_run box19941_8_gram203_left_eq box19941_8_gram203_right_eq box19941_8_gram204_checked box19941_8_gram205_checked

private def box19941_8_gram208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram202_right.bind (run row19941Orientation.signs 11 0x60b363b260b2b062b6526532603232b0b683b083b253))).map Grid.toRows)
private def box19941_8_gram208_run0 : Option (Grid 12) := box19941_8_gram208_run0Rows.map Grid.ofRows
private theorem box19941_8_gram208_run0_eq : (box19941_8_gram202_right.bind (run row19941Orientation.signs 11 0x60b363b260b2b062b6526532603232b0b683b083b253)) = box19941_8_gram208_run0 := by decide +kernel

private theorem box19941_8_gram208_run : box19941_8_gram202_right.bind (run row19941Orientation.signs 11 0x60b363b260b2b062b6526532603232b0b683b083b253) = box19941_8_gram208_run0 :=
  box19941_8_gram208_run0_eq

def box19941_8_gram208 : Tree 12 := .close 11 0x60b363b260b2b062b6526532603232b0b683b083b253
private theorem box19941_8_gram208_checked : box19941_8_gram208.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram202_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram208_run (by decide +kernel)

def box19941_8_gram202 : Tree 12 := .split 0 0x0 3 11 (-49548869556166) box19941_8_gram203 box19941_8_gram208
private theorem box19941_8_gram202_checked : box19941_8_gram202.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram200_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram202_run box19941_8_gram202_left_eq box19941_8_gram202_right_eq box19941_8_gram203_checked box19941_8_gram208_checked

def box19941_8_gram200 : Tree 12 := .split 1 0xb051 4 11 (64791291125860) box19941_8_gram201 box19941_8_gram202
private theorem box19941_8_gram200_checked : box19941_8_gram200.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram199_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram200_run box19941_8_gram200_left_eq box19941_8_gram200_right_eq box19941_8_gram201_checked box19941_8_gram202_checked

private def box19941_8_gram209_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram199_right.bind (run row19941Orientation.signs 9 0x63206052708150b4b08181b054b1b451b051))).map Grid.toRows)
private def box19941_8_gram209_run0 : Option (Grid 12) := box19941_8_gram209_run0Rows.map Grid.ofRows
private theorem box19941_8_gram209_run0_eq : (box19941_8_gram199_right.bind (run row19941Orientation.signs 9 0x63206052708150b4b08181b054b1b451b051)) = box19941_8_gram209_run0 := by decide +kernel

private theorem box19941_8_gram209_run : box19941_8_gram199_right.bind (run row19941Orientation.signs 9 0x63206052708150b4b08181b054b1b451b051) = box19941_8_gram209_run0 :=
  box19941_8_gram209_run0_eq

private def box19941_8_gram209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram209_run0 0 0 3 11 (-46822665958664) false).map Grid.toRows)
private def box19941_8_gram209_left : Option (Grid 12) := box19941_8_gram209_leftRows.map Grid.ofRows
private theorem box19941_8_gram209_left_eq : splitChild? row19941Orientation.signs box19941_8_gram209_run0 0 0 3 11 (-46822665958664) false = box19941_8_gram209_left := by decide +kernel

private def box19941_8_gram209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram209_run0 0 0 3 11 (-46822665958664) true).map Grid.toRows)
private def box19941_8_gram209_right : Option (Grid 12) := box19941_8_gram209_rightRows.map Grid.ofRows
private theorem box19941_8_gram209_right_eq : splitChild? row19941Orientation.signs box19941_8_gram209_run0 0 0 3 11 (-46822665958664) true = box19941_8_gram209_right := by decide +kernel

private def box19941_8_gram210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram209_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram210_run0 : Option (Grid 12) := box19941_8_gram210_run0Rows.map Grid.ofRows
private theorem box19941_8_gram210_run0_eq : (box19941_8_gram209_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram210_run0 := by decide +kernel

private theorem box19941_8_gram210_run : box19941_8_gram209_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram210_run0 :=
  box19941_8_gram210_run0_eq

def box19941_8_gram210 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram210_checked : box19941_8_gram210.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram209_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram210_run (by decide +kernel)

private def box19941_8_gram211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram209_right.bind (run row19941Orientation.signs 14 0x706363b260b2b68270818671821087b382b381b3b683b083b253b730))).map Grid.toRows)
private def box19941_8_gram211_run0 : Option (Grid 12) := box19941_8_gram211_run0Rows.map Grid.ofRows
private theorem box19941_8_gram211_run0_eq : (box19941_8_gram209_right.bind (run row19941Orientation.signs 14 0x706363b260b2b68270818671821087b382b381b3b683b083b253b730)) = box19941_8_gram211_run0 := by decide +kernel

private theorem box19941_8_gram211_run : box19941_8_gram209_right.bind (run row19941Orientation.signs 14 0x706363b260b2b68270818671821087b382b381b3b683b083b253b730) = box19941_8_gram211_run0 :=
  box19941_8_gram211_run0_eq

def box19941_8_gram211 : Tree 12 := .close 14 0x706363b260b2b68270818671821087b382b381b3b683b083b253b730
private theorem box19941_8_gram211_checked : box19941_8_gram211.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram209_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram211_run (by decide +kernel)

def box19941_8_gram209 : Tree 12 := .split 9 0x63206052708150b4b08181b054b1b451b051 3 11 (-46822665958664) box19941_8_gram210 box19941_8_gram211
private theorem box19941_8_gram209_checked : box19941_8_gram209.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram199_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram209_run box19941_8_gram209_left_eq box19941_8_gram209_right_eq box19941_8_gram210_checked box19941_8_gram211_checked

def box19941_8_gram199 : Tree 12 := .split 3 0xa2b5b083b253 1 11 (158563993521760) box19941_8_gram200 box19941_8_gram209
private theorem box19941_8_gram199_checked : box19941_8_gram199.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram181_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram199_run box19941_8_gram199_left_eq box19941_8_gram199_right_eq box19941_8_gram200_checked box19941_8_gram209_checked

def box19941_8_gram181 : Tree 12 := .split 0 0x0 3 11 (-81192799184421) box19941_8_gram182 box19941_8_gram199
private theorem box19941_8_gram181_checked : box19941_8_gram181.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram180_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram181_run box19941_8_gram181_left_eq box19941_8_gram181_right_eq box19941_8_gram182_checked box19941_8_gram199_checked

private theorem box19941_8_gram212_run : box19941_8_gram180_right.bind (run row19941Orientation.signs 0 0x0) = box19941_8_gram180_right :=
  run_from_zero row19941Orientation.signs 0 box19941_8_gram180_right

private def box19941_8_gram212_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram180_right 0 0 3 11 (-81192799184421) false).map Grid.toRows)
private def box19941_8_gram212_left : Option (Grid 12) := box19941_8_gram212_leftRows.map Grid.ofRows
private theorem box19941_8_gram212_left_eq : splitChild? row19941Orientation.signs box19941_8_gram180_right 0 0 3 11 (-81192799184421) false = box19941_8_gram212_left := by decide +kernel

private def box19941_8_gram212_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram180_right 0 0 3 11 (-81192799184421) true).map Grid.toRows)
private def box19941_8_gram212_right : Option (Grid 12) := box19941_8_gram212_rightRows.map Grid.ofRows
private theorem box19941_8_gram212_right_eq : splitChild? row19941Orientation.signs box19941_8_gram180_right 0 0 3 11 (-81192799184421) true = box19941_8_gram212_right := by decide +kernel

private def box19941_8_gram213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram212_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731))).map Grid.toRows)
private def box19941_8_gram213_run0 : Option (Grid 12) := box19941_8_gram213_run0Rows.map Grid.ofRows
private theorem box19941_8_gram213_run0_eq : (box19941_8_gram212_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731)) = box19941_8_gram213_run0 := by decide +kernel

private theorem box19941_8_gram213_run : box19941_8_gram212_left.bind (run row19941Orientation.signs 4 0xb05174ba81b3b731) = box19941_8_gram213_run0 :=
  box19941_8_gram213_run0_eq

private def box19941_8_gram213_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram213_run0 0 0 4 11 (158563993521760) false).map Grid.toRows)
private def box19941_8_gram213_left : Option (Grid 12) := box19941_8_gram213_leftRows.map Grid.ofRows
private theorem box19941_8_gram213_left_eq : splitChild? row19941Orientation.signs box19941_8_gram213_run0 0 0 4 11 (158563993521760) false = box19941_8_gram213_left := by decide +kernel

private def box19941_8_gram213_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram213_run0 0 0 4 11 (158563993521760) true).map Grid.toRows)
private def box19941_8_gram213_right : Option (Grid 12) := box19941_8_gram213_rightRows.map Grid.ofRows
private theorem box19941_8_gram213_right_eq : splitChild? row19941Orientation.signs box19941_8_gram213_run0 0 0 4 11 (158563993521760) true = box19941_8_gram213_right := by decide +kernel

private def box19941_8_gram214_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram213_left.bind (run row19941Orientation.signs 1 0x74ba))).map Grid.toRows)
private def box19941_8_gram214_run0 : Option (Grid 12) := box19941_8_gram214_run0Rows.map Grid.ofRows
private theorem box19941_8_gram214_run0_eq : (box19941_8_gram213_left.bind (run row19941Orientation.signs 1 0x74ba)) = box19941_8_gram214_run0 := by decide +kernel

private theorem box19941_8_gram214_run : box19941_8_gram213_left.bind (run row19941Orientation.signs 1 0x74ba) = box19941_8_gram214_run0 :=
  box19941_8_gram214_run0_eq

private def box19941_8_gram214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram214_run0 0 0 1 11 (147129892498428) false).map Grid.toRows)
private def box19941_8_gram214_left : Option (Grid 12) := box19941_8_gram214_leftRows.map Grid.ofRows
private theorem box19941_8_gram214_left_eq : splitChild? row19941Orientation.signs box19941_8_gram214_run0 0 0 1 11 (147129892498428) false = box19941_8_gram214_left := by decide +kernel

private def box19941_8_gram214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram214_run0 0 0 1 11 (147129892498428) true).map Grid.toRows)
private def box19941_8_gram214_right : Option (Grid 12) := box19941_8_gram214_rightRows.map Grid.ofRows
private theorem box19941_8_gram214_right_eq : splitChild? row19941Orientation.signs box19941_8_gram214_run0 0 0 1 11 (147129892498428) true = box19941_8_gram214_right := by decide +kernel

private def box19941_8_gram215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram214_left.bind (run row19941Orientation.signs 32 0x9062605265b1502121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174ba64a7b7a46194917474bab6a764a797b4b7a491a4b974a974a674a174b74174bab051b741))).map Grid.toRows)
private def box19941_8_gram215_run0 : Option (Grid 12) := box19941_8_gram215_run0Rows.map Grid.ofRows
private theorem box19941_8_gram215_run0_eq : (box19941_8_gram214_left.bind (run row19941Orientation.signs 32 0x9062605265b1502121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174ba64a7b7a46194917474bab6a764a797b4b7a491a4b974a974a674a174b74174bab051b741)) = box19941_8_gram215_run0 := by decide +kernel

private def box19941_8_gram215_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram215_run0.bind (run row19941Orientation.signs 10 0x9062605265b1502121306120321061b960b9b6a7))).map Grid.toRows)
private def box19941_8_gram215_run32 : Option (Grid 12) := box19941_8_gram215_run32Rows.map Grid.ofRows
private theorem box19941_8_gram215_run32_eq : (box19941_8_gram215_run0.bind (run row19941Orientation.signs 10 0x9062605265b1502121306120321061b960b9b6a7)) = box19941_8_gram215_run32 := by decide +kernel

private theorem box19941_8_gram215_run : box19941_8_gram214_left.bind (run row19941Orientation.signs 42 0x9062605265b1502121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174ba64a7b7a46194917474bab6a764a797b4b7a491a4b974a974a674a174b74174bab051b741) = box19941_8_gram215_run32 :=
  run_from_eq row19941Orientation.signs 32 10 0x9062605265b1502121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174ba64a7b7a46194917474bab6a764a797b4b7a491a4b974a974a674a174b74174bab051b741 box19941_8_gram215_run0_eq (box19941_8_gram215_run32_eq)

def box19941_8_gram215 : Tree 12 := .close 42 0x9062605265b1502121306120321061b960b9b6a7219661b4b974a67491749074906264b1b69192719761b741904174ba64a7b7a46194917474bab6a764a797b4b7a491a4b974a974a674a174b74174bab051b741
private theorem box19941_8_gram215_checked : box19941_8_gram215.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram214_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram215_run (by decide +kernel)

private def box19941_8_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram214_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_8_gram216_run0 : Option (Grid 12) := box19941_8_gram216_run0Rows.map Grid.ofRows
private theorem box19941_8_gram216_run0_eq : (box19941_8_gram214_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_8_gram216_run0 := by decide +kernel

private theorem box19941_8_gram216_run : box19941_8_gram214_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_8_gram216_run0 :=
  box19941_8_gram216_run0_eq

def box19941_8_gram216 : Tree 12 := .close 1 0xb031
private theorem box19941_8_gram216_checked : box19941_8_gram216.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram214_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram216_run (by decide +kernel)

def box19941_8_gram214 : Tree 12 := .split 1 0x74ba 1 11 (147129892498428) box19941_8_gram215 box19941_8_gram216
private theorem box19941_8_gram214_checked : box19941_8_gram214.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram213_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram214_run box19941_8_gram214_left_eq box19941_8_gram214_right_eq box19941_8_gram215_checked box19941_8_gram216_checked

private def box19941_8_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram213_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0))).map Grid.toRows)
private def box19941_8_gram217_run0 : Option (Grid 12) := box19941_8_gram217_run0Rows.map Grid.ofRows
private theorem box19941_8_gram217_run0_eq : (box19941_8_gram213_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0)) = box19941_8_gram217_run0 := by decide +kernel

private theorem box19941_8_gram217_run : box19941_8_gram213_right.bind (run row19941Orientation.signs 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0) = box19941_8_gram217_run0 :=
  box19941_8_gram217_run0_eq

def box19941_8_gram217 : Tree 12 := .close 16 0xb198b19797b4b7a4b9749174b7839783874174ba93b8b7a4b974b783874184b0
private theorem box19941_8_gram217_checked : box19941_8_gram217.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram213_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram217_run (by decide +kernel)

def box19941_8_gram213 : Tree 12 := .split 4 0xb05174ba81b3b731 4 11 (158563993521760) box19941_8_gram214 box19941_8_gram217
private theorem box19941_8_gram213_checked : box19941_8_gram213.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram212_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram213_run box19941_8_gram213_left_eq box19941_8_gram213_right_eq box19941_8_gram214_checked box19941_8_gram217_checked

private def box19941_8_gram218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram212_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_8_gram218_run0 : Option (Grid 12) := box19941_8_gram218_run0Rows.map Grid.ofRows
private theorem box19941_8_gram218_run0_eq : (box19941_8_gram212_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_8_gram218_run0 := by decide +kernel

private theorem box19941_8_gram218_run : box19941_8_gram212_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_8_gram218_run0 :=
  box19941_8_gram218_run0_eq

private def box19941_8_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram218_run0 0 0 1 11 (158563993521760) false).map Grid.toRows)
private def box19941_8_gram218_left : Option (Grid 12) := box19941_8_gram218_leftRows.map Grid.ofRows
private theorem box19941_8_gram218_left_eq : splitChild? row19941Orientation.signs box19941_8_gram218_run0 0 0 1 11 (158563993521760) false = box19941_8_gram218_left := by decide +kernel

private def box19941_8_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram218_run0 0 0 1 11 (158563993521760) true).map Grid.toRows)
private def box19941_8_gram218_right : Option (Grid 12) := box19941_8_gram218_rightRows.map Grid.ofRows
private theorem box19941_8_gram218_right_eq : splitChild? row19941Orientation.signs box19941_8_gram218_run0 0 0 1 11 (158563993521760) true = box19941_8_gram218_right := by decide +kernel

private def box19941_8_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram218_left.bind (run row19941Orientation.signs 26 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74181b074bab051b721))).map Grid.toRows)
private def box19941_8_gram219_run0 : Option (Grid 12) := box19941_8_gram219_run0Rows.map Grid.ofRows
private theorem box19941_8_gram219_run0_eq : (box19941_8_gram218_left.bind (run row19941Orientation.signs 26 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74181b074bab051b721)) = box19941_8_gram219_run0 := by decide +kernel

private theorem box19941_8_gram219_run : box19941_8_gram218_left.bind (run row19941Orientation.signs 26 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74181b074bab051b721) = box19941_8_gram219_run0 :=
  box19941_8_gram219_run0_eq

private def box19941_8_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram219_run0 0 0 4 11 (158563993521760) false).map Grid.toRows)
private def box19941_8_gram219_left : Option (Grid 12) := box19941_8_gram219_leftRows.map Grid.ofRows
private theorem box19941_8_gram219_left_eq : splitChild? row19941Orientation.signs box19941_8_gram219_run0 0 0 4 11 (158563993521760) false = box19941_8_gram219_left := by decide +kernel

private def box19941_8_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram219_run0 0 0 4 11 (158563993521760) true).map Grid.toRows)
private def box19941_8_gram219_right : Option (Grid 12) := box19941_8_gram219_rightRows.map Grid.ofRows
private theorem box19941_8_gram219_right_eq : splitChild? row19941Orientation.signs box19941_8_gram219_run0 0 0 4 11 (158563993521760) true = box19941_8_gram219_right := by decide +kernel

private def box19941_8_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram219_left.bind (run row19941Orientation.signs 32 0xb6326391b29121902130612093109210321060b9b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba64a7b7a49174978393b274ba91a4b974a974a17487b392b3b74174ba93b8b974b74174bab741))).map Grid.toRows)
private def box19941_8_gram220_run0 : Option (Grid 12) := box19941_8_gram220_run0Rows.map Grid.ofRows
private theorem box19941_8_gram220_run0_eq : (box19941_8_gram219_left.bind (run row19941Orientation.signs 32 0xb6326391b29121902130612093109210321060b9b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba64a7b7a49174978393b274ba91a4b974a974a17487b392b3b74174ba93b8b974b74174bab741)) = box19941_8_gram220_run0 := by decide +kernel

private def box19941_8_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram220_run0.bind (run row19941Orientation.signs 15 0xb6326391b29121902130612093109210321060b9b6a72196b7a46194b974))).map Grid.toRows)
private def box19941_8_gram220_run32 : Option (Grid 12) := box19941_8_gram220_run32Rows.map Grid.ofRows
private theorem box19941_8_gram220_run32_eq : (box19941_8_gram220_run0.bind (run row19941Orientation.signs 15 0xb6326391b29121902130612093109210321060b9b6a72196b7a46194b974)) = box19941_8_gram220_run32 := by decide +kernel

private theorem box19941_8_gram220_run : box19941_8_gram219_left.bind (run row19941Orientation.signs 47 0xb6326391b29121902130612093109210321060b9b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba64a7b7a49174978393b274ba91a4b974a974a17487b392b3b74174ba93b8b974b74174bab741) = box19941_8_gram220_run32 :=
  run_from_eq row19941Orientation.signs 32 15 0xb6326391b29121902130612093109210321060b9b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba64a7b7a49174978393b274ba91a4b974a974a17487b392b3b74174ba93b8b974b74174bab741 box19941_8_gram220_run0_eq (box19941_8_gram220_run32_eq)

def box19941_8_gram220 : Tree 12 := .close 47 0xb6326391b29121902130612093109210321060b9b6a72196b7a46194b974a6749174907490b290626152653292b16391b7419041973174ba64a7b7a49174978393b274ba91a4b974a974a17487b392b3b74174ba93b8b974b74174bab741
private theorem box19941_8_gram220_checked : box19941_8_gram220.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram219_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram220_run (by decide +kernel)

private def box19941_8_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram219_right.bind (run row19941Orientation.signs 28 0xb481b4718471b741874174bab497b7a48794b19481947194978491849174978393b28471b741874174bab7a4b97492b393b2b74184b0b940))).map Grid.toRows)
private def box19941_8_gram221_run0 : Option (Grid 12) := box19941_8_gram221_run0Rows.map Grid.ofRows
private theorem box19941_8_gram221_run0_eq : (box19941_8_gram219_right.bind (run row19941Orientation.signs 28 0xb481b4718471b741874174bab497b7a48794b19481947194978491849174978393b28471b741874174bab7a4b97492b393b2b74184b0b940)) = box19941_8_gram221_run0 := by decide +kernel

private theorem box19941_8_gram221_run : box19941_8_gram219_right.bind (run row19941Orientation.signs 28 0xb481b4718471b741874174bab497b7a48794b19481947194978491849174978393b28471b741874174bab7a4b97492b393b2b74184b0b940) = box19941_8_gram221_run0 :=
  box19941_8_gram221_run0_eq

def box19941_8_gram221 : Tree 12 := .close 28 0xb481b4718471b741874174bab497b7a48794b19481947194978491849174978393b28471b741874174bab7a4b97492b393b2b74184b0b940
private theorem box19941_8_gram221_checked : box19941_8_gram221.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram219_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram221_run (by decide +kernel)

def box19941_8_gram219 : Tree 12 := .split 26 0x74bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74174bab74181b074bab051b721 4 11 (158563993521760) box19941_8_gram220 box19941_8_gram221
private theorem box19941_8_gram219_checked : box19941_8_gram219.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram218_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram219_run box19941_8_gram219_left_eq box19941_8_gram219_right_eq box19941_8_gram220_checked box19941_8_gram221_checked

private def box19941_8_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram218_right.bind (run row19941Orientation.signs 15 0x74bab73081b2b08170818731821081b2821082b381b3b253b351b051b731))).map Grid.toRows)
private def box19941_8_gram222_run0 : Option (Grid 12) := box19941_8_gram222_run0Rows.map Grid.ofRows
private theorem box19941_8_gram222_run0_eq : (box19941_8_gram218_right.bind (run row19941Orientation.signs 15 0x74bab73081b2b08170818731821081b2821082b381b3b253b351b051b731)) = box19941_8_gram222_run0 := by decide +kernel

private theorem box19941_8_gram222_run : box19941_8_gram218_right.bind (run row19941Orientation.signs 15 0x74bab73081b2b08170818731821081b2821082b381b3b253b351b051b731) = box19941_8_gram222_run0 :=
  box19941_8_gram222_run0_eq

private def box19941_8_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram222_run0 0 0 4 11 (158563993521760) false).map Grid.toRows)
private def box19941_8_gram222_left : Option (Grid 12) := box19941_8_gram222_leftRows.map Grid.ofRows
private theorem box19941_8_gram222_left_eq : splitChild? row19941Orientation.signs box19941_8_gram222_run0 0 0 4 11 (158563993521760) false = box19941_8_gram222_left := by decide +kernel

private def box19941_8_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram222_run0 0 0 4 11 (158563993521760) true).map Grid.toRows)
private def box19941_8_gram222_right : Option (Grid 12) := box19941_8_gram222_rightRows.map Grid.ofRows
private theorem box19941_8_gram222_right_eq : splitChild? row19941Orientation.signs box19941_8_gram222_run0 0 0 4 11 (158563993521760) true = box19941_8_gram222_right := by decide +kernel

private def box19941_8_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram222_left.bind (run row19941Orientation.signs 6 0x7081b3414351a2b5a5b454b1))).map Grid.toRows)
private def box19941_8_gram223_run0 : Option (Grid 12) := box19941_8_gram223_run0Rows.map Grid.ofRows
private theorem box19941_8_gram223_run0_eq : (box19941_8_gram222_left.bind (run row19941Orientation.signs 6 0x7081b3414351a2b5a5b454b1)) = box19941_8_gram223_run0 := by decide +kernel

private theorem box19941_8_gram223_run : box19941_8_gram222_left.bind (run row19941Orientation.signs 6 0x7081b3414351a2b5a5b454b1) = box19941_8_gram223_run0 :=
  box19941_8_gram223_run0_eq

private def box19941_8_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram223_run0 0 0 3 11 (-42223372560908) false).map Grid.toRows)
private def box19941_8_gram223_left : Option (Grid 12) := box19941_8_gram223_leftRows.map Grid.ofRows
private theorem box19941_8_gram223_left_eq : splitChild? row19941Orientation.signs box19941_8_gram223_run0 0 0 3 11 (-42223372560908) false = box19941_8_gram223_left := by decide +kernel

private def box19941_8_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_8_gram223_run0 0 0 3 11 (-42223372560908) true).map Grid.toRows)
private def box19941_8_gram223_right : Option (Grid 12) := box19941_8_gram223_rightRows.map Grid.ofRows
private theorem box19941_8_gram223_right_eq : splitChild? row19941Orientation.signs box19941_8_gram223_run0 0 0 3 11 (-42223372560908) true = box19941_8_gram223_right := by decide +kernel

private def box19941_8_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram223_left.bind (run row19941Orientation.signs 18 0x32a6a27663a5a365a6b3a5b3a2b3b683a653b63265326381b671a3b772b381b3b253b731))).map Grid.toRows)
private def box19941_8_gram224_run0 : Option (Grid 12) := box19941_8_gram224_run0Rows.map Grid.ofRows
private theorem box19941_8_gram224_run0_eq : (box19941_8_gram223_left.bind (run row19941Orientation.signs 18 0x32a6a27663a5a365a6b3a5b3a2b3b683a653b63265326381b671a3b772b381b3b253b731)) = box19941_8_gram224_run0 := by decide +kernel

private theorem box19941_8_gram224_run : box19941_8_gram223_left.bind (run row19941Orientation.signs 18 0x32a6a27663a5a365a6b3a5b3a2b3b683a653b63265326381b671a3b772b381b3b253b731) = box19941_8_gram224_run0 :=
  box19941_8_gram224_run0_eq

def box19941_8_gram224 : Tree 12 := .close 18 0x32a6a27663a5a365a6b3a5b3a2b3b683a653b63265326381b671a3b772b381b3b253b731
private theorem box19941_8_gram224_checked : box19941_8_gram224.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram223_left = true :=
  Tree.checkToFrom_close_eq box19941_8_gram224_run (by decide +kernel)

private def box19941_8_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram223_right.bind (run row19941Orientation.signs 19 0x1063615363b260b2b6826182b0626381b67186712180821087b382b381b3b683b083b253b730))).map Grid.toRows)
private def box19941_8_gram225_run0 : Option (Grid 12) := box19941_8_gram225_run0Rows.map Grid.ofRows
private theorem box19941_8_gram225_run0_eq : (box19941_8_gram223_right.bind (run row19941Orientation.signs 19 0x1063615363b260b2b6826182b0626381b67186712180821087b382b381b3b683b083b253b730)) = box19941_8_gram225_run0 := by decide +kernel

private theorem box19941_8_gram225_run : box19941_8_gram223_right.bind (run row19941Orientation.signs 19 0x1063615363b260b2b6826182b0626381b67186712180821087b382b381b3b683b083b253b730) = box19941_8_gram225_run0 :=
  box19941_8_gram225_run0_eq

def box19941_8_gram225 : Tree 12 := .close 19 0x1063615363b260b2b6826182b0626381b67186712180821087b382b381b3b683b083b253b730
private theorem box19941_8_gram225_checked : box19941_8_gram225.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram223_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram225_run (by decide +kernel)

def box19941_8_gram223 : Tree 12 := .split 6 0x7081b3414351a2b5a5b454b1 3 11 (-42223372560908) box19941_8_gram224 box19941_8_gram225
private theorem box19941_8_gram223_checked : box19941_8_gram223.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram222_left = true :=
  Tree.checkToFrom_split_eq box19941_8_gram223_run box19941_8_gram223_left_eq box19941_8_gram223_right_eq box19941_8_gram224_checked box19941_8_gram225_checked

private def box19941_8_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_8_gram222_right.bind (run row19941Orientation.signs 20 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a470844081874184b0))).map Grid.toRows)
private def box19941_8_gram226_run0 : Option (Grid 12) := box19941_8_gram226_run0Rows.map Grid.ofRows
private theorem box19941_8_gram226_run0_eq : (box19941_8_gram222_right.bind (run row19941Orientation.signs 20 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a470844081874184b0)) = box19941_8_gram226_run0 := by decide +kernel

private theorem box19941_8_gram226_run : box19941_8_gram222_right.bind (run row19941Orientation.signs 20 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a470844081874184b0) = box19941_8_gram226_run0 :=
  box19941_8_gram226_run0_eq

def box19941_8_gram226 : Tree 12 := .close 20 0x40b88497879497848471874184b074bab7a474814081874184b0b73074bab7a470844081874184b0
private theorem box19941_8_gram226_checked : box19941_8_gram226.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram222_right = true :=
  Tree.checkToFrom_close_eq box19941_8_gram226_run (by decide +kernel)

def box19941_8_gram222 : Tree 12 := .split 15 0x74bab73081b2b08170818731821081b2821082b381b3b253b351b051b731 4 11 (158563993521760) box19941_8_gram223 box19941_8_gram226
private theorem box19941_8_gram222_checked : box19941_8_gram222.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram218_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram222_run box19941_8_gram222_left_eq box19941_8_gram222_right_eq box19941_8_gram223_checked box19941_8_gram226_checked

def box19941_8_gram218 : Tree 12 := .split 2 0xb083b253 1 11 (158563993521760) box19941_8_gram219 box19941_8_gram222
private theorem box19941_8_gram218_checked : box19941_8_gram218.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram212_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram218_run box19941_8_gram218_left_eq box19941_8_gram218_right_eq box19941_8_gram219_checked box19941_8_gram222_checked

def box19941_8_gram212 : Tree 12 := .split 0 0x0 3 11 (-81192799184421) box19941_8_gram213 box19941_8_gram218
private theorem box19941_8_gram212_checked : box19941_8_gram212.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram180_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram212_run box19941_8_gram212_left_eq box19941_8_gram212_right_eq box19941_8_gram213_checked box19941_8_gram218_checked

def box19941_8_gram180 : Tree 12 := .split 25 0x6571725361538230213032102153213063206120321021536052502121303210215375326032213032102153b35121303210 4 11 (111677642323810) box19941_8_gram181 box19941_8_gram212
theorem box19941_8_gram180_checked : box19941_8_gram180.checkToFrom row19941Orientation.signs (fun _ => false) box19941_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_8_gram180_run box19941_8_gram180_left_eq box19941_8_gram180_right_eq box19941_8_gram181_checked box19941_8_gram212_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
