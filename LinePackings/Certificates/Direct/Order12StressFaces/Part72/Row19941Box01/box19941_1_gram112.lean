module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box01.Bounds

/-! # Gram checks for row 19941 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19941_1_gram112_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram0_right.bind (run row19941Orientation.signs 22 0x6532632061207253605260325021823021303210215321303210615321532130632032102153b35121303210))).map Grid.toRows)
private def box19941_1_gram112_run0 : Option (Grid 12) := box19941_1_gram112_run0Rows.map Grid.ofRows
private theorem box19941_1_gram112_run0_eq : (box19941_1_gram0_right.bind (run row19941Orientation.signs 22 0x6532632061207253605260325021823021303210215321303210615321532130632032102153b35121303210)) = box19941_1_gram112_run0 := by decide +kernel

private theorem box19941_1_gram112_run : box19941_1_gram0_right.bind (run row19941Orientation.signs 22 0x6532632061207253605260325021823021303210215321303210615321532130632032102153b35121303210) = box19941_1_gram112_run0 :=
  box19941_1_gram112_run0_eq

private def box19941_1_gram112_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram112_run0 0 0 4 11 (109151191377454) false).map Grid.toRows)
private def box19941_1_gram112_left : Option (Grid 12) := box19941_1_gram112_leftRows.map Grid.ofRows
private theorem box19941_1_gram112_left_eq : splitChild? row19941Orientation.signs box19941_1_gram112_run0 0 0 4 11 (109151191377454) false = box19941_1_gram112_left := by decide +kernel

private def box19941_1_gram112_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram112_run0 0 0 4 11 (109151191377454) true).map Grid.toRows)
private def box19941_1_gram112_right : Option (Grid 12) := box19941_1_gram112_rightRows.map Grid.ofRows
private theorem box19941_1_gram112_right_eq : splitChild? row19941Orientation.signs box19941_1_gram112_run0 0 0 4 11 (109151191377454) true = box19941_1_gram112_right := by decide +kernel

private theorem box19941_1_gram113_run : box19941_1_gram112_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram112_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram112_left

private def box19941_1_gram113_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram112_left 0 0 3 11 (-81579367296179) false).map Grid.toRows)
private def box19941_1_gram113_left : Option (Grid 12) := box19941_1_gram113_leftRows.map Grid.ofRows
private theorem box19941_1_gram113_left_eq : splitChild? row19941Orientation.signs box19941_1_gram112_left 0 0 3 11 (-81579367296179) false = box19941_1_gram113_left := by decide +kernel

private def box19941_1_gram113_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram112_left 0 0 3 11 (-81579367296179) true).map Grid.toRows)
private def box19941_1_gram113_right : Option (Grid 12) := box19941_1_gram113_rightRows.map Grid.ofRows
private theorem box19941_1_gram113_right_eq : splitChild? row19941Orientation.signs box19941_1_gram112_left 0 0 3 11 (-81579367296179) true = box19941_1_gram113_right := by decide +kernel

private theorem box19941_1_gram114_run : box19941_1_gram113_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram113_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram113_left

private def box19941_1_gram114_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram113_left 0 0 4 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram114_left : Option (Grid 12) := box19941_1_gram114_leftRows.map Grid.ofRows
private theorem box19941_1_gram114_left_eq : splitChild? row19941Orientation.signs box19941_1_gram113_left 0 0 4 11 (61648127543458) false = box19941_1_gram114_left := by decide +kernel

private def box19941_1_gram114_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram113_left 0 0 4 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram114_right : Option (Grid 12) := box19941_1_gram114_rightRows.map Grid.ofRows
private theorem box19941_1_gram114_right_eq : splitChild? row19941Orientation.signs box19941_1_gram113_left 0 0 4 11 (61648127543458) true = box19941_1_gram114_right := by decide +kernel

private def box19941_1_gram115_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram114_left.bind (run row19941Orientation.signs 1 0xa1b4))).map Grid.toRows)
private def box19941_1_gram115_run0 : Option (Grid 12) := box19941_1_gram115_run0Rows.map Grid.ofRows
private theorem box19941_1_gram115_run0_eq : (box19941_1_gram114_left.bind (run row19941Orientation.signs 1 0xa1b4)) = box19941_1_gram115_run0 := by decide +kernel

private theorem box19941_1_gram115_run : box19941_1_gram114_left.bind (run row19941Orientation.signs 1 0xa1b4) = box19941_1_gram115_run0 :=
  box19941_1_gram115_run0_eq

private def box19941_1_gram115_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram115_run0 0 0 1 11 (145926127960090) false).map Grid.toRows)
private def box19941_1_gram115_left : Option (Grid 12) := box19941_1_gram115_leftRows.map Grid.ofRows
private theorem box19941_1_gram115_left_eq : splitChild? row19941Orientation.signs box19941_1_gram115_run0 0 0 1 11 (145926127960090) false = box19941_1_gram115_left := by decide +kernel

private def box19941_1_gram115_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram115_run0 0 0 1 11 (145926127960090) true).map Grid.toRows)
private def box19941_1_gram115_right : Option (Grid 12) := box19941_1_gram115_rightRows.map Grid.ofRows
private theorem box19941_1_gram115_right_eq : splitChild? row19941Orientation.signs box19941_1_gram115_run0 0 0 1 11 (145926127960090) true = box19941_1_gram115_right := by decide +kernel

private def box19941_1_gram116_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram115_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731))).map Grid.toRows)
private def box19941_1_gram116_run0 : Option (Grid 12) := box19941_1_gram116_run0Rows.map Grid.ofRows
private theorem box19941_1_gram116_run0_eq : (box19941_1_gram115_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731)) = box19941_1_gram116_run0 := by decide +kernel

private theorem box19941_1_gram116_run : box19941_1_gram115_left.bind (run row19941Orientation.signs 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731) = box19941_1_gram116_run0 :=
  box19941_1_gram116_run0_eq

private def box19941_1_gram116_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram116_run0 0 0 3 11 (-109754322135971) false).map Grid.toRows)
private def box19941_1_gram116_left : Option (Grid 12) := box19941_1_gram116_leftRows.map Grid.ofRows
private theorem box19941_1_gram116_left_eq : splitChild? row19941Orientation.signs box19941_1_gram116_run0 0 0 3 11 (-109754322135971) false = box19941_1_gram116_left := by decide +kernel

private def box19941_1_gram116_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram116_run0 0 0 3 11 (-109754322135971) true).map Grid.toRows)
private def box19941_1_gram116_right : Option (Grid 12) := box19941_1_gram116_rightRows.map Grid.ofRows
private theorem box19941_1_gram116_right_eq : splitChild? row19941Orientation.signs box19941_1_gram116_run0 0 0 3 11 (-109754322135971) true = box19941_1_gram116_right := by decide +kernel

private def box19941_1_gram117_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram116_left.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_1_gram117_run0 : Option (Grid 12) := box19941_1_gram117_run0Rows.map Grid.ofRows
private theorem box19941_1_gram117_run0_eq : (box19941_1_gram116_left.bind (run row19941Orientation.signs 1 0xb031)) = box19941_1_gram117_run0 := by decide +kernel

private theorem box19941_1_gram117_run : box19941_1_gram116_left.bind (run row19941Orientation.signs 1 0xb031) = box19941_1_gram117_run0 :=
  box19941_1_gram117_run0_eq

def box19941_1_gram117 : Tree 12 := .close 1 0xb031
private theorem box19941_1_gram117_checked : box19941_1_gram117.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram116_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram117_run (by decide +kernel)

private def box19941_1_gram118_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram116_right.bind (run row19941Orientation.signs 28 0x312032baa27672b3b253725321535362a632632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253))).map Grid.toRows)
private def box19941_1_gram118_run0 : Option (Grid 12) := box19941_1_gram118_run0Rows.map Grid.ofRows
private theorem box19941_1_gram118_run0_eq : (box19941_1_gram116_right.bind (run row19941Orientation.signs 28 0x312032baa27672b3b253725321535362a632632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253)) = box19941_1_gram118_run0 := by decide +kernel

private theorem box19941_1_gram118_run : box19941_1_gram116_right.bind (run row19941Orientation.signs 28 0x312032baa27672b3b253725321535362a632632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253) = box19941_1_gram118_run0 :=
  box19941_1_gram118_run0_eq

def box19941_1_gram118 : Tree 12 := .close 28 0x312032baa27672b3b253725321535362a632632065a775b4b7546052a632a27674a550b4b073a653a351705175baa5b3a532a2b372b3b253
private theorem box19941_1_gram118_checked : box19941_1_gram118.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram116_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram118_run (by decide +kernel)

def box19941_1_gram116 : Tree 12 := .split 12 0xa3417430a2b5a5b4b253a5b154b143b1b251b051b341b731 3 11 (-109754322135971) box19941_1_gram117 box19941_1_gram118
private theorem box19941_1_gram116_checked : box19941_1_gram116.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram115_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram116_run box19941_1_gram116_left_eq box19941_1_gram116_right_eq box19941_1_gram117_checked box19941_1_gram118_checked

private def box19941_1_gram119_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram115_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_1_gram119_run0 : Option (Grid 12) := box19941_1_gram119_run0Rows.map Grid.ofRows
private theorem box19941_1_gram119_run0_eq : (box19941_1_gram115_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_1_gram119_run0 := by decide +kernel

private theorem box19941_1_gram119_run : box19941_1_gram115_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_1_gram119_run0 :=
  box19941_1_gram119_run0_eq

def box19941_1_gram119 : Tree 12 := .close 1 0xb031
private theorem box19941_1_gram119_checked : box19941_1_gram119.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram115_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram119_run (by decide +kernel)

def box19941_1_gram115 : Tree 12 := .split 1 0xa1b4 1 11 (145926127960090) box19941_1_gram116 box19941_1_gram119
private theorem box19941_1_gram115_checked : box19941_1_gram115.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram114_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram115_run box19941_1_gram115_left_eq box19941_1_gram115_right_eq box19941_1_gram116_checked box19941_1_gram119_checked

private theorem box19941_1_gram120_run : box19941_1_gram114_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram114_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram114_right

private def box19941_1_gram120_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram114_right 0 0 1 11 (144335931896119) false).map Grid.toRows)
private def box19941_1_gram120_left : Option (Grid 12) := box19941_1_gram120_leftRows.map Grid.ofRows
private theorem box19941_1_gram120_left_eq : splitChild? row19941Orientation.signs box19941_1_gram114_right 0 0 1 11 (144335931896119) false = box19941_1_gram120_left := by decide +kernel

private def box19941_1_gram120_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram114_right 0 0 1 11 (144335931896119) true).map Grid.toRows)
private def box19941_1_gram120_right : Option (Grid 12) := box19941_1_gram120_rightRows.map Grid.ofRows
private theorem box19941_1_gram120_right_eq : splitChild? row19941Orientation.signs box19941_1_gram114_right 0 0 1 11 (144335931896119) true = box19941_1_gram120_right := by decide +kernel

private def box19941_1_gram121_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram120_left.bind (run row19941Orientation.signs 5 0x74ba7532435154b1b731))).map Grid.toRows)
private def box19941_1_gram121_run0 : Option (Grid 12) := box19941_1_gram121_run0Rows.map Grid.ofRows
private theorem box19941_1_gram121_run0_eq : (box19941_1_gram120_left.bind (run row19941Orientation.signs 5 0x74ba7532435154b1b731)) = box19941_1_gram121_run0 := by decide +kernel

private theorem box19941_1_gram121_run : box19941_1_gram120_left.bind (run row19941Orientation.signs 5 0x74ba7532435154b1b731) = box19941_1_gram121_run0 :=
  box19941_1_gram121_run0_eq

private def box19941_1_gram121_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram121_run0 0 0 4 11 (85399659460456) false).map Grid.toRows)
private def box19941_1_gram121_left : Option (Grid 12) := box19941_1_gram121_leftRows.map Grid.ofRows
private theorem box19941_1_gram121_left_eq : splitChild? row19941Orientation.signs box19941_1_gram121_run0 0 0 4 11 (85399659460456) false = box19941_1_gram121_left := by decide +kernel

private def box19941_1_gram121_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram121_run0 0 0 4 11 (85399659460456) true).map Grid.toRows)
private def box19941_1_gram121_right : Option (Grid 12) := box19941_1_gram121_rightRows.map Grid.ofRows
private theorem box19941_1_gram121_right_eq : splitChild? row19941Orientation.signs box19941_1_gram121_run0 0 0 4 11 (85399659460456) true = box19941_1_gram121_right := by decide +kernel

private def box19941_1_gram122_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram121_left.bind (run row19941Orientation.signs 9 0x5362635265a7a653a375a5b475b4a35454b1))).map Grid.toRows)
private def box19941_1_gram122_run0 : Option (Grid 12) := box19941_1_gram122_run0Rows.map Grid.ofRows
private theorem box19941_1_gram122_run0_eq : (box19941_1_gram121_left.bind (run row19941Orientation.signs 9 0x5362635265a7a653a375a5b475b4a35454b1)) = box19941_1_gram122_run0 := by decide +kernel

private theorem box19941_1_gram122_run : box19941_1_gram121_left.bind (run row19941Orientation.signs 9 0x5362635265a7a653a375a5b475b4a35454b1) = box19941_1_gram122_run0 :=
  box19941_1_gram122_run0_eq

def box19941_1_gram122 : Tree 12 := .close 9 0x5362635265a7a653a375a5b475b4a35454b1
private theorem box19941_1_gram122_checked : box19941_1_gram122.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram121_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram122_run (by decide +kernel)

private def box19941_1_gram123_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram121_right.bind (run row19941Orientation.signs 9 0x5362635265a7a653a375a5b475b4a35454b1))).map Grid.toRows)
private def box19941_1_gram123_run0 : Option (Grid 12) := box19941_1_gram123_run0Rows.map Grid.ofRows
private theorem box19941_1_gram123_run0_eq : (box19941_1_gram121_right.bind (run row19941Orientation.signs 9 0x5362635265a7a653a375a5b475b4a35454b1)) = box19941_1_gram123_run0 := by decide +kernel

private theorem box19941_1_gram123_run : box19941_1_gram121_right.bind (run row19941Orientation.signs 9 0x5362635265a7a653a375a5b475b4a35454b1) = box19941_1_gram123_run0 :=
  box19941_1_gram123_run0_eq

def box19941_1_gram123 : Tree 12 := .close 9 0x5362635265a7a653a375a5b475b4a35454b1
private theorem box19941_1_gram123_checked : box19941_1_gram123.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram121_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram123_run (by decide +kernel)

def box19941_1_gram121 : Tree 12 := .split 5 0x74ba7532435154b1b731 4 11 (85399659460456) box19941_1_gram122 box19941_1_gram123
private theorem box19941_1_gram121_checked : box19941_1_gram121.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram120_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram121_run box19941_1_gram121_left_eq box19941_1_gram121_right_eq box19941_1_gram122_checked box19941_1_gram123_checked

private def box19941_1_gram124_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram120_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_1_gram124_run0 : Option (Grid 12) := box19941_1_gram124_run0Rows.map Grid.ofRows
private theorem box19941_1_gram124_run0_eq : (box19941_1_gram120_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_1_gram124_run0 := by decide +kernel

private theorem box19941_1_gram124_run : box19941_1_gram120_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_1_gram124_run0 :=
  box19941_1_gram124_run0_eq

def box19941_1_gram124 : Tree 12 := .close 1 0xb031
private theorem box19941_1_gram124_checked : box19941_1_gram124.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram120_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram124_run (by decide +kernel)

def box19941_1_gram120 : Tree 12 := .split 0 0x0 1 11 (144335931896119) box19941_1_gram121 box19941_1_gram124
private theorem box19941_1_gram120_checked : box19941_1_gram120.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram114_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram120_run box19941_1_gram120_left_eq box19941_1_gram120_right_eq box19941_1_gram121_checked box19941_1_gram124_checked

def box19941_1_gram114 : Tree 12 := .split 0 0x0 4 11 (61648127543458) box19941_1_gram115 box19941_1_gram120
private theorem box19941_1_gram114_checked : box19941_1_gram114.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram113_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram114_run box19941_1_gram114_left_eq box19941_1_gram114_right_eq box19941_1_gram115_checked box19941_1_gram120_checked

private def box19941_1_gram125_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram113_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_1_gram125_run0 : Option (Grid 12) := box19941_1_gram125_run0Rows.map Grid.ofRows
private theorem box19941_1_gram125_run0_eq : (box19941_1_gram113_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_1_gram125_run0 := by decide +kernel

private theorem box19941_1_gram125_run : box19941_1_gram113_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_1_gram125_run0 :=
  box19941_1_gram125_run0_eq

private def box19941_1_gram125_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram125_run0 0 0 1 11 (156654255211450) false).map Grid.toRows)
private def box19941_1_gram125_left : Option (Grid 12) := box19941_1_gram125_leftRows.map Grid.ofRows
private theorem box19941_1_gram125_left_eq : splitChild? row19941Orientation.signs box19941_1_gram125_run0 0 0 1 11 (156654255211450) false = box19941_1_gram125_left := by decide +kernel

private def box19941_1_gram125_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram125_run0 0 0 1 11 (156654255211450) true).map Grid.toRows)
private def box19941_1_gram125_right : Option (Grid 12) := box19941_1_gram125_rightRows.map Grid.ofRows
private theorem box19941_1_gram125_right_eq : splitChild? row19941Orientation.signs box19941_1_gram125_run0 0 0 1 11 (156654255211450) true = box19941_1_gram125_right := by decide +kernel

private def box19941_1_gram126_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram125_left.bind (run row19941Orientation.signs 1 0xb051))).map Grid.toRows)
private def box19941_1_gram126_run0 : Option (Grid 12) := box19941_1_gram126_run0Rows.map Grid.ofRows
private theorem box19941_1_gram126_run0_eq : (box19941_1_gram125_left.bind (run row19941Orientation.signs 1 0xb051)) = box19941_1_gram126_run0 := by decide +kernel

private theorem box19941_1_gram126_run : box19941_1_gram125_left.bind (run row19941Orientation.signs 1 0xb051) = box19941_1_gram126_run0 :=
  box19941_1_gram126_run0_eq

private def box19941_1_gram126_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram126_run0 0 0 4 11 (61648127543458) false).map Grid.toRows)
private def box19941_1_gram126_left : Option (Grid 12) := box19941_1_gram126_leftRows.map Grid.ofRows
private theorem box19941_1_gram126_left_eq : splitChild? row19941Orientation.signs box19941_1_gram126_run0 0 0 4 11 (61648127543458) false = box19941_1_gram126_left := by decide +kernel

private def box19941_1_gram126_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram126_run0 0 0 4 11 (61648127543458) true).map Grid.toRows)
private def box19941_1_gram126_right : Option (Grid 12) := box19941_1_gram126_rightRows.map Grid.ofRows
private theorem box19941_1_gram126_right_eq : splitChild? row19941Orientation.signs box19941_1_gram126_run0 0 0 4 11 (61648127543458) true = box19941_1_gram126_right := by decide +kernel

private def box19941_1_gram127_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram126_left.bind (run row19941Orientation.signs 18 0xa276a675a653a253725375bab754a5b37541a341743143b5a2b5a5b4a1b454b354b143b0))).map Grid.toRows)
private def box19941_1_gram127_run0 : Option (Grid 12) := box19941_1_gram127_run0Rows.map Grid.ofRows
private theorem box19941_1_gram127_run0_eq : (box19941_1_gram126_left.bind (run row19941Orientation.signs 18 0xa276a675a653a253725375bab754a5b37541a341743143b5a2b5a5b4a1b454b354b143b0)) = box19941_1_gram127_run0 := by decide +kernel

private theorem box19941_1_gram127_run : box19941_1_gram126_left.bind (run row19941Orientation.signs 18 0xa276a675a653a253725375bab754a5b37541a341743143b5a2b5a5b4a1b454b354b143b0) = box19941_1_gram127_run0 :=
  box19941_1_gram127_run0_eq

def box19941_1_gram127 : Tree 12 := .close 18 0xa276a675a653a253725375bab754a5b37541a341743143b5a2b5a5b4a1b454b354b143b0
private theorem box19941_1_gram127_checked : box19941_1_gram127.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram126_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram127_run (by decide +kernel)

private def box19941_1_gram128_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram126_right.bind (run row19941Orientation.signs 5 0xa34143b5a2b5a1b454b1))).map Grid.toRows)
private def box19941_1_gram128_run0 : Option (Grid 12) := box19941_1_gram128_run0Rows.map Grid.ofRows
private theorem box19941_1_gram128_run0_eq : (box19941_1_gram126_right.bind (run row19941Orientation.signs 5 0xa34143b5a2b5a1b454b1)) = box19941_1_gram128_run0 := by decide +kernel

private theorem box19941_1_gram128_run : box19941_1_gram126_right.bind (run row19941Orientation.signs 5 0xa34143b5a2b5a1b454b1) = box19941_1_gram128_run0 :=
  box19941_1_gram128_run0_eq

private def box19941_1_gram128_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram128_run0 0 0 3 11 (-47862215502821) false).map Grid.toRows)
private def box19941_1_gram128_left : Option (Grid 12) := box19941_1_gram128_leftRows.map Grid.ofRows
private theorem box19941_1_gram128_left_eq : splitChild? row19941Orientation.signs box19941_1_gram128_run0 0 0 3 11 (-47862215502821) false = box19941_1_gram128_left := by decide +kernel

private def box19941_1_gram128_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram128_run0 0 0 3 11 (-47862215502821) true).map Grid.toRows)
private def box19941_1_gram128_right : Option (Grid 12) := box19941_1_gram128_rightRows.map Grid.ofRows
private theorem box19941_1_gram128_right_eq : splitChild? row19941Orientation.signs box19941_1_gram128_run0 0 0 3 11 (-47862215502821) true = box19941_1_gram128_right := by decide +kernel

private def box19941_1_gram129_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram128_left.bind (run row19941Orientation.signs 5 0x74ba7532b72172b3b253))).map Grid.toRows)
private def box19941_1_gram129_run0 : Option (Grid 12) := box19941_1_gram129_run0Rows.map Grid.ofRows
private theorem box19941_1_gram129_run0_eq : (box19941_1_gram128_left.bind (run row19941Orientation.signs 5 0x74ba7532b72172b3b253)) = box19941_1_gram129_run0 := by decide +kernel

private theorem box19941_1_gram129_run : box19941_1_gram128_left.bind (run row19941Orientation.signs 5 0x74ba7532b72172b3b253) = box19941_1_gram129_run0 :=
  box19941_1_gram129_run0_eq

private def box19941_1_gram129_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram129_run0 0 0 1 11 (132902723294452) false).map Grid.toRows)
private def box19941_1_gram129_left : Option (Grid 12) := box19941_1_gram129_leftRows.map Grid.ofRows
private theorem box19941_1_gram129_left_eq : splitChild? row19941Orientation.signs box19941_1_gram129_run0 0 0 1 11 (132902723294452) false = box19941_1_gram129_left := by decide +kernel

private def box19941_1_gram129_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram129_run0 0 0 1 11 (132902723294452) true).map Grid.toRows)
private def box19941_1_gram129_right : Option (Grid 12) := box19941_1_gram129_rightRows.map Grid.ofRows
private theorem box19941_1_gram129_right_eq : splitChild? row19941Orientation.signs box19941_1_gram129_run0 0 0 1 11 (132902723294452) true = box19941_1_gram129_right := by decide +kernel

private def box19941_1_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram129_left.bind (run row19941Orientation.signs 32 0x312032baa376a27621b563a5a675a375637575b4a5b3a2b372b3a653b253536265326320321074ba21b5a37575b4a354a5b3b25360525021b7302130321074ba21b5a5b470b454b1b051b721))).map Grid.toRows)
private def box19941_1_gram130_run0 : Option (Grid 12) := box19941_1_gram130_run0Rows.map Grid.ofRows
private theorem box19941_1_gram130_run0_eq : (box19941_1_gram129_left.bind (run row19941Orientation.signs 32 0x312032baa376a27621b563a5a675a375637575b4a5b3a2b372b3a653b253536265326320321074ba21b5a37575b4a354a5b3b25360525021b7302130321074ba21b5a5b470b454b1b051b721)) = box19941_1_gram130_run0 := by decide +kernel

private def box19941_1_gram130_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram130_run0.bind (run row19941Orientation.signs 6 0x312032baa376a27621b563a5))).map Grid.toRows)
private def box19941_1_gram130_run32 : Option (Grid 12) := box19941_1_gram130_run32Rows.map Grid.ofRows
private theorem box19941_1_gram130_run32_eq : (box19941_1_gram130_run0.bind (run row19941Orientation.signs 6 0x312032baa376a27621b563a5)) = box19941_1_gram130_run32 := by decide +kernel

private theorem box19941_1_gram130_run : box19941_1_gram129_left.bind (run row19941Orientation.signs 38 0x312032baa376a27621b563a5a675a375637575b4a5b3a2b372b3a653b253536265326320321074ba21b5a37575b4a354a5b3b25360525021b7302130321074ba21b5a5b470b454b1b051b721) = box19941_1_gram130_run32 :=
  run_from_eq row19941Orientation.signs 32 6 0x312032baa376a27621b563a5a675a375637575b4a5b3a2b372b3a653b253536265326320321074ba21b5a37575b4a354a5b3b25360525021b7302130321074ba21b5a5b470b454b1b051b721 box19941_1_gram130_run0_eq (box19941_1_gram130_run32_eq)

def box19941_1_gram130 : Tree 12 := .close 38 0x312032baa376a27621b563a5a675a375637575b4a5b3a2b372b3a653b253536265326320321074ba21b5a37575b4a354a5b3b25360525021b7302130321074ba21b5a5b470b454b1b051b721
private theorem box19941_1_gram130_checked : box19941_1_gram130.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram129_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram130_run (by decide +kernel)

private def box19941_1_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram129_right.bind (run row19941Orientation.signs 24 0x327663a5a375a5b372535362635265a7a37575b4a5b3a653a34143b0b73074baa1b470b4b754a5b3a5b154b1b051b041))).map Grid.toRows)
private def box19941_1_gram131_run0 : Option (Grid 12) := box19941_1_gram131_run0Rows.map Grid.ofRows
private theorem box19941_1_gram131_run0_eq : (box19941_1_gram129_right.bind (run row19941Orientation.signs 24 0x327663a5a375a5b372535362635265a7a37575b4a5b3a653a34143b0b73074baa1b470b4b754a5b3a5b154b1b051b041)) = box19941_1_gram131_run0 := by decide +kernel

private theorem box19941_1_gram131_run : box19941_1_gram129_right.bind (run row19941Orientation.signs 24 0x327663a5a375a5b372535362635265a7a37575b4a5b3a653a34143b0b73074baa1b470b4b754a5b3a5b154b1b051b041) = box19941_1_gram131_run0 :=
  box19941_1_gram131_run0_eq

def box19941_1_gram131 : Tree 12 := .close 24 0x327663a5a375a5b372535362635265a7a37575b4a5b3a653a34143b0b73074baa1b470b4b754a5b3a5b154b1b051b041
private theorem box19941_1_gram131_checked : box19941_1_gram131.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram129_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram131_run (by decide +kernel)

def box19941_1_gram129 : Tree 12 := .split 5 0x74ba7532b72172b3b253 1 11 (132902723294452) box19941_1_gram130 box19941_1_gram131
private theorem box19941_1_gram129_checked : box19941_1_gram129.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram128_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram129_run box19941_1_gram129_left_eq box19941_1_gram129_right_eq box19941_1_gram130_checked box19941_1_gram131_checked

private def box19941_1_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram128_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b65265326032b051b1306320321021b5b683b083b253))).map Grid.toRows)
private def box19941_1_gram132_run0 : Option (Grid 12) := box19941_1_gram132_run0Rows.map Grid.ofRows
private theorem box19941_1_gram132_run0_eq : (box19941_1_gram128_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b65265326032b051b1306320321021b5b683b083b253)) = box19941_1_gram132_run0 := by decide +kernel

private theorem box19941_1_gram132_run : box19941_1_gram128_right.bind (run row19941Orientation.signs 14 0xb06363b260b2b65265326032b051b1306320321021b5b683b083b253) = box19941_1_gram132_run0 :=
  box19941_1_gram132_run0_eq

def box19941_1_gram132 : Tree 12 := .close 14 0xb06363b260b2b65265326032b051b1306320321021b5b683b083b253
private theorem box19941_1_gram132_checked : box19941_1_gram132.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram128_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram132_run (by decide +kernel)

def box19941_1_gram128 : Tree 12 := .split 5 0xa34143b5a2b5a1b454b1 3 11 (-47862215502821) box19941_1_gram129 box19941_1_gram132
private theorem box19941_1_gram128_checked : box19941_1_gram128.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram126_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram128_run box19941_1_gram128_left_eq box19941_1_gram128_right_eq box19941_1_gram129_checked box19941_1_gram132_checked

def box19941_1_gram126 : Tree 12 := .split 1 0xb051 4 11 (61648127543458) box19941_1_gram127 box19941_1_gram128
private theorem box19941_1_gram126_checked : box19941_1_gram126.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram125_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram126_run box19941_1_gram126_left_eq box19941_1_gram126_right_eq box19941_1_gram127_checked box19941_1_gram128_checked

private def box19941_1_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram125_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a35175baa5b3a3517430a5b37081a34181b043b5a5b4a1b454b1b451b351b051))).map Grid.toRows)
private def box19941_1_gram133_run0 : Option (Grid 12) := box19941_1_gram133_run0Rows.map Grid.ofRows
private theorem box19941_1_gram133_run0_eq : (box19941_1_gram125_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a35175baa5b3a3517430a5b37081a34181b043b5a5b4a1b454b1b451b351b051)) = box19941_1_gram133_run0 := by decide +kernel

private theorem box19941_1_gram133_run : box19941_1_gram125_right.bind (run row19941Orientation.signs 18 0x74a5a5b3a35175baa5b3a3517430a5b37081a34181b043b5a5b4a1b454b1b451b351b051) = box19941_1_gram133_run0 :=
  box19941_1_gram133_run0_eq

private def box19941_1_gram133_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram133_run0 0 0 3 11 (-46981204481710) false).map Grid.toRows)
private def box19941_1_gram133_left : Option (Grid 12) := box19941_1_gram133_leftRows.map Grid.ofRows
private theorem box19941_1_gram133_left_eq : splitChild? row19941Orientation.signs box19941_1_gram133_run0 0 0 3 11 (-46981204481710) false = box19941_1_gram133_left := by decide +kernel

private def box19941_1_gram133_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram133_run0 0 0 3 11 (-46981204481710) true).map Grid.toRows)
private def box19941_1_gram133_right : Option (Grid 12) := box19941_1_gram133_rightRows.map Grid.ofRows
private theorem box19941_1_gram133_right_eq : splitChild? row19941Orientation.signs box19941_1_gram133_run0 0 0 3 11 (-46981204481710) true = box19941_1_gram133_right := by decide +kernel

private def box19941_1_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram133_left.bind (run row19941Orientation.signs 1 0xb531))).map Grid.toRows)
private def box19941_1_gram134_run0 : Option (Grid 12) := box19941_1_gram134_run0Rows.map Grid.ofRows
private theorem box19941_1_gram134_run0_eq : (box19941_1_gram133_left.bind (run row19941Orientation.signs 1 0xb531)) = box19941_1_gram134_run0 := by decide +kernel

private theorem box19941_1_gram134_run : box19941_1_gram133_left.bind (run row19941Orientation.signs 1 0xb531) = box19941_1_gram134_run0 :=
  box19941_1_gram134_run0_eq

def box19941_1_gram134 : Tree 12 := .close 1 0xb531
private theorem box19941_1_gram134_checked : box19941_1_gram134.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram133_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram134_run (by decide +kernel)

private def box19941_1_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram133_right.bind (run row19941Orientation.signs 10 0x30626352605265a750b475a4a5b354b3b083a653))).map Grid.toRows)
private def box19941_1_gram135_run0 : Option (Grid 12) := box19941_1_gram135_run0Rows.map Grid.ofRows
private theorem box19941_1_gram135_run0_eq : (box19941_1_gram133_right.bind (run row19941Orientation.signs 10 0x30626352605265a750b475a4a5b354b3b083a653)) = box19941_1_gram135_run0 := by decide +kernel

private theorem box19941_1_gram135_run : box19941_1_gram133_right.bind (run row19941Orientation.signs 10 0x30626352605265a750b475a4a5b354b3b083a653) = box19941_1_gram135_run0 :=
  box19941_1_gram135_run0_eq

def box19941_1_gram135 : Tree 12 := .close 10 0x30626352605265a750b475a4a5b354b3b083a653
private theorem box19941_1_gram135_checked : box19941_1_gram135.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram133_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram135_run (by decide +kernel)

def box19941_1_gram133 : Tree 12 := .split 18 0x74a5a5b3a35175baa5b3a3517430a5b37081a34181b043b5a5b4a1b454b1b451b351b051 3 11 (-46981204481710) box19941_1_gram134 box19941_1_gram135
private theorem box19941_1_gram133_checked : box19941_1_gram133.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram125_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram133_run box19941_1_gram133_left_eq box19941_1_gram133_right_eq box19941_1_gram134_checked box19941_1_gram135_checked

def box19941_1_gram125 : Tree 12 := .split 2 0xb083b253 1 11 (156654255211450) box19941_1_gram126 box19941_1_gram133
private theorem box19941_1_gram125_checked : box19941_1_gram125.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram113_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram125_run box19941_1_gram125_left_eq box19941_1_gram125_right_eq box19941_1_gram126_checked box19941_1_gram133_checked

def box19941_1_gram113 : Tree 12 := .split 0 0x0 3 11 (-81579367296179) box19941_1_gram114 box19941_1_gram125
private theorem box19941_1_gram113_checked : box19941_1_gram113.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram112_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram113_run box19941_1_gram113_left_eq box19941_1_gram113_right_eq box19941_1_gram114_checked box19941_1_gram125_checked

private theorem box19941_1_gram136_run : box19941_1_gram112_right.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram112_right :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram112_right

private def box19941_1_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram112_right 0 0 3 11 (-81579367296179) false).map Grid.toRows)
private def box19941_1_gram136_left : Option (Grid 12) := box19941_1_gram136_leftRows.map Grid.ofRows
private theorem box19941_1_gram136_left_eq : splitChild? row19941Orientation.signs box19941_1_gram112_right 0 0 3 11 (-81579367296179) false = box19941_1_gram136_left := by decide +kernel

private def box19941_1_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram112_right 0 0 3 11 (-81579367296179) true).map Grid.toRows)
private def box19941_1_gram136_right : Option (Grid 12) := box19941_1_gram136_rightRows.map Grid.ofRows
private theorem box19941_1_gram136_right_eq : splitChild? row19941Orientation.signs box19941_1_gram112_right 0 0 3 11 (-81579367296179) true = box19941_1_gram136_right := by decide +kernel

private def box19941_1_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram136_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153))).map Grid.toRows)
private def box19941_1_gram137_run0 : Option (Grid 12) := box19941_1_gram137_run0Rows.map Grid.ofRows
private theorem box19941_1_gram137_run0_eq : (box19941_1_gram136_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153)) = box19941_1_gram137_run0 := by decide +kernel

private theorem box19941_1_gram137_run : box19941_1_gram136_left.bind (run row19941Orientation.signs 5 0x74bab051b73181b3b153) = box19941_1_gram137_run0 :=
  box19941_1_gram137_run0_eq

private def box19941_1_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram137_run0 0 0 4 11 (156654255211450) false).map Grid.toRows)
private def box19941_1_gram137_left : Option (Grid 12) := box19941_1_gram137_leftRows.map Grid.ofRows
private theorem box19941_1_gram137_left_eq : splitChild? row19941Orientation.signs box19941_1_gram137_run0 0 0 4 11 (156654255211450) false = box19941_1_gram137_left := by decide +kernel

private def box19941_1_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram137_run0 0 0 4 11 (156654255211450) true).map Grid.toRows)
private def box19941_1_gram137_right : Option (Grid 12) := box19941_1_gram137_rightRows.map Grid.ofRows
private theorem box19941_1_gram137_right_eq : splitChild? row19941Orientation.signs box19941_1_gram137_run0 0 0 4 11 (156654255211450) true = box19941_1_gram137_right := by decide +kernel

private theorem box19941_1_gram138_run : box19941_1_gram137_left.bind (run row19941Orientation.signs 0 0x0) = box19941_1_gram137_left :=
  run_from_zero row19941Orientation.signs 0 box19941_1_gram137_left

private def box19941_1_gram138_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram137_left 0 0 1 11 (145926127960090) false).map Grid.toRows)
private def box19941_1_gram138_left : Option (Grid 12) := box19941_1_gram138_leftRows.map Grid.ofRows
private theorem box19941_1_gram138_left_eq : splitChild? row19941Orientation.signs box19941_1_gram137_left 0 0 1 11 (145926127960090) false = box19941_1_gram138_left := by decide +kernel

private def box19941_1_gram138_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram137_left 0 0 1 11 (145926127960090) true).map Grid.toRows)
private def box19941_1_gram138_right : Option (Grid 12) := box19941_1_gram138_rightRows.map Grid.ofRows
private theorem box19941_1_gram138_right_eq : splitChild? row19941Orientation.signs box19941_1_gram137_left 0 0 1 11 (145926127960090) true = box19941_1_gram138_right := by decide +kernel

private def box19941_1_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram138_left.bind (run row19941Orientation.signs 32 0x9120921090b6219661b46094b97491749074906264b1b69192719761b741904174bab6a764a7b7a46194a674917464b164b074bab6a764a797b4b7a491a4b974a974a674a174b671b74174bab051b741))).map Grid.toRows)
private def box19941_1_gram139_run0 : Option (Grid 12) := box19941_1_gram139_run0Rows.map Grid.ofRows
private theorem box19941_1_gram139_run0_eq : (box19941_1_gram138_left.bind (run row19941Orientation.signs 32 0x9120921090b6219661b46094b97491749074906264b1b69192719761b741904174bab6a764a7b7a46194a674917464b164b074bab6a764a797b4b7a491a4b974a974a674a174b671b74174bab051b741)) = box19941_1_gram139_run0 := by decide +kernel

private def box19941_1_gram139_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram139_run0.bind (run row19941Orientation.signs 8 0x9120921090b6219661b46094b9749174))).map Grid.toRows)
private def box19941_1_gram139_run32 : Option (Grid 12) := box19941_1_gram139_run32Rows.map Grid.ofRows
private theorem box19941_1_gram139_run32_eq : (box19941_1_gram139_run0.bind (run row19941Orientation.signs 8 0x9120921090b6219661b46094b9749174)) = box19941_1_gram139_run32 := by decide +kernel

private theorem box19941_1_gram139_run : box19941_1_gram138_left.bind (run row19941Orientation.signs 40 0x9120921090b6219661b46094b97491749074906264b1b69192719761b741904174bab6a764a7b7a46194a674917464b164b074bab6a764a797b4b7a491a4b974a974a674a174b671b74174bab051b741) = box19941_1_gram139_run32 :=
  run_from_eq row19941Orientation.signs 32 8 0x9120921090b6219661b46094b97491749074906264b1b69192719761b741904174bab6a764a7b7a46194a674917464b164b074bab6a764a797b4b7a491a4b974a974a674a174b671b74174bab051b741 box19941_1_gram139_run0_eq (box19941_1_gram139_run32_eq)

def box19941_1_gram139 : Tree 12 := .close 40 0x9120921090b6219661b46094b97491749074906264b1b69192719761b741904174bab6a764a7b7a46194a674917464b164b074bab6a764a797b4b7a491a4b974a974a674a174b671b74174bab051b741
private theorem box19941_1_gram139_checked : box19941_1_gram139.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram138_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram139_run (by decide +kernel)

private def box19941_1_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram138_right.bind (run row19941Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19941_1_gram140_run0 : Option (Grid 12) := box19941_1_gram140_run0Rows.map Grid.ofRows
private theorem box19941_1_gram140_run0_eq : (box19941_1_gram138_right.bind (run row19941Orientation.signs 1 0xb031)) = box19941_1_gram140_run0 := by decide +kernel

private theorem box19941_1_gram140_run : box19941_1_gram138_right.bind (run row19941Orientation.signs 1 0xb031) = box19941_1_gram140_run0 :=
  box19941_1_gram140_run0_eq

def box19941_1_gram140 : Tree 12 := .close 1 0xb031
private theorem box19941_1_gram140_checked : box19941_1_gram140.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram138_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram140_run (by decide +kernel)

def box19941_1_gram138 : Tree 12 := .split 0 0x0 1 11 (145926127960090) box19941_1_gram139 box19941_1_gram140
private theorem box19941_1_gram138_checked : box19941_1_gram138.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram137_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram138_run box19941_1_gram138_left_eq box19941_1_gram138_right_eq box19941_1_gram139_checked box19941_1_gram140_checked

private def box19941_1_gram141_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram137_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0))).map Grid.toRows)
private def box19941_1_gram141_run0 : Option (Grid 12) := box19941_1_gram141_run0Rows.map Grid.ofRows
private theorem box19941_1_gram141_run0_eq : (box19941_1_gram137_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0)) = box19941_1_gram141_run0 := by decide +kernel

private theorem box19941_1_gram141_run : box19941_1_gram137_right.bind (run row19941Orientation.signs 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0) = box19941_1_gram141_run0 :=
  box19941_1_gram141_run0_eq

def box19941_1_gram141 : Tree 12 := .close 10 0xb4a7b7a4b783874174bab4a7b7a4b783874184b0
private theorem box19941_1_gram141_checked : box19941_1_gram141.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram137_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram141_run (by decide +kernel)

def box19941_1_gram137 : Tree 12 := .split 5 0x74bab051b73181b3b153 4 11 (156654255211450) box19941_1_gram138 box19941_1_gram141
private theorem box19941_1_gram137_checked : box19941_1_gram137.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram136_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram137_run box19941_1_gram137_left_eq box19941_1_gram137_right_eq box19941_1_gram138_checked box19941_1_gram141_checked

private def box19941_1_gram142_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram136_right.bind (run row19941Orientation.signs 2 0xb083b253))).map Grid.toRows)
private def box19941_1_gram142_run0 : Option (Grid 12) := box19941_1_gram142_run0Rows.map Grid.ofRows
private theorem box19941_1_gram142_run0_eq : (box19941_1_gram136_right.bind (run row19941Orientation.signs 2 0xb083b253)) = box19941_1_gram142_run0 := by decide +kernel

private theorem box19941_1_gram142_run : box19941_1_gram136_right.bind (run row19941Orientation.signs 2 0xb083b253) = box19941_1_gram142_run0 :=
  box19941_1_gram142_run0_eq

private def box19941_1_gram142_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram142_run0 0 0 1 11 (156654255211450) false).map Grid.toRows)
private def box19941_1_gram142_left : Option (Grid 12) := box19941_1_gram142_leftRows.map Grid.ofRows
private theorem box19941_1_gram142_left_eq : splitChild? row19941Orientation.signs box19941_1_gram142_run0 0 0 1 11 (156654255211450) false = box19941_1_gram142_left := by decide +kernel

private def box19941_1_gram142_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram142_run0 0 0 1 11 (156654255211450) true).map Grid.toRows)
private def box19941_1_gram142_right : Option (Grid 12) := box19941_1_gram142_rightRows.map Grid.ofRows
private theorem box19941_1_gram142_right_eq : splitChild? row19941Orientation.signs box19941_1_gram142_run0 0 0 1 11 (156654255211450) true = box19941_1_gram142_right := by decide +kernel

private def box19941_1_gram143_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram142_left.bind (run row19941Orientation.signs 6 0x74bab74181b074bab051b721))).map Grid.toRows)
private def box19941_1_gram143_run0 : Option (Grid 12) := box19941_1_gram143_run0Rows.map Grid.ofRows
private theorem box19941_1_gram143_run0_eq : (box19941_1_gram142_left.bind (run row19941Orientation.signs 6 0x74bab74181b074bab051b721)) = box19941_1_gram143_run0 := by decide +kernel

private theorem box19941_1_gram143_run : box19941_1_gram142_left.bind (run row19941Orientation.signs 6 0x74bab74181b074bab051b721) = box19941_1_gram143_run0 :=
  box19941_1_gram143_run0_eq

private def box19941_1_gram143_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram143_run0 0 0 4 11 (156654255211450) false).map Grid.toRows)
private def box19941_1_gram143_left : Option (Grid 12) := box19941_1_gram143_leftRows.map Grid.ofRows
private theorem box19941_1_gram143_left_eq : splitChild? row19941Orientation.signs box19941_1_gram143_run0 0 0 4 11 (156654255211450) false = box19941_1_gram143_left := by decide +kernel

private def box19941_1_gram143_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram143_run0 0 0 4 11 (156654255211450) true).map Grid.toRows)
private def box19941_1_gram143_right : Option (Grid 12) := box19941_1_gram143_rightRows.map Grid.ofRows
private theorem box19941_1_gram143_right_eq : splitChild? row19941Orientation.signs box19941_1_gram143_run0 0 0 4 11 (156654255211450) true = box19941_1_gram143_right := by decide +kernel

private def box19941_1_gram144_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram143_left.bind (run row19941Orientation.signs 21 0xb630632032102196917492b39783615393b263b260b2b671b74174bab6a7b974a67487b3b74174bab741))).map Grid.toRows)
private def box19941_1_gram144_run0 : Option (Grid 12) := box19941_1_gram144_run0Rows.map Grid.ofRows
private theorem box19941_1_gram144_run0_eq : (box19941_1_gram143_left.bind (run row19941Orientation.signs 21 0xb630632032102196917492b39783615393b263b260b2b671b74174bab6a7b974a67487b3b74174bab741)) = box19941_1_gram144_run0 := by decide +kernel

private theorem box19941_1_gram144_run : box19941_1_gram143_left.bind (run row19941Orientation.signs 21 0xb630632032102196917492b39783615393b263b260b2b671b74174bab6a7b974a67487b3b74174bab741) = box19941_1_gram144_run0 :=
  box19941_1_gram144_run0_eq

def box19941_1_gram144 : Tree 12 := .close 21 0xb630632032102196917492b39783615393b263b260b2b671b74174bab6a7b974a67487b3b74174bab741
private theorem box19941_1_gram144_checked : box19941_1_gram144.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram143_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram144_run (by decide +kernel)

private def box19941_1_gram145_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram143_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0))).map Grid.toRows)
private def box19941_1_gram145_run0 : Option (Grid 12) := box19941_1_gram145_run0Rows.map Grid.ofRows
private theorem box19941_1_gram145_run0_eq : (box19941_1_gram143_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0)) = box19941_1_gram145_run0 := by decide +kernel

private theorem box19941_1_gram145_run : box19941_1_gram143_right.bind (run row19941Orientation.signs 10 0x81949174978393b2874174bab7a4b974b74184b0) = box19941_1_gram145_run0 :=
  box19941_1_gram145_run0_eq

def box19941_1_gram145 : Tree 12 := .close 10 0x81949174978393b2874174bab7a4b974b74184b0
private theorem box19941_1_gram145_checked : box19941_1_gram145.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram143_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram145_run (by decide +kernel)

def box19941_1_gram143 : Tree 12 := .split 6 0x74bab74181b074bab051b721 4 11 (156654255211450) box19941_1_gram144 box19941_1_gram145
private theorem box19941_1_gram143_checked : box19941_1_gram143.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram142_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram143_run box19941_1_gram143_left_eq box19941_1_gram143_right_eq box19941_1_gram144_checked box19941_1_gram145_checked

private def box19941_1_gram146_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram142_right.bind (run row19941Orientation.signs 7 0xb081873181b0b08181b0b051b731))).map Grid.toRows)
private def box19941_1_gram146_run0 : Option (Grid 12) := box19941_1_gram146_run0Rows.map Grid.ofRows
private theorem box19941_1_gram146_run0_eq : (box19941_1_gram142_right.bind (run row19941Orientation.signs 7 0xb081873181b0b08181b0b051b731)) = box19941_1_gram146_run0 := by decide +kernel

private theorem box19941_1_gram146_run : box19941_1_gram142_right.bind (run row19941Orientation.signs 7 0xb081873181b0b08181b0b051b731) = box19941_1_gram146_run0 :=
  box19941_1_gram146_run0_eq

private def box19941_1_gram146_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram146_run0 0 0 4 11 (156654255211450) false).map Grid.toRows)
private def box19941_1_gram146_left : Option (Grid 12) := box19941_1_gram146_leftRows.map Grid.ofRows
private theorem box19941_1_gram146_left_eq : splitChild? row19941Orientation.signs box19941_1_gram146_run0 0 0 4 11 (156654255211450) false = box19941_1_gram146_left := by decide +kernel

private def box19941_1_gram146_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram146_run0 0 0 4 11 (156654255211450) true).map Grid.toRows)
private def box19941_1_gram146_right : Option (Grid 12) := box19941_1_gram146_rightRows.map Grid.ofRows
private theorem box19941_1_gram146_right_eq : splitChild? row19941Orientation.signs box19941_1_gram146_run0 0 0 4 11 (156654255211450) true = box19941_1_gram146_right := by decide +kernel

private def box19941_1_gram147_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram146_left.bind (run row19941Orientation.signs 7 0xa3b7b7307081b3414351a5b454b1))).map Grid.toRows)
private def box19941_1_gram147_run0 : Option (Grid 12) := box19941_1_gram147_run0Rows.map Grid.ofRows
private theorem box19941_1_gram147_run0_eq : (box19941_1_gram146_left.bind (run row19941Orientation.signs 7 0xa3b7b7307081b3414351a5b454b1)) = box19941_1_gram147_run0 := by decide +kernel

private theorem box19941_1_gram147_run : box19941_1_gram146_left.bind (run row19941Orientation.signs 7 0xa3b7b7307081b3414351a5b454b1) = box19941_1_gram147_run0 :=
  box19941_1_gram147_run0_eq

private def box19941_1_gram147_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram147_run0 0 0 3 11 (-42280854273139) false).map Grid.toRows)
private def box19941_1_gram147_left : Option (Grid 12) := box19941_1_gram147_leftRows.map Grid.ofRows
private theorem box19941_1_gram147_left_eq : splitChild? row19941Orientation.signs box19941_1_gram147_run0 0 0 3 11 (-42280854273139) false = box19941_1_gram147_left := by decide +kernel

private def box19941_1_gram147_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_1_gram147_run0 0 0 3 11 (-42280854273139) true).map Grid.toRows)
private def box19941_1_gram147_right : Option (Grid 12) := box19941_1_gram147_rightRows.map Grid.ofRows
private theorem box19941_1_gram147_right_eq : splitChild? row19941Orientation.signs box19941_1_gram147_run0 0 0 3 11 (-42280854273139) true = box19941_1_gram147_right := by decide +kernel

private def box19941_1_gram148_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram147_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731))).map Grid.toRows)
private def box19941_1_gram148_run0 : Option (Grid 12) := box19941_1_gram148_run0Rows.map Grid.ofRows
private theorem box19941_1_gram148_run0_eq : (box19941_1_gram147_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731)) = box19941_1_gram148_run0 := by decide +kernel

private theorem box19941_1_gram148_run : box19941_1_gram147_left.bind (run row19941Orientation.signs 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731) = box19941_1_gram148_run0 :=
  box19941_1_gram148_run0_eq

def box19941_1_gram148 : Tree 12 := .close 12 0x5362635265a775a4a5b3a653638174baa3b7a5b381b3b731
private theorem box19941_1_gram148_checked : box19941_1_gram148.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram147_left = true :=
  Tree.checkToFrom_close_eq box19941_1_gram148_run (by decide +kernel)

private def box19941_1_gram149_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram147_right.bind (run row19941Orientation.signs 13 0x706363b260b2b68270818671821087b382b381b3b683b083b253))).map Grid.toRows)
private def box19941_1_gram149_run0 : Option (Grid 12) := box19941_1_gram149_run0Rows.map Grid.ofRows
private theorem box19941_1_gram149_run0_eq : (box19941_1_gram147_right.bind (run row19941Orientation.signs 13 0x706363b260b2b68270818671821087b382b381b3b683b083b253)) = box19941_1_gram149_run0 := by decide +kernel

private theorem box19941_1_gram149_run : box19941_1_gram147_right.bind (run row19941Orientation.signs 13 0x706363b260b2b68270818671821087b382b381b3b683b083b253) = box19941_1_gram149_run0 :=
  box19941_1_gram149_run0_eq

def box19941_1_gram149 : Tree 12 := .close 13 0x706363b260b2b68270818671821087b382b381b3b683b083b253
private theorem box19941_1_gram149_checked : box19941_1_gram149.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram147_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram149_run (by decide +kernel)

def box19941_1_gram147 : Tree 12 := .split 7 0xa3b7b7307081b3414351a5b454b1 3 11 (-42280854273139) box19941_1_gram148 box19941_1_gram149
private theorem box19941_1_gram147_checked : box19941_1_gram147.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram146_left = true :=
  Tree.checkToFrom_split_eq box19941_1_gram147_run box19941_1_gram147_left_eq box19941_1_gram147_right_eq box19941_1_gram148_checked box19941_1_gram149_checked

private def box19941_1_gram150_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram146_right.bind (run row19941Orientation.signs 32 0x9074978393b290b2748140819371927197418741904174ba72b9b7a481949184b9749174978393b27481b741874184b0b94074bab7a490b274814081b741874184b074bab7a492b374814081b74184b074bab9a4908493b27481408184b0b940))).map Grid.toRows)
private def box19941_1_gram150_run0 : Option (Grid 12) := box19941_1_gram150_run0Rows.map Grid.ofRows
private theorem box19941_1_gram150_run0_eq : (box19941_1_gram146_right.bind (run row19941Orientation.signs 32 0x9074978393b290b2748140819371927197418741904174ba72b9b7a481949184b9749174978393b27481b741874184b0b94074bab7a490b274814081b741874184b074bab7a492b374814081b74184b074bab9a4908493b27481408184b0b940)) = box19941_1_gram150_run0 := by decide +kernel

private def box19941_1_gram150_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_1_gram150_run0.bind (run row19941Orientation.signs 16 0x9074978393b290b2748140819371927197418741904174ba72b9b7a481949184))).map Grid.toRows)
private def box19941_1_gram150_run32 : Option (Grid 12) := box19941_1_gram150_run32Rows.map Grid.ofRows
private theorem box19941_1_gram150_run32_eq : (box19941_1_gram150_run0.bind (run row19941Orientation.signs 16 0x9074978393b290b2748140819371927197418741904174ba72b9b7a481949184)) = box19941_1_gram150_run32 := by decide +kernel

private theorem box19941_1_gram150_run : box19941_1_gram146_right.bind (run row19941Orientation.signs 48 0x9074978393b290b2748140819371927197418741904174ba72b9b7a481949184b9749174978393b27481b741874184b0b94074bab7a490b274814081b741874184b074bab7a492b374814081b74184b074bab9a4908493b27481408184b0b940) = box19941_1_gram150_run32 :=
  run_from_eq row19941Orientation.signs 32 16 0x9074978393b290b2748140819371927197418741904174ba72b9b7a481949184b9749174978393b27481b741874184b0b94074bab7a490b274814081b741874184b074bab7a492b374814081b74184b074bab9a4908493b27481408184b0b940 box19941_1_gram150_run0_eq (box19941_1_gram150_run32_eq)

def box19941_1_gram150 : Tree 12 := .close 48 0x9074978393b290b2748140819371927197418741904174ba72b9b7a481949184b9749174978393b27481b741874184b0b94074bab7a490b274814081b741874184b074bab7a492b374814081b74184b074bab9a4908493b27481408184b0b940
private theorem box19941_1_gram150_checked : box19941_1_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram146_right = true :=
  Tree.checkToFrom_close_eq box19941_1_gram150_run (by decide +kernel)

def box19941_1_gram146 : Tree 12 := .split 7 0xb081873181b0b08181b0b051b731 4 11 (156654255211450) box19941_1_gram147 box19941_1_gram150
private theorem box19941_1_gram146_checked : box19941_1_gram146.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram142_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram146_run box19941_1_gram146_left_eq box19941_1_gram146_right_eq box19941_1_gram147_checked box19941_1_gram150_checked

def box19941_1_gram142 : Tree 12 := .split 2 0xb083b253 1 11 (156654255211450) box19941_1_gram143 box19941_1_gram146
private theorem box19941_1_gram142_checked : box19941_1_gram142.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram136_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram142_run box19941_1_gram142_left_eq box19941_1_gram142_right_eq box19941_1_gram143_checked box19941_1_gram146_checked

def box19941_1_gram136 : Tree 12 := .split 0 0x0 3 11 (-81579367296179) box19941_1_gram137 box19941_1_gram142
private theorem box19941_1_gram136_checked : box19941_1_gram136.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram112_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram136_run box19941_1_gram136_left_eq box19941_1_gram136_right_eq box19941_1_gram137_checked box19941_1_gram142_checked

def box19941_1_gram112 : Tree 12 := .split 22 0x6532632061207253605260325021823021303210215321303210615321532130632032102153b35121303210 4 11 (109151191377454) box19941_1_gram113 box19941_1_gram136
theorem box19941_1_gram112_checked : box19941_1_gram112.checkToFrom row19941Orientation.signs (fun _ => false) box19941_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box19941_1_gram112_run box19941_1_gram112_left_eq box19941_1_gram112_right_eq box19941_1_gram113_checked box19941_1_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
