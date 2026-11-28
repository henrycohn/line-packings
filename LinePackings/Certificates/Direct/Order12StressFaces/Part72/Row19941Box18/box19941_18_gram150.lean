module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19941Box18.Bounds

/-! # Gram checks for row 19941 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box19941_18_gram150_run : box19941_18_gram2_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram2_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram2_right

private def box19941_18_gram150_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram2_right 0 0 1 11 (69312436210029) false).map Grid.toRows)
private def box19941_18_gram150_left : Option (Grid 12) := box19941_18_gram150_leftRows.map Grid.ofRows
private theorem box19941_18_gram150_left_eq : splitChild? row19941Orientation.signs box19941_18_gram2_right 0 0 1 11 (69312436210029) false = box19941_18_gram150_left := by decide +kernel

private def box19941_18_gram150_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram2_right 0 0 1 11 (69312436210029) true).map Grid.toRows)
private def box19941_18_gram150_right : Option (Grid 12) := box19941_18_gram150_rightRows.map Grid.ofRows
private theorem box19941_18_gram150_right_eq : splitChild? row19941Orientation.signs box19941_18_gram2_right 0 0 1 11 (69312436210029) true = box19941_18_gram150_right := by decide +kernel

private def box19941_18_gram151_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram150_left.bind (run row19941Orientation.signs 1 0x54b1))).map Grid.toRows)
private def box19941_18_gram151_run0 : Option (Grid 12) := box19941_18_gram151_run0Rows.map Grid.ofRows
private theorem box19941_18_gram151_run0_eq : (box19941_18_gram150_left.bind (run row19941Orientation.signs 1 0x54b1)) = box19941_18_gram151_run0 := by decide +kernel

private theorem box19941_18_gram151_run : box19941_18_gram150_left.bind (run row19941Orientation.signs 1 0x54b1) = box19941_18_gram151_run0 :=
  box19941_18_gram151_run0_eq

private def box19941_18_gram151_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram151_run0 0 0 3 11 (-161302494906259) false).map Grid.toRows)
private def box19941_18_gram151_left : Option (Grid 12) := box19941_18_gram151_leftRows.map Grid.ofRows
private theorem box19941_18_gram151_left_eq : splitChild? row19941Orientation.signs box19941_18_gram151_run0 0 0 3 11 (-161302494906259) false = box19941_18_gram151_left := by decide +kernel

private def box19941_18_gram151_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram151_run0 0 0 3 11 (-161302494906259) true).map Grid.toRows)
private def box19941_18_gram151_right : Option (Grid 12) := box19941_18_gram151_rightRows.map Grid.ofRows
private theorem box19941_18_gram151_right_eq : splitChild? row19941Orientation.signs box19941_18_gram151_run0 0 0 3 11 (-161302494906259) true = box19941_18_gram151_right := by decide +kernel

private def box19941_18_gram152_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram151_left.bind (run row19941Orientation.signs 13 0x3120215353626532632032102153536263756571754174bab731))).map Grid.toRows)
private def box19941_18_gram152_run0 : Option (Grid 12) := box19941_18_gram152_run0Rows.map Grid.ofRows
private theorem box19941_18_gram152_run0_eq : (box19941_18_gram151_left.bind (run row19941Orientation.signs 13 0x3120215353626532632032102153536263756571754174bab731)) = box19941_18_gram152_run0 := by decide +kernel

private theorem box19941_18_gram152_run : box19941_18_gram151_left.bind (run row19941Orientation.signs 13 0x3120215353626532632032102153536263756571754174bab731) = box19941_18_gram152_run0 :=
  box19941_18_gram152_run0_eq

def box19941_18_gram152 : Tree 12 := .close 13 0x3120215353626532632032102153536263756571754174bab731
private theorem box19941_18_gram152_checked : box19941_18_gram152.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram151_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram152_run (by decide +kernel)

private theorem box19941_18_gram153_run : box19941_18_gram151_right.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram151_right :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram151_right

private def box19941_18_gram153_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram151_right 0 0 4 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram153_left : Option (Grid 12) := box19941_18_gram153_leftRows.map Grid.ofRows
private theorem box19941_18_gram153_left_eq : splitChild? row19941Orientation.signs box19941_18_gram151_right 0 0 4 11 (161302494906259) false = box19941_18_gram153_left := by decide +kernel

private def box19941_18_gram153_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram151_right 0 0 4 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram153_right : Option (Grid 12) := box19941_18_gram153_rightRows.map Grid.ofRows
private theorem box19941_18_gram153_right_eq : splitChild? row19941Orientation.signs box19941_18_gram151_right 0 0 4 11 (161302494906259) true = box19941_18_gram153_right := by decide +kernel

private theorem box19941_18_gram154_run : box19941_18_gram153_left.bind (run row19941Orientation.signs 0 0x0) = box19941_18_gram153_left :=
  run_from_zero row19941Orientation.signs 0 box19941_18_gram153_left

private def box19941_18_gram154_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram153_left 0 0 1 11 (46314921535971) false).map Grid.toRows)
private def box19941_18_gram154_left : Option (Grid 12) := box19941_18_gram154_leftRows.map Grid.ofRows
private theorem box19941_18_gram154_left_eq : splitChild? row19941Orientation.signs box19941_18_gram153_left 0 0 1 11 (46314921535971) false = box19941_18_gram154_left := by decide +kernel

private def box19941_18_gram154_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram153_left 0 0 1 11 (46314921535971) true).map Grid.toRows)
private def box19941_18_gram154_right : Option (Grid 12) := box19941_18_gram154_rightRows.map Grid.ofRows
private theorem box19941_18_gram154_right_eq : splitChild? row19941Orientation.signs box19941_18_gram153_left 0 0 1 11 (46314921535971) true = box19941_18_gram154_right := by decide +kernel

private def box19941_18_gram155_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram154_left.bind (run row19941Orientation.signs 32 0x5362653253717541324043b774b542b5b47571b4b7a4547154b774b5b47575b471b3b7a165717451b47575b4a1b4b47575b475ba74b57532a5b172b1b7a174baa1b454b1b251b731))).map Grid.toRows)
private def box19941_18_gram155_run0 : Option (Grid 12) := box19941_18_gram155_run0Rows.map Grid.ofRows
private theorem box19941_18_gram155_run0_eq : (box19941_18_gram154_left.bind (run row19941Orientation.signs 32 0x5362653253717541324043b774b542b5b47571b4b7a4547154b774b5b47575b471b3b7a165717451b47575b4a1b4b47575b475ba74b57532a5b172b1b7a174baa1b454b1b251b731)) = box19941_18_gram155_run0 := by decide +kernel

private def box19941_18_gram155_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram155_run0.bind (run row19941Orientation.signs 4 0x5362653253717541))).map Grid.toRows)
private def box19941_18_gram155_run32 : Option (Grid 12) := box19941_18_gram155_run32Rows.map Grid.ofRows
private theorem box19941_18_gram155_run32_eq : (box19941_18_gram155_run0.bind (run row19941Orientation.signs 4 0x5362653253717541)) = box19941_18_gram155_run32 := by decide +kernel

private theorem box19941_18_gram155_run : box19941_18_gram154_left.bind (run row19941Orientation.signs 36 0x5362653253717541324043b774b542b5b47571b4b7a4547154b774b5b47575b471b3b7a165717451b47575b4a1b4b47575b475ba74b57532a5b172b1b7a174baa1b454b1b251b731) = box19941_18_gram155_run32 :=
  run_from_eq row19941Orientation.signs 32 4 0x5362653253717541324043b774b542b5b47571b4b7a4547154b774b5b47575b471b3b7a165717451b47575b4a1b4b47575b475ba74b57532a5b172b1b7a174baa1b454b1b251b731 box19941_18_gram155_run0_eq (box19941_18_gram155_run32_eq)

def box19941_18_gram155 : Tree 12 := .close 36 0x5362653253717541324043b774b542b5b47571b4b7a4547154b774b5b47575b471b3b7a165717451b47575b4a1b4b47575b475ba74b57532a5b172b1b7a174baa1b454b1b251b731
private theorem box19941_18_gram155_checked : box19941_18_gram155.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram154_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram155_run (by decide +kernel)

private def box19941_18_gram156_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram154_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731))).map Grid.toRows)
private def box19941_18_gram156_run0 : Option (Grid 12) := box19941_18_gram156_run0Rows.map Grid.ofRows
private theorem box19941_18_gram156_run0_eq : (box19941_18_gram154_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731)) = box19941_18_gram156_run0 := by decide +kernel

private theorem box19941_18_gram156_run : box19941_18_gram154_right.bind (run row19941Orientation.signs 8 0x74b1b7a1b471b74174ba71baa1b4b731) = box19941_18_gram156_run0 :=
  box19941_18_gram156_run0_eq

def box19941_18_gram156 : Tree 12 := .close 8 0x74b1b7a1b471b74174ba71baa1b4b731
private theorem box19941_18_gram156_checked : box19941_18_gram156.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram154_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram156_run (by decide +kernel)

def box19941_18_gram154 : Tree 12 := .split 0 0x0 1 11 (46314921535971) box19941_18_gram155 box19941_18_gram156
private theorem box19941_18_gram154_checked : box19941_18_gram154.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram153_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram154_run box19941_18_gram154_left_eq box19941_18_gram154_right_eq box19941_18_gram155_checked box19941_18_gram156_checked

private def box19941_18_gram157_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram153_right.bind (run row19941Orientation.signs 8 0x74ba84b9b941b731a1b491b4b1a454b1))).map Grid.toRows)
private def box19941_18_gram157_run0 : Option (Grid 12) := box19941_18_gram157_run0Rows.map Grid.ofRows
private theorem box19941_18_gram157_run0_eq : (box19941_18_gram153_right.bind (run row19941Orientation.signs 8 0x74ba84b9b941b731a1b491b4b1a454b1)) = box19941_18_gram157_run0 := by decide +kernel

private theorem box19941_18_gram157_run : box19941_18_gram153_right.bind (run row19941Orientation.signs 8 0x74ba84b9b941b731a1b491b4b1a454b1) = box19941_18_gram157_run0 :=
  box19941_18_gram157_run0_eq

private def box19941_18_gram157_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram157_run0 0 0 3 11 (-138304980232202) false).map Grid.toRows)
private def box19941_18_gram157_left : Option (Grid 12) := box19941_18_gram157_leftRows.map Grid.ofRows
private theorem box19941_18_gram157_left_eq : splitChild? row19941Orientation.signs box19941_18_gram157_run0 0 0 3 11 (-138304980232202) false = box19941_18_gram157_left := by decide +kernel

private def box19941_18_gram157_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram157_run0 0 0 3 11 (-138304980232202) true).map Grid.toRows)
private def box19941_18_gram157_right : Option (Grid 12) := box19941_18_gram157_rightRows.map Grid.ofRows
private theorem box19941_18_gram157_right_eq : splitChild? row19941Orientation.signs box19941_18_gram157_run0 0 0 3 11 (-138304980232202) true = box19941_18_gram157_right := by decide +kernel

private def box19941_18_gram158_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram157_left.bind (run row19941Orientation.signs 15 0x8174817381434372427172517541874074ba71ba43b993b887b34253b731))).map Grid.toRows)
private def box19941_18_gram158_run0 : Option (Grid 12) := box19941_18_gram158_run0Rows.map Grid.ofRows
private theorem box19941_18_gram158_run0_eq : (box19941_18_gram157_left.bind (run row19941Orientation.signs 15 0x8174817381434372427172517541874074ba71ba43b993b887b34253b731)) = box19941_18_gram158_run0 := by decide +kernel

private theorem box19941_18_gram158_run : box19941_18_gram157_left.bind (run row19941Orientation.signs 15 0x8174817381434372427172517541874074ba71ba43b993b887b34253b731) = box19941_18_gram158_run0 :=
  box19941_18_gram158_run0_eq

def box19941_18_gram158 : Tree 12 := .close 15 0x8174817381434372427172517541874074ba71ba43b993b887b34253b731
private theorem box19941_18_gram158_checked : box19941_18_gram158.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram157_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram158_run (by decide +kernel)

private def box19941_18_gram159_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram157_right.bind (run row19941Orientation.signs 2 0x708487b3))).map Grid.toRows)
private def box19941_18_gram159_run0 : Option (Grid 12) := box19941_18_gram159_run0Rows.map Grid.ofRows
private theorem box19941_18_gram159_run0_eq : (box19941_18_gram157_right.bind (run row19941Orientation.signs 2 0x708487b3)) = box19941_18_gram159_run0 := by decide +kernel

private theorem box19941_18_gram159_run : box19941_18_gram157_right.bind (run row19941Orientation.signs 2 0x708487b3) = box19941_18_gram159_run0 :=
  box19941_18_gram159_run0_eq

private def box19941_18_gram159_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram159_run0 0 0 4 11 (184300009580316) false).map Grid.toRows)
private def box19941_18_gram159_left : Option (Grid 12) := box19941_18_gram159_leftRows.map Grid.ofRows
private theorem box19941_18_gram159_left_eq : splitChild? row19941Orientation.signs box19941_18_gram159_run0 0 0 4 11 (184300009580316) false = box19941_18_gram159_left := by decide +kernel

private def box19941_18_gram159_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram159_run0 0 0 4 11 (184300009580316) true).map Grid.toRows)
private def box19941_18_gram159_right : Option (Grid 12) := box19941_18_gram159_rightRows.map Grid.ofRows
private theorem box19941_18_gram159_right_eq : splitChild? row19941Orientation.signs box19941_18_gram159_run0 0 0 4 11 (184300009580316) true = box19941_18_gram159_right := by decide +kernel

private def box19941_18_gram160_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram159_left.bind (run row19941Orientation.signs 6 0xb783b7a1874074baa1b4b7a4))).map Grid.toRows)
private def box19941_18_gram160_run0 : Option (Grid 12) := box19941_18_gram160_run0Rows.map Grid.ofRows
private theorem box19941_18_gram160_run0_eq : (box19941_18_gram159_left.bind (run row19941Orientation.signs 6 0xb783b7a1874074baa1b4b7a4)) = box19941_18_gram160_run0 := by decide +kernel

private theorem box19941_18_gram160_run : box19941_18_gram159_left.bind (run row19941Orientation.signs 6 0xb783b7a1874074baa1b4b7a4) = box19941_18_gram160_run0 :=
  box19941_18_gram160_run0_eq

def box19941_18_gram160 : Tree 12 := .close 6 0xb783b7a1874074baa1b4b7a4
private theorem box19941_18_gram160_checked : box19941_18_gram160.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram159_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram160_run (by decide +kernel)

private def box19941_18_gram161_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram159_right.bind (run row19941Orientation.signs 1 0xb084))).map Grid.toRows)
private def box19941_18_gram161_run0 : Option (Grid 12) := box19941_18_gram161_run0Rows.map Grid.ofRows
private theorem box19941_18_gram161_run0_eq : (box19941_18_gram159_right.bind (run row19941Orientation.signs 1 0xb084)) = box19941_18_gram161_run0 := by decide +kernel

private theorem box19941_18_gram161_run : box19941_18_gram159_right.bind (run row19941Orientation.signs 1 0xb084) = box19941_18_gram161_run0 :=
  box19941_18_gram161_run0_eq

def box19941_18_gram161 : Tree 12 := .close 1 0xb084
private theorem box19941_18_gram161_checked : box19941_18_gram161.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram159_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram161_run (by decide +kernel)

def box19941_18_gram159 : Tree 12 := .split 2 0x708487b3 4 11 (184300009580316) box19941_18_gram160 box19941_18_gram161
private theorem box19941_18_gram159_checked : box19941_18_gram159.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram157_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram159_run box19941_18_gram159_left_eq box19941_18_gram159_right_eq box19941_18_gram160_checked box19941_18_gram161_checked

def box19941_18_gram157 : Tree 12 := .split 8 0x74ba84b9b941b731a1b491b4b1a454b1 3 11 (-138304980232202) box19941_18_gram158 box19941_18_gram159
private theorem box19941_18_gram157_checked : box19941_18_gram157.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram153_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram157_run box19941_18_gram157_left_eq box19941_18_gram157_right_eq box19941_18_gram158_checked box19941_18_gram159_checked

def box19941_18_gram153 : Tree 12 := .split 0 0x0 4 11 (161302494906259) box19941_18_gram154 box19941_18_gram157
private theorem box19941_18_gram153_checked : box19941_18_gram153.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram151_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram153_run box19941_18_gram153_left_eq box19941_18_gram153_right_eq box19941_18_gram154_checked box19941_18_gram157_checked

def box19941_18_gram151 : Tree 12 := .split 1 0x54b1 3 11 (-161302494906259) box19941_18_gram152 box19941_18_gram153
private theorem box19941_18_gram151_checked : box19941_18_gram151.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram150_left = true :=
  Tree.checkToFrom_split_eq box19941_18_gram151_run box19941_18_gram151_left_eq box19941_18_gram151_right_eq box19941_18_gram152_checked box19941_18_gram153_checked

private def box19941_18_gram162_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram150_right.bind (run row19941Orientation.signs 2 0x74bab731))).map Grid.toRows)
private def box19941_18_gram162_run0 : Option (Grid 12) := box19941_18_gram162_run0Rows.map Grid.ofRows
private theorem box19941_18_gram162_run0_eq : (box19941_18_gram150_right.bind (run row19941Orientation.signs 2 0x74bab731)) = box19941_18_gram162_run0 := by decide +kernel

private theorem box19941_18_gram162_run : box19941_18_gram150_right.bind (run row19941Orientation.signs 2 0x74bab731) = box19941_18_gram162_run0 :=
  box19941_18_gram162_run0_eq

private def box19941_18_gram162_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram162_run0 0 0 4 11 (161302494906259) false).map Grid.toRows)
private def box19941_18_gram162_left : Option (Grid 12) := box19941_18_gram162_leftRows.map Grid.ofRows
private theorem box19941_18_gram162_left_eq : splitChild? row19941Orientation.signs box19941_18_gram162_run0 0 0 4 11 (161302494906259) false = box19941_18_gram162_left := by decide +kernel

private def box19941_18_gram162_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19941Orientation.signs box19941_18_gram162_run0 0 0 4 11 (161302494906259) true).map Grid.toRows)
private def box19941_18_gram162_right : Option (Grid 12) := box19941_18_gram162_rightRows.map Grid.ofRows
private theorem box19941_18_gram162_right_eq : splitChild? row19941Orientation.signs box19941_18_gram162_run0 0 0 4 11 (161302494906259) true = box19941_18_gram162_right := by decide +kernel

private def box19941_18_gram163_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram162_left.bind (run row19941Orientation.signs 32 0x972197402130321074bab4a72196b7a491749074906260818671927197617261b7418741904174ba71ba84b981b961b9b6a7b4a76194b974a674b174a1749174b74174ba71ba64a797b4a1b4b7a4b174a174b74174bab741))).map Grid.toRows)
private def box19941_18_gram163_run0 : Option (Grid 12) := box19941_18_gram163_run0Rows.map Grid.ofRows
private theorem box19941_18_gram163_run0_eq : (box19941_18_gram162_left.bind (run row19941Orientation.signs 32 0x972197402130321074bab4a72196b7a491749074906260818671927197617261b7418741904174ba71ba84b981b961b9b6a7b4a76194b974a674b174a1749174b74174ba71ba64a797b4a1b4b7a4b174a174b74174bab741)) = box19941_18_gram163_run0 := by decide +kernel

private def box19941_18_gram163_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram163_run0.bind (run row19941Orientation.signs 12 0x972197402130321074bab4a72196b7a49174907490626081))).map Grid.toRows)
private def box19941_18_gram163_run32 : Option (Grid 12) := box19941_18_gram163_run32Rows.map Grid.ofRows
private theorem box19941_18_gram163_run32_eq : (box19941_18_gram163_run0.bind (run row19941Orientation.signs 12 0x972197402130321074bab4a72196b7a49174907490626081)) = box19941_18_gram163_run32 := by decide +kernel

private theorem box19941_18_gram163_run : box19941_18_gram162_left.bind (run row19941Orientation.signs 44 0x972197402130321074bab4a72196b7a491749074906260818671927197617261b7418741904174ba71ba84b981b961b9b6a7b4a76194b974a674b174a1749174b74174ba71ba64a797b4a1b4b7a4b174a174b74174bab741) = box19941_18_gram163_run32 :=
  run_from_eq row19941Orientation.signs 32 12 0x972197402130321074bab4a72196b7a491749074906260818671927197617261b7418741904174ba71ba84b981b961b9b6a7b4a76194b974a674b174a1749174b74174ba71ba64a797b4a1b4b7a4b174a174b74174bab741 box19941_18_gram163_run0_eq (box19941_18_gram163_run32_eq)

def box19941_18_gram163 : Tree 12 := .close 44 0x972197402130321074bab4a72196b7a491749074906260818671927197617261b7418741904174ba71ba84b981b961b9b6a7b4a76194b974a674b174a1749174b74174ba71ba64a797b4a1b4b7a4b174a174b74174bab741
private theorem box19941_18_gram163_checked : box19941_18_gram163.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram162_left = true :=
  Tree.checkToFrom_close_eq box19941_18_gram163_run (by decide +kernel)

private def box19941_18_gram164_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19941_18_gram162_right.bind (run row19941Orientation.signs 8 0x974174ba71ba74b997b4a1b491b4b7a4))).map Grid.toRows)
private def box19941_18_gram164_run0 : Option (Grid 12) := box19941_18_gram164_run0Rows.map Grid.ofRows
private theorem box19941_18_gram164_run0_eq : (box19941_18_gram162_right.bind (run row19941Orientation.signs 8 0x974174ba71ba74b997b4a1b491b4b7a4)) = box19941_18_gram164_run0 := by decide +kernel

private theorem box19941_18_gram164_run : box19941_18_gram162_right.bind (run row19941Orientation.signs 8 0x974174ba71ba74b997b4a1b491b4b7a4) = box19941_18_gram164_run0 :=
  box19941_18_gram164_run0_eq

def box19941_18_gram164 : Tree 12 := .close 8 0x974174ba71ba74b997b4a1b491b4b7a4
private theorem box19941_18_gram164_checked : box19941_18_gram164.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram162_right = true :=
  Tree.checkToFrom_close_eq box19941_18_gram164_run (by decide +kernel)

def box19941_18_gram162 : Tree 12 := .split 2 0x74bab731 4 11 (161302494906259) box19941_18_gram163 box19941_18_gram164
private theorem box19941_18_gram162_checked : box19941_18_gram162.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram150_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram162_run box19941_18_gram162_left_eq box19941_18_gram162_right_eq box19941_18_gram163_checked box19941_18_gram164_checked

def box19941_18_gram150 : Tree 12 := .split 0 0x0 1 11 (69312436210029) box19941_18_gram151 box19941_18_gram162
theorem box19941_18_gram150_checked : box19941_18_gram150.checkToFrom row19941Orientation.signs (fun _ => false) box19941_18_gram2_right = true :=
  Tree.checkToFrom_split_eq box19941_18_gram150_run box19941_18_gram150_left_eq box19941_18_gram150_right_eq box19941_18_gram151_checked box19941_18_gram162_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
