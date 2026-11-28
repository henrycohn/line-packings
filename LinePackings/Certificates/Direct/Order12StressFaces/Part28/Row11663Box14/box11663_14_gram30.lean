module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part28.Row11663Box14.Bounds

/-! # Gram checks for row 11663 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box11663_14_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram29_left.bind (run row11663Orientation.signs 1 0xb286))).map Grid.toRows)
private def box11663_14_gram30_run0 : Option (Grid 12) := box11663_14_gram30_run0Rows.map Grid.ofRows
private theorem box11663_14_gram30_run0_eq : (box11663_14_gram29_left.bind (run row11663Orientation.signs 1 0xb286)) = box11663_14_gram30_run0 := by decide +kernel

private theorem box11663_14_gram30_run : box11663_14_gram29_left.bind (run row11663Orientation.signs 1 0xb286) = box11663_14_gram30_run0 :=
  box11663_14_gram30_run0_eq

private def box11663_14_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram30_run0 0 0 0 11 (141226945713246) false).map Grid.toRows)
private def box11663_14_gram30_left : Option (Grid 12) := box11663_14_gram30_leftRows.map Grid.ofRows
private theorem box11663_14_gram30_left_eq : splitChild? row11663Orientation.signs box11663_14_gram30_run0 0 0 0 11 (141226945713246) false = box11663_14_gram30_left := by decide +kernel

private def box11663_14_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram30_run0 0 0 0 11 (141226945713246) true).map Grid.toRows)
private def box11663_14_gram30_right : Option (Grid 12) := box11663_14_gram30_rightRows.map Grid.ofRows
private theorem box11663_14_gram30_right_eq : splitChild? row11663Orientation.signs box11663_14_gram30_run0 0 0 0 11 (141226945713246) true = box11663_14_gram30_right := by decide +kernel

private theorem box11663_14_gram31_run : box11663_14_gram30_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram30_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram30_left

private def box11663_14_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram30_left 0 0 3 11 (73916127129659) false).map Grid.toRows)
private def box11663_14_gram31_left : Option (Grid 12) := box11663_14_gram31_leftRows.map Grid.ofRows
private theorem box11663_14_gram31_left_eq : splitChild? row11663Orientation.signs box11663_14_gram30_left 0 0 3 11 (73916127129659) false = box11663_14_gram31_left := by decide +kernel

private def box11663_14_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram30_left 0 0 3 11 (73916127129659) true).map Grid.toRows)
private def box11663_14_gram31_right : Option (Grid 12) := box11663_14_gram31_rightRows.map Grid.ofRows
private theorem box11663_14_gram31_right_eq : splitChild? row11663Orientation.signs box11663_14_gram30_left 0 0 3 11 (73916127129659) true = box11663_14_gram31_right := by decide +kernel

private theorem box11663_14_gram32_run : box11663_14_gram31_left.bind (run row11663Orientation.signs 0 0x0) = box11663_14_gram31_left :=
  run_from_zero row11663Orientation.signs 0 box11663_14_gram31_left

private def box11663_14_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram31_left 0 0 8 11 (-158531125408842) false).map Grid.toRows)
private def box11663_14_gram32_left : Option (Grid 12) := box11663_14_gram32_leftRows.map Grid.ofRows
private theorem box11663_14_gram32_left_eq : splitChild? row11663Orientation.signs box11663_14_gram31_left 0 0 8 11 (-158531125408842) false = box11663_14_gram32_left := by decide +kernel

private def box11663_14_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram31_left 0 0 8 11 (-158531125408842) true).map Grid.toRows)
private def box11663_14_gram32_right : Option (Grid 12) := box11663_14_gram32_rightRows.map Grid.ofRows
private theorem box11663_14_gram32_right_eq : splitChild? row11663Orientation.signs box11663_14_gram31_left 0 0 8 11 (-158531125408842) true = box11663_14_gram32_right := by decide +kernel

private def box11663_14_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram32_left.bind (run row11663Orientation.signs 5 0xb3a7b387a38787b3ba83))).map Grid.toRows)
private def box11663_14_gram33_run0 : Option (Grid 12) := box11663_14_gram33_run0Rows.map Grid.ofRows
private theorem box11663_14_gram33_run0_eq : (box11663_14_gram32_left.bind (run row11663Orientation.signs 5 0xb3a7b387a38787b3ba83)) = box11663_14_gram33_run0 := by decide +kernel

private theorem box11663_14_gram33_run : box11663_14_gram32_left.bind (run row11663Orientation.signs 5 0xb3a7b387a38787b3ba83) = box11663_14_gram33_run0 :=
  box11663_14_gram33_run0_eq

def box11663_14_gram33 : Tree 12 := .close 5 0xb3a7b387a38787b3ba83
private theorem box11663_14_gram33_checked : box11663_14_gram33.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram32_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram33_run (by decide +kernel)

private def box11663_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8))).map Grid.toRows)
private def box11663_14_gram34_run0 : Option (Grid 12) := box11663_14_gram34_run0Rows.map Grid.ofRows
private theorem box11663_14_gram34_run0_eq : (box11663_14_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8)) = box11663_14_gram34_run0 := by decide +kernel

private theorem box11663_14_gram34_run : box11663_14_gram32_right.bind (run row11663Orientation.signs 2 0x84b996b8) = box11663_14_gram34_run0 :=
  box11663_14_gram34_run0_eq

private def box11663_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram34_run0 0 0 0 11 (107175707698616) false).map Grid.toRows)
private def box11663_14_gram34_left : Option (Grid 12) := box11663_14_gram34_leftRows.map Grid.ofRows
private theorem box11663_14_gram34_left_eq : splitChild? row11663Orientation.signs box11663_14_gram34_run0 0 0 0 11 (107175707698616) false = box11663_14_gram34_left := by decide +kernel

private def box11663_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram34_run0 0 0 0 11 (107175707698616) true).map Grid.toRows)
private def box11663_14_gram34_right : Option (Grid 12) := box11663_14_gram34_rightRows.map Grid.ofRows
private theorem box11663_14_gram34_right_eq : splitChild? row11663Orientation.signs box11663_14_gram34_run0 0 0 0 11 (107175707698616) true = box11663_14_gram34_right := by decide +kernel

private def box11663_14_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram34_left.bind (run row11663Orientation.signs 22 0x80b6603232b0b26332b0b26332b0b26332b0b26332b0b26332b090b6b263603232b060b881b3b26332b0b130))).map Grid.toRows)
private def box11663_14_gram35_run0 : Option (Grid 12) := box11663_14_gram35_run0Rows.map Grid.ofRows
private theorem box11663_14_gram35_run0_eq : (box11663_14_gram34_left.bind (run row11663Orientation.signs 22 0x80b6603232b0b26332b0b26332b0b26332b0b26332b0b26332b090b6b263603232b060b881b3b26332b0b130)) = box11663_14_gram35_run0 := by decide +kernel

private theorem box11663_14_gram35_run : box11663_14_gram34_left.bind (run row11663Orientation.signs 22 0x80b6603232b0b26332b0b26332b0b26332b0b26332b0b26332b090b6b263603232b060b881b3b26332b0b130) = box11663_14_gram35_run0 :=
  box11663_14_gram35_run0_eq

private def box11663_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram35_run0 0 0 3 11 (51347244694184) false).map Grid.toRows)
private def box11663_14_gram35_left : Option (Grid 12) := box11663_14_gram35_leftRows.map Grid.ofRows
private theorem box11663_14_gram35_left_eq : splitChild? row11663Orientation.signs box11663_14_gram35_run0 0 0 3 11 (51347244694184) false = box11663_14_gram35_left := by decide +kernel

private def box11663_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram35_run0 0 0 3 11 (51347244694184) true).map Grid.toRows)
private def box11663_14_gram35_right : Option (Grid 12) := box11663_14_gram35_rightRows.map Grid.ofRows
private theorem box11663_14_gram35_right_eq : splitChild? row11663Orientation.signs box11663_14_gram35_run0 0 0 3 11 (51347244694184) true = box11663_14_gram35_right := by decide +kernel

private def box11663_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram35_left.bind (run row11663Orientation.signs 22 0x90b880b62183b263603232b0b2639041403132b0b26332b0a38792b682b687b361b3b2634381b230b1308130))).map Grid.toRows)
private def box11663_14_gram36_run0 : Option (Grid 12) := box11663_14_gram36_run0Rows.map Grid.ofRows
private theorem box11663_14_gram36_run0_eq : (box11663_14_gram35_left.bind (run row11663Orientation.signs 22 0x90b880b62183b263603232b0b2639041403132b0b26332b0a38792b682b687b361b3b2634381b230b1308130)) = box11663_14_gram36_run0 := by decide +kernel

private theorem box11663_14_gram36_run : box11663_14_gram35_left.bind (run row11663Orientation.signs 22 0x90b880b62183b263603232b0b2639041403132b0b26332b0a38792b682b687b361b3b2634381b230b1308130) = box11663_14_gram36_run0 :=
  box11663_14_gram36_run0_eq

private def box11663_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram36_run0 0 0 8 11 (-136905664883820) false).map Grid.toRows)
private def box11663_14_gram36_left : Option (Grid 12) := box11663_14_gram36_leftRows.map Grid.ofRows
private theorem box11663_14_gram36_left_eq : splitChild? row11663Orientation.signs box11663_14_gram36_run0 0 0 8 11 (-136905664883820) false = box11663_14_gram36_left := by decide +kernel

private def box11663_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram36_run0 0 0 8 11 (-136905664883820) true).map Grid.toRows)
private def box11663_14_gram36_right : Option (Grid 12) := box11663_14_gram36_rightRows.map Grid.ofRows
private theorem box11663_14_gram36_right_eq : splitChild? row11663Orientation.signs box11663_14_gram36_run0 0 0 8 11 (-136905664883820) true = box11663_14_gram36_right := by decide +kernel

private def box11663_14_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram36_left.bind (run row11663Orientation.signs 23 0x906292319031932193ba92ba91ba96b8a3b893b892b860b8b198a18782b687b3a2b3ba83a1839183938081302130))).map Grid.toRows)
private def box11663_14_gram37_run0 : Option (Grid 12) := box11663_14_gram37_run0Rows.map Grid.ofRows
private theorem box11663_14_gram37_run0_eq : (box11663_14_gram36_left.bind (run row11663Orientation.signs 23 0x906292319031932193ba92ba91ba96b8a3b893b892b860b8b198a18782b687b3a2b3ba83a1839183938081302130)) = box11663_14_gram37_run0 := by decide +kernel

private theorem box11663_14_gram37_run : box11663_14_gram36_left.bind (run row11663Orientation.signs 23 0x906292319031932193ba92ba91ba96b8a3b893b892b860b8b198a18782b687b3a2b3ba83a1839183938081302130) = box11663_14_gram37_run0 :=
  box11663_14_gram37_run0_eq

def box11663_14_gram37 : Tree 12 := .close 23 0x906292319031932193ba92ba91ba96b8a3b893b892b860b8b198a18782b687b3a2b3ba83a1839183938081302130
private theorem box11663_14_gram37_checked : box11663_14_gram37.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram36_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram37_run (by decide +kernel)

private def box11663_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram36_right.bind (run row11663Orientation.signs 12 0x61b991b8b19861989183938096b890b8613232b081302130))).map Grid.toRows)
private def box11663_14_gram38_run0 : Option (Grid 12) := box11663_14_gram38_run0Rows.map Grid.ofRows
private theorem box11663_14_gram38_run0_eq : (box11663_14_gram36_right.bind (run row11663Orientation.signs 12 0x61b991b8b19861989183938096b890b8613232b081302130)) = box11663_14_gram38_run0 := by decide +kernel

private theorem box11663_14_gram38_run : box11663_14_gram36_right.bind (run row11663Orientation.signs 12 0x61b991b8b19861989183938096b890b8613232b081302130) = box11663_14_gram38_run0 :=
  box11663_14_gram38_run0_eq

def box11663_14_gram38 : Tree 12 := .close 12 0x61b991b8b19861989183938096b890b8613232b081302130
private theorem box11663_14_gram38_checked : box11663_14_gram38.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram38_run (by decide +kernel)

def box11663_14_gram36 : Tree 12 := .split 22 0x90b880b62183b263603232b0b2639041403132b0b26332b0a38792b682b687b361b3b2634381b230b1308130 8 11 (-136905664883820) box11663_14_gram37 box11663_14_gram38
private theorem box11663_14_gram36_checked : box11663_14_gram36.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram36_run box11663_14_gram36_left_eq box11663_14_gram36_right_eq box11663_14_gram37_checked box11663_14_gram38_checked

private def box11663_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram35_right.bind (run row11663Orientation.signs 32 0x81b991b8b498b1984381843191ba84b981b9b198a183b4a091ba81b9b19881b9b198403191ba81b9b198a18381b9438191ba84b9b4a091a09184a18390414031813084b990b880b691846032438132b0b4a084b9b263403132b0b4a0a0b3ba83a073b2634381403132b0a3b881b370b3b263438132b0b1308130))).map Grid.toRows)
private def box11663_14_gram39_run0 : Option (Grid 12) := box11663_14_gram39_run0Rows.map Grid.ofRows
private theorem box11663_14_gram39_run0_eq : (box11663_14_gram35_right.bind (run row11663Orientation.signs 32 0x81b991b8b498b1984381843191ba84b981b9b198a183b4a091ba81b9b19881b9b198403191ba81b9b198a18381b9438191ba84b9b4a091a09184a18390414031813084b990b880b691846032438132b0b4a084b9b263403132b0b4a0a0b3ba83a073b2634381403132b0a3b881b370b3b263438132b0b1308130)) = box11663_14_gram39_run0 := by decide +kernel

private def box11663_14_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram39_run0.bind (run row11663Orientation.signs 29 0x81b991b8b498b1984381843191ba84b981b9b198a183b4a091ba81b9b19881b9b198403191ba81b9b198a18381b9438191ba84b9b4a091a09184))).map Grid.toRows)
private def box11663_14_gram39_run32 : Option (Grid 12) := box11663_14_gram39_run32Rows.map Grid.ofRows
private theorem box11663_14_gram39_run32_eq : (box11663_14_gram39_run0.bind (run row11663Orientation.signs 29 0x81b991b8b498b1984381843191ba84b981b9b198a183b4a091ba81b9b19881b9b198403191ba81b9b198a18381b9438191ba84b9b4a091a09184)) = box11663_14_gram39_run32 := by decide +kernel

private theorem box11663_14_gram39_run : box11663_14_gram35_right.bind (run row11663Orientation.signs 61 0x81b991b8b498b1984381843191ba84b981b9b198a183b4a091ba81b9b19881b9b198403191ba81b9b198a18381b9438191ba84b9b4a091a09184a18390414031813084b990b880b691846032438132b0b4a084b9b263403132b0b4a0a0b3ba83a073b2634381403132b0a3b881b370b3b263438132b0b1308130) = box11663_14_gram39_run32 :=
  run_from_eq row11663Orientation.signs 32 29 0x81b991b8b498b1984381843191ba84b981b9b198a183b4a091ba81b9b19881b9b198403191ba81b9b198a18381b9438191ba84b9b4a091a09184a18390414031813084b990b880b691846032438132b0b4a084b9b263403132b0b4a0a0b3ba83a073b2634381403132b0a3b881b370b3b263438132b0b1308130 box11663_14_gram39_run0_eq (box11663_14_gram39_run32_eq)

private def box11663_14_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram39_run32 0 0 8 11 (-136905664883820) false).map Grid.toRows)
private def box11663_14_gram39_left : Option (Grid 12) := box11663_14_gram39_leftRows.map Grid.ofRows
private theorem box11663_14_gram39_left_eq : splitChild? row11663Orientation.signs box11663_14_gram39_run32 0 0 8 11 (-136905664883820) false = box11663_14_gram39_left := by decide +kernel

private def box11663_14_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram39_run32 0 0 8 11 (-136905664883820) true).map Grid.toRows)
private def box11663_14_gram39_right : Option (Grid 12) := box11663_14_gram39_rightRows.map Grid.ofRows
private theorem box11663_14_gram39_right_eq : splitChild? row11663Orientation.signs box11663_14_gram39_run32 0 0 8 11 (-136905664883820) true = box11663_14_gram39_right := by decide +kernel

private def box11663_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram39_left.bind (run row11663Orientation.signs 7 0xb09880b69084b08390a140818431))).map Grid.toRows)
private def box11663_14_gram40_run0 : Option (Grid 12) := box11663_14_gram40_run0Rows.map Grid.ofRows
private theorem box11663_14_gram40_run0_eq : (box11663_14_gram39_left.bind (run row11663Orientation.signs 7 0xb09880b69084b08390a140818431)) = box11663_14_gram40_run0 := by decide +kernel

private theorem box11663_14_gram40_run : box11663_14_gram39_left.bind (run row11663Orientation.signs 7 0xb09880b69084b08390a140818431) = box11663_14_gram40_run0 :=
  box11663_14_gram40_run0_eq

def box11663_14_gram40 : Tree 12 := .close 7 0xb09880b69084b08390a140818431
private theorem box11663_14_gram40_checked : box11663_14_gram40.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram39_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram40_run (by decide +kernel)

private def box11663_14_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram39_right.bind (run row11663Orientation.signs 10 0xb098b8949084408390a1b4814381843180314031))).map Grid.toRows)
private def box11663_14_gram41_run0 : Option (Grid 12) := box11663_14_gram41_run0Rows.map Grid.ofRows
private theorem box11663_14_gram41_run0_eq : (box11663_14_gram39_right.bind (run row11663Orientation.signs 10 0xb098b8949084408390a1b4814381843180314031)) = box11663_14_gram41_run0 := by decide +kernel

private theorem box11663_14_gram41_run : box11663_14_gram39_right.bind (run row11663Orientation.signs 10 0xb098b8949084408390a1b4814381843180314031) = box11663_14_gram41_run0 :=
  box11663_14_gram41_run0_eq

def box11663_14_gram41 : Tree 12 := .close 10 0xb098b8949084408390a1b4814381843180314031
private theorem box11663_14_gram41_checked : box11663_14_gram41.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram39_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram41_run (by decide +kernel)

def box11663_14_gram39 : Tree 12 := .split 61 0x81b991b8b498b1984381843191ba84b981b9b198a183b4a091ba81b9b19881b9b198403191ba81b9b198a18381b9438191ba84b9b4a091a09184a18390414031813084b990b880b691846032438132b0b4a084b9b263403132b0b4a0a0b3ba83a073b2634381403132b0a3b881b370b3b263438132b0b1308130 8 11 (-136905664883820) box11663_14_gram40 box11663_14_gram41
private theorem box11663_14_gram39_checked : box11663_14_gram39.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram39_run box11663_14_gram39_left_eq box11663_14_gram39_right_eq box11663_14_gram40_checked box11663_14_gram41_checked

def box11663_14_gram35 : Tree 12 := .split 22 0x80b6603232b0b26332b0b26332b0b26332b0b26332b0b26332b090b6b263603232b060b881b3b26332b0b130 3 11 (51347244694184) box11663_14_gram36 box11663_14_gram39
private theorem box11663_14_gram35_checked : box11663_14_gram35.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram35_run box11663_14_gram35_left_eq box11663_14_gram35_right_eq box11663_14_gram36_checked box11663_14_gram39_checked

private def box11663_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram34_right.bind (run row11663Orientation.signs 29 0x3182813282312130321082b62183b23021303210218321303210218332b08130213082b680b6b263603232b0b23081b360b3b26332b0b230b130))).map Grid.toRows)
private def box11663_14_gram42_run0 : Option (Grid 12) := box11663_14_gram42_run0Rows.map Grid.ofRows
private theorem box11663_14_gram42_run0_eq : (box11663_14_gram34_right.bind (run row11663Orientation.signs 29 0x3182813282312130321082b62183b23021303210218321303210218332b08130213082b680b6b263603232b0b23081b360b3b26332b0b230b130)) = box11663_14_gram42_run0 := by decide +kernel

private theorem box11663_14_gram42_run : box11663_14_gram34_right.bind (run row11663Orientation.signs 29 0x3182813282312130321082b62183b23021303210218321303210218332b08130213082b680b6b263603232b0b23081b360b3b26332b0b230b130) = box11663_14_gram42_run0 :=
  box11663_14_gram42_run0_eq

def box11663_14_gram42 : Tree 12 := .close 29 0x3182813282312130321082b62183b23021303210218321303210218332b08130213082b680b6b263603232b0b23081b360b3b26332b0b230b130
private theorem box11663_14_gram42_checked : box11663_14_gram42.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram42_run (by decide +kernel)

def box11663_14_gram34 : Tree 12 := .split 2 0x84b996b8 0 11 (107175707698616) box11663_14_gram35 box11663_14_gram42
private theorem box11663_14_gram34_checked : box11663_14_gram34.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram32_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram34_run box11663_14_gram34_left_eq box11663_14_gram34_right_eq box11663_14_gram35_checked box11663_14_gram42_checked

def box11663_14_gram32 : Tree 12 := .split 0 0x0 8 11 (-158531125408842) box11663_14_gram33 box11663_14_gram34
private theorem box11663_14_gram32_checked : box11663_14_gram32.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram31_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram32_run box11663_14_gram32_left_eq box11663_14_gram32_right_eq box11663_14_gram33_checked box11663_14_gram34_checked

private def box11663_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram31_right.bind (run row11663Orientation.signs 16 0x90baa07390a191baa183708381b387a3ba83603232b0b130a3b870b3b083b263))).map Grid.toRows)
private def box11663_14_gram43_run0 : Option (Grid 12) := box11663_14_gram43_run0Rows.map Grid.ofRows
private theorem box11663_14_gram43_run0_eq : (box11663_14_gram31_right.bind (run row11663Orientation.signs 16 0x90baa07390a191baa183708381b387a3ba83603232b0b130a3b870b3b083b263)) = box11663_14_gram43_run0 := by decide +kernel

private theorem box11663_14_gram43_run : box11663_14_gram31_right.bind (run row11663Orientation.signs 16 0x90baa07390a191baa183708381b387a3ba83603232b0b130a3b870b3b083b263) = box11663_14_gram43_run0 :=
  box11663_14_gram43_run0_eq

private def box11663_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram43_run0 0 0 8 11 (-139848718354986) false).map Grid.toRows)
private def box11663_14_gram43_left : Option (Grid 12) := box11663_14_gram43_leftRows.map Grid.ofRows
private theorem box11663_14_gram43_left_eq : splitChild? row11663Orientation.signs box11663_14_gram43_run0 0 0 8 11 (-139848718354986) false = box11663_14_gram43_left := by decide +kernel

private def box11663_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram43_run0 0 0 8 11 (-139848718354986) true).map Grid.toRows)
private def box11663_14_gram43_right : Option (Grid 12) := box11663_14_gram43_rightRows.map Grid.ofRows
private theorem box11663_14_gram43_right_eq : splitChild? row11663Orientation.signs box11663_14_gram43_run0 0 0 8 11 (-139848718354986) true = box11663_14_gram43_right := by decide +kernel

private def box11663_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram43_left.bind (run row11663Orientation.signs 1 0xb083))).map Grid.toRows)
private def box11663_14_gram44_run0 : Option (Grid 12) := box11663_14_gram44_run0Rows.map Grid.ofRows
private theorem box11663_14_gram44_run0_eq : (box11663_14_gram43_left.bind (run row11663Orientation.signs 1 0xb083)) = box11663_14_gram44_run0 := by decide +kernel

private theorem box11663_14_gram44_run : box11663_14_gram43_left.bind (run row11663Orientation.signs 1 0xb083) = box11663_14_gram44_run0 :=
  box11663_14_gram44_run0_eq

def box11663_14_gram44 : Tree 12 := .close 1 0xb083
private theorem box11663_14_gram44_checked : box11663_14_gram44.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram44_run (by decide +kernel)

private def box11663_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram43_right.bind (run row11663Orientation.signs 32 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a542934093a283a08321636132603290a14381843182314031932132b091a0a690a490a980b3809380b2608130213084b990b8b098609882b680b6a083a07392632163603290a14391403132b091a0a980b3809380b260613090b863a86198609892b680b670b3439191a0a690a9809380a6b896b893b890b860b8b3a880b690a1))).map Grid.toRows)
private def box11663_14_gram45_run0 : Option (Grid 12) := box11663_14_gram45_run0Rows.map Grid.ofRows
private theorem box11663_14_gram45_run0_eq : (box11663_14_gram43_right.bind (run row11663Orientation.signs 32 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a542934093a283a08321636132603290a14381843182314031932132b091a0a690a490a980b3809380b2608130213084b990b8b098609882b680b6a083a07392632163603290a14391403132b091a0a980b3809380b260613090b863a86198609892b680b670b3439191a0a690a9809380a6b896b893b890b860b8b3a880b690a1)) = box11663_14_gram45_run0 := by decide +kernel

private def box11663_14_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram45_run0.bind (run row11663Orientation.signs 32 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a542934093a283a08321636132603290a14381843182314031932132b091a0a690a490a980b3809380b2608130213084b990b8b098609882b680b6a083a0739263))).map Grid.toRows)
private def box11663_14_gram45_run32 : Option (Grid 12) := box11663_14_gram45_run32Rows.map Grid.ofRows
private theorem box11663_14_gram45_run32_eq : (box11663_14_gram45_run0.bind (run row11663Orientation.signs 32 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a542934093a283a08321636132603290a14381843182314031932132b091a0a690a490a980b3809380b2608130213084b990b8b098609882b680b6a083a0739263)) = box11663_14_gram45_run32 := by decide +kernel

private def box11663_14_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram45_run32.bind (run row11663Orientation.signs 20 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a5))).map Grid.toRows)
private def box11663_14_gram45_run64 : Option (Grid 12) := box11663_14_gram45_run64Rows.map Grid.ofRows
private theorem box11663_14_gram45_run64_eq : (box11663_14_gram45_run32.bind (run row11663Orientation.signs 20 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a5)) = box11663_14_gram45_run64 := by decide +kernel

private theorem box11663_14_gram45_run : box11663_14_gram43_right.bind (run row11663Orientation.signs 84 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a542934093a283a08321636132603290a14381843182314031932132b091a0a690a490a980b3809380b2608130213084b990b8b098609882b680b6a083a07392632163603290a14391403132b091a0a980b3809380b260613090b863a86198609892b680b670b3439191a0a690a9809380a6b896b893b890b860b8b3a880b690a1) = box11663_14_gram45_run64 :=
  run_from_eq row11663Orientation.signs 32 52 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a542934093a283a08321636132603290a14381843182314031932132b091a0a690a490a980b3809380b2608130213084b990b8b098609882b680b6a083a07392632163603290a14391403132b091a0a980b3809380b260613090b863a86198609892b680b670b3439191a0a690a9809380a6b896b893b890b860b8b3a880b690a1 box11663_14_gram45_run0_eq (run_from_eq row11663Orientation.signs 32 20 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a542934093a283a08321636132603290a14381843182314031932132b091a0a690a490a980b3809380b2608130213084b990b8b098609882b680b6a083a0739263 box11663_14_gram45_run32_eq (box11663_14_gram45_run64_eq))

def box11663_14_gram45 : Tree 12 := .close 84 0x42a5a254a2934293926392439321432132b0a490a9809380213090b863a8b09892b680b6b28642a542934093a283a08321636132603290a14381843182314031932132b091a0a690a490a980b3809380b2608130213084b990b8b098609882b680b6a083a07392632163603290a14391403132b091a0a980b3809380b260613090b863a86198609892b680b670b3439191a0a690a9809380a6b896b893b890b860b8b3a880b690a1
private theorem box11663_14_gram45_checked : box11663_14_gram45.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram45_run (by decide +kernel)

def box11663_14_gram43 : Tree 12 := .split 16 0x90baa07390a191baa183708381b387a3ba83603232b0b130a3b870b3b083b263 8 11 (-139848718354986) box11663_14_gram44 box11663_14_gram45
private theorem box11663_14_gram43_checked : box11663_14_gram43.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram31_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram43_run box11663_14_gram43_left_eq box11663_14_gram43_right_eq box11663_14_gram44_checked box11663_14_gram45_checked

def box11663_14_gram31 : Tree 12 := .split 0 0x0 3 11 (73916127129659) box11663_14_gram32 box11663_14_gram43
private theorem box11663_14_gram31_checked : box11663_14_gram31.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram30_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram31_run box11663_14_gram31_left_eq box11663_14_gram31_right_eq box11663_14_gram32_checked box11663_14_gram43_checked

private def box11663_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram30_right.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_14_gram46_run0 : Option (Grid 12) := box11663_14_gram46_run0Rows.map Grid.ofRows
private theorem box11663_14_gram46_run0_eq : (box11663_14_gram30_right.bind (run row11663Orientation.signs 1 0xb230)) = box11663_14_gram46_run0 := by decide +kernel

private theorem box11663_14_gram46_run : box11663_14_gram30_right.bind (run row11663Orientation.signs 1 0xb230) = box11663_14_gram46_run0 :=
  box11663_14_gram46_run0_eq

private def box11663_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram46_run0 0 0 3 11 (73916127129659) false).map Grid.toRows)
private def box11663_14_gram46_left : Option (Grid 12) := box11663_14_gram46_leftRows.map Grid.ofRows
private theorem box11663_14_gram46_left_eq : splitChild? row11663Orientation.signs box11663_14_gram46_run0 0 0 3 11 (73916127129659) false = box11663_14_gram46_left := by decide +kernel

private def box11663_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram46_run0 0 0 3 11 (73916127129659) true).map Grid.toRows)
private def box11663_14_gram46_right : Option (Grid 12) := box11663_14_gram46_rightRows.map Grid.ofRows
private theorem box11663_14_gram46_right_eq : splitChild? row11663Orientation.signs box11663_14_gram46_run0 0 0 3 11 (73916127129659) true = box11663_14_gram46_right := by decide +kernel

private def box11663_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram46_left.bind (run row11663Orientation.signs 1 0xb230))).map Grid.toRows)
private def box11663_14_gram47_run0 : Option (Grid 12) := box11663_14_gram47_run0Rows.map Grid.ofRows
private theorem box11663_14_gram47_run0_eq : (box11663_14_gram46_left.bind (run row11663Orientation.signs 1 0xb230)) = box11663_14_gram47_run0 := by decide +kernel

private theorem box11663_14_gram47_run : box11663_14_gram46_left.bind (run row11663Orientation.signs 1 0xb230) = box11663_14_gram47_run0 :=
  box11663_14_gram47_run0_eq

private def box11663_14_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram47_run0 0 0 8 11 (-158531125408842) false).map Grid.toRows)
private def box11663_14_gram47_left : Option (Grid 12) := box11663_14_gram47_leftRows.map Grid.ofRows
private theorem box11663_14_gram47_left_eq : splitChild? row11663Orientation.signs box11663_14_gram47_run0 0 0 8 11 (-158531125408842) false = box11663_14_gram47_left := by decide +kernel

private def box11663_14_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram47_run0 0 0 8 11 (-158531125408842) true).map Grid.toRows)
private def box11663_14_gram47_right : Option (Grid 12) := box11663_14_gram47_rightRows.map Grid.ofRows
private theorem box11663_14_gram47_right_eq : splitChild? row11663Orientation.signs box11663_14_gram47_run0 0 0 8 11 (-158531125408842) true = box11663_14_gram47_right := by decide +kernel

private def box11663_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram47_left.bind (run row11663Orientation.signs 5 0xb3a7b387a38787b3ba83))).map Grid.toRows)
private def box11663_14_gram48_run0 : Option (Grid 12) := box11663_14_gram48_run0Rows.map Grid.ofRows
private theorem box11663_14_gram48_run0_eq : (box11663_14_gram47_left.bind (run row11663Orientation.signs 5 0xb3a7b387a38787b3ba83)) = box11663_14_gram48_run0 := by decide +kernel

private theorem box11663_14_gram48_run : box11663_14_gram47_left.bind (run row11663Orientation.signs 5 0xb3a7b387a38787b3ba83) = box11663_14_gram48_run0 :=
  box11663_14_gram48_run0_eq

def box11663_14_gram48 : Tree 12 := .close 5 0xb3a7b387a38787b3ba83
private theorem box11663_14_gram48_checked : box11663_14_gram48.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram47_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram48_run (by decide +kernel)

private def box11663_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram47_right.bind (run row11663Orientation.signs 1 0xa3b8))).map Grid.toRows)
private def box11663_14_gram49_run0 : Option (Grid 12) := box11663_14_gram49_run0Rows.map Grid.ofRows
private theorem box11663_14_gram49_run0_eq : (box11663_14_gram47_right.bind (run row11663Orientation.signs 1 0xa3b8)) = box11663_14_gram49_run0 := by decide +kernel

private theorem box11663_14_gram49_run : box11663_14_gram47_right.bind (run row11663Orientation.signs 1 0xa3b8) = box11663_14_gram49_run0 :=
  box11663_14_gram49_run0_eq

private def box11663_14_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram49_run0 0 0 0 11 (175278183727876) false).map Grid.toRows)
private def box11663_14_gram49_left : Option (Grid 12) := box11663_14_gram49_leftRows.map Grid.ofRows
private theorem box11663_14_gram49_left_eq : splitChild? row11663Orientation.signs box11663_14_gram49_run0 0 0 0 11 (175278183727876) false = box11663_14_gram49_left := by decide +kernel

private def box11663_14_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram49_run0 0 0 0 11 (175278183727876) true).map Grid.toRows)
private def box11663_14_gram49_right : Option (Grid 12) := box11663_14_gram49_rightRows.map Grid.ofRows
private theorem box11663_14_gram49_right_eq : splitChild? row11663Orientation.signs box11663_14_gram49_run0 0 0 0 11 (175278183727876) true = box11663_14_gram49_right := by decide +kernel

private def box11663_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram49_left.bind (run row11663Orientation.signs 24 0xb2a882b6a283b26332b0b230b32032a882b6b26332b0b230a2b832a882b6b26332b0b230a2b882b6b26332b0b23032b0))).map Grid.toRows)
private def box11663_14_gram50_run0 : Option (Grid 12) := box11663_14_gram50_run0Rows.map Grid.ofRows
private theorem box11663_14_gram50_run0_eq : (box11663_14_gram49_left.bind (run row11663Orientation.signs 24 0xb2a882b6a283b26332b0b230b32032a882b6b26332b0b230a2b832a882b6b26332b0b230a2b882b6b26332b0b23032b0)) = box11663_14_gram50_run0 := by decide +kernel

private theorem box11663_14_gram50_run : box11663_14_gram49_left.bind (run row11663Orientation.signs 24 0xb2a882b6a283b26332b0b230b32032a882b6b26332b0b230a2b832a882b6b26332b0b230a2b882b6b26332b0b23032b0) = box11663_14_gram50_run0 :=
  box11663_14_gram50_run0_eq

def box11663_14_gram50 : Tree 12 := .close 24 0xb2a882b6a283b26332b0b230b32032a882b6b26332b0b230a2b832a882b6b26332b0b230a2b882b6b26332b0b23032b0
private theorem box11663_14_gram50_checked : box11663_14_gram50.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram49_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram50_run (by decide +kernel)

private def box11663_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram49_right.bind (run row11663Orientation.signs 7 0x312032b621b332b0b230b130b320))).map Grid.toRows)
private def box11663_14_gram51_run0 : Option (Grid 12) := box11663_14_gram51_run0Rows.map Grid.ofRows
private theorem box11663_14_gram51_run0_eq : (box11663_14_gram49_right.bind (run row11663Orientation.signs 7 0x312032b621b332b0b230b130b320)) = box11663_14_gram51_run0 := by decide +kernel

private theorem box11663_14_gram51_run : box11663_14_gram49_right.bind (run row11663Orientation.signs 7 0x312032b621b332b0b230b130b320) = box11663_14_gram51_run0 :=
  box11663_14_gram51_run0_eq

def box11663_14_gram51 : Tree 12 := .close 7 0x312032b621b332b0b230b130b320
private theorem box11663_14_gram51_checked : box11663_14_gram51.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram49_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram51_run (by decide +kernel)

def box11663_14_gram49 : Tree 12 := .split 1 0xa3b8 0 11 (175278183727876) box11663_14_gram50 box11663_14_gram51
private theorem box11663_14_gram49_checked : box11663_14_gram49.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram47_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram49_run box11663_14_gram49_left_eq box11663_14_gram49_right_eq box11663_14_gram50_checked box11663_14_gram51_checked

def box11663_14_gram47 : Tree 12 := .split 1 0xb230 8 11 (-158531125408842) box11663_14_gram48 box11663_14_gram49
private theorem box11663_14_gram47_checked : box11663_14_gram47.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram46_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram47_run box11663_14_gram47_left_eq box11663_14_gram47_right_eq box11663_14_gram48_checked box11663_14_gram49_checked

private def box11663_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram46_right.bind (run row11663Orientation.signs 7 0x70838173b8a387a3a3b882b6b863))).map Grid.toRows)
private def box11663_14_gram52_run0 : Option (Grid 12) := box11663_14_gram52_run0Rows.map Grid.ofRows
private theorem box11663_14_gram52_run0_eq : (box11663_14_gram46_right.bind (run row11663Orientation.signs 7 0x70838173b8a387a3a3b882b6b863)) = box11663_14_gram52_run0 := by decide +kernel

private theorem box11663_14_gram52_run : box11663_14_gram46_right.bind (run row11663Orientation.signs 7 0x70838173b8a387a3a3b882b6b863) = box11663_14_gram52_run0 :=
  box11663_14_gram52_run0_eq

private def box11663_14_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram52_run0 0 0 0 11 (175278183727876) false).map Grid.toRows)
private def box11663_14_gram52_left : Option (Grid 12) := box11663_14_gram52_leftRows.map Grid.ofRows
private theorem box11663_14_gram52_left_eq : splitChild? row11663Orientation.signs box11663_14_gram52_run0 0 0 0 11 (175278183727876) false = box11663_14_gram52_left := by decide +kernel

private def box11663_14_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row11663Orientation.signs box11663_14_gram52_run0 0 0 0 11 (175278183727876) true).map Grid.toRows)
private def box11663_14_gram52_right : Option (Grid 12) := box11663_14_gram52_rightRows.map Grid.ofRows
private theorem box11663_14_gram52_right_eq : splitChild? row11663Orientation.signs box11663_14_gram52_run0 0 0 0 11 (175278183727876) true = box11663_14_gram52_right := by decide +kernel

private def box11663_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram52_left.bind (run row11663Orientation.signs 13 0x318281328231213032102183213032102183213081b332b0b130))).map Grid.toRows)
private def box11663_14_gram53_run0 : Option (Grid 12) := box11663_14_gram53_run0Rows.map Grid.ofRows
private theorem box11663_14_gram53_run0_eq : (box11663_14_gram52_left.bind (run row11663Orientation.signs 13 0x318281328231213032102183213032102183213081b332b0b130)) = box11663_14_gram53_run0 := by decide +kernel

private theorem box11663_14_gram53_run : box11663_14_gram52_left.bind (run row11663Orientation.signs 13 0x318281328231213032102183213032102183213081b332b0b130) = box11663_14_gram53_run0 :=
  box11663_14_gram53_run0_eq

def box11663_14_gram53 : Tree 12 := .close 13 0x318281328231213032102183213032102183213081b332b0b130
private theorem box11663_14_gram53_checked : box11663_14_gram53.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram52_left = true :=
  Tree.checkToFrom_close_eq box11663_14_gram53_run (by decide +kernel)

private def box11663_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box11663_14_gram52_right.bind (run row11663Orientation.signs 10 0x312032a82183a2b8218782b672b672b032b0b230))).map Grid.toRows)
private def box11663_14_gram54_run0 : Option (Grid 12) := box11663_14_gram54_run0Rows.map Grid.ofRows
private theorem box11663_14_gram54_run0_eq : (box11663_14_gram52_right.bind (run row11663Orientation.signs 10 0x312032a82183a2b8218782b672b672b032b0b230)) = box11663_14_gram54_run0 := by decide +kernel

private theorem box11663_14_gram54_run : box11663_14_gram52_right.bind (run row11663Orientation.signs 10 0x312032a82183a2b8218782b672b672b032b0b230) = box11663_14_gram54_run0 :=
  box11663_14_gram54_run0_eq

def box11663_14_gram54 : Tree 12 := .close 10 0x312032a82183a2b8218782b672b672b032b0b230
private theorem box11663_14_gram54_checked : box11663_14_gram54.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram52_right = true :=
  Tree.checkToFrom_close_eq box11663_14_gram54_run (by decide +kernel)

def box11663_14_gram52 : Tree 12 := .split 7 0x70838173b8a387a3a3b882b6b863 0 11 (175278183727876) box11663_14_gram53 box11663_14_gram54
private theorem box11663_14_gram52_checked : box11663_14_gram52.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram52_run box11663_14_gram52_left_eq box11663_14_gram52_right_eq box11663_14_gram53_checked box11663_14_gram54_checked

def box11663_14_gram46 : Tree 12 := .split 1 0xb230 3 11 (73916127129659) box11663_14_gram47 box11663_14_gram52
private theorem box11663_14_gram46_checked : box11663_14_gram46.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram30_right = true :=
  Tree.checkToFrom_split_eq box11663_14_gram46_run box11663_14_gram46_left_eq box11663_14_gram46_right_eq box11663_14_gram47_checked box11663_14_gram52_checked

def box11663_14_gram30 : Tree 12 := .split 1 0xb286 0 11 (141226945713246) box11663_14_gram31 box11663_14_gram46
theorem box11663_14_gram30_checked : box11663_14_gram30.checkToFrom row11663Orientation.signs (fun _ => false) box11663_14_gram29_left = true :=
  Tree.checkToFrom_split_eq box11663_14_gram30_run box11663_14_gram30_left_eq box11663_14_gram30_right_eq box11663_14_gram31_checked box11663_14_gram46_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
