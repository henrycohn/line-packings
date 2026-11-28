module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_20_gram356_run : box12112_20_gram330_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram330_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram330_right

private def box12112_20_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram330_right 0 0 3 6 (-53692747327481) false).map Grid.toRows)
private def box12112_20_gram356_left : Option (Grid 12) := box12112_20_gram356_leftRows.map Grid.ofRows
private theorem box12112_20_gram356_left_eq : splitChild? row12112Orientation.signs box12112_20_gram330_right 0 0 3 6 (-53692747327481) false = box12112_20_gram356_left := by decide +kernel

private def box12112_20_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram330_right 0 0 3 6 (-53692747327481) true).map Grid.toRows)
private def box12112_20_gram356_right : Option (Grid 12) := box12112_20_gram356_rightRows.map Grid.ofRows
private theorem box12112_20_gram356_right_eq : splitChild? row12112Orientation.signs box12112_20_gram330_right 0 0 3 6 (-53692747327481) true = box12112_20_gram356_right := by decide +kernel

private def box12112_20_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram356_left.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_20_gram357_run0 : Option (Grid 12) := box12112_20_gram357_run0Rows.map Grid.ofRows
private theorem box12112_20_gram357_run0_eq : (box12112_20_gram356_left.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_20_gram357_run0 := by decide +kernel

private theorem box12112_20_gram357_run : box12112_20_gram356_left.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_20_gram357_run0 :=
  box12112_20_gram357_run0_eq

private def box12112_20_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram357_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram357_left : Option (Grid 12) := box12112_20_gram357_leftRows.map Grid.ofRows
private theorem box12112_20_gram357_left_eq : splitChild? row12112Orientation.signs box12112_20_gram357_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram357_left := by decide +kernel

private def box12112_20_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram357_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram357_right : Option (Grid 12) := box12112_20_gram357_rightRows.map Grid.ofRows
private theorem box12112_20_gram357_right_eq : splitChild? row12112Orientation.signs box12112_20_gram357_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram357_right := by decide +kernel

private def box12112_20_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram357_left.bind (run row12112Orientation.signs 2 0x72838632))).map Grid.toRows)
private def box12112_20_gram358_run0 : Option (Grid 12) := box12112_20_gram358_run0Rows.map Grid.ofRows
private theorem box12112_20_gram358_run0_eq : (box12112_20_gram357_left.bind (run row12112Orientation.signs 2 0x72838632)) = box12112_20_gram358_run0 := by decide +kernel

private theorem box12112_20_gram358_run : box12112_20_gram357_left.bind (run row12112Orientation.signs 2 0x72838632) = box12112_20_gram358_run0 :=
  box12112_20_gram358_run0_eq

private def box12112_20_gram358_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram358_run0 0 0 2 3 (72657237722502) false).map Grid.toRows)
private def box12112_20_gram358_left : Option (Grid 12) := box12112_20_gram358_leftRows.map Grid.ofRows
private theorem box12112_20_gram358_left_eq : splitChild? row12112Orientation.signs box12112_20_gram358_run0 0 0 2 3 (72657237722502) false = box12112_20_gram358_left := by decide +kernel

private def box12112_20_gram358_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram358_run0 0 0 2 3 (72657237722502) true).map Grid.toRows)
private def box12112_20_gram358_right : Option (Grid 12) := box12112_20_gram358_rightRows.map Grid.ofRows
private theorem box12112_20_gram358_right_eq : splitChild? row12112Orientation.signs box12112_20_gram358_run0 0 0 2 3 (72657237722502) true = box12112_20_gram358_right := by decide +kernel

private def box12112_20_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram358_left.bind (run row12112Orientation.signs 4 0x9271713272832130))).map Grid.toRows)
private def box12112_20_gram359_run0 : Option (Grid 12) := box12112_20_gram359_run0Rows.map Grid.ofRows
private theorem box12112_20_gram359_run0_eq : (box12112_20_gram358_left.bind (run row12112Orientation.signs 4 0x9271713272832130)) = box12112_20_gram359_run0 := by decide +kernel

private theorem box12112_20_gram359_run : box12112_20_gram358_left.bind (run row12112Orientation.signs 4 0x9271713272832130) = box12112_20_gram359_run0 :=
  box12112_20_gram359_run0_eq

private def box12112_20_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram359_run0 0 0 3 6 (-65572734031517) false).map Grid.toRows)
private def box12112_20_gram359_left : Option (Grid 12) := box12112_20_gram359_leftRows.map Grid.ofRows
private theorem box12112_20_gram359_left_eq : splitChild? row12112Orientation.signs box12112_20_gram359_run0 0 0 3 6 (-65572734031517) false = box12112_20_gram359_left := by decide +kernel

private def box12112_20_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram359_run0 0 0 3 6 (-65572734031517) true).map Grid.toRows)
private def box12112_20_gram359_right : Option (Grid 12) := box12112_20_gram359_rightRows.map Grid.ofRows
private theorem box12112_20_gram359_right_eq : splitChild? row12112Orientation.signs box12112_20_gram359_run0 0 0 3 6 (-65572734031517) true = box12112_20_gram359_right := by decide +kernel

private def box12112_20_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram359_left.bind (run row12112Orientation.signs 4 0x8296926393628632))).map Grid.toRows)
private def box12112_20_gram360_run0 : Option (Grid 12) := box12112_20_gram360_run0Rows.map Grid.ofRows
private theorem box12112_20_gram360_run0_eq : (box12112_20_gram359_left.bind (run row12112Orientation.signs 4 0x8296926393628632)) = box12112_20_gram360_run0 := by decide +kernel

private theorem box12112_20_gram360_run : box12112_20_gram359_left.bind (run row12112Orientation.signs 4 0x8296926393628632) = box12112_20_gram360_run0 :=
  box12112_20_gram360_run0_eq

def box12112_20_gram360 : Tree 12 := .close 4 0x8296926393628632
private theorem box12112_20_gram360_checked : box12112_20_gram360.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram359_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram360_run (by decide +kernel)

private def box12112_20_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram359_right.bind (run row12112Orientation.signs 10 0x8296928595639582956286328296926393626532))).map Grid.toRows)
private def box12112_20_gram361_run0 : Option (Grid 12) := box12112_20_gram361_run0Rows.map Grid.ofRows
private theorem box12112_20_gram361_run0_eq : (box12112_20_gram359_right.bind (run row12112Orientation.signs 10 0x8296928595639582956286328296926393626532)) = box12112_20_gram361_run0 := by decide +kernel

private theorem box12112_20_gram361_run : box12112_20_gram359_right.bind (run row12112Orientation.signs 10 0x8296928595639582956286328296926393626532) = box12112_20_gram361_run0 :=
  box12112_20_gram361_run0_eq

def box12112_20_gram361 : Tree 12 := .close 10 0x8296928595639582956286328296926393626532
private theorem box12112_20_gram361_checked : box12112_20_gram361.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram359_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram361_run (by decide +kernel)

def box12112_20_gram359 : Tree 12 := .split 4 0x9271713272832130 3 6 (-65572734031517) box12112_20_gram360 box12112_20_gram361
private theorem box12112_20_gram359_checked : box12112_20_gram359.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram358_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram359_run box12112_20_gram359_left_eq box12112_20_gram359_right_eq box12112_20_gram360_checked box12112_20_gram361_checked

private def box12112_20_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram358_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130))).map Grid.toRows)
private def box12112_20_gram362_run0 : Option (Grid 12) := box12112_20_gram362_run0Rows.map Grid.ofRows
private theorem box12112_20_gram362_run0_eq : (box12112_20_gram358_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130)) = box12112_20_gram362_run0 := by decide +kernel

private theorem box12112_20_gram362_run : box12112_20_gram358_right.bind (run row12112Orientation.signs 7 0x8296928595628632653292712130) = box12112_20_gram362_run0 :=
  box12112_20_gram362_run0_eq

def box12112_20_gram362 : Tree 12 := .close 7 0x8296928595628632653292712130
private theorem box12112_20_gram362_checked : box12112_20_gram362.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram358_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram362_run (by decide +kernel)

def box12112_20_gram358 : Tree 12 := .split 2 0x72838632 2 3 (72657237722502) box12112_20_gram359 box12112_20_gram362
private theorem box12112_20_gram358_checked : box12112_20_gram358.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram357_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram358_run box12112_20_gram358_left_eq box12112_20_gram358_right_eq box12112_20_gram359_checked box12112_20_gram362_checked

private def box12112_20_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram357_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_20_gram363_run0 : Option (Grid 12) := box12112_20_gram363_run0Rows.map Grid.ofRows
private theorem box12112_20_gram363_run0_eq : (box12112_20_gram357_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_20_gram363_run0 := by decide +kernel

private theorem box12112_20_gram363_run : box12112_20_gram357_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_20_gram363_run0 :=
  box12112_20_gram363_run0_eq

private def box12112_20_gram363_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram363_run0 0 0 2 3 (72657237722502) false).map Grid.toRows)
private def box12112_20_gram363_left : Option (Grid 12) := box12112_20_gram363_leftRows.map Grid.ofRows
private theorem box12112_20_gram363_left_eq : splitChild? row12112Orientation.signs box12112_20_gram363_run0 0 0 2 3 (72657237722502) false = box12112_20_gram363_left := by decide +kernel

private def box12112_20_gram363_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram363_run0 0 0 2 3 (72657237722502) true).map Grid.toRows)
private def box12112_20_gram363_right : Option (Grid 12) := box12112_20_gram363_rightRows.map Grid.ofRows
private theorem box12112_20_gram363_right_eq : splitChild? row12112Orientation.signs box12112_20_gram363_run0 0 0 2 3 (72657237722502) true = box12112_20_gram363_right := by decide +kernel

private def box12112_20_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram363_left.bind (run row12112Orientation.signs 16 0x9283936292869283518293628632516353825162865265328132613292712130))).map Grid.toRows)
private def box12112_20_gram364_run0 : Option (Grid 12) := box12112_20_gram364_run0Rows.map Grid.ofRows
private theorem box12112_20_gram364_run0_eq : (box12112_20_gram363_left.bind (run row12112Orientation.signs 16 0x9283936292869283518293628632516353825162865265328132613292712130)) = box12112_20_gram364_run0 := by decide +kernel

private theorem box12112_20_gram364_run : box12112_20_gram363_left.bind (run row12112Orientation.signs 16 0x9283936292869283518293628632516353825162865265328132613292712130) = box12112_20_gram364_run0 :=
  box12112_20_gram364_run0_eq

private def box12112_20_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram364_run0 0 0 3 6 (-65572734031517) false).map Grid.toRows)
private def box12112_20_gram364_left : Option (Grid 12) := box12112_20_gram364_leftRows.map Grid.ofRows
private theorem box12112_20_gram364_left_eq : splitChild? row12112Orientation.signs box12112_20_gram364_run0 0 0 3 6 (-65572734031517) false = box12112_20_gram364_left := by decide +kernel

private def box12112_20_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram364_run0 0 0 3 6 (-65572734031517) true).map Grid.toRows)
private def box12112_20_gram364_right : Option (Grid 12) := box12112_20_gram364_rightRows.map Grid.ofRows
private theorem box12112_20_gram364_right_eq : splitChild? row12112Orientation.signs box12112_20_gram364_run0 0 0 3 6 (-65572734031517) true = box12112_20_gram364_right := by decide +kernel

private def box12112_20_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram364_left.bind (run row12112Orientation.signs 32 0x8296927692857683728395638692958293628652659882969286928595636532659853989563869295826532659853989286956386929582936265326598539895639263958293629286928595639562936286326532))).map Grid.toRows)
private def box12112_20_gram365_run0 : Option (Grid 12) := box12112_20_gram365_run0Rows.map Grid.ofRows
private theorem box12112_20_gram365_run0_eq : (box12112_20_gram364_left.bind (run row12112Orientation.signs 32 0x8296927692857683728395638692958293628652659882969286928595636532659853989563869295826532659853989286956386929582936265326598539895639263958293629286928595639562936286326532)) = box12112_20_gram365_run0 := by decide +kernel

private def box12112_20_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram365_run0.bind (run row12112Orientation.signs 11 0x82969276928576837283956386929582936286526598))).map Grid.toRows)
private def box12112_20_gram365_run32 : Option (Grid 12) := box12112_20_gram365_run32Rows.map Grid.ofRows
private theorem box12112_20_gram365_run32_eq : (box12112_20_gram365_run0.bind (run row12112Orientation.signs 11 0x82969276928576837283956386929582936286526598)) = box12112_20_gram365_run32 := by decide +kernel

private theorem box12112_20_gram365_run : box12112_20_gram364_left.bind (run row12112Orientation.signs 43 0x8296927692857683728395638692958293628652659882969286928595636532659853989563869295826532659853989286956386929582936265326598539895639263958293629286928595639562936286326532) = box12112_20_gram365_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x8296927692857683728395638692958293628652659882969286928595636532659853989563869295826532659853989286956386929582936265326598539895639263958293629286928595639562936286326532 box12112_20_gram365_run0_eq (box12112_20_gram365_run32_eq)

def box12112_20_gram365 : Tree 12 := .close 43 0x8296927692857683728395638692958293628652659882969286928595636532659853989563869295826532659853989286956386929582936265326598539895639263958293629286928595639562936286326532
private theorem box12112_20_gram365_checked : box12112_20_gram365.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram364_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram365_run (by decide +kernel)

private def box12112_20_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram364_right.bind (run row12112Orientation.signs 8 0x42515496956395629263936292868632))).map Grid.toRows)
private def box12112_20_gram366_run0 : Option (Grid 12) := box12112_20_gram366_run0Rows.map Grid.ofRows
private theorem box12112_20_gram366_run0_eq : (box12112_20_gram364_right.bind (run row12112Orientation.signs 8 0x42515496956395629263936292868632)) = box12112_20_gram366_run0 := by decide +kernel

private theorem box12112_20_gram366_run : box12112_20_gram364_right.bind (run row12112Orientation.signs 8 0x42515496956395629263936292868632) = box12112_20_gram366_run0 :=
  box12112_20_gram366_run0_eq

private def box12112_20_gram366_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram366_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram366_left : Option (Grid 12) := box12112_20_gram366_leftRows.map Grid.ofRows
private theorem box12112_20_gram366_left_eq : splitChild? row12112Orientation.signs box12112_20_gram366_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram366_left := by decide +kernel

private def box12112_20_gram366_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram366_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram366_right : Option (Grid 12) := box12112_20_gram366_rightRows.map Grid.ofRows
private theorem box12112_20_gram366_right_eq : splitChild? row12112Orientation.signs box12112_20_gram366_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram366_right := by decide +kernel

private def box12112_20_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram366_left.bind (run row12112Orientation.signs 19 0x6194648261828491425154968296928595638692958291829362928665825382518286328132))).map Grid.toRows)
private def box12112_20_gram367_run0 : Option (Grid 12) := box12112_20_gram367_run0Rows.map Grid.ofRows
private theorem box12112_20_gram367_run0_eq : (box12112_20_gram366_left.bind (run row12112Orientation.signs 19 0x6194648261828491425154968296928595638692958291829362928665825382518286328132)) = box12112_20_gram367_run0 := by decide +kernel

private theorem box12112_20_gram367_run : box12112_20_gram366_left.bind (run row12112Orientation.signs 19 0x6194648261828491425154968296928595638692958291829362928665825382518286328132) = box12112_20_gram367_run0 :=
  box12112_20_gram367_run0_eq

def box12112_20_gram367 : Tree 12 := .close 19 0x6194648261828491425154968296928595638692958291829362928665825382518286328132
private theorem box12112_20_gram367_checked : box12112_20_gram367.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram366_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram367_run (by decide +kernel)

private def box12112_20_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram366_right.bind (run row12112Orientation.signs 14 0x61949184645354829182438142518421549642856582518286328132))).map Grid.toRows)
private def box12112_20_gram368_run0 : Option (Grid 12) := box12112_20_gram368_run0Rows.map Grid.ofRows
private theorem box12112_20_gram368_run0_eq : (box12112_20_gram366_right.bind (run row12112Orientation.signs 14 0x61949184645354829182438142518421549642856582518286328132)) = box12112_20_gram368_run0 := by decide +kernel

private theorem box12112_20_gram368_run : box12112_20_gram366_right.bind (run row12112Orientation.signs 14 0x61949184645354829182438142518421549642856582518286328132) = box12112_20_gram368_run0 :=
  box12112_20_gram368_run0_eq

def box12112_20_gram368 : Tree 12 := .close 14 0x61949184645354829182438142518421549642856582518286328132
private theorem box12112_20_gram368_checked : box12112_20_gram368.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram366_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram368_run (by decide +kernel)

def box12112_20_gram366 : Tree 12 := .split 8 0x42515496956395629263936292868632 2 8 (-81674856769581) box12112_20_gram367 box12112_20_gram368
private theorem box12112_20_gram366_checked : box12112_20_gram366.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram364_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram366_run box12112_20_gram366_left_eq box12112_20_gram366_right_eq box12112_20_gram367_checked box12112_20_gram368_checked

def box12112_20_gram364 : Tree 12 := .split 16 0x9283936292869283518293628632516353825162865265328132613292712130 3 6 (-65572734031517) box12112_20_gram365 box12112_20_gram366
private theorem box12112_20_gram364_checked : box12112_20_gram364.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram363_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram364_run box12112_20_gram364_left_eq box12112_20_gram364_right_eq box12112_20_gram365_checked box12112_20_gram366_checked

private def box12112_20_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram363_right.bind (run row12112Orientation.signs 14 0x95629271902191827032927172837183538286326532813280322130))).map Grid.toRows)
private def box12112_20_gram369_run0 : Option (Grid 12) := box12112_20_gram369_run0Rows.map Grid.ofRows
private theorem box12112_20_gram369_run0_eq : (box12112_20_gram363_right.bind (run row12112Orientation.signs 14 0x95629271902191827032927172837183538286326532813280322130)) = box12112_20_gram369_run0 := by decide +kernel

private theorem box12112_20_gram369_run : box12112_20_gram363_right.bind (run row12112Orientation.signs 14 0x95629271902191827032927172837183538286326532813280322130) = box12112_20_gram369_run0 :=
  box12112_20_gram369_run0_eq

private def box12112_20_gram369_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram369_run0 0 0 3 6 (-65572734031517) false).map Grid.toRows)
private def box12112_20_gram369_left : Option (Grid 12) := box12112_20_gram369_leftRows.map Grid.ofRows
private theorem box12112_20_gram369_left_eq : splitChild? row12112Orientation.signs box12112_20_gram369_run0 0 0 3 6 (-65572734031517) false = box12112_20_gram369_left := by decide +kernel

private def box12112_20_gram369_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram369_run0 0 0 3 6 (-65572734031517) true).map Grid.toRows)
private def box12112_20_gram369_right : Option (Grid 12) := box12112_20_gram369_rightRows.map Grid.ofRows
private theorem box12112_20_gram369_right_eq : splitChild? row12112Orientation.signs box12112_20_gram369_run0 0 0 3 6 (-65572734031517) true = box12112_20_gram369_right := by decide +kernel

private def box12112_20_gram370_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram369_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532))).map Grid.toRows)
private def box12112_20_gram370_run0 : Option (Grid 12) := box12112_20_gram370_run0Rows.map Grid.ofRows
private theorem box12112_20_gram370_run0_eq : (box12112_20_gram369_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532)) = box12112_20_gram370_run0 := by decide +kernel

private theorem box12112_20_gram370_run : box12112_20_gram369_left.bind (run row12112Orientation.signs 7 0x8296928595639562936286326532) = box12112_20_gram370_run0 :=
  box12112_20_gram370_run0_eq

def box12112_20_gram370 : Tree 12 := .close 7 0x8296928595639562936286326532
private theorem box12112_20_gram370_checked : box12112_20_gram370.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram369_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram370_run (by decide +kernel)

private def box12112_20_gram371_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram369_right.bind (run row12112Orientation.signs 25 0x8296928595639582658293628652869065985398829692859563958293629062927190719286918286329286867365326032))).map Grid.toRows)
private def box12112_20_gram371_run0 : Option (Grid 12) := box12112_20_gram371_run0Rows.map Grid.ofRows
private theorem box12112_20_gram371_run0_eq : (box12112_20_gram369_right.bind (run row12112Orientation.signs 25 0x8296928595639582658293628652869065985398829692859563958293629062927190719286918286329286867365326032)) = box12112_20_gram371_run0 := by decide +kernel

private theorem box12112_20_gram371_run : box12112_20_gram369_right.bind (run row12112Orientation.signs 25 0x8296928595639582658293628652869065985398829692859563958293629062927190719286918286329286867365326032) = box12112_20_gram371_run0 :=
  box12112_20_gram371_run0_eq

def box12112_20_gram371 : Tree 12 := .close 25 0x8296928595639582658293628652869065985398829692859563958293629062927190719286918286329286867365326032
private theorem box12112_20_gram371_checked : box12112_20_gram371.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram369_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram371_run (by decide +kernel)

def box12112_20_gram369 : Tree 12 := .split 14 0x95629271902191827032927172837183538286326532813280322130 3 6 (-65572734031517) box12112_20_gram370 box12112_20_gram371
private theorem box12112_20_gram369_checked : box12112_20_gram369.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram363_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram369_run box12112_20_gram369_left_eq box12112_20_gram369_right_eq box12112_20_gram370_checked box12112_20_gram371_checked

def box12112_20_gram363 : Tree 12 := .split 1 0x7283 2 3 (72657237722502) box12112_20_gram364 box12112_20_gram369
private theorem box12112_20_gram363_checked : box12112_20_gram363.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram357_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram363_run box12112_20_gram363_left_eq box12112_20_gram363_right_eq box12112_20_gram364_checked box12112_20_gram369_checked

def box12112_20_gram357 : Tree 12 := .split 3 0x613072636032 2 8 (-93128684350647) box12112_20_gram358 box12112_20_gram363
private theorem box12112_20_gram357_checked : box12112_20_gram357.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram356_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram357_run box12112_20_gram357_left_eq box12112_20_gram357_right_eq box12112_20_gram358_checked box12112_20_gram363_checked

private def box12112_20_gram372_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram356_right.bind (run row12112Orientation.signs 3 0x613072636032))).map Grid.toRows)
private def box12112_20_gram372_run0 : Option (Grid 12) := box12112_20_gram372_run0Rows.map Grid.ofRows
private theorem box12112_20_gram372_run0_eq : (box12112_20_gram356_right.bind (run row12112Orientation.signs 3 0x613072636032)) = box12112_20_gram372_run0 := by decide +kernel

private theorem box12112_20_gram372_run : box12112_20_gram356_right.bind (run row12112Orientation.signs 3 0x613072636032) = box12112_20_gram372_run0 :=
  box12112_20_gram372_run0_eq

private def box12112_20_gram372_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram372_run0 0 0 2 8 (-93128684350647) false).map Grid.toRows)
private def box12112_20_gram372_left : Option (Grid 12) := box12112_20_gram372_leftRows.map Grid.ofRows
private theorem box12112_20_gram372_left_eq : splitChild? row12112Orientation.signs box12112_20_gram372_run0 0 0 2 8 (-93128684350647) false = box12112_20_gram372_left := by decide +kernel

private def box12112_20_gram372_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram372_run0 0 0 2 8 (-93128684350647) true).map Grid.toRows)
private def box12112_20_gram372_right : Option (Grid 12) := box12112_20_gram372_rightRows.map Grid.ofRows
private theorem box12112_20_gram372_right_eq : splitChild? row12112Orientation.signs box12112_20_gram372_run0 0 0 2 8 (-93128684350647) true = box12112_20_gram372_right := by decide +kernel

private theorem box12112_20_gram373_run : box12112_20_gram372_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram372_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram372_left

private def box12112_20_gram373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram372_left 0 0 2 3 (72657237722502) false).map Grid.toRows)
private def box12112_20_gram373_left : Option (Grid 12) := box12112_20_gram373_leftRows.map Grid.ofRows
private theorem box12112_20_gram373_left_eq : splitChild? row12112Orientation.signs box12112_20_gram372_left 0 0 2 3 (72657237722502) false = box12112_20_gram373_left := by decide +kernel

private def box12112_20_gram373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram372_left 0 0 2 3 (72657237722502) true).map Grid.toRows)
private def box12112_20_gram373_right : Option (Grid 12) := box12112_20_gram373_rightRows.map Grid.ofRows
private theorem box12112_20_gram373_right_eq : splitChild? row12112Orientation.signs box12112_20_gram372_left 0 0 2 3 (72657237722502) true = box12112_20_gram373_right := by decide +kernel

private def box12112_20_gram374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram373_left.bind (run row12112Orientation.signs 9 0x815251329271728350635162653261322130))).map Grid.toRows)
private def box12112_20_gram374_run0 : Option (Grid 12) := box12112_20_gram374_run0Rows.map Grid.ofRows
private theorem box12112_20_gram374_run0_eq : (box12112_20_gram373_left.bind (run row12112Orientation.signs 9 0x815251329271728350635162653261322130)) = box12112_20_gram374_run0 := by decide +kernel

private theorem box12112_20_gram374_run : box12112_20_gram373_left.bind (run row12112Orientation.signs 9 0x815251329271728350635162653261322130) = box12112_20_gram374_run0 :=
  box12112_20_gram374_run0_eq

private def box12112_20_gram374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram374_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram374_left : Option (Grid 12) := box12112_20_gram374_leftRows.map Grid.ofRows
private theorem box12112_20_gram374_left_eq : splitChild? row12112Orientation.signs box12112_20_gram374_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram374_left := by decide +kernel

private def box12112_20_gram374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram374_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram374_right : Option (Grid 12) := box12112_20_gram374_rightRows.map Grid.ofRows
private theorem box12112_20_gram374_right_eq : splitChild? row12112Orientation.signs box12112_20_gram374_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram374_right := by decide +kernel

private def box12112_20_gram375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram374_left.bind (run row12112Orientation.signs 2 0x86736532))).map Grid.toRows)
private def box12112_20_gram375_run0 : Option (Grid 12) := box12112_20_gram375_run0Rows.map Grid.ofRows
private theorem box12112_20_gram375_run0_eq : (box12112_20_gram374_left.bind (run row12112Orientation.signs 2 0x86736532)) = box12112_20_gram375_run0 := by decide +kernel

private theorem box12112_20_gram375_run : box12112_20_gram374_left.bind (run row12112Orientation.signs 2 0x86736532) = box12112_20_gram375_run0 :=
  box12112_20_gram375_run0_eq

private def box12112_20_gram375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram375_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram375_left : Option (Grid 12) := box12112_20_gram375_leftRows.map Grid.ofRows
private theorem box12112_20_gram375_left_eq : splitChild? row12112Orientation.signs box12112_20_gram375_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram375_left := by decide +kernel

private def box12112_20_gram375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram375_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram375_right : Option (Grid 12) := box12112_20_gram375_rightRows.map Grid.ofRows
private theorem box12112_20_gram375_right_eq : splitChild? row12112Orientation.signs box12112_20_gram375_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram375_right := by decide +kernel

private def box12112_20_gram376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram375_left.bind (run row12112Orientation.signs 13 0x8296928692859563956293629271728371836582538286328132))).map Grid.toRows)
private def box12112_20_gram376_run0 : Option (Grid 12) := box12112_20_gram376_run0Rows.map Grid.ofRows
private theorem box12112_20_gram376_run0_eq : (box12112_20_gram375_left.bind (run row12112Orientation.signs 13 0x8296928692859563956293629271728371836582538286328132)) = box12112_20_gram376_run0 := by decide +kernel

private theorem box12112_20_gram376_run : box12112_20_gram375_left.bind (run row12112Orientation.signs 13 0x8296928692859563956293629271728371836582538286328132) = box12112_20_gram376_run0 :=
  box12112_20_gram376_run0_eq

def box12112_20_gram376 : Tree 12 := .close 13 0x8296928692859563956293629271728371836582538286328132
private theorem box12112_20_gram376_checked : box12112_20_gram376.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram375_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram376_run (by decide +kernel)

private def box12112_20_gram377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram375_right.bind (run row12112Orientation.signs 17 0x63216194648284914251549695639582918293629286428565825382518286328132))).map Grid.toRows)
private def box12112_20_gram377_run0 : Option (Grid 12) := box12112_20_gram377_run0Rows.map Grid.ofRows
private theorem box12112_20_gram377_run0_eq : (box12112_20_gram375_right.bind (run row12112Orientation.signs 17 0x63216194648284914251549695639582918293629286428565825382518286328132)) = box12112_20_gram377_run0 := by decide +kernel

private theorem box12112_20_gram377_run : box12112_20_gram375_right.bind (run row12112Orientation.signs 17 0x63216194648284914251549695639582918293629286428565825382518286328132) = box12112_20_gram377_run0 :=
  box12112_20_gram377_run0_eq

def box12112_20_gram377 : Tree 12 := .close 17 0x63216194648284914251549695639582918293629286428565825382518286328132
private theorem box12112_20_gram377_checked : box12112_20_gram377.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram375_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram377_run (by decide +kernel)

def box12112_20_gram375 : Tree 12 := .split 2 0x86736532 2 8 (-104582511931713) box12112_20_gram376 box12112_20_gram377
private theorem box12112_20_gram375_checked : box12112_20_gram375.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram374_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram375_run box12112_20_gram375_left_eq box12112_20_gram375_right_eq box12112_20_gram376_checked box12112_20_gram377_checked

private def box12112_20_gram378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram374_right.bind (run row12112Orientation.signs 6 0x80638632b165867376326032))).map Grid.toRows)
private def box12112_20_gram378_run0 : Option (Grid 12) := box12112_20_gram378_run0Rows.map Grid.ofRows
private theorem box12112_20_gram378_run0_eq : (box12112_20_gram374_right.bind (run row12112Orientation.signs 6 0x80638632b165867376326032)) = box12112_20_gram378_run0 := by decide +kernel

private theorem box12112_20_gram378_run : box12112_20_gram374_right.bind (run row12112Orientation.signs 6 0x80638632b165867376326032) = box12112_20_gram378_run0 :=
  box12112_20_gram378_run0_eq

private def box12112_20_gram378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram378_run0 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram378_left : Option (Grid 12) := box12112_20_gram378_leftRows.map Grid.ofRows
private theorem box12112_20_gram378_left_eq : splitChild? row12112Orientation.signs box12112_20_gram378_run0 0 0 2 8 (-104582511931713) false = box12112_20_gram378_left := by decide +kernel

private def box12112_20_gram378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram378_run0 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram378_right : Option (Grid 12) := box12112_20_gram378_rightRows.map Grid.ofRows
private theorem box12112_20_gram378_right_eq : splitChild? row12112Orientation.signs box12112_20_gram378_run0 0 0 2 8 (-104582511931713) true = box12112_20_gram378_right := by decide +kernel

private def box12112_20_gram379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram378_left.bind (run row12112Orientation.signs 32 0x94808460864064304320429692869086806360824081869064809086849192719071918290829052713270329271958692867283718365825082863281328032))).map Grid.toRows)
private def box12112_20_gram379_run0 : Option (Grid 12) := box12112_20_gram379_run0Rows.map Grid.ofRows
private theorem box12112_20_gram379_run0_eq : (box12112_20_gram378_left.bind (run row12112Orientation.signs 32 0x94808460864064304320429692869086806360824081869064809086849192719071918290829052713270329271958692867283718365825082863281328032)) = box12112_20_gram379_run0 := by decide +kernel

private theorem box12112_20_gram379_run : box12112_20_gram378_left.bind (run row12112Orientation.signs 32 0x94808460864064304320429692869086806360824081869064809086849192719071918290829052713270329271958692867283718365825082863281328032) = box12112_20_gram379_run0 :=
  box12112_20_gram379_run0_eq

def box12112_20_gram379 : Tree 12 := .close 32 0x94808460864064304320429692869086806360824081869064809086849192719071918290829052713270329271958692867283718365825082863281328032
private theorem box12112_20_gram379_checked : box12112_20_gram379.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram378_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram379_run (by decide +kernel)

private def box12112_20_gram380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram378_right.bind (run row12112Orientation.signs 32 0xa6b3a653a321b387a3b6a685a285b873a382a182b821a821b321b1a5a285b563b263a182b372b172a821b263b372a251a194b2639182b3729286b27676837283718365825382518286328132))).map Grid.toRows)
private def box12112_20_gram380_run0 : Option (Grid 12) := box12112_20_gram380_run0Rows.map Grid.ofRows
private theorem box12112_20_gram380_run0_eq : (box12112_20_gram378_right.bind (run row12112Orientation.signs 32 0xa6b3a653a321b387a3b6a685a285b873a382a182b821a821b321b1a5a285b563b263a182b372b172a821b263b372a251a194b2639182b3729286b27676837283718365825382518286328132)) = box12112_20_gram380_run0 := by decide +kernel

private def box12112_20_gram380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram380_run0.bind (run row12112Orientation.signs 6 0xa6b3a653a321b387a3b6a685))).map Grid.toRows)
private def box12112_20_gram380_run32 : Option (Grid 12) := box12112_20_gram380_run32Rows.map Grid.ofRows
private theorem box12112_20_gram380_run32_eq : (box12112_20_gram380_run0.bind (run row12112Orientation.signs 6 0xa6b3a653a321b387a3b6a685)) = box12112_20_gram380_run32 := by decide +kernel

private theorem box12112_20_gram380_run : box12112_20_gram378_right.bind (run row12112Orientation.signs 38 0xa6b3a653a321b387a3b6a685a285b873a382a182b821a821b321b1a5a285b563b263a182b372b172a821b263b372a251a194b2639182b3729286b27676837283718365825382518286328132) = box12112_20_gram380_run32 :=
  run_from_eq row12112Orientation.signs 32 6 0xa6b3a653a321b387a3b6a685a285b873a382a182b821a821b321b1a5a285b563b263a182b372b172a821b263b372a251a194b2639182b3729286b27676837283718365825382518286328132 box12112_20_gram380_run0_eq (box12112_20_gram380_run32_eq)

def box12112_20_gram380 : Tree 12 := .close 38 0xa6b3a653a321b387a3b6a685a285b873a382a182b821a821b321b1a5a285b563b263a182b372b172a821b263b372a251a194b2639182b3729286b27676837283718365825382518286328132
private theorem box12112_20_gram380_checked : box12112_20_gram380.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram378_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram380_run (by decide +kernel)

def box12112_20_gram378 : Tree 12 := .split 6 0x80638632b165867376326032 2 8 (-104582511931713) box12112_20_gram379 box12112_20_gram380
private theorem box12112_20_gram378_checked : box12112_20_gram378.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram374_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram378_run box12112_20_gram378_left_eq box12112_20_gram378_right_eq box12112_20_gram379_checked box12112_20_gram380_checked

def box12112_20_gram374 : Tree 12 := .split 9 0x815251329271728350635162653261322130 3 6 (-41812760623445) box12112_20_gram375 box12112_20_gram378
private theorem box12112_20_gram374_checked : box12112_20_gram374.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram373_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram374_run box12112_20_gram374_left_eq box12112_20_gram374_right_eq box12112_20_gram375_checked box12112_20_gram378_checked

private def box12112_20_gram381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram373_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130))).map Grid.toRows)
private def box12112_20_gram381_run0 : Option (Grid 12) := box12112_20_gram381_run0Rows.map Grid.ofRows
private theorem box12112_20_gram381_run0_eq : (box12112_20_gram373_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130)) = box12112_20_gram381_run0 := by decide +kernel

private theorem box12112_20_gram381_run : box12112_20_gram373_right.bind (run row12112Orientation.signs 7 0x9271918393629271728381322130) = box12112_20_gram381_run0 :=
  box12112_20_gram381_run0_eq

private def box12112_20_gram381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram381_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram381_left : Option (Grid 12) := box12112_20_gram381_leftRows.map Grid.ofRows
private theorem box12112_20_gram381_left_eq : splitChild? row12112Orientation.signs box12112_20_gram381_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram381_left := by decide +kernel

private def box12112_20_gram381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram381_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram381_right : Option (Grid 12) := box12112_20_gram381_rightRows.map Grid.ofRows
private theorem box12112_20_gram381_right_eq : splitChild? row12112Orientation.signs box12112_20_gram381_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram381_right := by decide +kernel

private def box12112_20_gram382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram381_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532))).map Grid.toRows)
private def box12112_20_gram382_run0 : Option (Grid 12) := box12112_20_gram382_run0Rows.map Grid.ofRows
private theorem box12112_20_gram382_run0_eq : (box12112_20_gram381_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532)) = box12112_20_gram382_run0 := by decide +kernel

private theorem box12112_20_gram382_run : box12112_20_gram381_left.bind (run row12112Orientation.signs 10 0x9862865265988296928692858673956286326532) = box12112_20_gram382_run0 :=
  box12112_20_gram382_run0_eq

def box12112_20_gram382 : Tree 12 := .close 10 0x9862865265988296928692858673956286326532
private theorem box12112_20_gram382_checked : box12112_20_gram382.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram381_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram382_run (by decide +kernel)

private theorem box12112_20_gram383_run : box12112_20_gram381_right.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram381_right :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram381_right

private def box12112_20_gram383_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram381_right 0 0 2 8 (-104582511931713) false).map Grid.toRows)
private def box12112_20_gram383_left : Option (Grid 12) := box12112_20_gram383_leftRows.map Grid.ofRows
private theorem box12112_20_gram383_left_eq : splitChild? row12112Orientation.signs box12112_20_gram381_right 0 0 2 8 (-104582511931713) false = box12112_20_gram383_left := by decide +kernel

private def box12112_20_gram383_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram381_right 0 0 2 8 (-104582511931713) true).map Grid.toRows)
private def box12112_20_gram383_right : Option (Grid 12) := box12112_20_gram383_rightRows.map Grid.ofRows
private theorem box12112_20_gram383_right_eq : splitChild? row12112Orientation.signs box12112_20_gram381_right 0 0 2 8 (-104582511931713) true = box12112_20_gram383_right := by decide +kernel

private def box12112_20_gram384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram383_left.bind (run row12112Orientation.signs 2 0x82968632))).map Grid.toRows)
private def box12112_20_gram384_run0 : Option (Grid 12) := box12112_20_gram384_run0Rows.map Grid.ofRows
private theorem box12112_20_gram384_run0_eq : (box12112_20_gram383_left.bind (run row12112Orientation.signs 2 0x82968632)) = box12112_20_gram384_run0 := by decide +kernel

private theorem box12112_20_gram384_run : box12112_20_gram383_left.bind (run row12112Orientation.signs 2 0x82968632) = box12112_20_gram384_run0 :=
  box12112_20_gram384_run0_eq

def box12112_20_gram384 : Tree 12 := .close 2 0x82968632
private theorem box12112_20_gram384_checked : box12112_20_gram384.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram383_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram384_run (by decide +kernel)

private def box12112_20_gram385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram383_right.bind (run row12112Orientation.signs 20 0x92869285869295628632927182969286918286328132927191838673817393627632653271327283))).map Grid.toRows)
private def box12112_20_gram385_run0 : Option (Grid 12) := box12112_20_gram385_run0Rows.map Grid.ofRows
private theorem box12112_20_gram385_run0_eq : (box12112_20_gram383_right.bind (run row12112Orientation.signs 20 0x92869285869295628632927182969286918286328132927191838673817393627632653271327283)) = box12112_20_gram385_run0 := by decide +kernel

private theorem box12112_20_gram385_run : box12112_20_gram383_right.bind (run row12112Orientation.signs 20 0x92869285869295628632927182969286918286328132927191838673817393627632653271327283) = box12112_20_gram385_run0 :=
  box12112_20_gram385_run0_eq

def box12112_20_gram385 : Tree 12 := .close 20 0x92869285869295628632927182969286918286328132927191838673817393627632653271327283
private theorem box12112_20_gram385_checked : box12112_20_gram385.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram383_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram385_run (by decide +kernel)

def box12112_20_gram383 : Tree 12 := .split 0 0x0 2 8 (-104582511931713) box12112_20_gram384 box12112_20_gram385
private theorem box12112_20_gram383_checked : box12112_20_gram383.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram381_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram383_run box12112_20_gram383_left_eq box12112_20_gram383_right_eq box12112_20_gram384_checked box12112_20_gram385_checked

def box12112_20_gram381 : Tree 12 := .split 7 0x9271918393629271728381322130 3 6 (-41812760623445) box12112_20_gram382 box12112_20_gram383
private theorem box12112_20_gram381_checked : box12112_20_gram381.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram373_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram381_run box12112_20_gram381_left_eq box12112_20_gram381_right_eq box12112_20_gram382_checked box12112_20_gram383_checked

def box12112_20_gram373 : Tree 12 := .split 0 0x0 2 3 (72657237722502) box12112_20_gram374 box12112_20_gram381
private theorem box12112_20_gram373_checked : box12112_20_gram373.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram372_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram373_run box12112_20_gram373_left_eq box12112_20_gram373_right_eq box12112_20_gram374_checked box12112_20_gram381_checked

private def box12112_20_gram386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram372_right.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_20_gram386_run0 : Option (Grid 12) := box12112_20_gram386_run0Rows.map Grid.ofRows
private theorem box12112_20_gram386_run0_eq : (box12112_20_gram372_right.bind (run row12112Orientation.signs 1 0x7283)) = box12112_20_gram386_run0 := by decide +kernel

private theorem box12112_20_gram386_run : box12112_20_gram372_right.bind (run row12112Orientation.signs 1 0x7283) = box12112_20_gram386_run0 :=
  box12112_20_gram386_run0_eq

private def box12112_20_gram386_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram386_run0 0 0 2 3 (72657237722502) false).map Grid.toRows)
private def box12112_20_gram386_left : Option (Grid 12) := box12112_20_gram386_leftRows.map Grid.ofRows
private theorem box12112_20_gram386_left_eq : splitChild? row12112Orientation.signs box12112_20_gram386_run0 0 0 2 3 (72657237722502) false = box12112_20_gram386_left := by decide +kernel

private def box12112_20_gram386_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram386_run0 0 0 2 3 (72657237722502) true).map Grid.toRows)
private def box12112_20_gram386_right : Option (Grid 12) := box12112_20_gram386_rightRows.map Grid.ofRows
private theorem box12112_20_gram386_right_eq : splitChild? row12112Orientation.signs box12112_20_gram386_run0 0 0 2 3 (72657237722502) true = box12112_20_gram386_right := by decide +kernel

private def box12112_20_gram387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram386_left.bind (run row12112Orientation.signs 15 0xb16592835182936251325120421072835062865265328132603292712130))).map Grid.toRows)
private def box12112_20_gram387_run0 : Option (Grid 12) := box12112_20_gram387_run0Rows.map Grid.ofRows
private theorem box12112_20_gram387_run0_eq : (box12112_20_gram386_left.bind (run row12112Orientation.signs 15 0xb16592835182936251325120421072835062865265328132603292712130)) = box12112_20_gram387_run0 := by decide +kernel

private theorem box12112_20_gram387_run : box12112_20_gram386_left.bind (run row12112Orientation.signs 15 0xb16592835182936251325120421072835062865265328132603292712130) = box12112_20_gram387_run0 :=
  box12112_20_gram387_run0_eq

private def box12112_20_gram387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram387_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram387_left : Option (Grid 12) := box12112_20_gram387_leftRows.map Grid.ofRows
private theorem box12112_20_gram387_left_eq : splitChild? row12112Orientation.signs box12112_20_gram387_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram387_left := by decide +kernel

private def box12112_20_gram387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram387_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram387_right : Option (Grid 12) := box12112_20_gram387_rightRows.map Grid.ofRows
private theorem box12112_20_gram387_right_eq : splitChild? row12112Orientation.signs box12112_20_gram387_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram387_right := by decide +kernel

private def box12112_20_gram388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram387_left.bind (run row12112Orientation.signs 2 0x61326032))).map Grid.toRows)
private def box12112_20_gram388_run0 : Option (Grid 12) := box12112_20_gram388_run0Rows.map Grid.ofRows
private theorem box12112_20_gram388_run0_eq : (box12112_20_gram387_left.bind (run row12112Orientation.signs 2 0x61326032)) = box12112_20_gram388_run0 := by decide +kernel

private theorem box12112_20_gram388_run : box12112_20_gram387_left.bind (run row12112Orientation.signs 2 0x61326032) = box12112_20_gram388_run0 :=
  box12112_20_gram388_run0_eq

private def box12112_20_gram388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram388_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram388_left : Option (Grid 12) := box12112_20_gram388_leftRows.map Grid.ofRows
private theorem box12112_20_gram388_left_eq : splitChild? row12112Orientation.signs box12112_20_gram388_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram388_left := by decide +kernel

private def box12112_20_gram388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram388_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram388_right : Option (Grid 12) := box12112_20_gram388_rightRows.map Grid.ofRows
private theorem box12112_20_gram388_right_eq : splitChild? row12112Orientation.signs box12112_20_gram388_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram388_right := by decide +kernel

private def box12112_20_gram389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram388_left.bind (run row12112Orientation.signs 11 0x63216194648084914031918243819286863281328032))).map Grid.toRows)
private def box12112_20_gram389_run0 : Option (Grid 12) := box12112_20_gram389_run0Rows.map Grid.ofRows
private theorem box12112_20_gram389_run0_eq : (box12112_20_gram388_left.bind (run row12112Orientation.signs 11 0x63216194648084914031918243819286863281328032)) = box12112_20_gram389_run0 := by decide +kernel

private theorem box12112_20_gram389_run : box12112_20_gram388_left.bind (run row12112Orientation.signs 11 0x63216194648084914031918243819286863281328032) = box12112_20_gram389_run0 :=
  box12112_20_gram389_run0_eq

def box12112_20_gram389 : Tree 12 := .close 11 0x63216194648084914031918243819286863281328032
private theorem box12112_20_gram389_checked : box12112_20_gram389.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram388_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram389_run (by decide +kernel)

private def box12112_20_gram390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram388_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132))).map Grid.toRows)
private def box12112_20_gram390_run0 : Option (Grid 12) := box12112_20_gram390_run0Rows.map Grid.ofRows
private theorem box12112_20_gram390_run0_eq : (box12112_20_gram388_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132)) = box12112_20_gram390_run0 := by decide +kernel

private theorem box12112_20_gram390_run : box12112_20_gram388_right.bind (run row12112Orientation.signs 17 0x61949184645354824381425184215496428595639582658253829182518286328132) = box12112_20_gram390_run0 :=
  box12112_20_gram390_run0_eq

def box12112_20_gram390 : Tree 12 := .close 17 0x61949184645354824381425184215496428595639582658253829182518286328132
private theorem box12112_20_gram390_checked : box12112_20_gram390.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram388_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram390_run (by decide +kernel)

def box12112_20_gram388 : Tree 12 := .split 2 0x61326032 2 8 (-81674856769581) box12112_20_gram389 box12112_20_gram390
private theorem box12112_20_gram388_checked : box12112_20_gram388.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram387_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram388_run box12112_20_gram388_left_eq box12112_20_gram388_right_eq box12112_20_gram389_checked box12112_20_gram390_checked

private def box12112_20_gram391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram387_right.bind (run row12112Orientation.signs 32 0xb1a5a194a9829182b532b132a821b38753869286a19486b3b873b263816391826532a251b38753869286a194b87386739182b832b387928676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132))).map Grid.toRows)
private def box12112_20_gram391_run0 : Option (Grid 12) := box12112_20_gram391_run0Rows.map Grid.ofRows
private theorem box12112_20_gram391_run0_eq : (box12112_20_gram387_right.bind (run row12112Orientation.signs 32 0xb1a5a194a9829182b532b132a821b38753869286a19486b3b873b263816391826532a251b38753869286a194b87386739182b832b387928676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132)) = box12112_20_gram391_run0 := by decide +kernel

private def box12112_20_gram391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram391_run0.bind (run row12112Orientation.signs 21 0xb1a5a194a9829182b532b132a821b38753869286a19486b3b873b263816391826532a251b38753869286))).map Grid.toRows)
private def box12112_20_gram391_run32 : Option (Grid 12) := box12112_20_gram391_run32Rows.map Grid.ofRows
private theorem box12112_20_gram391_run32_eq : (box12112_20_gram391_run0.bind (run row12112Orientation.signs 21 0xb1a5a194a9829182b532b132a821b38753869286a19486b3b873b263816391826532a251b38753869286)) = box12112_20_gram391_run32 := by decide +kernel

private theorem box12112_20_gram391_run : box12112_20_gram387_right.bind (run row12112Orientation.signs 53 0xb1a5a194a9829182b532b132a821b38753869286a19486b3b873b263816391826532a251b38753869286a194b87386739182b832b387928676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132) = box12112_20_gram391_run32 :=
  run_from_eq row12112Orientation.signs 32 21 0xb1a5a194a9829182b532b132a821b38753869286a19486b3b873b263816391826532a251b38753869286a194b87386739182b832b387928676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132 box12112_20_gram391_run0_eq (box12112_20_gram391_run32_eq)

def box12112_20_gram391 : Tree 12 := .close 53 0xb1a5a194a9829182b532b132a821b38753869286a19486b3b873b263816391826532a251b38753869286a194b87386739182b832b387928676b3b8738673b863b263b38776b3b873b863b387b873b863b387b873b863b387b873b863b372b2767683b263863265326132
private theorem box12112_20_gram391_checked : box12112_20_gram391.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram387_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram391_run (by decide +kernel)

def box12112_20_gram387 : Tree 12 := .split 15 0xb16592835182936251325120421072835062865265328132603292712130 3 6 (-41812760623445) box12112_20_gram388 box12112_20_gram391
private theorem box12112_20_gram387_checked : box12112_20_gram387.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram386_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram387_run box12112_20_gram387_left_eq box12112_20_gram387_right_eq box12112_20_gram388_checked box12112_20_gram391_checked

private def box12112_20_gram392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram386_right.bind (run row12112Orientation.signs 6 0x865265327032421072832130))).map Grid.toRows)
private def box12112_20_gram392_run0 : Option (Grid 12) := box12112_20_gram392_run0Rows.map Grid.ofRows
private theorem box12112_20_gram392_run0_eq : (box12112_20_gram386_right.bind (run row12112Orientation.signs 6 0x865265327032421072832130)) = box12112_20_gram392_run0 := by decide +kernel

private theorem box12112_20_gram392_run : box12112_20_gram386_right.bind (run row12112Orientation.signs 6 0x865265327032421072832130) = box12112_20_gram392_run0 :=
  box12112_20_gram392_run0_eq

private def box12112_20_gram392_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram392_run0 0 0 3 6 (-41812760623445) false).map Grid.toRows)
private def box12112_20_gram392_left : Option (Grid 12) := box12112_20_gram392_leftRows.map Grid.ofRows
private theorem box12112_20_gram392_left_eq : splitChild? row12112Orientation.signs box12112_20_gram392_run0 0 0 3 6 (-41812760623445) false = box12112_20_gram392_left := by decide +kernel

private def box12112_20_gram392_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram392_run0 0 0 3 6 (-41812760623445) true).map Grid.toRows)
private def box12112_20_gram392_right : Option (Grid 12) := box12112_20_gram392_rightRows.map Grid.ofRows
private theorem box12112_20_gram392_right_eq : splitChild? row12112Orientation.signs box12112_20_gram392_run0 0 0 3 6 (-41812760623445) true = box12112_20_gram392_right := by decide +kernel

private def box12112_20_gram393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram392_left.bind (run row12112Orientation.signs 1 0x6132))).map Grid.toRows)
private def box12112_20_gram393_run0 : Option (Grid 12) := box12112_20_gram393_run0Rows.map Grid.ofRows
private theorem box12112_20_gram393_run0_eq : (box12112_20_gram392_left.bind (run row12112Orientation.signs 1 0x6132)) = box12112_20_gram393_run0 := by decide +kernel

private theorem box12112_20_gram393_run : box12112_20_gram392_left.bind (run row12112Orientation.signs 1 0x6132) = box12112_20_gram393_run0 :=
  box12112_20_gram393_run0_eq

private def box12112_20_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram393_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram393_left : Option (Grid 12) := box12112_20_gram393_leftRows.map Grid.ofRows
private theorem box12112_20_gram393_left_eq : splitChild? row12112Orientation.signs box12112_20_gram393_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram393_left := by decide +kernel

private def box12112_20_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram393_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram393_right : Option (Grid 12) := box12112_20_gram393_rightRows.map Grid.ofRows
private theorem box12112_20_gram393_right_eq : splitChild? row12112Orientation.signs box12112_20_gram393_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram393_right := by decide +kernel

private def box12112_20_gram394_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram393_left.bind (run row12112Orientation.signs 13 0x3261619881968692918292716198928672837183918286328132))).map Grid.toRows)
private def box12112_20_gram394_run0 : Option (Grid 12) := box12112_20_gram394_run0Rows.map Grid.ofRows
private theorem box12112_20_gram394_run0_eq : (box12112_20_gram393_left.bind (run row12112Orientation.signs 13 0x3261619881968692918292716198928672837183918286328132)) = box12112_20_gram394_run0 := by decide +kernel

private theorem box12112_20_gram394_run : box12112_20_gram393_left.bind (run row12112Orientation.signs 13 0x3261619881968692918292716198928672837183918286328132) = box12112_20_gram394_run0 :=
  box12112_20_gram394_run0_eq

def box12112_20_gram394 : Tree 12 := .close 13 0x3261619881968692918292716198928672837183918286328132
private theorem box12112_20_gram394_checked : box12112_20_gram394.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram393_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram394_run (by decide +kernel)

private def box12112_20_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram393_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132))).map Grid.toRows)
private def box12112_20_gram395_run0 : Option (Grid 12) := box12112_20_gram395_run0Rows.map Grid.ofRows
private theorem box12112_20_gram395_run0_eq : (box12112_20_gram393_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132)) = box12112_20_gram395_run0 := by decide +kernel

private theorem box12112_20_gram395_run : box12112_20_gram393_right.bind (run row12112Orientation.signs 7 0x9184918284219286428586328132) = box12112_20_gram395_run0 :=
  box12112_20_gram395_run0_eq

def box12112_20_gram395 : Tree 12 := .close 7 0x9184918284219286428586328132
private theorem box12112_20_gram395_checked : box12112_20_gram395.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram393_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram395_run (by decide +kernel)

def box12112_20_gram393 : Tree 12 := .split 1 0x6132 2 8 (-81674856769581) box12112_20_gram394 box12112_20_gram395
private theorem box12112_20_gram393_checked : box12112_20_gram393.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram392_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram393_run box12112_20_gram393_left_eq box12112_20_gram393_right_eq box12112_20_gram394_checked box12112_20_gram395_checked

private def box12112_20_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram392_right.bind (run row12112Orientation.signs 4 0x9271865265326032))).map Grid.toRows)
private def box12112_20_gram396_run0 : Option (Grid 12) := box12112_20_gram396_run0Rows.map Grid.ofRows
private theorem box12112_20_gram396_run0_eq : (box12112_20_gram392_right.bind (run row12112Orientation.signs 4 0x9271865265326032)) = box12112_20_gram396_run0 := by decide +kernel

private theorem box12112_20_gram396_run : box12112_20_gram392_right.bind (run row12112Orientation.signs 4 0x9271865265326032) = box12112_20_gram396_run0 :=
  box12112_20_gram396_run0_eq

private def box12112_20_gram396_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram396_run0 0 0 2 8 (-81674856769581) false).map Grid.toRows)
private def box12112_20_gram396_left : Option (Grid 12) := box12112_20_gram396_leftRows.map Grid.ofRows
private theorem box12112_20_gram396_left_eq : splitChild? row12112Orientation.signs box12112_20_gram396_run0 0 0 2 8 (-81674856769581) false = box12112_20_gram396_left := by decide +kernel

private def box12112_20_gram396_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram396_run0 0 0 2 8 (-81674856769581) true).map Grid.toRows)
private def box12112_20_gram396_right : Option (Grid 12) := box12112_20_gram396_rightRows.map Grid.ofRows
private theorem box12112_20_gram396_right_eq : splitChild? row12112Orientation.signs box12112_20_gram396_run0 0 0 2 8 (-81674856769581) true = box12112_20_gram396_right := by decide +kernel

private def box12112_20_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram396_left.bind (run row12112Orientation.signs 19 0x6321619464838491439186909182908293629062927190719021928671839182863281328032))).map Grid.toRows)
private def box12112_20_gram397_run0 : Option (Grid 12) := box12112_20_gram397_run0Rows.map Grid.ofRows
private theorem box12112_20_gram397_run0_eq : (box12112_20_gram396_left.bind (run row12112Orientation.signs 19 0x6321619464838491439186909182908293629062927190719021928671839182863281328032)) = box12112_20_gram397_run0 := by decide +kernel

private theorem box12112_20_gram397_run : box12112_20_gram396_left.bind (run row12112Orientation.signs 19 0x6321619464838491439186909182908293629062927190719021928671839182863281328032) = box12112_20_gram397_run0 :=
  box12112_20_gram397_run0_eq

def box12112_20_gram397 : Tree 12 := .close 19 0x6321619464838491439186909182908293629062927190719021928671839182863281328032
private theorem box12112_20_gram397_checked : box12112_20_gram397.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram396_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram397_run (by decide +kernel)

private def box12112_20_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram396_right.bind (run row12112Orientation.signs 5 0x81949182842142858132))).map Grid.toRows)
private def box12112_20_gram398_run0 : Option (Grid 12) := box12112_20_gram398_run0Rows.map Grid.ofRows
private theorem box12112_20_gram398_run0_eq : (box12112_20_gram396_right.bind (run row12112Orientation.signs 5 0x81949182842142858132)) = box12112_20_gram398_run0 := by decide +kernel

private theorem box12112_20_gram398_run : box12112_20_gram396_right.bind (run row12112Orientation.signs 5 0x81949182842142858132) = box12112_20_gram398_run0 :=
  box12112_20_gram398_run0_eq

def box12112_20_gram398 : Tree 12 := .close 5 0x81949182842142858132
private theorem box12112_20_gram398_checked : box12112_20_gram398.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram396_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram398_run (by decide +kernel)

def box12112_20_gram396 : Tree 12 := .split 4 0x9271865265326032 2 8 (-81674856769581) box12112_20_gram397 box12112_20_gram398
private theorem box12112_20_gram396_checked : box12112_20_gram396.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram392_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram396_run box12112_20_gram396_left_eq box12112_20_gram396_right_eq box12112_20_gram397_checked box12112_20_gram398_checked

def box12112_20_gram392 : Tree 12 := .split 6 0x865265327032421072832130 3 6 (-41812760623445) box12112_20_gram393 box12112_20_gram396
private theorem box12112_20_gram392_checked : box12112_20_gram392.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram386_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram392_run box12112_20_gram392_left_eq box12112_20_gram392_right_eq box12112_20_gram393_checked box12112_20_gram396_checked

def box12112_20_gram386 : Tree 12 := .split 1 0x7283 2 3 (72657237722502) box12112_20_gram387 box12112_20_gram392
private theorem box12112_20_gram386_checked : box12112_20_gram386.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram372_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram386_run box12112_20_gram386_left_eq box12112_20_gram386_right_eq box12112_20_gram387_checked box12112_20_gram392_checked

def box12112_20_gram372 : Tree 12 := .split 3 0x613072636032 2 8 (-93128684350647) box12112_20_gram373 box12112_20_gram386
private theorem box12112_20_gram372_checked : box12112_20_gram372.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram356_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram372_run box12112_20_gram372_left_eq box12112_20_gram372_right_eq box12112_20_gram373_checked box12112_20_gram386_checked

def box12112_20_gram356 : Tree 12 := .split 0 0x0 3 6 (-53692747327481) box12112_20_gram357 box12112_20_gram372
theorem box12112_20_gram356_checked : box12112_20_gram356.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram330_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram356_run box12112_20_gram356_left_eq box12112_20_gram356_right_eq box12112_20_gram357_checked box12112_20_gram372_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
