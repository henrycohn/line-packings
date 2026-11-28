module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part124.Row27935Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27935 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27935_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27935Pattern row27935Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box27935_0_start : Option (Grid 12) := box27935_0_startRows.map Grid.ofRows
private theorem box27935_0_start_eq : (some (angleStart row27935Pattern row27935Cuts (203787883138514, 205265626766245))) = box27935_0_start := by decide +kernel

private def box27935_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_0_start.bind (run row27935Orientation.signs 31 0xa2919273527321903210917592732190321071989175957392739073715321902130739871983297917575b3927373b9719892b79185a18495b3b0939583))).map Grid.toRows)
private def box27935_0_gram0_run0 : Option (Grid 12) := box27935_0_gram0_run0Rows.map Grid.ofRows
private theorem box27935_0_gram0_run0_eq : (box27935_0_start.bind (run row27935Orientation.signs 31 0xa2919273527321903210917592732190321071989175957392739073715321902130739871983297917575b3927373b9719892b79185a18495b3b0939583)) = box27935_0_gram0_run0 := by decide +kernel

private theorem box27935_0_gram0_run : box27935_0_start.bind (run row27935Orientation.signs 31 0xa2919273527321903210917592732190321071989175957392739073715321902130739871983297917575b3927373b9719892b79185a18495b3b0939583) = box27935_0_gram0_run0 :=
  box27935_0_gram0_run0_eq

private def box27935_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_0_gram0_run0 0 0 1 7 (-109229391589482) false).map Grid.toRows)
private def box27935_0_gram0_left : Option (Grid 12) := box27935_0_gram0_leftRows.map Grid.ofRows
private theorem box27935_0_gram0_left_eq : splitChild? row27935Orientation.signs box27935_0_gram0_run0 0 0 1 7 (-109229391589482) false = box27935_0_gram0_left := by decide +kernel

private def box27935_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27935Orientation.signs box27935_0_gram0_run0 0 0 1 7 (-109229391589482) true).map Grid.toRows)
private def box27935_0_gram0_right : Option (Grid 12) := box27935_0_gram0_rightRows.map Grid.ofRows
private theorem box27935_0_gram0_right_eq : splitChild? row27935Orientation.signs box27935_0_gram0_run0 0 0 1 7 (-109229391589482) true = box27935_0_gram0_right := by decide +kernel

private def box27935_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_0_gram0_left.bind (run row27935Orientation.signs 12 0x327575b352735372537152a6a58475b37153547153717531))).map Grid.toRows)
private def box27935_0_gram1_run0 : Option (Grid 12) := box27935_0_gram1_run0Rows.map Grid.ofRows
private theorem box27935_0_gram1_run0_eq : (box27935_0_gram0_left.bind (run row27935Orientation.signs 12 0x327575b352735372537152a6a58475b37153547153717531)) = box27935_0_gram1_run0 := by decide +kernel

private theorem box27935_0_gram1_run : box27935_0_gram0_left.bind (run row27935Orientation.signs 12 0x327575b352735372537152a6a58475b37153547153717531) = box27935_0_gram1_run0 :=
  box27935_0_gram1_run0_eq

def box27935_0_gram1 : Tree 12 := .close 12 0x327575b352735372537152a6a58475b37153547153717531
private theorem box27935_0_gram1_checked : box27935_0_gram1.checkToFrom row27935Orientation.signs (fun _ => false) box27935_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box27935_0_gram1_run (by decide +kernel)

private def box27935_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27935_0_gram0_right.bind (run row27935Orientation.signs 25 0x7532321021a952a6a265a584a174927352739173a562a791a291547132b021907198819752a6a5849173b073907354717031))).map Grid.toRows)
private def box27935_0_gram2_run0 : Option (Grid 12) := box27935_0_gram2_run0Rows.map Grid.ofRows
private theorem box27935_0_gram2_run0_eq : (box27935_0_gram0_right.bind (run row27935Orientation.signs 25 0x7532321021a952a6a265a584a174927352739173a562a791a291547132b021907198819752a6a5849173b073907354717031)) = box27935_0_gram2_run0 := by decide +kernel

private theorem box27935_0_gram2_run : box27935_0_gram0_right.bind (run row27935Orientation.signs 25 0x7532321021a952a6a265a584a174927352739173a562a791a291547132b021907198819752a6a5849173b073907354717031) = box27935_0_gram2_run0 :=
  box27935_0_gram2_run0_eq

def box27935_0_gram2 : Tree 12 := .close 25 0x7532321021a952a6a265a584a174927352739173a562a791a291547132b021907198819752a6a5849173b073907354717031
private theorem box27935_0_gram2_checked : box27935_0_gram2.checkToFrom row27935Orientation.signs (fun _ => false) box27935_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box27935_0_gram2_run (by decide +kernel)

def box27935_0_gram0 : Tree 12 := .split 31 0xa2919273527321903210917592732190321071989175957392739073715321902130739871983297917575b3927373b9719892b79185a18495b3b0939583 1 7 (-109229391589482) box27935_0_gram1 box27935_0_gram2
private theorem box27935_0_gram0_checked : box27935_0_gram0.checkToFrom row27935Orientation.signs (fun _ => false) box27935_0_start = true :=
  Tree.checkToFrom_split_eq box27935_0_gram0_run box27935_0_gram0_left_eq box27935_0_gram0_right_eq box27935_0_gram1_checked box27935_0_gram2_checked

def box27935_0 : CoherenceTree 12 := .box box27935_0_gram0

theorem box27935_0_checked : box27935_0.withAngles row27935Pattern row27935Orientation.signs row27935Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27935Pattern) (s := row27935Orientation.signs) (cuts := row27935Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box27935_0_gram0)
    box27935_0_start_eq box27935_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
