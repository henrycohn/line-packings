module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23658 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23658_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23658Pattern row23658Cuts (203787883138514, 205265626766245)))).map Grid.toRows)
private def box23658_0_start : Option (Grid 12) := box23658_0_startRows.map Grid.ofRows
private theorem box23658_0_start_eq : (some (angleStart row23658Pattern row23658Cuts (203787883138514, 205265626766245))) = box23658_0_start := by decide +kernel

private def box23658_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_0_start.bind (run row23658Orientation.signs 6 0x213032102160924021303210))).map Grid.toRows)
private def box23658_0_gram0_run0 : Option (Grid 12) := box23658_0_gram0_run0Rows.map Grid.ofRows
private theorem box23658_0_gram0_run0_eq : (box23658_0_start.bind (run row23658Orientation.signs 6 0x213032102160924021303210)) = box23658_0_gram0_run0 := by decide +kernel

private theorem box23658_0_gram0_run : box23658_0_start.bind (run row23658Orientation.signs 6 0x213032102160924021303210) = box23658_0_gram0_run0 :=
  box23658_0_gram0_run0_eq

private def box23658_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_0_gram0_run0 0 0 1 11 (119914034469940) false).map Grid.toRows)
private def box23658_0_gram0_left : Option (Grid 12) := box23658_0_gram0_leftRows.map Grid.ofRows
private theorem box23658_0_gram0_left_eq : splitChild? row23658Orientation.signs box23658_0_gram0_run0 0 0 1 11 (119914034469940) false = box23658_0_gram0_left := by decide +kernel

private def box23658_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_0_gram0_run0 0 0 1 11 (119914034469940) true).map Grid.toRows)
private def box23658_0_gram0_right : Option (Grid 12) := box23658_0_gram0_rightRows.map Grid.ofRows
private theorem box23658_0_gram0_right_eq : splitChild? row23658Orientation.signs box23658_0_gram0_run0 0 0 1 11 (119914034469940) true = box23658_0_gram0_right := by decide +kernel

private def box23658_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_0_gram0_left.bind (run row23658Orientation.signs 32 0x94a797a497539562753273519460924094a75396926597a497539562635275327351924094a75396926597a4956263524061649094609240321094a7539664b5926597a49562635254b140616490946092402130321094a7539664b5926597a495626352b15254b16490946092402130321094a764b5926597a49562b152b62194602130321064b521b59265956254b1b621))).map Grid.toRows)
private def box23658_0_gram1_run0 : Option (Grid 12) := box23658_0_gram1_run0Rows.map Grid.ofRows
private theorem box23658_0_gram1_run0_eq : (box23658_0_gram0_left.bind (run row23658Orientation.signs 32 0x94a797a497539562753273519460924094a75396926597a497539562635275327351924094a75396926597a4956263524061649094609240321094a7539664b5926597a49562635254b140616490946092402130321094a7539664b5926597a495626352b15254b16490946092402130321094a764b5926597a49562b152b62194602130321064b521b59265956254b1b621)) = box23658_0_gram1_run0 := by decide +kernel

private def box23658_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_0_gram1_run0.bind (run row23658Orientation.signs 32 0x94a797a497539562753273519460924094a75396926597a497539562635275327351924094a75396926597a4956263524061649094609240321094a7539664b5926597a49562635254b14061649094609240))).map Grid.toRows)
private def box23658_0_gram1_run32 : Option (Grid 12) := box23658_0_gram1_run32Rows.map Grid.ofRows
private theorem box23658_0_gram1_run32_eq : (box23658_0_gram1_run0.bind (run row23658Orientation.signs 32 0x94a797a497539562753273519460924094a75396926597a497539562635275327351924094a75396926597a4956263524061649094609240321094a7539664b5926597a49562635254b14061649094609240)) = box23658_0_gram1_run32 := by decide +kernel

private def box23658_0_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_0_gram1_run32.bind (run row23658Orientation.signs 9 0x94a797a497539562753273519460924094a7))).map Grid.toRows)
private def box23658_0_gram1_run64 : Option (Grid 12) := box23658_0_gram1_run64Rows.map Grid.ofRows
private theorem box23658_0_gram1_run64_eq : (box23658_0_gram1_run32.bind (run row23658Orientation.signs 9 0x94a797a497539562753273519460924094a7)) = box23658_0_gram1_run64 := by decide +kernel

private theorem box23658_0_gram1_run : box23658_0_gram0_left.bind (run row23658Orientation.signs 73 0x94a797a497539562753273519460924094a75396926597a497539562635275327351924094a75396926597a4956263524061649094609240321094a7539664b5926597a49562635254b140616490946092402130321094a7539664b5926597a495626352b15254b16490946092402130321094a764b5926597a49562b152b62194602130321064b521b59265956254b1b621) = box23658_0_gram1_run64 :=
  run_from_eq row23658Orientation.signs 32 41 0x94a797a497539562753273519460924094a75396926597a497539562635275327351924094a75396926597a4956263524061649094609240321094a7539664b5926597a49562635254b140616490946092402130321094a7539664b5926597a495626352b15254b16490946092402130321094a764b5926597a49562b152b62194602130321064b521b59265956254b1b621 box23658_0_gram1_run0_eq (run_from_eq row23658Orientation.signs 32 9 0x94a797a497539562753273519460924094a75396926597a497539562635275327351924094a75396926597a4956263524061649094609240321094a7539664b5926597a49562635254b14061649094609240 box23658_0_gram1_run32_eq (box23658_0_gram1_run64_eq))

def box23658_0_gram1 : Tree 12 := .close 73 0x94a797a497539562753273519460924094a75396926597a497539562635275327351924094a75396926597a4956263524061649094609240321094a7539664b5926597a49562635254b140616490946092402130321094a7539664b5926597a495626352b15254b16490946092402130321094a764b5926597a49562b152b62194602130321064b521b59265956254b1b621
private theorem box23658_0_gram1_checked : box23658_0_gram1.checkToFrom row23658Orientation.signs (fun _ => false) box23658_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box23658_0_gram1_run (by decide +kernel)

private def box23658_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_0_gram0_right.bind (run row23658Orientation.signs 32 0xa9749753945395627532543254b173514351924094a75396926597a4975395626352b142753254b173514051923150319460916021303210539664b561b59265956263526052b142543254b19231b62143215021916021303210926521b49562b14221303210926521b49562))).map Grid.toRows)
private def box23658_0_gram2_run0 : Option (Grid 12) := box23658_0_gram2_run0Rows.map Grid.ofRows
private theorem box23658_0_gram2_run0_eq : (box23658_0_gram0_right.bind (run row23658Orientation.signs 32 0xa9749753945395627532543254b173514351924094a75396926597a4975395626352b142753254b173514051923150319460916021303210539664b561b59265956263526052b142543254b19231b62143215021916021303210926521b49562b14221303210926521b49562)) = box23658_0_gram2_run0 := by decide +kernel

private def box23658_0_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_0_gram2_run0.bind (run row23658Orientation.signs 22 0xa9749753945395627532543254b173514351924094a75396926597a4975395626352b142753254b173514051))).map Grid.toRows)
private def box23658_0_gram2_run32 : Option (Grid 12) := box23658_0_gram2_run32Rows.map Grid.ofRows
private theorem box23658_0_gram2_run32_eq : (box23658_0_gram2_run0.bind (run row23658Orientation.signs 22 0xa9749753945395627532543254b173514351924094a75396926597a4975395626352b142753254b173514051)) = box23658_0_gram2_run32 := by decide +kernel

private theorem box23658_0_gram2_run : box23658_0_gram0_right.bind (run row23658Orientation.signs 54 0xa9749753945395627532543254b173514351924094a75396926597a4975395626352b142753254b173514051923150319460916021303210539664b561b59265956263526052b142543254b19231b62143215021916021303210926521b49562b14221303210926521b49562) = box23658_0_gram2_run32 :=
  run_from_eq row23658Orientation.signs 32 22 0xa9749753945395627532543254b173514351924094a75396926597a4975395626352b142753254b173514051923150319460916021303210539664b561b59265956263526052b142543254b19231b62143215021916021303210926521b49562b14221303210926521b49562 box23658_0_gram2_run0_eq (box23658_0_gram2_run32_eq)

def box23658_0_gram2 : Tree 12 := .close 54 0xa9749753945395627532543254b173514351924094a75396926597a4975395626352b142753254b173514051923150319460916021303210539664b561b59265956263526052b142543254b19231b62143215021916021303210926521b49562b14221303210926521b49562
private theorem box23658_0_gram2_checked : box23658_0_gram2.checkToFrom row23658Orientation.signs (fun _ => false) box23658_0_gram0_right = true :=
  Tree.checkToFrom_close_eq box23658_0_gram2_run (by decide +kernel)

def box23658_0_gram0 : Tree 12 := .split 6 0x213032102160924021303210 1 11 (119914034469940) box23658_0_gram1 box23658_0_gram2
private theorem box23658_0_gram0_checked : box23658_0_gram0.checkToFrom row23658Orientation.signs (fun _ => false) box23658_0_start = true :=
  Tree.checkToFrom_split_eq box23658_0_gram0_run box23658_0_gram0_left_eq box23658_0_gram0_right_eq box23658_0_gram1_checked box23658_0_gram2_checked

def box23658_0 : CoherenceTree 12 := .box box23658_0_gram0

theorem box23658_0_checked : box23658_0.withAngles row23658Pattern row23658Orientation.signs row23658Cuts
    (fun _ _ => false) (203787883138514, 205265626766245) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23658Pattern) (s := row23658Orientation.signs) (cuts := row23658Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 205265626766245)) (t := box23658_0_gram0)
    box23658_0_start_eq box23658_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
