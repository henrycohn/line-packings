module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part92.Row23658Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23658 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23658_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23658Pattern row23658Cuts (205265626766245, 206004498580110)))).map Grid.toRows)
private def box23658_1_start : Option (Grid 12) := box23658_1_startRows.map Grid.ofRows
private theorem box23658_1_start_eq : (some (angleStart row23658Pattern row23658Cuts (205265626766245, 206004498580110))) = box23658_1_start := by decide +kernel

private def box23658_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_1_start.bind (run row23658Orientation.signs 15 0xb15253712130321073859265956221303210213032102160924021303210))).map Grid.toRows)
private def box23658_1_gram0_run0 : Option (Grid 12) := box23658_1_gram0_run0Rows.map Grid.ofRows
private theorem box23658_1_gram0_run0_eq : (box23658_1_start.bind (run row23658Orientation.signs 15 0xb15253712130321073859265956221303210213032102160924021303210)) = box23658_1_gram0_run0 := by decide +kernel

private theorem box23658_1_gram0_run : box23658_1_start.bind (run row23658Orientation.signs 15 0xb15253712130321073859265956221303210213032102160924021303210) = box23658_1_gram0_run0 :=
  box23658_1_gram0_run0_eq

private def box23658_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_1_gram0_run0 0 0 1 11 (126186113873803) false).map Grid.toRows)
private def box23658_1_gram0_left : Option (Grid 12) := box23658_1_gram0_leftRows.map Grid.ofRows
private theorem box23658_1_gram0_left_eq : splitChild? row23658Orientation.signs box23658_1_gram0_run0 0 0 1 11 (126186113873803) false = box23658_1_gram0_left := by decide +kernel

private def box23658_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23658Orientation.signs box23658_1_gram0_run0 0 0 1 11 (126186113873803) true).map Grid.toRows)
private def box23658_1_gram0_right : Option (Grid 12) := box23658_1_gram0_rightRows.map Grid.ofRows
private theorem box23658_1_gram0_right_eq : splitChild? row23658Orientation.signs box23658_1_gram0_run0 0 0 1 11 (126186113873803) true = box23658_1_gram0_right := by decide +kernel

private def box23658_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_1_gram0_left.bind (run row23658Orientation.signs 32 0x74a994a797a497539562753273519460924094a7539664b5926597a4956263526052543254b140615031642143216490946092402130321094a7539664b5926597a495626352b15261526052b621502194602130321064b521b59265956254b1b621))).map Grid.toRows)
private def box23658_1_gram1_run0 : Option (Grid 12) := box23658_1_gram1_run0Rows.map Grid.ofRows
private theorem box23658_1_gram1_run0_eq : (box23658_1_gram0_left.bind (run row23658Orientation.signs 32 0x74a994a797a497539562753273519460924094a7539664b5926597a4956263526052543254b140615031642143216490946092402130321094a7539664b5926597a495626352b15261526052b621502194602130321064b521b59265956254b1b621)) = box23658_1_gram1_run0 := by decide +kernel

private def box23658_1_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_1_gram1_run0.bind (run row23658Orientation.signs 17 0x74a994a797a497539562753273519460924094a7539664b5926597a4956263526052))).map Grid.toRows)
private def box23658_1_gram1_run32 : Option (Grid 12) := box23658_1_gram1_run32Rows.map Grid.ofRows
private theorem box23658_1_gram1_run32_eq : (box23658_1_gram1_run0.bind (run row23658Orientation.signs 17 0x74a994a797a497539562753273519460924094a7539664b5926597a4956263526052)) = box23658_1_gram1_run32 := by decide +kernel

private theorem box23658_1_gram1_run : box23658_1_gram0_left.bind (run row23658Orientation.signs 49 0x74a994a797a497539562753273519460924094a7539664b5926597a4956263526052543254b140615031642143216490946092402130321094a7539664b5926597a495626352b15261526052b621502194602130321064b521b59265956254b1b621) = box23658_1_gram1_run32 :=
  run_from_eq row23658Orientation.signs 32 17 0x74a994a797a497539562753273519460924094a7539664b5926597a4956263526052543254b140615031642143216490946092402130321094a7539664b5926597a495626352b15261526052b621502194602130321064b521b59265956254b1b621 box23658_1_gram1_run0_eq (box23658_1_gram1_run32_eq)

def box23658_1_gram1 : Tree 12 := .close 49 0x74a994a797a497539562753273519460924094a7539664b5926597a4956263526052543254b140615031642143216490946092402130321094a7539664b5926597a495626352b15261526052b621502194602130321064b521b59265956254b1b621
private theorem box23658_1_gram1_checked : box23658_1_gram1.checkToFrom row23658Orientation.signs (fun _ => false) box23658_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box23658_1_gram1_run (by decide +kernel)

private def box23658_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_1_gram0_right.bind (run row23658Orientation.signs 32 0xa395a375a574a5b3a593a543a3b2a37295627532543254b1b351735143513251a54154319231432191602130321053969265a1b29562635261526052b14254b1923150219160213032105396926521b4635261526052b14250212130321021b49562))).map Grid.toRows)
private def box23658_1_gram2_run0 : Option (Grid 12) := box23658_1_gram2_run0Rows.map Grid.ofRows
private theorem box23658_1_gram2_run0_eq : (box23658_1_gram0_right.bind (run row23658Orientation.signs 32 0xa395a375a574a5b3a593a543a3b2a37295627532543254b1b351735143513251a54154319231432191602130321053969265a1b29562635261526052b14254b1923150219160213032105396926521b4635261526052b14250212130321021b49562)) = box23658_1_gram2_run0 := by decide +kernel

private def box23658_1_gram2_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23658_1_gram2_run0.bind (run row23658Orientation.signs 17 0xa395a375a574a5b3a593a543a3b2a37295627532543254b1b351735143513251a541))).map Grid.toRows)
private def box23658_1_gram2_run32 : Option (Grid 12) := box23658_1_gram2_run32Rows.map Grid.ofRows
private theorem box23658_1_gram2_run32_eq : (box23658_1_gram2_run0.bind (run row23658Orientation.signs 17 0xa395a375a574a5b3a593a543a3b2a37295627532543254b1b351735143513251a541)) = box23658_1_gram2_run32 := by decide +kernel

private theorem box23658_1_gram2_run : box23658_1_gram0_right.bind (run row23658Orientation.signs 49 0xa395a375a574a5b3a593a543a3b2a37295627532543254b1b351735143513251a54154319231432191602130321053969265a1b29562635261526052b14254b1923150219160213032105396926521b4635261526052b14250212130321021b49562) = box23658_1_gram2_run32 :=
  run_from_eq row23658Orientation.signs 32 17 0xa395a375a574a5b3a593a543a3b2a37295627532543254b1b351735143513251a54154319231432191602130321053969265a1b29562635261526052b14254b1923150219160213032105396926521b4635261526052b14250212130321021b49562 box23658_1_gram2_run0_eq (box23658_1_gram2_run32_eq)

def box23658_1_gram2 : Tree 12 := .close 49 0xa395a375a574a5b3a593a543a3b2a37295627532543254b1b351735143513251a54154319231432191602130321053969265a1b29562635261526052b14254b1923150219160213032105396926521b4635261526052b14250212130321021b49562
private theorem box23658_1_gram2_checked : box23658_1_gram2.checkToFrom row23658Orientation.signs (fun _ => false) box23658_1_gram0_right = true :=
  Tree.checkToFrom_close_eq box23658_1_gram2_run (by decide +kernel)

def box23658_1_gram0 : Tree 12 := .split 15 0xb15253712130321073859265956221303210213032102160924021303210 1 11 (126186113873803) box23658_1_gram1 box23658_1_gram2
private theorem box23658_1_gram0_checked : box23658_1_gram0.checkToFrom row23658Orientation.signs (fun _ => false) box23658_1_start = true :=
  Tree.checkToFrom_split_eq box23658_1_gram0_run box23658_1_gram0_left_eq box23658_1_gram0_right_eq box23658_1_gram1_checked box23658_1_gram2_checked

def box23658_1 : CoherenceTree 12 := .box box23658_1_gram0

theorem box23658_1_checked : box23658_1.withAngles row23658Pattern row23658Orientation.signs row23658Cuts
    (fun _ _ => false) (205265626766245, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23658Pattern) (s := row23658Orientation.signs) (cuts := row23658Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 206004498580110)) (t := box23658_1_gram0)
    box23658_1_start_eq box23658_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
