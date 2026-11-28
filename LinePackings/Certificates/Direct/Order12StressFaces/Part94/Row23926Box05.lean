module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (206373934487043, 206743370393976)))).map Grid.toRows)
private def box23926_5_start : Option (Grid 12) := box23926_5_startRows.map Grid.ofRows
private theorem box23926_5_start_eq : (some (angleStart row23926Pattern row23926Cuts (206373934487043, 206743370393976))) = box23926_5_start := by decide +kernel

private def box23926_5_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_start.bind (run row23926Orientation.signs 11 0x2130321050212130321042b6b0624061216021303210))).map Grid.toRows)
private def box23926_5_gram0_run0 : Option (Grid 12) := box23926_5_gram0_run0Rows.map Grid.ofRows
private theorem box23926_5_gram0_run0_eq : (box23926_5_start.bind (run row23926Orientation.signs 11 0x2130321050212130321042b6b0624061216021303210)) = box23926_5_gram0_run0 := by decide +kernel

private theorem box23926_5_gram0_run : box23926_5_start.bind (run row23926Orientation.signs 11 0x2130321050212130321042b6b0624061216021303210) = box23926_5_gram0_run0 :=
  box23926_5_gram0_run0_eq

private def box23926_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_5_gram0_run0 0 0 0 5 (166750028268031) false).map Grid.toRows)
private def box23926_5_gram0_left : Option (Grid 12) := box23926_5_gram0_leftRows.map Grid.ofRows
private theorem box23926_5_gram0_left_eq : splitChild? row23926Orientation.signs box23926_5_gram0_run0 0 0 0 5 (166750028268031) false = box23926_5_gram0_left := by decide +kernel

private def box23926_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_5_gram0_run0 0 0 0 5 (166750028268031) true).map Grid.toRows)
private def box23926_5_gram0_right : Option (Grid 12) := box23926_5_gram0_rightRows.map Grid.ofRows
private theorem box23926_5_gram0_right_eq : splitChild? row23926Orientation.signs box23926_5_gram0_run0 0 0 0 5 (166750028268031) true = box23926_5_gram0_right := by decide +kernel

private def box23926_5_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram0_left.bind (run row23926Orientation.signs 32 0x74a994a7978597a498636352753286b18631946074205320631032107385705386b2b1526152605242614061502164b042b0216021306120531032107385b052605270325021215021303210))).map Grid.toRows)
private def box23926_5_gram1_run0 : Option (Grid 12) := box23926_5_gram1_run0Rows.map Grid.ofRows
private theorem box23926_5_gram1_run0_eq : (box23926_5_gram0_left.bind (run row23926Orientation.signs 32 0x74a994a7978597a498636352753286b18631946074205320631032107385705386b2b1526152605242614061502164b042b0216021306120531032107385b052605270325021215021303210)) = box23926_5_gram1_run0 := by decide +kernel

private def box23926_5_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram1_run0.bind (run row23926Orientation.signs 6 0x74a994a7978597a498636352))).map Grid.toRows)
private def box23926_5_gram1_run32 : Option (Grid 12) := box23926_5_gram1_run32Rows.map Grid.ofRows
private theorem box23926_5_gram1_run32_eq : (box23926_5_gram1_run0.bind (run row23926Orientation.signs 6 0x74a994a7978597a498636352)) = box23926_5_gram1_run32 := by decide +kernel

private theorem box23926_5_gram1_run : box23926_5_gram0_left.bind (run row23926Orientation.signs 38 0x74a994a7978597a498636352753286b18631946074205320631032107385705386b2b1526152605242614061502164b042b0216021306120531032107385b052605270325021215021303210) = box23926_5_gram1_run32 :=
  run_from_eq row23926Orientation.signs 32 6 0x74a994a7978597a498636352753286b18631946074205320631032107385705386b2b1526152605242614061502164b042b0216021306120531032107385b052605270325021215021303210 box23926_5_gram1_run0_eq (box23926_5_gram1_run32_eq)

def box23926_5_gram1 : Tree 12 := .close 38 0x74a994a7978597a498636352753286b18631946074205320631032107385705386b2b1526152605242614061502164b042b0216021306120531032107385b052605270325021215021303210
private theorem box23926_5_gram1_checked : box23926_5_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_5_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_5_gram1_run (by decide +kernel)

private def box23926_5_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram0_right.bind (run row23926Orientation.signs 6 0x213032102130321021606052))).map Grid.toRows)
private def box23926_5_gram2_run0 : Option (Grid 12) := box23926_5_gram2_run0Rows.map Grid.ofRows
private theorem box23926_5_gram2_run0_eq : (box23926_5_gram0_right.bind (run row23926Orientation.signs 6 0x213032102130321021606052)) = box23926_5_gram2_run0 := by decide +kernel

private theorem box23926_5_gram2_run : box23926_5_gram0_right.bind (run row23926Orientation.signs 6 0x213032102130321021606052) = box23926_5_gram2_run0 :=
  box23926_5_gram2_run0_eq

private def box23926_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_5_gram2_run0 0 0 0 5 (186746699331003) false).map Grid.toRows)
private def box23926_5_gram2_left : Option (Grid 12) := box23926_5_gram2_leftRows.map Grid.ofRows
private theorem box23926_5_gram2_left_eq : splitChild? row23926Orientation.signs box23926_5_gram2_run0 0 0 0 5 (186746699331003) false = box23926_5_gram2_left := by decide +kernel

private def box23926_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_5_gram2_run0 0 0 0 5 (186746699331003) true).map Grid.toRows)
private def box23926_5_gram2_right : Option (Grid 12) := box23926_5_gram2_rightRows.map Grid.ofRows
private theorem box23926_5_gram2_right_eq : splitChild? row23926Orientation.signs box23926_5_gram2_run0 0 0 0 5 (186746699331003) true = box23926_5_gram2_right := by decide +kernel

private def box23926_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram2_left.bind (run row23926Orientation.signs 32 0x7062704242b0764074a994a770b497a49753b7327532406164b09460742074a973b861b5b76597a4975376b2b352b152b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321061b5b352b152406164b0b16021606150213032107385b052605221505310))).map Grid.toRows)
private def box23926_5_gram3_run0 : Option (Grid 12) := box23926_5_gram3_run0Rows.map Grid.ofRows
private theorem box23926_5_gram3_run0_eq : (box23926_5_gram2_left.bind (run row23926Orientation.signs 32 0x7062704242b0764074a994a770b497a49753b7327532406164b09460742074a973b861b5b76597a4975376b2b352b152b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321061b5b352b152406164b0b16021606150213032107385b052605221505310)) = box23926_5_gram3_run0 := by decide +kernel

private def box23926_5_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram3_run0.bind (run row23926Orientation.signs 27 0x7062704242b0764074a994a770b497a49753b7327532406164b09460742074a973b861b5b76597a4975376b2b352b152b73275324061))).map Grid.toRows)
private def box23926_5_gram3_run32 : Option (Grid 12) := box23926_5_gram3_run32Rows.map Grid.ofRows
private theorem box23926_5_gram3_run32_eq : (box23926_5_gram3_run0.bind (run row23926Orientation.signs 27 0x7062704242b0764074a994a770b497a49753b7327532406164b09460742074a973b861b5b76597a4975376b2b352b152b73275324061)) = box23926_5_gram3_run32 := by decide +kernel

private theorem box23926_5_gram3_run : box23926_5_gram2_left.bind (run row23926Orientation.signs 59 0x7062704242b0764074a994a770b497a49753b7327532406164b09460742074a973b861b5b76597a4975376b2b352b152b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321061b5b352b152406164b0b16021606150213032107385b052605221505310) = box23926_5_gram3_run32 :=
  run_from_eq row23926Orientation.signs 32 27 0x7062704242b0764074a994a770b497a49753b7327532406164b09460742074a973b861b5b76597a4975376b2b352b152b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321061b5b352b152406164b0b16021606150213032107385b052605221505310 box23926_5_gram3_run0_eq (box23926_5_gram3_run32_eq)

def box23926_5_gram3 : Tree 12 := .close 59 0x7062704242b0764074a994a770b497a49753b7327532406164b09460742074a973b861b5b76597a4975376b2b352b152b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321061b5b352b152406164b0b16021606150213032107385b052605221505310
private theorem box23926_5_gram3_checked : box23926_5_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box23926_5_gram3_run (by decide +kernel)

private def box23926_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram2_right.bind (run row23926Orientation.signs 17 0x54b2406164b042b07032406164b054602160321061b57385b152b052605221505310))).map Grid.toRows)
private def box23926_5_gram4_run0 : Option (Grid 12) := box23926_5_gram4_run0Rows.map Grid.ofRows
private theorem box23926_5_gram4_run0_eq : (box23926_5_gram2_right.bind (run row23926Orientation.signs 17 0x54b2406164b042b07032406164b054602160321061b57385b152b052605221505310)) = box23926_5_gram4_run0 := by decide +kernel

private theorem box23926_5_gram4_run : box23926_5_gram2_right.bind (run row23926Orientation.signs 17 0x54b2406164b042b07032406164b054602160321061b57385b152b052605221505310) = box23926_5_gram4_run0 :=
  box23926_5_gram4_run0_eq

private def box23926_5_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_5_gram4_run0 0 0 0 5 (196745034862489) false).map Grid.toRows)
private def box23926_5_gram4_left : Option (Grid 12) := box23926_5_gram4_leftRows.map Grid.ofRows
private theorem box23926_5_gram4_left_eq : splitChild? row23926Orientation.signs box23926_5_gram4_run0 0 0 0 5 (196745034862489) false = box23926_5_gram4_left := by decide +kernel

private def box23926_5_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_5_gram4_run0 0 0 0 5 (196745034862489) true).map Grid.toRows)
private def box23926_5_gram4_right : Option (Grid 12) := box23926_5_gram4_rightRows.map Grid.ofRows
private theorem box23926_5_gram4_right_eq : splitChild? row23926Orientation.signs box23926_5_gram4_run0 0 0 0 5 (196745034862489) true = box23926_5_gram4_right := by decide +kernel

private def box23926_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram4_left.bind (run row23926Orientation.signs 32 0x53977396957697a4975376427532742074a973b894a797a49753b352b7324061762194b064b042b074207120321073b861b5b352b152b73271324061b32164b042b0b960b16021606310321061b57385705376b2b352b152b052605221505310))).map Grid.toRows)
private def box23926_5_gram5_run0 : Option (Grid 12) := box23926_5_gram5_run0Rows.map Grid.ofRows
private theorem box23926_5_gram5_run0_eq : (box23926_5_gram4_left.bind (run row23926Orientation.signs 32 0x53977396957697a4975376427532742074a973b894a797a49753b352b7324061762194b064b042b074207120321073b861b5b352b152b73271324061b32164b042b0b960b16021606310321061b57385705376b2b352b152b052605221505310)) = box23926_5_gram5_run0 := by decide +kernel

private def box23926_5_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram5_run0.bind (run row23926Orientation.signs 16 0x53977396957697a4975376427532742074a973b894a797a49753b352b7324061))).map Grid.toRows)
private def box23926_5_gram5_run32 : Option (Grid 12) := box23926_5_gram5_run32Rows.map Grid.ofRows
private theorem box23926_5_gram5_run32_eq : (box23926_5_gram5_run0.bind (run row23926Orientation.signs 16 0x53977396957697a4975376427532742074a973b894a797a49753b352b7324061)) = box23926_5_gram5_run32 := by decide +kernel

private theorem box23926_5_gram5_run : box23926_5_gram4_left.bind (run row23926Orientation.signs 48 0x53977396957697a4975376427532742074a973b894a797a49753b352b7324061762194b064b042b074207120321073b861b5b352b152b73271324061b32164b042b0b960b16021606310321061b57385705376b2b352b152b052605221505310) = box23926_5_gram5_run32 :=
  run_from_eq row23926Orientation.signs 32 16 0x53977396957697a4975376427532742074a973b894a797a49753b352b7324061762194b064b042b074207120321073b861b5b352b152b73271324061b32164b042b0b960b16021606310321061b57385705376b2b352b152b052605221505310 box23926_5_gram5_run0_eq (box23926_5_gram5_run32_eq)

def box23926_5_gram5 : Tree 12 := .close 48 0x53977396957697a4975376427532742074a973b894a797a49753b352b7324061762194b064b042b074207120321073b861b5b352b152b73271324061b32164b042b0b960b16021606310321061b57385705376b2b352b152b052605221505310
private theorem box23926_5_gram5_checked : box23926_5_gram5.checkToFrom row23926Orientation.signs (fun _ => false) box23926_5_gram4_left = true :=
  Tree.checkToFrom_close_eq box23926_5_gram5_run (by decide +kernel)

private def box23926_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram4_right.bind (run row23926Orientation.signs 32 0xa064a693a643a043a072a3424061435164b042b043a9a395a543a24354b2a34240614351a54194b064b042b06310321061b521b5a394a19454b2b1524361406194b064b042b0b960b1602160631061b59153b152b0526052435121505310))).map Grid.toRows)
private def box23926_5_gram6_run0 : Option (Grid 12) := box23926_5_gram6_run0Rows.map Grid.ofRows
private theorem box23926_5_gram6_run0_eq : (box23926_5_gram4_right.bind (run row23926Orientation.signs 32 0xa064a693a643a043a072a3424061435164b042b043a9a395a543a24354b2a34240614351a54194b064b042b06310321061b521b5a394a19454b2b1524361406194b064b042b0b960b1602160631061b59153b152b0526052435121505310)) = box23926_5_gram6_run0 := by decide +kernel

private def box23926_5_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_5_gram6_run0.bind (run row23926Orientation.signs 15 0xa064a693a643a043a072a3424061435164b042b043a9a395a543a24354b2))).map Grid.toRows)
private def box23926_5_gram6_run32 : Option (Grid 12) := box23926_5_gram6_run32Rows.map Grid.ofRows
private theorem box23926_5_gram6_run32_eq : (box23926_5_gram6_run0.bind (run row23926Orientation.signs 15 0xa064a693a643a043a072a3424061435164b042b043a9a395a543a24354b2)) = box23926_5_gram6_run32 := by decide +kernel

private theorem box23926_5_gram6_run : box23926_5_gram4_right.bind (run row23926Orientation.signs 47 0xa064a693a643a043a072a3424061435164b042b043a9a395a543a24354b2a34240614351a54194b064b042b06310321061b521b5a394a19454b2b1524361406194b064b042b0b960b1602160631061b59153b152b0526052435121505310) = box23926_5_gram6_run32 :=
  run_from_eq row23926Orientation.signs 32 15 0xa064a693a643a043a072a3424061435164b042b043a9a395a543a24354b2a34240614351a54194b064b042b06310321061b521b5a394a19454b2b1524361406194b064b042b0b960b1602160631061b59153b152b0526052435121505310 box23926_5_gram6_run0_eq (box23926_5_gram6_run32_eq)

def box23926_5_gram6 : Tree 12 := .close 47 0xa064a693a643a043a072a3424061435164b042b043a9a395a543a24354b2a34240614351a54194b064b042b06310321061b521b5a394a19454b2b1524361406194b064b042b0b960b1602160631061b59153b152b0526052435121505310
private theorem box23926_5_gram6_checked : box23926_5_gram6.checkToFrom row23926Orientation.signs (fun _ => false) box23926_5_gram4_right = true :=
  Tree.checkToFrom_close_eq box23926_5_gram6_run (by decide +kernel)

def box23926_5_gram4 : Tree 12 := .split 17 0x54b2406164b042b07032406164b054602160321061b57385b152b052605221505310 0 5 (196745034862489) box23926_5_gram5 box23926_5_gram6
private theorem box23926_5_gram4_checked : box23926_5_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_5_gram2_right = true :=
  Tree.checkToFrom_split_eq box23926_5_gram4_run box23926_5_gram4_left_eq box23926_5_gram4_right_eq box23926_5_gram5_checked box23926_5_gram6_checked

def box23926_5_gram2 : Tree 12 := .split 6 0x213032102130321021606052 0 5 (186746699331003) box23926_5_gram3 box23926_5_gram4
private theorem box23926_5_gram2_checked : box23926_5_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_5_gram2_run box23926_5_gram2_left_eq box23926_5_gram2_right_eq box23926_5_gram3_checked box23926_5_gram4_checked

def box23926_5_gram0 : Tree 12 := .split 11 0x2130321050212130321042b6b0624061216021303210 0 5 (166750028268031) box23926_5_gram1 box23926_5_gram2
private theorem box23926_5_gram0_checked : box23926_5_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_5_start = true :=
  Tree.checkToFrom_split_eq box23926_5_gram0_run box23926_5_gram0_left_eq box23926_5_gram0_right_eq box23926_5_gram1_checked box23926_5_gram2_checked

def box23926_5 : CoherenceTree 12 := .box box23926_5_gram0

theorem box23926_5_checked : box23926_5.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (206373934487043, 206743370393976) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (206373934487043, 206743370393976)) (t := box23926_5_gram0)
    box23926_5_start_eq box23926_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
