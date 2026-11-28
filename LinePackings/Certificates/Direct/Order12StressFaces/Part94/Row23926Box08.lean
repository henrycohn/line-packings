module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box23926_8_start : Option (Grid 12) := box23926_8_startRows.map Grid.ofRows
private theorem box23926_8_start_eq : (some (angleStart row23926Pattern row23926Cuts (207482242207841, 207851678114774))) = box23926_8_start := by decide +kernel

private def box23926_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_start.bind (run row23926Orientation.signs 10 0x502121303210213032102130321042b6b0622160))).map Grid.toRows)
private def box23926_8_gram0_run0 : Option (Grid 12) := box23926_8_gram0_run0Rows.map Grid.ofRows
private theorem box23926_8_gram0_run0_eq : (box23926_8_start.bind (run row23926Orientation.signs 10 0x502121303210213032102130321042b6b0622160)) = box23926_8_gram0_run0 := by decide +kernel

private theorem box23926_8_gram0_run : box23926_8_start.bind (run row23926Orientation.signs 10 0x502121303210213032102130321042b6b0622160) = box23926_8_gram0_run0 :=
  box23926_8_gram0_run0_eq

private def box23926_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_8_gram0_run0 0 0 0 5 (168347074922630) false).map Grid.toRows)
private def box23926_8_gram0_left : Option (Grid 12) := box23926_8_gram0_leftRows.map Grid.ofRows
private theorem box23926_8_gram0_left_eq : splitChild? row23926Orientation.signs box23926_8_gram0_run0 0 0 0 5 (168347074922630) false = box23926_8_gram0_left := by decide +kernel

private def box23926_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_8_gram0_run0 0 0 0 5 (168347074922630) true).map Grid.toRows)
private def box23926_8_gram0_right : Option (Grid 12) := box23926_8_gram0_rightRows.map Grid.ofRows
private theorem box23926_8_gram0_right_eq : splitChild? row23926Orientation.signs box23926_8_gram0_run0 0 0 0 5 (168347074922630) true = box23926_8_gram0_right := by decide +kernel

private def box23926_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram0_left.bind (run row23926Orientation.signs 32 0x97a4975375327432426132515321432194b064b042b0b96095609460216021305320321074a973b8978597a485b3986398539053b35263526152b0526052b732753286b186714061405186315421b32173215321502164b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b0526052703250215460215021303210))).map Grid.toRows)
private def box23926_8_gram1_run0 : Option (Grid 12) := box23926_8_gram1_run0Rows.map Grid.ofRows
private theorem box23926_8_gram1_run0_eq : (box23926_8_gram0_left.bind (run row23926Orientation.signs 32 0x97a4975375327432426132515321432194b064b042b0b96095609460216021305320321074a973b8978597a485b3986398539053b35263526152b0526052b732753286b186714061405186315421b32173215321502164b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b0526052703250215460215021303210)) = box23926_8_gram1_run0 := by decide +kernel

private def box23926_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram1_run0.bind (run row23926Orientation.signs 32 0x97a4975375327432426132515321432194b064b042b0b96095609460216021305320321074a973b8978597a485b3986398539053b35263526152b0526052b732753286b186714061405186315421b32173215321502164b09560))).map Grid.toRows)
private def box23926_8_gram1_run32 : Option (Grid 12) := box23926_8_gram1_run32Rows.map Grid.ofRows
private theorem box23926_8_gram1_run32_eq : (box23926_8_gram1_run0.bind (run row23926Orientation.signs 32 0x97a4975375327432426132515321432194b064b042b0b96095609460216021305320321074a973b8978597a485b3986398539053b35263526152b0526052b732753286b186714061405186315421b32173215321502164b09560)) = box23926_8_gram1_run32 := by decide +kernel

private def box23926_8_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram1_run32.bind (run row23926Orientation.signs 13 0x97a4975375327432426132515321432194b064b042b0b9609560))).map Grid.toRows)
private def box23926_8_gram1_run64 : Option (Grid 12) := box23926_8_gram1_run64Rows.map Grid.ofRows
private theorem box23926_8_gram1_run64_eq : (box23926_8_gram1_run32.bind (run row23926Orientation.signs 13 0x97a4975375327432426132515321432194b064b042b0b9609560)) = box23926_8_gram1_run64 := by decide +kernel

private theorem box23926_8_gram1_run : box23926_8_gram0_left.bind (run row23926Orientation.signs 77 0x97a4975375327432426132515321432194b064b042b0b96095609460216021305320321074a973b8978597a485b3986398539053b35263526152b0526052b732753286b186714061405186315421b32173215321502164b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b0526052703250215460215021303210) = box23926_8_gram1_run64 :=
  run_from_eq row23926Orientation.signs 32 45 0x97a4975375327432426132515321432194b064b042b0b96095609460216021305320321074a973b8978597a485b3986398539053b35263526152b0526052b732753286b186714061405186315421b32173215321502164b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b0526052703250215460215021303210 box23926_8_gram1_run0_eq (run_from_eq row23926Orientation.signs 32 13 0x97a4975375327432426132515321432194b064b042b0b96095609460216021305320321074a973b8978597a485b3986398539053b35263526152b0526052b732753286b186714061405186315421b32173215321502164b09560 box23926_8_gram1_run32_eq (box23926_8_gram1_run64_eq))

def box23926_8_gram1 : Tree 12 := .close 77 0x97a4975375327432426132515321432194b064b042b0b96095609460216021305320321074a973b8978597a485b3986398539053b35263526152b0526052b732753286b186714061405186315421b32173215321502164b0956094602160213074205320b1207120631032107053b1526152b052605242614061502164b042b021602130612032107385b0526052703250215460215021303210
private theorem box23926_8_gram1_checked : box23926_8_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_8_gram1_run (by decide +kernel)

private theorem box23926_8_gram2_run : box23926_8_gram0_right.bind (run row23926Orientation.signs 0 0x0) = box23926_8_gram0_right :=
  run_from_zero row23926Orientation.signs 0 box23926_8_gram0_right

private def box23926_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_8_gram0_right 0 0 0 5 (188099376518702) false).map Grid.toRows)
private def box23926_8_gram2_left : Option (Grid 12) := box23926_8_gram2_leftRows.map Grid.ofRows
private theorem box23926_8_gram2_left_eq : splitChild? row23926Orientation.signs box23926_8_gram0_right 0 0 0 5 (188099376518702) false = box23926_8_gram2_left := by decide +kernel

private def box23926_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_8_gram0_right 0 0 0 5 (188099376518702) true).map Grid.toRows)
private def box23926_8_gram2_right : Option (Grid 12) := box23926_8_gram2_rightRows.map Grid.ofRows
private theorem box23926_8_gram2_right_eq : splitChild? row23926Orientation.signs box23926_8_gram0_right 0 0 0 5 (188099376518702) true = box23926_8_gram2_right := by decide +kernel

private def box23926_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram2_left.bind (run row23926Orientation.signs 32 0x73b8b732406164b042b073b8b352b732406164b0321073b861b5b352b152b732406164b02130321073b861b5b732406164b0213073b8b73273b8b352b152b732321073b8b352b7327032406164b02130321073b861b5b352b152b73221303210b3524061213032102160213032107385b052605221505310))).map Grid.toRows)
private def box23926_8_gram3_run0 : Option (Grid 12) := box23926_8_gram3_run0Rows.map Grid.ofRows
private theorem box23926_8_gram3_run0_eq : (box23926_8_gram2_left.bind (run row23926Orientation.signs 32 0x73b8b732406164b042b073b8b352b732406164b0321073b861b5b352b152b732406164b02130321073b861b5b732406164b0213073b8b73273b8b352b152b732321073b8b352b7327032406164b02130321073b861b5b352b152b73221303210b3524061213032102160213032107385b052605221505310)) = box23926_8_gram3_run0 := by decide +kernel

private def box23926_8_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram3_run0.bind (run row23926Orientation.signs 28 0x73b8b732406164b042b073b8b352b732406164b0321073b861b5b352b152b732406164b02130321073b861b5b732406164b0213073b8b732))).map Grid.toRows)
private def box23926_8_gram3_run32 : Option (Grid 12) := box23926_8_gram3_run32Rows.map Grid.ofRows
private theorem box23926_8_gram3_run32_eq : (box23926_8_gram3_run0.bind (run row23926Orientation.signs 28 0x73b8b732406164b042b073b8b352b732406164b0321073b861b5b352b152b732406164b02130321073b861b5b732406164b0213073b8b732)) = box23926_8_gram3_run32 := by decide +kernel

private theorem box23926_8_gram3_run : box23926_8_gram2_left.bind (run row23926Orientation.signs 60 0x73b8b732406164b042b073b8b352b732406164b0321073b861b5b352b152b732406164b02130321073b861b5b732406164b0213073b8b73273b8b352b152b732321073b8b352b7327032406164b02130321073b861b5b352b152b73221303210b3524061213032102160213032107385b052605221505310) = box23926_8_gram3_run32 :=
  run_from_eq row23926Orientation.signs 32 28 0x73b8b732406164b042b073b8b352b732406164b0321073b861b5b352b152b732406164b02130321073b861b5b732406164b0213073b8b73273b8b352b152b732321073b8b352b7327032406164b02130321073b861b5b352b152b73221303210b3524061213032102160213032107385b052605221505310 box23926_8_gram3_run0_eq (box23926_8_gram3_run32_eq)

private def box23926_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_8_gram3_run32 0 0 0 5 (178223225720666) false).map Grid.toRows)
private def box23926_8_gram3_left : Option (Grid 12) := box23926_8_gram3_leftRows.map Grid.ofRows
private theorem box23926_8_gram3_left_eq : splitChild? row23926Orientation.signs box23926_8_gram3_run32 0 0 0 5 (178223225720666) false = box23926_8_gram3_left := by decide +kernel

private def box23926_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_8_gram3_run32 0 0 0 5 (178223225720666) true).map Grid.toRows)
private def box23926_8_gram3_right : Option (Grid 12) := box23926_8_gram3_rightRows.map Grid.ofRows
private theorem box23926_8_gram3_right_eq : splitChild? row23926Orientation.signs box23926_8_gram3_run32 0 0 0 5 (178223225720666) true = box23926_8_gram3_right := by decide +kernel

private def box23926_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram3_left.bind (run row23926Orientation.signs 32 0x207442734372734270427432703242b074a973b894a797a49753b73275324061432194b064b042b0b9609560321073b89053b3526152b0526052b732215074205310))).map Grid.toRows)
private def box23926_8_gram4_run0 : Option (Grid 12) := box23926_8_gram4_run0Rows.map Grid.ofRows
private theorem box23926_8_gram4_run0_eq : (box23926_8_gram3_left.bind (run row23926Orientation.signs 32 0x207442734372734270427432703242b074a973b894a797a49753b73275324061432194b064b042b0b9609560321073b89053b3526152b0526052b732215074205310)) = box23926_8_gram4_run0 := by decide +kernel

private def box23926_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram4_run0.bind (run row23926Orientation.signs 1 0x2074))).map Grid.toRows)
private def box23926_8_gram4_run32 : Option (Grid 12) := box23926_8_gram4_run32Rows.map Grid.ofRows
private theorem box23926_8_gram4_run32_eq : (box23926_8_gram4_run0.bind (run row23926Orientation.signs 1 0x2074)) = box23926_8_gram4_run32 := by decide +kernel

private theorem box23926_8_gram4_run : box23926_8_gram3_left.bind (run row23926Orientation.signs 33 0x207442734372734270427432703242b074a973b894a797a49753b73275324061432194b064b042b0b9609560321073b89053b3526152b0526052b732215074205310) = box23926_8_gram4_run32 :=
  run_from_eq row23926Orientation.signs 32 1 0x207442734372734270427432703242b074a973b894a797a49753b73275324061432194b064b042b0b9609560321073b89053b3526152b0526052b732215074205310 box23926_8_gram4_run0_eq (box23926_8_gram4_run32_eq)

def box23926_8_gram4 : Tree 12 := .close 33 0x207442734372734270427432703242b074a973b894a797a49753b73275324061432194b064b042b0b9609560321073b89053b3526152b0526052b732215074205310
private theorem box23926_8_gram4_checked : box23926_8_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box23926_8_gram4_run (by decide +kernel)

private def box23926_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram3_right.bind (run row23926Orientation.signs 32 0x742074a994a797a497537532406194b064b042b07420321074a973b895b661b597a49753b352b152b7327532406194b064b042b0b960b16021606150321073b87385b352b0526052b732215074205310))).map Grid.toRows)
private def box23926_8_gram5_run0 : Option (Grid 12) := box23926_8_gram5_run0Rows.map Grid.ofRows
private theorem box23926_8_gram5_run0_eq : (box23926_8_gram3_right.bind (run row23926Orientation.signs 32 0x742074a994a797a497537532406194b064b042b07420321074a973b895b661b597a49753b352b152b7327532406194b064b042b0b960b16021606150321073b87385b352b0526052b732215074205310)) = box23926_8_gram5_run0 := by decide +kernel

private def box23926_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram5_run0.bind (run row23926Orientation.signs 8 0x742074a994a797a497537532406194b0))).map Grid.toRows)
private def box23926_8_gram5_run32 : Option (Grid 12) := box23926_8_gram5_run32Rows.map Grid.ofRows
private theorem box23926_8_gram5_run32_eq : (box23926_8_gram5_run0.bind (run row23926Orientation.signs 8 0x742074a994a797a497537532406194b0)) = box23926_8_gram5_run32 := by decide +kernel

private theorem box23926_8_gram5_run : box23926_8_gram3_right.bind (run row23926Orientation.signs 40 0x742074a994a797a497537532406194b064b042b07420321074a973b895b661b597a49753b352b152b7327532406194b064b042b0b960b16021606150321073b87385b352b0526052b732215074205310) = box23926_8_gram5_run32 :=
  run_from_eq row23926Orientation.signs 32 8 0x742074a994a797a497537532406194b064b042b07420321074a973b895b661b597a49753b352b152b7327532406194b064b042b0b960b16021606150321073b87385b352b0526052b732215074205310 box23926_8_gram5_run0_eq (box23926_8_gram5_run32_eq)

def box23926_8_gram5 : Tree 12 := .close 40 0x742074a994a797a497537532406194b064b042b07420321074a973b895b661b597a49753b352b152b7327532406194b064b042b0b960b16021606150321073b87385b352b0526052b732215074205310
private theorem box23926_8_gram5_checked : box23926_8_gram5.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_gram3_right = true :=
  Tree.checkToFrom_close_eq box23926_8_gram5_run (by decide +kernel)

def box23926_8_gram3 : Tree 12 := .split 60 0x73b8b732406164b042b073b8b352b732406164b0321073b861b5b352b152b732406164b02130321073b861b5b732406164b0213073b8b73273b8b352b152b732321073b8b352b7327032406164b02130321073b861b5b352b152b73221303210b3524061213032102160213032107385b052605221505310 0 5 (178223225720666) box23926_8_gram4 box23926_8_gram5
private theorem box23926_8_gram3_checked : box23926_8_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box23926_8_gram3_run box23926_8_gram3_left_eq box23926_8_gram3_right_eq box23926_8_gram4_checked box23926_8_gram5_checked

private def box23926_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram2_right.bind (run row23926Orientation.signs 25 0x42b076b254b2406164b042b0321061b5b152406164b0b16061b521b55462b152406142b0b16021607385b052605221505310))).map Grid.toRows)
private def box23926_8_gram6_run0 : Option (Grid 12) := box23926_8_gram6_run0Rows.map Grid.ofRows
private theorem box23926_8_gram6_run0_eq : (box23926_8_gram2_right.bind (run row23926Orientation.signs 25 0x42b076b254b2406164b042b0321061b5b152406164b0b16061b521b55462b152406142b0b16021607385b052605221505310)) = box23926_8_gram6_run0 := by decide +kernel

private theorem box23926_8_gram6_run : box23926_8_gram2_right.bind (run row23926Orientation.signs 25 0x42b076b254b2406164b042b0321061b5b152406164b0b16061b521b55462b152406142b0b16021607385b052605221505310) = box23926_8_gram6_run0 :=
  box23926_8_gram6_run0_eq

private def box23926_8_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_8_gram6_run0 0 0 0 5 (197975527316738) false).map Grid.toRows)
private def box23926_8_gram6_left : Option (Grid 12) := box23926_8_gram6_leftRows.map Grid.ofRows
private theorem box23926_8_gram6_left_eq : splitChild? row23926Orientation.signs box23926_8_gram6_run0 0 0 0 5 (197975527316738) false = box23926_8_gram6_left := by decide +kernel

private def box23926_8_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_8_gram6_run0 0 0 0 5 (197975527316738) true).map Grid.toRows)
private def box23926_8_gram6_right : Option (Grid 12) := box23926_8_gram6_rightRows.map Grid.ofRows
private theorem box23926_8_gram6_right_eq : splitChild? row23926Orientation.signs box23926_8_gram6_run0 0 0 0 5 (197975527316738) true = box23926_8_gram6_right := by decide +kernel

private def box23926_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram6_left.bind (run row23926Orientation.signs 32 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8a072b732ba4073b8a24354b2a0b2a072b732436140614351762164b042b073b8a3957385a543a24354b2b352b73275327132703243614061435164b042b0b3106310321061b5a5b4a394ba7454b2b352b15243614061432194b064b042b0b960b1602160b720742071206310321061b57385b152b05260527032325021505310))).map Grid.toRows)
private def box23926_8_gram7_run0 : Option (Grid 12) := box23926_8_gram7_run0Rows.map Grid.ofRows
private theorem box23926_8_gram7_run0_eq : (box23926_8_gram6_left.bind (run row23926Orientation.signs 32 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8a072b732ba4073b8a24354b2a0b2a072b732436140614351762164b042b073b8a3957385a543a24354b2b352b73275327132703243614061435164b042b0b3106310321061b5a5b4a394ba7454b2b352b15243614061432194b064b042b0b960b1602160b720742071206310321061b57385b152b05260527032325021505310)) = box23926_8_gram7_run0 := by decide +kernel

private def box23926_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram7_run0.bind (run row23926Orientation.signs 32 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8a072b732ba4073b8a24354b2a0b2a072b732436140614351762164b042b073b8a3957385a543a24354b2b352b73275327132703243614061435164b042b0b310))).map Grid.toRows)
private def box23926_8_gram7_run32 : Option (Grid 12) := box23926_8_gram7_run32Rows.map Grid.ofRows
private theorem box23926_8_gram7_run32_eq : (box23926_8_gram7_run0.bind (run row23926Orientation.signs 32 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8a072b732ba4073b8a24354b2a0b2a072b732436140614351762164b042b073b8a3957385a543a24354b2b352b73275327132703243614061435164b042b0b310)) = box23926_8_gram7_run32 := by decide +kernel

private def box23926_8_gram7_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram7_run32.bind (run row23926Orientation.signs 32 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8))).map Grid.toRows)
private def box23926_8_gram7_run64 : Option (Grid 12) := box23926_8_gram7_run64Rows.map Grid.ofRows
private theorem box23926_8_gram7_run64_eq : (box23926_8_gram7_run32.bind (run row23926Orientation.signs 32 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8)) = box23926_8_gram7_run64 := by decide +kernel

private def box23926_8_gram7_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram7_run64.bind (run row23926Orientation.signs 21 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a375))).map Grid.toRows)
private def box23926_8_gram7_run96 : Option (Grid 12) := box23926_8_gram7_run96Rows.map Grid.ofRows
private theorem box23926_8_gram7_run96_eq : (box23926_8_gram7_run64.bind (run row23926Orientation.signs 21 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a375)) = box23926_8_gram7_run96 := by decide +kernel

private theorem box23926_8_gram7_run : box23926_8_gram6_left.bind (run row23926Orientation.signs 117 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8a072b732ba4073b8a24354b2a0b2a072b732436140614351762164b042b073b8a3957385a543a24354b2b352b73275327132703243614061435164b042b0b3106310321061b5a5b4a394ba7454b2b352b15243614061432194b064b042b0b960b1602160b720742071206310321061b57385b152b05260527032325021505310) = box23926_8_gram7_run96 :=
  run_from_eq row23926Orientation.signs 32 85 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8a072b732ba4073b8a24354b2a0b2a072b732436140614351762164b042b073b8a3957385a543a24354b2b352b73275327132703243614061435164b042b0b3106310321061b5a5b4a394ba7454b2b352b15243614061432194b064b042b0b960b1602160b720742071206310321061b57385b152b05260527032325021505310 box23926_8_gram7_run0_eq (run_from_eq row23926Orientation.signs 32 53 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8a072b732ba4073b8a24354b2a0b2a072b732436140614351762164b042b073b8a3957385a543a24354b2b352b73275327132703243614061435164b042b0b310 box23926_8_gram7_run32_eq (run_from_eq row23926Orientation.signs 32 21 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8 box23926_8_gram7_run64_eq (box23926_8_gram7_run96_eq)))

def box23926_8_gram7 : Tree 12 := .close 117 0x904390b24392b932406194b092b042b032b0b9a094a0b960b3604360ba40613092ba90baa0b963a9a3759043a072a5327532a2b092b094a0ba90ba40a640a340a5b9a3b9a0b973b8957697a573a5a543a072b7327632a53243614061435164b0a2b0ba40a3b9a0b973b8a072b732ba4073b8a24354b2a0b2a072b732436140614351762164b042b073b8a3957385a543a24354b2b352b73275327132703243614061435164b042b0b3106310321061b5a5b4a394ba7454b2b352b15243614061432194b064b042b0b960b1602160b720742071206310321061b57385b152b05260527032325021505310
private theorem box23926_8_gram7_checked : box23926_8_gram7.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_gram6_left = true :=
  Tree.checkToFrom_close_eq box23926_8_gram7_run (by decide +kernel)

private def box23926_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram6_right.bind (run row23926Orientation.signs 32 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a043a0ba90b9609460ba40a3b9a0b990a454b2a0b242b09460ba40b340a0b9a0b2b3524061435164b0ba4054b2a0727042406164b042b0742061b5a243a372b15270324061435164b042b0321061b521b5a24354b2a372b1524361406164b092b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310))).map Grid.toRows)
private def box23926_8_gram8_run0 : Option (Grid 12) := box23926_8_gram8_run0Rows.map Grid.ofRows
private theorem box23926_8_gram8_run0_eq : (box23926_8_gram6_right.bind (run row23926Orientation.signs 32 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a043a0ba90b9609460ba40a3b9a0b990a454b2a0b242b09460ba40b340a0b9a0b2b3524061435164b0ba4054b2a0727042406164b042b0742061b5a243a372b15270324061435164b042b0321061b521b5a24354b2a372b1524361406164b092b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310)) = box23926_8_gram8_run0 := by decide +kernel

private def box23926_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram8_run0.bind (run row23926Orientation.signs 32 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a043a0ba90b9609460ba40a3b9a0b990a454b2a0b242b09460ba40b340a0b9a0b2b3524061435164b0ba4054b2a0727042406164b042b0742061b5a243a372b152))).map Grid.toRows)
private def box23926_8_gram8_run32 : Option (Grid 12) := box23926_8_gram8_run32Rows.map Grid.ofRows
private theorem box23926_8_gram8_run32_eq : (box23926_8_gram8_run0.bind (run row23926Orientation.signs 32 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a043a0ba90b9609460ba40a3b9a0b990a454b2a0b242b09460ba40b340a0b9a0b2b3524061435164b0ba4054b2a0727042406164b042b0742061b5a243a372b152)) = box23926_8_gram8_run32 := by decide +kernel

private def box23926_8_gram8_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_8_gram8_run32.bind (run row23926Orientation.signs 12 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a0))).map Grid.toRows)
private def box23926_8_gram8_run64 : Option (Grid 12) := box23926_8_gram8_run64Rows.map Grid.ofRows
private theorem box23926_8_gram8_run64_eq : (box23926_8_gram8_run32.bind (run row23926Orientation.signs 12 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a0)) = box23926_8_gram8_run64 := by decide +kernel

private theorem box23926_8_gram8_run : box23926_8_gram6_right.bind (run row23926Orientation.signs 76 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a043a0ba90b9609460ba40a3b9a0b990a454b2a0b242b09460ba40b340a0b9a0b2b3524061435164b0ba4054b2a0727042406164b042b0742061b5a243a372b15270324061435164b042b0321061b521b5a24354b2a372b1524361406164b092b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310) = box23926_8_gram8_run64 :=
  run_from_eq row23926Orientation.signs 32 44 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a043a0ba90b9609460ba40a3b9a0b990a454b2a0b242b09460ba40b340a0b9a0b2b3524061435164b0ba4054b2a0727042406164b042b0742061b5a243a372b15270324061435164b042b0321061b521b5a24354b2a372b1524361406164b092b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310 box23926_8_gram8_run0_eq (run_from_eq row23926Orientation.signs 32 12 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a043a0ba90b9609460ba40a3b9a0b990a454b2a0b242b09460ba40b340a0b9a0b2b3524061435164b0ba4054b2a0727042406164b042b0742061b5a243a372b152 box23926_8_gram8_run32_eq (box23926_8_gram8_run64_eq))

def box23926_8_gram8 : Tree 12 := .close 76 0xb92092bab0a990a4a2439043a0b24061435164b0b9a094a043a0ba90b9609460ba40a3b9a0b990a454b2a0b242b09460ba40b340a0b9a0b2b3524061435164b0ba4054b2a0727042406164b042b0742061b5a243a372b15270324061435164b042b0321061b521b5a24354b2a372b1524361406164b092b042b0b960b16021606310321061b57385a243a372b152b0526052435121505310
private theorem box23926_8_gram8_checked : box23926_8_gram8.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_gram6_right = true :=
  Tree.checkToFrom_close_eq box23926_8_gram8_run (by decide +kernel)

def box23926_8_gram6 : Tree 12 := .split 25 0x42b076b254b2406164b042b0321061b5b152406164b0b16061b521b55462b152406142b0b16021607385b052605221505310 0 5 (197975527316738) box23926_8_gram7 box23926_8_gram8
private theorem box23926_8_gram6_checked : box23926_8_gram6.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box23926_8_gram6_run box23926_8_gram6_left_eq box23926_8_gram6_right_eq box23926_8_gram7_checked box23926_8_gram8_checked

def box23926_8_gram2 : Tree 12 := .split 0 0x0 0 5 (188099376518702) box23926_8_gram3 box23926_8_gram6
private theorem box23926_8_gram2_checked : box23926_8_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_8_gram2_run box23926_8_gram2_left_eq box23926_8_gram2_right_eq box23926_8_gram3_checked box23926_8_gram6_checked

def box23926_8_gram0 : Tree 12 := .split 10 0x502121303210213032102130321042b6b0622160 0 5 (168347074922630) box23926_8_gram1 box23926_8_gram2
private theorem box23926_8_gram0_checked : box23926_8_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_8_start = true :=
  Tree.checkToFrom_split_eq box23926_8_gram0_run box23926_8_gram0_left_eq box23926_8_gram0_right_eq box23926_8_gram1_checked box23926_8_gram2_checked

def box23926_8 : CoherenceTree 12 := .box box23926_8_gram0

theorem box23926_8_checked : box23926_8.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box23926_8_gram0)
    box23926_8_start_eq box23926_8_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
