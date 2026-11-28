module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part94.Row23926Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 23926 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box23926_6_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row23926Pattern row23926Cuts (206743370393976, 207112806300908)))).map Grid.toRows)
private def box23926_6_start : Option (Grid 12) := box23926_6_startRows.map Grid.ofRows
private theorem box23926_6_start_eq : (some (angleStart row23926Pattern row23926Cuts (206743370393976, 207112806300908))) = box23926_6_start := by decide +kernel

private def box23926_6_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_start.bind (run row23926Orientation.signs 10 0x502121303210213032102130321042b6b0622160))).map Grid.toRows)
private def box23926_6_gram0_run0 : Option (Grid 12) := box23926_6_gram0_run0Rows.map Grid.ofRows
private theorem box23926_6_gram0_run0_eq : (box23926_6_start.bind (run row23926Orientation.signs 10 0x502121303210213032102130321042b6b0622160)) = box23926_6_gram0_run0 := by decide +kernel

private theorem box23926_6_gram0_run : box23926_6_start.bind (run row23926Orientation.signs 10 0x502121303210213032102130321042b6b0622160) = box23926_6_gram0_run0 :=
  box23926_6_gram0_run0_eq

private def box23926_6_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_6_gram0_run0 0 0 0 5 (167282718269541) false).map Grid.toRows)
private def box23926_6_gram0_left : Option (Grid 12) := box23926_6_gram0_leftRows.map Grid.ofRows
private theorem box23926_6_gram0_left_eq : splitChild? row23926Orientation.signs box23926_6_gram0_run0 0 0 0 5 (167282718269541) false = box23926_6_gram0_left := by decide +kernel

private def box23926_6_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_6_gram0_run0 0 0 0 5 (167282718269541) true).map Grid.toRows)
private def box23926_6_gram0_right : Option (Grid 12) := box23926_6_gram0_rightRows.map Grid.ofRows
private theorem box23926_6_gram0_right_eq : splitChild? row23926Orientation.signs box23926_6_gram0_run0 0 0 0 5 (167282718269541) true = box23926_6_gram0_right := by decide +kernel

private def box23926_6_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram0_left.bind (run row23926Orientation.signs 32 0x742074a994a7978597a4986398536352753286b18671426140618631532194602160213074205320b12071206310321073857053b1526152b0526052753242614061502164b042b0216021306120531032107385b0526052703250212150213053103210))).map Grid.toRows)
private def box23926_6_gram1_run0 : Option (Grid 12) := box23926_6_gram1_run0Rows.map Grid.ofRows
private theorem box23926_6_gram1_run0_eq : (box23926_6_gram0_left.bind (run row23926Orientation.signs 32 0x742074a994a7978597a4986398536352753286b18671426140618631532194602160213074205320b12071206310321073857053b1526152b0526052753242614061502164b042b0216021306120531032107385b0526052703250212150213053103210)) = box23926_6_gram1_run0 := by decide +kernel

private def box23926_6_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram1_run0.bind (run row23926Orientation.signs 18 0x742074a994a7978597a4986398536352753286b186714261406186315321946021602130))).map Grid.toRows)
private def box23926_6_gram1_run32 : Option (Grid 12) := box23926_6_gram1_run32Rows.map Grid.ofRows
private theorem box23926_6_gram1_run32_eq : (box23926_6_gram1_run0.bind (run row23926Orientation.signs 18 0x742074a994a7978597a4986398536352753286b186714261406186315321946021602130)) = box23926_6_gram1_run32 := by decide +kernel

private theorem box23926_6_gram1_run : box23926_6_gram0_left.bind (run row23926Orientation.signs 50 0x742074a994a7978597a4986398536352753286b18671426140618631532194602160213074205320b12071206310321073857053b1526152b0526052753242614061502164b042b0216021306120531032107385b0526052703250212150213053103210) = box23926_6_gram1_run32 :=
  run_from_eq row23926Orientation.signs 32 18 0x742074a994a7978597a4986398536352753286b18671426140618631532194602160213074205320b12071206310321073857053b1526152b0526052753242614061502164b042b0216021306120531032107385b0526052703250212150213053103210 box23926_6_gram1_run0_eq (box23926_6_gram1_run32_eq)

def box23926_6_gram1 : Tree 12 := .close 50 0x742074a994a7978597a4986398536352753286b18671426140618631532194602160213074205320b12071206310321073857053b1526152b0526052753242614061502164b042b0216021306120531032107385b0526052703250212150213053103210
private theorem box23926_6_gram1_checked : box23926_6_gram1.checkToFrom row23926Orientation.signs (fun _ => false) box23926_6_gram0_left = true :=
  Tree.checkToFrom_close_eq box23926_6_gram1_run (by decide +kernel)

private theorem box23926_6_gram2_run : box23926_6_gram0_right.bind (run row23926Orientation.signs 0 0x0) = box23926_6_gram0_right :=
  run_from_zero row23926Orientation.signs 0 box23926_6_gram0_right

private def box23926_6_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_6_gram0_right 0 0 0 5 (187197762285224) false).map Grid.toRows)
private def box23926_6_gram2_left : Option (Grid 12) := box23926_6_gram2_leftRows.map Grid.ofRows
private theorem box23926_6_gram2_left_eq : splitChild? row23926Orientation.signs box23926_6_gram0_right 0 0 0 5 (187197762285224) false = box23926_6_gram2_left := by decide +kernel

private def box23926_6_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_6_gram0_right 0 0 0 5 (187197762285224) true).map Grid.toRows)
private def box23926_6_gram2_right : Option (Grid 12) := box23926_6_gram2_rightRows.map Grid.ofRows
private theorem box23926_6_gram2_right_eq : splitChild? row23926Orientation.signs box23926_6_gram0_right 0 0 0 5 (187197762285224) true = box23926_6_gram2_right := by decide +kernel

private def box23926_6_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram2_left.bind (run row23926Orientation.signs 32 0x74a994a797a4975375329460742074a973b894a797a49753b352b732753264b042b094607420321074a973b897a49753b352b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321073b861b5b352b152b732406164b02130321061b5b352b1524061b1602160213032107385b052605221505310))).map Grid.toRows)
private def box23926_6_gram3_run0 : Option (Grid 12) := box23926_6_gram3_run0Rows.map Grid.ofRows
private theorem box23926_6_gram3_run0_eq : (box23926_6_gram2_left.bind (run row23926Orientation.signs 32 0x74a994a797a4975375329460742074a973b894a797a49753b352b732753264b042b094607420321074a973b897a49753b352b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321073b861b5b352b152b732406164b02130321061b5b352b1524061b1602160213032107385b052605221505310)) = box23926_6_gram3_run0 := by decide +kernel

private def box23926_6_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram3_run0.bind (run row23926Orientation.signs 32 0x74a994a797a4975375329460742074a973b894a797a49753b352b732753264b042b094607420321074a973b897a49753b352b7327532406164b042b0946021307420321073b8))).map Grid.toRows)
private def box23926_6_gram3_run32 : Option (Grid 12) := box23926_6_gram3_run32Rows.map Grid.ofRows
private theorem box23926_6_gram3_run32_eq : (box23926_6_gram3_run0.bind (run row23926Orientation.signs 32 0x74a994a797a4975375329460742074a973b894a797a49753b352b732753264b042b094607420321074a973b897a49753b352b7327532406164b042b0946021307420321073b8)) = box23926_6_gram3_run32 := by decide +kernel

private def box23926_6_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram3_run32.bind (run row23926Orientation.signs 3 0x74a994a797a4))).map Grid.toRows)
private def box23926_6_gram3_run64 : Option (Grid 12) := box23926_6_gram3_run64Rows.map Grid.ofRows
private theorem box23926_6_gram3_run64_eq : (box23926_6_gram3_run32.bind (run row23926Orientation.signs 3 0x74a994a797a4)) = box23926_6_gram3_run64 := by decide +kernel

private theorem box23926_6_gram3_run : box23926_6_gram2_left.bind (run row23926Orientation.signs 67 0x74a994a797a4975375329460742074a973b894a797a49753b352b732753264b042b094607420321074a973b897a49753b352b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321073b861b5b352b152b732406164b02130321061b5b352b1524061b1602160213032107385b052605221505310) = box23926_6_gram3_run64 :=
  run_from_eq row23926Orientation.signs 32 35 0x74a994a797a4975375329460742074a973b894a797a49753b352b732753264b042b094607420321074a973b897a49753b352b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321073b861b5b352b152b732406164b02130321061b5b352b1524061b1602160213032107385b052605221505310 box23926_6_gram3_run0_eq (run_from_eq row23926Orientation.signs 32 3 0x74a994a797a4975375329460742074a973b894a797a49753b352b732753264b042b094607420321074a973b897a49753b352b7327532406164b042b0946021307420321073b8 box23926_6_gram3_run32_eq (box23926_6_gram3_run64_eq))

def box23926_6_gram3 : Tree 12 := .close 67 0x74a994a797a4975375329460742074a973b894a797a49753b352b732753264b042b094607420321074a973b897a49753b352b7327532406164b042b0946021307420321073b861b5b352b152b7327032406164b042b02130321073b861b5b352b152b732406164b02130321061b5b352b1524061b1602160213032107385b052605221505310
private theorem box23926_6_gram3_checked : box23926_6_gram3.checkToFrom row23926Orientation.signs (fun _ => false) box23926_6_gram2_left = true :=
  Tree.checkToFrom_close_eq box23926_6_gram3_run (by decide +kernel)

private def box23926_6_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram2_right.bind (run row23926Orientation.signs 14 0x54b2406164b042b0406164b070324061546021607385b05260525310))).map Grid.toRows)
private def box23926_6_gram4_run0 : Option (Grid 12) := box23926_6_gram4_run0Rows.map Grid.ofRows
private theorem box23926_6_gram4_run0_eq : (box23926_6_gram2_right.bind (run row23926Orientation.signs 14 0x54b2406164b042b0406164b070324061546021607385b05260525310)) = box23926_6_gram4_run0 := by decide +kernel

private theorem box23926_6_gram4_run : box23926_6_gram2_right.bind (run row23926Orientation.signs 14 0x54b2406164b042b0406164b070324061546021607385b05260525310) = box23926_6_gram4_run0 :=
  box23926_6_gram4_run0_eq

private def box23926_6_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_6_gram4_run0 0 0 0 5 (197155284293066) false).map Grid.toRows)
private def box23926_6_gram4_left : Option (Grid 12) := box23926_6_gram4_leftRows.map Grid.ofRows
private theorem box23926_6_gram4_left_eq : splitChild? row23926Orientation.signs box23926_6_gram4_run0 0 0 0 5 (197155284293066) false = box23926_6_gram4_left := by decide +kernel

private def box23926_6_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23926Orientation.signs box23926_6_gram4_run0 0 0 0 5 (197155284293066) true).map Grid.toRows)
private def box23926_6_gram4_right : Option (Grid 12) := box23926_6_gram4_rightRows.map Grid.ofRows
private theorem box23926_6_gram4_right_eq : splitChild? row23926Orientation.signs box23926_6_gram4_run0 0 0 0 5 (197155284293066) true = box23926_6_gram4_right := by decide +kernel

private def box23926_6_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram4_left.bind (run row23926Orientation.signs 32 0x60a4a693a0b2a37264b0a2b0ba4073b8a395a094a54354b2a0727042b732406194b064b042b0742073b8a395a543a24354b2b352b732703243614061435164b042b0b3106310321073b861b5a5b4a394ba7454b2b352b152b73243614061b321432194b064b042b0b960b1602160b72074206310321061b57385b352b152b05260527032325021505310))).map Grid.toRows)
private def box23926_6_gram5_run0 : Option (Grid 12) := box23926_6_gram5_run0Rows.map Grid.ofRows
private theorem box23926_6_gram5_run0_eq : (box23926_6_gram4_left.bind (run row23926Orientation.signs 32 0x60a4a693a0b2a37264b0a2b0ba4073b8a395a094a54354b2a0727042b732406194b064b042b0742073b8a395a543a24354b2b352b732703243614061435164b042b0b3106310321073b861b5a5b4a394ba7454b2b352b152b73243614061b321432194b064b042b0b960b1602160b72074206310321061b57385b352b152b05260527032325021505310)) = box23926_6_gram5_run0 := by decide +kernel

private def box23926_6_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram5_run0.bind (run row23926Orientation.signs 32 0x60a4a693a0b2a37264b0a2b0ba4073b8a395a094a54354b2a0727042b732406194b064b042b0742073b8a395a543a24354b2b352b732703243614061435164b042b0b3106310321073b8))).map Grid.toRows)
private def box23926_6_gram5_run32 : Option (Grid 12) := box23926_6_gram5_run32Rows.map Grid.ofRows
private theorem box23926_6_gram5_run32_eq : (box23926_6_gram5_run0.bind (run row23926Orientation.signs 32 0x60a4a693a0b2a37264b0a2b0ba4073b8a395a094a54354b2a0727042b732406194b064b042b0742073b8a395a543a24354b2b352b732703243614061435164b042b0b3106310321073b8)) = box23926_6_gram5_run32 := by decide +kernel

private def box23926_6_gram5_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram5_run32.bind (run row23926Orientation.signs 5 0x60a4a693a0b2a37264b0))).map Grid.toRows)
private def box23926_6_gram5_run64 : Option (Grid 12) := box23926_6_gram5_run64Rows.map Grid.ofRows
private theorem box23926_6_gram5_run64_eq : (box23926_6_gram5_run32.bind (run row23926Orientation.signs 5 0x60a4a693a0b2a37264b0)) = box23926_6_gram5_run64 := by decide +kernel

private theorem box23926_6_gram5_run : box23926_6_gram4_left.bind (run row23926Orientation.signs 69 0x60a4a693a0b2a37264b0a2b0ba4073b8a395a094a54354b2a0727042b732406194b064b042b0742073b8a395a543a24354b2b352b732703243614061435164b042b0b3106310321073b861b5a5b4a394ba7454b2b352b152b73243614061b321432194b064b042b0b960b1602160b72074206310321061b57385b352b152b05260527032325021505310) = box23926_6_gram5_run64 :=
  run_from_eq row23926Orientation.signs 32 37 0x60a4a693a0b2a37264b0a2b0ba4073b8a395a094a54354b2a0727042b732406194b064b042b0742073b8a395a543a24354b2b352b732703243614061435164b042b0b3106310321073b861b5a5b4a394ba7454b2b352b152b73243614061b321432194b064b042b0b960b1602160b72074206310321061b57385b352b152b05260527032325021505310 box23926_6_gram5_run0_eq (run_from_eq row23926Orientation.signs 32 5 0x60a4a693a0b2a37264b0a2b0ba4073b8a395a094a54354b2a0727042b732406194b064b042b0742073b8a395a543a24354b2b352b732703243614061435164b042b0b3106310321073b8 box23926_6_gram5_run32_eq (box23926_6_gram5_run64_eq))

def box23926_6_gram5 : Tree 12 := .close 69 0x60a4a693a0b2a37264b0a2b0ba4073b8a395a094a54354b2a0727042b732406194b064b042b0742073b8a395a543a24354b2b352b732703243614061435164b042b0b3106310321073b861b5a5b4a394ba7454b2b352b152b73243614061b321432194b064b042b0b960b1602160b72074206310321061b57385b352b152b05260527032325021505310
private theorem box23926_6_gram5_checked : box23926_6_gram5.checkToFrom row23926Orientation.signs (fun _ => false) box23926_6_gram4_left = true :=
  Tree.checkToFrom_close_eq box23926_6_gram5_run (by decide +kernel)

private def box23926_6_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram4_right.bind (run row23926Orientation.signs 32 0xa064a693a0b2a342ba40a6406310a3b943a9a043a072b352a342435142b09460ba403210a395a543a24354b2a072a34270424061435164b042b061b5a5b470b4a394ba74a24354b2a372b152b73243614061b32194b064b042b0b960b1602160b72074206310321061b573857053b152b0526052435121505310))).map Grid.toRows)
private def box23926_6_gram6_run0 : Option (Grid 12) := box23926_6_gram6_run0Rows.map Grid.ofRows
private theorem box23926_6_gram6_run0_eq : (box23926_6_gram4_right.bind (run row23926Orientation.signs 32 0xa064a693a0b2a342ba40a6406310a3b943a9a043a072b352a342435142b09460ba403210a395a543a24354b2a072a34270424061435164b042b061b5a5b470b4a394ba74a24354b2a372b152b73243614061b32194b064b042b0b960b1602160b72074206310321061b573857053b152b0526052435121505310)) = box23926_6_gram6_run0 := by decide +kernel

private def box23926_6_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23926_6_gram6_run0.bind (run row23926Orientation.signs 29 0xa064a693a0b2a342ba40a6406310a3b943a9a043a072b352a342435142b09460ba403210a395a543a24354b2a072a34270424061435164b042b0))).map Grid.toRows)
private def box23926_6_gram6_run32 : Option (Grid 12) := box23926_6_gram6_run32Rows.map Grid.ofRows
private theorem box23926_6_gram6_run32_eq : (box23926_6_gram6_run0.bind (run row23926Orientation.signs 29 0xa064a693a0b2a342ba40a6406310a3b943a9a043a072b352a342435142b09460ba403210a395a543a24354b2a072a34270424061435164b042b0)) = box23926_6_gram6_run32 := by decide +kernel

private theorem box23926_6_gram6_run : box23926_6_gram4_right.bind (run row23926Orientation.signs 61 0xa064a693a0b2a342ba40a6406310a3b943a9a043a072b352a342435142b09460ba403210a395a543a24354b2a072a34270424061435164b042b061b5a5b470b4a394ba74a24354b2a372b152b73243614061b32194b064b042b0b960b1602160b72074206310321061b573857053b152b0526052435121505310) = box23926_6_gram6_run32 :=
  run_from_eq row23926Orientation.signs 32 29 0xa064a693a0b2a342ba40a6406310a3b943a9a043a072b352a342435142b09460ba403210a395a543a24354b2a072a34270424061435164b042b061b5a5b470b4a394ba74a24354b2a372b152b73243614061b32194b064b042b0b960b1602160b72074206310321061b573857053b152b0526052435121505310 box23926_6_gram6_run0_eq (box23926_6_gram6_run32_eq)

def box23926_6_gram6 : Tree 12 := .close 61 0xa064a693a0b2a342ba40a6406310a3b943a9a043a072b352a342435142b09460ba403210a395a543a24354b2a072a34270424061435164b042b061b5a5b470b4a394ba74a24354b2a372b152b73243614061b32194b064b042b0b960b1602160b72074206310321061b573857053b152b0526052435121505310
private theorem box23926_6_gram6_checked : box23926_6_gram6.checkToFrom row23926Orientation.signs (fun _ => false) box23926_6_gram4_right = true :=
  Tree.checkToFrom_close_eq box23926_6_gram6_run (by decide +kernel)

def box23926_6_gram4 : Tree 12 := .split 14 0x54b2406164b042b0406164b070324061546021607385b05260525310 0 5 (197155284293066) box23926_6_gram5 box23926_6_gram6
private theorem box23926_6_gram4_checked : box23926_6_gram4.checkToFrom row23926Orientation.signs (fun _ => false) box23926_6_gram2_right = true :=
  Tree.checkToFrom_split_eq box23926_6_gram4_run box23926_6_gram4_left_eq box23926_6_gram4_right_eq box23926_6_gram5_checked box23926_6_gram6_checked

def box23926_6_gram2 : Tree 12 := .split 0 0x0 0 5 (187197762285224) box23926_6_gram3 box23926_6_gram4
private theorem box23926_6_gram2_checked : box23926_6_gram2.checkToFrom row23926Orientation.signs (fun _ => false) box23926_6_gram0_right = true :=
  Tree.checkToFrom_split_eq box23926_6_gram2_run box23926_6_gram2_left_eq box23926_6_gram2_right_eq box23926_6_gram3_checked box23926_6_gram4_checked

def box23926_6_gram0 : Tree 12 := .split 10 0x502121303210213032102130321042b6b0622160 0 5 (167282718269541) box23926_6_gram1 box23926_6_gram2
private theorem box23926_6_gram0_checked : box23926_6_gram0.checkToFrom row23926Orientation.signs (fun _ => false) box23926_6_start = true :=
  Tree.checkToFrom_split_eq box23926_6_gram0_run box23926_6_gram0_left_eq box23926_6_gram0_right_eq box23926_6_gram1_checked box23926_6_gram2_checked

def box23926_6 : CoherenceTree 12 := .box box23926_6_gram0

theorem box23926_6_checked : box23926_6.withAngles row23926Pattern row23926Orientation.signs row23926Cuts
    (fun _ _ => false) (206743370393976, 207112806300908) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row23926Pattern) (s := row23926Orientation.signs) (cuts := row23926Cuts)
    (finish := (fun _ _ => false)) (b := (206743370393976, 207112806300908)) (t := box23926_6_gram0)
    box23926_6_start_eq box23926_6_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
