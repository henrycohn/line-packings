module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part93.Row23817Box07.Bounds

/-! # Gram checks for row 23817 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box23817_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram38_right.bind (run row23817Orientation.signs 16 0x426121303210b162615260525461502121303210615221304210321021303210))).map Grid.toRows)
private def box23817_7_gram48_run0 : Option (Grid 12) := box23817_7_gram48_run0Rows.map Grid.ofRows
private theorem box23817_7_gram48_run0_eq : (box23817_7_gram38_right.bind (run row23817Orientation.signs 16 0x426121303210b162615260525461502121303210615221304210321021303210)) = box23817_7_gram48_run0 := by decide +kernel

private theorem box23817_7_gram48_run : box23817_7_gram38_right.bind (run row23817Orientation.signs 16 0x426121303210b162615260525461502121303210615221304210321021303210) = box23817_7_gram48_run0 :=
  box23817_7_gram48_run0_eq

private def box23817_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram48_run0 0 0 0 7 (188190182505289) false).map Grid.toRows)
private def box23817_7_gram48_left : Option (Grid 12) := box23817_7_gram48_leftRows.map Grid.ofRows
private theorem box23817_7_gram48_left_eq : splitChild? row23817Orientation.signs box23817_7_gram48_run0 0 0 0 7 (188190182505289) false = box23817_7_gram48_left := by decide +kernel

private def box23817_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram48_run0 0 0 0 7 (188190182505289) true).map Grid.toRows)
private def box23817_7_gram48_right : Option (Grid 12) := box23817_7_gram48_rightRows.map Grid.ofRows
private theorem box23817_7_gram48_right_eq : splitChild? row23817Orientation.signs box23817_7_gram48_run0 0 0 0 7 (188190182505289) true = box23817_7_gram48_right := by decide +kernel

private def box23817_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram48_left.bind (run row23817Orientation.signs 1 0x7320))).map Grid.toRows)
private def box23817_7_gram49_run0 : Option (Grid 12) := box23817_7_gram49_run0Rows.map Grid.ofRows
private theorem box23817_7_gram49_run0_eq : (box23817_7_gram48_left.bind (run row23817Orientation.signs 1 0x7320)) = box23817_7_gram49_run0 := by decide +kernel

private theorem box23817_7_gram49_run : box23817_7_gram48_left.bind (run row23817Orientation.signs 1 0x7320) = box23817_7_gram49_run0 :=
  box23817_7_gram49_run0_eq

private def box23817_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram49_run0 0 0 1 2 (92501184551429) false).map Grid.toRows)
private def box23817_7_gram49_left : Option (Grid 12) := box23817_7_gram49_leftRows.map Grid.ofRows
private theorem box23817_7_gram49_left_eq : splitChild? row23817Orientation.signs box23817_7_gram49_run0 0 0 1 2 (92501184551429) false = box23817_7_gram49_left := by decide +kernel

private def box23817_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram49_run0 0 0 1 2 (92501184551429) true).map Grid.toRows)
private def box23817_7_gram49_right : Option (Grid 12) := box23817_7_gram49_rightRows.map Grid.ofRows
private theorem box23817_7_gram49_right_eq : splitChild? row23817Orientation.signs box23817_7_gram49_run0 0 0 1 2 (92501184551429) true = box23817_7_gram49_right := by decide +kernel

private def box23817_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram49_left.bind (run row23817Orientation.signs 32 0xa176b0614061a64164b0a176b132b261b0614061a64164b0b382b132b261b061406164b0b382b1328271b261b061a072b1328132a243b382a3728271b261b960a243b182a372b162b062635261526052b34281328271425140517621732153214321502171203210))).map Grid.toRows)
private def box23817_7_gram50_run0 : Option (Grid 12) := box23817_7_gram50_run0Rows.map Grid.ofRows
private theorem box23817_7_gram50_run0_eq : (box23817_7_gram49_left.bind (run row23817Orientation.signs 32 0xa176b0614061a64164b0a176b132b261b0614061a64164b0b382b132b261b061406164b0b382b1328271b261b061a072b1328132a243b382a3728271b261b960a243b182a372b162b062635261526052b34281328271425140517621732153214321502171203210)) = box23817_7_gram50_run0 := by decide +kernel

private def box23817_7_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram50_run0.bind (run row23817Orientation.signs 20 0xa176b0614061a64164b0a176b132b261b0614061a64164b0b382b132b261b061406164b0b382b132))).map Grid.toRows)
private def box23817_7_gram50_run32 : Option (Grid 12) := box23817_7_gram50_run32Rows.map Grid.ofRows
private theorem box23817_7_gram50_run32_eq : (box23817_7_gram50_run0.bind (run row23817Orientation.signs 20 0xa176b0614061a64164b0a176b132b261b0614061a64164b0b382b132b261b061406164b0b382b132)) = box23817_7_gram50_run32 := by decide +kernel

private theorem box23817_7_gram50_run : box23817_7_gram49_left.bind (run row23817Orientation.signs 52 0xa176b0614061a64164b0a176b132b261b0614061a64164b0b382b132b261b061406164b0b382b1328271b261b061a072b1328132a243b382a3728271b261b960a243b182a372b162b062635261526052b34281328271425140517621732153214321502171203210) = box23817_7_gram50_run32 :=
  run_from_eq row23817Orientation.signs 32 20 0xa176b0614061a64164b0a176b132b261b0614061a64164b0b382b132b261b061406164b0b382b1328271b261b061a072b1328132a243b382a3728271b261b960a243b182a372b162b062635261526052b34281328271425140517621732153214321502171203210 box23817_7_gram50_run0_eq (box23817_7_gram50_run32_eq)

private def box23817_7_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram50_run32 0 0 0 7 (178913588560946) false).map Grid.toRows)
private def box23817_7_gram50_left : Option (Grid 12) := box23817_7_gram50_leftRows.map Grid.ofRows
private theorem box23817_7_gram50_left_eq : splitChild? row23817Orientation.signs box23817_7_gram50_run32 0 0 0 7 (178913588560946) false = box23817_7_gram50_left := by decide +kernel

private def box23817_7_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram50_run32 0 0 0 7 (178913588560946) true).map Grid.toRows)
private def box23817_7_gram50_right : Option (Grid 12) := box23817_7_gram50_rightRows.map Grid.ofRows
private theorem box23817_7_gram50_right_eq : splitChild? row23817Orientation.signs box23817_7_gram50_run32 0 0 0 7 (178913588560946) true = box23817_7_gram50_right := by decide +kernel

private def box23817_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram50_left.bind (run row23817Orientation.signs 23 0xa690a64040a9a076a094904343b242614061432194a064a0a6909460a640a07664b0a690a0764261a64176217120))).map Grid.toRows)
private def box23817_7_gram51_run0 : Option (Grid 12) := box23817_7_gram51_run0Rows.map Grid.ofRows
private theorem box23817_7_gram51_run0_eq : (box23817_7_gram50_left.bind (run row23817Orientation.signs 23 0xa690a64040a9a076a094904343b242614061432194a064a0a6909460a640a07664b0a690a0764261a64176217120)) = box23817_7_gram51_run0 := by decide +kernel

private theorem box23817_7_gram51_run : box23817_7_gram50_left.bind (run row23817Orientation.signs 23 0xa690a64040a9a076a094904343b242614061432194a064a0a6909460a640a07664b0a690a0764261a64176217120) = box23817_7_gram51_run0 :=
  box23817_7_gram51_run0_eq

def box23817_7_gram51 : Tree 12 := .close 23 0xa690a64040a9a076a094904343b242614061432194a064a0a6909460a640a07664b0a690a0764261a64176217120
private theorem box23817_7_gram51_checked : box23817_7_gram51.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram50_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram51_run (by decide +kernel)

private def box23817_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram50_right.bind (run row23817Orientation.signs 32 0xb142b13242b1b2714271b74174a994a797a4b382b13282717461762194b064b09760716094a790b3b083b963b2639753b3827532813280328271b761746140617621b32164b073207120))).map Grid.toRows)
private def box23817_7_gram52_run0 : Option (Grid 12) := box23817_7_gram52_run0Rows.map Grid.ofRows
private theorem box23817_7_gram52_run0_eq : (box23817_7_gram50_right.bind (run row23817Orientation.signs 32 0xb142b13242b1b2714271b74174a994a797a4b382b13282717461762194b064b09760716094a790b3b083b963b2639753b3827532813280328271b761746140617621b32164b073207120)) = box23817_7_gram52_run0 := by decide +kernel

private def box23817_7_gram52_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram52_run0.bind (run row23817Orientation.signs 5 0xb142b13242b1b2714271))).map Grid.toRows)
private def box23817_7_gram52_run32 : Option (Grid 12) := box23817_7_gram52_run32Rows.map Grid.ofRows
private theorem box23817_7_gram52_run32_eq : (box23817_7_gram52_run0.bind (run row23817Orientation.signs 5 0xb142b13242b1b2714271)) = box23817_7_gram52_run32 := by decide +kernel

private theorem box23817_7_gram52_run : box23817_7_gram50_right.bind (run row23817Orientation.signs 37 0xb142b13242b1b2714271b74174a994a797a4b382b13282717461762194b064b09760716094a790b3b083b963b2639753b3827532813280328271b761746140617621b32164b073207120) = box23817_7_gram52_run32 :=
  run_from_eq row23817Orientation.signs 32 5 0xb142b13242b1b2714271b74174a994a797a4b382b13282717461762194b064b09760716094a790b3b083b963b2639753b3827532813280328271b761746140617621b32164b073207120 box23817_7_gram52_run0_eq (box23817_7_gram52_run32_eq)

def box23817_7_gram52 : Tree 12 := .close 37 0xb142b13242b1b2714271b74174a994a797a4b382b13282717461762194b064b09760716094a790b3b083b963b2639753b3827532813280328271b761746140617621b32164b073207120
private theorem box23817_7_gram52_checked : box23817_7_gram52.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram50_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram52_run (by decide +kernel)

def box23817_7_gram50 : Tree 12 := .split 52 0xa176b0614061a64164b0a176b132b261b0614061a64164b0b382b132b261b061406164b0b382b1328271b261b061a072b1328132a243b382a3728271b261b960a243b182a372b162b062635261526052b34281328271425140517621732153214321502171203210 0 7 (178913588560946) box23817_7_gram51 box23817_7_gram52
private theorem box23817_7_gram50_checked : box23817_7_gram50.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram49_left = true :=
  Tree.checkToFrom_split_eq box23817_7_gram50_run box23817_7_gram50_left_eq box23817_7_gram50_right_eq box23817_7_gram51_checked box23817_7_gram52_checked

private def box23817_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram49_right.bind (run row23817Orientation.signs 32 0x74a994a797a49753753274617621532164b0946021307120321074a973b894a76052b732746140617621502194b064b0b960213071203210b083b963b2639753b382b362b062635261526052b34275328032827142514051732153215021213071203210))).map Grid.toRows)
private def box23817_7_gram53_run0 : Option (Grid 12) := box23817_7_gram53_run0Rows.map Grid.ofRows
private theorem box23817_7_gram53_run0_eq : (box23817_7_gram49_right.bind (run row23817Orientation.signs 32 0x74a994a797a49753753274617621532164b0946021307120321074a973b894a76052b732746140617621502194b064b0b960213071203210b083b963b2639753b382b362b062635261526052b34275328032827142514051732153215021213071203210)) = box23817_7_gram53_run0 := by decide +kernel

private def box23817_7_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram53_run0.bind (run row23817Orientation.signs 18 0x74a994a797a49753753274617621532164b0946021307120321074a973b894a76052b732))).map Grid.toRows)
private def box23817_7_gram53_run32 : Option (Grid 12) := box23817_7_gram53_run32Rows.map Grid.ofRows
private theorem box23817_7_gram53_run32_eq : (box23817_7_gram53_run0.bind (run row23817Orientation.signs 18 0x74a994a797a49753753274617621532164b0946021307120321074a973b894a76052b732)) = box23817_7_gram53_run32 := by decide +kernel

private theorem box23817_7_gram53_run : box23817_7_gram49_right.bind (run row23817Orientation.signs 50 0x74a994a797a49753753274617621532164b0946021307120321074a973b894a76052b732746140617621502194b064b0b960213071203210b083b963b2639753b382b362b062635261526052b34275328032827142514051732153215021213071203210) = box23817_7_gram53_run32 :=
  run_from_eq row23817Orientation.signs 32 18 0x74a994a797a49753753274617621532164b0946021307120321074a973b894a76052b732746140617621502194b064b0b960213071203210b083b963b2639753b382b362b062635261526052b34275328032827142514051732153215021213071203210 box23817_7_gram53_run0_eq (box23817_7_gram53_run32_eq)

def box23817_7_gram53 : Tree 12 := .close 50 0x74a994a797a49753753274617621532164b0946021307120321074a973b894a76052b732746140617621502194b064b0b960213071203210b083b963b2639753b382b362b062635261526052b34275328032827142514051732153215021213071203210
private theorem box23817_7_gram53_checked : box23817_7_gram53.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram53_run (by decide +kernel)

def box23817_7_gram49 : Tree 12 := .split 1 0x7320 1 2 (92501184551429) box23817_7_gram50 box23817_7_gram53
private theorem box23817_7_gram49_checked : box23817_7_gram49.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box23817_7_gram49_run box23817_7_gram49_left_eq box23817_7_gram49_right_eq box23817_7_gram50_checked box23817_7_gram53_checked

private def box23817_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram48_right.bind (run row23817Orientation.signs 28 0x9176b382b1328271b261b061406164b097607160b132b261b0614061762164b0b382b1328271b261b0617160b132b3828271762173207120))).map Grid.toRows)
private def box23817_7_gram54_run0 : Option (Grid 12) := box23817_7_gram54_run0Rows.map Grid.ofRows
private theorem box23817_7_gram54_run0_eq : (box23817_7_gram48_right.bind (run row23817Orientation.signs 28 0x9176b382b1328271b261b061406164b097607160b132b261b0614061762164b0b382b1328271b261b0617160b132b3828271762173207120)) = box23817_7_gram54_run0 := by decide +kernel

private theorem box23817_7_gram54_run : box23817_7_gram48_right.bind (run row23817Orientation.signs 28 0x9176b382b1328271b261b061406164b097607160b132b261b0614061762164b0b382b1328271b261b0617160b132b3828271762173207120) = box23817_7_gram54_run0 :=
  box23817_7_gram54_run0_eq

private def box23817_7_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram54_run0 0 0 1 2 (92501184551429) false).map Grid.toRows)
private def box23817_7_gram54_left : Option (Grid 12) := box23817_7_gram54_leftRows.map Grid.ofRows
private theorem box23817_7_gram54_left_eq : splitChild? row23817Orientation.signs box23817_7_gram54_run0 0 0 1 2 (92501184551429) false = box23817_7_gram54_left := by decide +kernel

private def box23817_7_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row23817Orientation.signs box23817_7_gram54_run0 0 0 1 2 (92501184551429) true).map Grid.toRows)
private def box23817_7_gram54_right : Option (Grid 12) := box23817_7_gram54_rightRows.map Grid.ofRows
private theorem box23817_7_gram54_right_eq : splitChild? row23817Orientation.signs box23817_7_gram54_run0 0 0 1 2 (92501184551429) true = box23817_7_gram54_right := by decide +kernel

private def box23817_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram54_left.bind (run row23817Orientation.signs 32 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963a54384b263b243b2b382a372b732b53285327532543242b1b781827184617461b2614261b7218621b32164b0b9607160813073b8a57685b382b390b380b3b193b083b963b2639163a24343b2b382a372b362b1629162b062635261526052b7328132803242b18271b261406192317621b321732153214321502164b071203210))).map Grid.toRows)
private def box23817_7_gram55_run0 : Option (Grid 12) := box23817_7_gram55_run0Rows.map Grid.ofRows
private theorem box23817_7_gram55_run0_eq : (box23817_7_gram54_left.bind (run row23817Orientation.signs 32 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963a54384b263b243b2b382a372b732b53285327532543242b1b781827184617461b2614261b7218621b32164b0b9607160813073b8a57685b382b390b380b3b193b083b963b2639163a24343b2b382a372b362b1629162b062635261526052b7328132803242b18271b261406192317621b321732153214321502164b071203210)) = box23817_7_gram55_run0 := by decide +kernel

private def box23817_7_gram55_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram55_run0.bind (run row23817Orientation.signs 32 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963a54384b263b243b2b382a372b732b53285327532543242b1b781827184617461b2614261b7218621b32164b0b9607160813073b8a57685b382b390b380b3b193))).map Grid.toRows)
private def box23817_7_gram55_run32 : Option (Grid 12) := box23817_7_gram55_run32Rows.map Grid.ofRows
private theorem box23817_7_gram55_run32_eq : (box23817_7_gram55_run0.bind (run row23817Orientation.signs 32 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963a54384b263b243b2b382a372b732b53285327532543242b1b781827184617461b2614261b7218621b32164b0b9607160813073b8a57685b382b390b380b3b193)) = box23817_7_gram55_run32 := by decide +kernel

private def box23817_7_gram55_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram55_run32.bind (run row23817Orientation.signs 17 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963))).map Grid.toRows)
private def box23817_7_gram55_run64 : Option (Grid 12) := box23817_7_gram55_run64Rows.map Grid.ofRows
private theorem box23817_7_gram55_run64_eq : (box23817_7_gram55_run32.bind (run row23817Orientation.signs 17 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963)) = box23817_7_gram55_run64 := by decide +kernel

private theorem box23817_7_gram55_run : box23817_7_gram54_left.bind (run row23817Orientation.signs 81 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963a54384b263b243b2b382a372b732b53285327532543242b1b781827184617461b2614261b7218621b32164b0b9607160813073b8a57685b382b390b380b3b193b083b963b2639163a24343b2b382a372b362b1629162b062635261526052b7328132803242b18271b261406192317621b321732153214321502164b071203210) = box23817_7_gram55_run64 :=
  run_from_eq row23817Orientation.signs 32 49 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963a54384b263b243b2b382a372b732b53285327532543242b1b781827184617461b2614261b7218621b32164b0b9607160813073b8a57685b382b390b380b3b193b083b963b2639163a24343b2b382a372b362b1629162b062635261526052b7328132803242b18271b261406192317621b321732153214321502164b071203210 box23817_7_gram55_run0_eq (run_from_eq row23817Orientation.signs 32 17 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963a54384b263b243b2b382a372b732b53285327532543242b1b781827184617461b2614261b7218621b32164b0b9607160813073b8a57685b382b390b380b3b193 box23817_7_gram55_run32_eq (box23817_7_gram55_run64_eq))

def box23817_7_gram55 : Tree 12 := .close 81 0x53a7a597a58753b6a895a39597857385a875a584a87498b397b395b385b354b3b963a54384b263b243b2b382a372b732b53285327532543242b1b781827184617461b2614261b7218621b32164b0b9607160813073b8a57685b382b390b380b3b193b083b963b2639163a24343b2b382a372b362b1629162b062635261526052b7328132803242b18271b261406192317621b321732153214321502164b071203210
private theorem box23817_7_gram55_checked : box23817_7_gram55.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram54_left = true :=
  Tree.checkToFrom_close_eq box23817_7_gram55_run (by decide +kernel)

private def box23817_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box23817_7_gram54_right.bind (run row23817Orientation.signs 25 0xb172b732b1327132b781b26121307120321073b8b382b362b16263526152b732b13281328271b26173215321213071203210))).map Grid.toRows)
private def box23817_7_gram56_run0 : Option (Grid 12) := box23817_7_gram56_run0Rows.map Grid.ofRows
private theorem box23817_7_gram56_run0_eq : (box23817_7_gram54_right.bind (run row23817Orientation.signs 25 0xb172b732b1327132b781b26121307120321073b8b382b362b16263526152b732b13281328271b26173215321213071203210)) = box23817_7_gram56_run0 := by decide +kernel

private theorem box23817_7_gram56_run : box23817_7_gram54_right.bind (run row23817Orientation.signs 25 0xb172b732b1327132b781b26121307120321073b8b382b362b16263526152b732b13281328271b26173215321213071203210) = box23817_7_gram56_run0 :=
  box23817_7_gram56_run0_eq

def box23817_7_gram56 : Tree 12 := .close 25 0xb172b732b1327132b781b26121307120321073b8b382b362b16263526152b732b13281328271b26173215321213071203210
private theorem box23817_7_gram56_checked : box23817_7_gram56.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram54_right = true :=
  Tree.checkToFrom_close_eq box23817_7_gram56_run (by decide +kernel)

def box23817_7_gram54 : Tree 12 := .split 28 0x9176b382b1328271b261b061406164b097607160b132b261b0614061762164b0b382b1328271b261b0617160b132b3828271762173207120 1 2 (92501184551429) box23817_7_gram55 box23817_7_gram56
private theorem box23817_7_gram54_checked : box23817_7_gram54.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram54_run box23817_7_gram54_left_eq box23817_7_gram54_right_eq box23817_7_gram55_checked box23817_7_gram56_checked

def box23817_7_gram48 : Tree 12 := .split 16 0x426121303210b162615260525461502121303210615221304210321021303210 0 7 (188190182505289) box23817_7_gram49 box23817_7_gram54
theorem box23817_7_gram48_checked : box23817_7_gram48.checkToFrom row23817Orientation.signs (fun _ => false) box23817_7_gram38_right = true :=
  Tree.checkToFrom_split_eq box23817_7_gram48_run box23817_7_gram48_left_eq box23817_7_gram48_right_eq box23817_7_gram49_checked box23817_7_gram54_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
