module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part85.Row22753Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 22753 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box22753_3_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row22753Pattern row22753Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box22753_3_start : Option (Grid 12) := box22753_3_startRows.map Grid.ofRows
private theorem box22753_3_start_eq : (some (angleStart row22753Pattern row22753Cuts (207482242207841, 207851678114774))) = box22753_3_start := by decide +kernel

private def box22753_3_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_start.bind (run row22753Orientation.signs 14 0x43616352a15221303210b16421303210867173518531649021602130))).map Grid.toRows)
private def box22753_3_gram0_run0 : Option (Grid 12) := box22753_3_gram0_run0Rows.map Grid.ofRows
private theorem box22753_3_gram0_run0_eq : (box22753_3_start.bind (run row22753Orientation.signs 14 0x43616352a15221303210b16421303210867173518531649021602130)) = box22753_3_gram0_run0 := by decide +kernel

private theorem box22753_3_gram0_run : box22753_3_start.bind (run row22753Orientation.signs 14 0x43616352a15221303210b16421303210867173518531649021602130) = box22753_3_gram0_run0 :=
  box22753_3_gram0_run0_eq

private def box22753_3_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_3_gram0_run0 0 0 1 2 (85413009912387) false).map Grid.toRows)
private def box22753_3_gram0_left : Option (Grid 12) := box22753_3_gram0_leftRows.map Grid.ofRows
private theorem box22753_3_gram0_left_eq : splitChild? row22753Orientation.signs box22753_3_gram0_run0 0 0 1 2 (85413009912387) false = box22753_3_gram0_left := by decide +kernel

private def box22753_3_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_3_gram0_run0 0 0 1 2 (85413009912387) true).map Grid.toRows)
private def box22753_3_gram0_right : Option (Grid 12) := box22753_3_gram0_rightRows.map Grid.ofRows
private theorem box22753_3_gram0_right_eq : splitChild? row22753Orientation.signs box22753_3_gram0_run0 0 0 1 2 (85413009912387) true = box22753_3_gram0_right := by decide +kernel

private def box22753_3_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram0_left.bind (run row22753Orientation.signs 32 0xa265a13286b1b061a051a621a640a265b1a2a132a051a621a265b083a132a621a640a26580614061a051a621649061526052b132a13286b14061502164902160a6403210a395b3a2b1a2615260524061a051532150216490216061526052a1324061a321502164902160b1a5a395a1526052b5324061a34153216021502161203210))).map Grid.toRows)
private def box22753_3_gram1_run0 : Option (Grid 12) := box22753_3_gram1_run0Rows.map Grid.ofRows
private theorem box22753_3_gram1_run0_eq : (box22753_3_gram0_left.bind (run row22753Orientation.signs 32 0xa265a13286b1b061a051a621a640a265b1a2a132a051a621a265b083a132a621a640a26580614061a051a621649061526052b132a13286b14061502164902160a6403210a395b3a2b1a2615260524061a051532150216490216061526052a1324061a321502164902160b1a5a395a1526052b5324061a34153216021502161203210)) = box22753_3_gram1_run0 := by decide +kernel

private def box22753_3_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram1_run0.bind (run row22753Orientation.signs 32 0xa265a13286b1b061a051a621a640a265b1a2a132a051a621a265b083a132a621a640a26580614061a051a621649061526052b132a13286b14061502164902160a640))).map Grid.toRows)
private def box22753_3_gram1_run32 : Option (Grid 12) := box22753_3_gram1_run32Rows.map Grid.ofRows
private theorem box22753_3_gram1_run32_eq : (box22753_3_gram1_run0.bind (run row22753Orientation.signs 32 0xa265a13286b1b061a051a621a640a265b1a2a132a051a621a265b083a132a621a640a26580614061a051a621649061526052b132a13286b14061502164902160a640)) = box22753_3_gram1_run32 := by decide +kernel

private def box22753_3_gram1_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram1_run32.bind (run row22753Orientation.signs 1 0xa265))).map Grid.toRows)
private def box22753_3_gram1_run64 : Option (Grid 12) := box22753_3_gram1_run64Rows.map Grid.ofRows
private theorem box22753_3_gram1_run64_eq : (box22753_3_gram1_run32.bind (run row22753Orientation.signs 1 0xa265)) = box22753_3_gram1_run64 := by decide +kernel

private theorem box22753_3_gram1_run : box22753_3_gram0_left.bind (run row22753Orientation.signs 65 0xa265a13286b1b061a051a621a640a265b1a2a132a051a621a265b083a132a621a640a26580614061a051a621649061526052b132a13286b14061502164902160a6403210a395b3a2b1a2615260524061a051532150216490216061526052a1324061a321502164902160b1a5a395a1526052b5324061a34153216021502161203210) = box22753_3_gram1_run64 :=
  run_from_eq row22753Orientation.signs 32 33 0xa265a13286b1b061a051a621a640a265b1a2a132a051a621a265b083a132a621a640a26580614061a051a621649061526052b132a13286b14061502164902160a6403210a395b3a2b1a2615260524061a051532150216490216061526052a1324061a321502164902160b1a5a395a1526052b5324061a34153216021502161203210 box22753_3_gram1_run0_eq (run_from_eq row22753Orientation.signs 32 1 0xa265a13286b1b061a051a621a640a265b1a2a132a051a621a265b083a132a621a640a26580614061a051a621649061526052b132a13286b14061502164902160a640 box22753_3_gram1_run32_eq (box22753_3_gram1_run64_eq))

private def box22753_3_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_3_gram1_run64 0 0 1 2 (72241700169985) false).map Grid.toRows)
private def box22753_3_gram1_left : Option (Grid 12) := box22753_3_gram1_leftRows.map Grid.ofRows
private theorem box22753_3_gram1_left_eq : splitChild? row22753Orientation.signs box22753_3_gram1_run64 0 0 1 2 (72241700169985) false = box22753_3_gram1_left := by decide +kernel

private def box22753_3_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_3_gram1_run64 0 0 1 2 (72241700169985) true).map Grid.toRows)
private def box22753_3_gram1_right : Option (Grid 12) := box22753_3_gram1_rightRows.map Grid.ofRows
private theorem box22753_3_gram1_right_eq : splitChild? row22753Orientation.signs box22753_3_gram1_run64 0 0 1 2 (72241700169985) true = box22753_3_gram1_right := by decide +kernel

private def box22753_3_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram1_left.bind (run row22753Orientation.signs 25 0x87b282b1b7818271b761b26176212160b18671a48163a1b2b1a26352a73286b18671b26132517621a32163216021b1606120))).map Grid.toRows)
private def box22753_3_gram2_run0 : Option (Grid 12) := box22753_3_gram2_run0Rows.map Grid.ofRows
private theorem box22753_3_gram2_run0_eq : (box22753_3_gram1_left.bind (run row22753Orientation.signs 25 0x87b282b1b7818271b761b26176212160b18671a48163a1b2b1a26352a73286b18671b26132517621a32163216021b1606120)) = box22753_3_gram2_run0 := by decide +kernel

private theorem box22753_3_gram2_run : box22753_3_gram1_left.bind (run row22753Orientation.signs 25 0x87b282b1b7818271b761b26176212160b18671a48163a1b2b1a26352a73286b18671b26132517621a32163216021b1606120) = box22753_3_gram2_run0 :=
  box22753_3_gram2_run0_eq

def box22753_3_gram2 : Tree 12 := .close 25 0x87b282b1b7818271b761b26176212160b18671a48163a1b2b1a26352a73286b18671b26132517621a32163216021b1606120
private theorem box22753_3_gram2_checked : box22753_3_gram2.checkToFrom row22753Orientation.signs (fun _ => false) box22753_3_gram1_left = true :=
  Tree.checkToFrom_close_eq box22753_3_gram2_run (by decide +kernel)

private def box22753_3_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram1_right.bind (run row22753Orientation.signs 32 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186a26571a4a67498638163a3b2b3a2b1a2a73286b176b1b781b761b2614061a6217621a321649073b8b187a26571a48163a3b2a1b2b3a2b1a2a7328532a13286b1b761b26170614061a6418631a6217621a3216490b160a395a26571a4b083b3a2b1a2635261526052a732a132813282618231a621a321732153215021a6403210))).map Grid.toRows)
private def box22753_3_gram3_run0 : Option (Grid 12) := box22753_3_gram3_run0Rows.map Grid.ofRows
private theorem box22753_3_gram3_run0_eq : (box22753_3_gram1_right.bind (run row22753Orientation.signs 32 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186a26571a4a67498638163a3b2b3a2b1a2a73286b176b1b781b761b2614061a6217621a321649073b8b187a26571a48163a3b2a1b2b3a2b1a2a7328532a13286b1b761b26170614061a6418631a6217621a3216490b160a395a26571a4b083b3a2b1a2635261526052a732a132813282618231a621a321732153215021a6403210)) = box22753_3_gram3_run0 := by decide +kernel

private def box22753_3_gram3_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram3_run0.bind (run row22753Orientation.signs 32 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186a26571a4a67498638163a3b2b3a2b1a2a73286b176b1b781b761b2614061a6217621a321649073b8b187a26571a48163a3b2a1b2b3a2b1a2a7328532a13286b1))).map Grid.toRows)
private def box22753_3_gram3_run32 : Option (Grid 12) := box22753_3_gram3_run32Rows.map Grid.ofRows
private theorem box22753_3_gram3_run32_eq : (box22753_3_gram3_run0.bind (run row22753Orientation.signs 32 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186a26571a4a67498638163a3b2b3a2b1a2a73286b176b1b781b761b2614061a6217621a321649073b8b187a26571a48163a3b2a1b2b3a2b1a2a7328532a13286b1)) = box22753_3_gram3_run32 := by decide +kernel

private def box22753_3_gram3_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram3_run32.bind (run row22753Orientation.signs 32 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186))).map Grid.toRows)
private def box22753_3_gram3_run64 : Option (Grid 12) := box22753_3_gram3_run64Rows.map Grid.ofRows
private theorem box22753_3_gram3_run64_eq : (box22753_3_gram3_run32.bind (run row22753Orientation.signs 32 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186)) = box22753_3_gram3_run64 := by decide +kernel

private def box22753_3_gram3_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram3_run64.bind (run row22753Orientation.signs 12 0x72414231431043b840b7b4a7b48742872187829671867086))).map Grid.toRows)
private def box22753_3_gram3_run96 : Option (Grid 12) := box22753_3_gram3_run96Rows.map Grid.ofRows
private theorem box22753_3_gram3_run96_eq : (box22753_3_gram3_run64.bind (run row22753Orientation.signs 12 0x72414231431043b840b7b4a7b48742872187829671867086)) = box22753_3_gram3_run96 := by decide +kernel

private theorem box22753_3_gram3_run : box22753_3_gram1_right.bind (run row22753Orientation.signs 108 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186a26571a4a67498638163a3b2b3a2b1a2a73286b176b1b781b761b2614061a6217621a321649073b8b187a26571a48163a3b2a1b2b3a2b1a2a7328532a13286b1b761b26170614061a6418631a6217621a3216490b160a395a26571a4b083b3a2b1a2635261526052a732a132813282618231a621a321732153215021a6403210) = box22753_3_gram3_run96 :=
  run_from_eq row22753Orientation.signs 32 76 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186a26571a4a67498638163a3b2b3a2b1a2a73286b176b1b781b761b2614061a6217621a321649073b8b187a26571a48163a3b2a1b2b3a2b1a2a7328532a13286b1b761b26170614061a6418631a6217621a3216490b160a395a26571a4b083b3a2b1a2635261526052a732a132813282618231a621a321732153215021a6403210 box22753_3_gram3_run0_eq (run_from_eq row22753Orientation.signs 32 44 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186a26571a4a67498638163a3b2b3a2b1a2a73286b176b1b781b761b2614061a6217621a321649073b8b187a26571a48163a3b2a1b2b3a2b1a2a7328532a13286b1 box22753_3_gram3_run32_eq (run_from_eq row22753Orientation.signs 32 12 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186 box22753_3_gram3_run64_eq (box22753_3_gram3_run96_eq)))

def box22753_3_gram3 : Tree 12 := .close 108 0x72414231431043b840b7b4a7b487428721878296718670868476719492a3b0839863a7539753a253a3b273b2b3a2b3827562a73286b176b1b78186718271b7618461b2618261b06140617621b321649073b8b18795869186a26571a4a67498638163a3b2b3a2b1a2a73286b176b1b781b761b2614061a6217621a321649073b8b187a26571a48163a3b2a1b2b3a2b1a2a7328532a13286b1b761b26170614061a6418631a6217621a3216490b160a395a26571a4b083b3a2b1a2635261526052a732a132813282618231a621a321732153215021a6403210
private theorem box22753_3_gram3_checked : box22753_3_gram3.checkToFrom row22753Orientation.signs (fun _ => false) box22753_3_gram1_right = true :=
  Tree.checkToFrom_close_eq box22753_3_gram3_run (by decide +kernel)

def box22753_3_gram1 : Tree 12 := .split 65 0xa265a13286b1b061a051a621a640a265b1a2a132a051a621a265b083a132a621a640a26580614061a051a621649061526052b132a13286b14061502164902160a6403210a395b3a2b1a2615260524061a051532150216490216061526052a1324061a321502164902160b1a5a395a1526052b5324061a34153216021502161203210 1 2 (72241700169985) box22753_3_gram2 box22753_3_gram3
private theorem box22753_3_gram1_checked : box22753_3_gram1.checkToFrom row22753Orientation.signs (fun _ => false) box22753_3_gram0_left = true :=
  Tree.checkToFrom_split_eq box22753_3_gram1_run box22753_3_gram1_left_eq box22753_3_gram1_right_eq box22753_3_gram2_checked box22753_3_gram3_checked

private def box22753_3_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram0_right.bind (run row22753Orientation.signs 32 0xa1b2b1a26152813286b1826182316490b16021303210b083b3a2b1a261526052a13286b1b0618061a3215021a3b2b321a321b1a2b06221303210b1a5a1b2b1626152b532b13221303210))).map Grid.toRows)
private def box22753_3_gram4_run0 : Option (Grid 12) := box22753_3_gram4_run0Rows.map Grid.ofRows
private theorem box22753_3_gram4_run0_eq : (box22753_3_gram0_right.bind (run row22753Orientation.signs 32 0xa1b2b1a26152813286b1826182316490b16021303210b083b3a2b1a261526052a13286b1b0618061a3215021a3b2b321a321b1a2b06221303210b1a5a1b2b1626152b532b13221303210)) = box22753_3_gram4_run0 := by decide +kernel

private def box22753_3_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram4_run0.bind (run row22753Orientation.signs 5 0xa1b2b1a26152813286b1))).map Grid.toRows)
private def box22753_3_gram4_run32 : Option (Grid 12) := box22753_3_gram4_run32Rows.map Grid.ofRows
private theorem box22753_3_gram4_run32_eq : (box22753_3_gram4_run0.bind (run row22753Orientation.signs 5 0xa1b2b1a26152813286b1)) = box22753_3_gram4_run32 := by decide +kernel

private theorem box22753_3_gram4_run : box22753_3_gram0_right.bind (run row22753Orientation.signs 37 0xa1b2b1a26152813286b1826182316490b16021303210b083b3a2b1a261526052a13286b1b0618061a3215021a3b2b321a321b1a2b06221303210b1a5a1b2b1626152b532b13221303210) = box22753_3_gram4_run32 :=
  run_from_eq row22753Orientation.signs 32 5 0xa1b2b1a26152813286b1826182316490b16021303210b083b3a2b1a261526052a13286b1b0618061a3215021a3b2b321a321b1a2b06221303210b1a5a1b2b1626152b532b13221303210 box22753_3_gram4_run0_eq (box22753_3_gram4_run32_eq)

private def box22753_3_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_3_gram4_run32 0 0 1 2 (94781215249893) false).map Grid.toRows)
private def box22753_3_gram4_left : Option (Grid 12) := box22753_3_gram4_leftRows.map Grid.ofRows
private theorem box22753_3_gram4_left_eq : splitChild? row22753Orientation.signs box22753_3_gram4_run32 0 0 1 2 (94781215249893) false = box22753_3_gram4_left := by decide +kernel

private def box22753_3_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22753Orientation.signs box22753_3_gram4_run32 0 0 1 2 (94781215249893) true).map Grid.toRows)
private def box22753_3_gram4_right : Option (Grid 12) := box22753_3_gram4_rightRows.map Grid.ofRows
private theorem box22753_3_gram4_right_eq : splitChild? row22753Orientation.signs box22753_3_gram4_run32 0 0 1 2 (94781215249893) true = box22753_3_gram4_right := by decide +kernel

private def box22753_3_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram4_left.bind (run row22753Orientation.signs 32 0x60a9a6b8a8b6a0b6a865a974a67490a3a693b083a7539753a3b2b3a2b382a73286b1b281b2618261a051862176218521b321a321a940a095a253a3b2a1b2b1a2b18263526152605275328132713286b1b26182614061a0518231a32173215321602150213210))).map Grid.toRows)
private def box22753_3_gram5_run0 : Option (Grid 12) := box22753_3_gram5_run0Rows.map Grid.ofRows
private theorem box22753_3_gram5_run0_eq : (box22753_3_gram4_left.bind (run row22753Orientation.signs 32 0x60a9a6b8a8b6a0b6a865a974a67490a3a693b083a7539753a3b2b3a2b382a73286b1b281b2618261a051862176218521b321a321a940a095a253a3b2a1b2b1a2b18263526152605275328132713286b1b26182614061a0518231a32173215321602150213210)) = box22753_3_gram5_run0 := by decide +kernel

private def box22753_3_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram5_run0.bind (run row22753Orientation.signs 19 0x60a9a6b8a8b6a0b6a865a974a67490a3a693b083a7539753a3b2b3a2b382a73286b1b281b261))).map Grid.toRows)
private def box22753_3_gram5_run32 : Option (Grid 12) := box22753_3_gram5_run32Rows.map Grid.ofRows
private theorem box22753_3_gram5_run32_eq : (box22753_3_gram5_run0.bind (run row22753Orientation.signs 19 0x60a9a6b8a8b6a0b6a865a974a67490a3a693b083a7539753a3b2b3a2b382a73286b1b281b261)) = box22753_3_gram5_run32 := by decide +kernel

private theorem box22753_3_gram5_run : box22753_3_gram4_left.bind (run row22753Orientation.signs 51 0x60a9a6b8a8b6a0b6a865a974a67490a3a693b083a7539753a3b2b3a2b382a73286b1b281b2618261a051862176218521b321a321a940a095a253a3b2a1b2b1a2b18263526152605275328132713286b1b26182614061a0518231a32173215321602150213210) = box22753_3_gram5_run32 :=
  run_from_eq row22753Orientation.signs 32 19 0x60a9a6b8a8b6a0b6a865a974a67490a3a693b083a7539753a3b2b3a2b382a73286b1b281b2618261a051862176218521b321a321a940a095a253a3b2a1b2b1a2b18263526152605275328132713286b1b26182614061a0518231a32173215321602150213210 box22753_3_gram5_run0_eq (box22753_3_gram5_run32_eq)

def box22753_3_gram5 : Tree 12 := .close 51 0x60a9a6b8a8b6a0b6a865a974a67490a3a693b083a7539753a3b2b3a2b382a73286b1b281b2618261a051862176218521b321a321a940a095a253a3b2a1b2b1a2b18263526152605275328132713286b1b26182614061a0518231a32173215321602150213210
private theorem box22753_3_gram5_checked : box22753_3_gram5.checkToFrom row22753Orientation.signs (fun _ => false) box22753_3_gram4_left = true :=
  Tree.checkToFrom_close_eq box22753_3_gram5_run (by decide +kernel)

private def box22753_3_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22753_3_gram4_right.bind (run row22753Orientation.signs 12 0x8162813286b1826182313210b1a2b1828132823121303210))).map Grid.toRows)
private def box22753_3_gram6_run0 : Option (Grid 12) := box22753_3_gram6_run0Rows.map Grid.ofRows
private theorem box22753_3_gram6_run0_eq : (box22753_3_gram4_right.bind (run row22753Orientation.signs 12 0x8162813286b1826182313210b1a2b1828132823121303210)) = box22753_3_gram6_run0 := by decide +kernel

private theorem box22753_3_gram6_run : box22753_3_gram4_right.bind (run row22753Orientation.signs 12 0x8162813286b1826182313210b1a2b1828132823121303210) = box22753_3_gram6_run0 :=
  box22753_3_gram6_run0_eq

def box22753_3_gram6 : Tree 12 := .close 12 0x8162813286b1826182313210b1a2b1828132823121303210
private theorem box22753_3_gram6_checked : box22753_3_gram6.checkToFrom row22753Orientation.signs (fun _ => false) box22753_3_gram4_right = true :=
  Tree.checkToFrom_close_eq box22753_3_gram6_run (by decide +kernel)

def box22753_3_gram4 : Tree 12 := .split 37 0xa1b2b1a26152813286b1826182316490b16021303210b083b3a2b1a261526052a13286b1b0618061a3215021a3b2b321a321b1a2b06221303210b1a5a1b2b1626152b532b13221303210 1 2 (94781215249893) box22753_3_gram5 box22753_3_gram6
private theorem box22753_3_gram4_checked : box22753_3_gram4.checkToFrom row22753Orientation.signs (fun _ => false) box22753_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box22753_3_gram4_run box22753_3_gram4_left_eq box22753_3_gram4_right_eq box22753_3_gram5_checked box22753_3_gram6_checked

def box22753_3_gram0 : Tree 12 := .split 14 0x43616352a15221303210b16421303210867173518531649021602130 1 2 (85413009912387) box22753_3_gram1 box22753_3_gram4
private theorem box22753_3_gram0_checked : box22753_3_gram0.checkToFrom row22753Orientation.signs (fun _ => false) box22753_3_start = true :=
  Tree.checkToFrom_split_eq box22753_3_gram0_run box22753_3_gram0_left_eq box22753_3_gram0_right_eq box22753_3_gram1_checked box22753_3_gram4_checked

def box22753_3 : CoherenceTree 12 := .box box22753_3_gram0

theorem box22753_3_checked : box22753_3.withAngles row22753Pattern row22753Orientation.signs row22753Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row22753Pattern) (s := row22753Orientation.signs) (cuts := row22753Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box22753_3_gram0)
    box22753_3_start_eq box22753_3_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
