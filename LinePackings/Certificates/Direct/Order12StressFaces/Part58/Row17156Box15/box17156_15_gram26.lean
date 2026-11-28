module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part58.Row17156Box15.Bounds

/-! # Gram checks for row 17156 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17156_15_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram4_right.bind (run row17156Orientation.signs 3 0x514243213210))).map Grid.toRows)
private def box17156_15_gram26_run0 : Option (Grid 12) := box17156_15_gram26_run0Rows.map Grid.ofRows
private theorem box17156_15_gram26_run0_eq : (box17156_15_gram4_right.bind (run row17156Orientation.signs 3 0x514243213210)) = box17156_15_gram26_run0 := by decide +kernel

private theorem box17156_15_gram26_run : box17156_15_gram4_right.bind (run row17156Orientation.signs 3 0x514243213210) = box17156_15_gram26_run0 :=
  box17156_15_gram26_run0_eq

private def box17156_15_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram26_run0 0 0 1 6 (-143719492372235) false).map Grid.toRows)
private def box17156_15_gram26_left : Option (Grid 12) := box17156_15_gram26_leftRows.map Grid.ofRows
private theorem box17156_15_gram26_left_eq : splitChild? row17156Orientation.signs box17156_15_gram26_run0 0 0 1 6 (-143719492372235) false = box17156_15_gram26_left := by decide +kernel

private def box17156_15_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram26_run0 0 0 1 6 (-143719492372235) true).map Grid.toRows)
private def box17156_15_gram26_right : Option (Grid 12) := box17156_15_gram26_rightRows.map Grid.ofRows
private theorem box17156_15_gram26_right_eq : splitChild? row17156Orientation.signs box17156_15_gram26_run0 0 0 1 6 (-143719492372235) true = box17156_15_gram26_right := by decide +kernel

private def box17156_15_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram26_left.bind (run row17156Orientation.signs 4 0x7164743273217162))).map Grid.toRows)
private def box17156_15_gram27_run0 : Option (Grid 12) := box17156_15_gram27_run0Rows.map Grid.ofRows
private theorem box17156_15_gram27_run0_eq : (box17156_15_gram26_left.bind (run row17156Orientation.signs 4 0x7164743273217162)) = box17156_15_gram27_run0 := by decide +kernel

private theorem box17156_15_gram27_run : box17156_15_gram26_left.bind (run row17156Orientation.signs 4 0x7164743273217162) = box17156_15_gram27_run0 :=
  box17156_15_gram27_run0_eq

private def box17156_15_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram27_run0 0 0 1 2 (65252894785448) false).map Grid.toRows)
private def box17156_15_gram27_left : Option (Grid 12) := box17156_15_gram27_leftRows.map Grid.ofRows
private theorem box17156_15_gram27_left_eq : splitChild? row17156Orientation.signs box17156_15_gram27_run0 0 0 1 2 (65252894785448) false = box17156_15_gram27_left := by decide +kernel

private def box17156_15_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram27_run0 0 0 1 2 (65252894785448) true).map Grid.toRows)
private def box17156_15_gram27_right : Option (Grid 12) := box17156_15_gram27_rightRows.map Grid.ofRows
private theorem box17156_15_gram27_right_eq : splitChild? row17156Orientation.signs box17156_15_gram27_run0 0 0 1 2 (65252894785448) true = box17156_15_gram27_right := by decide +kernel

private def box17156_15_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram27_left.bind (run row17156Orientation.signs 32 0x876287a182a1a271862182b5a1b4b2a486936372b162ba32b13298718571a271b2a471648273b243ba3287a1a271742173214321b3a87164ba43b2437162a3425132a27142617421632143213210))).map Grid.toRows)
private def box17156_15_gram28_run0 : Option (Grid 12) := box17156_15_gram28_run0Rows.map Grid.ofRows
private theorem box17156_15_gram28_run0_eq : (box17156_15_gram27_left.bind (run row17156Orientation.signs 32 0x876287a182a1a271862182b5a1b4b2a486936372b162ba32b13298718571a271b2a471648273b243ba3287a1a271742173214321b3a87164ba43b2437162a3425132a27142617421632143213210)) = box17156_15_gram28_run0 := by decide +kernel

private def box17156_15_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram28_run0.bind (run row17156Orientation.signs 7 0x876287a182a1a271862182b5a1b4))).map Grid.toRows)
private def box17156_15_gram28_run32 : Option (Grid 12) := box17156_15_gram28_run32Rows.map Grid.ofRows
private theorem box17156_15_gram28_run32_eq : (box17156_15_gram28_run0.bind (run row17156Orientation.signs 7 0x876287a182a1a271862182b5a1b4)) = box17156_15_gram28_run32 := by decide +kernel

private theorem box17156_15_gram28_run : box17156_15_gram27_left.bind (run row17156Orientation.signs 39 0x876287a182a1a271862182b5a1b4b2a486936372b162ba32b13298718571a271b2a471648273b243ba3287a1a271742173214321b3a87164ba43b2437162a3425132a27142617421632143213210) = box17156_15_gram28_run32 :=
  run_from_eq row17156Orientation.signs 32 7 0x876287a182a1a271862182b5a1b4b2a486936372b162ba32b13298718571a271b2a471648273b243ba3287a1a271742173214321b3a87164ba43b2437162a3425132a27142617421632143213210 box17156_15_gram28_run0_eq (box17156_15_gram28_run32_eq)

def box17156_15_gram28 : Tree 12 := .close 39 0x876287a182a1a271862182b5a1b4b2a486936372b162ba32b13298718571a271b2a471648273b243ba3287a1a271742173214321b3a87164ba43b2437162a3425132a27142617421632143213210
private theorem box17156_15_gram28_checked : box17156_15_gram28.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram27_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram28_run (by decide +kernel)

private def box17156_15_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram27_right.bind (run row17156Orientation.signs 1 0x6021))).map Grid.toRows)
private def box17156_15_gram29_run0 : Option (Grid 12) := box17156_15_gram29_run0Rows.map Grid.ofRows
private theorem box17156_15_gram29_run0_eq : (box17156_15_gram27_right.bind (run row17156Orientation.signs 1 0x6021)) = box17156_15_gram29_run0 := by decide +kernel

private theorem box17156_15_gram29_run : box17156_15_gram27_right.bind (run row17156Orientation.signs 1 0x6021) = box17156_15_gram29_run0 :=
  box17156_15_gram29_run0_eq

def box17156_15_gram29 : Tree 12 := .close 1 0x6021
private theorem box17156_15_gram29_checked : box17156_15_gram29.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram27_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram29_run (by decide +kernel)

def box17156_15_gram27 : Tree 12 := .split 4 0x7164743273217162 1 2 (65252894785448) box17156_15_gram28 box17156_15_gram29
private theorem box17156_15_gram27_checked : box17156_15_gram27.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram26_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram27_run box17156_15_gram27_left_eq box17156_15_gram27_right_eq box17156_15_gram28_checked box17156_15_gram29_checked

private theorem box17156_15_gram30_run : box17156_15_gram26_right.bind (run row17156Orientation.signs 0 0x0) = box17156_15_gram26_right :=
  run_from_zero row17156Orientation.signs 0 box17156_15_gram26_right

private def box17156_15_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram26_right 0 0 1 2 (65252894785448) false).map Grid.toRows)
private def box17156_15_gram30_left : Option (Grid 12) := box17156_15_gram30_leftRows.map Grid.ofRows
private theorem box17156_15_gram30_left_eq : splitChild? row17156Orientation.signs box17156_15_gram26_right 0 0 1 2 (65252894785448) false = box17156_15_gram30_left := by decide +kernel

private def box17156_15_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram26_right 0 0 1 2 (65252894785448) true).map Grid.toRows)
private def box17156_15_gram30_right : Option (Grid 12) := box17156_15_gram30_rightRows.map Grid.ofRows
private theorem box17156_15_gram30_right_eq : splitChild? row17156Orientation.signs box17156_15_gram26_right 0 0 1 2 (65252894785448) true = box17156_15_gram30_right := by decide +kernel

private def box17156_15_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram30_left.bind (run row17156Orientation.signs 9 0x7432b132b243736271625342513243213210))).map Grid.toRows)
private def box17156_15_gram31_run0 : Option (Grid 12) := box17156_15_gram31_run0Rows.map Grid.ofRows
private theorem box17156_15_gram31_run0_eq : (box17156_15_gram30_left.bind (run row17156Orientation.signs 9 0x7432b132b243736271625342513243213210)) = box17156_15_gram31_run0 := by decide +kernel

private theorem box17156_15_gram31_run : box17156_15_gram30_left.bind (run row17156Orientation.signs 9 0x7432b132b243736271625342513243213210) = box17156_15_gram31_run0 :=
  box17156_15_gram31_run0_eq

private def box17156_15_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram31_run0 0 0 1 6 (-132722931492701) false).map Grid.toRows)
private def box17156_15_gram31_left : Option (Grid 12) := box17156_15_gram31_leftRows.map Grid.ofRows
private theorem box17156_15_gram31_left_eq : splitChild? row17156Orientation.signs box17156_15_gram31_run0 0 0 1 6 (-132722931492701) false = box17156_15_gram31_left := by decide +kernel

private def box17156_15_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram31_run0 0 0 1 6 (-132722931492701) true).map Grid.toRows)
private def box17156_15_gram31_right : Option (Grid 12) := box17156_15_gram31_rightRows.map Grid.ofRows
private theorem box17156_15_gram31_right_eq : splitChild? row17156Orientation.signs box17156_15_gram31_run0 0 0 1 6 (-132722931492701) true = box17156_15_gram31_right := by decide +kernel

private def box17156_15_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram31_left.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382a672a6428432b132813282a1a271a5218521a321a5b8b1a682b5a1b4b2a4a164a672a64282a1a271ba618521b1a682b5a1b4b2a485b3b13282a1a271ba61b3a8b1a6b2a4a16482b3a672a642ba32b132a271a321b3a8b2a4a1647164a672a271ba617421a321b1a6a1647164a672a2717421716474327321a27671647162a641))).map Grid.toRows)
private def box17156_15_gram32_run0 : Option (Grid 12) := box17156_15_gram32_run0Rows.map Grid.ofRows
private theorem box17156_15_gram32_run0_eq : (box17156_15_gram31_left.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382a672a6428432b132813282a1a271a5218521a321a5b8b1a682b5a1b4b2a4a164a672a64282a1a271ba618521b1a682b5a1b4b2a485b3b13282a1a271ba61b3a8b1a6b2a4a16482b3a672a642ba32b132a271a321b3a8b2a4a1647164a672a271ba617421a321b1a6a1647164a672a2717421716474327321a27671647162a641)) = box17156_15_gram32_run0 := by decide +kernel

private def box17156_15_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram32_run0.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382a672a6428432b132813282a1a271a5218521a321a5b8b1a682b5a1b4b2a4a164a672a64282a1a271ba618521b1a682b5a1b4b2a485b3b13282a1a271ba61b3a8))).map Grid.toRows)
private def box17156_15_gram32_run32 : Option (Grid 12) := box17156_15_gram32_run32Rows.map Grid.ofRows
private theorem box17156_15_gram32_run32_eq : (box17156_15_gram32_run0.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382a672a6428432b132813282a1a271a5218521a321a5b8b1a682b5a1b4b2a4a164a672a64282a1a271ba618521b1a682b5a1b4b2a485b3b13282a1a271ba61b3a8)) = box17156_15_gram32_run32 := by decide +kernel

private def box17156_15_gram32_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram32_run32.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382))).map Grid.toRows)
private def box17156_15_gram32_run64 : Option (Grid 12) := box17156_15_gram32_run64Rows.map Grid.ofRows
private theorem box17156_15_gram32_run64_eq : (box17156_15_gram32_run32.bind (run row17156Orientation.signs 32 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382)) = box17156_15_gram32_run64 := by decide +kernel

private def box17156_15_gram32_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram32_run64.bind (run row17156Orientation.signs 28 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a6))).map Grid.toRows)
private def box17156_15_gram32_run96 : Option (Grid 12) := box17156_15_gram32_run96Rows.map Grid.ofRows
private theorem box17156_15_gram32_run96_eq : (box17156_15_gram32_run64.bind (run row17156Orientation.signs 28 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a6)) = box17156_15_gram32_run96 := by decide +kernel

private theorem box17156_15_gram32_run : box17156_15_gram31_left.bind (run row17156Orientation.signs 124 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382a672a6428432b132813282a1a271a5218521a321a5b8b1a682b5a1b4b2a4a164a672a64282a1a271ba618521b1a682b5a1b4b2a485b3b13282a1a271ba61b3a8b1a6b2a4a16482b3a672a642ba32b132a271a321b3a8b2a4a1647164a672a271ba617421a321b1a6a1647164a672a2717421716474327321a27671647162a641) = box17156_15_gram32_run96 :=
  run_from_eq row17156Orientation.signs 32 92 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382a672a6428432b132813282a1a271a5218521a321a5b8b1a682b5a1b4b2a4a164a672a64282a1a271ba618521b1a682b5a1b4b2a485b3b13282a1a271ba61b3a8b1a6b2a4a16482b3a672a642ba32b132a271a321b3a8b2a4a1647164a672a271ba617421a321b1a6a1647164a672a2717421716474327321a27671647162a641 box17156_15_gram32_run0_eq (run_from_eq row17156Orientation.signs 32 60 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382a672a6428432b132813282a1a271a5218521a321a5b8b1a682b5a1b4b2a4a164a672a64282a1a271ba618521b1a682b5a1b4b2a485b3b13282a1a271ba61b3a8 box17156_15_gram32_run32_eq (run_from_eq row17156Orientation.signs 32 28 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382 box17156_15_gram32_run64_eq (box17156_15_gram32_run96_eq)))

def box17156_15_gram32 : Tree 12 := .close 124 0xa281a271825151a771a5a1b4b15454b351a28132513282a1a271a521a5b8b3a853a8b1a682b5a1b4b25454b3a5218521a32143b8b3a8b1a682b5a1b4b2a4ba84a164b25454b384a253a2a382a672a6425432b1328132513282a1a271a5218521a321a5b8b3a8b1a682b5a1b4b2a4ba84a16484a253a2a382a672a6428432b132813282a1a271a5218521a321a5b8b1a682b5a1b4b2a4a164a672a64282a1a271ba618521b1a682b5a1b4b2a485b3b13282a1a271ba61b3a8b1a6b2a4a16482b3a672a642ba32b132a271a321b3a8b2a4a1647164a672a271ba617421a321b1a6a1647164a672a2717421716474327321a27671647162a641
private theorem box17156_15_gram32_checked : box17156_15_gram32.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram31_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram32_run (by decide +kernel)

private def box17156_15_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram31_right.bind (run row17156Orientation.signs 4 0xa276b1647164a641))).map Grid.toRows)
private def box17156_15_gram33_run0 : Option (Grid 12) := box17156_15_gram33_run0Rows.map Grid.ofRows
private theorem box17156_15_gram33_run0_eq : (box17156_15_gram31_right.bind (run row17156Orientation.signs 4 0xa276b1647164a641)) = box17156_15_gram33_run0 := by decide +kernel

private theorem box17156_15_gram33_run : box17156_15_gram31_right.bind (run row17156Orientation.signs 4 0xa276b1647164a641) = box17156_15_gram33_run0 :=
  box17156_15_gram33_run0_eq

private def box17156_15_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram33_run0 0 0 1 2 (59356807646807) false).map Grid.toRows)
private def box17156_15_gram33_left : Option (Grid 12) := box17156_15_gram33_leftRows.map Grid.ofRows
private theorem box17156_15_gram33_left_eq : splitChild? row17156Orientation.signs box17156_15_gram33_run0 0 0 1 2 (59356807646807) false = box17156_15_gram33_left := by decide +kernel

private def box17156_15_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram33_run0 0 0 1 2 (59356807646807) true).map Grid.toRows)
private def box17156_15_gram33_right : Option (Grid 12) := box17156_15_gram33_rightRows.map Grid.ofRows
private theorem box17156_15_gram33_right_eq : splitChild? row17156Orientation.signs box17156_15_gram33_run0 0 0 1 2 (59356807646807) true = box17156_15_gram33_right := by decide +kernel

private def box17156_15_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram33_left.bind (run row17156Orientation.signs 32 0x32b5538454b384a2843282a1a2718521b3a882b5b2a4a164a672a342a142ba3282a18571a2717120b3a8519787a382739163b24373627162a34253427032a271ba61a321632143217164a67274627362716274325432a2714261634143213210))).map Grid.toRows)
private def box17156_15_gram34_run0 : Option (Grid 12) := box17156_15_gram34_run0Rows.map Grid.ofRows
private theorem box17156_15_gram34_run0_eq : (box17156_15_gram33_left.bind (run row17156Orientation.signs 32 0x32b5538454b384a2843282a1a2718521b3a882b5b2a4a164a672a342a142ba3282a18571a2717120b3a8519787a382739163b24373627162a34253427032a271ba61a321632143217164a67274627362716274325432a2714261634143213210)) = box17156_15_gram34_run0 := by decide +kernel

private def box17156_15_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram34_run0.bind (run row17156Orientation.signs 16 0x32b5538454b384a2843282a1a2718521b3a882b5b2a4a164a672a342a142ba32))).map Grid.toRows)
private def box17156_15_gram34_run32 : Option (Grid 12) := box17156_15_gram34_run32Rows.map Grid.ofRows
private theorem box17156_15_gram34_run32_eq : (box17156_15_gram34_run0.bind (run row17156Orientation.signs 16 0x32b5538454b384a2843282a1a2718521b3a882b5b2a4a164a672a342a142ba32)) = box17156_15_gram34_run32 := by decide +kernel

private theorem box17156_15_gram34_run : box17156_15_gram33_left.bind (run row17156Orientation.signs 48 0x32b5538454b384a2843282a1a2718521b3a882b5b2a4a164a672a342a142ba3282a18571a2717120b3a8519787a382739163b24373627162a34253427032a271ba61a321632143217164a67274627362716274325432a2714261634143213210) = box17156_15_gram34_run32 :=
  run_from_eq row17156Orientation.signs 32 16 0x32b5538454b384a2843282a1a2718521b3a882b5b2a4a164a672a342a142ba3282a18571a2717120b3a8519787a382739163b24373627162a34253427032a271ba61a321632143217164a67274627362716274325432a2714261634143213210 box17156_15_gram34_run0_eq (box17156_15_gram34_run32_eq)

def box17156_15_gram34 : Tree 12 := .close 48 0x32b5538454b384a2843282a1a2718521b3a882b5b2a4a164a672a342a142ba3282a18571a2717120b3a8519787a382739163b24373627162a34253427032a271ba61a321632143217164a67274627362716274325432a2714261634143213210
private theorem box17156_15_gram34_checked : box17156_15_gram34.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram33_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram34_run (by decide +kernel)

private def box17156_15_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram33_right.bind (run row17156Orientation.signs 32 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8b3a8b1a682b5a1b4b2a4a164a672ba32b132a2718521b3a8b1a682b5a1b4b2a4a16485b3a6727162b13282a1a271ba61a641b3a8b1a6b2a4a164716482b3a672ba32b132a271a6417421a3217120b3a8b2a4a1647164a672a3427032a271ba6174217164b243a67273627162735274325432b1325132a2716341432173203210))).map Grid.toRows)
private def box17156_15_gram35_run0 : Option (Grid 12) := box17156_15_gram35_run0Rows.map Grid.ofRows
private theorem box17156_15_gram35_run0_eq : (box17156_15_gram33_right.bind (run row17156Orientation.signs 32 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8b3a8b1a682b5a1b4b2a4a164a672ba32b132a2718521b3a8b1a682b5a1b4b2a4a16485b3a6727162b13282a1a271ba61a641b3a8b1a6b2a4a164716482b3a672ba32b132a271a6417421a3217120b3a8b2a4a1647164a672a3427032a271ba6174217164b243a67273627162735274325432b1325132a2716341432173203210)) = box17156_15_gram35_run0 := by decide +kernel

private def box17156_15_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram35_run0.bind (run row17156Orientation.signs 32 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8b3a8b1a682b5a1b4b2a4a164a672ba32b132a2718521b3a8b1a682b5a1b4b2a4a16485b3a6727162b13282a1a271ba61a641b3a8b1a6b2a4a164716482b3a672))).map Grid.toRows)
private def box17156_15_gram35_run32 : Option (Grid 12) := box17156_15_gram35_run32Rows.map Grid.ofRows
private theorem box17156_15_gram35_run32_eq : (box17156_15_gram35_run0.bind (run row17156Orientation.signs 32 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8b3a8b1a682b5a1b4b2a4a164a672ba32b132a2718521b3a8b1a682b5a1b4b2a4a16485b3a6727162b13282a1a271ba61a641b3a8b1a6b2a4a164716482b3a672)) = box17156_15_gram35_run32 := by decide +kernel

private def box17156_15_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram35_run32.bind (run row17156Orientation.signs 15 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8))).map Grid.toRows)
private def box17156_15_gram35_run64 : Option (Grid 12) := box17156_15_gram35_run64Rows.map Grid.ofRows
private theorem box17156_15_gram35_run64_eq : (box17156_15_gram35_run32.bind (run row17156Orientation.signs 15 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8)) = box17156_15_gram35_run64 := by decide +kernel

private theorem box17156_15_gram35_run : box17156_15_gram33_right.bind (run row17156Orientation.signs 79 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8b3a8b1a682b5a1b4b2a4a164a672ba32b132a2718521b3a8b1a682b5a1b4b2a4a16485b3a6727162b13282a1a271ba61a641b3a8b1a6b2a4a164716482b3a672ba32b132a271a6417421a3217120b3a8b2a4a1647164a672a3427032a271ba6174217164b243a67273627162735274325432b1325132a2716341432173203210) = box17156_15_gram35_run64 :=
  run_from_eq row17156Orientation.signs 32 47 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8b3a8b1a682b5a1b4b2a4a164a672ba32b132a2718521b3a8b1a682b5a1b4b2a4a16485b3a6727162b13282a1a271ba61a641b3a8b1a6b2a4a164716482b3a672ba32b132a271a6417421a3217120b3a8b2a4a1647164a672a3427032a271ba6174217164b243a67273627162735274325432b1325132a2716341432173203210 box17156_15_gram35_run0_eq (run_from_eq row17156Orientation.signs 32 15 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8b3a8b1a682b5a1b4b2a4a164a672ba32b132a2718521b3a8b1a682b5a1b4b2a4a16485b3a6727162b13282a1a271ba61a641b3a8b1a6b2a4a164716482b3a672 box17156_15_gram35_run32_eq (box17156_15_gram35_run64_eq))

def box17156_15_gram35 : Tree 12 := .close 79 0xb1a4b15454b353a243a251a2ba82a382a182813282a1a271a521a321a5b8b3a8b1a682b5a1b4b2a4a164a672ba32b132a2718521b3a8b1a682b5a1b4b2a4a16485b3a6727162b13282a1a271ba61a641b3a8b1a6b2a4a164716482b3a672ba32b132a271a6417421a3217120b3a8b2a4a1647164a672a3427032a271ba6174217164b243a67273627162735274325432b1325132a2716341432173203210
private theorem box17156_15_gram35_checked : box17156_15_gram35.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram33_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram35_run (by decide +kernel)

def box17156_15_gram33 : Tree 12 := .split 4 0xa276b1647164a641 1 2 (59356807646807) box17156_15_gram34 box17156_15_gram35
private theorem box17156_15_gram33_checked : box17156_15_gram33.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram31_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram33_run box17156_15_gram33_left_eq box17156_15_gram33_right_eq box17156_15_gram34_checked box17156_15_gram35_checked

def box17156_15_gram31 : Tree 12 := .split 9 0x7432b132b243736271625342513243213210 1 6 (-132722931492701) box17156_15_gram32 box17156_15_gram33
private theorem box17156_15_gram31_checked : box17156_15_gram31.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram30_left = true :=
  Tree.checkToFrom_split_eq box17156_15_gram31_run box17156_15_gram31_left_eq box17156_15_gram31_right_eq box17156_15_gram32_checked box17156_15_gram33_checked

private def box17156_15_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram30_right.bind (run row17156Orientation.signs 9 0x7432b1327321b24371625142513243213210))).map Grid.toRows)
private def box17156_15_gram36_run0 : Option (Grid 12) := box17156_15_gram36_run0Rows.map Grid.ofRows
private theorem box17156_15_gram36_run0_eq : (box17156_15_gram30_right.bind (run row17156Orientation.signs 9 0x7432b1327321b24371625142513243213210)) = box17156_15_gram36_run0 := by decide +kernel

private theorem box17156_15_gram36_run : box17156_15_gram30_right.bind (run row17156Orientation.signs 9 0x7432b1327321b24371625142513243213210) = box17156_15_gram36_run0 :=
  box17156_15_gram36_run0_eq

private def box17156_15_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram36_run0 0 0 1 6 (-132722931492701) false).map Grid.toRows)
private def box17156_15_gram36_left : Option (Grid 12) := box17156_15_gram36_leftRows.map Grid.ofRows
private theorem box17156_15_gram36_left_eq : splitChild? row17156Orientation.signs box17156_15_gram36_run0 0 0 1 6 (-132722931492701) false = box17156_15_gram36_left := by decide +kernel

private def box17156_15_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram36_run0 0 0 1 6 (-132722931492701) true).map Grid.toRows)
private def box17156_15_gram36_right : Option (Grid 12) := box17156_15_gram36_rightRows.map Grid.ofRows
private theorem box17156_15_gram36_right_eq : splitChild? row17156Orientation.signs box17156_15_gram36_run0 0 0 1 6 (-132722931492701) true = box17156_15_gram36_right := by decide +kernel

private def box17156_15_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram36_left.bind (run row17156Orientation.signs 31 0x21a3218381a2a38282a1a271a32182b5a1b4b2a4a164b162ba32b132a6718571a271b3a8b2a47164ba43b243a34287a1a271746143217164716274324261))).map Grid.toRows)
private def box17156_15_gram37_run0 : Option (Grid 12) := box17156_15_gram37_run0Rows.map Grid.ofRows
private theorem box17156_15_gram37_run0_eq : (box17156_15_gram36_left.bind (run row17156Orientation.signs 31 0x21a3218381a2a38282a1a271a32182b5a1b4b2a4a164b162ba32b132a6718571a271b3a8b2a47164ba43b243a34287a1a271746143217164716274324261)) = box17156_15_gram37_run0 := by decide +kernel

private theorem box17156_15_gram37_run : box17156_15_gram36_left.bind (run row17156Orientation.signs 31 0x21a3218381a2a38282a1a271a32182b5a1b4b2a4a164b162ba32b132a6718571a271b3a8b2a47164ba43b243a34287a1a271746143217164716274324261) = box17156_15_gram37_run0 :=
  box17156_15_gram37_run0_eq

def box17156_15_gram37 : Tree 12 := .close 31 0x21a3218381a2a38282a1a271a32182b5a1b4b2a4a164b162ba32b132a6718571a271b3a8b2a47164ba43b243a34287a1a271746143217164716274324261
private theorem box17156_15_gram37_checked : box17156_15_gram37.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram36_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram37_run (by decide +kernel)

private def box17156_15_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram36_right.bind (run row17156Orientation.signs 32 0x82b582a1852182b5b2a4a16487a2a271852182b57164a6727432852173217120703282a1732182b373a1a321b3a8b2a4a271ba61a321a164a672a032a271a321a276b1647164a641))).map Grid.toRows)
private def box17156_15_gram38_run0 : Option (Grid 12) := box17156_15_gram38_run0Rows.map Grid.ofRows
private theorem box17156_15_gram38_run0_eq : (box17156_15_gram36_right.bind (run row17156Orientation.signs 32 0x82b582a1852182b5b2a4a16487a2a271852182b57164a6727432852173217120703282a1732182b373a1a321b3a8b2a4a271ba61a321a164a672a032a271a321a276b1647164a641)) = box17156_15_gram38_run0 := by decide +kernel

private def box17156_15_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram38_run0.bind (run row17156Orientation.signs 4 0x82b582a1852182b5))).map Grid.toRows)
private def box17156_15_gram38_run32 : Option (Grid 12) := box17156_15_gram38_run32Rows.map Grid.ofRows
private theorem box17156_15_gram38_run32_eq : (box17156_15_gram38_run0.bind (run row17156Orientation.signs 4 0x82b582a1852182b5)) = box17156_15_gram38_run32 := by decide +kernel

private theorem box17156_15_gram38_run : box17156_15_gram36_right.bind (run row17156Orientation.signs 36 0x82b582a1852182b5b2a4a16487a2a271852182b57164a6727432852173217120703282a1732182b373a1a321b3a8b2a4a271ba61a321a164a672a032a271a321a276b1647164a641) = box17156_15_gram38_run32 :=
  run_from_eq row17156Orientation.signs 32 4 0x82b582a1852182b5b2a4a16487a2a271852182b57164a6727432852173217120703282a1732182b373a1a321b3a8b2a4a271ba61a321a164a672a032a271a321a276b1647164a641 box17156_15_gram38_run0_eq (box17156_15_gram38_run32_eq)

private def box17156_15_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram38_run32 0 0 1 2 (71148981924089) false).map Grid.toRows)
private def box17156_15_gram38_left : Option (Grid 12) := box17156_15_gram38_leftRows.map Grid.ofRows
private theorem box17156_15_gram38_left_eq : splitChild? row17156Orientation.signs box17156_15_gram38_run32 0 0 1 2 (71148981924089) false = box17156_15_gram38_left := by decide +kernel

private def box17156_15_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17156Orientation.signs box17156_15_gram38_run32 0 0 1 2 (71148981924089) true).map Grid.toRows)
private def box17156_15_gram38_right : Option (Grid 12) := box17156_15_gram38_rightRows.map Grid.ofRows
private theorem box17156_15_gram38_right_eq : splitChild? row17156Orientation.signs box17156_15_gram38_run32 0 0 1 2 (71148981924089) true = box17156_15_gram38_right := by decide +kernel

private def box17156_15_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram38_left.bind (run row17156Orientation.signs 32 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2a382a6725432b132a281a2719861a521a321a5b8b3a882b5a1b4b2a4ba84a1647164869384a2a382a6728432b132813286a182a1a27185217421a321b1a682b5b2a4a1647164a672813282a19871a27185217421a64082b5b2a4a1647164b243a672716253428132513287a182a1a27186218521742163214321a02171203210))).map Grid.toRows)
private def box17156_15_gram39_run0 : Option (Grid 12) := box17156_15_gram39_run0Rows.map Grid.ofRows
private theorem box17156_15_gram39_run0_eq : (box17156_15_gram38_left.bind (run row17156Orientation.signs 32 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2a382a6725432b132a281a2719861a521a321a5b8b3a882b5a1b4b2a4ba84a1647164869384a2a382a6728432b132813286a182a1a27185217421a321b1a682b5b2a4a1647164a672813282a19871a27185217421a64082b5b2a4a1647164b243a672716253428132513287a182a1a27186218521742163214321a02171203210)) = box17156_15_gram39_run0 := by decide +kernel

private def box17156_15_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram39_run0.bind (run row17156Orientation.signs 32 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2a382a6725432b132a281a2719861a521a321a5b8b3a882b5a1b4b2a4ba84a1647164869384a2a382a6728432b132813286a182a1a27185217421a321b1a682b5))).map Grid.toRows)
private def box17156_15_gram39_run32 : Option (Grid 12) := box17156_15_gram39_run32Rows.map Grid.ofRows
private theorem box17156_15_gram39_run32_eq : (box17156_15_gram39_run0.bind (run row17156Orientation.signs 32 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2a382a6725432b132a281a2719861a521a321a5b8b3a882b5a1b4b2a4ba84a1647164869384a2a382a6728432b132813286a182a1a27185217421a321b1a682b5)) = box17156_15_gram39_run32 := by decide +kernel

private def box17156_15_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram39_run32.bind (run row17156Orientation.signs 13 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2))).map Grid.toRows)
private def box17156_15_gram39_run64 : Option (Grid 12) := box17156_15_gram39_run64Rows.map Grid.ofRows
private theorem box17156_15_gram39_run64_eq : (box17156_15_gram39_run32.bind (run row17156Orientation.signs 13 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2)) = box17156_15_gram39_run64 := by decide +kernel

private theorem box17156_15_gram39_run : box17156_15_gram38_left.bind (run row17156Orientation.signs 77 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2a382a6725432b132a281a2719861a521a321a5b8b3a882b5a1b4b2a4ba84a1647164869384a2a382a6728432b132813286a182a1a27185217421a321b1a682b5b2a4a1647164a672813282a19871a27185217421a64082b5b2a4a1647164b243a672716253428132513287a182a1a27186218521742163214321a02171203210) = box17156_15_gram39_run64 :=
  run_from_eq row17156Orientation.signs 32 45 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2a382a6725432b132a281a2719861a521a321a5b8b3a882b5a1b4b2a4ba84a1647164869384a2a382a6728432b132813286a182a1a27185217421a321b1a682b5b2a4a1647164a672813282a19871a27185217421a64082b5b2a4a1647164b243a672716253428132513287a182a1a27186218521742163214321a02171203210 box17156_15_gram39_run0_eq (run_from_eq row17156Orientation.signs 32 13 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2a382a6725432b132a281a2719861a521a321a5b8b3a882b5a1b4b2a4ba84a1647164869384a2a382a6728432b132813286a182a1a27185217421a321b1a682b5 box17156_15_gram39_run32_eq (box17156_15_gram39_run64_eq))

def box17156_15_gram39 : Tree 12 := .close 77 0x51a7519791a6a1b451b4b1a4ba84a16454b3a983914384a253a2a382a6725432b132a281a2719861a521a321a5b8b3a882b5a1b4b2a4ba84a1647164869384a2a382a6728432b132813286a182a1a27185217421a321b1a682b5b2a4a1647164a672813282a19871a27185217421a64082b5b2a4a1647164b243a672716253428132513287a182a1a27186218521742163214321a02171203210
private theorem box17156_15_gram39_checked : box17156_15_gram39.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram38_left = true :=
  Tree.checkToFrom_close_eq box17156_15_gram39_run (by decide +kernel)

private def box17156_15_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram38_right.bind (run row17156Orientation.signs 32 0xa182a172813282a1a281a27182b5a1b4b2a3a382b132813282a1a271a321b3a8b1a682b5b2a4ba84a164716484a2a672813282a1a27174618521a64082b5b2a4a1647164b243a672716274328132513282a1a27185218421a32173214321a02171203210))).map Grid.toRows)
private def box17156_15_gram40_run0 : Option (Grid 12) := box17156_15_gram40_run0Rows.map Grid.ofRows
private theorem box17156_15_gram40_run0_eq : (box17156_15_gram38_right.bind (run row17156Orientation.signs 32 0xa182a172813282a1a281a27182b5a1b4b2a3a382b132813282a1a271a321b3a8b1a682b5b2a4ba84a164716484a2a672813282a1a27174618521a64082b5b2a4a1647164b243a672716274328132513282a1a27185218421a32173214321a02171203210)) = box17156_15_gram40_run0 := by decide +kernel

private def box17156_15_gram40_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17156_15_gram40_run0.bind (run row17156Orientation.signs 18 0xa182a172813282a1a281a27182b5a1b4b2a3a382b132813282a1a271a321b3a8b1a682b5))).map Grid.toRows)
private def box17156_15_gram40_run32 : Option (Grid 12) := box17156_15_gram40_run32Rows.map Grid.ofRows
private theorem box17156_15_gram40_run32_eq : (box17156_15_gram40_run0.bind (run row17156Orientation.signs 18 0xa182a172813282a1a281a27182b5a1b4b2a3a382b132813282a1a271a321b3a8b1a682b5)) = box17156_15_gram40_run32 := by decide +kernel

private theorem box17156_15_gram40_run : box17156_15_gram38_right.bind (run row17156Orientation.signs 50 0xa182a172813282a1a281a27182b5a1b4b2a3a382b132813282a1a271a321b3a8b1a682b5b2a4ba84a164716484a2a672813282a1a27174618521a64082b5b2a4a1647164b243a672716274328132513282a1a27185218421a32173214321a02171203210) = box17156_15_gram40_run32 :=
  run_from_eq row17156Orientation.signs 32 18 0xa182a172813282a1a281a27182b5a1b4b2a3a382b132813282a1a271a321b3a8b1a682b5b2a4ba84a164716484a2a672813282a1a27174618521a64082b5b2a4a1647164b243a672716274328132513282a1a27185218421a32173214321a02171203210 box17156_15_gram40_run0_eq (box17156_15_gram40_run32_eq)

def box17156_15_gram40 : Tree 12 := .close 50 0xa182a172813282a1a281a27182b5a1b4b2a3a382b132813282a1a271a321b3a8b1a682b5b2a4ba84a164716484a2a672813282a1a27174618521a64082b5b2a4a1647164b243a672716274328132513282a1a27185218421a32173214321a02171203210
private theorem box17156_15_gram40_checked : box17156_15_gram40.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram38_right = true :=
  Tree.checkToFrom_close_eq box17156_15_gram40_run (by decide +kernel)

def box17156_15_gram38 : Tree 12 := .split 36 0x82b582a1852182b5b2a4a16487a2a271852182b57164a6727432852173217120703282a1732182b373a1a321b3a8b2a4a271ba61a321a164a672a032a271a321a276b1647164a641 1 2 (71148981924089) box17156_15_gram39 box17156_15_gram40
private theorem box17156_15_gram38_checked : box17156_15_gram38.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram36_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram38_run box17156_15_gram38_left_eq box17156_15_gram38_right_eq box17156_15_gram39_checked box17156_15_gram40_checked

def box17156_15_gram36 : Tree 12 := .split 9 0x7432b1327321b24371625142513243213210 1 6 (-132722931492701) box17156_15_gram37 box17156_15_gram38
private theorem box17156_15_gram36_checked : box17156_15_gram36.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram30_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram36_run box17156_15_gram36_left_eq box17156_15_gram36_right_eq box17156_15_gram37_checked box17156_15_gram38_checked

def box17156_15_gram30 : Tree 12 := .split 0 0x0 1 2 (65252894785448) box17156_15_gram31 box17156_15_gram36
private theorem box17156_15_gram30_checked : box17156_15_gram30.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram26_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram30_run box17156_15_gram30_left_eq box17156_15_gram30_right_eq box17156_15_gram31_checked box17156_15_gram36_checked

def box17156_15_gram26 : Tree 12 := .split 3 0x514243213210 1 6 (-143719492372235) box17156_15_gram27 box17156_15_gram30
theorem box17156_15_gram26_checked : box17156_15_gram26.checkToFrom row17156Orientation.signs (fun _ => false) box17156_15_gram4_right = true :=
  Tree.checkToFrom_split_eq box17156_15_gram26_run box17156_15_gram26_left_eq box17156_15_gram26_right_eq box17156_15_gram27_checked box17156_15_gram30_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
