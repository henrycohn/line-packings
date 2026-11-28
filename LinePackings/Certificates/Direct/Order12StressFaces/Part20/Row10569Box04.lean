module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10569_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box10569_4_start : Option (Grid 12) := box10569_4_startRows.map Grid.ofRows
private theorem box10569_4_start_eq : (some (angleStart row10569Pattern row10569Cuts (205265626766245, 205635062673177))) = box10569_4_start := by decide +kernel

private def box10569_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_start.bind (run row10569Orientation.signs 11 0xa04121306320321061a960a891a4a174a041a197a083))).map Grid.toRows)
private def box10569_4_gram0_run0 : Option (Grid 12) := box10569_4_gram0_run0Rows.map Grid.ofRows
private theorem box10569_4_gram0_run0_eq : (box10569_4_start.bind (run row10569Orientation.signs 11 0xa04121306320321061a960a891a4a174a041a197a083)) = box10569_4_gram0_run0 := by decide +kernel

private theorem box10569_4_gram0_run : box10569_4_start.bind (run row10569Orientation.signs 11 0xa04121306320321061a960a891a4a174a041a197a083) = box10569_4_gram0_run0 :=
  box10569_4_gram0_run0_eq

private def box10569_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram0_run0 0 0 4 11 (-111770001300544) false).map Grid.toRows)
private def box10569_4_gram0_left : Option (Grid 12) := box10569_4_gram0_leftRows.map Grid.ofRows
private theorem box10569_4_gram0_left_eq : splitChild? row10569Orientation.signs box10569_4_gram0_run0 0 0 4 11 (-111770001300544) false = box10569_4_gram0_left := by decide +kernel

private def box10569_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram0_run0 0 0 4 11 (-111770001300544) true).map Grid.toRows)
private def box10569_4_gram0_right : Option (Grid 12) := box10569_4_gram0_rightRows.map Grid.ofRows
private theorem box10569_4_gram0_right_eq : splitChild? row10569Orientation.signs box10569_4_gram0_run0 0 0 4 11 (-111770001300544) true = box10569_4_gram0_right := by decide +kernel

private def box10569_4_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram0_left.bind (run row10569Orientation.signs 22 0x4031431040314380431040314380431040314380431040314380431040314380403143804310b0a640314380))).map Grid.toRows)
private def box10569_4_gram1_run0 : Option (Grid 12) := box10569_4_gram1_run0Rows.map Grid.ofRows
private theorem box10569_4_gram1_run0_eq : (box10569_4_gram0_left.bind (run row10569Orientation.signs 22 0x4031431040314380431040314380431040314380431040314380431040314380403143804310b0a640314380)) = box10569_4_gram1_run0 := by decide +kernel

private theorem box10569_4_gram1_run : box10569_4_gram0_left.bind (run row10569Orientation.signs 22 0x4031431040314380431040314380431040314380431040314380431040314380403143804310b0a640314380) = box10569_4_gram1_run0 :=
  box10569_4_gram1_run0_eq

private def box10569_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram1_run0 0 0 7 8 (79829812307704) false).map Grid.toRows)
private def box10569_4_gram1_left : Option (Grid 12) := box10569_4_gram1_leftRows.map Grid.ofRows
private theorem box10569_4_gram1_left_eq : splitChild? row10569Orientation.signs box10569_4_gram1_run0 0 0 7 8 (79829812307704) false = box10569_4_gram1_left := by decide +kernel

private def box10569_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram1_run0 0 0 7 8 (79829812307704) true).map Grid.toRows)
private def box10569_4_gram1_right : Option (Grid 12) := box10569_4_gram1_rightRows.map Grid.ofRows
private theorem box10569_4_gram1_right_eq : splitChild? row10569Orientation.signs box10569_4_gram1_run0 0 0 7 8 (79829812307704) true = box10569_4_gram1_right := by decide +kernel

private def box10569_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram1_left.bind (run row10569Orientation.signs 14 0xb0a6b09690a4ba94b984b0849874a074708140819871804181748173))).map Grid.toRows)
private def box10569_4_gram2_run0 : Option (Grid 12) := box10569_4_gram2_run0Rows.map Grid.ofRows
private theorem box10569_4_gram2_run0_eq : (box10569_4_gram1_left.bind (run row10569Orientation.signs 14 0xb0a6b09690a4ba94b984b0849874a074708140819871804181748173)) = box10569_4_gram2_run0 := by decide +kernel

private theorem box10569_4_gram2_run : box10569_4_gram1_left.bind (run row10569Orientation.signs 14 0xb0a6b09690a4ba94b984b0849874a074708140819871804181748173) = box10569_4_gram2_run0 :=
  box10569_4_gram2_run0_eq

def box10569_4_gram2 : Tree 12 := .close 14 0xb0a6b09690a4ba94b984b0849874a074708140819871804181748173
private theorem box10569_4_gram2_checked : box10569_4_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_4_gram2_run (by decide +kernel)

private def box10569_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram1_right.bind (run row10569Orientation.signs 7 0x87a3a38787a3a38787a398748174))).map Grid.toRows)
private def box10569_4_gram3_run0 : Option (Grid 12) := box10569_4_gram3_run0Rows.map Grid.ofRows
private theorem box10569_4_gram3_run0_eq : (box10569_4_gram1_right.bind (run row10569Orientation.signs 7 0x87a3a38787a3a38787a398748174)) = box10569_4_gram3_run0 := by decide +kernel

private theorem box10569_4_gram3_run : box10569_4_gram1_right.bind (run row10569Orientation.signs 7 0x87a3a38787a3a38787a398748174) = box10569_4_gram3_run0 :=
  box10569_4_gram3_run0_eq

private def box10569_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram3_run0 0 0 4 11 (-158702531986861) false).map Grid.toRows)
private def box10569_4_gram3_left : Option (Grid 12) := box10569_4_gram3_leftRows.map Grid.ofRows
private theorem box10569_4_gram3_left_eq : splitChild? row10569Orientation.signs box10569_4_gram3_run0 0 0 4 11 (-158702531986861) false = box10569_4_gram3_left := by decide +kernel

private def box10569_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram3_run0 0 0 4 11 (-158702531986861) true).map Grid.toRows)
private def box10569_4_gram3_right : Option (Grid 12) := box10569_4_gram3_rightRows.map Grid.ofRows
private theorem box10569_4_gram3_right_eq : splitChild? row10569Orientation.signs box10569_4_gram3_run0 0 0 4 11 (-158702531986861) true = box10569_4_gram3_right := by decide +kernel

private def box10569_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram3_left.bind (run row10569Orientation.signs 15 0x90a4b74081bab0a860a8a086b174b06286bab295b7a4ba94b984b184b084))).map Grid.toRows)
private def box10569_4_gram4_run0 : Option (Grid 12) := box10569_4_gram4_run0Rows.map Grid.ofRows
private theorem box10569_4_gram4_run0_eq : (box10569_4_gram3_left.bind (run row10569Orientation.signs 15 0x90a4b74081bab0a860a8a086b174b06286bab295b7a4ba94b984b184b084)) = box10569_4_gram4_run0 := by decide +kernel

private theorem box10569_4_gram4_run : box10569_4_gram3_left.bind (run row10569Orientation.signs 15 0x90a4b74081bab0a860a8a086b174b06286bab295b7a4ba94b984b184b084) = box10569_4_gram4_run0 :=
  box10569_4_gram4_run0_eq

private def box10569_4_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram4_run0 0 0 7 8 (108124187718242) false).map Grid.toRows)
private def box10569_4_gram4_left : Option (Grid 12) := box10569_4_gram4_leftRows.map Grid.ofRows
private theorem box10569_4_gram4_left_eq : splitChild? row10569Orientation.signs box10569_4_gram4_run0 0 0 7 8 (108124187718242) false = box10569_4_gram4_left := by decide +kernel

private def box10569_4_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram4_run0 0 0 7 8 (108124187718242) true).map Grid.toRows)
private def box10569_4_gram4_right : Option (Grid 12) := box10569_4_gram4_rightRows.map Grid.ofRows
private theorem box10569_4_gram4_right_eq : splitChild? row10569Orientation.signs box10569_4_gram4_run0 0 0 7 8 (108124187718242) true = box10569_4_gram4_right := by decide +kernel

private def box10569_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874))).map Grid.toRows)
private def box10569_4_gram5_run0 : Option (Grid 12) := box10569_4_gram5_run0Rows.map Grid.ofRows
private theorem box10569_4_gram5_run0_eq : (box10569_4_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874)) = box10569_4_gram5_run0 := by decide +kernel

private theorem box10569_4_gram5_run : box10569_4_gram4_left.bind (run row10569Orientation.signs 4 0xba87ba84b784a874) = box10569_4_gram5_run0 :=
  box10569_4_gram5_run0_eq

def box10569_4_gram5 : Tree 12 := .close 4 0xba87ba84b784a874
private theorem box10569_4_gram5_checked : box10569_4_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram4_left = true :=
  Tree.checkToFrom_close_eq box10569_4_gram5_run (by decide +kernel)

private def box10569_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram4_right.bind (run row10569Orientation.signs 27 0xb0a8b096a08690a4ba84a874b9a387a39031403186a086ba43b8b4a8b3a893a860a893a7a387a0b691a4ba84a8749874a1747183a873))).map Grid.toRows)
private def box10569_4_gram6_run0 : Option (Grid 12) := box10569_4_gram6_run0Rows.map Grid.ofRows
private theorem box10569_4_gram6_run0_eq : (box10569_4_gram4_right.bind (run row10569Orientation.signs 27 0xb0a8b096a08690a4ba84a874b9a387a39031403186a086ba43b8b4a8b3a893a860a893a7a387a0b691a4ba84a8749874a1747183a873)) = box10569_4_gram6_run0 := by decide +kernel

private theorem box10569_4_gram6_run : box10569_4_gram4_right.bind (run row10569Orientation.signs 27 0xb0a8b096a08690a4ba84a874b9a387a39031403186a086ba43b8b4a8b3a893a860a893a7a387a0b691a4ba84a8749874a1747183a873) = box10569_4_gram6_run0 :=
  box10569_4_gram6_run0_eq

def box10569_4_gram6 : Tree 12 := .close 27 0xb0a8b096a08690a4ba84a874b9a387a39031403186a086ba43b8b4a8b3a893a860a893a7a387a0b691a4ba84a8749874a1747183a873
private theorem box10569_4_gram6_checked : box10569_4_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram4_right = true :=
  Tree.checkToFrom_close_eq box10569_4_gram6_run (by decide +kernel)

def box10569_4_gram4 : Tree 12 := .split 15 0x90a4b74081bab0a860a8a086b174b06286bab295b7a4ba94b984b184b084 7 8 (108124187718242) box10569_4_gram5 box10569_4_gram6
private theorem box10569_4_gram4_checked : box10569_4_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram3_left = true :=
  Tree.checkToFrom_split_eq box10569_4_gram4_run box10569_4_gram4_left_eq box10569_4_gram4_right_eq box10569_4_gram5_checked box10569_4_gram6_checked

private def box10569_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram3_right.bind (run row10569Orientation.signs 1 0xb7a4))).map Grid.toRows)
private def box10569_4_gram7_run0 : Option (Grid 12) := box10569_4_gram7_run0Rows.map Grid.ofRows
private theorem box10569_4_gram7_run0_eq : (box10569_4_gram3_right.bind (run row10569Orientation.signs 1 0xb7a4)) = box10569_4_gram7_run0 := by decide +kernel

private theorem box10569_4_gram7_run : box10569_4_gram3_right.bind (run row10569Orientation.signs 1 0xb7a4) = box10569_4_gram7_run0 :=
  box10569_4_gram7_run0_eq

private def box10569_4_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram7_run0 0 0 7 8 (108124187718242) false).map Grid.toRows)
private def box10569_4_gram7_left : Option (Grid 12) := box10569_4_gram7_leftRows.map Grid.ofRows
private theorem box10569_4_gram7_left_eq : splitChild? row10569Orientation.signs box10569_4_gram7_run0 0 0 7 8 (108124187718242) false = box10569_4_gram7_left := by decide +kernel

private def box10569_4_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram7_run0 0 0 7 8 (108124187718242) true).map Grid.toRows)
private def box10569_4_gram7_right : Option (Grid 12) := box10569_4_gram7_rightRows.map Grid.ofRows
private theorem box10569_4_gram7_right_eq : splitChild? row10569Orientation.signs box10569_4_gram7_run0 0 0 7 8 (108124187718242) true = box10569_4_gram7_right := by decide +kernel

private def box10569_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram7_left.bind (run row10569Orientation.signs 32 0x6021216021306120321060ba61b921b9b9a8b1a8b0a8619792b6b296b096b29576b491a490a4ba94a894b984b7849874b174a1747183a081403143a9b9a8b7a893a861a860a898a793a7a387ba84b184a8748174a0747083))).map Grid.toRows)
private def box10569_4_gram8_run0 : Option (Grid 12) := box10569_4_gram8_run0Rows.map Grid.ofRows
private theorem box10569_4_gram8_run0_eq : (box10569_4_gram7_left.bind (run row10569Orientation.signs 32 0x6021216021306120321060ba61b921b9b9a8b1a8b0a8619792b6b296b096b29576b491a490a4ba94a894b984b7849874b174a1747183a081403143a9b9a8b7a893a861a860a898a793a7a387ba84b184a8748174a0747083)) = box10569_4_gram8_run0 := by decide +kernel

private def box10569_4_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram8_run0.bind (run row10569Orientation.signs 12 0x6021216021306120321060ba61b921b9b9a8b1a8b0a86197))).map Grid.toRows)
private def box10569_4_gram8_run32 : Option (Grid 12) := box10569_4_gram8_run32Rows.map Grid.ofRows
private theorem box10569_4_gram8_run32_eq : (box10569_4_gram8_run0.bind (run row10569Orientation.signs 12 0x6021216021306120321060ba61b921b9b9a8b1a8b0a86197)) = box10569_4_gram8_run32 := by decide +kernel

private theorem box10569_4_gram8_run : box10569_4_gram7_left.bind (run row10569Orientation.signs 44 0x6021216021306120321060ba61b921b9b9a8b1a8b0a8619792b6b296b096b29576b491a490a4ba94a894b984b7849874b174a1747183a081403143a9b9a8b7a893a861a860a898a793a7a387ba84b184a8748174a0747083) = box10569_4_gram8_run32 :=
  run_from_eq row10569Orientation.signs 32 12 0x6021216021306120321060ba61b921b9b9a8b1a8b0a8619792b6b296b096b29576b491a490a4ba94a894b984b7849874b174a1747183a081403143a9b9a8b7a893a861a860a898a793a7a387ba84b184a8748174a0747083 box10569_4_gram8_run0_eq (box10569_4_gram8_run32_eq)

def box10569_4_gram8 : Tree 12 := .close 44 0x6021216021306120321060ba61b921b9b9a8b1a8b0a8619792b6b296b096b29576b491a490a4ba94a894b984b7849874b174a1747183a081403143a9b9a8b7a893a861a860a898a793a7a387ba84b184a8748174a0747083
private theorem box10569_4_gram8_checked : box10569_4_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_4_gram8_run (by decide +kernel)

private def box10569_4_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram7_right.bind (run row10569Orientation.signs 32 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397439790a4ba94b984a8748174a07498a387a39031403186a0431093a893a7a3974397a874a07487a3a0414031431093a893a7a397439791a490a4a874a17487a3718370834031431093a893a7a3974397817487a3718393a863a893a7a397a87487a3403143a9b9a893a893a7a387a874817487a37183a387a87498748174a873))).map Grid.toRows)
private def box10569_4_gram9_run0 : Option (Grid 12) := box10569_4_gram9_run0Rows.map Grid.ofRows
private theorem box10569_4_gram9_run0_eq : (box10569_4_gram7_right.bind (run row10569Orientation.signs 32 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397439790a4ba94b984a8748174a07498a387a39031403186a0431093a893a7a3974397a874a07487a3a0414031431093a893a7a397439791a490a4a874a17487a3718370834031431093a893a7a3974397817487a3718393a863a893a7a397a87487a3403143a9b9a893a893a7a387a874817487a37183a387a87498748174a873)) = box10569_4_gram9_run0 := by decide +kernel

private def box10569_4_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram9_run0.bind (run row10569Orientation.signs 32 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397439790a4ba94b984a8748174a07498a387a39031403186a0431093a893a7a3974397a874a07487a3a0414031431093a893a7a397439791a490a4a874a17487a3))).map Grid.toRows)
private def box10569_4_gram9_run32 : Option (Grid 12) := box10569_4_gram9_run32Rows.map Grid.ofRows
private theorem box10569_4_gram9_run32_eq : (box10569_4_gram9_run0.bind (run row10569Orientation.signs 32 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397439790a4ba94b984a8748174a07498a387a39031403186a0431093a893a7a3974397a874a07487a3a0414031431093a893a7a397439791a490a4a874a17487a3)) = box10569_4_gram9_run32 := by decide +kernel

private def box10569_4_gram9_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram9_run32.bind (run row10569Orientation.signs 32 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397))).map Grid.toRows)
private def box10569_4_gram9_run64 : Option (Grid 12) := box10569_4_gram9_run64Rows.map Grid.ofRows
private theorem box10569_4_gram9_run64_eq : (box10569_4_gram9_run32.bind (run row10569Orientation.signs 32 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397)) = box10569_4_gram9_run64 := by decide +kernel

private def box10569_4_gram9_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram9_run64.bind (run row10569Orientation.signs 32 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063ba))).map Grid.toRows)
private def box10569_4_gram9_run96 : Option (Grid 12) := box10569_4_gram9_run96Rows.map Grid.ofRows
private theorem box10569_4_gram9_run96_eq : (box10569_4_gram9_run64.bind (run row10569Orientation.signs 32 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063ba)) = box10569_4_gram9_run96 := by decide +kernel

private def box10569_4_gram9_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram9_run96.bind (run row10569Orientation.signs 11 0xb084807487a37043b062b271b741403121b072907230))).map Grid.toRows)
private def box10569_4_gram9_run128 : Option (Grid 12) := box10569_4_gram9_run128Rows.map Grid.ofRows
private theorem box10569_4_gram9_run128_eq : (box10569_4_gram9_run96.bind (run row10569Orientation.signs 11 0xb084807487a37043b062b271b741403121b072907230)) = box10569_4_gram9_run128 := by decide +kernel

private theorem box10569_4_gram9_run : box10569_4_gram7_right.bind (run row10569Orientation.signs 139 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397439790a4ba94b984a8748174a07498a387a39031403186a0431093a893a7a3974397a874a07487a3a0414031431093a893a7a397439791a490a4a874a17487a3718370834031431093a893a7a3974397817487a3718393a863a893a7a397a87487a3403143a9b9a893a893a7a387a874817487a37183a387a87498748174a873) = box10569_4_gram9_run128 :=
  run_from_eq row10569Orientation.signs 32 107 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397439790a4ba94b984a8748174a07498a387a39031403186a0431093a893a7a3974397a874a07487a3a0414031431093a893a7a397439791a490a4a874a17487a3718370834031431093a893a7a3974397817487a3718393a863a893a7a397a87487a3403143a9b9a893a893a7a387a874817487a37183a387a87498748174a873 box10569_4_gram9_run0_eq (run_from_eq row10569Orientation.signs 32 75 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397439790a4ba94b984a8748174a07498a387a39031403186a0431093a893a7a3974397a874a07487a3a0414031431093a893a7a397439791a490a4a874a17487a3 box10569_4_gram9_run32_eq (run_from_eq row10569Orientation.signs 32 43 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397 box10569_4_gram9_run64_eq (run_from_eq row10569Orientation.signs 32 11 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063ba box10569_4_gram9_run96_eq (box10569_4_gram9_run128_eq))))

def box10569_4_gram9 : Tree 12 := .close 139 0xb084807487a37043b062b271b741403121b0729072302130431060ba43a993a7a397b296b09690a4ba94b984b184b0849374817498a387a3b2a371837083926381437043a041903180314031639032909230431063bab3a893a860a893a7a3974387a29591a490a4ba94b984a874a1748174a07498a387a371839263814390314031639032909230431063bab3a893a860a893a7a397439790a4ba94b984a8748174a07498a387a39031403186a0431093a893a7a3974397a874a07487a3a0414031431093a893a7a397439791a490a4a874a17487a3718370834031431093a893a7a3974397817487a3718393a863a893a7a397a87487a3403143a9b9a893a893a7a387a874817487a37183a387a87498748174a873
private theorem box10569_4_gram9_checked : box10569_4_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram7_right = true :=
  Tree.checkToFrom_close_eq box10569_4_gram9_run (by decide +kernel)

def box10569_4_gram7 : Tree 12 := .split 1 0xb7a4 7 8 (108124187718242) box10569_4_gram8 box10569_4_gram9
private theorem box10569_4_gram7_checked : box10569_4_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_4_gram7_run box10569_4_gram7_left_eq box10569_4_gram7_right_eq box10569_4_gram8_checked box10569_4_gram9_checked

def box10569_4_gram3 : Tree 12 := .split 7 0x87a3a38787a3a38787a398748174 4 11 (-158702531986861) box10569_4_gram4 box10569_4_gram7
private theorem box10569_4_gram3_checked : box10569_4_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_4_gram3_run box10569_4_gram3_left_eq box10569_4_gram3_right_eq box10569_4_gram4_checked box10569_4_gram7_checked

def box10569_4_gram1 : Tree 12 := .split 22 0x4031431040314380431040314380431040314380431040314380431040314380403143804310b0a640314380 7 8 (79829812307704) box10569_4_gram2 box10569_4_gram3
private theorem box10569_4_gram1_checked : box10569_4_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_4_gram1_run box10569_4_gram1_left_eq box10569_4_gram1_right_eq box10569_4_gram2_checked box10569_4_gram3_checked

private def box10569_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram0_right.bind (run row10569Orientation.signs 1 0x4031))).map Grid.toRows)
private def box10569_4_gram10_run0 : Option (Grid 12) := box10569_4_gram10_run0Rows.map Grid.ofRows
private theorem box10569_4_gram10_run0_eq : (box10569_4_gram0_right.bind (run row10569Orientation.signs 1 0x4031)) = box10569_4_gram10_run0 := by decide +kernel

private theorem box10569_4_gram10_run : box10569_4_gram0_right.bind (run row10569Orientation.signs 1 0x4031) = box10569_4_gram10_run0 :=
  box10569_4_gram10_run0_eq

private def box10569_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram10_run0 0 0 7 8 (79829812307704) false).map Grid.toRows)
private def box10569_4_gram10_left : Option (Grid 12) := box10569_4_gram10_leftRows.map Grid.ofRows
private theorem box10569_4_gram10_left_eq : splitChild? row10569Orientation.signs box10569_4_gram10_run0 0 0 7 8 (79829812307704) false = box10569_4_gram10_left := by decide +kernel

private def box10569_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram10_run0 0 0 7 8 (79829812307704) true).map Grid.toRows)
private def box10569_4_gram10_right : Option (Grid 12) := box10569_4_gram10_rightRows.map Grid.ofRows
private theorem box10569_4_gram10_right_eq : splitChild? row10569Orientation.signs box10569_4_gram10_run0 0 0 7 8 (79829812307704) true = box10569_4_gram10_right := by decide +kernel

private def box10569_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram10_left.bind (run row10569Orientation.signs 6 0x843143104081803181748173))).map Grid.toRows)
private def box10569_4_gram11_run0 : Option (Grid 12) := box10569_4_gram11_run0Rows.map Grid.ofRows
private theorem box10569_4_gram11_run0_eq : (box10569_4_gram10_left.bind (run row10569Orientation.signs 6 0x843143104081803181748173)) = box10569_4_gram11_run0 := by decide +kernel

private theorem box10569_4_gram11_run : box10569_4_gram10_left.bind (run row10569Orientation.signs 6 0x843143104081803181748173) = box10569_4_gram11_run0 :=
  box10569_4_gram11_run0_eq

def box10569_4_gram11 : Tree 12 := .close 6 0x843143104081803181748173
private theorem box10569_4_gram11_checked : box10569_4_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram10_left = true :=
  Tree.checkToFrom_close_eq box10569_4_gram11_run (by decide +kernel)

private def box10569_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram10_right.bind (run row10569Orientation.signs 3 0x87a3a3879874))).map Grid.toRows)
private def box10569_4_gram12_run0 : Option (Grid 12) := box10569_4_gram12_run0Rows.map Grid.ofRows
private theorem box10569_4_gram12_run0_eq : (box10569_4_gram10_right.bind (run row10569Orientation.signs 3 0x87a3a3879874)) = box10569_4_gram12_run0 := by decide +kernel

private theorem box10569_4_gram12_run : box10569_4_gram10_right.bind (run row10569Orientation.signs 3 0x87a3a3879874) = box10569_4_gram12_run0 :=
  box10569_4_gram12_run0_eq

private def box10569_4_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram12_run0 0 0 4 11 (-64837470614227) false).map Grid.toRows)
private def box10569_4_gram12_left : Option (Grid 12) := box10569_4_gram12_leftRows.map Grid.ofRows
private theorem box10569_4_gram12_left_eq : splitChild? row10569Orientation.signs box10569_4_gram12_run0 0 0 4 11 (-64837470614227) false = box10569_4_gram12_left := by decide +kernel

private def box10569_4_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram12_run0 0 0 4 11 (-64837470614227) true).map Grid.toRows)
private def box10569_4_gram12_right : Option (Grid 12) := box10569_4_gram12_rightRows.map Grid.ofRows
private theorem box10569_4_gram12_right_eq : splitChild? row10569Orientation.signs box10569_4_gram12_run0 0 0 4 11 (-64837470614227) true = box10569_4_gram12_right := by decide +kernel

private theorem box10569_4_gram13_run : box10569_4_gram12_left.bind (run row10569Orientation.signs 0 0x0) = box10569_4_gram12_left :=
  run_from_zero row10569Orientation.signs 0 box10569_4_gram12_left

private def box10569_4_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram12_left 0 0 7 8 (108124187718242) false).map Grid.toRows)
private def box10569_4_gram13_left : Option (Grid 12) := box10569_4_gram13_leftRows.map Grid.ofRows
private theorem box10569_4_gram13_left_eq : splitChild? row10569Orientation.signs box10569_4_gram12_left 0 0 7 8 (108124187718242) false = box10569_4_gram13_left := by decide +kernel

private def box10569_4_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram12_left 0 0 7 8 (108124187718242) true).map Grid.toRows)
private def box10569_4_gram13_right : Option (Grid 12) := box10569_4_gram13_rightRows.map Grid.ofRows
private theorem box10569_4_gram13_right_eq : splitChild? row10569Orientation.signs box10569_4_gram12_left 0 0 7 8 (108124187718242) true = box10569_4_gram13_right := by decide +kernel

private def box10569_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram13_left.bind (run row10569Orientation.signs 4 0x3041438743818174))).map Grid.toRows)
private def box10569_4_gram14_run0 : Option (Grid 12) := box10569_4_gram14_run0Rows.map Grid.ofRows
private theorem box10569_4_gram14_run0_eq : (box10569_4_gram13_left.bind (run row10569Orientation.signs 4 0x3041438743818174)) = box10569_4_gram14_run0 := by decide +kernel

private theorem box10569_4_gram14_run : box10569_4_gram13_left.bind (run row10569Orientation.signs 4 0x3041438743818174) = box10569_4_gram14_run0 :=
  box10569_4_gram14_run0_eq

def box10569_4_gram14 : Tree 12 := .close 4 0x3041438743818174
private theorem box10569_4_gram14_checked : box10569_4_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram13_left = true :=
  Tree.checkToFrom_close_eq box10569_4_gram14_run (by decide +kernel)

private def box10569_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram13_right.bind (run row10569Orientation.signs 32 0x304143a993a7a3979374431040314310438787a340314310a397439793a893a7a397a87487a34031431093a893a7a397a87487a3403193a893a7a3974397a87487a393a893a7a387a87487a3a387a87487a3a3879874a873))).map Grid.toRows)
private def box10569_4_gram15_run0 : Option (Grid 12) := box10569_4_gram15_run0Rows.map Grid.ofRows
private theorem box10569_4_gram15_run0_eq : (box10569_4_gram13_right.bind (run row10569Orientation.signs 32 0x304143a993a7a3979374431040314310438787a340314310a397439793a893a7a397a87487a34031431093a893a7a397a87487a3403193a893a7a3974397a87487a393a893a7a387a87487a3a387a87487a3a3879874a873)) = box10569_4_gram15_run0 := by decide +kernel

private def box10569_4_gram15_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram15_run0.bind (run row10569Orientation.signs 12 0x304143a993a7a3979374431040314310438787a340314310))).map Grid.toRows)
private def box10569_4_gram15_run32 : Option (Grid 12) := box10569_4_gram15_run32Rows.map Grid.ofRows
private theorem box10569_4_gram15_run32_eq : (box10569_4_gram15_run0.bind (run row10569Orientation.signs 12 0x304143a993a7a3979374431040314310438787a340314310)) = box10569_4_gram15_run32 := by decide +kernel

private theorem box10569_4_gram15_run : box10569_4_gram13_right.bind (run row10569Orientation.signs 44 0x304143a993a7a3979374431040314310438787a340314310a397439793a893a7a397a87487a34031431093a893a7a397a87487a3403193a893a7a3974397a87487a393a893a7a387a87487a3a387a87487a3a3879874a873) = box10569_4_gram15_run32 :=
  run_from_eq row10569Orientation.signs 32 12 0x304143a993a7a3979374431040314310438787a340314310a397439793a893a7a397a87487a34031431093a893a7a397a87487a3403193a893a7a3974397a87487a393a893a7a387a87487a3a387a87487a3a3879874a873 box10569_4_gram15_run0_eq (box10569_4_gram15_run32_eq)

def box10569_4_gram15 : Tree 12 := .close 44 0x304143a993a7a3979374431040314310438787a340314310a397439793a893a7a397a87487a34031431093a893a7a397a87487a3403193a893a7a3974397a87487a393a893a7a387a87487a3a387a87487a3a3879874a873
private theorem box10569_4_gram15_checked : box10569_4_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram13_right = true :=
  Tree.checkToFrom_close_eq box10569_4_gram15_run (by decide +kernel)

def box10569_4_gram13 : Tree 12 := .split 0 0x0 7 8 (108124187718242) box10569_4_gram14 box10569_4_gram15
private theorem box10569_4_gram13_checked : box10569_4_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram12_left = true :=
  Tree.checkToFrom_split_eq box10569_4_gram13_run box10569_4_gram13_left_eq box10569_4_gram13_right_eq box10569_4_gram14_checked box10569_4_gram15_checked

private def box10569_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram12_right.bind (run row10569Orientation.signs 5 0x85baba8598b4ba94b984))).map Grid.toRows)
private def box10569_4_gram16_run0 : Option (Grid 12) := box10569_4_gram16_run0Rows.map Grid.ofRows
private theorem box10569_4_gram16_run0_eq : (box10569_4_gram12_right.bind (run row10569Orientation.signs 5 0x85baba8598b4ba94b984)) = box10569_4_gram16_run0 := by decide +kernel

private theorem box10569_4_gram16_run : box10569_4_gram12_right.bind (run row10569Orientation.signs 5 0x85baba8598b4ba94b984) = box10569_4_gram16_run0 :=
  box10569_4_gram16_run0_eq

private def box10569_4_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram16_run0 0 0 7 8 (108104587512539) false).map Grid.toRows)
private def box10569_4_gram16_left : Option (Grid 12) := box10569_4_gram16_leftRows.map Grid.ofRows
private theorem box10569_4_gram16_left_eq : splitChild? row10569Orientation.signs box10569_4_gram16_run0 0 0 7 8 (108104587512539) false = box10569_4_gram16_left := by decide +kernel

private def box10569_4_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_4_gram16_run0 0 0 7 8 (108104587512539) true).map Grid.toRows)
private def box10569_4_gram16_right : Option (Grid 12) := box10569_4_gram16_rightRows.map Grid.ofRows
private theorem box10569_4_gram16_right_eq : splitChild? row10569Orientation.signs box10569_4_gram16_run0 0 0 7 8 (108104587512539) true = box10569_4_gram16_right := by decide +kernel

private def box10569_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram16_left.bind (run row10569Orientation.signs 4 0x3041438743818174))).map Grid.toRows)
private def box10569_4_gram17_run0 : Option (Grid 12) := box10569_4_gram17_run0Rows.map Grid.ofRows
private theorem box10569_4_gram17_run0_eq : (box10569_4_gram16_left.bind (run row10569Orientation.signs 4 0x3041438743818174)) = box10569_4_gram17_run0 := by decide +kernel

private theorem box10569_4_gram17_run : box10569_4_gram16_left.bind (run row10569Orientation.signs 4 0x3041438743818174) = box10569_4_gram17_run0 :=
  box10569_4_gram17_run0_eq

def box10569_4_gram17 : Tree 12 := .close 4 0x3041438743818174
private theorem box10569_4_gram17_checked : box10569_4_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram16_left = true :=
  Tree.checkToFrom_close_eq box10569_4_gram17_run (by decide +kernel)

private def box10569_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_4_gram16_right.bind (run row10569Orientation.signs 22 0xa085a87487a35062a04185b995a865a860a8a387a8749874a17487a3718386b985b9a387b98498748174a873))).map Grid.toRows)
private def box10569_4_gram18_run0 : Option (Grid 12) := box10569_4_gram18_run0Rows.map Grid.ofRows
private theorem box10569_4_gram18_run0_eq : (box10569_4_gram16_right.bind (run row10569Orientation.signs 22 0xa085a87487a35062a04185b995a865a860a8a387a8749874a17487a3718386b985b9a387b98498748174a873)) = box10569_4_gram18_run0 := by decide +kernel

private theorem box10569_4_gram18_run : box10569_4_gram16_right.bind (run row10569Orientation.signs 22 0xa085a87487a35062a04185b995a865a860a8a387a8749874a17487a3718386b985b9a387b98498748174a873) = box10569_4_gram18_run0 :=
  box10569_4_gram18_run0_eq

def box10569_4_gram18 : Tree 12 := .close 22 0xa085a87487a35062a04185b995a865a860a8a387a8749874a17487a3718386b985b9a387b98498748174a873
private theorem box10569_4_gram18_checked : box10569_4_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram16_right = true :=
  Tree.checkToFrom_close_eq box10569_4_gram18_run (by decide +kernel)

def box10569_4_gram16 : Tree 12 := .split 5 0x85baba8598b4ba94b984 7 8 (108104587512539) box10569_4_gram17 box10569_4_gram18
private theorem box10569_4_gram16_checked : box10569_4_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram12_right = true :=
  Tree.checkToFrom_split_eq box10569_4_gram16_run box10569_4_gram16_left_eq box10569_4_gram16_right_eq box10569_4_gram17_checked box10569_4_gram18_checked

def box10569_4_gram12 : Tree 12 := .split 3 0x87a3a3879874 4 11 (-64837470614227) box10569_4_gram13 box10569_4_gram16
private theorem box10569_4_gram12_checked : box10569_4_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box10569_4_gram12_run box10569_4_gram12_left_eq box10569_4_gram12_right_eq box10569_4_gram13_checked box10569_4_gram16_checked

def box10569_4_gram10 : Tree 12 := .split 1 0x4031 7 8 (79829812307704) box10569_4_gram11 box10569_4_gram12
private theorem box10569_4_gram10_checked : box10569_4_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_4_gram10_run box10569_4_gram10_left_eq box10569_4_gram10_right_eq box10569_4_gram11_checked box10569_4_gram12_checked

def box10569_4_gram0 : Tree 12 := .split 11 0xa04121306320321061a960a891a4a174a041a197a083 4 11 (-111770001300544) box10569_4_gram1 box10569_4_gram10
private theorem box10569_4_gram0_checked : box10569_4_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_4_start = true :=
  Tree.checkToFrom_split_eq box10569_4_gram0_run box10569_4_gram0_left_eq box10569_4_gram0_right_eq box10569_4_gram1_checked box10569_4_gram10_checked

def box10569_4 : CoherenceTree 12 := .box box10569_4_gram0

theorem box10569_4_checked : box10569_4.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box10569_4_gram0)
    box10569_4_start_eq box10569_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
