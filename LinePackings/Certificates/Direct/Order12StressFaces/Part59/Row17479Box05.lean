module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part59.Row17479Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 17479 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box17479_5_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row17479Pattern row17479Cuts (205635062673177, 206004498580110)))).map Grid.toRows)
private def box17479_5_start : Option (Grid 12) := box17479_5_startRows.map Grid.ofRows
private theorem box17479_5_start_eq : (some (angleStart row17479Pattern row17479Cuts (205635062673177, 206004498580110))) = box17479_5_start := by decide +kernel

private theorem box17479_5_gram0_run : box17479_5_start.bind (run row17479Orientation.signs 0 0x0) = box17479_5_start :=
  run_from_zero row17479Orientation.signs 0 box17479_5_start

private def box17479_5_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_start 0 0 0 5 (114756288986714) false).map Grid.toRows)
private def box17479_5_gram0_left : Option (Grid 12) := box17479_5_gram0_leftRows.map Grid.ofRows
private theorem box17479_5_gram0_left_eq : splitChild? row17479Orientation.signs box17479_5_start 0 0 0 5 (114756288986714) false = box17479_5_gram0_left := by decide +kernel

private def box17479_5_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_start 0 0 0 5 (114756288986714) true).map Grid.toRows)
private def box17479_5_gram0_right : Option (Grid 12) := box17479_5_gram0_rightRows.map Grid.ofRows
private theorem box17479_5_gram0_right_eq : splitChild? row17479Orientation.signs box17479_5_start 0 0 0 5 (114756288986714) true = box17479_5_gram0_right := by decide +kernel

private theorem box17479_5_gram1_run : box17479_5_gram0_left.bind (run row17479Orientation.signs 0 0x0) = box17479_5_gram0_left :=
  run_from_zero row17479Orientation.signs 0 box17479_5_gram0_left

private def box17479_5_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram0_left 0 0 1 5 (114756288986714) false).map Grid.toRows)
private def box17479_5_gram1_left : Option (Grid 12) := box17479_5_gram1_leftRows.map Grid.ofRows
private theorem box17479_5_gram1_left_eq : splitChild? row17479Orientation.signs box17479_5_gram0_left 0 0 1 5 (114756288986714) false = box17479_5_gram1_left := by decide +kernel

private def box17479_5_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram0_left 0 0 1 5 (114756288986714) true).map Grid.toRows)
private def box17479_5_gram1_right : Option (Grid 12) := box17479_5_gram1_rightRows.map Grid.ofRows
private theorem box17479_5_gram1_right_eq : splitChild? row17479Orientation.signs box17479_5_gram0_left 0 0 1 5 (114756288986714) true = box17479_5_gram1_right := by decide +kernel

private theorem box17479_5_gram2_run : box17479_5_gram1_left.bind (run row17479Orientation.signs 0 0x0) = box17479_5_gram1_left :=
  run_from_zero row17479Orientation.signs 0 box17479_5_gram1_left

private def box17479_5_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram1_left 0 0 0 5 (69132184190016) false).map Grid.toRows)
private def box17479_5_gram2_left : Option (Grid 12) := box17479_5_gram2_leftRows.map Grid.ofRows
private theorem box17479_5_gram2_left_eq : splitChild? row17479Orientation.signs box17479_5_gram1_left 0 0 0 5 (69132184190016) false = box17479_5_gram2_left := by decide +kernel

private def box17479_5_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram1_left 0 0 0 5 (69132184190016) true).map Grid.toRows)
private def box17479_5_gram2_right : Option (Grid 12) := box17479_5_gram2_rightRows.map Grid.ofRows
private theorem box17479_5_gram2_right_eq : splitChild? row17479Orientation.signs box17479_5_gram1_left 0 0 0 5 (69132184190016) true = box17479_5_gram2_right := by decide +kernel

private def box17479_5_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram2_left.bind (run row17479Orientation.signs 7 0x509797a570527590975097a59560))).map Grid.toRows)
private def box17479_5_gram3_run0 : Option (Grid 12) := box17479_5_gram3_run0Rows.map Grid.ofRows
private theorem box17479_5_gram3_run0_eq : (box17479_5_gram2_left.bind (run row17479Orientation.signs 7 0x509797a570527590975097a59560)) = box17479_5_gram3_run0 := by decide +kernel

private theorem box17479_5_gram3_run : box17479_5_gram2_left.bind (run row17479Orientation.signs 7 0x509797a570527590975097a59560) = box17479_5_gram3_run0 :=
  box17479_5_gram3_run0_eq

def box17479_5_gram3 : Tree 12 := .close 7 0x509797a570527590975097a59560
private theorem box17479_5_gram3_checked : box17479_5_gram3.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram2_left = true :=
  Tree.checkToFrom_close_eq box17479_5_gram3_run (by decide +kernel)

private def box17479_5_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram2_right.bind (run row17479Orientation.signs 32 0x75919560715050a7a597519797a57195a0957095a075907560527590956097507150509797a570959075519375909750915097a5a095709553909560956292606052))).map Grid.toRows)
private def box17479_5_gram4_run0 : Option (Grid 12) := box17479_5_gram4_run0Rows.map Grid.ofRows
private theorem box17479_5_gram4_run0_eq : (box17479_5_gram2_right.bind (run row17479Orientation.signs 32 0x75919560715050a7a597519797a57195a0957095a075907560527590956097507150509797a570959075519375909750915097a5a095709553909560956292606052)) = box17479_5_gram4_run0 := by decide +kernel

private def box17479_5_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram4_run0.bind (run row17479Orientation.signs 1 0x7591))).map Grid.toRows)
private def box17479_5_gram4_run32 : Option (Grid 12) := box17479_5_gram4_run32Rows.map Grid.ofRows
private theorem box17479_5_gram4_run32_eq : (box17479_5_gram4_run0.bind (run row17479Orientation.signs 1 0x7591)) = box17479_5_gram4_run32 := by decide +kernel

private theorem box17479_5_gram4_run : box17479_5_gram2_right.bind (run row17479Orientation.signs 33 0x75919560715050a7a597519797a57195a0957095a075907560527590956097507150509797a570959075519375909750915097a5a095709553909560956292606052) = box17479_5_gram4_run32 :=
  run_from_eq row17479Orientation.signs 32 1 0x75919560715050a7a597519797a57195a0957095a075907560527590956097507150509797a570959075519375909750915097a5a095709553909560956292606052 box17479_5_gram4_run0_eq (box17479_5_gram4_run32_eq)

def box17479_5_gram4 : Tree 12 := .close 33 0x75919560715050a7a597519797a57195a0957095a075907560527590956097507150509797a570959075519375909750915097a5a095709553909560956292606052
private theorem box17479_5_gram4_checked : box17479_5_gram4.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram2_right = true :=
  Tree.checkToFrom_close_eq box17479_5_gram4_run (by decide +kernel)

def box17479_5_gram2 : Tree 12 := .split 0 0x0 0 5 (69132184190016) box17479_5_gram3 box17479_5_gram4
private theorem box17479_5_gram2_checked : box17479_5_gram2.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram1_left = true :=
  Tree.checkToFrom_split_eq box17479_5_gram2_run box17479_5_gram2_left_eq box17479_5_gram2_right_eq box17479_5_gram3_checked box17479_5_gram4_checked

private def box17479_5_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram1_right.bind (run row17479Orientation.signs 15 0x425150212150213051203210502121305120321021303210215021303210))).map Grid.toRows)
private def box17479_5_gram5_run0 : Option (Grid 12) := box17479_5_gram5_run0Rows.map Grid.ofRows
private theorem box17479_5_gram5_run0_eq : (box17479_5_gram1_right.bind (run row17479Orientation.signs 15 0x425150212150213051203210502121305120321021303210215021303210)) = box17479_5_gram5_run0 := by decide +kernel

private theorem box17479_5_gram5_run : box17479_5_gram1_right.bind (run row17479Orientation.signs 15 0x425150212150213051203210502121305120321021303210215021303210) = box17479_5_gram5_run0 :=
  box17479_5_gram5_run0_eq

private def box17479_5_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram5_run0 0 0 0 5 (77608762973433) false).map Grid.toRows)
private def box17479_5_gram5_left : Option (Grid 12) := box17479_5_gram5_leftRows.map Grid.ofRows
private theorem box17479_5_gram5_left_eq : splitChild? row17479Orientation.signs box17479_5_gram5_run0 0 0 0 5 (77608762973433) false = box17479_5_gram5_left := by decide +kernel

private def box17479_5_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram5_run0 0 0 0 5 (77608762973433) true).map Grid.toRows)
private def box17479_5_gram5_right : Option (Grid 12) := box17479_5_gram5_rightRows.map Grid.ofRows
private theorem box17479_5_gram5_right_eq : splitChild? row17479Orientation.signs box17479_5_gram5_run0 0 0 0 5 (77608762973433) true = box17479_5_gram5_right := by decide +kernel

private def box17479_5_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram5_left.bind (run row17479Orientation.signs 14 0x521050a7a095a075a043705240514321502195602150213051203210))).map Grid.toRows)
private def box17479_5_gram6_run0 : Option (Grid 12) := box17479_5_gram6_run0Rows.map Grid.ofRows
private theorem box17479_5_gram6_run0_eq : (box17479_5_gram5_left.bind (run row17479Orientation.signs 14 0x521050a7a095a075a043705240514321502195602150213051203210)) = box17479_5_gram6_run0 := by decide +kernel

private theorem box17479_5_gram6_run : box17479_5_gram5_left.bind (run row17479Orientation.signs 14 0x521050a7a095a075a043705240514321502195602150213051203210) = box17479_5_gram6_run0 :=
  box17479_5_gram6_run0_eq

def box17479_5_gram6 : Tree 12 := .close 14 0x521050a7a095a075a043705240514321502195602150213051203210
private theorem box17479_5_gram6_checked : box17479_5_gram6.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram5_left = true :=
  Tree.checkToFrom_close_eq box17479_5_gram6_run (by decide +kernel)

private def box17479_5_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram5_right.bind (run row17479Orientation.signs 28 0x75a0a59075909560509797a5a07590757092923175909750915097a570a5a09570959265a043a04143219560213032106052425140512150))).map Grid.toRows)
private def box17479_5_gram7_run0 : Option (Grid 12) := box17479_5_gram7_run0Rows.map Grid.ofRows
private theorem box17479_5_gram7_run0_eq : (box17479_5_gram5_right.bind (run row17479Orientation.signs 28 0x75a0a59075909560509797a5a07590757092923175909750915097a570a5a09570959265a043a04143219560213032106052425140512150)) = box17479_5_gram7_run0 := by decide +kernel

private theorem box17479_5_gram7_run : box17479_5_gram5_right.bind (run row17479Orientation.signs 28 0x75a0a59075909560509797a5a07590757092923175909750915097a570a5a09570959265a043a04143219560213032106052425140512150) = box17479_5_gram7_run0 :=
  box17479_5_gram7_run0_eq

def box17479_5_gram7 : Tree 12 := .close 28 0x75a0a59075909560509797a5a07590757092923175909750915097a570a5a09570959265a043a04143219560213032106052425140512150
private theorem box17479_5_gram7_checked : box17479_5_gram7.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram5_right = true :=
  Tree.checkToFrom_close_eq box17479_5_gram7_run (by decide +kernel)

def box17479_5_gram5 : Tree 12 := .split 15 0x425150212150213051203210502121305120321021303210215021303210 0 5 (77608762973433) box17479_5_gram6 box17479_5_gram7
private theorem box17479_5_gram5_checked : box17479_5_gram5.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram1_right = true :=
  Tree.checkToFrom_split_eq box17479_5_gram5_run box17479_5_gram5_left_eq box17479_5_gram5_right_eq box17479_5_gram6_checked box17479_5_gram7_checked

def box17479_5_gram1 : Tree 12 := .split 0 0x0 1 5 (114756288986714) box17479_5_gram2 box17479_5_gram5
private theorem box17479_5_gram1_checked : box17479_5_gram1.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram0_left = true :=
  Tree.checkToFrom_split_eq box17479_5_gram1_run box17479_5_gram1_left_eq box17479_5_gram1_right_eq box17479_5_gram2_checked box17479_5_gram5_checked

private theorem box17479_5_gram8_run : box17479_5_gram0_right.bind (run row17479Orientation.signs 0 0x0) = box17479_5_gram0_right :=
  run_from_zero row17479Orientation.signs 0 box17479_5_gram0_right

private def box17479_5_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram0_right 0 0 1 5 (114756288986714) false).map Grid.toRows)
private def box17479_5_gram8_left : Option (Grid 12) := box17479_5_gram8_leftRows.map Grid.ofRows
private theorem box17479_5_gram8_left_eq : splitChild? row17479Orientation.signs box17479_5_gram0_right 0 0 1 5 (114756288986714) false = box17479_5_gram8_left := by decide +kernel

private def box17479_5_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram0_right 0 0 1 5 (114756288986714) true).map Grid.toRows)
private def box17479_5_gram8_right : Option (Grid 12) := box17479_5_gram8_rightRows.map Grid.ofRows
private theorem box17479_5_gram8_right_eq : splitChild? row17479Orientation.signs box17479_5_gram0_right 0 0 1 5 (114756288986714) true = box17479_5_gram8_right := by decide +kernel

private def box17479_5_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram8_left.bind (run row17479Orientation.signs 1 0xa154))).map Grid.toRows)
private def box17479_5_gram9_run0 : Option (Grid 12) := box17479_5_gram9_run0Rows.map Grid.ofRows
private theorem box17479_5_gram9_run0_eq : (box17479_5_gram8_left.bind (run row17479Orientation.signs 1 0xa154)) = box17479_5_gram9_run0 := by decide +kernel

private theorem box17479_5_gram9_run : box17479_5_gram8_left.bind (run row17479Orientation.signs 1 0xa154) = box17479_5_gram9_run0 :=
  box17479_5_gram9_run0_eq

private def box17479_5_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram9_run0 0 0 1 5 (69132184190016) false).map Grid.toRows)
private def box17479_5_gram9_left : Option (Grid 12) := box17479_5_gram9_leftRows.map Grid.ofRows
private theorem box17479_5_gram9_left_eq : splitChild? row17479Orientation.signs box17479_5_gram9_run0 0 0 1 5 (69132184190016) false = box17479_5_gram9_left := by decide +kernel

private def box17479_5_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram9_run0 0 0 1 5 (69132184190016) true).map Grid.toRows)
private def box17479_5_gram9_right : Option (Grid 12) := box17479_5_gram9_rightRows.map Grid.ofRows
private theorem box17479_5_gram9_right_eq : splitChild? row17479Orientation.signs box17479_5_gram9_run0 0 0 1 5 (69132184190016) true = box17479_5_gram9_right := by decide +kernel

private def box17479_5_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram9_left.bind (run row17479Orientation.signs 8 0x71b571a5a1b451b4b154a154b581ba51))).map Grid.toRows)
private def box17479_5_gram10_run0 : Option (Grid 12) := box17479_5_gram10_run0Rows.map Grid.ofRows
private theorem box17479_5_gram10_run0_eq : (box17479_5_gram9_left.bind (run row17479Orientation.signs 8 0x71b571a5a1b451b4b154a154b581ba51)) = box17479_5_gram10_run0 := by decide +kernel

private theorem box17479_5_gram10_run : box17479_5_gram9_left.bind (run row17479Orientation.signs 8 0x71b571a5a1b451b4b154a154b581ba51) = box17479_5_gram10_run0 :=
  box17479_5_gram10_run0_eq

def box17479_5_gram10 : Tree 12 := .close 8 0x71b571a5a1b451b4b154a154b581ba51
private theorem box17479_5_gram10_checked : box17479_5_gram10.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram9_left = true :=
  Tree.checkToFrom_close_eq box17479_5_gram10_run (by decide +kernel)

private def box17479_5_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram9_right.bind (run row17479Orientation.signs 16 0x6052504140319460431060525041403143104031431040314310b58140514031))).map Grid.toRows)
private def box17479_5_gram11_run0 : Option (Grid 12) := box17479_5_gram11_run0Rows.map Grid.ofRows
private theorem box17479_5_gram11_run0_eq : (box17479_5_gram9_right.bind (run row17479Orientation.signs 16 0x6052504140319460431060525041403143104031431040314310b58140514031)) = box17479_5_gram11_run0 := by decide +kernel

private theorem box17479_5_gram11_run : box17479_5_gram9_right.bind (run row17479Orientation.signs 16 0x6052504140319460431060525041403143104031431040314310b58140514031) = box17479_5_gram11_run0 :=
  box17479_5_gram11_run0_eq

private def box17479_5_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram11_run0 0 0 0 5 (147281326867185) false).map Grid.toRows)
private def box17479_5_gram11_left : Option (Grid 12) := box17479_5_gram11_leftRows.map Grid.ofRows
private theorem box17479_5_gram11_left_eq : splitChild? row17479Orientation.signs box17479_5_gram11_run0 0 0 0 5 (147281326867185) false = box17479_5_gram11_left := by decide +kernel

private def box17479_5_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram11_run0 0 0 0 5 (147281326867185) true).map Grid.toRows)
private def box17479_5_gram11_right : Option (Grid 12) := box17479_5_gram11_rightRows.map Grid.ofRows
private theorem box17479_5_gram11_right_eq : splitChild? row17479Orientation.signs box17479_5_gram11_run0 0 0 0 5 (147281326867185) true = box17479_5_gram11_right := by decide +kernel

private def box17479_5_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram11_left.bind (run row17479Orientation.signs 32 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a690539095609250715061502150713086106310a0b797a58795a3957395a0957095b685926561935193b0729052ba51b641b541539095605160975086106310a0b770959265b0646193b072905295609830631097a5b685926561939052b641956097509150615063109265806561939143615270526052b281956021509540634053104310))).map Grid.toRows)
private def box17479_5_gram12_run0 : Option (Grid 12) := box17479_5_gram12_run0Rows.map Grid.ofRows
private theorem box17479_5_gram12_run0_eq : (box17479_5_gram11_left.bind (run row17479Orientation.signs 32 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a690539095609250715061502150713086106310a0b797a58795a3957395a0957095b685926561935193b0729052ba51b641b541539095605160975086106310a0b770959265b0646193b072905295609830631097a5b685926561939052b641956097509150615063109265806561939143615270526052b281956021509540634053104310)) = box17479_5_gram12_run0 := by decide +kernel

private def box17479_5_gram12_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram12_run0.bind (run row17479Orientation.signs 32 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a690539095609250715061502150713086106310a0b797a58795a3957395a0957095b685926561935193b0729052ba51b641b541539095605160975086106310a0b770959265))).map Grid.toRows)
private def box17479_5_gram12_run32 : Option (Grid 12) := box17479_5_gram12_run32Rows.map Grid.ofRows
private theorem box17479_5_gram12_run32_eq : (box17479_5_gram12_run0.bind (run row17479Orientation.signs 32 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a690539095609250715061502150713086106310a0b797a58795a3957395a0957095b685926561935193b0729052ba51b641b541539095605160975086106310a0b770959265)) = box17479_5_gram12_run32 := by decide +kernel

private def box17479_5_gram12_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram12_run32.bind (run row17479Orientation.signs 32 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a69053909560))).map Grid.toRows)
private def box17479_5_gram12_run64 : Option (Grid 12) := box17479_5_gram12_run64Rows.map Grid.ofRows
private theorem box17479_5_gram12_run64_eq : (box17479_5_gram12_run32.bind (run row17479Orientation.signs 32 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a69053909560)) = box17479_5_gram12_run64 := by decide +kernel

private def box17479_5_gram12_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram12_run64.bind (run row17479Orientation.signs 4 0x521021b7b2a72187))).map Grid.toRows)
private def box17479_5_gram12_run96 : Option (Grid 12) := box17479_5_gram12_run96Rows.map Grid.ofRows
private theorem box17479_5_gram12_run96_eq : (box17479_5_gram12_run64.bind (run row17479Orientation.signs 4 0x521021b7b2a72187)) = box17479_5_gram12_run96 := by decide +kernel

private theorem box17479_5_gram12_run : box17479_5_gram11_left.bind (run row17479Orientation.signs 100 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a690539095609250715061502150713086106310a0b797a58795a3957395a0957095b685926561935193b0729052ba51b641b541539095605160975086106310a0b770959265b0646193b072905295609830631097a5b685926561939052b641956097509150615063109265806561939143615270526052b281956021509540634053104310) = box17479_5_gram12_run96 :=
  run_from_eq row17479Orientation.signs 32 68 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a690539095609250715061502150713086106310a0b797a58795a3957395a0957095b685926561935193b0729052ba51b641b541539095605160975086106310a0b770959265b0646193b072905295609830631097a5b685926561939052b641956097509150615063109265806561939143615270526052b281956021509540634053104310 box17479_5_gram12_run0_eq (run_from_eq row17479Orientation.signs 32 36 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a690539095609250715061502150713086106310a0b797a58795a3957395a0957095b685926561935193b0729052ba51b641b541539095605160975086106310a0b770959265 box17479_5_gram12_run32_eq (run_from_eq row17479Orientation.signs 32 4 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a69053909560 box17479_5_gram12_run64_eq (box17479_5_gram12_run96_eq)))

def box17479_5_gram12 : Tree 12 := .close 100 0x521021b7b2a721877195a265a6b45193718287b1b6719751a6905390ba609560b6a797a571a5a175a075b06461935193a14376927182b072905287b1b681b2814051a690539095609250715061502150713086106310a0b797a58795a3957395a0957095b685926561935193b0729052ba51b641b541539095605160975086106310a0b770959265b0646193b072905295609830631097a5b685926561939052b641956097509150615063109265806561939143615270526052b281956021509540634053104310
private theorem box17479_5_gram12_checked : box17479_5_gram12.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram11_left = true :=
  Tree.checkToFrom_close_eq box17479_5_gram12_run (by decide +kernel)

private def box17479_5_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram11_right.bind (run row17479Orientation.signs 30 0x956095209265904395625041923140319460916021503240914095309430431092656193914361526052405150414031425021509540634095304310))).map Grid.toRows)
private def box17479_5_gram13_run0 : Option (Grid 12) := box17479_5_gram13_run0Rows.map Grid.ofRows
private theorem box17479_5_gram13_run0_eq : (box17479_5_gram11_right.bind (run row17479Orientation.signs 30 0x956095209265904395625041923140319460916021503240914095309430431092656193914361526052405150414031425021509540634095304310)) = box17479_5_gram13_run0 := by decide +kernel

private theorem box17479_5_gram13_run : box17479_5_gram11_right.bind (run row17479Orientation.signs 30 0x956095209265904395625041923140319460916021503240914095309430431092656193914361526052405150414031425021509540634095304310) = box17479_5_gram13_run0 :=
  box17479_5_gram13_run0_eq

def box17479_5_gram13 : Tree 12 := .close 30 0x956095209265904395625041923140319460916021503240914095309430431092656193914361526052405150414031425021509540634095304310
private theorem box17479_5_gram13_checked : box17479_5_gram13.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram11_right = true :=
  Tree.checkToFrom_close_eq box17479_5_gram13_run (by decide +kernel)

def box17479_5_gram11 : Tree 12 := .split 16 0x6052504140319460431060525041403143104031431040314310b58140514031 0 5 (147281326867185) box17479_5_gram12 box17479_5_gram13
private theorem box17479_5_gram11_checked : box17479_5_gram11.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram9_right = true :=
  Tree.checkToFrom_split_eq box17479_5_gram11_run box17479_5_gram11_left_eq box17479_5_gram11_right_eq box17479_5_gram12_checked box17479_5_gram13_checked

def box17479_5_gram9 : Tree 12 := .split 1 0xa154 1 5 (69132184190016) box17479_5_gram10 box17479_5_gram11
private theorem box17479_5_gram9_checked : box17479_5_gram9.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram8_left = true :=
  Tree.checkToFrom_split_eq box17479_5_gram9_run box17479_5_gram9_left_eq box17479_5_gram9_right_eq box17479_5_gram10_checked box17479_5_gram11_checked

private def box17479_5_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram8_right.bind (run row17479Orientation.signs 8 0x2130321021303210213032102185b581))).map Grid.toRows)
private def box17479_5_gram14_run0 : Option (Grid 12) := box17479_5_gram14_run0Rows.map Grid.ofRows
private theorem box17479_5_gram14_run0_eq : (box17479_5_gram8_right.bind (run row17479Orientation.signs 8 0x2130321021303210213032102185b581)) = box17479_5_gram14_run0 := by decide +kernel

private theorem box17479_5_gram14_run : box17479_5_gram8_right.bind (run row17479Orientation.signs 8 0x2130321021303210213032102185b581) = box17479_5_gram14_run0 :=
  box17479_5_gram14_run0_eq

private def box17479_5_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram14_run0 0 0 0 5 (160380393783412) false).map Grid.toRows)
private def box17479_5_gram14_left : Option (Grid 12) := box17479_5_gram14_leftRows.map Grid.ofRows
private theorem box17479_5_gram14_left_eq : splitChild? row17479Orientation.signs box17479_5_gram14_run0 0 0 0 5 (160380393783412) false = box17479_5_gram14_left := by decide +kernel

private def box17479_5_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram14_run0 0 0 0 5 (160380393783412) true).map Grid.toRows)
private def box17479_5_gram14_right : Option (Grid 12) := box17479_5_gram14_rightRows.map Grid.ofRows
private theorem box17479_5_gram14_right_eq : splitChild? row17479Orientation.signs box17479_5_gram14_run0 0 0 0 5 (160380393783412) true = box17479_5_gram14_right := by decide +kernel

private def box17479_5_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram14_left.bind (run row17479Orientation.signs 1 0x6052))).map Grid.toRows)
private def box17479_5_gram15_run0 : Option (Grid 12) := box17479_5_gram15_run0Rows.map Grid.ofRows
private theorem box17479_5_gram15_run0_eq : (box17479_5_gram14_left.bind (run row17479Orientation.signs 1 0x6052)) = box17479_5_gram15_run0 := by decide +kernel

private theorem box17479_5_gram15_run : box17479_5_gram14_left.bind (run row17479Orientation.signs 1 0x6052) = box17479_5_gram15_run0 :=
  box17479_5_gram15_run0_eq

private def box17479_5_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram15_run0 0 0 1 5 (152532716827270) false).map Grid.toRows)
private def box17479_5_gram15_left : Option (Grid 12) := box17479_5_gram15_leftRows.map Grid.ofRows
private theorem box17479_5_gram15_left_eq : splitChild? row17479Orientation.signs box17479_5_gram15_run0 0 0 1 5 (152532716827270) false = box17479_5_gram15_left := by decide +kernel

private def box17479_5_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram15_run0 0 0 1 5 (152532716827270) true).map Grid.toRows)
private def box17479_5_gram15_right : Option (Grid 12) := box17479_5_gram15_rightRows.map Grid.ofRows
private theorem box17479_5_gram15_right_eq : splitChild? row17479Orientation.signs box17479_5_gram15_run0 0 0 1 5 (152532716827270) true = box17479_5_gram15_right := by decide +kernel

private def box17479_5_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram15_left.bind (run row17479Orientation.signs 7 0x9543432194606152425140515310))).map Grid.toRows)
private def box17479_5_gram16_run0 : Option (Grid 12) := box17479_5_gram16_run0Rows.map Grid.ofRows
private theorem box17479_5_gram16_run0_eq : (box17479_5_gram15_left.bind (run row17479Orientation.signs 7 0x9543432194606152425140515310)) = box17479_5_gram16_run0 := by decide +kernel

private theorem box17479_5_gram16_run : box17479_5_gram15_left.bind (run row17479Orientation.signs 7 0x9543432194606152425140515310) = box17479_5_gram16_run0 :=
  box17479_5_gram16_run0_eq

private def box17479_5_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram16_run0 0 0 0 5 (137568341385063) false).map Grid.toRows)
private def box17479_5_gram16_left : Option (Grid 12) := box17479_5_gram16_leftRows.map Grid.ofRows
private theorem box17479_5_gram16_left_eq : splitChild? row17479Orientation.signs box17479_5_gram16_run0 0 0 0 5 (137568341385063) false = box17479_5_gram16_left := by decide +kernel

private def box17479_5_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17479Orientation.signs box17479_5_gram16_run0 0 0 0 5 (137568341385063) true).map Grid.toRows)
private def box17479_5_gram16_right : Option (Grid 12) := box17479_5_gram16_rightRows.map Grid.ofRows
private theorem box17479_5_gram16_right_eq : splitChild? row17479Orientation.signs box17479_5_gram16_run0 0 0 0 5 (137568341385063) true = box17479_5_gram16_right := by decide +kernel

private def box17479_5_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram16_left.bind (run row17479Orientation.signs 32 0xa096a076a6b476b1b681b671ba61a69076907150a1307130972097a5a0957095a07592656193a14376927592b68195609750765092508610631097a5a3957095b685926561939052865195609150631097a5639592658065a0536052956061505310))).map Grid.toRows)
private def box17479_5_gram17_run0 : Option (Grid 12) := box17479_5_gram17_run0Rows.map Grid.ofRows
private theorem box17479_5_gram17_run0_eq : (box17479_5_gram16_left.bind (run row17479Orientation.signs 32 0xa096a076a6b476b1b681b671ba61a69076907150a1307130972097a5a0957095a07592656193a14376927592b68195609750765092508610631097a5a3957095b685926561939052865195609150631097a5639592658065a0536052956061505310)) = box17479_5_gram17_run0 := by decide +kernel

private def box17479_5_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram17_run0.bind (run row17479Orientation.signs 17 0xa096a076a6b476b1b681b671ba61a69076907150a1307130972097a5a0957095a075))).map Grid.toRows)
private def box17479_5_gram17_run32 : Option (Grid 12) := box17479_5_gram17_run32Rows.map Grid.ofRows
private theorem box17479_5_gram17_run32_eq : (box17479_5_gram17_run0.bind (run row17479Orientation.signs 17 0xa096a076a6b476b1b681b671ba61a69076907150a1307130972097a5a0957095a075)) = box17479_5_gram17_run32 := by decide +kernel

private theorem box17479_5_gram17_run : box17479_5_gram16_left.bind (run row17479Orientation.signs 49 0xa096a076a6b476b1b681b671ba61a69076907150a1307130972097a5a0957095a07592656193a14376927592b68195609750765092508610631097a5a3957095b685926561939052865195609150631097a5639592658065a0536052956061505310) = box17479_5_gram17_run32 :=
  run_from_eq row17479Orientation.signs 32 17 0xa096a076a6b476b1b681b671ba61a69076907150a1307130972097a5a0957095a07592656193a14376927592b68195609750765092508610631097a5a3957095b685926561939052865195609150631097a5639592658065a0536052956061505310 box17479_5_gram17_run0_eq (box17479_5_gram17_run32_eq)

def box17479_5_gram17 : Tree 12 := .close 49 0xa096a076a6b476b1b681b671ba61a69076907150a1307130972097a5a0957095a07592656193a14376927592b68195609750765092508610631097a5a3957095b685926561939052865195609150631097a5639592658065a0536052956061505310
private theorem box17479_5_gram17_checked : box17479_5_gram17.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram16_left = true :=
  Tree.checkToFrom_close_eq box17479_5_gram17_run (by decide +kernel)

private def box17479_5_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram16_right.bind (run row17479Orientation.signs 22 0x1085809398608610619398539053914363524321956063403210806540539543605240314321425021505310))).map Grid.toRows)
private def box17479_5_gram18_run0 : Option (Grid 12) := box17479_5_gram18_run0Rows.map Grid.ofRows
private theorem box17479_5_gram18_run0_eq : (box17479_5_gram16_right.bind (run row17479Orientation.signs 22 0x1085809398608610619398539053914363524321956063403210806540539543605240314321425021505310)) = box17479_5_gram18_run0 := by decide +kernel

private theorem box17479_5_gram18_run : box17479_5_gram16_right.bind (run row17479Orientation.signs 22 0x1085809398608610619398539053914363524321956063403210806540539543605240314321425021505310) = box17479_5_gram18_run0 :=
  box17479_5_gram18_run0_eq

def box17479_5_gram18 : Tree 12 := .close 22 0x1085809398608610619398539053914363524321956063403210806540539543605240314321425021505310
private theorem box17479_5_gram18_checked : box17479_5_gram18.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram16_right = true :=
  Tree.checkToFrom_close_eq box17479_5_gram18_run (by decide +kernel)

def box17479_5_gram16 : Tree 12 := .split 7 0x9543432194606152425140515310 0 5 (137568341385063) box17479_5_gram17 box17479_5_gram18
private theorem box17479_5_gram16_checked : box17479_5_gram16.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram15_left = true :=
  Tree.checkToFrom_split_eq box17479_5_gram16_run box17479_5_gram16_left_eq box17479_5_gram16_right_eq box17479_5_gram17_checked box17479_5_gram18_checked

private def box17479_5_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram15_right.bind (run row17479Orientation.signs 1 0x2185))).map Grid.toRows)
private def box17479_5_gram19_run0 : Option (Grid 12) := box17479_5_gram19_run0Rows.map Grid.ofRows
private theorem box17479_5_gram19_run0_eq : (box17479_5_gram15_right.bind (run row17479Orientation.signs 1 0x2185)) = box17479_5_gram19_run0 := by decide +kernel

private theorem box17479_5_gram19_run : box17479_5_gram15_right.bind (run row17479Orientation.signs 1 0x2185) = box17479_5_gram19_run0 :=
  box17479_5_gram19_run0_eq

def box17479_5_gram19 : Tree 12 := .close 1 0x2185
private theorem box17479_5_gram19_checked : box17479_5_gram19.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram15_right = true :=
  Tree.checkToFrom_close_eq box17479_5_gram19_run (by decide +kernel)

def box17479_5_gram15 : Tree 12 := .split 1 0x6052 1 5 (152532716827270) box17479_5_gram16 box17479_5_gram19
private theorem box17479_5_gram15_checked : box17479_5_gram15.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram14_left = true :=
  Tree.checkToFrom_split_eq box17479_5_gram15_run box17479_5_gram15_left_eq box17479_5_gram15_right_eq box17479_5_gram16_checked box17479_5_gram19_checked

private def box17479_5_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17479_5_gram14_right.bind (run row17479Orientation.signs 4 0x5396635295305310))).map Grid.toRows)
private def box17479_5_gram20_run0 : Option (Grid 12) := box17479_5_gram20_run0Rows.map Grid.ofRows
private theorem box17479_5_gram20_run0_eq : (box17479_5_gram14_right.bind (run row17479Orientation.signs 4 0x5396635295305310)) = box17479_5_gram20_run0 := by decide +kernel

private theorem box17479_5_gram20_run : box17479_5_gram14_right.bind (run row17479Orientation.signs 4 0x5396635295305310) = box17479_5_gram20_run0 :=
  box17479_5_gram20_run0_eq

def box17479_5_gram20 : Tree 12 := .close 4 0x5396635295305310
private theorem box17479_5_gram20_checked : box17479_5_gram20.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram14_right = true :=
  Tree.checkToFrom_close_eq box17479_5_gram20_run (by decide +kernel)

def box17479_5_gram14 : Tree 12 := .split 8 0x2130321021303210213032102185b581 0 5 (160380393783412) box17479_5_gram15 box17479_5_gram20
private theorem box17479_5_gram14_checked : box17479_5_gram14.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram8_right = true :=
  Tree.checkToFrom_split_eq box17479_5_gram14_run box17479_5_gram14_left_eq box17479_5_gram14_right_eq box17479_5_gram15_checked box17479_5_gram20_checked

def box17479_5_gram8 : Tree 12 := .split 0 0x0 1 5 (114756288986714) box17479_5_gram9 box17479_5_gram14
private theorem box17479_5_gram8_checked : box17479_5_gram8.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box17479_5_gram8_run box17479_5_gram8_left_eq box17479_5_gram8_right_eq box17479_5_gram9_checked box17479_5_gram14_checked

def box17479_5_gram0 : Tree 12 := .split 0 0x0 0 5 (114756288986714) box17479_5_gram1 box17479_5_gram8
private theorem box17479_5_gram0_checked : box17479_5_gram0.checkToFrom row17479Orientation.signs (fun _ => false) box17479_5_start = true :=
  Tree.checkToFrom_split_eq box17479_5_gram0_run box17479_5_gram0_left_eq box17479_5_gram0_right_eq box17479_5_gram1_checked box17479_5_gram8_checked

def box17479_5 : CoherenceTree 12 := .box box17479_5_gram0

theorem box17479_5_checked : box17479_5.withAngles row17479Pattern row17479Orientation.signs row17479Cuts
    (fun _ _ => false) (205635062673177, 206004498580110) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row17479Pattern) (s := row17479Orientation.signs) (cuts := row17479Cuts)
    (finish := (fun _ _ => false)) (b := (205635062673177, 206004498580110)) (t := box17479_5_gram0)
    box17479_5_start_eq box17479_5_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
