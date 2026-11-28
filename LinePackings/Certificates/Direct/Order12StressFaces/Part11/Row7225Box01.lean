module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_1_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (204157319045446, 204526754952379)))).map Grid.toRows)
private def box7225_1_start : Option (Grid 12) := box7225_1_startRows.map Grid.ofRows
private theorem box7225_1_start_eq : (some (angleStart row7225Pattern row7225Cuts (204157319045446, 204526754952379))) = box7225_1_start := by decide +kernel

private def box7225_1_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_start.bind (run row7225Orientation.signs 12 0x3261213032105062326121303210b0837263326140312130))).map Grid.toRows)
private def box7225_1_gram0_run0 : Option (Grid 12) := box7225_1_gram0_run0Rows.map Grid.ofRows
private theorem box7225_1_gram0_run0_eq : (box7225_1_start.bind (run row7225Orientation.signs 12 0x3261213032105062326121303210b0837263326140312130)) = box7225_1_gram0_run0 := by decide +kernel

private theorem box7225_1_gram0_run : box7225_1_start.bind (run row7225Orientation.signs 12 0x3261213032105062326121303210b0837263326140312130) = box7225_1_gram0_run0 :=
  box7225_1_gram0_run0_eq

private def box7225_1_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram0_run0 0 0 3 5 (-109603744591010) false).map Grid.toRows)
private def box7225_1_gram0_left : Option (Grid 12) := box7225_1_gram0_leftRows.map Grid.ofRows
private theorem box7225_1_gram0_left_eq : splitChild? row7225Orientation.signs box7225_1_gram0_run0 0 0 3 5 (-109603744591010) false = box7225_1_gram0_left := by decide +kernel

private def box7225_1_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram0_run0 0 0 3 5 (-109603744591010) true).map Grid.toRows)
private def box7225_1_gram0_right : Option (Grid 12) := box7225_1_gram0_rightRows.map Grid.ofRows
private theorem box7225_1_gram0_right_eq : splitChild? row7225Orientation.signs box7225_1_gram0_run0 0 0 3 5 (-109603744591010) true = box7225_1_gram0_right := by decide +kernel

private def box7225_1_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram0_left.bind (run row7225Orientation.signs 15 0x618586738753615353616531518686738753536165315183536151835163))).map Grid.toRows)
private def box7225_1_gram1_run0 : Option (Grid 12) := box7225_1_gram1_run0Rows.map Grid.ofRows
private theorem box7225_1_gram1_run0_eq : (box7225_1_gram0_left.bind (run row7225Orientation.signs 15 0x618586738753615353616531518686738753536165315183536151835163)) = box7225_1_gram1_run0 := by decide +kernel

private theorem box7225_1_gram1_run : box7225_1_gram0_left.bind (run row7225Orientation.signs 15 0x618586738753615353616531518686738753536165315183536151835163) = box7225_1_gram1_run0 :=
  box7225_1_gram1_run0_eq

def box7225_1_gram1 : Tree 12 := .close 15 0x618586738753615353616531518686738753536165315183536151835163
private theorem box7225_1_gram1_checked : box7225_1_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram1_run (by decide +kernel)

private def box7225_1_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram0_right.bind (run row7225Orientation.signs 17 0x65828261726121303210b28682613261213032108265326121303210326121303210))).map Grid.toRows)
private def box7225_1_gram2_run0 : Option (Grid 12) := box7225_1_gram2_run0Rows.map Grid.ofRows
private theorem box7225_1_gram2_run0_eq : (box7225_1_gram0_right.bind (run row7225Orientation.signs 17 0x65828261726121303210b28682613261213032108265326121303210326121303210)) = box7225_1_gram2_run0 := by decide +kernel

private theorem box7225_1_gram2_run : box7225_1_gram0_right.bind (run row7225Orientation.signs 17 0x65828261726121303210b28682613261213032108265326121303210326121303210) = box7225_1_gram2_run0 :=
  box7225_1_gram2_run0_eq

private def box7225_1_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram2_run0 0 0 3 10 (-109439818883496) false).map Grid.toRows)
private def box7225_1_gram2_left : Option (Grid 12) := box7225_1_gram2_leftRows.map Grid.ofRows
private theorem box7225_1_gram2_left_eq : splitChild? row7225Orientation.signs box7225_1_gram2_run0 0 0 3 10 (-109439818883496) false = box7225_1_gram2_left := by decide +kernel

private def box7225_1_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram2_run0 0 0 3 10 (-109439818883496) true).map Grid.toRows)
private def box7225_1_gram2_right : Option (Grid 12) := box7225_1_gram2_rightRows.map Grid.ofRows
private theorem box7225_1_gram2_right_eq : splitChild? row7225Orientation.signs box7225_1_gram2_run0 0 0 3 10 (-109439818883496) true = box7225_1_gram2_right := by decide +kernel

private def box7225_1_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram2_left.bind (run row7225Orientation.signs 6 0x21a721a6a285a183a873a673))).map Grid.toRows)
private def box7225_1_gram3_run0 : Option (Grid 12) := box7225_1_gram3_run0Rows.map Grid.ofRows
private theorem box7225_1_gram3_run0_eq : (box7225_1_gram2_left.bind (run row7225Orientation.signs 6 0x21a721a6a285a183a873a673)) = box7225_1_gram3_run0 := by decide +kernel

private theorem box7225_1_gram3_run : box7225_1_gram2_left.bind (run row7225Orientation.signs 6 0x21a721a6a285a183a873a673) = box7225_1_gram3_run0 :=
  box7225_1_gram3_run0_eq

def box7225_1_gram3 : Tree 12 := .close 6 0x21a721a6a285a183a873a673
private theorem box7225_1_gram3_checked : box7225_1_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram3_run (by decide +kernel)

private theorem box7225_1_gram4_run : box7225_1_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_1_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_1_gram2_right

private def box7225_1_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram2_right 0 0 0 5 (92943505962986) false).map Grid.toRows)
private def box7225_1_gram4_left : Option (Grid 12) := box7225_1_gram4_leftRows.map Grid.ofRows
private theorem box7225_1_gram4_left_eq : splitChild? row7225Orientation.signs box7225_1_gram2_right 0 0 0 5 (92943505962986) false = box7225_1_gram4_left := by decide +kernel

private def box7225_1_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram2_right 0 0 0 5 (92943505962986) true).map Grid.toRows)
private def box7225_1_gram4_right : Option (Grid 12) := box7225_1_gram4_rightRows.map Grid.ofRows
private theorem box7225_1_gram4_right_eq : splitChild? row7225Orientation.signs box7225_1_gram2_right 0 0 0 5 (92943505962986) true = box7225_1_gram4_right := by decide +kernel

private def box7225_1_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram4_left.bind (run row7225Orientation.signs 26 0x86528261658050628652826165805062865282616580506286526580506265805062658050626580506265805062658050626580))).map Grid.toRows)
private def box7225_1_gram5_run0 : Option (Grid 12) := box7225_1_gram5_run0Rows.map Grid.ofRows
private theorem box7225_1_gram5_run0_eq : (box7225_1_gram4_left.bind (run row7225Orientation.signs 26 0x86528261658050628652826165805062865282616580506286526580506265805062658050626580506265805062658050626580)) = box7225_1_gram5_run0 := by decide +kernel

private theorem box7225_1_gram5_run : box7225_1_gram4_left.bind (run row7225Orientation.signs 26 0x86528261658050628652826165805062865282616580506286526580506265805062658050626580506265805062658050626580) = box7225_1_gram5_run0 :=
  box7225_1_gram5_run0_eq

def box7225_1_gram5 : Tree 12 := .close 26 0x86528261658050628652826165805062865282616580506286526580506265805062658050626580506265805062658050626580
private theorem box7225_1_gram5_checked : box7225_1_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram4_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram5_run (by decide +kernel)

private def box7225_1_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram4_right.bind (run row7225Orientation.signs 3 0x652151865120))).map Grid.toRows)
private def box7225_1_gram6_run0 : Option (Grid 12) := box7225_1_gram6_run0Rows.map Grid.ofRows
private theorem box7225_1_gram6_run0_eq : (box7225_1_gram4_right.bind (run row7225Orientation.signs 3 0x652151865120)) = box7225_1_gram6_run0 := by decide +kernel

private theorem box7225_1_gram6_run : box7225_1_gram4_right.bind (run row7225Orientation.signs 3 0x652151865120) = box7225_1_gram6_run0 :=
  box7225_1_gram6_run0_eq

private def box7225_1_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram6_run0 0 0 3 5 (-62142239410325) false).map Grid.toRows)
private def box7225_1_gram6_left : Option (Grid 12) := box7225_1_gram6_leftRows.map Grid.ofRows
private theorem box7225_1_gram6_left_eq : splitChild? row7225Orientation.signs box7225_1_gram6_run0 0 0 3 5 (-62142239410325) false = box7225_1_gram6_left := by decide +kernel

private def box7225_1_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram6_run0 0 0 3 5 (-62142239410325) true).map Grid.toRows)
private def box7225_1_gram6_right : Option (Grid 12) := box7225_1_gram6_rightRows.map Grid.ofRows
private theorem box7225_1_gram6_right_eq : splitChild? row7225Orientation.signs box7225_1_gram6_run0 0 0 3 5 (-62142239410325) true = box7225_1_gram6_right := by decide +kernel

private def box7225_1_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram6_left.bind (run row7225Orientation.signs 3 0x652151835163))).map Grid.toRows)
private def box7225_1_gram7_run0 : Option (Grid 12) := box7225_1_gram7_run0Rows.map Grid.ofRows
private theorem box7225_1_gram7_run0_eq : (box7225_1_gram6_left.bind (run row7225Orientation.signs 3 0x652151835163)) = box7225_1_gram7_run0 := by decide +kernel

private theorem box7225_1_gram7_run : box7225_1_gram6_left.bind (run row7225Orientation.signs 3 0x652151835163) = box7225_1_gram7_run0 :=
  box7225_1_gram7_run0_eq

private def box7225_1_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram7_run0 0 0 3 10 (-62060276556568) false).map Grid.toRows)
private def box7225_1_gram7_left : Option (Grid 12) := box7225_1_gram7_leftRows.map Grid.ofRows
private theorem box7225_1_gram7_left_eq : splitChild? row7225Orientation.signs box7225_1_gram7_run0 0 0 3 10 (-62060276556568) false = box7225_1_gram7_left := by decide +kernel

private def box7225_1_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram7_run0 0 0 3 10 (-62060276556568) true).map Grid.toRows)
private def box7225_1_gram7_right : Option (Grid 12) := box7225_1_gram7_rightRows.map Grid.ofRows
private theorem box7225_1_gram7_right_eq : splitChild? row7225Orientation.signs box7225_1_gram7_run0 0 0 3 10 (-62060276556568) true = box7225_1_gram7_right := by decide +kernel

private def box7225_1_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram7_left.bind (run row7225Orientation.signs 4 0xa685a873a673a853))).map Grid.toRows)
private def box7225_1_gram8_run0 : Option (Grid 12) := box7225_1_gram8_run0Rows.map Grid.ofRows
private theorem box7225_1_gram8_run0_eq : (box7225_1_gram7_left.bind (run row7225Orientation.signs 4 0xa685a873a673a853)) = box7225_1_gram8_run0 := by decide +kernel

private theorem box7225_1_gram8_run : box7225_1_gram7_left.bind (run row7225Orientation.signs 4 0xa685a873a673a853) = box7225_1_gram8_run0 :=
  box7225_1_gram8_run0_eq

def box7225_1_gram8 : Tree 12 := .close 4 0xa685a873a673a853
private theorem box7225_1_gram8_checked : box7225_1_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram7_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram8_run (by decide +kernel)

private def box7225_1_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram7_right.bind (run row7225Orientation.signs 2 0xa673a073))).map Grid.toRows)
private def box7225_1_gram9_run0 : Option (Grid 12) := box7225_1_gram9_run0Rows.map Grid.ofRows
private theorem box7225_1_gram9_run0_eq : (box7225_1_gram7_right.bind (run row7225Orientation.signs 2 0xa673a073)) = box7225_1_gram9_run0 := by decide +kernel

private theorem box7225_1_gram9_run : box7225_1_gram7_right.bind (run row7225Orientation.signs 2 0xa673a073) = box7225_1_gram9_run0 :=
  box7225_1_gram9_run0_eq

private def box7225_1_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram9_run0 0 0 0 5 (132074891829659) false).map Grid.toRows)
private def box7225_1_gram9_left : Option (Grid 12) := box7225_1_gram9_leftRows.map Grid.ofRows
private theorem box7225_1_gram9_left_eq : splitChild? row7225Orientation.signs box7225_1_gram9_run0 0 0 0 5 (132074891829659) false = box7225_1_gram9_left := by decide +kernel

private def box7225_1_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram9_run0 0 0 0 5 (132074891829659) true).map Grid.toRows)
private def box7225_1_gram9_right : Option (Grid 12) := box7225_1_gram9_rightRows.map Grid.ofRows
private theorem box7225_1_gram9_right_eq : splitChild? row7225Orientation.signs box7225_1_gram9_run0 0 0 0 5 (132074891829659) true = box7225_1_gram9_right := by decide +kernel

private theorem box7225_1_gram10_run : box7225_1_gram9_left.bind (run row7225Orientation.signs 0 0x0) = box7225_1_gram9_left :=
  run_from_zero row7225Orientation.signs 0 box7225_1_gram9_left

private def box7225_1_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram9_left 0 0 3 5 (-85872992000668) false).map Grid.toRows)
private def box7225_1_gram10_left : Option (Grid 12) := box7225_1_gram10_leftRows.map Grid.ofRows
private theorem box7225_1_gram10_left_eq : splitChild? row7225Orientation.signs box7225_1_gram9_left 0 0 3 5 (-85872992000668) false = box7225_1_gram10_left := by decide +kernel

private def box7225_1_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram9_left 0 0 3 5 (-85872992000668) true).map Grid.toRows)
private def box7225_1_gram10_right : Option (Grid 12) := box7225_1_gram10_rightRows.map Grid.ofRows
private theorem box7225_1_gram10_right_eq : splitChild? row7225Orientation.signs box7225_1_gram9_left 0 0 3 5 (-85872992000668) true = box7225_1_gram10_right := by decide +kernel

private def box7225_1_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram10_left.bind (run row7225Orientation.signs 32 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a15454a1ba7172516431403165214321217042103210a6b7b5a7a165a15454a1ba717251403176216521432121704210b165a165a154a6b7b5a754a1ba71b371725140317621652143212170431042103210b165725142514031652121704310b18781536153b57172514051b586a1547583a1837183518386735163a85387536453))).map Grid.toRows)
private def box7225_1_gram11_run0 : Option (Grid 12) := box7225_1_gram11_run0Rows.map Grid.ofRows
private theorem box7225_1_gram11_run0_eq : (box7225_1_gram10_left.bind (run row7225Orientation.signs 32 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a15454a1ba7172516431403165214321217042103210a6b7b5a7a165a15454a1ba717251403176216521432121704210b165a165a154a6b7b5a754a1ba71b371725140317621652143212170431042103210b165725142514031652121704310b18781536153b57172514051b586a1547583a1837183518386735163a85387536453)) = box7225_1_gram11_run0 := by decide +kernel

private def box7225_1_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram11_run0.bind (run row7225Orientation.signs 32 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a15454a1ba7172516431403165214321217042103210a6b7b5a7a165a15454a1ba717251403176216521432121704210b165a165a154a6b7b5a754a1ba71b3717251))).map Grid.toRows)
private def box7225_1_gram11_run32 : Option (Grid 12) := box7225_1_gram11_run32Rows.map Grid.ofRows
private theorem box7225_1_gram11_run32_eq : (box7225_1_gram11_run0.bind (run row7225Orientation.signs 32 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a15454a1ba7172516431403165214321217042103210a6b7b5a7a165a15454a1ba717251403176216521432121704210b165a165a154a6b7b5a754a1ba71b3717251)) = box7225_1_gram11_run32 := by decide +kernel

private def box7225_1_gram11_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram11_run32.bind (run row7225Orientation.signs 27 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a154))).map Grid.toRows)
private def box7225_1_gram11_run64 : Option (Grid 12) := box7225_1_gram11_run64Rows.map Grid.ofRows
private theorem box7225_1_gram11_run64_eq : (box7225_1_gram11_run32.bind (run row7225Orientation.signs 27 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a154)) = box7225_1_gram11_run64 := by decide +kernel

private theorem box7225_1_gram11_run : box7225_1_gram10_left.bind (run row7225Orientation.signs 91 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a15454a1ba7172516431403165214321217042103210a6b7b5a7a165a15454a1ba717251403176216521432121704210b165a165a154a6b7b5a754a1ba71b371725140317621652143212170431042103210b165725142514031652121704310b18781536153b57172514051b586a1547583a1837183518386735163a85387536453) = box7225_1_gram11_run64 :=
  run_from_eq row7225Orientation.signs 32 59 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a15454a1ba7172516431403165214321217042103210a6b7b5a7a165a15454a1ba717251403176216521432121704210b165a165a154a6b7b5a754a1ba71b371725140317621652143212170431042103210b165725142514031652121704310b18781536153b57172514051b586a1547583a1837183518386735163a85387536453 box7225_1_gram11_run0_eq (run_from_eq row7225Orientation.signs 32 27 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a15454a1ba7172516431403165214321217042103210a6b7b5a7a165a15454a1ba717251403176216521432121704210b165a165a154a6b7b5a754a1ba71b3717251 box7225_1_gram11_run32_eq (box7225_1_gram11_run64_eq))

def box7225_1_gram11 : Tree 12 := .close 91 0xa15454a3435154b6b465a16554a3b453b57164514351a6b7b5a7b365b165b1a454a354a1ba714321217042103210b5a7b165a165a15454a1ba7172516431403165214321217042103210a6b7b5a7a165a15454a1ba717251403176216521432121704210b165a165a154a6b7b5a754a1ba71b371725140317621652143212170431042103210b165725142514031652121704310b18781536153b57172514051b586a1547583a1837183518386735163a85387536453
private theorem box7225_1_gram11_checked : box7225_1_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram11_run (by decide +kernel)

private def box7225_1_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram10_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853))).map Grid.toRows)
private def box7225_1_gram12_run0 : Option (Grid 12) := box7225_1_gram12_run0Rows.map Grid.ofRows
private theorem box7225_1_gram12_run0_eq : (box7225_1_gram10_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853)) = box7225_1_gram12_run0 := by decide +kernel

private theorem box7225_1_gram12_run : box7225_1_gram10_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853) = box7225_1_gram12_run0 :=
  box7225_1_gram12_run0_eq

private def box7225_1_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram12_run0 0 0 3 10 (-38370505393104) false).map Grid.toRows)
private def box7225_1_gram12_left : Option (Grid 12) := box7225_1_gram12_leftRows.map Grid.ofRows
private theorem box7225_1_gram12_left_eq : splitChild? row7225Orientation.signs box7225_1_gram12_run0 0 0 3 10 (-38370505393104) false = box7225_1_gram12_left := by decide +kernel

private def box7225_1_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram12_run0 0 0 3 10 (-38370505393104) true).map Grid.toRows)
private def box7225_1_gram12_right : Option (Grid 12) := box7225_1_gram12_rightRows.map Grid.ofRows
private theorem box7225_1_gram12_right_eq : splitChild? row7225Orientation.signs box7225_1_gram12_run0 0 0 3 10 (-38370505393104) true = box7225_1_gram12_right := by decide +kernel

private def box7225_1_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram12_left.bind (run row7225Orientation.signs 9 0x63a7a68586a376a3a873a673a853a653a631))).map Grid.toRows)
private def box7225_1_gram13_run0 : Option (Grid 12) := box7225_1_gram13_run0Rows.map Grid.ofRows
private theorem box7225_1_gram13_run0_eq : (box7225_1_gram12_left.bind (run row7225Orientation.signs 9 0x63a7a68586a376a3a873a673a853a653a631)) = box7225_1_gram13_run0 := by decide +kernel

private theorem box7225_1_gram13_run : box7225_1_gram12_left.bind (run row7225Orientation.signs 9 0x63a7a68586a376a3a873a673a853a653a631) = box7225_1_gram13_run0 :=
  box7225_1_gram13_run0_eq

def box7225_1_gram13 : Tree 12 := .close 9 0x63a7a68586a376a3a873a673a853a653a631
private theorem box7225_1_gram13_checked : box7225_1_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram12_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram13_run (by decide +kernel)

private def box7225_1_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram12_right.bind (run row7225Orientation.signs 1 0x75a3))).map Grid.toRows)
private def box7225_1_gram14_run0 : Option (Grid 12) := box7225_1_gram14_run0Rows.map Grid.ofRows
private theorem box7225_1_gram14_run0_eq : (box7225_1_gram12_right.bind (run row7225Orientation.signs 1 0x75a3)) = box7225_1_gram14_run0 := by decide +kernel

private theorem box7225_1_gram14_run : box7225_1_gram12_right.bind (run row7225Orientation.signs 1 0x75a3) = box7225_1_gram14_run0 :=
  box7225_1_gram14_run0_eq

private def box7225_1_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram14_run0 0 0 0 5 (112509198896322) false).map Grid.toRows)
private def box7225_1_gram14_left : Option (Grid 12) := box7225_1_gram14_leftRows.map Grid.ofRows
private theorem box7225_1_gram14_left_eq : splitChild? row7225Orientation.signs box7225_1_gram14_run0 0 0 0 5 (112509198896322) false = box7225_1_gram14_left := by decide +kernel

private def box7225_1_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram14_run0 0 0 0 5 (112509198896322) true).map Grid.toRows)
private def box7225_1_gram14_right : Option (Grid 12) := box7225_1_gram14_rightRows.map Grid.ofRows
private theorem box7225_1_gram14_right_eq : splitChild? row7225Orientation.signs box7225_1_gram14_run0 0 0 0 5 (112509198896322) true = box7225_1_gram14_right := by decide +kernel

private def box7225_1_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram14_left.bind (run row7225Orientation.signs 3 0x315051305170))).map Grid.toRows)
private def box7225_1_gram15_run0 : Option (Grid 12) := box7225_1_gram15_run0Rows.map Grid.ofRows
private theorem box7225_1_gram15_run0_eq : (box7225_1_gram14_left.bind (run row7225Orientation.signs 3 0x315051305170)) = box7225_1_gram15_run0 := by decide +kernel

private theorem box7225_1_gram15_run : box7225_1_gram14_left.bind (run row7225Orientation.signs 3 0x315051305170) = box7225_1_gram15_run0 :=
  box7225_1_gram15_run0_eq

def box7225_1_gram15 : Tree 12 := .close 3 0x315051305170
private theorem box7225_1_gram15_checked : box7225_1_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram14_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram15_run (by decide +kernel)

private def box7225_1_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram14_right.bind (run row7225Orientation.signs 18 0xb06272516521b87021703210b286826172617251217072515170a2508730a06370636052))).map Grid.toRows)
private def box7225_1_gram16_run0 : Option (Grid 12) := box7225_1_gram16_run0Rows.map Grid.ofRows
private theorem box7225_1_gram16_run0_eq : (box7225_1_gram14_right.bind (run row7225Orientation.signs 18 0xb06272516521b87021703210b286826172617251217072515170a2508730a06370636052)) = box7225_1_gram16_run0 := by decide +kernel

private theorem box7225_1_gram16_run : box7225_1_gram14_right.bind (run row7225Orientation.signs 18 0xb06272516521b87021703210b286826172617251217072515170a2508730a06370636052) = box7225_1_gram16_run0 :=
  box7225_1_gram16_run0_eq

private def box7225_1_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram16_run0 0 0 3 5 (-74007615705497) false).map Grid.toRows)
private def box7225_1_gram16_left : Option (Grid 12) := box7225_1_gram16_leftRows.map Grid.ofRows
private theorem box7225_1_gram16_left_eq : splitChild? row7225Orientation.signs box7225_1_gram16_run0 0 0 3 5 (-74007615705497) false = box7225_1_gram16_left := by decide +kernel

private def box7225_1_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram16_run0 0 0 3 5 (-74007615705497) true).map Grid.toRows)
private def box7225_1_gram16_right : Option (Grid 12) := box7225_1_gram16_rightRows.map Grid.ofRows
private theorem box7225_1_gram16_right_eq : splitChild? row7225Orientation.signs box7225_1_gram16_run0 0 0 3 5 (-74007615705497) true = box7225_1_gram16_right := by decide +kernel

private def box7225_1_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram16_left.bind (run row7225Orientation.signs 32 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a360835163a063a6538653ba7140514031652174212170613043104210a6b7ba86b365b16560835163865376537251425140316521b870b570217061304310b5a7ba86b0868065a183718360837563a65386536153b062b152725140516521b8702170b586b286b08687a375a382a37183518360835163a85387538653a2536153))).map Grid.toRows)
private def box7225_1_gram17_run0 : Option (Grid 12) := box7225_1_gram17_run0Rows.map Grid.ofRows
private theorem box7225_1_gram17_run0_eq : (box7225_1_gram16_left.bind (run row7225Orientation.signs 32 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a360835163a063a6538653ba7140514031652174212170613043104210a6b7ba86b365b16560835163865376537251425140316521b870b570217061304310b5a7ba86b0868065a183718360837563a65386536153b062b152725140516521b8702170b586b286b08687a375a382a37183518360835163a85387538653a2536153)) = box7225_1_gram17_run0 := by decide +kernel

private def box7225_1_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram17_run0.bind (run row7225Orientation.signs 32 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a360835163a063a6538653ba7140514031652174212170613043104210a6b7ba86b365b16560835163865376537251425140316521b870b570217061304310b5a7))).map Grid.toRows)
private def box7225_1_gram17_run32 : Option (Grid 12) := box7225_1_gram17_run32Rows.map Grid.ofRows
private theorem box7225_1_gram17_run32_eq : (box7225_1_gram17_run0.bind (run row7225Orientation.signs 32 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a360835163a063a6538653ba7140514031652174212170613043104210a6b7ba86b365b16560835163865376537251425140316521b870b570217061304310b5a7)) = box7225_1_gram17_run32 := by decide +kernel

private def box7225_1_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram17_run32.bind (run row7225Orientation.signs 22 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a3))).map Grid.toRows)
private def box7225_1_gram17_run64 : Option (Grid 12) := box7225_1_gram17_run64Rows.map Grid.ofRows
private theorem box7225_1_gram17_run64_eq : (box7225_1_gram17_run32.bind (run row7225Orientation.signs 22 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a3)) = box7225_1_gram17_run64 := by decide +kernel

private theorem box7225_1_gram17_run : box7225_1_gram16_left.bind (run row7225Orientation.signs 86 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a360835163a063a6538653ba7140514031652174212170613043104210a6b7ba86b365b16560835163865376537251425140316521b870b570217061304310b5a7ba86b0868065a183718360837563a65386536153b062b152725140516521b8702170b586b286b08687a375a382a37183518360835163a85387538653a2536153) = box7225_1_gram17_run64 :=
  run_from_eq row7225Orientation.signs 32 54 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a360835163a063a6538653ba7140514031652174212170613043104210a6b7ba86b365b16560835163865376537251425140316521b870b570217061304310b5a7ba86b0868065a183718360837563a65386536153b062b152725140516521b8702170b586b286b08687a375a382a37183518360835163a85387538653a2536153 box7225_1_gram17_run0_eq (run_from_eq row7225Orientation.signs 32 22 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a360835163a063a6538653ba7140514031652174212170613043104210a6b7ba86b365b16560835163865376537251425140316521b870b570217061304310b5a7 box7225_1_gram17_run32_eq (box7225_1_gram17_run64_eq))

def box7225_1_gram17 : Tree 12 := .close 86 0x51a4516354b1b5716130b165b1a4a154b5a3608375635163ba71b571652154a06130b4a7b365b16586a3b5a360835163a063a6538653ba7140514031652174212170613043104210a6b7ba86b365b16560835163865376537251425140316521b870b570217061304310b5a7ba86b0868065a183718360837563a65386536153b062b152725140516521b8702170b586b286b08687a375a382a37183518360835163a85387538653a2536153
private theorem box7225_1_gram17_checked : box7225_1_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram16_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram17_run (by decide +kernel)

private def box7225_1_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram16_right.bind (run row7225Orientation.signs 32 0xb154b4a354a3432154a042a0217043103210b5a7b4a7ba76a285b365b5a3a063ba53a6537653a2536032b571725142514031652174212170431042103210a6b73285b3658265b16582a37653a2537261725142514051403165215170217043103210b5a7ba86718375638753a65386536153b172b1527261725140516521517021707250b8a7b586a28587a375a35183a853))).map Grid.toRows)
private def box7225_1_gram18_run0 : Option (Grid 12) := box7225_1_gram18_run0Rows.map Grid.ofRows
private theorem box7225_1_gram18_run0_eq : (box7225_1_gram16_right.bind (run row7225Orientation.signs 32 0xb154b4a354a3432154a042a0217043103210b5a7b4a7ba76a285b365b5a3a063ba53a6537653a2536032b571725142514031652174212170431042103210a6b73285b3658265b16582a37653a2537261725142514051403165215170217043103210b5a7ba86718375638753a65386536153b172b1527261725140516521517021707250b8a7b586a28587a375a35183a853)) = box7225_1_gram18_run0 := by decide +kernel

private def box7225_1_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram18_run0.bind (run row7225Orientation.signs 32 0xb154b4a354a3432154a042a0217043103210b5a7b4a7ba76a285b365b5a3a063ba53a6537653a2536032b571725142514031652174212170431042103210a6b73285b3658265b16582a37653a25372617251))).map Grid.toRows)
private def box7225_1_gram18_run32 : Option (Grid 12) := box7225_1_gram18_run32Rows.map Grid.ofRows
private theorem box7225_1_gram18_run32_eq : (box7225_1_gram18_run0.bind (run row7225Orientation.signs 32 0xb154b4a354a3432154a042a0217043103210b5a7b4a7ba76a285b365b5a3a063ba53a6537653a2536032b571725142514031652174212170431042103210a6b73285b3658265b16582a37653a25372617251)) = box7225_1_gram18_run32 := by decide +kernel

private def box7225_1_gram18_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram18_run32.bind (run row7225Orientation.signs 9 0xb154b4a354a3432154a042a0217043103210))).map Grid.toRows)
private def box7225_1_gram18_run64 : Option (Grid 12) := box7225_1_gram18_run64Rows.map Grid.ofRows
private theorem box7225_1_gram18_run64_eq : (box7225_1_gram18_run32.bind (run row7225Orientation.signs 9 0xb154b4a354a3432154a042a0217043103210)) = box7225_1_gram18_run64 := by decide +kernel

private theorem box7225_1_gram18_run : box7225_1_gram16_right.bind (run row7225Orientation.signs 73 0xb154b4a354a3432154a042a0217043103210b5a7b4a7ba76a285b365b5a3a063ba53a6537653a2536032b571725142514031652174212170431042103210a6b73285b3658265b16582a37653a2537261725142514051403165215170217043103210b5a7ba86718375638753a65386536153b172b1527261725140516521517021707250b8a7b586a28587a375a35183a853) = box7225_1_gram18_run64 :=
  run_from_eq row7225Orientation.signs 32 41 0xb154b4a354a3432154a042a0217043103210b5a7b4a7ba76a285b365b5a3a063ba53a6537653a2536032b571725142514031652174212170431042103210a6b73285b3658265b16582a37653a2537261725142514051403165215170217043103210b5a7ba86718375638753a65386536153b172b1527261725140516521517021707250b8a7b586a28587a375a35183a853 box7225_1_gram18_run0_eq (run_from_eq row7225Orientation.signs 32 9 0xb154b4a354a3432154a042a0217043103210b5a7b4a7ba76a285b365b5a3a063ba53a6537653a2536032b571725142514031652174212170431042103210a6b73285b3658265b16582a37653a25372617251 box7225_1_gram18_run32_eq (box7225_1_gram18_run64_eq))

def box7225_1_gram18 : Tree 12 := .close 73 0xb154b4a354a3432154a042a0217043103210b5a7b4a7ba76a285b365b5a3a063ba53a6537653a2536032b571725142514031652174212170431042103210a6b73285b3658265b16582a37653a2537261725142514051403165215170217043103210b5a7ba86718375638753a65386536153b172b1527261725140516521517021707250b8a7b586a28587a375a35183a853
private theorem box7225_1_gram18_checked : box7225_1_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram16_right = true :=
  Tree.checkToFrom_close_eq box7225_1_gram18_run (by decide +kernel)

def box7225_1_gram16 : Tree 12 := .split 18 0xb06272516521b87021703210b286826172617251217072515170a2508730a06370636052 3 5 (-74007615705497) box7225_1_gram17 box7225_1_gram18
private theorem box7225_1_gram16_checked : box7225_1_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram14_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram16_run box7225_1_gram16_left_eq box7225_1_gram16_right_eq box7225_1_gram17_checked box7225_1_gram18_checked

def box7225_1_gram14 : Tree 12 := .split 1 0x75a3 0 5 (112509198896322) box7225_1_gram15 box7225_1_gram16
private theorem box7225_1_gram14_checked : box7225_1_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram14_run box7225_1_gram14_left_eq box7225_1_gram14_right_eq box7225_1_gram15_checked box7225_1_gram16_checked

def box7225_1_gram12 : Tree 12 := .split 4 0x6521a1835183a853 3 10 (-38370505393104) box7225_1_gram13 box7225_1_gram14
private theorem box7225_1_gram12_checked : box7225_1_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram10_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram12_run box7225_1_gram12_left_eq box7225_1_gram12_right_eq box7225_1_gram13_checked box7225_1_gram14_checked

def box7225_1_gram10 : Tree 12 := .split 0 0x0 3 5 (-85872992000668) box7225_1_gram11 box7225_1_gram12
private theorem box7225_1_gram10_checked : box7225_1_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram9_left = true :=
  Tree.checkToFrom_split_eq box7225_1_gram10_run box7225_1_gram10_left_eq box7225_1_gram10_right_eq box7225_1_gram11_checked box7225_1_gram12_checked

private def box7225_1_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram9_right.bind (run row7225Orientation.signs 32 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165a165a065a154a0635063a65361536053b17254a17651a25172514251405140316521b8702130532043103210a6b7b5a7ba86b586b286b086a165a1545163a853a653a2536153b152a67153617261405140316521b870437021708260326051608730763075307130613076108063706350636053b06260527251752165215120))).map Grid.toRows)
private def box7225_1_gram19_run0 : Option (Grid 12) := box7225_1_gram19_run0Rows.map Grid.ofRows
private theorem box7225_1_gram19_run0_eq : (box7225_1_gram9_right.bind (run row7225Orientation.signs 32 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165a165a065a154a0635063a65361536053b17254a17651a25172514251405140316521b8702130532043103210a6b7b5a7ba86b586b286b086a165a1545163a853a653a2536153b152a67153617261405140316521b870437021708260326051608730763075307130613076108063706350636053b06260527251752165215120)) = box7225_1_gram19_run0 := by decide +kernel

private def box7225_1_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram19_run0.bind (run row7225Orientation.signs 32 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165a165a065a154a0635063a65361536053b17254a17651a25172514251405140316521b8702130532043103210a6b7b5a7ba86b586b286b086a165a1545163a853))).map Grid.toRows)
private def box7225_1_gram19_run32 : Option (Grid 12) := box7225_1_gram19_run32Rows.map Grid.ofRows
private theorem box7225_1_gram19_run32_eq : (box7225_1_gram19_run0.bind (run row7225Orientation.signs 32 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165a165a065a154a0635063a65361536053b17254a17651a25172514251405140316521b8702130532043103210a6b7b5a7ba86b586b286b086a165a1545163a853)) = box7225_1_gram19_run32 := by decide +kernel

private def box7225_1_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram19_run32.bind (run row7225Orientation.signs 23 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165))).map Grid.toRows)
private def box7225_1_gram19_run64 : Option (Grid 12) := box7225_1_gram19_run64Rows.map Grid.ofRows
private theorem box7225_1_gram19_run64_eq : (box7225_1_gram19_run32.bind (run row7225Orientation.signs 23 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165)) = box7225_1_gram19_run64 := by decide +kernel

private theorem box7225_1_gram19_run : box7225_1_gram9_right.bind (run row7225Orientation.signs 87 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165a165a065a154a0635063a65361536053b17254a17651a25172514251405140316521b8702130532043103210a6b7b5a7ba86b586b286b086a165a1545163a853a653a2536153b152a67153617261405140316521b870437021708260326051608730763075307130613076108063706350636053b06260527251752165215120) = box7225_1_gram19_run64 :=
  run_from_eq row7225Orientation.signs 32 55 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165a165a065a154a0635063a65361536053b17254a17651a25172514251405140316521b8702130532043103210a6b7b5a7ba86b586b286b086a165a1545163a853a653a2536153b152a67153617261405140316521b870437021708260326051608730763075307130613076108063706350636053b06260527251752165215120 box7225_1_gram19_run0_eq (run_from_eq row7225Orientation.signs 32 23 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165a165a065a154a0635063a65361536053b17254a17651a25172514251405140316521b8702130532043103210a6b7b5a7ba86b586b286b086a165a1545163a853 box7225_1_gram19_run32_eq (box7225_1_gram19_run64_eq))

def box7225_1_gram19 : Tree 12 := .close 87 0xb05454a3b453b54354b154a1b5717561a36143514031432154a042a0b4503210a6b7b5a7ba86b586b086b365b165a165a065a154a0635063a65361536053b17254a17651a25172514251405140316521b8702130532043103210a6b7b5a7ba86b586b286b086a165a1545163a853a653a2536153b152a67153617261405140316521b870437021708260326051608730763075307130613076108063706350636053b06260527251752165215120
private theorem box7225_1_gram19_checked : box7225_1_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram9_right = true :=
  Tree.checkToFrom_close_eq box7225_1_gram19_run (by decide +kernel)

def box7225_1_gram9 : Tree 12 := .split 2 0xa673a073 0 5 (132074891829659) box7225_1_gram10 box7225_1_gram19
private theorem box7225_1_gram9_checked : box7225_1_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram7_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram9_run box7225_1_gram9_left_eq box7225_1_gram9_right_eq box7225_1_gram10_checked box7225_1_gram19_checked

def box7225_1_gram7 : Tree 12 := .split 3 0x652151835163 3 10 (-62060276556568) box7225_1_gram8 box7225_1_gram9
private theorem box7225_1_gram7_checked : box7225_1_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram6_left = true :=
  Tree.checkToFrom_split_eq box7225_1_gram7_run box7225_1_gram7_left_eq box7225_1_gram7_right_eq box7225_1_gram8_checked box7225_1_gram9_checked

private theorem box7225_1_gram20_run : box7225_1_gram6_right.bind (run row7225Orientation.signs 0 0x0) = box7225_1_gram6_right :=
  run_from_zero row7225Orientation.signs 0 box7225_1_gram6_right

private def box7225_1_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram6_right 0 0 3 10 (-62060276556568) false).map Grid.toRows)
private def box7225_1_gram20_left : Option (Grid 12) := box7225_1_gram20_leftRows.map Grid.ofRows
private theorem box7225_1_gram20_left_eq : splitChild? row7225Orientation.signs box7225_1_gram6_right 0 0 3 10 (-62060276556568) false = box7225_1_gram20_left := by decide +kernel

private def box7225_1_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram6_right 0 0 3 10 (-62060276556568) true).map Grid.toRows)
private def box7225_1_gram20_right : Option (Grid 12) := box7225_1_gram20_rightRows.map Grid.ofRows
private theorem box7225_1_gram20_right_eq : splitChild? row7225Orientation.signs box7225_1_gram6_right 0 0 3 10 (-62060276556568) true = box7225_1_gram20_right := by decide +kernel

private def box7225_1_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram20_left.bind (run row7225Orientation.signs 10 0x605260326571517032a6a685a28575a3a873a673))).map Grid.toRows)
private def box7225_1_gram21_run0 : Option (Grid 12) := box7225_1_gram21_run0Rows.map Grid.ofRows
private theorem box7225_1_gram21_run0_eq : (box7225_1_gram20_left.bind (run row7225Orientation.signs 10 0x605260326571517032a6a685a28575a3a873a673)) = box7225_1_gram21_run0 := by decide +kernel

private theorem box7225_1_gram21_run : box7225_1_gram20_left.bind (run row7225Orientation.signs 10 0x605260326571517032a6a685a28575a3a873a673) = box7225_1_gram21_run0 :=
  box7225_1_gram21_run0_eq

def box7225_1_gram21 : Tree 12 := .close 10 0x605260326571517032a6a685a28575a3a873a673
private theorem box7225_1_gram21_checked : box7225_1_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram21_run (by decide +kernel)

private def box7225_1_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram20_right.bind (run row7225Orientation.signs 2 0xa673a853))).map Grid.toRows)
private def box7225_1_gram22_run0 : Option (Grid 12) := box7225_1_gram22_run0Rows.map Grid.ofRows
private theorem box7225_1_gram22_run0_eq : (box7225_1_gram20_right.bind (run row7225Orientation.signs 2 0xa673a853)) = box7225_1_gram22_run0 := by decide +kernel

private theorem box7225_1_gram22_run : box7225_1_gram20_right.bind (run row7225Orientation.signs 2 0xa673a853) = box7225_1_gram22_run0 :=
  box7225_1_gram22_run0_eq

private def box7225_1_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram22_run0 0 0 0 5 (132074891829659) false).map Grid.toRows)
private def box7225_1_gram22_left : Option (Grid 12) := box7225_1_gram22_leftRows.map Grid.ofRows
private theorem box7225_1_gram22_left_eq : splitChild? row7225Orientation.signs box7225_1_gram22_run0 0 0 0 5 (132074891829659) false = box7225_1_gram22_left := by decide +kernel

private def box7225_1_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram22_run0 0 0 0 5 (132074891829659) true).map Grid.toRows)
private def box7225_1_gram22_right : Option (Grid 12) := box7225_1_gram22_rightRows.map Grid.ofRows
private theorem box7225_1_gram22_right_eq : splitChild? row7225Orientation.signs box7225_1_gram22_run0 0 0 0 5 (132074891829659) true = box7225_1_gram22_right := by decide +kernel

private theorem box7225_1_gram23_run : box7225_1_gram22_left.bind (run row7225Orientation.signs 0 0x0) = box7225_1_gram22_left :=
  run_from_zero row7225Orientation.signs 0 box7225_1_gram22_left

private def box7225_1_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram22_left 0 0 3 5 (-38411486819983) false).map Grid.toRows)
private def box7225_1_gram23_left : Option (Grid 12) := box7225_1_gram23_leftRows.map Grid.ofRows
private theorem box7225_1_gram23_left_eq : splitChild? row7225Orientation.signs box7225_1_gram22_left 0 0 3 5 (-38411486819983) false = box7225_1_gram23_left := by decide +kernel

private def box7225_1_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_1_gram22_left 0 0 3 5 (-38411486819983) true).map Grid.toRows)
private def box7225_1_gram23_right : Option (Grid 12) := box7225_1_gram23_rightRows.map Grid.ofRows
private theorem box7225_1_gram23_right_eq : splitChild? row7225Orientation.signs box7225_1_gram22_left 0 0 3 5 (-38411486819983) true = box7225_1_gram23_right := by decide +kernel

private def box7225_1_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram23_left.bind (run row7225Orientation.signs 15 0x20535032532132502130321021535132325150315130517075a351835163))).map Grid.toRows)
private def box7225_1_gram24_run0 : Option (Grid 12) := box7225_1_gram24_run0Rows.map Grid.ofRows
private theorem box7225_1_gram24_run0_eq : (box7225_1_gram23_left.bind (run row7225Orientation.signs 15 0x20535032532132502130321021535132325150315130517075a351835163)) = box7225_1_gram24_run0 := by decide +kernel

private theorem box7225_1_gram24_run : box7225_1_gram23_left.bind (run row7225Orientation.signs 15 0x20535032532132502130321021535132325150315130517075a351835163) = box7225_1_gram24_run0 :=
  box7225_1_gram24_run0_eq

def box7225_1_gram24 : Tree 12 := .close 15 0x20535032532132502130321021535132325150315130517075a351835163
private theorem box7225_1_gram24_checked : box7225_1_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_1_gram24_run (by decide +kernel)

private def box7225_1_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram23_right.bind (run row7225Orientation.signs 6 0x326032505063605350626530))).map Grid.toRows)
private def box7225_1_gram25_run0 : Option (Grid 12) := box7225_1_gram25_run0Rows.map Grid.ofRows
private theorem box7225_1_gram25_run0_eq : (box7225_1_gram23_right.bind (run row7225Orientation.signs 6 0x326032505063605350626530)) = box7225_1_gram25_run0 := by decide +kernel

private theorem box7225_1_gram25_run : box7225_1_gram23_right.bind (run row7225Orientation.signs 6 0x326032505063605350626530) = box7225_1_gram25_run0 :=
  box7225_1_gram25_run0_eq

def box7225_1_gram25 : Tree 12 := .close 6 0x326032505063605350626530
private theorem box7225_1_gram25_checked : box7225_1_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram23_right = true :=
  Tree.checkToFrom_close_eq box7225_1_gram25_run (by decide +kernel)

def box7225_1_gram23 : Tree 12 := .split 0 0x0 3 5 (-38411486819983) box7225_1_gram24 box7225_1_gram25
private theorem box7225_1_gram23_checked : box7225_1_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram22_left = true :=
  Tree.checkToFrom_split_eq box7225_1_gram23_run box7225_1_gram23_left_eq box7225_1_gram23_right_eq box7225_1_gram24_checked box7225_1_gram25_checked

private def box7225_1_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram22_right.bind (run row7225Orientation.signs 32 0x60526032326032a665a3a653a2535362603265213260516061303210a6b7ba86a865a36550626032652121303210a6b7ba86a865a65332616521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120))).map Grid.toRows)
private def box7225_1_gram26_run0 : Option (Grid 12) := box7225_1_gram26_run0Rows.map Grid.ofRows
private theorem box7225_1_gram26_run0_eq : (box7225_1_gram22_right.bind (run row7225Orientation.signs 32 0x60526032326032a665a3a653a2535362603265213260516061303210a6b7ba86a865a36550626032652121303210a6b7ba86a865a65332616521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120)) = box7225_1_gram26_run0 := by decide +kernel

private def box7225_1_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_1_gram26_run0.bind (run row7225Orientation.signs 20 0x60526032326032a665a3a653a2535362603265213260516061303210a6b7ba86a865a36550626032))).map Grid.toRows)
private def box7225_1_gram26_run32 : Option (Grid 12) := box7225_1_gram26_run32Rows.map Grid.ofRows
private theorem box7225_1_gram26_run32_eq : (box7225_1_gram26_run0.bind (run row7225Orientation.signs 20 0x60526032326032a665a3a653a2535362603265213260516061303210a6b7ba86a865a36550626032)) = box7225_1_gram26_run32 := by decide +kernel

private theorem box7225_1_gram26_run : box7225_1_gram22_right.bind (run row7225Orientation.signs 52 0x60526032326032a665a3a653a2535362603265213260516061303210a6b7ba86a865a36550626032652121303210a6b7ba86a865a65332616521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120) = box7225_1_gram26_run32 :=
  run_from_eq row7225Orientation.signs 32 20 0x60526032326032a665a3a653a2535362603265213260516061303210a6b7ba86a865a36550626032652121303210a6b7ba86a865a65332616521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120 box7225_1_gram26_run0_eq (box7225_1_gram26_run32_eq)

def box7225_1_gram26 : Tree 12 := .close 52 0x60526032326032a665a3a653a2535362603265213260516061303210a6b7ba86a865a36550626032652121303210a6b7ba86a865a65332616521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120
private theorem box7225_1_gram26_checked : box7225_1_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram22_right = true :=
  Tree.checkToFrom_close_eq box7225_1_gram26_run (by decide +kernel)

def box7225_1_gram22 : Tree 12 := .split 2 0xa673a853 0 5 (132074891829659) box7225_1_gram23 box7225_1_gram26
private theorem box7225_1_gram22_checked : box7225_1_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram22_run box7225_1_gram22_left_eq box7225_1_gram22_right_eq box7225_1_gram23_checked box7225_1_gram26_checked

def box7225_1_gram20 : Tree 12 := .split 0 0x0 3 10 (-62060276556568) box7225_1_gram21 box7225_1_gram22
private theorem box7225_1_gram20_checked : box7225_1_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram20_run box7225_1_gram20_left_eq box7225_1_gram20_right_eq box7225_1_gram21_checked box7225_1_gram22_checked

def box7225_1_gram6 : Tree 12 := .split 3 0x652151865120 3 5 (-62142239410325) box7225_1_gram7 box7225_1_gram20
private theorem box7225_1_gram6_checked : box7225_1_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram6_run box7225_1_gram6_left_eq box7225_1_gram6_right_eq box7225_1_gram7_checked box7225_1_gram20_checked

def box7225_1_gram4 : Tree 12 := .split 0 0x0 0 5 (92943505962986) box7225_1_gram5 box7225_1_gram6
private theorem box7225_1_gram4_checked : box7225_1_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram4_run box7225_1_gram4_left_eq box7225_1_gram4_right_eq box7225_1_gram5_checked box7225_1_gram6_checked

def box7225_1_gram2 : Tree 12 := .split 17 0x65828261726121303210b28682613261213032108265326121303210326121303210 3 10 (-109439818883496) box7225_1_gram3 box7225_1_gram4
private theorem box7225_1_gram2_checked : box7225_1_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_1_gram2_run box7225_1_gram2_left_eq box7225_1_gram2_right_eq box7225_1_gram3_checked box7225_1_gram4_checked

def box7225_1_gram0 : Tree 12 := .split 12 0x3261213032105062326121303210b0837263326140312130 3 5 (-109603744591010) box7225_1_gram1 box7225_1_gram2
private theorem box7225_1_gram0_checked : box7225_1_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_1_start = true :=
  Tree.checkToFrom_split_eq box7225_1_gram0_run box7225_1_gram0_left_eq box7225_1_gram0_right_eq box7225_1_gram1_checked box7225_1_gram2_checked

def box7225_1 : CoherenceTree 12 := .box box7225_1_gram0

theorem box7225_1_checked : box7225_1.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (204157319045446, 204526754952379) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (204157319045446, 204526754952379)) (t := box7225_1_gram0)
    box7225_1_start_eq box7225_1_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
