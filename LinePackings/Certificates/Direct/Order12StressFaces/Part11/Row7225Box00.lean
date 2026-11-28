module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part11.Row7225Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 7225 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box7225_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row7225Pattern row7225Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box7225_0_start : Option (Grid 12) := box7225_0_startRows.map Grid.ofRows
private theorem box7225_0_start_eq : (some (angleStart row7225Pattern row7225Cuts (203787883138514, 204157319045446))) = box7225_0_start := by decide +kernel

private def box7225_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_start.bind (run row7225Orientation.signs 8 0x21303210506232612130726332614031))).map Grid.toRows)
private def box7225_0_gram0_run0 : Option (Grid 12) := box7225_0_gram0_run0Rows.map Grid.ofRows
private theorem box7225_0_gram0_run0_eq : (box7225_0_start.bind (run row7225Orientation.signs 8 0x21303210506232612130726332614031)) = box7225_0_gram0_run0 := by decide +kernel

private theorem box7225_0_gram0_run : box7225_0_start.bind (run row7225Orientation.signs 8 0x21303210506232612130726332614031) = box7225_0_gram0_run0 :=
  box7225_0_gram0_run0_eq

private def box7225_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram0_run0 0 0 3 5 (-108883598559678) false).map Grid.toRows)
private def box7225_0_gram0_left : Option (Grid 12) := box7225_0_gram0_leftRows.map Grid.ofRows
private theorem box7225_0_gram0_left_eq : splitChild? row7225Orientation.signs box7225_0_gram0_run0 0 0 3 5 (-108883598559678) false = box7225_0_gram0_left := by decide +kernel

private def box7225_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram0_run0 0 0 3 5 (-108883598559678) true).map Grid.toRows)
private def box7225_0_gram0_right : Option (Grid 12) := box7225_0_gram0_rightRows.map Grid.ofRows
private theorem box7225_0_gram0_right_eq : splitChild? row7225Orientation.signs box7225_0_gram0_run0 0 0 3 5 (-108883598559678) true = box7225_0_gram0_right := by decide +kernel

private def box7225_0_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram0_left.bind (run row7225Orientation.signs 32 0x528082505086608582658065658360838673875353618261653150312170518650868165867387535361725165212130321051835361326121303210758351835163326121303210))).map Grid.toRows)
private def box7225_0_gram1_run0 : Option (Grid 12) := box7225_0_gram1_run0Rows.map Grid.ofRows
private theorem box7225_0_gram1_run0_eq : (box7225_0_gram0_left.bind (run row7225Orientation.signs 32 0x528082505086608582658065658360838673875353618261653150312170518650868165867387535361725165212130321051835361326121303210758351835163326121303210)) = box7225_0_gram1_run0 := by decide +kernel

private def box7225_0_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram1_run0.bind (run row7225Orientation.signs 4 0x5280825050866085))).map Grid.toRows)
private def box7225_0_gram1_run32 : Option (Grid 12) := box7225_0_gram1_run32Rows.map Grid.ofRows
private theorem box7225_0_gram1_run32_eq : (box7225_0_gram1_run0.bind (run row7225Orientation.signs 4 0x5280825050866085)) = box7225_0_gram1_run32 := by decide +kernel

private theorem box7225_0_gram1_run : box7225_0_gram0_left.bind (run row7225Orientation.signs 36 0x528082505086608582658065658360838673875353618261653150312170518650868165867387535361725165212130321051835361326121303210758351835163326121303210) = box7225_0_gram1_run32 :=
  run_from_eq row7225Orientation.signs 32 4 0x528082505086608582658065658360838673875353618261653150312170518650868165867387535361725165212130321051835361326121303210758351835163326121303210 box7225_0_gram1_run0_eq (box7225_0_gram1_run32_eq)

def box7225_0_gram1 : Tree 12 := .close 36 0x528082505086608582658065658360838673875353618261653150312170518650868165867387535361725165212130321051835361326121303210758351835163326121303210
private theorem box7225_0_gram1_checked : box7225_0_gram1.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram0_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram1_run (by decide +kernel)

private def box7225_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram0_right.bind (run row7225Orientation.signs 17 0x8261726121303210b286826565828261326121303210326121303210326121303210))).map Grid.toRows)
private def box7225_0_gram2_run0 : Option (Grid 12) := box7225_0_gram2_run0Rows.map Grid.ofRows
private theorem box7225_0_gram2_run0_eq : (box7225_0_gram0_right.bind (run row7225Orientation.signs 17 0x8261726121303210b286826565828261326121303210326121303210326121303210)) = box7225_0_gram2_run0 := by decide +kernel

private theorem box7225_0_gram2_run : box7225_0_gram0_right.bind (run row7225Orientation.signs 17 0x8261726121303210b286826565828261326121303210326121303210326121303210) = box7225_0_gram2_run0 :=
  box7225_0_gram2_run0_eq

private def box7225_0_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram2_run0 0 0 3 10 (-108883598559678) false).map Grid.toRows)
private def box7225_0_gram2_left : Option (Grid 12) := box7225_0_gram2_leftRows.map Grid.ofRows
private theorem box7225_0_gram2_left_eq : splitChild? row7225Orientation.signs box7225_0_gram2_run0 0 0 3 10 (-108883598559678) false = box7225_0_gram2_left := by decide +kernel

private def box7225_0_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram2_run0 0 0 3 10 (-108883598559678) true).map Grid.toRows)
private def box7225_0_gram2_right : Option (Grid 12) := box7225_0_gram2_rightRows.map Grid.ofRows
private theorem box7225_0_gram2_right_eq : splitChild? row7225Orientation.signs box7225_0_gram2_run0 0 0 3 10 (-108883598559678) true = box7225_0_gram2_right := by decide +kernel

private def box7225_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram2_left.bind (run row7225Orientation.signs 6 0x21a721a6a285a183a873a673))).map Grid.toRows)
private def box7225_0_gram3_run0 : Option (Grid 12) := box7225_0_gram3_run0Rows.map Grid.ofRows
private theorem box7225_0_gram3_run0_eq : (box7225_0_gram2_left.bind (run row7225Orientation.signs 6 0x21a721a6a285a183a873a673)) = box7225_0_gram3_run0 := by decide +kernel

private theorem box7225_0_gram3_run : box7225_0_gram2_left.bind (run row7225Orientation.signs 6 0x21a721a6a285a183a873a673) = box7225_0_gram3_run0 :=
  box7225_0_gram3_run0_eq

def box7225_0_gram3 : Tree 12 := .close 6 0x21a721a6a285a183a873a673
private theorem box7225_0_gram3_checked : box7225_0_gram3.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram2_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram3_run (by decide +kernel)

private theorem box7225_0_gram4_run : box7225_0_gram2_right.bind (run row7225Orientation.signs 0 0x0) = box7225_0_gram2_right :=
  run_from_zero row7225Orientation.signs 0 box7225_0_gram2_right

private def box7225_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram2_right 0 0 0 5 (92053572942797) false).map Grid.toRows)
private def box7225_0_gram4_left : Option (Grid 12) := box7225_0_gram4_leftRows.map Grid.ofRows
private theorem box7225_0_gram4_left_eq : splitChild? row7225Orientation.signs box7225_0_gram2_right 0 0 0 5 (92053572942797) false = box7225_0_gram4_left := by decide +kernel

private def box7225_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram2_right 0 0 0 5 (92053572942797) true).map Grid.toRows)
private def box7225_0_gram4_right : Option (Grid 12) := box7225_0_gram4_rightRows.map Grid.ofRows
private theorem box7225_0_gram4_right_eq : splitChild? row7225Orientation.signs box7225_0_gram2_right 0 0 0 5 (92053572942797) true = box7225_0_gram4_right := by decide +kernel

private def box7225_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram4_left.bind (run row7225Orientation.signs 11 0x80636082865282616580826565828652658050626580))).map Grid.toRows)
private def box7225_0_gram5_run0 : Option (Grid 12) := box7225_0_gram5_run0Rows.map Grid.ofRows
private theorem box7225_0_gram5_run0_eq : (box7225_0_gram4_left.bind (run row7225Orientation.signs 11 0x80636082865282616580826565828652658050626580)) = box7225_0_gram5_run0 := by decide +kernel

private theorem box7225_0_gram5_run : box7225_0_gram4_left.bind (run row7225Orientation.signs 11 0x80636082865282616580826565828652658050626580) = box7225_0_gram5_run0 :=
  box7225_0_gram5_run0_eq

def box7225_0_gram5 : Tree 12 := .close 11 0x80636082865282616580826565828652658050626580
private theorem box7225_0_gram5_checked : box7225_0_gram5.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram4_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram5_run (by decide +kernel)

private def box7225_0_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram4_right.bind (run row7225Orientation.signs 3 0x652151865120))).map Grid.toRows)
private def box7225_0_gram6_run0 : Option (Grid 12) := box7225_0_gram6_run0Rows.map Grid.ofRows
private theorem box7225_0_gram6_run0_eq : (box7225_0_gram4_right.bind (run row7225Orientation.signs 3 0x652151865120)) = box7225_0_gram6_run0 := by decide +kernel

private theorem box7225_0_gram6_run : box7225_0_gram4_right.bind (run row7225Orientation.signs 3 0x652151865120) = box7225_0_gram6_run0 :=
  box7225_0_gram6_run0_eq

private def box7225_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram6_run0 0 0 3 5 (-61246738316794) false).map Grid.toRows)
private def box7225_0_gram6_left : Option (Grid 12) := box7225_0_gram6_leftRows.map Grid.ofRows
private theorem box7225_0_gram6_left_eq : splitChild? row7225Orientation.signs box7225_0_gram6_run0 0 0 3 5 (-61246738316794) false = box7225_0_gram6_left := by decide +kernel

private def box7225_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram6_run0 0 0 3 5 (-61246738316794) true).map Grid.toRows)
private def box7225_0_gram6_right : Option (Grid 12) := box7225_0_gram6_rightRows.map Grid.ofRows
private theorem box7225_0_gram6_right_eq : splitChild? row7225Orientation.signs box7225_0_gram6_run0 0 0 3 5 (-61246738316794) true = box7225_0_gram6_right := by decide +kernel

private def box7225_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram6_left.bind (run row7225Orientation.signs 3 0x652151835163))).map Grid.toRows)
private def box7225_0_gram7_run0 : Option (Grid 12) := box7225_0_gram7_run0Rows.map Grid.ofRows
private theorem box7225_0_gram7_run0_eq : (box7225_0_gram6_left.bind (run row7225Orientation.signs 3 0x652151835163)) = box7225_0_gram7_run0 := by decide +kernel

private theorem box7225_0_gram7_run : box7225_0_gram6_left.bind (run row7225Orientation.signs 3 0x652151835163) = box7225_0_gram7_run0 :=
  box7225_0_gram7_run0_eq

private def box7225_0_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram7_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box7225_0_gram7_left : Option (Grid 12) := box7225_0_gram7_leftRows.map Grid.ofRows
private theorem box7225_0_gram7_left_eq : splitChild? row7225Orientation.signs box7225_0_gram7_run0 0 0 3 10 (-61246738316794) false = box7225_0_gram7_left := by decide +kernel

private def box7225_0_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram7_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box7225_0_gram7_right : Option (Grid 12) := box7225_0_gram7_rightRows.map Grid.ofRows
private theorem box7225_0_gram7_right_eq : splitChild? row7225Orientation.signs box7225_0_gram7_run0 0 0 3 10 (-61246738316794) true = box7225_0_gram7_right := by decide +kernel

private def box7225_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram7_left.bind (run row7225Orientation.signs 4 0xa865a873a673a853))).map Grid.toRows)
private def box7225_0_gram8_run0 : Option (Grid 12) := box7225_0_gram8_run0Rows.map Grid.ofRows
private theorem box7225_0_gram8_run0_eq : (box7225_0_gram7_left.bind (run row7225Orientation.signs 4 0xa865a873a673a853)) = box7225_0_gram8_run0 := by decide +kernel

private theorem box7225_0_gram8_run : box7225_0_gram7_left.bind (run row7225Orientation.signs 4 0xa865a873a673a853) = box7225_0_gram8_run0 :=
  box7225_0_gram8_run0_eq

def box7225_0_gram8 : Tree 12 := .close 4 0xa865a873a673a853
private theorem box7225_0_gram8_checked : box7225_0_gram8.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram7_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram8_run (by decide +kernel)

private def box7225_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram7_right.bind (run row7225Orientation.signs 1 0xa673))).map Grid.toRows)
private def box7225_0_gram9_run0 : Option (Grid 12) := box7225_0_gram9_run0Rows.map Grid.ofRows
private theorem box7225_0_gram9_run0_eq : (box7225_0_gram7_right.bind (run row7225Orientation.signs 1 0xa673)) = box7225_0_gram9_run0 := by decide +kernel

private theorem box7225_0_gram9_run : box7225_0_gram7_right.bind (run row7225Orientation.signs 1 0xa673) = box7225_0_gram9_run0 :=
  box7225_0_gram9_run0_eq

private def box7225_0_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram9_run0 0 0 0 5 (131275420377241) false).map Grid.toRows)
private def box7225_0_gram9_left : Option (Grid 12) := box7225_0_gram9_leftRows.map Grid.ofRows
private theorem box7225_0_gram9_left_eq : splitChild? row7225Orientation.signs box7225_0_gram9_run0 0 0 0 5 (131275420377241) false = box7225_0_gram9_left := by decide +kernel

private def box7225_0_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram9_run0 0 0 0 5 (131275420377241) true).map Grid.toRows)
private def box7225_0_gram9_right : Option (Grid 12) := box7225_0_gram9_rightRows.map Grid.ofRows
private theorem box7225_0_gram9_right_eq : splitChild? row7225Orientation.signs box7225_0_gram9_run0 0 0 0 5 (131275420377241) true = box7225_0_gram9_right := by decide +kernel

private theorem box7225_0_gram10_run : box7225_0_gram9_left.bind (run row7225Orientation.signs 0 0x0) = box7225_0_gram9_left :=
  run_from_zero row7225Orientation.signs 0 box7225_0_gram9_left

private def box7225_0_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram9_left 0 0 3 5 (-85065168438236) false).map Grid.toRows)
private def box7225_0_gram10_left : Option (Grid 12) := box7225_0_gram10_leftRows.map Grid.ofRows
private theorem box7225_0_gram10_left_eq : splitChild? row7225Orientation.signs box7225_0_gram9_left 0 0 3 5 (-85065168438236) false = box7225_0_gram10_left := by decide +kernel

private def box7225_0_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram9_left 0 0 3 5 (-85065168438236) true).map Grid.toRows)
private def box7225_0_gram10_right : Option (Grid 12) := box7225_0_gram10_rightRows.map Grid.ofRows
private theorem box7225_0_gram10_right_eq : splitChild? row7225Orientation.signs box7225_0_gram9_left 0 0 3 5 (-85065168438236) true = box7225_0_gram10_right := by decide +kernel

private def box7225_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram10_left.bind (run row7225Orientation.signs 32 0xb15454a3b4514351b450b5a7b086b1a454a354a1ba71b57140314321b8704210b165a165b1a4a6b7b5a7a15454a1ba7140317621b165a165a1546521432142103210a6b7b5a7b086ba71b07121704310b165b5717251425140317621652121704310b1878153615372514051b5867583a18371835183608386735163a8538753))).map Grid.toRows)
private def box7225_0_gram11_run0 : Option (Grid 12) := box7225_0_gram11_run0Rows.map Grid.ofRows
private theorem box7225_0_gram11_run0_eq : (box7225_0_gram10_left.bind (run row7225Orientation.signs 32 0xb15454a3b4514351b450b5a7b086b1a454a354a1ba71b57140314321b8704210b165a165b1a4a6b7b5a7a15454a1ba7140317621b165a165a1546521432142103210a6b7b5a7b086ba71b07121704310b165b5717251425140317621652121704310b1878153615372514051b5867583a18371835183608386735163a8538753)) = box7225_0_gram11_run0 := by decide +kernel

private def box7225_0_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram11_run0.bind (run row7225Orientation.signs 32 0xb15454a3b4514351b450b5a7b086b1a454a354a1ba71b57140314321b8704210b165a165b1a4a6b7b5a7a15454a1ba7140317621b165a165a154652143214210))).map Grid.toRows)
private def box7225_0_gram11_run32 : Option (Grid 12) := box7225_0_gram11_run32Rows.map Grid.ofRows
private theorem box7225_0_gram11_run32_eq : (box7225_0_gram11_run0.bind (run row7225Orientation.signs 32 0xb15454a3b4514351b450b5a7b086b1a454a354a1ba71b57140314321b8704210b165a165b1a4a6b7b5a7a15454a1ba7140317621b165a165a154652143214210)) = box7225_0_gram11_run32 := by decide +kernel

private theorem box7225_0_gram11_run : box7225_0_gram10_left.bind (run row7225Orientation.signs 64 0xb15454a3b4514351b450b5a7b086b1a454a354a1ba71b57140314321b8704210b165a165b1a4a6b7b5a7a15454a1ba7140317621b165a165a1546521432142103210a6b7b5a7b086ba71b07121704310b165b5717251425140317621652121704310b1878153615372514051b5867583a18371835183608386735163a8538753) = box7225_0_gram11_run32 :=
  run_from_eq row7225Orientation.signs 32 32 0xb15454a3b4514351b450b5a7b086b1a454a354a1ba71b57140314321b8704210b165a165b1a4a6b7b5a7a15454a1ba7140317621b165a165a1546521432142103210a6b7b5a7b086ba71b07121704310b165b5717251425140317621652121704310b1878153615372514051b5867583a18371835183608386735163a8538753 box7225_0_gram11_run0_eq (box7225_0_gram11_run32_eq)

def box7225_0_gram11 : Tree 12 := .close 64 0xb15454a3b4514351b450b5a7b086b1a454a354a1ba71b57140314321b8704210b165a165b1a4a6b7b5a7a15454a1ba7140317621b165a165a1546521432142103210a6b7b5a7b086ba71b07121704310b165b5717251425140317621652121704310b1878153615372514051b5867583a18371835183608386735163a8538753
private theorem box7225_0_gram11_checked : box7225_0_gram11.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram10_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram11_run (by decide +kernel)

private def box7225_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram10_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853))).map Grid.toRows)
private def box7225_0_gram12_run0 : Option (Grid 12) := box7225_0_gram12_run0Rows.map Grid.ofRows
private theorem box7225_0_gram12_run0_eq : (box7225_0_gram10_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853)) = box7225_0_gram12_run0 := by decide +kernel

private theorem box7225_0_gram12_run : box7225_0_gram10_right.bind (run row7225Orientation.signs 4 0x6521a1835183a853) = box7225_0_gram12_run0 :=
  box7225_0_gram12_run0_eq

private def box7225_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram12_run0 0 0 3 10 (-37428308195352) false).map Grid.toRows)
private def box7225_0_gram12_left : Option (Grid 12) := box7225_0_gram12_leftRows.map Grid.ofRows
private theorem box7225_0_gram12_left_eq : splitChild? row7225Orientation.signs box7225_0_gram12_run0 0 0 3 10 (-37428308195352) false = box7225_0_gram12_left := by decide +kernel

private def box7225_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram12_run0 0 0 3 10 (-37428308195352) true).map Grid.toRows)
private def box7225_0_gram12_right : Option (Grid 12) := box7225_0_gram12_rightRows.map Grid.ofRows
private theorem box7225_0_gram12_right_eq : splitChild? row7225Orientation.signs box7225_0_gram12_run0 0 0 3 10 (-37428308195352) true = box7225_0_gram12_right := by decide +kernel

private def box7225_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram12_left.bind (run row7225Orientation.signs 13 0x328686a532a5a285a865826586a365a3a873a673a853a653a631))).map Grid.toRows)
private def box7225_0_gram13_run0 : Option (Grid 12) := box7225_0_gram13_run0Rows.map Grid.ofRows
private theorem box7225_0_gram13_run0_eq : (box7225_0_gram12_left.bind (run row7225Orientation.signs 13 0x328686a532a5a285a865826586a365a3a873a673a853a653a631)) = box7225_0_gram13_run0 := by decide +kernel

private theorem box7225_0_gram13_run : box7225_0_gram12_left.bind (run row7225Orientation.signs 13 0x328686a532a5a285a865826586a365a3a873a673a853a653a631) = box7225_0_gram13_run0 :=
  box7225_0_gram13_run0_eq

def box7225_0_gram13 : Tree 12 := .close 13 0x328686a532a5a285a865826586a365a3a873a673a853a653a631
private theorem box7225_0_gram13_checked : box7225_0_gram13.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram13_run (by decide +kernel)

private def box7225_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram12_right.bind (run row7225Orientation.signs 4 0x65212170725175a3))).map Grid.toRows)
private def box7225_0_gram14_run0 : Option (Grid 12) := box7225_0_gram14_run0Rows.map Grid.ofRows
private theorem box7225_0_gram14_run0_eq : (box7225_0_gram12_right.bind (run row7225Orientation.signs 4 0x65212170725175a3)) = box7225_0_gram14_run0 := by decide +kernel

private theorem box7225_0_gram14_run : box7225_0_gram12_right.bind (run row7225Orientation.signs 4 0x65212170725175a3) = box7225_0_gram14_run0 :=
  box7225_0_gram14_run0_eq

private def box7225_0_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram14_run0 0 0 0 5 (111664496660019) false).map Grid.toRows)
private def box7225_0_gram14_left : Option (Grid 12) := box7225_0_gram14_leftRows.map Grid.ofRows
private theorem box7225_0_gram14_left_eq : splitChild? row7225Orientation.signs box7225_0_gram14_run0 0 0 0 5 (111664496660019) false = box7225_0_gram14_left := by decide +kernel

private def box7225_0_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram14_run0 0 0 0 5 (111664496660019) true).map Grid.toRows)
private def box7225_0_gram14_right : Option (Grid 12) := box7225_0_gram14_rightRows.map Grid.ofRows
private theorem box7225_0_gram14_right_eq : splitChild? row7225Orientation.signs box7225_0_gram14_run0 0 0 0 5 (111664496660019) true = box7225_0_gram14_right := by decide +kernel

private def box7225_0_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram14_left.bind (run row7225Orientation.signs 5 0x80658053605365808650))).map Grid.toRows)
private def box7225_0_gram15_run0 : Option (Grid 12) := box7225_0_gram15_run0Rows.map Grid.ofRows
private theorem box7225_0_gram15_run0_eq : (box7225_0_gram14_left.bind (run row7225Orientation.signs 5 0x80658053605365808650)) = box7225_0_gram15_run0 := by decide +kernel

private theorem box7225_0_gram15_run : box7225_0_gram14_left.bind (run row7225Orientation.signs 5 0x80658053605365808650) = box7225_0_gram15_run0 :=
  box7225_0_gram15_run0_eq

def box7225_0_gram15 : Tree 12 := .close 5 0x80658053605365808650
private theorem box7225_0_gram15_checked : box7225_0_gram15.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram14_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram15_run (by decide +kernel)

private def box7225_0_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram14_right.bind (run row7225Orientation.signs 20 0x3210b3767653b062326172516521b8702170b586b2868261726172515170217087307063b0626052))).map Grid.toRows)
private def box7225_0_gram16_run0 : Option (Grid 12) := box7225_0_gram16_run0Rows.map Grid.ofRows
private theorem box7225_0_gram16_run0_eq : (box7225_0_gram14_right.bind (run row7225Orientation.signs 20 0x3210b3767653b062326172516521b8702170b586b2868261726172515170217087307063b0626052)) = box7225_0_gram16_run0 := by decide +kernel

private theorem box7225_0_gram16_run : box7225_0_gram14_right.bind (run row7225Orientation.signs 20 0x3210b3767653b062326172516521b8702170b586b2868261726172515170217087307063b0626052) = box7225_0_gram16_run0 :=
  box7225_0_gram16_run0_eq

private def box7225_0_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram16_run0 0 0 3 5 (-73155953377515) false).map Grid.toRows)
private def box7225_0_gram16_left : Option (Grid 12) := box7225_0_gram16_leftRows.map Grid.ofRows
private theorem box7225_0_gram16_left_eq : splitChild? row7225Orientation.signs box7225_0_gram16_run0 0 0 3 5 (-73155953377515) false = box7225_0_gram16_left := by decide +kernel

private def box7225_0_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram16_run0 0 0 3 5 (-73155953377515) true).map Grid.toRows)
private def box7225_0_gram16_right : Option (Grid 12) := box7225_0_gram16_rightRows.map Grid.ofRows
private theorem box7225_0_gram16_right_eq : splitChild? row7225Orientation.signs box7225_0_gram16_run0 0 0 3 5 (-73155953377515) true = box7225_0_gram16_right := by decide +kernel

private def box7225_0_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram16_left.bind (run row7225Orientation.signs 32 0x51a4a154516354b1b5716130b4a7b165b1a4b5a3608375635163ba71b57165216130b4a7ba86b365b16586a36083a653865365217421b870b570217087304210a6b7b5a7ba86b08642a5a28582658065a18371836083b0737563a653865376538153615372516521b87021708730b187b086b376806587a375a37183518360835163a85387538653765381536153))).map Grid.toRows)
private def box7225_0_gram17_run0 : Option (Grid 12) := box7225_0_gram17_run0Rows.map Grid.ofRows
private theorem box7225_0_gram17_run0_eq : (box7225_0_gram16_left.bind (run row7225Orientation.signs 32 0x51a4a154516354b1b5716130b4a7b165b1a4b5a3608375635163ba71b57165216130b4a7ba86b365b16586a36083a653865365217421b870b570217087304210a6b7b5a7ba86b08642a5a28582658065a18371836083b0737563a653865376538153615372516521b87021708730b187b086b376806587a375a37183518360835163a85387538653765381536153)) = box7225_0_gram17_run0 := by decide +kernel

private def box7225_0_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram17_run0.bind (run row7225Orientation.signs 32 0x51a4a154516354b1b5716130b4a7b165b1a4b5a3608375635163ba71b57165216130b4a7ba86b365b16586a36083a653865365217421b870b570217087304210a6b7b5a7ba86b08642a5a2858265))).map Grid.toRows)
private def box7225_0_gram17_run32 : Option (Grid 12) := box7225_0_gram17_run32Rows.map Grid.ofRows
private theorem box7225_0_gram17_run32_eq : (box7225_0_gram17_run0.bind (run row7225Orientation.signs 32 0x51a4a154516354b1b5716130b4a7b165b1a4b5a3608375635163ba71b57165216130b4a7ba86b365b16586a36083a653865365217421b870b570217087304210a6b7b5a7ba86b08642a5a2858265)) = box7225_0_gram17_run32 := by decide +kernel

private def box7225_0_gram17_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram17_run32.bind (run row7225Orientation.signs 7 0x51a4a154516354b1b5716130b4a7))).map Grid.toRows)
private def box7225_0_gram17_run64 : Option (Grid 12) := box7225_0_gram17_run64Rows.map Grid.ofRows
private theorem box7225_0_gram17_run64_eq : (box7225_0_gram17_run32.bind (run row7225Orientation.signs 7 0x51a4a154516354b1b5716130b4a7)) = box7225_0_gram17_run64 := by decide +kernel

private theorem box7225_0_gram17_run : box7225_0_gram16_left.bind (run row7225Orientation.signs 71 0x51a4a154516354b1b5716130b4a7b165b1a4b5a3608375635163ba71b57165216130b4a7ba86b365b16586a36083a653865365217421b870b570217087304210a6b7b5a7ba86b08642a5a28582658065a18371836083b0737563a653865376538153615372516521b87021708730b187b086b376806587a375a37183518360835163a85387538653765381536153) = box7225_0_gram17_run64 :=
  run_from_eq row7225Orientation.signs 32 39 0x51a4a154516354b1b5716130b4a7b165b1a4b5a3608375635163ba71b57165216130b4a7ba86b365b16586a36083a653865365217421b870b570217087304210a6b7b5a7ba86b08642a5a28582658065a18371836083b0737563a653865376538153615372516521b87021708730b187b086b376806587a375a37183518360835163a85387538653765381536153 box7225_0_gram17_run0_eq (run_from_eq row7225Orientation.signs 32 7 0x51a4a154516354b1b5716130b4a7b165b1a4b5a3608375635163ba71b57165216130b4a7ba86b365b16586a36083a653865365217421b870b570217087304210a6b7b5a7ba86b08642a5a2858265 box7225_0_gram17_run32_eq (box7225_0_gram17_run64_eq))

def box7225_0_gram17 : Tree 12 := .close 71 0x51a4a154516354b1b5716130b4a7b165b1a4b5a3608375635163ba71b57165216130b4a7ba86b365b16586a36083a653865365217421b870b570217087304210a6b7b5a7ba86b08642a5a28582658065a18371836083b0737563a653865376538153615372516521b87021708730b187b086b376806587a375a37183518360835163a85387538653765381536153
private theorem box7225_0_gram17_checked : box7225_0_gram17.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram16_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram17_run (by decide +kernel)

private def box7225_0_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram16_right.bind (run row7225Orientation.signs 32 0x50415431403143214270431074ba43bab4a7ba76b365a365b5a3a653765372617251405140316521742142a0217051304310a6b7b5a7ba86a285b3658265b5a37183ba73a0638753a653865376536153a05272617251425140516521517021707250b8a7b36587a375a35183b5737563a853a253))).map Grid.toRows)
private def box7225_0_gram18_run0 : Option (Grid 12) := box7225_0_gram18_run0Rows.map Grid.ofRows
private theorem box7225_0_gram18_run0_eq : (box7225_0_gram16_right.bind (run row7225Orientation.signs 32 0x50415431403143214270431074ba43bab4a7ba76b365a365b5a3a653765372617251405140316521742142a0217051304310a6b7b5a7ba86a285b3658265b5a37183ba73a0638753a653865376536153a05272617251425140516521517021707250b8a7b36587a375a35183b5737563a853a253)) = box7225_0_gram18_run0 := by decide +kernel

private def box7225_0_gram18_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram18_run0.bind (run row7225Orientation.signs 26 0x50415431403143214270431074ba43bab4a7ba76b365a365b5a3a653765372617251405140316521742142a0217051304310a6b7))).map Grid.toRows)
private def box7225_0_gram18_run32 : Option (Grid 12) := box7225_0_gram18_run32Rows.map Grid.ofRows
private theorem box7225_0_gram18_run32_eq : (box7225_0_gram18_run0.bind (run row7225Orientation.signs 26 0x50415431403143214270431074ba43bab4a7ba76b365a365b5a3a653765372617251405140316521742142a0217051304310a6b7)) = box7225_0_gram18_run32 := by decide +kernel

private theorem box7225_0_gram18_run : box7225_0_gram16_right.bind (run row7225Orientation.signs 58 0x50415431403143214270431074ba43bab4a7ba76b365a365b5a3a653765372617251405140316521742142a0217051304310a6b7b5a7ba86a285b3658265b5a37183ba73a0638753a653865376536153a05272617251425140516521517021707250b8a7b36587a375a35183b5737563a853a253) = box7225_0_gram18_run32 :=
  run_from_eq row7225Orientation.signs 32 26 0x50415431403143214270431074ba43bab4a7ba76b365a365b5a3a653765372617251405140316521742142a0217051304310a6b7b5a7ba86a285b3658265b5a37183ba73a0638753a653865376536153a05272617251425140516521517021707250b8a7b36587a375a35183b5737563a853a253 box7225_0_gram18_run0_eq (box7225_0_gram18_run32_eq)

def box7225_0_gram18 : Tree 12 := .close 58 0x50415431403143214270431074ba43bab4a7ba76b365a365b5a3a653765372617251405140316521742142a0217051304310a6b7b5a7ba86a285b3658265b5a37183ba73a0638753a653865376536153a05272617251425140516521517021707250b8a7b36587a375a35183b5737563a853a253
private theorem box7225_0_gram18_checked : box7225_0_gram18.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram16_right = true :=
  Tree.checkToFrom_close_eq box7225_0_gram18_run (by decide +kernel)

def box7225_0_gram16 : Tree 12 := .split 20 0x3210b3767653b062326172516521b8702170b586b2868261726172515170217087307063b0626052 3 5 (-73155953377515) box7225_0_gram17 box7225_0_gram18
private theorem box7225_0_gram16_checked : box7225_0_gram16.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram14_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram16_run box7225_0_gram16_left_eq box7225_0_gram16_right_eq box7225_0_gram17_checked box7225_0_gram18_checked

def box7225_0_gram14 : Tree 12 := .split 4 0x65212170725175a3 0 5 (111664496660019) box7225_0_gram15 box7225_0_gram16
private theorem box7225_0_gram14_checked : box7225_0_gram14.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram12_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram14_run box7225_0_gram14_left_eq box7225_0_gram14_right_eq box7225_0_gram15_checked box7225_0_gram16_checked

def box7225_0_gram12 : Tree 12 := .split 4 0x6521a1835183a853 3 10 (-37428308195352) box7225_0_gram13 box7225_0_gram14
private theorem box7225_0_gram12_checked : box7225_0_gram12.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram10_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram12_run box7225_0_gram12_left_eq box7225_0_gram12_right_eq box7225_0_gram13_checked box7225_0_gram14_checked

def box7225_0_gram10 : Tree 12 := .split 0 0x0 3 5 (-85065168438236) box7225_0_gram11 box7225_0_gram12
private theorem box7225_0_gram10_checked : box7225_0_gram10.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram9_left = true :=
  Tree.checkToFrom_split_eq box7225_0_gram10_run box7225_0_gram10_left_eq box7225_0_gram10_right_eq box7225_0_gram11_checked box7225_0_gram12_checked

private def box7225_0_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram9_right.bind (run row7225Orientation.signs 32 0xb194b15454a3b45354a1b571432121705320431042103210b5a7ba86a865b365b165a1659165a15454a175617251425140514031652121305320321096b895b8a6b7b5a7ba86b586a165a1545163a853a653a652b152536172616521b8704370217032605160a25087307530713061307610b086806370635063a0536053b06260527251752165215120))).map Grid.toRows)
private def box7225_0_gram19_run0 : Option (Grid 12) := box7225_0_gram19_run0Rows.map Grid.ofRows
private theorem box7225_0_gram19_run0_eq : (box7225_0_gram9_right.bind (run row7225Orientation.signs 32 0xb194b15454a3b45354a1b571432121705320431042103210b5a7ba86a865b365b165a1659165a15454a175617251425140514031652121305320321096b895b8a6b7b5a7ba86b586a165a1545163a853a653a652b152536172616521b8704370217032605160a25087307530713061307610b086806370635063a0536053b06260527251752165215120)) = box7225_0_gram19_run0 := by decide +kernel

private def box7225_0_gram19_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram19_run0.bind (run row7225Orientation.signs 32 0xb194b15454a3b45354a1b571432121705320431042103210b5a7ba86a865b365b165a1659165a15454a175617251425140514031652121305320321096b895b8a6b7b5a7ba86b586a165))).map Grid.toRows)
private def box7225_0_gram19_run32 : Option (Grid 12) := box7225_0_gram19_run32Rows.map Grid.ofRows
private theorem box7225_0_gram19_run32_eq : (box7225_0_gram19_run0.bind (run row7225Orientation.signs 32 0xb194b15454a3b45354a1b571432121705320431042103210b5a7ba86a865b365b165a1659165a15454a175617251425140514031652121305320321096b895b8a6b7b5a7ba86b586a165)) = box7225_0_gram19_run32 := by decide +kernel

private def box7225_0_gram19_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram19_run32.bind (run row7225Orientation.signs 5 0xb194b15454a3b45354a1))).map Grid.toRows)
private def box7225_0_gram19_run64 : Option (Grid 12) := box7225_0_gram19_run64Rows.map Grid.ofRows
private theorem box7225_0_gram19_run64_eq : (box7225_0_gram19_run32.bind (run row7225Orientation.signs 5 0xb194b15454a3b45354a1)) = box7225_0_gram19_run64 := by decide +kernel

private theorem box7225_0_gram19_run : box7225_0_gram9_right.bind (run row7225Orientation.signs 69 0xb194b15454a3b45354a1b571432121705320431042103210b5a7ba86a865b365b165a1659165a15454a175617251425140514031652121305320321096b895b8a6b7b5a7ba86b586a165a1545163a853a653a652b152536172616521b8704370217032605160a25087307530713061307610b086806370635063a0536053b06260527251752165215120) = box7225_0_gram19_run64 :=
  run_from_eq row7225Orientation.signs 32 37 0xb194b15454a3b45354a1b571432121705320431042103210b5a7ba86a865b365b165a1659165a15454a175617251425140514031652121305320321096b895b8a6b7b5a7ba86b586a165a1545163a853a653a652b152536172616521b8704370217032605160a25087307530713061307610b086806370635063a0536053b06260527251752165215120 box7225_0_gram19_run0_eq (run_from_eq row7225Orientation.signs 32 5 0xb194b15454a3b45354a1b571432121705320431042103210b5a7ba86a865b365b165a1659165a15454a175617251425140514031652121305320321096b895b8a6b7b5a7ba86b586a165 box7225_0_gram19_run32_eq (box7225_0_gram19_run64_eq))

def box7225_0_gram19 : Tree 12 := .close 69 0xb194b15454a3b45354a1b571432121705320431042103210b5a7ba86a865b365b165a1659165a15454a175617251425140514031652121305320321096b895b8a6b7b5a7ba86b586a165a1545163a853a653a652b152536172616521b8704370217032605160a25087307530713061307610b086806370635063a0536053b06260527251752165215120
private theorem box7225_0_gram19_checked : box7225_0_gram19.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram9_right = true :=
  Tree.checkToFrom_close_eq box7225_0_gram19_run (by decide +kernel)

def box7225_0_gram9 : Tree 12 := .split 1 0xa673 0 5 (131275420377241) box7225_0_gram10 box7225_0_gram19
private theorem box7225_0_gram9_checked : box7225_0_gram9.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram7_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram9_run box7225_0_gram9_left_eq box7225_0_gram9_right_eq box7225_0_gram10_checked box7225_0_gram19_checked

def box7225_0_gram7 : Tree 12 := .split 3 0x652151835163 3 10 (-61246738316794) box7225_0_gram8 box7225_0_gram9
private theorem box7225_0_gram7_checked : box7225_0_gram7.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram6_left = true :=
  Tree.checkToFrom_split_eq box7225_0_gram7_run box7225_0_gram7_left_eq box7225_0_gram7_right_eq box7225_0_gram8_checked box7225_0_gram9_checked

private def box7225_0_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram6_right.bind (run row7225Orientation.signs 1 0x7563))).map Grid.toRows)
private def box7225_0_gram20_run0 : Option (Grid 12) := box7225_0_gram20_run0Rows.map Grid.ofRows
private theorem box7225_0_gram20_run0_eq : (box7225_0_gram6_right.bind (run row7225Orientation.signs 1 0x7563)) = box7225_0_gram20_run0 := by decide +kernel

private theorem box7225_0_gram20_run : box7225_0_gram6_right.bind (run row7225Orientation.signs 1 0x7563) = box7225_0_gram20_run0 :=
  box7225_0_gram20_run0_eq

private def box7225_0_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram20_run0 0 0 3 10 (-61246738316794) false).map Grid.toRows)
private def box7225_0_gram20_left : Option (Grid 12) := box7225_0_gram20_leftRows.map Grid.ofRows
private theorem box7225_0_gram20_left_eq : splitChild? row7225Orientation.signs box7225_0_gram20_run0 0 0 3 10 (-61246738316794) false = box7225_0_gram20_left := by decide +kernel

private def box7225_0_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram20_run0 0 0 3 10 (-61246738316794) true).map Grid.toRows)
private def box7225_0_gram20_right : Option (Grid 12) := box7225_0_gram20_rightRows.map Grid.ofRows
private theorem box7225_0_gram20_right_eq : splitChild? row7225Orientation.signs box7225_0_gram20_run0 0 0 3 10 (-61246738316794) true = box7225_0_gram20_right := by decide +kernel

private def box7225_0_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram20_left.bind (run row7225Orientation.signs 12 0x726172515170213032a732a6a685a285728575a3a873a673))).map Grid.toRows)
private def box7225_0_gram21_run0 : Option (Grid 12) := box7225_0_gram21_run0Rows.map Grid.ofRows
private theorem box7225_0_gram21_run0_eq : (box7225_0_gram20_left.bind (run row7225Orientation.signs 12 0x726172515170213032a732a6a685a285728575a3a873a673)) = box7225_0_gram21_run0 := by decide +kernel

private theorem box7225_0_gram21_run : box7225_0_gram20_left.bind (run row7225Orientation.signs 12 0x726172515170213032a732a6a685a285728575a3a873a673) = box7225_0_gram21_run0 :=
  box7225_0_gram21_run0_eq

def box7225_0_gram21 : Tree 12 := .close 12 0x726172515170213032a732a6a685a285728575a3a873a673
private theorem box7225_0_gram21_checked : box7225_0_gram21.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram20_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram21_run (by decide +kernel)

private def box7225_0_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram20_right.bind (run row7225Orientation.signs 2 0xa673a853))).map Grid.toRows)
private def box7225_0_gram22_run0 : Option (Grid 12) := box7225_0_gram22_run0Rows.map Grid.ofRows
private theorem box7225_0_gram22_run0_eq : (box7225_0_gram20_right.bind (run row7225Orientation.signs 2 0xa673a853)) = box7225_0_gram22_run0 := by decide +kernel

private theorem box7225_0_gram22_run : box7225_0_gram20_right.bind (run row7225Orientation.signs 2 0xa673a853) = box7225_0_gram22_run0 :=
  box7225_0_gram22_run0_eq

private def box7225_0_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram22_run0 0 0 0 5 (131275420377241) false).map Grid.toRows)
private def box7225_0_gram22_left : Option (Grid 12) := box7225_0_gram22_leftRows.map Grid.ofRows
private theorem box7225_0_gram22_left_eq : splitChild? row7225Orientation.signs box7225_0_gram22_run0 0 0 0 5 (131275420377241) false = box7225_0_gram22_left := by decide +kernel

private def box7225_0_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram22_run0 0 0 0 5 (131275420377241) true).map Grid.toRows)
private def box7225_0_gram22_right : Option (Grid 12) := box7225_0_gram22_rightRows.map Grid.ofRows
private theorem box7225_0_gram22_right_eq : splitChild? row7225Orientation.signs box7225_0_gram22_run0 0 0 0 5 (131275420377241) true = box7225_0_gram22_right := by decide +kernel

private theorem box7225_0_gram23_run : box7225_0_gram22_left.bind (run row7225Orientation.signs 0 0x0) = box7225_0_gram22_left :=
  run_from_zero row7225Orientation.signs 0 box7225_0_gram22_left

private def box7225_0_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram22_left 0 0 3 5 (-37428308195352) false).map Grid.toRows)
private def box7225_0_gram23_left : Option (Grid 12) := box7225_0_gram23_leftRows.map Grid.ofRows
private theorem box7225_0_gram23_left_eq : splitChild? row7225Orientation.signs box7225_0_gram22_left 0 0 3 5 (-37428308195352) false = box7225_0_gram23_left := by decide +kernel

private def box7225_0_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row7225Orientation.signs box7225_0_gram22_left 0 0 3 5 (-37428308195352) true).map Grid.toRows)
private def box7225_0_gram23_right : Option (Grid 12) := box7225_0_gram23_rightRows.map Grid.ofRows
private theorem box7225_0_gram23_right_eq : splitChild? row7225Orientation.signs box7225_0_gram22_left 0 0 3 5 (-37428308195352) true = box7225_0_gram23_right := by decide +kernel

private def box7225_0_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram23_left.bind (run row7225Orientation.signs 17 0x5321513021305320512032102153325150312170513051327251517075a351835163))).map Grid.toRows)
private def box7225_0_gram24_run0 : Option (Grid 12) := box7225_0_gram24_run0Rows.map Grid.ofRows
private theorem box7225_0_gram24_run0_eq : (box7225_0_gram23_left.bind (run row7225Orientation.signs 17 0x5321513021305320512032102153325150312170513051327251517075a351835163)) = box7225_0_gram24_run0 := by decide +kernel

private theorem box7225_0_gram24_run : box7225_0_gram23_left.bind (run row7225Orientation.signs 17 0x5321513021305320512032102153325150312170513051327251517075a351835163) = box7225_0_gram24_run0 :=
  box7225_0_gram24_run0_eq

def box7225_0_gram24 : Tree 12 := .close 17 0x5321513021305320512032102153325150312170513051327251517075a351835163
private theorem box7225_0_gram24_checked : box7225_0_gram24.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram23_left = true :=
  Tree.checkToFrom_close_eq box7225_0_gram24_run (by decide +kernel)

private def box7225_0_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram23_right.bind (run row7225Orientation.signs 2 0x50323250))).map Grid.toRows)
private def box7225_0_gram25_run0 : Option (Grid 12) := box7225_0_gram25_run0Rows.map Grid.ofRows
private theorem box7225_0_gram25_run0_eq : (box7225_0_gram23_right.bind (run row7225Orientation.signs 2 0x50323250)) = box7225_0_gram25_run0 := by decide +kernel

private theorem box7225_0_gram25_run : box7225_0_gram23_right.bind (run row7225Orientation.signs 2 0x50323250) = box7225_0_gram25_run0 :=
  box7225_0_gram25_run0_eq

def box7225_0_gram25 : Tree 12 := .close 2 0x50323250
private theorem box7225_0_gram25_checked : box7225_0_gram25.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram23_right = true :=
  Tree.checkToFrom_close_eq box7225_0_gram25_run (by decide +kernel)

def box7225_0_gram23 : Tree 12 := .split 0 0x0 3 5 (-37428308195352) box7225_0_gram24 box7225_0_gram25
private theorem box7225_0_gram23_checked : box7225_0_gram23.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram22_left = true :=
  Tree.checkToFrom_split_eq box7225_0_gram23_run box7225_0_gram23_left_eq box7225_0_gram23_right_eq box7225_0_gram24_checked box7225_0_gram25_checked

private def box7225_0_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram22_right.bind (run row7225Orientation.signs 32 0x6052603232616130213032a665a3a653a253536250626032a2613261652121303210a6b7ba86a865a6536521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120))).map Grid.toRows)
private def box7225_0_gram26_run0 : Option (Grid 12) := box7225_0_gram26_run0Rows.map Grid.ofRows
private theorem box7225_0_gram26_run0_eq : (box7225_0_gram22_right.bind (run row7225Orientation.signs 32 0x6052603232616130213032a665a3a653a253536250626032a2613261652121303210a6b7ba86a865a6536521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120)) = box7225_0_gram26_run0 := by decide +kernel

private def box7225_0_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box7225_0_gram26_run0.bind (run row7225Orientation.signs 13 0x6052603232616130213032a665a3a653a253536250626032a261))).map Grid.toRows)
private def box7225_0_gram26_run32 : Option (Grid 12) := box7225_0_gram26_run32Rows.map Grid.ofRows
private theorem box7225_0_gram26_run32_eq : (box7225_0_gram26_run0.bind (run row7225Orientation.signs 13 0x6052603232616130213032a665a3a653a253536250626032a261)) = box7225_0_gram26_run32 := by decide +kernel

private theorem box7225_0_gram26_run : box7225_0_gram22_right.bind (run row7225Orientation.signs 45 0x6052603232616130213032a665a3a653a253536250626032a2613261652121303210a6b7ba86a865a6536521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120) = box7225_0_gram26_run32 :=
  run_from_eq row7225Orientation.signs 32 13 0x6052603232616130213032a665a3a653a253536250626032a2613261652121303210a6b7ba86a865a6536521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120 box7225_0_gram26_run0_eq (box7225_0_gram26_run32_eq)

def box7225_0_gram26 : Tree 12 := .close 45 0x6052603232616130213032a665a3a653a253536250626032a2613261652121303210a6b7ba86a865a6536521b87021303210a6b7ba86b086a865a65365217680b87021703260516087306130a68580637063b062605265215120
private theorem box7225_0_gram26_checked : box7225_0_gram26.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram22_right = true :=
  Tree.checkToFrom_close_eq box7225_0_gram26_run (by decide +kernel)

def box7225_0_gram22 : Tree 12 := .split 2 0xa673a853 0 5 (131275420377241) box7225_0_gram23 box7225_0_gram26
private theorem box7225_0_gram22_checked : box7225_0_gram22.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram20_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram22_run box7225_0_gram22_left_eq box7225_0_gram22_right_eq box7225_0_gram23_checked box7225_0_gram26_checked

def box7225_0_gram20 : Tree 12 := .split 1 0x7563 3 10 (-61246738316794) box7225_0_gram21 box7225_0_gram22
private theorem box7225_0_gram20_checked : box7225_0_gram20.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram20_run box7225_0_gram20_left_eq box7225_0_gram20_right_eq box7225_0_gram21_checked box7225_0_gram22_checked

def box7225_0_gram6 : Tree 12 := .split 3 0x652151865120 3 5 (-61246738316794) box7225_0_gram7 box7225_0_gram20
private theorem box7225_0_gram6_checked : box7225_0_gram6.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram6_run box7225_0_gram6_left_eq box7225_0_gram6_right_eq box7225_0_gram7_checked box7225_0_gram20_checked

def box7225_0_gram4 : Tree 12 := .split 0 0x0 0 5 (92053572942797) box7225_0_gram5 box7225_0_gram6
private theorem box7225_0_gram4_checked : box7225_0_gram4.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram2_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram4_run box7225_0_gram4_left_eq box7225_0_gram4_right_eq box7225_0_gram5_checked box7225_0_gram6_checked

def box7225_0_gram2 : Tree 12 := .split 17 0x8261726121303210b286826565828261326121303210326121303210326121303210 3 10 (-108883598559678) box7225_0_gram3 box7225_0_gram4
private theorem box7225_0_gram2_checked : box7225_0_gram2.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box7225_0_gram2_run box7225_0_gram2_left_eq box7225_0_gram2_right_eq box7225_0_gram3_checked box7225_0_gram4_checked

def box7225_0_gram0 : Tree 12 := .split 8 0x21303210506232612130726332614031 3 5 (-108883598559678) box7225_0_gram1 box7225_0_gram2
private theorem box7225_0_gram0_checked : box7225_0_gram0.checkToFrom row7225Orientation.signs (fun _ => false) box7225_0_start = true :=
  Tree.checkToFrom_split_eq box7225_0_gram0_run box7225_0_gram0_left_eq box7225_0_gram0_right_eq box7225_0_gram1_checked box7225_0_gram2_checked

def box7225_0 : CoherenceTree 12 := .box box7225_0_gram0

theorem box7225_0_checked : box7225_0.withAngles row7225Pattern row7225Orientation.signs row7225Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row7225Pattern) (s := row7225Orientation.signs) (cuts := row7225Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box7225_0_gram0)
    box7225_0_start_eq box7225_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
