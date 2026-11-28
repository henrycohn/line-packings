module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 12271 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box12271_4_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row12271Pattern row12271Cuts (205265626766245, 205635062673177)))).map Grid.toRows)
private def box12271_4_start : Option (Grid 12) := box12271_4_startRows.map Grid.ofRows
private theorem box12271_4_start_eq : (some (angleStart row12271Pattern row12271Cuts (205265626766245, 205635062673177))) = box12271_4_start := by decide +kernel

private def box12271_4_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_start.bind (run row12271Orientation.signs 11 0xb285213082b5b285321082b5b2852130b3a882b5a083))).map Grid.toRows)
private def box12271_4_gram0_run0 : Option (Grid 12) := box12271_4_gram0_run0Rows.map Grid.ofRows
private theorem box12271_4_gram0_run0_eq : (box12271_4_start.bind (run row12271Orientation.signs 11 0xb285213082b5b285321082b5b2852130b3a882b5a083)) = box12271_4_gram0_run0 := by decide +kernel

private theorem box12271_4_gram0_run : box12271_4_start.bind (run row12271Orientation.signs 11 0xb285213082b5b285321082b5b2852130b3a882b5a083) = box12271_4_gram0_run0 :=
  box12271_4_gram0_run0_eq

private def box12271_4_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram0_run0 0 0 0 11 (12265847726584) false).map Grid.toRows)
private def box12271_4_gram0_left : Option (Grid 12) := box12271_4_gram0_leftRows.map Grid.ofRows
private theorem box12271_4_gram0_left_eq : splitChild? row12271Orientation.signs box12271_4_gram0_run0 0 0 0 11 (12265847726584) false = box12271_4_gram0_left := by decide +kernel

private def box12271_4_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram0_run0 0 0 0 11 (12265847726584) true).map Grid.toRows)
private def box12271_4_gram0_right : Option (Grid 12) := box12271_4_gram0_rightRows.map Grid.ofRows
private theorem box12271_4_gram0_right_eq : splitChild? row12271Orientation.signs box12271_4_gram0_run0 0 0 0 11 (12265847726584) true = box12271_4_gram0_right := by decide +kernel

private theorem box12271_4_gram1_run : box12271_4_gram0_left.bind (run row12271Orientation.signs 0 0x0) = box12271_4_gram0_left :=
  run_from_zero row12271Orientation.signs 0 box12271_4_gram0_left

private def box12271_4_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram0_left 0 0 0 11 (-84418759746712) false).map Grid.toRows)
private def box12271_4_gram1_left : Option (Grid 12) := box12271_4_gram1_leftRows.map Grid.ofRows
private theorem box12271_4_gram1_left_eq : splitChild? row12271Orientation.signs box12271_4_gram0_left 0 0 0 11 (-84418759746712) false = box12271_4_gram1_left := by decide +kernel

private def box12271_4_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram0_left 0 0 0 11 (-84418759746712) true).map Grid.toRows)
private def box12271_4_gram1_right : Option (Grid 12) := box12271_4_gram1_rightRows.map Grid.ofRows
private theorem box12271_4_gram1_right_eq : splitChild? row12271Orientation.signs box12271_4_gram0_left 0 0 0 11 (-84418759746712) true = box12271_4_gram1_right := by decide +kernel

private def box12271_4_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram1_left.bind (run row12271Orientation.signs 2 0xb380b180))).map Grid.toRows)
private def box12271_4_gram2_run0 : Option (Grid 12) := box12271_4_gram2_run0Rows.map Grid.ofRows
private theorem box12271_4_gram2_run0_eq : (box12271_4_gram1_left.bind (run row12271Orientation.signs 2 0xb380b180)) = box12271_4_gram2_run0 := by decide +kernel

private theorem box12271_4_gram2_run : box12271_4_gram1_left.bind (run row12271Orientation.signs 2 0xb380b180) = box12271_4_gram2_run0 :=
  box12271_4_gram2_run0_eq

private def box12271_4_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram2_run0 0 0 3 11 (-142073457136851) false).map Grid.toRows)
private def box12271_4_gram2_left : Option (Grid 12) := box12271_4_gram2_leftRows.map Grid.ofRows
private theorem box12271_4_gram2_left_eq : splitChild? row12271Orientation.signs box12271_4_gram2_run0 0 0 3 11 (-142073457136851) false = box12271_4_gram2_left := by decide +kernel

private def box12271_4_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram2_run0 0 0 3 11 (-142073457136851) true).map Grid.toRows)
private def box12271_4_gram2_right : Option (Grid 12) := box12271_4_gram2_rightRows.map Grid.ofRows
private theorem box12271_4_gram2_right_eq : splitChild? row12271Orientation.signs box12271_4_gram2_run0 0 0 3 11 (-142073457136851) true = box12271_4_gram2_right := by decide +kernel

private def box12271_4_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram2_left.bind (run row12271Orientation.signs 5 0x8753b13087b3b183b073))).map Grid.toRows)
private def box12271_4_gram3_run0 : Option (Grid 12) := box12271_4_gram3_run0Rows.map Grid.ofRows
private theorem box12271_4_gram3_run0_eq : (box12271_4_gram2_left.bind (run row12271Orientation.signs 5 0x8753b13087b3b183b073)) = box12271_4_gram3_run0 := by decide +kernel

private theorem box12271_4_gram3_run : box12271_4_gram2_left.bind (run row12271Orientation.signs 5 0x8753b13087b3b183b073) = box12271_4_gram3_run0 :=
  box12271_4_gram3_run0_eq

private def box12271_4_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram3_run0 0 0 0 11 (-125424032605221) false).map Grid.toRows)
private def box12271_4_gram3_left : Option (Grid 12) := box12271_4_gram3_leftRows.map Grid.ofRows
private theorem box12271_4_gram3_left_eq : splitChild? row12271Orientation.signs box12271_4_gram3_run0 0 0 0 11 (-125424032605221) false = box12271_4_gram3_left := by decide +kernel

private def box12271_4_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram3_run0 0 0 0 11 (-125424032605221) true).map Grid.toRows)
private def box12271_4_gram3_right : Option (Grid 12) := box12271_4_gram3_rightRows.map Grid.ofRows
private theorem box12271_4_gram3_right_eq : splitChild? row12271Orientation.signs box12271_4_gram3_run0 0 0 0 11 (-125424032605221) true = box12271_4_gram3_right := by decide +kernel

private def box12271_4_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210))).map Grid.toRows)
private def box12271_4_gram4_run0 : Option (Grid 12) := box12271_4_gram4_run0Rows.map Grid.ofRows
private theorem box12271_4_gram4_run0_eq : (box12271_4_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210)) = box12271_4_gram4_run0 := by decide +kernel

private theorem box12271_4_gram4_run : box12271_4_gram3_left.bind (run row12271Orientation.signs 4 0xb073705350b2b210) = box12271_4_gram4_run0 :=
  box12271_4_gram4_run0_eq

def box12271_4_gram4 : Tree 12 := .close 4 0xb073705350b2b210
private theorem box12271_4_gram4_checked : box12271_4_gram4.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram3_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram4_run (by decide +kernel)

private def box12271_4_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130))).map Grid.toRows)
private def box12271_4_gram5_run0 : Option (Grid 12) := box12271_4_gram5_run0Rows.map Grid.ofRows
private theorem box12271_4_gram5_run0_eq : (box12271_4_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130)) = box12271_4_gram5_run0 := by decide +kernel

private theorem box12271_4_gram5_run : box12271_4_gram3_right.bind (run row12271Orientation.signs 3 0x50b2b210b130) = box12271_4_gram5_run0 :=
  box12271_4_gram5_run0_eq

private def box12271_4_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram5_run0 0 0 3 11 (-173854259905014) false).map Grid.toRows)
private def box12271_4_gram5_left : Option (Grid 12) := box12271_4_gram5_leftRows.map Grid.ofRows
private theorem box12271_4_gram5_left_eq : splitChild? row12271Orientation.signs box12271_4_gram5_run0 0 0 3 11 (-173854259905014) false = box12271_4_gram5_left := by decide +kernel

private def box12271_4_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram5_run0 0 0 3 11 (-173854259905014) true).map Grid.toRows)
private def box12271_4_gram5_right : Option (Grid 12) := box12271_4_gram5_rightRows.map Grid.ofRows
private theorem box12271_4_gram5_right_eq : splitChild? row12271Orientation.signs box12271_4_gram5_run0 0 0 3 11 (-173854259905014) true = box12271_4_gram5_right := by decide +kernel

private def box12271_4_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram5_left.bind (run row12271Orientation.signs 3 0xb073708587b3))).map Grid.toRows)
private def box12271_4_gram6_run0 : Option (Grid 12) := box12271_4_gram6_run0Rows.map Grid.ofRows
private theorem box12271_4_gram6_run0_eq : (box12271_4_gram5_left.bind (run row12271Orientation.signs 3 0xb073708587b3)) = box12271_4_gram6_run0 := by decide +kernel

private theorem box12271_4_gram6_run : box12271_4_gram5_left.bind (run row12271Orientation.signs 3 0xb073708587b3) = box12271_4_gram6_run0 :=
  box12271_4_gram6_run0_eq

def box12271_4_gram6 : Tree 12 := .close 3 0xb073708587b3
private theorem box12271_4_gram6_checked : box12271_4_gram6.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram5_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram6_run (by decide +kernel)

private def box12271_4_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram5_right.bind (run row12271Orientation.signs 7 0x7085807587b370b3708181b0b130))).map Grid.toRows)
private def box12271_4_gram7_run0 : Option (Grid 12) := box12271_4_gram7_run0Rows.map Grid.ofRows
private theorem box12271_4_gram7_run0_eq : (box12271_4_gram5_right.bind (run row12271Orientation.signs 7 0x7085807587b370b3708181b0b130)) = box12271_4_gram7_run0 := by decide +kernel

private theorem box12271_4_gram7_run : box12271_4_gram5_right.bind (run row12271Orientation.signs 7 0x7085807587b370b3708181b0b130) = box12271_4_gram7_run0 :=
  box12271_4_gram7_run0_eq

def box12271_4_gram7 : Tree 12 := .close 7 0x7085807587b370b3708181b0b130
private theorem box12271_4_gram7_checked : box12271_4_gram7.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram5_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram7_run (by decide +kernel)

def box12271_4_gram5 : Tree 12 := .split 3 0x50b2b210b130 3 11 (-173854259905014) box12271_4_gram6 box12271_4_gram7
private theorem box12271_4_gram5_checked : box12271_4_gram5.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram3_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram5_run box12271_4_gram5_left_eq box12271_4_gram5_right_eq box12271_4_gram6_checked box12271_4_gram7_checked

def box12271_4_gram3 : Tree 12 := .split 5 0x8753b13087b3b183b073 0 11 (-125424032605221) box12271_4_gram4 box12271_4_gram5
private theorem box12271_4_gram3_checked : box12271_4_gram3.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram2_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram3_run box12271_4_gram3_left_eq box12271_4_gram3_right_eq box12271_4_gram4_checked box12271_4_gram5_checked

private def box12271_4_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram2_right.bind (run row12271Orientation.signs 25 0x705370515130512053b850a350b2a04151b02130b320b2103210a3b7a1b7a0b5a5b321b0b380b13053b850b8a3b7b083b173))).map Grid.toRows)
private def box12271_4_gram8_run0 : Option (Grid 12) := box12271_4_gram8_run0Rows.map Grid.ofRows
private theorem box12271_4_gram8_run0_eq : (box12271_4_gram2_right.bind (run row12271Orientation.signs 25 0x705370515130512053b850a350b2a04151b02130b320b2103210a3b7a1b7a0b5a5b321b0b380b13053b850b8a3b7b083b173)) = box12271_4_gram8_run0 := by decide +kernel

private theorem box12271_4_gram8_run : box12271_4_gram2_right.bind (run row12271Orientation.signs 25 0x705370515130512053b850a350b2a04151b02130b320b2103210a3b7a1b7a0b5a5b321b0b380b13053b850b8a3b7b083b173) = box12271_4_gram8_run0 :=
  box12271_4_gram8_run0_eq

def box12271_4_gram8 : Tree 12 := .close 25 0x705370515130512053b850a350b2a04151b02130b320b2103210a3b7a1b7a0b5a5b321b0b380b13053b850b8a3b7b083b173
private theorem box12271_4_gram8_checked : box12271_4_gram8.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram2_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram8_run (by decide +kernel)

def box12271_4_gram2 : Tree 12 := .split 2 0xb380b180 3 11 (-142073457136851) box12271_4_gram3 box12271_4_gram8
private theorem box12271_4_gram2_checked : box12271_4_gram2.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram1_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram2_run box12271_4_gram2_left_eq box12271_4_gram2_right_eq box12271_4_gram3_checked box12271_4_gram8_checked

private theorem box12271_4_gram9_run : box12271_4_gram1_right.bind (run row12271Orientation.signs 0 0x0) = box12271_4_gram1_right :=
  run_from_zero row12271Orientation.signs 0 box12271_4_gram1_right

private def box12271_4_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram1_right 0 0 3 11 (-126825762067799) false).map Grid.toRows)
private def box12271_4_gram9_left : Option (Grid 12) := box12271_4_gram9_leftRows.map Grid.ofRows
private theorem box12271_4_gram9_left_eq : splitChild? row12271Orientation.signs box12271_4_gram1_right 0 0 3 11 (-126825762067799) false = box12271_4_gram9_left := by decide +kernel

private def box12271_4_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram1_right 0 0 3 11 (-126825762067799) true).map Grid.toRows)
private def box12271_4_gram9_right : Option (Grid 12) := box12271_4_gram9_rightRows.map Grid.ofRows
private theorem box12271_4_gram9_right_eq : splitChild? row12271Orientation.signs box12271_4_gram1_right 0 0 3 11 (-126825762067799) true = box12271_4_gram9_right := by decide +kernel

private def box12271_4_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram9_left.bind (run row12271Orientation.signs 1 0x8753))).map Grid.toRows)
private def box12271_4_gram10_run0 : Option (Grid 12) := box12271_4_gram10_run0Rows.map Grid.ofRows
private theorem box12271_4_gram10_run0_eq : (box12271_4_gram9_left.bind (run row12271Orientation.signs 1 0x8753)) = box12271_4_gram10_run0 := by decide +kernel

private theorem box12271_4_gram10_run : box12271_4_gram9_left.bind (run row12271Orientation.signs 1 0x8753) = box12271_4_gram10_run0 :=
  box12271_4_gram10_run0_eq

private def box12271_4_gram10_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram10_run0 0 0 0 11 (-36076456010064) false).map Grid.toRows)
private def box12271_4_gram10_left : Option (Grid 12) := box12271_4_gram10_leftRows.map Grid.ofRows
private theorem box12271_4_gram10_left_eq : splitChild? row12271Orientation.signs box12271_4_gram10_run0 0 0 0 11 (-36076456010064) false = box12271_4_gram10_left := by decide +kernel

private def box12271_4_gram10_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram10_run0 0 0 0 11 (-36076456010064) true).map Grid.toRows)
private def box12271_4_gram10_right : Option (Grid 12) := box12271_4_gram10_rightRows.map Grid.ofRows
private theorem box12271_4_gram10_right_eq : splitChild? row12271Orientation.signs box12271_4_gram10_run0 0 0 0 11 (-36076456010064) true = box12271_4_gram10_right := by decide +kernel

private def box12271_4_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram10_left.bind (run row12271Orientation.signs 6 0x50b2b25050b2b25050b850b2))).map Grid.toRows)
private def box12271_4_gram11_run0 : Option (Grid 12) := box12271_4_gram11_run0Rows.map Grid.ofRows
private theorem box12271_4_gram11_run0_eq : (box12271_4_gram10_left.bind (run row12271Orientation.signs 6 0x50b2b25050b2b25050b850b2)) = box12271_4_gram11_run0 := by decide +kernel

private theorem box12271_4_gram11_run : box12271_4_gram10_left.bind (run row12271Orientation.signs 6 0x50b2b25050b2b25050b850b2) = box12271_4_gram11_run0 :=
  box12271_4_gram11_run0_eq

private def box12271_4_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram11_run0 0 0 3 11 (-166230412370488) false).map Grid.toRows)
private def box12271_4_gram11_left : Option (Grid 12) := box12271_4_gram11_leftRows.map Grid.ofRows
private theorem box12271_4_gram11_left_eq : splitChild? row12271Orientation.signs box12271_4_gram11_run0 0 0 3 11 (-166230412370488) false = box12271_4_gram11_left := by decide +kernel

private def box12271_4_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram11_run0 0 0 3 11 (-166230412370488) true).map Grid.toRows)
private def box12271_4_gram11_right : Option (Grid 12) := box12271_4_gram11_rightRows.map Grid.ofRows
private theorem box12271_4_gram11_right_eq : splitChild? row12271Orientation.signs box12271_4_gram11_run0 0 0 3 11 (-166230412370488) true = box12271_4_gram11_right := by decide +kernel

private def box12271_4_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram11_left.bind (run row12271Orientation.signs 19 0x20b882b5b28580a3a073705350b282b0b25070b3b052a041a1838173507353b870b8a3b787b3))).map Grid.toRows)
private def box12271_4_gram12_run0 : Option (Grid 12) := box12271_4_gram12_run0Rows.map Grid.ofRows
private theorem box12271_4_gram12_run0_eq : (box12271_4_gram11_left.bind (run row12271Orientation.signs 19 0x20b882b5b28580a3a073705350b282b0b25070b3b052a041a1838173507353b870b8a3b787b3)) = box12271_4_gram12_run0 := by decide +kernel

private theorem box12271_4_gram12_run : box12271_4_gram11_left.bind (run row12271Orientation.signs 19 0x20b882b5b28580a3a073705350b282b0b25070b3b052a041a1838173507353b870b8a3b787b3) = box12271_4_gram12_run0 :=
  box12271_4_gram12_run0_eq

def box12271_4_gram12 : Tree 12 := .close 19 0x20b882b5b28580a3a073705350b282b0b25070b3b052a041a1838173507353b870b8a3b787b3
private theorem box12271_4_gram12_checked : box12271_4_gram12.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram11_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram12_run (by decide +kernel)

private def box12271_4_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram11_right.bind (run row12271Orientation.signs 10 0x80b787b5b073807387537053753053b870b887b3))).map Grid.toRows)
private def box12271_4_gram13_run0 : Option (Grid 12) := box12271_4_gram13_run0Rows.map Grid.ofRows
private theorem box12271_4_gram13_run0_eq : (box12271_4_gram11_right.bind (run row12271Orientation.signs 10 0x80b787b5b073807387537053753053b870b887b3)) = box12271_4_gram13_run0 := by decide +kernel

private theorem box12271_4_gram13_run : box12271_4_gram11_right.bind (run row12271Orientation.signs 10 0x80b787b5b073807387537053753053b870b887b3) = box12271_4_gram13_run0 :=
  box12271_4_gram13_run0_eq

def box12271_4_gram13 : Tree 12 := .close 10 0x80b787b5b073807387537053753053b870b887b3
private theorem box12271_4_gram13_checked : box12271_4_gram13.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram11_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram13_run (by decide +kernel)

def box12271_4_gram11 : Tree 12 := .split 6 0x50b2b25050b2b25050b850b2 3 11 (-166230412370488) box12271_4_gram12 box12271_4_gram13
private theorem box12271_4_gram11_checked : box12271_4_gram11.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram10_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram11_run box12271_4_gram11_left_eq box12271_4_gram11_right_eq box12271_4_gram12_checked box12271_4_gram13_checked

private def box12271_4_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8))).map Grid.toRows)
private def box12271_4_gram14_run0 : Option (Grid 12) := box12271_4_gram14_run0Rows.map Grid.ofRows
private theorem box12271_4_gram14_run0_eq : (box12271_4_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8)) = box12271_4_gram14_run0 := by decide +kernel

private theorem box12271_4_gram14_run : box12271_4_gram10_right.bind (run row12271Orientation.signs 4 0x82b5b25050b250b8) = box12271_4_gram14_run0 :=
  box12271_4_gram14_run0_eq

private def box12271_4_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram14_run0 0 0 3 11 (-166230412370488) false).map Grid.toRows)
private def box12271_4_gram14_left : Option (Grid 12) := box12271_4_gram14_leftRows.map Grid.ofRows
private theorem box12271_4_gram14_left_eq : splitChild? row12271Orientation.signs box12271_4_gram14_run0 0 0 3 11 (-166230412370488) false = box12271_4_gram14_left := by decide +kernel

private def box12271_4_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram14_run0 0 0 3 11 (-166230412370488) true).map Grid.toRows)
private def box12271_4_gram14_right : Option (Grid 12) := box12271_4_gram14_rightRows.map Grid.ofRows
private theorem box12271_4_gram14_right_eq : splitChild? row12271Orientation.signs box12271_4_gram14_run0 0 0 3 11 (-166230412370488) true = box12271_4_gram14_right := by decide +kernel

private def box12271_4_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram14_left.bind (run row12271Orientation.signs 3 0xb183817387b3))).map Grid.toRows)
private def box12271_4_gram15_run0 : Option (Grid 12) := box12271_4_gram15_run0Rows.map Grid.ofRows
private theorem box12271_4_gram15_run0_eq : (box12271_4_gram14_left.bind (run row12271Orientation.signs 3 0xb183817387b3)) = box12271_4_gram15_run0 := by decide +kernel

private theorem box12271_4_gram15_run : box12271_4_gram14_left.bind (run row12271Orientation.signs 3 0xb183817387b3) = box12271_4_gram15_run0 :=
  box12271_4_gram15_run0_eq

private def box12271_4_gram15_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram15_run0 0 0 0 11 (-11905304141740) false).map Grid.toRows)
private def box12271_4_gram15_left : Option (Grid 12) := box12271_4_gram15_leftRows.map Grid.ofRows
private theorem box12271_4_gram15_left_eq : splitChild? row12271Orientation.signs box12271_4_gram15_run0 0 0 0 11 (-11905304141740) false = box12271_4_gram15_left := by decide +kernel

private def box12271_4_gram15_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram15_run0 0 0 0 11 (-11905304141740) true).map Grid.toRows)
private def box12271_4_gram15_right : Option (Grid 12) := box12271_4_gram15_rightRows.map Grid.ofRows
private theorem box12271_4_gram15_right_eq : splitChild? row12271Orientation.signs box12271_4_gram15_run0 0 0 0 11 (-11905304141740) true = box12271_4_gram15_right := by decide +kernel

private def box12271_4_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram15_left.bind (run row12271Orientation.signs 9 0x312021b932b892b682b5b28582b0b250b130))).map Grid.toRows)
private def box12271_4_gram16_run0 : Option (Grid 12) := box12271_4_gram16_run0Rows.map Grid.ofRows
private theorem box12271_4_gram16_run0_eq : (box12271_4_gram15_left.bind (run row12271Orientation.signs 9 0x312021b932b892b682b5b28582b0b250b130)) = box12271_4_gram16_run0 := by decide +kernel

private theorem box12271_4_gram16_run : box12271_4_gram15_left.bind (run row12271Orientation.signs 9 0x312021b932b892b682b5b28582b0b250b130) = box12271_4_gram16_run0 :=
  box12271_4_gram16_run0_eq

def box12271_4_gram16 : Tree 12 := .close 9 0x312021b932b892b682b5b28582b0b250b130
private theorem box12271_4_gram16_checked : box12271_4_gram16.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram15_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram16_run (by decide +kernel)

private def box12271_4_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram15_right.bind (run row12271Orientation.signs 12 0x321021b932b892b682b5b285b18382b081b021b0b250b130))).map Grid.toRows)
private def box12271_4_gram17_run0 : Option (Grid 12) := box12271_4_gram17_run0Rows.map Grid.ofRows
private theorem box12271_4_gram17_run0_eq : (box12271_4_gram15_right.bind (run row12271Orientation.signs 12 0x321021b932b892b682b5b285b18382b081b021b0b250b130)) = box12271_4_gram17_run0 := by decide +kernel

private theorem box12271_4_gram17_run : box12271_4_gram15_right.bind (run row12271Orientation.signs 12 0x321021b932b892b682b5b285b18382b081b021b0b250b130) = box12271_4_gram17_run0 :=
  box12271_4_gram17_run0_eq

def box12271_4_gram17 : Tree 12 := .close 12 0x321021b932b892b682b5b285b18382b081b021b0b250b130
private theorem box12271_4_gram17_checked : box12271_4_gram17.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram15_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram17_run (by decide +kernel)

def box12271_4_gram15 : Tree 12 := .split 3 0xb183817387b3 0 11 (-11905304141740) box12271_4_gram16 box12271_4_gram17
private theorem box12271_4_gram15_checked : box12271_4_gram15.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram14_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram15_run box12271_4_gram15_left_eq box12271_4_gram15_right_eq box12271_4_gram16_checked box12271_4_gram17_checked

private def box12271_4_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram14_right.bind (run row12271Orientation.signs 28 0xb06363b260b2b052b632503232b06380321032b882b5b28560b286b082b0213032b882b5b28560b2605282b0b250507370b8875353b863b7))).map Grid.toRows)
private def box12271_4_gram18_run0 : Option (Grid 12) := box12271_4_gram18_run0Rows.map Grid.ofRows
private theorem box12271_4_gram18_run0_eq : (box12271_4_gram14_right.bind (run row12271Orientation.signs 28 0xb06363b260b2b052b632503232b06380321032b882b5b28560b286b082b0213032b882b5b28560b2605282b0b250507370b8875353b863b7)) = box12271_4_gram18_run0 := by decide +kernel

private theorem box12271_4_gram18_run : box12271_4_gram14_right.bind (run row12271Orientation.signs 28 0xb06363b260b2b052b632503232b06380321032b882b5b28560b286b082b0213032b882b5b28560b2605282b0b250507370b8875353b863b7) = box12271_4_gram18_run0 :=
  box12271_4_gram18_run0_eq

def box12271_4_gram18 : Tree 12 := .close 28 0xb06363b260b2b052b632503232b06380321032b882b5b28560b286b082b0213032b882b5b28560b2605282b0b250507370b8875353b863b7
private theorem box12271_4_gram18_checked : box12271_4_gram18.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram14_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram18_run (by decide +kernel)

def box12271_4_gram14 : Tree 12 := .split 4 0x82b5b25050b250b8 3 11 (-166230412370488) box12271_4_gram15 box12271_4_gram18
private theorem box12271_4_gram14_checked : box12271_4_gram14.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram10_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram14_run box12271_4_gram14_left_eq box12271_4_gram14_right_eq box12271_4_gram15_checked box12271_4_gram18_checked

def box12271_4_gram10 : Tree 12 := .split 1 0x8753 0 11 (-36076456010064) box12271_4_gram11 box12271_4_gram14
private theorem box12271_4_gram10_checked : box12271_4_gram10.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram9_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram10_run box12271_4_gram10_left_eq box12271_4_gram10_right_eq box12271_4_gram11_checked box12271_4_gram14_checked

private def box12271_4_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram9_right.bind (run row12271Orientation.signs 10 0xb630605260b365736073507363b870b863b787b3))).map Grid.toRows)
private def box12271_4_gram19_run0 : Option (Grid 12) := box12271_4_gram19_run0Rows.map Grid.ofRows
private theorem box12271_4_gram19_run0_eq : (box12271_4_gram9_right.bind (run row12271Orientation.signs 10 0xb630605260b365736073507363b870b863b787b3)) = box12271_4_gram19_run0 := by decide +kernel

private theorem box12271_4_gram19_run : box12271_4_gram9_right.bind (run row12271Orientation.signs 10 0xb630605260b365736073507363b870b863b787b3) = box12271_4_gram19_run0 :=
  box12271_4_gram19_run0_eq

def box12271_4_gram19 : Tree 12 := .close 10 0xb630605260b365736073507363b870b863b787b3
private theorem box12271_4_gram19_checked : box12271_4_gram19.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram9_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram19_run (by decide +kernel)

def box12271_4_gram9 : Tree 12 := .split 0 0x0 3 11 (-126825762067799) box12271_4_gram10 box12271_4_gram19
private theorem box12271_4_gram9_checked : box12271_4_gram9.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram1_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram9_run box12271_4_gram9_left_eq box12271_4_gram9_right_eq box12271_4_gram10_checked box12271_4_gram19_checked

def box12271_4_gram1 : Tree 12 := .split 0 0x0 0 11 (-84418759746712) box12271_4_gram2 box12271_4_gram9
private theorem box12271_4_gram1_checked : box12271_4_gram1.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram0_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram1_run box12271_4_gram1_left_eq box12271_4_gram1_right_eq box12271_4_gram2_checked box12271_4_gram9_checked

private theorem box12271_4_gram20_run : box12271_4_gram0_right.bind (run row12271Orientation.signs 0 0x0) = box12271_4_gram0_right :=
  run_from_zero row12271Orientation.signs 0 box12271_4_gram0_right

private def box12271_4_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram0_right 0 0 0 11 (108950455199880) false).map Grid.toRows)
private def box12271_4_gram20_left : Option (Grid 12) := box12271_4_gram20_leftRows.map Grid.ofRows
private theorem box12271_4_gram20_left_eq : splitChild? row12271Orientation.signs box12271_4_gram0_right 0 0 0 11 (108950455199880) false = box12271_4_gram20_left := by decide +kernel

private def box12271_4_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram0_right 0 0 0 11 (108950455199880) true).map Grid.toRows)
private def box12271_4_gram20_right : Option (Grid 12) := box12271_4_gram20_rightRows.map Grid.ofRows
private theorem box12271_4_gram20_right_eq : splitChild? row12271Orientation.signs box12271_4_gram0_right 0 0 0 11 (108950455199880) true = box12271_4_gram20_right := by decide +kernel

private theorem box12271_4_gram21_run : box12271_4_gram20_left.bind (run row12271Orientation.signs 0 0x0) = box12271_4_gram20_left :=
  run_from_zero row12271Orientation.signs 0 box12271_4_gram20_left

private def box12271_4_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram20_left 0 0 3 11 (-126825762067799) false).map Grid.toRows)
private def box12271_4_gram21_left : Option (Grid 12) := box12271_4_gram21_leftRows.map Grid.ofRows
private theorem box12271_4_gram21_left_eq : splitChild? row12271Orientation.signs box12271_4_gram20_left 0 0 3 11 (-126825762067799) false = box12271_4_gram21_left := by decide +kernel

private def box12271_4_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram20_left 0 0 3 11 (-126825762067799) true).map Grid.toRows)
private def box12271_4_gram21_right : Option (Grid 12) := box12271_4_gram21_rightRows.map Grid.ofRows
private theorem box12271_4_gram21_right_eq : splitChild? row12271Orientation.signs box12271_4_gram20_left 0 0 3 11 (-126825762067799) true = box12271_4_gram21_right := by decide +kernel

private theorem box12271_4_gram22_run : box12271_4_gram21_left.bind (run row12271Orientation.signs 0 0x0) = box12271_4_gram21_left :=
  run_from_zero row12271Orientation.signs 0 box12271_4_gram21_left

private def box12271_4_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram21_left 0 0 0 11 (60608151463232) false).map Grid.toRows)
private def box12271_4_gram22_left : Option (Grid 12) := box12271_4_gram22_leftRows.map Grid.ofRows
private theorem box12271_4_gram22_left_eq : splitChild? row12271Orientation.signs box12271_4_gram21_left 0 0 0 11 (60608151463232) false = box12271_4_gram22_left := by decide +kernel

private def box12271_4_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram21_left 0 0 0 11 (60608151463232) true).map Grid.toRows)
private def box12271_4_gram22_right : Option (Grid 12) := box12271_4_gram22_rightRows.map Grid.ofRows
private theorem box12271_4_gram22_right_eq : splitChild? row12271Orientation.signs box12271_4_gram21_left 0 0 0 11 (60608151463232) true = box12271_4_gram22_right := by decide +kernel

private theorem box12271_4_gram23_run : box12271_4_gram22_left.bind (run row12271Orientation.signs 0 0x0) = box12271_4_gram22_left :=
  run_from_zero row12271Orientation.signs 0 box12271_4_gram22_left

private def box12271_4_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram22_left 0 0 3 11 (-166230412370488) false).map Grid.toRows)
private def box12271_4_gram23_left : Option (Grid 12) := box12271_4_gram23_leftRows.map Grid.ofRows
private theorem box12271_4_gram23_left_eq : splitChild? row12271Orientation.signs box12271_4_gram22_left 0 0 3 11 (-166230412370488) false = box12271_4_gram23_left := by decide +kernel

private def box12271_4_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram22_left 0 0 3 11 (-166230412370488) true).map Grid.toRows)
private def box12271_4_gram23_right : Option (Grid 12) := box12271_4_gram23_rightRows.map Grid.ofRows
private theorem box12271_4_gram23_right_eq : splitChild? row12271Orientation.signs box12271_4_gram22_left 0 0 3 11 (-166230412370488) true = box12271_4_gram23_right := by decide +kernel

private def box12271_4_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram23_left.bind (run row12271Orientation.signs 3 0x8173a3b787b3))).map Grid.toRows)
private def box12271_4_gram24_run0 : Option (Grid 12) := box12271_4_gram24_run0Rows.map Grid.ofRows
private theorem box12271_4_gram24_run0_eq : (box12271_4_gram23_left.bind (run row12271Orientation.signs 3 0x8173a3b787b3)) = box12271_4_gram24_run0 := by decide +kernel

private theorem box12271_4_gram24_run : box12271_4_gram23_left.bind (run row12271Orientation.signs 3 0x8173a3b787b3) = box12271_4_gram24_run0 :=
  box12271_4_gram24_run0_eq

private def box12271_4_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram24_run0 0 0 0 11 (36436999594908) false).map Grid.toRows)
private def box12271_4_gram24_left : Option (Grid 12) := box12271_4_gram24_leftRows.map Grid.ofRows
private theorem box12271_4_gram24_left_eq : splitChild? row12271Orientation.signs box12271_4_gram24_run0 0 0 0 11 (36436999594908) false = box12271_4_gram24_left := by decide +kernel

private def box12271_4_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram24_run0 0 0 0 11 (36436999594908) true).map Grid.toRows)
private def box12271_4_gram24_right : Option (Grid 12) := box12271_4_gram24_rightRows.map Grid.ofRows
private theorem box12271_4_gram24_right_eq : splitChild? row12271Orientation.signs box12271_4_gram24_run0 0 0 0 11 (36436999594908) true = box12271_4_gram24_right := by decide +kernel

private def box12271_4_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram24_left.bind (run row12271Orientation.signs 18 0x21b992b6b285b1a491a4a18391b282b081b021b0b12082b5b28582b0b25050b850b2b130))).map Grid.toRows)
private def box12271_4_gram25_run0 : Option (Grid 12) := box12271_4_gram25_run0Rows.map Grid.ofRows
private theorem box12271_4_gram25_run0_eq : (box12271_4_gram24_left.bind (run row12271Orientation.signs 18 0x21b992b6b285b1a491a4a18391b282b081b021b0b12082b5b28582b0b25050b850b2b130)) = box12271_4_gram25_run0 := by decide +kernel

private theorem box12271_4_gram25_run : box12271_4_gram24_left.bind (run row12271Orientation.signs 18 0x21b992b6b285b1a491a4a18391b282b081b021b0b12082b5b28582b0b25050b850b2b130) = box12271_4_gram25_run0 :=
  box12271_4_gram25_run0_eq

def box12271_4_gram25 : Tree 12 := .close 18 0x21b992b6b285b1a491a4a18391b282b081b021b0b12082b5b28582b0b25050b850b2b130
private theorem box12271_4_gram25_checked : box12271_4_gram25.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram24_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram25_run (by decide +kernel)

private def box12271_4_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram24_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_4_gram26_run0 : Option (Grid 12) := box12271_4_gram26_run0Rows.map Grid.ofRows
private theorem box12271_4_gram26_run0_eq : (box12271_4_gram24_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_4_gram26_run0 := by decide +kernel

private theorem box12271_4_gram26_run : box12271_4_gram24_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_4_gram26_run0 :=
  box12271_4_gram26_run0_eq

def box12271_4_gram26 : Tree 12 := .close 1 0xb130
private theorem box12271_4_gram26_checked : box12271_4_gram26.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram24_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram26_run (by decide +kernel)

def box12271_4_gram24 : Tree 12 := .split 3 0x8173a3b787b3 0 11 (36436999594908) box12271_4_gram25 box12271_4_gram26
private theorem box12271_4_gram24_checked : box12271_4_gram24.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram23_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram24_run box12271_4_gram24_left_eq box12271_4_gram24_right_eq box12271_4_gram25_checked box12271_4_gram26_checked

private def box12271_4_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram23_right.bind (run row12271Orientation.signs 3 0x875353b8a3b7))).map Grid.toRows)
private def box12271_4_gram27_run0 : Option (Grid 12) := box12271_4_gram27_run0Rows.map Grid.ofRows
private theorem box12271_4_gram27_run0_eq : (box12271_4_gram23_right.bind (run row12271Orientation.signs 3 0x875353b8a3b7)) = box12271_4_gram27_run0 := by decide +kernel

private theorem box12271_4_gram27_run : box12271_4_gram23_right.bind (run row12271Orientation.signs 3 0x875353b8a3b7) = box12271_4_gram27_run0 :=
  box12271_4_gram27_run0_eq

private def box12271_4_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram27_run0 0 0 0 11 (36436999594908) false).map Grid.toRows)
private def box12271_4_gram27_left : Option (Grid 12) := box12271_4_gram27_leftRows.map Grid.ofRows
private theorem box12271_4_gram27_left_eq : splitChild? row12271Orientation.signs box12271_4_gram27_run0 0 0 0 11 (36436999594908) false = box12271_4_gram27_left := by decide +kernel

private def box12271_4_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram27_run0 0 0 0 11 (36436999594908) true).map Grid.toRows)
private def box12271_4_gram27_right : Option (Grid 12) := box12271_4_gram27_rightRows.map Grid.ofRows
private theorem box12271_4_gram27_right_eq : splitChild? row12271Orientation.signs box12271_4_gram27_run0 0 0 0 11 (36436999594908) true = box12271_4_gram27_right := by decide +kernel

private def box12271_4_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram27_left.bind (run row12271Orientation.signs 26 0xa194a983a18393b291b281b2b1922130321032b892b682b5b28592b182b02130b120321032b882b5b28582b0b25050b850b2b130))).map Grid.toRows)
private def box12271_4_gram28_run0 : Option (Grid 12) := box12271_4_gram28_run0Rows.map Grid.ofRows
private theorem box12271_4_gram28_run0_eq : (box12271_4_gram27_left.bind (run row12271Orientation.signs 26 0xa194a983a18393b291b281b2b1922130321032b892b682b5b28592b182b02130b120321032b882b5b28582b0b25050b850b2b130)) = box12271_4_gram28_run0 := by decide +kernel

private theorem box12271_4_gram28_run : box12271_4_gram27_left.bind (run row12271Orientation.signs 26 0xa194a983a18393b291b281b2b1922130321032b892b682b5b28592b182b02130b120321032b882b5b28582b0b25050b850b2b130) = box12271_4_gram28_run0 :=
  box12271_4_gram28_run0_eq

def box12271_4_gram28 : Tree 12 := .close 26 0xa194a983a18393b291b281b2b1922130321032b892b682b5b28592b182b02130b120321032b882b5b28582b0b25050b850b2b130
private theorem box12271_4_gram28_checked : box12271_4_gram28.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram27_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram28_run (by decide +kernel)

private def box12271_4_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram27_right.bind (run row12271Orientation.signs 4 0x90b850b8b130b120))).map Grid.toRows)
private def box12271_4_gram29_run0 : Option (Grid 12) := box12271_4_gram29_run0Rows.map Grid.ofRows
private theorem box12271_4_gram29_run0_eq : (box12271_4_gram27_right.bind (run row12271Orientation.signs 4 0x90b850b8b130b120)) = box12271_4_gram29_run0 := by decide +kernel

private theorem box12271_4_gram29_run : box12271_4_gram27_right.bind (run row12271Orientation.signs 4 0x90b850b8b130b120) = box12271_4_gram29_run0 :=
  box12271_4_gram29_run0_eq

private def box12271_4_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram29_run0 0 0 3 11 (-146528087219144) false).map Grid.toRows)
private def box12271_4_gram29_left : Option (Grid 12) := box12271_4_gram29_leftRows.map Grid.ofRows
private theorem box12271_4_gram29_left_eq : splitChild? row12271Orientation.signs box12271_4_gram29_run0 0 0 3 11 (-146528087219144) false = box12271_4_gram29_left := by decide +kernel

private def box12271_4_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram29_run0 0 0 3 11 (-146528087219144) true).map Grid.toRows)
private def box12271_4_gram29_right : Option (Grid 12) := box12271_4_gram29_rightRows.map Grid.ofRows
private theorem box12271_4_gram29_right_eq : splitChild? row12271Orientation.signs box12271_4_gram29_run0 0 0 3 11 (-146528087219144) true = box12271_4_gram29_right := by decide +kernel

private def box12271_4_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram29_left.bind (run row12271Orientation.signs 32 0xb296b28582a3a25392b1b251a2b051b021b0321082b5b285b1a491a482a3a1835073a2b081b021b05120321075b8a8b7b1a4a183a08370838073875321b0817053b8a8b7a3b787b3a5b3a0b370b3b130))).map Grid.toRows)
private def box12271_4_gram30_run0 : Option (Grid 12) := box12271_4_gram30_run0Rows.map Grid.ofRows
private theorem box12271_4_gram30_run0_eq : (box12271_4_gram29_left.bind (run row12271Orientation.signs 32 0xb296b28582a3a25392b1b251a2b051b021b0321082b5b285b1a491a482a3a1835073a2b081b021b05120321075b8a8b7b1a4a183a08370838073875321b0817053b8a8b7a3b787b3a5b3a0b370b3b130)) = box12271_4_gram30_run0 := by decide +kernel

private def box12271_4_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram30_run0.bind (run row12271Orientation.signs 8 0xb296b28582a3a25392b1b251a2b051b0))).map Grid.toRows)
private def box12271_4_gram30_run32 : Option (Grid 12) := box12271_4_gram30_run32Rows.map Grid.ofRows
private theorem box12271_4_gram30_run32_eq : (box12271_4_gram30_run0.bind (run row12271Orientation.signs 8 0xb296b28582a3a25392b1b251a2b051b0)) = box12271_4_gram30_run32 := by decide +kernel

private theorem box12271_4_gram30_run : box12271_4_gram29_left.bind (run row12271Orientation.signs 40 0xb296b28582a3a25392b1b251a2b051b021b0321082b5b285b1a491a482a3a1835073a2b081b021b05120321075b8a8b7b1a4a183a08370838073875321b0817053b8a8b7a3b787b3a5b3a0b370b3b130) = box12271_4_gram30_run32 :=
  run_from_eq row12271Orientation.signs 32 8 0xb296b28582a3a25392b1b251a2b051b021b0321082b5b285b1a491a482a3a1835073a2b081b021b05120321075b8a8b7b1a4a183a08370838073875321b0817053b8a8b7a3b787b3a5b3a0b370b3b130 box12271_4_gram30_run0_eq (box12271_4_gram30_run32_eq)

def box12271_4_gram30 : Tree 12 := .close 40 0xb296b28582a3a25392b1b251a2b051b021b0321082b5b285b1a491a482a3a1835073a2b081b021b05120321075b8a8b7b1a4a183a08370838073875321b0817053b8a8b7a3b787b3a5b3a0b370b3b130
private theorem box12271_4_gram30_checked : box12271_4_gram30.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram29_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram30_run (by decide +kernel)

private def box12271_4_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram29_right.bind (run row12271Orientation.signs 17 0xb096605290b1903191a4a983b183a1836573817375b893b8a8b7a3b793b763b787b3))).map Grid.toRows)
private def box12271_4_gram31_run0 : Option (Grid 12) := box12271_4_gram31_run0Rows.map Grid.ofRows
private theorem box12271_4_gram31_run0_eq : (box12271_4_gram29_right.bind (run row12271Orientation.signs 17 0xb096605290b1903191a4a983b183a1836573817375b893b8a8b7a3b793b763b787b3)) = box12271_4_gram31_run0 := by decide +kernel

private theorem box12271_4_gram31_run : box12271_4_gram29_right.bind (run row12271Orientation.signs 17 0xb096605290b1903191a4a983b183a1836573817375b893b8a8b7a3b793b763b787b3) = box12271_4_gram31_run0 :=
  box12271_4_gram31_run0_eq

def box12271_4_gram31 : Tree 12 := .close 17 0xb096605290b1903191a4a983b183a1836573817375b893b8a8b7a3b793b763b787b3
private theorem box12271_4_gram31_checked : box12271_4_gram31.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram29_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram31_run (by decide +kernel)

def box12271_4_gram29 : Tree 12 := .split 4 0x90b850b8b130b120 3 11 (-146528087219144) box12271_4_gram30 box12271_4_gram31
private theorem box12271_4_gram29_checked : box12271_4_gram29.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram27_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram29_run box12271_4_gram29_left_eq box12271_4_gram29_right_eq box12271_4_gram30_checked box12271_4_gram31_checked

def box12271_4_gram27 : Tree 12 := .split 3 0x875353b8a3b7 0 11 (36436999594908) box12271_4_gram28 box12271_4_gram29
private theorem box12271_4_gram27_checked : box12271_4_gram27.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram23_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram27_run box12271_4_gram27_left_eq box12271_4_gram27_right_eq box12271_4_gram28_checked box12271_4_gram29_checked

def box12271_4_gram23 : Tree 12 := .split 0 0x0 3 11 (-166230412370488) box12271_4_gram24 box12271_4_gram27
private theorem box12271_4_gram23_checked : box12271_4_gram23.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram22_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram23_run box12271_4_gram23_left_eq box12271_4_gram23_right_eq box12271_4_gram24_checked box12271_4_gram27_checked

private theorem box12271_4_gram32_run : box12271_4_gram22_right.bind (run row12271Orientation.signs 0 0x0) = box12271_4_gram22_right :=
  run_from_zero row12271Orientation.signs 0 box12271_4_gram22_right

private def box12271_4_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram22_right 0 0 3 11 (-157526157984648) false).map Grid.toRows)
private def box12271_4_gram32_left : Option (Grid 12) := box12271_4_gram32_leftRows.map Grid.ofRows
private theorem box12271_4_gram32_left_eq : splitChild? row12271Orientation.signs box12271_4_gram22_right 0 0 3 11 (-157526157984648) false = box12271_4_gram32_left := by decide +kernel

private def box12271_4_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram22_right 0 0 3 11 (-157526157984648) true).map Grid.toRows)
private def box12271_4_gram32_right : Option (Grid 12) := box12271_4_gram32_rightRows.map Grid.ofRows
private theorem box12271_4_gram32_right_eq : splitChild? row12271Orientation.signs box12271_4_gram22_right 0 0 3 11 (-157526157984648) true = box12271_4_gram32_right := by decide +kernel

private def box12271_4_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram32_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_4_gram33_run0 : Option (Grid 12) := box12271_4_gram33_run0Rows.map Grid.ofRows
private theorem box12271_4_gram33_run0_eq : (box12271_4_gram32_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_4_gram33_run0 := by decide +kernel

private theorem box12271_4_gram33_run : box12271_4_gram32_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_4_gram33_run0 :=
  box12271_4_gram33_run0_eq

def box12271_4_gram33 : Tree 12 := .close 1 0xb130
private theorem box12271_4_gram33_checked : box12271_4_gram33.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram32_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram33_run (by decide +kernel)

private def box12271_4_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram32_right.bind (run row12271Orientation.signs 13 0xb183a083817075b8a8b7a5b3a0b37083875353b8a3b787b370b3))).map Grid.toRows)
private def box12271_4_gram34_run0 : Option (Grid 12) := box12271_4_gram34_run0Rows.map Grid.ofRows
private theorem box12271_4_gram34_run0_eq : (box12271_4_gram32_right.bind (run row12271Orientation.signs 13 0xb183a083817075b8a8b7a5b3a0b37083875353b8a3b787b370b3)) = box12271_4_gram34_run0 := by decide +kernel

private theorem box12271_4_gram34_run : box12271_4_gram32_right.bind (run row12271Orientation.signs 13 0xb183a083817075b8a8b7a5b3a0b37083875353b8a3b787b370b3) = box12271_4_gram34_run0 :=
  box12271_4_gram34_run0_eq

private def box12271_4_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram34_run0 0 0 0 11 (84779303331556) false).map Grid.toRows)
private def box12271_4_gram34_left : Option (Grid 12) := box12271_4_gram34_leftRows.map Grid.ofRows
private theorem box12271_4_gram34_left_eq : splitChild? row12271Orientation.signs box12271_4_gram34_run0 0 0 0 11 (84779303331556) false = box12271_4_gram34_left := by decide +kernel

private def box12271_4_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram34_run0 0 0 0 11 (84779303331556) true).map Grid.toRows)
private def box12271_4_gram34_right : Option (Grid 12) := box12271_4_gram34_rightRows.map Grid.ofRows
private theorem box12271_4_gram34_right_eq : splitChild? row12271Orientation.signs box12271_4_gram34_run0 0 0 0 11 (84779303331556) true = box12271_4_gram34_right := by decide +kernel

private def box12271_4_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram34_left.bind (run row12271Orientation.signs 32 0x21b992b6b28591a482a3a183a27372538153b15251322130321032b882b5b28582a3a273725372512130321032a8a2b582b5a2b051b021b05120b21050b8b130))).map Grid.toRows)
private def box12271_4_gram35_run0 : Option (Grid 12) := box12271_4_gram35_run0Rows.map Grid.ofRows
private theorem box12271_4_gram35_run0_eq : (box12271_4_gram34_left.bind (run row12271Orientation.signs 32 0x21b992b6b28591a482a3a183a27372538153b15251322130321032b882b5b28582a3a273725372512130321032a8a2b582b5a2b051b021b05120b21050b8b130)) = box12271_4_gram35_run0 := by decide +kernel

private theorem box12271_4_gram35_run : box12271_4_gram34_left.bind (run row12271Orientation.signs 32 0x21b992b6b28591a482a3a183a27372538153b15251322130321032b882b5b28582a3a273725372512130321032a8a2b582b5a2b051b021b05120b21050b8b130) = box12271_4_gram35_run0 :=
  box12271_4_gram35_run0_eq

def box12271_4_gram35 : Tree 12 := .close 32 0x21b992b6b28591a482a3a183a27372538153b15251322130321032b882b5b28582a3a273725372512130321032a8a2b582b5a2b051b021b05120b21050b8b130
private theorem box12271_4_gram35_checked : box12271_4_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram34_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram35_run (by decide +kernel)

private def box12271_4_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram34_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_4_gram36_run0 : Option (Grid 12) := box12271_4_gram36_run0Rows.map Grid.ofRows
private theorem box12271_4_gram36_run0_eq : (box12271_4_gram34_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_4_gram36_run0 := by decide +kernel

private theorem box12271_4_gram36_run : box12271_4_gram34_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_4_gram36_run0 :=
  box12271_4_gram36_run0_eq

def box12271_4_gram36 : Tree 12 := .close 1 0xb130
private theorem box12271_4_gram36_checked : box12271_4_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram34_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram36_run (by decide +kernel)

def box12271_4_gram34 : Tree 12 := .split 13 0xb183a083817075b8a8b7a5b3a0b37083875353b8a3b787b370b3 0 11 (84779303331556) box12271_4_gram35 box12271_4_gram36
private theorem box12271_4_gram34_checked : box12271_4_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram32_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram34_run box12271_4_gram34_left_eq box12271_4_gram34_right_eq box12271_4_gram35_checked box12271_4_gram36_checked

def box12271_4_gram32 : Tree 12 := .split 0 0x0 3 11 (-157526157984648) box12271_4_gram33 box12271_4_gram34
private theorem box12271_4_gram32_checked : box12271_4_gram32.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram22_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram32_run box12271_4_gram32_left_eq box12271_4_gram32_right_eq box12271_4_gram33_checked box12271_4_gram34_checked

def box12271_4_gram22 : Tree 12 := .split 0 0x0 0 11 (60608151463232) box12271_4_gram23 box12271_4_gram32
private theorem box12271_4_gram22_checked : box12271_4_gram22.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram21_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram22_run box12271_4_gram22_left_eq box12271_4_gram22_right_eq box12271_4_gram23_checked box12271_4_gram32_checked

private def box12271_4_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram21_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7))).map Grid.toRows)
private def box12271_4_gram37_run0 : Option (Grid 12) := box12271_4_gram37_run0Rows.map Grid.ofRows
private theorem box12271_4_gram37_run0_eq : (box12271_4_gram21_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7)) = box12271_4_gram37_run0 := by decide +kernel

private theorem box12271_4_gram37_run : box12271_4_gram21_right.bind (run row12271Orientation.signs 5 0x657393b863b893b763b7) = box12271_4_gram37_run0 :=
  box12271_4_gram37_run0_eq

private def box12271_4_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram37_run0 0 0 0 11 (60608151463232) false).map Grid.toRows)
private def box12271_4_gram37_left : Option (Grid 12) := box12271_4_gram37_leftRows.map Grid.ofRows
private theorem box12271_4_gram37_left_eq : splitChild? row12271Orientation.signs box12271_4_gram37_run0 0 0 0 11 (60608151463232) false = box12271_4_gram37_left := by decide +kernel

private def box12271_4_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram37_run0 0 0 0 11 (60608151463232) true).map Grid.toRows)
private def box12271_4_gram37_right : Option (Grid 12) := box12271_4_gram37_rightRows.map Grid.ofRows
private theorem box12271_4_gram37_right_eq : splitChild? row12271Orientation.signs box12271_4_gram37_run0 0 0 0 11 (60608151463232) true = box12271_4_gram37_right := by decide +kernel

private def box12271_4_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram37_left.bind (run row12271Orientation.signs 3 0x605250b850b2))).map Grid.toRows)
private def box12271_4_gram38_run0 : Option (Grid 12) := box12271_4_gram38_run0Rows.map Grid.ofRows
private theorem box12271_4_gram38_run0_eq : (box12271_4_gram37_left.bind (run row12271Orientation.signs 3 0x605250b850b2)) = box12271_4_gram38_run0 := by decide +kernel

private theorem box12271_4_gram38_run : box12271_4_gram37_left.bind (run row12271Orientation.signs 3 0x605250b850b2) = box12271_4_gram38_run0 :=
  box12271_4_gram38_run0_eq

private def box12271_4_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram38_run0 0 0 3 11 (-87421111765110) false).map Grid.toRows)
private def box12271_4_gram38_left : Option (Grid 12) := box12271_4_gram38_leftRows.map Grid.ofRows
private theorem box12271_4_gram38_left_eq : splitChild? row12271Orientation.signs box12271_4_gram38_run0 0 0 3 11 (-87421111765110) false = box12271_4_gram38_left := by decide +kernel

private def box12271_4_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram38_run0 0 0 3 11 (-87421111765110) true).map Grid.toRows)
private def box12271_4_gram38_right : Option (Grid 12) := box12271_4_gram38_rightRows.map Grid.ofRows
private theorem box12271_4_gram38_right_eq : splitChild? row12271Orientation.signs box12271_4_gram38_run0 0 0 3 11 (-87421111765110) true = box12271_4_gram38_right := by decide +kernel

private def box12271_4_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram38_left.bind (run row12271Orientation.signs 29 0x619881b7b196b1a491a4a194a1839183816386b063b0613063b886736073605286b063b065a7a9b3a5b3605253b870b8a3b765a787b3a6b3a5b3))).map Grid.toRows)
private def box12271_4_gram39_run0 : Option (Grid 12) := box12271_4_gram39_run0Rows.map Grid.ofRows
private theorem box12271_4_gram39_run0_eq : (box12271_4_gram38_left.bind (run row12271Orientation.signs 29 0x619881b7b196b1a491a4a194a1839183816386b063b0613063b886736073605286b063b065a7a9b3a5b3605253b870b8a3b765a787b3a6b3a5b3)) = box12271_4_gram39_run0 := by decide +kernel

private theorem box12271_4_gram39_run : box12271_4_gram38_left.bind (run row12271Orientation.signs 29 0x619881b7b196b1a491a4a194a1839183816386b063b0613063b886736073605286b063b065a7a9b3a5b3605253b870b8a3b765a787b3a6b3a5b3) = box12271_4_gram39_run0 :=
  box12271_4_gram39_run0_eq

def box12271_4_gram39 : Tree 12 := .close 29 0x619881b7b196b1a491a4a194a1839183816386b063b0613063b886736073605286b063b065a7a9b3a5b3605253b870b8a3b765a787b3a6b3a5b3
private theorem box12271_4_gram39_checked : box12271_4_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram38_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram39_run (by decide +kernel)

private def box12271_4_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram38_right.bind (run row12271Orientation.signs 3 0x60b3608363b0))).map Grid.toRows)
private def box12271_4_gram40_run0 : Option (Grid 12) := box12271_4_gram40_run0Rows.map Grid.ofRows
private theorem box12271_4_gram40_run0_eq : (box12271_4_gram38_right.bind (run row12271Orientation.signs 3 0x60b3608363b0)) = box12271_4_gram40_run0 := by decide +kernel

private theorem box12271_4_gram40_run : box12271_4_gram38_right.bind (run row12271Orientation.signs 3 0x60b3608363b0) = box12271_4_gram40_run0 :=
  box12271_4_gram40_run0_eq

def box12271_4_gram40 : Tree 12 := .close 3 0x60b3608363b0
private theorem box12271_4_gram40_checked : box12271_4_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram38_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram40_run (by decide +kernel)

def box12271_4_gram38 : Tree 12 := .split 3 0x605250b850b2 3 11 (-87421111765110) box12271_4_gram39 box12271_4_gram40
private theorem box12271_4_gram38_checked : box12271_4_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram37_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram38_run box12271_4_gram38_left_eq box12271_4_gram38_right_eq box12271_4_gram39_checked box12271_4_gram40_checked

private def box12271_4_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram37_right.bind (run row12271Orientation.signs 4 0x512090b850b8b120))).map Grid.toRows)
private def box12271_4_gram41_run0 : Option (Grid 12) := box12271_4_gram41_run0Rows.map Grid.ofRows
private theorem box12271_4_gram41_run0_eq : (box12271_4_gram37_right.bind (run row12271Orientation.signs 4 0x512090b850b8b120)) = box12271_4_gram41_run0 := by decide +kernel

private theorem box12271_4_gram41_run : box12271_4_gram37_right.bind (run row12271Orientation.signs 4 0x512090b850b8b120) = box12271_4_gram41_run0 :=
  box12271_4_gram41_run0_eq

private def box12271_4_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram41_run0 0 0 3 11 (-87421111765110) false).map Grid.toRows)
private def box12271_4_gram41_left : Option (Grid 12) := box12271_4_gram41_leftRows.map Grid.ofRows
private theorem box12271_4_gram41_left_eq : splitChild? row12271Orientation.signs box12271_4_gram41_run0 0 0 3 11 (-87421111765110) false = box12271_4_gram41_left := by decide +kernel

private def box12271_4_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram41_run0 0 0 3 11 (-87421111765110) true).map Grid.toRows)
private def box12271_4_gram41_right : Option (Grid 12) := box12271_4_gram41_rightRows.map Grid.ofRows
private theorem box12271_4_gram41_right_eq : splitChild? row12271Orientation.signs box12271_4_gram41_run0 0 0 3 11 (-87421111765110) true = box12271_4_gram41_right := by decide +kernel

private def box12271_4_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram41_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b3657353b8a3b7a6b3))).map Grid.toRows)
private def box12271_4_gram42_run0 : Option (Grid 12) := box12271_4_gram42_run0Rows.map Grid.ofRows
private theorem box12271_4_gram42_run0_eq : (box12271_4_gram41_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b3657353b8a3b7a6b3)) = box12271_4_gram42_run0 := by decide +kernel

private theorem box12271_4_gram42_run : box12271_4_gram41_left.bind (run row12271Orientation.signs 7 0x65a7a9b3a5b3657353b8a3b7a6b3) = box12271_4_gram42_run0 :=
  box12271_4_gram42_run0_eq

private def box12271_4_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram42_run0 0 0 0 11 (84779303331556) false).map Grid.toRows)
private def box12271_4_gram42_left : Option (Grid 12) := box12271_4_gram42_leftRows.map Grid.ofRows
private theorem box12271_4_gram42_left_eq : splitChild? row12271Orientation.signs box12271_4_gram42_run0 0 0 0 11 (84779303331556) false = box12271_4_gram42_left := by decide +kernel

private def box12271_4_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram42_run0 0 0 0 11 (84779303331556) true).map Grid.toRows)
private def box12271_4_gram42_right : Option (Grid 12) := box12271_4_gram42_rightRows.map Grid.ofRows
private theorem box12271_4_gram42_right_eq : splitChild? row12271Orientation.signs box12271_4_gram42_run0 0 0 0 11 (84779303331556) true = box12271_4_gram42_right := by decide +kernel

private def box12271_4_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram42_left.bind (run row12271Orientation.signs 17 0xb263b25363523260632032106052213065a7a6b3326063206052321050b821b0b130))).map Grid.toRows)
private def box12271_4_gram43_run0 : Option (Grid 12) := box12271_4_gram43_run0Rows.map Grid.ofRows
private theorem box12271_4_gram43_run0_eq : (box12271_4_gram42_left.bind (run row12271Orientation.signs 17 0xb263b25363523260632032106052213065a7a6b3326063206052321050b821b0b130)) = box12271_4_gram43_run0 := by decide +kernel

private theorem box12271_4_gram43_run : box12271_4_gram42_left.bind (run row12271Orientation.signs 17 0xb263b25363523260632032106052213065a7a6b3326063206052321050b821b0b130) = box12271_4_gram43_run0 :=
  box12271_4_gram43_run0_eq

def box12271_4_gram43 : Tree 12 := .close 17 0xb263b25363523260632032106052213065a7a6b3326063206052321050b821b0b130
private theorem box12271_4_gram43_checked : box12271_4_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram42_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram43_run (by decide +kernel)

private def box12271_4_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram42_right.bind (run row12271Orientation.signs 22 0xa510a1b7b1a751a7a194a98391b0931090b691a4a1536052903151b0512050b891a4a0b3a15351b0b130b120))).map Grid.toRows)
private def box12271_4_gram44_run0 : Option (Grid 12) := box12271_4_gram44_run0Rows.map Grid.ofRows
private theorem box12271_4_gram44_run0_eq : (box12271_4_gram42_right.bind (run row12271Orientation.signs 22 0xa510a1b7b1a751a7a194a98391b0931090b691a4a1536052903151b0512050b891a4a0b3a15351b0b130b120)) = box12271_4_gram44_run0 := by decide +kernel

private theorem box12271_4_gram44_run : box12271_4_gram42_right.bind (run row12271Orientation.signs 22 0xa510a1b7b1a751a7a194a98391b0931090b691a4a1536052903151b0512050b891a4a0b3a15351b0b130b120) = box12271_4_gram44_run0 :=
  box12271_4_gram44_run0_eq

def box12271_4_gram44 : Tree 12 := .close 22 0xa510a1b7b1a751a7a194a98391b0931090b691a4a1536052903151b0512050b891a4a0b3a15351b0b130b120
private theorem box12271_4_gram44_checked : box12271_4_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram42_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram44_run (by decide +kernel)

def box12271_4_gram42 : Tree 12 := .split 7 0x65a7a9b3a5b3657353b8a3b7a6b3 0 11 (84779303331556) box12271_4_gram43 box12271_4_gram44
private theorem box12271_4_gram42_checked : box12271_4_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram41_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram42_run box12271_4_gram42_left_eq box12271_4_gram42_right_eq box12271_4_gram43_checked box12271_4_gram44_checked

private def box12271_4_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram41_right.bind (run row12271Orientation.signs 21 0x312032a8a286a2b582b5b285a3758265a6b386736573b26375b863b853a8b398a8b793b763b787b3a5b3))).map Grid.toRows)
private def box12271_4_gram45_run0 : Option (Grid 12) := box12271_4_gram45_run0Rows.map Grid.ofRows
private theorem box12271_4_gram45_run0_eq : (box12271_4_gram41_right.bind (run row12271Orientation.signs 21 0x312032a8a286a2b582b5b285a3758265a6b386736573b26375b863b853a8b398a8b793b763b787b3a5b3)) = box12271_4_gram45_run0 := by decide +kernel

private theorem box12271_4_gram45_run : box12271_4_gram41_right.bind (run row12271Orientation.signs 21 0x312032a8a286a2b582b5b285a3758265a6b386736573b26375b863b853a8b398a8b793b763b787b3a5b3) = box12271_4_gram45_run0 :=
  box12271_4_gram45_run0_eq

def box12271_4_gram45 : Tree 12 := .close 21 0x312032a8a286a2b582b5b285a3758265a6b386736573b26375b863b853a8b398a8b793b763b787b3a5b3
private theorem box12271_4_gram45_checked : box12271_4_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram41_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram45_run (by decide +kernel)

def box12271_4_gram41 : Tree 12 := .split 4 0x512090b850b8b120 3 11 (-87421111765110) box12271_4_gram42 box12271_4_gram45
private theorem box12271_4_gram41_checked : box12271_4_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram37_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram41_run box12271_4_gram41_left_eq box12271_4_gram41_right_eq box12271_4_gram42_checked box12271_4_gram45_checked

def box12271_4_gram37 : Tree 12 := .split 5 0x657393b863b893b763b7 0 11 (60608151463232) box12271_4_gram38 box12271_4_gram41
private theorem box12271_4_gram37_checked : box12271_4_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram21_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram37_run box12271_4_gram37_left_eq box12271_4_gram37_right_eq box12271_4_gram38_checked box12271_4_gram41_checked

def box12271_4_gram21 : Tree 12 := .split 0 0x0 3 11 (-126825762067799) box12271_4_gram22 box12271_4_gram37
private theorem box12271_4_gram21_checked : box12271_4_gram21.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram20_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram21_run box12271_4_gram21_left_eq box12271_4_gram21_right_eq box12271_4_gram22_checked box12271_4_gram37_checked

private def box12271_4_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram20_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120))).map Grid.toRows)
private def box12271_4_gram46_run0 : Option (Grid 12) := box12271_4_gram46_run0Rows.map Grid.ofRows
private theorem box12271_4_gram46_run0_eq : (box12271_4_gram20_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120)) = box12271_4_gram46_run0 := by decide +kernel

private theorem box12271_4_gram46_run : box12271_4_gram20_right.bind (run row12271Orientation.signs 4 0xa0b890b887b0b120) = box12271_4_gram46_run0 :=
  box12271_4_gram46_run0_eq

private def box12271_4_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram46_run0 0 0 0 11 (157292758936528) false).map Grid.toRows)
private def box12271_4_gram46_left : Option (Grid 12) := box12271_4_gram46_leftRows.map Grid.ofRows
private theorem box12271_4_gram46_left_eq : splitChild? row12271Orientation.signs box12271_4_gram46_run0 0 0 0 11 (157292758936528) false = box12271_4_gram46_left := by decide +kernel

private def box12271_4_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram46_run0 0 0 0 11 (157292758936528) true).map Grid.toRows)
private def box12271_4_gram46_right : Option (Grid 12) := box12271_4_gram46_rightRows.map Grid.ofRows
private theorem box12271_4_gram46_right_eq : splitChild? row12271Orientation.signs box12271_4_gram46_run0 0 0 0 11 (157292758936528) true = box12271_4_gram46_right := by decide +kernel

private def box12271_4_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram46_left.bind (run row12271Orientation.signs 10 0xa183817070b99783321093b893b721b0b130b310))).map Grid.toRows)
private def box12271_4_gram47_run0 : Option (Grid 12) := box12271_4_gram47_run0Rows.map Grid.ofRows
private theorem box12271_4_gram47_run0_eq : (box12271_4_gram46_left.bind (run row12271Orientation.signs 10 0xa183817070b99783321093b893b721b0b130b310)) = box12271_4_gram47_run0 := by decide +kernel

private theorem box12271_4_gram47_run : box12271_4_gram46_left.bind (run row12271Orientation.signs 10 0xa183817070b99783321093b893b721b0b130b310) = box12271_4_gram47_run0 :=
  box12271_4_gram47_run0_eq

private def box12271_4_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram47_run0 0 0 3 11 (-88145175202848) false).map Grid.toRows)
private def box12271_4_gram47_left : Option (Grid 12) := box12271_4_gram47_leftRows.map Grid.ofRows
private theorem box12271_4_gram47_left_eq : splitChild? row12271Orientation.signs box12271_4_gram47_run0 0 0 3 11 (-88145175202848) false = box12271_4_gram47_left := by decide +kernel

private def box12271_4_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_4_gram47_run0 0 0 3 11 (-88145175202848) true).map Grid.toRows)
private def box12271_4_gram47_right : Option (Grid 12) := box12271_4_gram47_rightRows.map Grid.ofRows
private theorem box12271_4_gram47_right_eq : splitChild? row12271Orientation.signs box12271_4_gram47_run0 0 0 3 11 (-88145175202848) true = box12271_4_gram47_right := by decide +kernel

private def box12271_4_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram47_left.bind (run row12271Orientation.signs 15 0x321021b992b832a8a2b582b591a4a983a183a2b08170b210a3b770b3b130))).map Grid.toRows)
private def box12271_4_gram48_run0 : Option (Grid 12) := box12271_4_gram48_run0Rows.map Grid.ofRows
private theorem box12271_4_gram48_run0_eq : (box12271_4_gram47_left.bind (run row12271Orientation.signs 15 0x321021b992b832a8a2b582b591a4a983a183a2b08170b210a3b770b3b130)) = box12271_4_gram48_run0 := by decide +kernel

private theorem box12271_4_gram48_run : box12271_4_gram47_left.bind (run row12271Orientation.signs 15 0x321021b992b832a8a2b582b591a4a983a183a2b08170b210a3b770b3b130) = box12271_4_gram48_run0 :=
  box12271_4_gram48_run0_eq

def box12271_4_gram48 : Tree 12 := .close 15 0x321021b992b832a8a2b582b591a4a983a183a2b08170b210a3b770b3b130
private theorem box12271_4_gram48_checked : box12271_4_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram47_left = true :=
  Tree.checkToFrom_close_eq box12271_4_gram48_run (by decide +kernel)

private def box12271_4_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram47_right.bind (run row12271Orientation.signs 26 0x208682b560938673b263b25360529071903170b997b893b863b853a850a8b398a8b793b763b765a7a687a37591a4a9b387b3a5b3))).map Grid.toRows)
private def box12271_4_gram49_run0 : Option (Grid 12) := box12271_4_gram49_run0Rows.map Grid.ofRows
private theorem box12271_4_gram49_run0_eq : (box12271_4_gram47_right.bind (run row12271Orientation.signs 26 0x208682b560938673b263b25360529071903170b997b893b863b853a850a8b398a8b793b763b765a7a687a37591a4a9b387b3a5b3)) = box12271_4_gram49_run0 := by decide +kernel

private theorem box12271_4_gram49_run : box12271_4_gram47_right.bind (run row12271Orientation.signs 26 0x208682b560938673b263b25360529071903170b997b893b863b853a850a8b398a8b793b763b765a7a687a37591a4a9b387b3a5b3) = box12271_4_gram49_run0 :=
  box12271_4_gram49_run0_eq

def box12271_4_gram49 : Tree 12 := .close 26 0x208682b560938673b263b25360529071903170b997b893b863b853a850a8b398a8b793b763b765a7a687a37591a4a9b387b3a5b3
private theorem box12271_4_gram49_checked : box12271_4_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram47_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram49_run (by decide +kernel)

def box12271_4_gram47 : Tree 12 := .split 10 0xa183817070b99783321093b893b721b0b130b310 3 11 (-88145175202848) box12271_4_gram48 box12271_4_gram49
private theorem box12271_4_gram47_checked : box12271_4_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram46_left = true :=
  Tree.checkToFrom_split_eq box12271_4_gram47_run box12271_4_gram47_left_eq box12271_4_gram47_right_eq box12271_4_gram48_checked box12271_4_gram49_checked

private def box12271_4_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_4_gram46_right.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_4_gram50_run0 : Option (Grid 12) := box12271_4_gram50_run0Rows.map Grid.ofRows
private theorem box12271_4_gram50_run0_eq : (box12271_4_gram46_right.bind (run row12271Orientation.signs 1 0xb130)) = box12271_4_gram50_run0 := by decide +kernel

private theorem box12271_4_gram50_run : box12271_4_gram46_right.bind (run row12271Orientation.signs 1 0xb130) = box12271_4_gram50_run0 :=
  box12271_4_gram50_run0_eq

def box12271_4_gram50 : Tree 12 := .close 1 0xb130
private theorem box12271_4_gram50_checked : box12271_4_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram46_right = true :=
  Tree.checkToFrom_close_eq box12271_4_gram50_run (by decide +kernel)

def box12271_4_gram46 : Tree 12 := .split 4 0xa0b890b887b0b120 0 11 (157292758936528) box12271_4_gram47 box12271_4_gram50
private theorem box12271_4_gram46_checked : box12271_4_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram20_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram46_run box12271_4_gram46_left_eq box12271_4_gram46_right_eq box12271_4_gram47_checked box12271_4_gram50_checked

def box12271_4_gram20 : Tree 12 := .split 0 0x0 0 11 (108950455199880) box12271_4_gram21 box12271_4_gram46
private theorem box12271_4_gram20_checked : box12271_4_gram20.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_4_gram20_run box12271_4_gram20_left_eq box12271_4_gram20_right_eq box12271_4_gram21_checked box12271_4_gram46_checked

def box12271_4_gram0 : Tree 12 := .split 11 0xb285213082b5b285321082b5b2852130b3a882b5a083 0 11 (12265847726584) box12271_4_gram1 box12271_4_gram20
private theorem box12271_4_gram0_checked : box12271_4_gram0.checkToFrom row12271Orientation.signs (fun _ => false) box12271_4_start = true :=
  Tree.checkToFrom_split_eq box12271_4_gram0_run box12271_4_gram0_left_eq box12271_4_gram0_right_eq box12271_4_gram1_checked box12271_4_gram20_checked

def box12271_4 : CoherenceTree 12 := .box box12271_4_gram0

theorem box12271_4_checked : box12271_4.withAngles row12271Pattern row12271Orientation.signs row12271Cuts
    (fun _ _ => false) (205265626766245, 205635062673177) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row12271Pattern) (s := row12271Orientation.signs) (cuts := row12271Cuts)
    (finish := (fun _ _ => false)) (b := (205265626766245, 205635062673177)) (t := box12271_4_gram0)
    box12271_4_start_eq box12271_4_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
