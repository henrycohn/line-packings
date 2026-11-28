module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 10569 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box10569_10_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row10569Pattern row10569Cuts (207482242207841, 207851678114774)))).map Grid.toRows)
private def box10569_10_start : Option (Grid 12) := box10569_10_startRows.map Grid.ofRows
private theorem box10569_10_start_eq : (some (angleStart row10569Pattern row10569Cuts (207482242207841, 207851678114774))) = box10569_10_start := by decide +kernel

private def box10569_10_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_start.bind (run row10569Orientation.signs 16 0x2130321021303210a0412130321061a991a451a4a1742130b4a8a19792a6a083))).map Grid.toRows)
private def box10569_10_gram0_run0 : Option (Grid 12) := box10569_10_gram0_run0Rows.map Grid.ofRows
private theorem box10569_10_gram0_run0_eq : (box10569_10_start.bind (run row10569Orientation.signs 16 0x2130321021303210a0412130321061a991a451a4a1742130b4a8a19792a6a083)) = box10569_10_gram0_run0 := by decide +kernel

private theorem box10569_10_gram0_run : box10569_10_start.bind (run row10569Orientation.signs 16 0x2130321021303210a0412130321061a991a451a4a1742130b4a8a19792a6a083) = box10569_10_gram0_run0 :=
  box10569_10_gram0_run0_eq

private def box10569_10_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram0_run0 0 0 4 11 (-114965182942013) false).map Grid.toRows)
private def box10569_10_gram0_left : Option (Grid 12) := box10569_10_gram0_leftRows.map Grid.ofRows
private theorem box10569_10_gram0_left_eq : splitChild? row10569Orientation.signs box10569_10_gram0_run0 0 0 4 11 (-114965182942013) false = box10569_10_gram0_left := by decide +kernel

private def box10569_10_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram0_run0 0 0 4 11 (-114965182942013) true).map Grid.toRows)
private def box10569_10_gram0_right : Option (Grid 12) := box10569_10_gram0_rightRows.map Grid.ofRows
private theorem box10569_10_gram0_right_eq : splitChild? row10569Orientation.signs box10569_10_gram0_run0 0 0 4 11 (-114965182942013) true = box10569_10_gram0_right := by decide +kernel

private def box10569_10_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram0_left.bind (run row10569Orientation.signs 14 0x43804031438043104031438043104031438043104031438040314380))).map Grid.toRows)
private def box10569_10_gram1_run0 : Option (Grid 12) := box10569_10_gram1_run0Rows.map Grid.ofRows
private theorem box10569_10_gram1_run0_eq : (box10569_10_gram0_left.bind (run row10569Orientation.signs 14 0x43804031438043104031438043104031438043104031438040314380)) = box10569_10_gram1_run0 := by decide +kernel

private theorem box10569_10_gram1_run : box10569_10_gram0_left.bind (run row10569Orientation.signs 14 0x43804031438043104031438043104031438043104031438040314380) = box10569_10_gram1_run0 :=
  box10569_10_gram1_run0_eq

private def box10569_10_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram1_run0 0 0 7 8 (82508903217197) false).map Grid.toRows)
private def box10569_10_gram1_left : Option (Grid 12) := box10569_10_gram1_leftRows.map Grid.ofRows
private theorem box10569_10_gram1_left_eq : splitChild? row10569Orientation.signs box10569_10_gram1_run0 0 0 7 8 (82508903217197) false = box10569_10_gram1_left := by decide +kernel

private def box10569_10_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram1_run0 0 0 7 8 (82508903217197) true).map Grid.toRows)
private def box10569_10_gram1_right : Option (Grid 12) := box10569_10_gram1_rightRows.map Grid.ofRows
private theorem box10569_10_gram1_right_eq : splitChild? row10569Orientation.signs box10569_10_gram1_run0 0 0 7 8 (82508903217197) true = box10569_10_gram1_right := by decide +kernel

private def box10569_10_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874))).map Grid.toRows)
private def box10569_10_gram2_run0 : Option (Grid 12) := box10569_10_gram2_run0Rows.map Grid.ofRows
private theorem box10569_10_gram2_run0_eq : (box10569_10_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874)) = box10569_10_gram2_run0 := by decide +kernel

private theorem box10569_10_gram2_run : box10569_10_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874) = box10569_10_gram2_run0 :=
  box10569_10_gram2_run0_eq

def box10569_10_gram2 : Tree 12 := .close 8 0xb29692b5b295b9849874b4a898a7a874
private theorem box10569_10_gram2_checked : box10569_10_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram2_run (by decide +kernel)

private def box10569_10_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram1_right.bind (run row10569Orientation.signs 4 0xa38787a381744310))).map Grid.toRows)
private def box10569_10_gram3_run0 : Option (Grid 12) := box10569_10_gram3_run0Rows.map Grid.ofRows
private theorem box10569_10_gram3_run0_eq : (box10569_10_gram1_right.bind (run row10569Orientation.signs 4 0xa38787a381744310)) = box10569_10_gram3_run0 := by decide +kernel

private theorem box10569_10_gram3_run : box10569_10_gram1_right.bind (run row10569Orientation.signs 4 0xa38787a381744310) = box10569_10_gram3_run0 :=
  box10569_10_gram3_run0_eq

private def box10569_10_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram3_run0 0 0 4 11 (-160244914980894) false).map Grid.toRows)
private def box10569_10_gram3_left : Option (Grid 12) := box10569_10_gram3_leftRows.map Grid.ofRows
private theorem box10569_10_gram3_left_eq : splitChild? row10569Orientation.signs box10569_10_gram3_run0 0 0 4 11 (-160244914980894) false = box10569_10_gram3_left := by decide +kernel

private def box10569_10_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram3_run0 0 0 4 11 (-160244914980894) true).map Grid.toRows)
private def box10569_10_gram3_right : Option (Grid 12) := box10569_10_gram3_rightRows.map Grid.ofRows
private theorem box10569_10_gram3_right_eq : splitChild? row10569Orientation.signs box10569_10_gram3_run0 0 0 4 11 (-160244914980894) true = box10569_10_gram3_right := by decide +kernel

private def box10569_10_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram3_left.bind (run row10569Orientation.signs 32 0x431040baa0b840b8b08480737043b0524031438043b850b4b384b08487a38073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384b184))).map Grid.toRows)
private def box10569_10_gram4_run0 : Option (Grid 12) := box10569_10_gram4_run0Rows.map Grid.ofRows
private theorem box10569_10_gram4_run0_eq : (box10569_10_gram3_left.bind (run row10569Orientation.signs 32 0x431040baa0b840b8b08480737043b0524031438043b850b4b384b08487a38073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384b184)) = box10569_10_gram4_run0 := by decide +kernel

private def box10569_10_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram4_run0.bind (run row10569Orientation.signs 8 0x431040baa0b840b8b08480737043b052))).map Grid.toRows)
private def box10569_10_gram4_run32 : Option (Grid 12) := box10569_10_gram4_run32Rows.map Grid.ofRows
private theorem box10569_10_gram4_run32_eq : (box10569_10_gram4_run0.bind (run row10569Orientation.signs 8 0x431040baa0b840b8b08480737043b052)) = box10569_10_gram4_run32 := by decide +kernel

private theorem box10569_10_gram4_run : box10569_10_gram3_left.bind (run row10569Orientation.signs 40 0x431040baa0b840b8b08480737043b0524031438043b850b4b384b08487a38073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384b184) = box10569_10_gram4_run32 :=
  run_from_eq row10569Orientation.signs 32 8 0x431040baa0b840b8b08480737043b0524031438043b850b4b384b08487a38073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384b184 box10569_10_gram4_run0_eq (box10569_10_gram4_run32_eq)

def box10569_10_gram4 : Tree 12 := .close 40 0x431040baa0b840b8b08480737043b0524031438043b850b4b384b08487a38073704350624031438070ba43b860a8a0b46594b384b084b041403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384b184
private theorem box10569_10_gram4_checked : box10569_10_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram3_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram4_run (by decide +kernel)

private theorem box10569_10_gram5_run : box10569_10_gram3_right.bind (run row10569Orientation.signs 0 0x0) = box10569_10_gram3_right :=
  run_from_zero row10569Orientation.signs 0 box10569_10_gram3_right

private def box10569_10_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram3_right 0 0 7 8 (108855660793512) false).map Grid.toRows)
private def box10569_10_gram5_left : Option (Grid 12) := box10569_10_gram5_leftRows.map Grid.ofRows
private theorem box10569_10_gram5_left_eq : splitChild? row10569Orientation.signs box10569_10_gram3_right 0 0 7 8 (108855660793512) false = box10569_10_gram5_left := by decide +kernel

private def box10569_10_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram3_right 0 0 7 8 (108855660793512) true).map Grid.toRows)
private def box10569_10_gram5_right : Option (Grid 12) := box10569_10_gram5_rightRows.map Grid.ofRows
private theorem box10569_10_gram5_right_eq : splitChild? row10569Orientation.signs box10569_10_gram3_right 0 0 7 8 (108855660793512) true = box10569_10_gram5_right := by decide +kernel

private def box10569_10_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram5_left.bind (run row10569Orientation.signs 24 0xb291b9619231b92121306120321021b9b9a860a893a7a38792b6b296b295b9849874b174b9a8b7a898a7b184a8748174))).map Grid.toRows)
private def box10569_10_gram6_run0 : Option (Grid 12) := box10569_10_gram6_run0Rows.map Grid.ofRows
private theorem box10569_10_gram6_run0_eq : (box10569_10_gram5_left.bind (run row10569Orientation.signs 24 0xb291b9619231b92121306120321021b9b9a860a893a7a38792b6b296b295b9849874b174b9a8b7a898a7b184a8748174)) = box10569_10_gram6_run0 := by decide +kernel

private theorem box10569_10_gram6_run : box10569_10_gram5_left.bind (run row10569Orientation.signs 24 0xb291b9619231b92121306120321021b9b9a860a893a7a38792b6b296b295b9849874b174b9a8b7a898a7b184a8748174) = box10569_10_gram6_run0 :=
  box10569_10_gram6_run0_eq

def box10569_10_gram6 : Tree 12 := .close 24 0xb291b9619231b92121306120321021b9b9a860a893a7a38792b6b296b295b9849874b174b9a8b7a898a7b184a8748174
private theorem box10569_10_gram6_checked : box10569_10_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram5_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram6_run (by decide +kernel)

private def box10569_10_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram5_right.bind (run row10569Orientation.signs 23 0x93a893a7a397439793a893a7a397a04193a893a7a387438791a490a4a17487a37183632060a8a38798748174a873))).map Grid.toRows)
private def box10569_10_gram7_run0 : Option (Grid 12) := box10569_10_gram7_run0Rows.map Grid.ofRows
private theorem box10569_10_gram7_run0_eq : (box10569_10_gram5_right.bind (run row10569Orientation.signs 23 0x93a893a7a397439793a893a7a397a04193a893a7a387438791a490a4a17487a37183632060a8a38798748174a873)) = box10569_10_gram7_run0 := by decide +kernel

private theorem box10569_10_gram7_run : box10569_10_gram5_right.bind (run row10569Orientation.signs 23 0x93a893a7a397439793a893a7a397a04193a893a7a387438791a490a4a17487a37183632060a8a38798748174a873) = box10569_10_gram7_run0 :=
  box10569_10_gram7_run0_eq

private def box10569_10_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram7_run0 0 0 4 11 (-137605048961454) false).map Grid.toRows)
private def box10569_10_gram7_left : Option (Grid 12) := box10569_10_gram7_leftRows.map Grid.ofRows
private theorem box10569_10_gram7_left_eq : splitChild? row10569Orientation.signs box10569_10_gram7_run0 0 0 4 11 (-137605048961454) false = box10569_10_gram7_left := by decide +kernel

private def box10569_10_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram7_run0 0 0 4 11 (-137605048961454) true).map Grid.toRows)
private def box10569_10_gram7_right : Option (Grid 12) := box10569_10_gram7_rightRows.map Grid.ofRows
private theorem box10569_10_gram7_right_eq : splitChild? row10569Orientation.signs box10569_10_gram7_run0 0 0 4 11 (-137605048961454) true = box10569_10_gram7_right := by decide +kernel

private def box10569_10_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram7_left.bind (run row10569Orientation.signs 32 0x40b880a3b062b291403192609230213060a893a7a3974397b29590a4b984b17498a380a3903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84b1849031403186a0))).map Grid.toRows)
private def box10569_10_gram8_run0 : Option (Grid 12) := box10569_10_gram8_run0Rows.map Grid.ofRows
private theorem box10569_10_gram8_run0_eq : (box10569_10_gram7_left.bind (run row10569Orientation.signs 32 0x40b880a3b062b291403192609230213060a893a7a3974397b29590a4b984b17498a380a3903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84b1849031403186a0)) = box10569_10_gram8_run0 := by decide +kernel

private def box10569_10_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram8_run0.bind (run row10569Orientation.signs 5 0x40b880a3b062b2914031))).map Grid.toRows)
private def box10569_10_gram8_run32 : Option (Grid 12) := box10569_10_gram8_run32Rows.map Grid.ofRows
private theorem box10569_10_gram8_run32_eq : (box10569_10_gram8_run0.bind (run row10569Orientation.signs 5 0x40b880a3b062b2914031)) = box10569_10_gram8_run32 := by decide +kernel

private theorem box10569_10_gram8_run : box10569_10_gram7_left.bind (run row10569Orientation.signs 37 0x40b880a3b062b291403192609230213060a893a7a3974397b29590a4b984b17498a380a3903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84b1849031403186a0) = box10569_10_gram8_run32 :=
  run_from_eq row10569Orientation.signs 32 5 0x40b880a3b062b291403192609230213060a893a7a3974397b29590a4b984b17498a380a3903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84b1849031403186a0 box10569_10_gram8_run0_eq (box10569_10_gram8_run32_eq)

def box10569_10_gram8 : Tree 12 := .close 37 0x40b880a3b062b291403192609230213060a893a7a3974397b29590a4b984b17498a380a3903140313290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84b1849031403186a0
private theorem box10569_10_gram8_checked : box10569_10_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram8_run (by decide +kernel)

private def box10569_10_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram7_right.bind (run row10569Orientation.signs 24 0x4031431093a893a7a3974397403186a0431093a893a7a39743974031431093a893a7a3974397b7a893a893a7a3974031))).map Grid.toRows)
private def box10569_10_gram9_run0 : Option (Grid 12) := box10569_10_gram9_run0Rows.map Grid.ofRows
private theorem box10569_10_gram9_run0_eq : (box10569_10_gram7_right.bind (run row10569Orientation.signs 24 0x4031431093a893a7a3974397403186a0431093a893a7a39743974031431093a893a7a3974397b7a893a893a7a3974031)) = box10569_10_gram9_run0 := by decide +kernel

private theorem box10569_10_gram9_run : box10569_10_gram7_right.bind (run row10569Orientation.signs 24 0x4031431093a893a7a3974397403186a0431093a893a7a39743974031431093a893a7a3974397b7a893a893a7a3974031) = box10569_10_gram9_run0 :=
  box10569_10_gram9_run0_eq

private def box10569_10_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram9_run0 0 0 4 11 (-126285115951734) false).map Grid.toRows)
private def box10569_10_gram9_left : Option (Grid 12) := box10569_10_gram9_leftRows.map Grid.ofRows
private theorem box10569_10_gram9_left_eq : splitChild? row10569Orientation.signs box10569_10_gram9_run0 0 0 4 11 (-126285115951734) false = box10569_10_gram9_left := by decide +kernel

private def box10569_10_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram9_run0 0 0 4 11 (-126285115951734) true).map Grid.toRows)
private def box10569_10_gram9_right : Option (Grid 12) := box10569_10_gram9_rightRows.map Grid.ofRows
private theorem box10569_10_gram9_right_eq : splitChild? row10569Orientation.signs box10569_10_gram9_run0 0 0 4 11 (-126285115951734) true = box10569_10_gram9_right := by decide +kernel

private def box10569_10_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b29121309263329092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b74140319230431086ba4397ba94b984b184b17498a380a3903140314310))).map Grid.toRows)
private def box10569_10_gram10_run0 : Option (Grid 12) := box10569_10_gram10_run0Rows.map Grid.ofRows
private theorem box10569_10_gram10_run0_eq : (box10569_10_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b29121309263329092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b74140319230431086ba4397ba94b984b184b17498a380a3903140314310)) = box10569_10_gram10_run0 := by decide +kernel

private def box10569_10_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram10_run0.bind (run row10569Orientation.signs 4 0x40b8b062b2912130))).map Grid.toRows)
private def box10569_10_gram10_run32 : Option (Grid 12) := box10569_10_gram10_run32Rows.map Grid.ofRows
private theorem box10569_10_gram10_run32_eq : (box10569_10_gram10_run0.bind (run row10569Orientation.signs 4 0x40b8b062b2912130)) = box10569_10_gram10_run32 := by decide +kernel

private theorem box10569_10_gram10_run : box10569_10_gram9_left.bind (run row10569Orientation.signs 36 0x40b8b062b29121309263329092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b74140319230431086ba4397ba94b984b184b17498a380a3903140314310) = box10569_10_gram10_run32 :=
  run_from_eq row10569Orientation.signs 32 4 0x40b8b062b29121309263329092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b74140319230431086ba4397ba94b984b184b17498a380a3903140314310 box10569_10_gram10_run0_eq (box10569_10_gram10_run32_eq)

def box10569_10_gram10 : Tree 12 := .close 36 0x40b8b062b29121309263329092636390329063a860a892636390329086ba63a860a8b29590a4ba94b974b74140319230431086ba4397ba94b984b184b17498a380a3903140314310
private theorem box10569_10_gram10_checked : box10569_10_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram10_run (by decide +kernel)

private def box10569_10_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram9_right.bind (run row10569Orientation.signs 5 0x60a886ba86b490a4ba94))).map Grid.toRows)
private def box10569_10_gram11_run0 : Option (Grid 12) := box10569_10_gram11_run0Rows.map Grid.ofRows
private theorem box10569_10_gram11_run0_eq : (box10569_10_gram9_right.bind (run row10569Orientation.signs 5 0x60a886ba86b490a4ba94)) = box10569_10_gram11_run0 := by decide +kernel

private theorem box10569_10_gram11_run : box10569_10_gram9_right.bind (run row10569Orientation.signs 5 0x60a886ba86b490a4ba94) = box10569_10_gram11_run0 :=
  box10569_10_gram11_run0_eq

private def box10569_10_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram11_run0 0 0 7 8 (118761879387527) false).map Grid.toRows)
private def box10569_10_gram11_left : Option (Grid 12) := box10569_10_gram11_leftRows.map Grid.ofRows
private theorem box10569_10_gram11_left_eq : splitChild? row10569Orientation.signs box10569_10_gram11_run0 0 0 7 8 (118761879387527) false = box10569_10_gram11_left := by decide +kernel

private def box10569_10_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram11_run0 0 0 7 8 (118761879387527) true).map Grid.toRows)
private def box10569_10_gram11_right : Option (Grid 12) := box10569_10_gram11_rightRows.map Grid.ofRows
private theorem box10569_10_gram11_right_eq : splitChild? row10569Orientation.signs box10569_10_gram11_run0 0 0 7 8 (118761879387527) true = box10569_10_gram11_right := by decide +kernel

private def box10569_10_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram11_left.bind (run row10569Orientation.signs 9 0xb096b984b0849874b0624031438798a4a874))).map Grid.toRows)
private def box10569_10_gram12_run0 : Option (Grid 12) := box10569_10_gram12_run0Rows.map Grid.ofRows
private theorem box10569_10_gram12_run0_eq : (box10569_10_gram11_left.bind (run row10569Orientation.signs 9 0xb096b984b0849874b0624031438798a4a874)) = box10569_10_gram12_run0 := by decide +kernel

private theorem box10569_10_gram12_run : box10569_10_gram11_left.bind (run row10569Orientation.signs 9 0xb096b984b0849874b0624031438798a4a874) = box10569_10_gram12_run0 :=
  box10569_10_gram12_run0_eq

def box10569_10_gram12 : Tree 12 := .close 9 0xb096b984b0849874b0624031438798a4a874
private theorem box10569_10_gram12_checked : box10569_10_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram11_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram12_run (by decide +kernel)

private def box10569_10_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram11_right.bind (run row10569Orientation.signs 23 0xb09690a4b984b084987487a380a3a0419031403143a993a893a7a3874387b09698a4b9849874a17498a37183a873))).map Grid.toRows)
private def box10569_10_gram13_run0 : Option (Grid 12) := box10569_10_gram13_run0Rows.map Grid.ofRows
private theorem box10569_10_gram13_run0_eq : (box10569_10_gram11_right.bind (run row10569Orientation.signs 23 0xb09690a4b984b084987487a380a3a0419031403143a993a893a7a3874387b09698a4b9849874a17498a37183a873)) = box10569_10_gram13_run0 := by decide +kernel

private theorem box10569_10_gram13_run : box10569_10_gram11_right.bind (run row10569Orientation.signs 23 0xb09690a4b984b084987487a380a3a0419031403143a993a893a7a3874387b09698a4b9849874a17498a37183a873) = box10569_10_gram13_run0 :=
  box10569_10_gram13_run0_eq

def box10569_10_gram13 : Tree 12 := .close 23 0xb09690a4b984b084987487a380a3a0419031403143a993a893a7a3874387b09698a4b9849874a17498a37183a873
private theorem box10569_10_gram13_checked : box10569_10_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram11_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram13_run (by decide +kernel)

def box10569_10_gram11 : Tree 12 := .split 5 0x60a886ba86b490a4ba94 7 8 (118761879387527) box10569_10_gram12 box10569_10_gram13
private theorem box10569_10_gram11_checked : box10569_10_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram9_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram11_run box10569_10_gram11_left_eq box10569_10_gram11_right_eq box10569_10_gram12_checked box10569_10_gram13_checked

def box10569_10_gram9 : Tree 12 := .split 24 0x4031431093a893a7a3974397403186a0431093a893a7a39743974031431093a893a7a3974397b7a893a893a7a3974031 4 11 (-126285115951734) box10569_10_gram10 box10569_10_gram11
private theorem box10569_10_gram9_checked : box10569_10_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram9_run box10569_10_gram9_left_eq box10569_10_gram9_right_eq box10569_10_gram10_checked box10569_10_gram11_checked

def box10569_10_gram7 : Tree 12 := .split 23 0x93a893a7a397439793a893a7a397a04193a893a7a387438791a490a4a17487a37183632060a8a38798748174a873 4 11 (-137605048961454) box10569_10_gram8 box10569_10_gram9
private theorem box10569_10_gram7_checked : box10569_10_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram5_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram7_run box10569_10_gram7_left_eq box10569_10_gram7_right_eq box10569_10_gram8_checked box10569_10_gram9_checked

def box10569_10_gram5 : Tree 12 := .split 0 0x0 7 8 (108855660793512) box10569_10_gram6 box10569_10_gram7
private theorem box10569_10_gram5_checked : box10569_10_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram5_run box10569_10_gram5_left_eq box10569_10_gram5_right_eq box10569_10_gram6_checked box10569_10_gram7_checked

def box10569_10_gram3 : Tree 12 := .split 4 0xa38787a381744310 4 11 (-160244914980894) box10569_10_gram4 box10569_10_gram5
private theorem box10569_10_gram3_checked : box10569_10_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram3_run box10569_10_gram3_left_eq box10569_10_gram3_right_eq box10569_10_gram4_checked box10569_10_gram5_checked

def box10569_10_gram1 : Tree 12 := .split 14 0x43804031438043104031438043104031438043104031438040314380 7 8 (82508903217197) box10569_10_gram2 box10569_10_gram3
private theorem box10569_10_gram1_checked : box10569_10_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_10_gram1_run box10569_10_gram1_left_eq box10569_10_gram1_right_eq box10569_10_gram2_checked box10569_10_gram3_checked

private def box10569_10_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram0_right.bind (run row10569Orientation.signs 11 0x43804031438043104031438043104031438040314380))).map Grid.toRows)
private def box10569_10_gram14_run0 : Option (Grid 12) := box10569_10_gram14_run0Rows.map Grid.ofRows
private theorem box10569_10_gram14_run0_eq : (box10569_10_gram0_right.bind (run row10569Orientation.signs 11 0x43804031438043104031438043104031438040314380)) = box10569_10_gram14_run0 := by decide +kernel

private theorem box10569_10_gram14_run : box10569_10_gram0_right.bind (run row10569Orientation.signs 11 0x43804031438043104031438043104031438040314380) = box10569_10_gram14_run0 :=
  box10569_10_gram14_run0_eq

private def box10569_10_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram14_run0 0 0 7 8 (82508903217197) false).map Grid.toRows)
private def box10569_10_gram14_left : Option (Grid 12) := box10569_10_gram14_leftRows.map Grid.ofRows
private theorem box10569_10_gram14_left_eq : splitChild? row10569Orientation.signs box10569_10_gram14_run0 0 0 7 8 (82508903217197) false = box10569_10_gram14_left := by decide +kernel

private def box10569_10_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram14_run0 0 0 7 8 (82508903217197) true).map Grid.toRows)
private def box10569_10_gram14_right : Option (Grid 12) := box10569_10_gram14_rightRows.map Grid.ofRows
private theorem box10569_10_gram14_right_eq : splitChild? row10569Orientation.signs box10569_10_gram14_run0 0 0 7 8 (82508903217197) true = box10569_10_gram14_right := by decide +kernel

private def box10569_10_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram14_left.bind (run row10569Orientation.signs 10 0x3041438080414031431043814081803181748173))).map Grid.toRows)
private def box10569_10_gram15_run0 : Option (Grid 12) := box10569_10_gram15_run0Rows.map Grid.ofRows
private theorem box10569_10_gram15_run0_eq : (box10569_10_gram14_left.bind (run row10569Orientation.signs 10 0x3041438080414031431043814081803181748173)) = box10569_10_gram15_run0 := by decide +kernel

private theorem box10569_10_gram15_run : box10569_10_gram14_left.bind (run row10569Orientation.signs 10 0x3041438080414031431043814081803181748173) = box10569_10_gram15_run0 :=
  box10569_10_gram15_run0_eq

def box10569_10_gram15 : Tree 12 := .close 10 0x3041438080414031431043814081803181748173
private theorem box10569_10_gram15_checked : box10569_10_gram15.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram14_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram15_run (by decide +kernel)

private def box10569_10_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram14_right.bind (run row10569Orientation.signs 4 0x87a3987481744310))).map Grid.toRows)
private def box10569_10_gram16_run0 : Option (Grid 12) := box10569_10_gram16_run0Rows.map Grid.ofRows
private theorem box10569_10_gram16_run0_eq : (box10569_10_gram14_right.bind (run row10569Orientation.signs 4 0x87a3987481744310)) = box10569_10_gram16_run0 := by decide +kernel

private theorem box10569_10_gram16_run : box10569_10_gram14_right.bind (run row10569Orientation.signs 4 0x87a3987481744310) = box10569_10_gram16_run0 :=
  box10569_10_gram16_run0_eq

private def box10569_10_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram16_run0 0 0 4 11 (-69685450903132) false).map Grid.toRows)
private def box10569_10_gram16_left : Option (Grid 12) := box10569_10_gram16_leftRows.map Grid.ofRows
private theorem box10569_10_gram16_left_eq : splitChild? row10569Orientation.signs box10569_10_gram16_run0 0 0 4 11 (-69685450903132) false = box10569_10_gram16_left := by decide +kernel

private def box10569_10_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram16_run0 0 0 4 11 (-69685450903132) true).map Grid.toRows)
private def box10569_10_gram16_right : Option (Grid 12) := box10569_10_gram16_rightRows.map Grid.ofRows
private theorem box10569_10_gram16_right_eq : splitChild? row10569Orientation.signs box10569_10_gram16_run0 0 0 4 11 (-69685450903132) true = box10569_10_gram16_right := by decide +kernel

private theorem box10569_10_gram17_run : box10569_10_gram16_left.bind (run row10569Orientation.signs 0 0x0) = box10569_10_gram16_left :=
  run_from_zero row10569Orientation.signs 0 box10569_10_gram16_left

private def box10569_10_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram16_left 0 0 7 8 (108855660793512) false).map Grid.toRows)
private def box10569_10_gram17_left : Option (Grid 12) := box10569_10_gram17_leftRows.map Grid.ofRows
private theorem box10569_10_gram17_left_eq : splitChild? row10569Orientation.signs box10569_10_gram16_left 0 0 7 8 (108855660793512) false = box10569_10_gram17_left := by decide +kernel

private def box10569_10_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram16_left 0 0 7 8 (108855660793512) true).map Grid.toRows)
private def box10569_10_gram17_right : Option (Grid 12) := box10569_10_gram17_rightRows.map Grid.ofRows
private theorem box10569_10_gram17_right_eq : splitChild? row10569Orientation.signs box10569_10_gram16_left 0 0 7 8 (108855660793512) true = box10569_10_gram17_right := by decide +kernel

private def box10569_10_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram17_left.bind (run row10569Orientation.signs 14 0xb07360a886a0b7a8b3a8a387ba94a894b984987498a7a87481747083))).map Grid.toRows)
private def box10569_10_gram18_run0 : Option (Grid 12) := box10569_10_gram18_run0Rows.map Grid.ofRows
private theorem box10569_10_gram18_run0_eq : (box10569_10_gram17_left.bind (run row10569Orientation.signs 14 0xb07360a886a0b7a8b3a8a387ba94a894b984987498a7a87481747083)) = box10569_10_gram18_run0 := by decide +kernel

private theorem box10569_10_gram18_run : box10569_10_gram17_left.bind (run row10569Orientation.signs 14 0xb07360a886a0b7a8b3a8a387ba94a894b984987498a7a87481747083) = box10569_10_gram18_run0 :=
  box10569_10_gram18_run0_eq

private def box10569_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram18_run0 0 0 4 11 (-92325316922573) false).map Grid.toRows)
private def box10569_10_gram18_left : Option (Grid 12) := box10569_10_gram18_leftRows.map Grid.ofRows
private theorem box10569_10_gram18_left_eq : splitChild? row10569Orientation.signs box10569_10_gram18_run0 0 0 4 11 (-92325316922573) false = box10569_10_gram18_left := by decide +kernel

private def box10569_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram18_run0 0 0 4 11 (-92325316922573) true).map Grid.toRows)
private def box10569_10_gram18_right : Option (Grid 12) := box10569_10_gram18_rightRows.map Grid.ofRows
private theorem box10569_10_gram18_right_eq : splitChild? row10569Orientation.signs box10569_10_gram18_run0 0 0 4 11 (-92325316922573) true = box10569_10_gram18_right := by decide +kernel

private def box10569_10_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram18_left.bind (run row10569Orientation.signs 18 0x10838073814370434380432040b842b6b062b29164b9b0a892b6b295ba94b984b184b174))).map Grid.toRows)
private def box10569_10_gram19_run0 : Option (Grid 12) := box10569_10_gram19_run0Rows.map Grid.ofRows
private theorem box10569_10_gram19_run0_eq : (box10569_10_gram18_left.bind (run row10569Orientation.signs 18 0x10838073814370434380432040b842b6b062b29164b9b0a892b6b295ba94b984b184b174)) = box10569_10_gram19_run0 := by decide +kernel

private theorem box10569_10_gram19_run : box10569_10_gram18_left.bind (run row10569Orientation.signs 18 0x10838073814370434380432040b842b6b062b29164b9b0a892b6b295ba94b984b184b174) = box10569_10_gram19_run0 :=
  box10569_10_gram19_run0_eq

def box10569_10_gram19 : Tree 12 := .close 18 0x10838073814370434380432040b842b6b062b29164b9b0a892b6b295ba94b984b184b174
private theorem box10569_10_gram19_checked : box10569_10_gram19.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram18_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram19_run (by decide +kernel)

private theorem box10569_10_gram20_run : box10569_10_gram18_right.bind (run row10569Orientation.signs 0 0x0) = box10569_10_gram18_right :=
  run_from_zero row10569Orientation.signs 0 box10569_10_gram18_right

private def box10569_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram18_right 0 0 7 8 (95682282005354) false).map Grid.toRows)
private def box10569_10_gram20_left : Option (Grid 12) := box10569_10_gram20_leftRows.map Grid.ofRows
private theorem box10569_10_gram20_left_eq : splitChild? row10569Orientation.signs box10569_10_gram18_right 0 0 7 8 (95682282005354) false = box10569_10_gram20_left := by decide +kernel

private def box10569_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram18_right 0 0 7 8 (95682282005354) true).map Grid.toRows)
private def box10569_10_gram20_right : Option (Grid 12) := box10569_10_gram20_rightRows.map Grid.ofRows
private theorem box10569_10_gram20_right_eq : splitChild? row10569Orientation.signs box10569_10_gram18_right 0 0 7 8 (95682282005354) true = box10569_10_gram20_right := by decide +kernel

private def box10569_10_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram20_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_10_gram21_run0 : Option (Grid 12) := box10569_10_gram21_run0Rows.map Grid.ofRows
private theorem box10569_10_gram21_run0_eq : (box10569_10_gram20_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_10_gram21_run0 := by decide +kernel

private theorem box10569_10_gram21_run : box10569_10_gram20_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_10_gram21_run0 :=
  box10569_10_gram21_run0_eq

def box10569_10_gram21 : Tree 12 := .close 2 0x30414387
private theorem box10569_10_gram21_checked : box10569_10_gram21.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram20_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram21_run (by decide +kernel)

private def box10569_10_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram20_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_10_gram22_run0 : Option (Grid 12) := box10569_10_gram22_run0Rows.map Grid.ofRows
private theorem box10569_10_gram22_run0_eq : (box10569_10_gram20_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_10_gram22_run0 := by decide +kernel

private theorem box10569_10_gram22_run : box10569_10_gram20_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_10_gram22_run0 :=
  box10569_10_gram22_run0_eq

def box10569_10_gram22 : Tree 12 := .close 2 0x30414387
private theorem box10569_10_gram22_checked : box10569_10_gram22.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram20_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram22_run (by decide +kernel)

def box10569_10_gram20 : Tree 12 := .split 0 0x0 7 8 (95682282005354) box10569_10_gram21 box10569_10_gram22
private theorem box10569_10_gram20_checked : box10569_10_gram20.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram18_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram20_run box10569_10_gram20_left_eq box10569_10_gram20_right_eq box10569_10_gram21_checked box10569_10_gram22_checked

def box10569_10_gram18 : Tree 12 := .split 14 0xb07360a886a0b7a8b3a8a387ba94a894b984987498a7a87481747083 4 11 (-92325316922573) box10569_10_gram19 box10569_10_gram20
private theorem box10569_10_gram18_checked : box10569_10_gram18.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram17_left = true :=
  Tree.checkToFrom_split_eq box10569_10_gram18_run box10569_10_gram18_left_eq box10569_10_gram18_right_eq box10569_10_gram19_checked box10569_10_gram20_checked

private def box10569_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram17_right.bind (run row10569Orientation.signs 32 0x4397b0a680a34031431060a893a7a397439787a380a3403186a0431093a893a7a3974397403193a893a7a39793a893a7a397439793a893a7a397b791a041703193a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873))).map Grid.toRows)
private def box10569_10_gram23_run0 : Option (Grid 12) := box10569_10_gram23_run0Rows.map Grid.ofRows
private theorem box10569_10_gram23_run0_eq : (box10569_10_gram17_right.bind (run row10569Orientation.signs 32 0x4397b0a680a34031431060a893a7a397439787a380a3403186a0431093a893a7a3974397403193a893a7a39793a893a7a397439793a893a7a397b791a041703193a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873)) = box10569_10_gram23_run0 := by decide +kernel

private def box10569_10_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram23_run0.bind (run row10569Orientation.signs 16 0x4397b0a680a34031431060a893a7a397439787a380a3403186a0431093a893a7))).map Grid.toRows)
private def box10569_10_gram23_run32 : Option (Grid 12) := box10569_10_gram23_run32Rows.map Grid.ofRows
private theorem box10569_10_gram23_run32_eq : (box10569_10_gram23_run0.bind (run row10569Orientation.signs 16 0x4397b0a680a34031431060a893a7a397439787a380a3403186a0431093a893a7)) = box10569_10_gram23_run32 := by decide +kernel

private theorem box10569_10_gram23_run : box10569_10_gram17_right.bind (run row10569Orientation.signs 48 0x4397b0a680a34031431060a893a7a397439787a380a3403186a0431093a893a7a3974397403193a893a7a39793a893a7a397439793a893a7a397b791a041703193a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873) = box10569_10_gram23_run32 :=
  run_from_eq row10569Orientation.signs 32 16 0x4397b0a680a34031431060a893a7a397439787a380a3403186a0431093a893a7a3974397403193a893a7a39793a893a7a397439793a893a7a397b791a041703193a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873 box10569_10_gram23_run0_eq (box10569_10_gram23_run32_eq)

private def box10569_10_gram23_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram23_run32 0 0 4 11 (-92325316922573) false).map Grid.toRows)
private def box10569_10_gram23_left : Option (Grid 12) := box10569_10_gram23_leftRows.map Grid.ofRows
private theorem box10569_10_gram23_left_eq : splitChild? row10569Orientation.signs box10569_10_gram23_run32 0 0 4 11 (-92325316922573) false = box10569_10_gram23_left := by decide +kernel

private def box10569_10_gram23_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram23_run32 0 0 4 11 (-92325316922573) true).map Grid.toRows)
private def box10569_10_gram23_right : Option (Grid 12) := box10569_10_gram23_rightRows.map Grid.ofRows
private theorem box10569_10_gram23_right_eq : splitChild? row10569Orientation.signs box10569_10_gram23_run32 0 0 4 11 (-92325316922573) true = box10569_10_gram23_right := by decide +kernel

private def box10569_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram23_left.bind (run row10569Orientation.signs 1 0x90a4))).map Grid.toRows)
private def box10569_10_gram24_run0 : Option (Grid 12) := box10569_10_gram24_run0Rows.map Grid.ofRows
private theorem box10569_10_gram24_run0_eq : (box10569_10_gram23_left.bind (run row10569Orientation.signs 1 0x90a4)) = box10569_10_gram24_run0 := by decide +kernel

private theorem box10569_10_gram24_run : box10569_10_gram23_left.bind (run row10569Orientation.signs 1 0x90a4) = box10569_10_gram24_run0 :=
  box10569_10_gram24_run0_eq

private def box10569_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram24_run0 0 0 4 11 (-103645249932293) false).map Grid.toRows)
private def box10569_10_gram24_left : Option (Grid 12) := box10569_10_gram24_leftRows.map Grid.ofRows
private theorem box10569_10_gram24_left_eq : splitChild? row10569Orientation.signs box10569_10_gram24_run0 0 0 4 11 (-103645249932293) false = box10569_10_gram24_left := by decide +kernel

private def box10569_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram24_run0 0 0 4 11 (-103645249932293) true).map Grid.toRows)
private def box10569_10_gram24_right : Option (Grid 12) := box10569_10_gram24_rightRows.map Grid.ofRows
private theorem box10569_10_gram24_right_eq : splitChild? row10569Orientation.signs box10569_10_gram24_run0 0 0 4 11 (-103645249932293) true = box10569_10_gram24_right := by decide +kernel

private def box10569_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram24_left.bind (run row10569Orientation.signs 4 0x2130329092309031))).map Grid.toRows)
private def box10569_10_gram25_run0 : Option (Grid 12) := box10569_10_gram25_run0Rows.map Grid.ofRows
private theorem box10569_10_gram25_run0_eq : (box10569_10_gram24_left.bind (run row10569Orientation.signs 4 0x2130329092309031)) = box10569_10_gram25_run0 := by decide +kernel

private theorem box10569_10_gram25_run : box10569_10_gram24_left.bind (run row10569Orientation.signs 4 0x2130329092309031) = box10569_10_gram25_run0 :=
  box10569_10_gram25_run0_eq

private def box10569_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram25_run0 0 0 7 8 (118761879387527) false).map Grid.toRows)
private def box10569_10_gram25_left : Option (Grid 12) := box10569_10_gram25_leftRows.map Grid.ofRows
private theorem box10569_10_gram25_left_eq : splitChild? row10569Orientation.signs box10569_10_gram25_run0 0 0 7 8 (118761879387527) false = box10569_10_gram25_left := by decide +kernel

private def box10569_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram25_run0 0 0 7 8 (118761879387527) true).map Grid.toRows)
private def box10569_10_gram25_right : Option (Grid 12) := box10569_10_gram25_rightRows.map Grid.ofRows
private theorem box10569_10_gram25_right_eq : splitChild? row10569Orientation.signs box10569_10_gram25_run0 0 0 7 8 (118761879387527) true = box10569_10_gram25_right := by decide +kernel

private def box10569_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram25_left.bind (run row10569Orientation.signs 11 0xb09660b490a4b984b084908498744031438798a4a874))).map Grid.toRows)
private def box10569_10_gram26_run0 : Option (Grid 12) := box10569_10_gram26_run0Rows.map Grid.ofRows
private theorem box10569_10_gram26_run0_eq : (box10569_10_gram25_left.bind (run row10569Orientation.signs 11 0xb09660b490a4b984b084908498744031438798a4a874)) = box10569_10_gram26_run0 := by decide +kernel

private theorem box10569_10_gram26_run : box10569_10_gram25_left.bind (run row10569Orientation.signs 11 0xb09660b490a4b984b084908498744031438798a4a874) = box10569_10_gram26_run0 :=
  box10569_10_gram26_run0_eq

def box10569_10_gram26 : Tree 12 := .close 11 0xb09660b490a4b984b084908498744031438798a4a874
private theorem box10569_10_gram26_checked : box10569_10_gram26.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram25_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram26_run (by decide +kernel)

private def box10569_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram25_right.bind (run row10569Orientation.signs 32 0x321032ba21b9b3a8a39792b6b296a2b5ba94b984b1849874817487a3b293926392b16390329063bab9a8b3a893a893a7a387b2a698a4ba94ba84b984b184987481747183a873))).map Grid.toRows)
private def box10569_10_gram27_run0 : Option (Grid 12) := box10569_10_gram27_run0Rows.map Grid.ofRows
private theorem box10569_10_gram27_run0_eq : (box10569_10_gram25_right.bind (run row10569Orientation.signs 32 0x321032ba21b9b3a8a39792b6b296a2b5ba94b984b1849874817487a3b293926392b16390329063bab9a8b3a893a893a7a387b2a698a4ba94ba84b984b184987481747183a873)) = box10569_10_gram27_run0 := by decide +kernel

private def box10569_10_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram27_run0.bind (run row10569Orientation.signs 3 0x321032ba21b9))).map Grid.toRows)
private def box10569_10_gram27_run32 : Option (Grid 12) := box10569_10_gram27_run32Rows.map Grid.ofRows
private theorem box10569_10_gram27_run32_eq : (box10569_10_gram27_run0.bind (run row10569Orientation.signs 3 0x321032ba21b9)) = box10569_10_gram27_run32 := by decide +kernel

private theorem box10569_10_gram27_run : box10569_10_gram25_right.bind (run row10569Orientation.signs 35 0x321032ba21b9b3a8a39792b6b296a2b5ba94b984b1849874817487a3b293926392b16390329063bab9a8b3a893a893a7a387b2a698a4ba94ba84b984b184987481747183a873) = box10569_10_gram27_run32 :=
  run_from_eq row10569Orientation.signs 32 3 0x321032ba21b9b3a8a39792b6b296a2b5ba94b984b1849874817487a3b293926392b16390329063bab9a8b3a893a893a7a387b2a698a4ba94ba84b984b184987481747183a873 box10569_10_gram27_run0_eq (box10569_10_gram27_run32_eq)

def box10569_10_gram27 : Tree 12 := .close 35 0x321032ba21b9b3a8a39792b6b296a2b5ba94b984b1849874817487a3b293926392b16390329063bab9a8b3a893a893a7a387b2a698a4ba94ba84b984b184987481747183a873
private theorem box10569_10_gram27_checked : box10569_10_gram27.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram27_run (by decide +kernel)

def box10569_10_gram25 : Tree 12 := .split 4 0x2130329092309031 7 8 (118761879387527) box10569_10_gram26 box10569_10_gram27
private theorem box10569_10_gram25_checked : box10569_10_gram25.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box10569_10_gram25_run box10569_10_gram25_left_eq box10569_10_gram25_right_eq box10569_10_gram26_checked box10569_10_gram27_checked

private def box10569_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram24_right.bind (run row10569Orientation.signs 6 0x72a3213032909230b9849031))).map Grid.toRows)
private def box10569_10_gram28_run0 : Option (Grid 12) := box10569_10_gram28_run0Rows.map Grid.ofRows
private theorem box10569_10_gram28_run0_eq : (box10569_10_gram24_right.bind (run row10569Orientation.signs 6 0x72a3213032909230b9849031)) = box10569_10_gram28_run0 := by decide +kernel

private theorem box10569_10_gram28_run : box10569_10_gram24_right.bind (run row10569Orientation.signs 6 0x72a3213032909230b9849031) = box10569_10_gram28_run0 :=
  box10569_10_gram28_run0_eq

private def box10569_10_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram28_run0 0 0 7 8 (118761879387527) false).map Grid.toRows)
private def box10569_10_gram28_left : Option (Grid 12) := box10569_10_gram28_leftRows.map Grid.ofRows
private theorem box10569_10_gram28_left_eq : splitChild? row10569Orientation.signs box10569_10_gram28_run0 0 0 7 8 (118761879387527) false = box10569_10_gram28_left := by decide +kernel

private def box10569_10_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram28_run0 0 0 7 8 (118761879387527) true).map Grid.toRows)
private def box10569_10_gram28_right : Option (Grid 12) := box10569_10_gram28_rightRows.map Grid.ofRows
private theorem box10569_10_gram28_right_eq : splitChild? row10569Orientation.signs box10569_10_gram28_run0 0 0 7 8 (118761879387527) true = box10569_10_gram28_right := by decide +kernel

private def box10569_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram28_left.bind (run row10569Orientation.signs 22 0x21b992b6b296b9849874b2a3a29392b1b27132909230723093a898a793a7ba87b387a387b784b184a8748174))).map Grid.toRows)
private def box10569_10_gram29_run0 : Option (Grid 12) := box10569_10_gram29_run0Rows.map Grid.ofRows
private theorem box10569_10_gram29_run0_eq : (box10569_10_gram28_left.bind (run row10569Orientation.signs 22 0x21b992b6b296b9849874b2a3a29392b1b27132909230723093a898a793a7ba87b387a387b784b184a8748174)) = box10569_10_gram29_run0 := by decide +kernel

private theorem box10569_10_gram29_run : box10569_10_gram28_left.bind (run row10569Orientation.signs 22 0x21b992b6b296b9849874b2a3a29392b1b27132909230723093a898a793a7ba87b387a387b784b184a8748174) = box10569_10_gram29_run0 :=
  box10569_10_gram29_run0_eq

def box10569_10_gram29 : Tree 12 := .close 22 0x21b992b6b296b9849874b2a3a29392b1b27132909230723093a898a793a7ba87b387a387b784b184a8748174
private theorem box10569_10_gram29_checked : box10569_10_gram29.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram28_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram29_run (by decide +kernel)

private def box10569_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram28_right.bind (run row10569Orientation.signs 32 0xb0626052b29065a850a8b09690a4b984b084987487a3b29392b1a04190314031329085ba43a9b3a893a893a7a3874387b2a698a491a4ba94b984b1849874a17481747183a873))).map Grid.toRows)
private def box10569_10_gram30_run0 : Option (Grid 12) := box10569_10_gram30_run0Rows.map Grid.ofRows
private theorem box10569_10_gram30_run0_eq : (box10569_10_gram28_right.bind (run row10569Orientation.signs 32 0xb0626052b29065a850a8b09690a4b984b084987487a3b29392b1a04190314031329085ba43a9b3a893a893a7a3874387b2a698a491a4ba94b984b1849874a17481747183a873)) = box10569_10_gram30_run0 := by decide +kernel

private def box10569_10_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram30_run0.bind (run row10569Orientation.signs 3 0xb0626052b290))).map Grid.toRows)
private def box10569_10_gram30_run32 : Option (Grid 12) := box10569_10_gram30_run32Rows.map Grid.ofRows
private theorem box10569_10_gram30_run32_eq : (box10569_10_gram30_run0.bind (run row10569Orientation.signs 3 0xb0626052b290)) = box10569_10_gram30_run32 := by decide +kernel

private theorem box10569_10_gram30_run : box10569_10_gram28_right.bind (run row10569Orientation.signs 35 0xb0626052b29065a850a8b09690a4b984b084987487a3b29392b1a04190314031329085ba43a9b3a893a893a7a3874387b2a698a491a4ba94b984b1849874a17481747183a873) = box10569_10_gram30_run32 :=
  run_from_eq row10569Orientation.signs 32 3 0xb0626052b29065a850a8b09690a4b984b084987487a3b29392b1a04190314031329085ba43a9b3a893a893a7a3874387b2a698a491a4ba94b984b1849874a17481747183a873 box10569_10_gram30_run0_eq (box10569_10_gram30_run32_eq)

def box10569_10_gram30 : Tree 12 := .close 35 0xb0626052b29065a850a8b09690a4b984b084987487a3b29392b1a04190314031329085ba43a9b3a893a893a7a3874387b2a698a491a4ba94b984b1849874a17481747183a873
private theorem box10569_10_gram30_checked : box10569_10_gram30.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram28_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram30_run (by decide +kernel)

def box10569_10_gram28 : Tree 12 := .split 6 0x72a3213032909230b9849031 7 8 (118761879387527) box10569_10_gram29 box10569_10_gram30
private theorem box10569_10_gram28_checked : box10569_10_gram28.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram28_run box10569_10_gram28_left_eq box10569_10_gram28_right_eq box10569_10_gram29_checked box10569_10_gram30_checked

def box10569_10_gram24 : Tree 12 := .split 1 0x90a4 4 11 (-103645249932293) box10569_10_gram25 box10569_10_gram28
private theorem box10569_10_gram24_checked : box10569_10_gram24.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram23_left = true :=
  Tree.checkToFrom_split_eq box10569_10_gram24_run box10569_10_gram24_left_eq box10569_10_gram24_right_eq box10569_10_gram25_checked box10569_10_gram28_checked

private def box10569_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram23_right.bind (run row10569Orientation.signs 8 0x85ba90a4ba94b984b074708340314310))).map Grid.toRows)
private def box10569_10_gram31_run0 : Option (Grid 12) := box10569_10_gram31_run0Rows.map Grid.ofRows
private theorem box10569_10_gram31_run0_eq : (box10569_10_gram23_right.bind (run row10569Orientation.signs 8 0x85ba90a4ba94b984b074708340314310)) = box10569_10_gram31_run0 := by decide +kernel

private theorem box10569_10_gram31_run : box10569_10_gram23_right.bind (run row10569Orientation.signs 8 0x85ba90a4ba94b984b074708340314310) = box10569_10_gram31_run0 :=
  box10569_10_gram31_run0_eq

private def box10569_10_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram31_run0 0 0 4 11 (-81005383912853) false).map Grid.toRows)
private def box10569_10_gram31_left : Option (Grid 12) := box10569_10_gram31_leftRows.map Grid.ofRows
private theorem box10569_10_gram31_left_eq : splitChild? row10569Orientation.signs box10569_10_gram31_run0 0 0 4 11 (-81005383912853) false = box10569_10_gram31_left := by decide +kernel

private def box10569_10_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram31_run0 0 0 4 11 (-81005383912853) true).map Grid.toRows)
private def box10569_10_gram31_right : Option (Grid 12) := box10569_10_gram31_rightRows.map Grid.ofRows
private theorem box10569_10_gram31_right_eq : splitChild? row10569Orientation.signs box10569_10_gram31_run0 0 0 4 11 (-81005383912853) true = box10569_10_gram31_right := by decide +kernel

private def box10569_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram31_left.bind (run row10569Orientation.signs 9 0x21303290923086ba85bab2a698b4ba949031))).map Grid.toRows)
private def box10569_10_gram32_run0 : Option (Grid 12) := box10569_10_gram32_run0Rows.map Grid.ofRows
private theorem box10569_10_gram32_run0_eq : (box10569_10_gram31_left.bind (run row10569Orientation.signs 9 0x21303290923086ba85bab2a698b4ba949031)) = box10569_10_gram32_run0 := by decide +kernel

private theorem box10569_10_gram32_run : box10569_10_gram31_left.bind (run row10569Orientation.signs 9 0x21303290923086ba85bab2a698b4ba949031) = box10569_10_gram32_run0 :=
  box10569_10_gram32_run0_eq

private def box10569_10_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram32_run0 0 0 7 8 (118761879387527) false).map Grid.toRows)
private def box10569_10_gram32_left : Option (Grid 12) := box10569_10_gram32_leftRows.map Grid.ofRows
private theorem box10569_10_gram32_left_eq : splitChild? row10569Orientation.signs box10569_10_gram32_run0 0 0 7 8 (118761879387527) false = box10569_10_gram32_left := by decide +kernel

private def box10569_10_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram32_run0 0 0 7 8 (118761879387527) true).map Grid.toRows)
private def box10569_10_gram32_right : Option (Grid 12) := box10569_10_gram32_rightRows.map Grid.ofRows
private theorem box10569_10_gram32_right_eq : splitChild? row10569Orientation.signs box10569_10_gram32_run0 0 0 7 8 (118761879387527) true = box10569_10_gram32_right := by decide +kernel

private def box10569_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram32_left.bind (run row10569Orientation.signs 24 0x60b4b08440b3b0626052b2918031923064b965a8b3a8b0a860a850a893a7a387438792b6ba94b984b184a87498748174))).map Grid.toRows)
private def box10569_10_gram33_run0 : Option (Grid 12) := box10569_10_gram33_run0Rows.map Grid.ofRows
private theorem box10569_10_gram33_run0_eq : (box10569_10_gram32_left.bind (run row10569Orientation.signs 24 0x60b4b08440b3b0626052b2918031923064b965a8b3a8b0a860a850a893a7a387438792b6ba94b984b184a87498748174)) = box10569_10_gram33_run0 := by decide +kernel

private theorem box10569_10_gram33_run : box10569_10_gram32_left.bind (run row10569Orientation.signs 24 0x60b4b08440b3b0626052b2918031923064b965a8b3a8b0a860a850a893a7a387438792b6ba94b984b184a87498748174) = box10569_10_gram33_run0 :=
  box10569_10_gram33_run0_eq

def box10569_10_gram33 : Tree 12 := .close 24 0x60b4b08440b3b0626052b2918031923064b965a8b3a8b0a860a850a893a7a387438792b6ba94b984b184a87498748174
private theorem box10569_10_gram33_checked : box10569_10_gram33.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram32_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram33_run (by decide +kernel)

private def box10569_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram32_right.bind (run row10569Orientation.signs 24 0x312021ba32a6a2b5b184817487a3b2a37183a25332a0329053bab3a893a863a853a8a387a2b5ba94b98498748174a873))).map Grid.toRows)
private def box10569_10_gram34_run0 : Option (Grid 12) := box10569_10_gram34_run0Rows.map Grid.ofRows
private theorem box10569_10_gram34_run0_eq : (box10569_10_gram32_right.bind (run row10569Orientation.signs 24 0x312021ba32a6a2b5b184817487a3b2a37183a25332a0329053bab3a893a863a853a8a387a2b5ba94b98498748174a873)) = box10569_10_gram34_run0 := by decide +kernel

private theorem box10569_10_gram34_run : box10569_10_gram32_right.bind (run row10569Orientation.signs 24 0x312021ba32a6a2b5b184817487a3b2a37183a25332a0329053bab3a893a863a853a8a387a2b5ba94b98498748174a873) = box10569_10_gram34_run0 :=
  box10569_10_gram34_run0_eq

def box10569_10_gram34 : Tree 12 := .close 24 0x312021ba32a6a2b5b184817487a3b2a37183a25332a0329053bab3a893a863a853a8a387a2b5ba94b98498748174a873
private theorem box10569_10_gram34_checked : box10569_10_gram34.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram32_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram34_run (by decide +kernel)

def box10569_10_gram32 : Tree 12 := .split 9 0x21303290923086ba85bab2a698b4ba949031 7 8 (118761879387527) box10569_10_gram33 box10569_10_gram34
private theorem box10569_10_gram32_checked : box10569_10_gram32.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram31_left = true :=
  Tree.checkToFrom_split_eq box10569_10_gram32_run box10569_10_gram32_left_eq box10569_10_gram32_right_eq box10569_10_gram33_checked box10569_10_gram34_checked

private def box10569_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram31_right.bind (run row10569Orientation.signs 32 0x82a6a2b582b5b2a5a26363a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b08486ba85b9b387b2a698b4ba94b794b984b7849031))).map Grid.toRows)
private def box10569_10_gram35_run0 : Option (Grid 12) := box10569_10_gram35_run0Rows.map Grid.ofRows
private theorem box10569_10_gram35_run0_eq : (box10569_10_gram31_right.bind (run row10569Orientation.signs 32 0x82a6a2b582b5b2a5a26363a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b08486ba85b9b387b2a698b4ba94b794b984b7849031)) = box10569_10_gram35_run0 := by decide +kernel

private def box10569_10_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram35_run0.bind (run row10569Orientation.signs 2 0x82a6a2b5))).map Grid.toRows)
private def box10569_10_gram35_run32 : Option (Grid 12) := box10569_10_gram35_run32Rows.map Grid.ofRows
private theorem box10569_10_gram35_run32_eq : (box10569_10_gram35_run0.bind (run row10569Orientation.signs 2 0x82a6a2b5)) = box10569_10_gram35_run32 := by decide +kernel

private theorem box10569_10_gram35_run : box10569_10_gram31_right.bind (run row10569Orientation.signs 34 0x82a6a2b582b5b2a5a26363a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b08486ba85b9b387b2a698b4ba94b794b984b7849031) = box10569_10_gram35_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0x82a6a2b582b5b2a5a26363a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b08486ba85b9b387b2a698b4ba94b794b984b7849031 box10569_10_gram35_run0_eq (box10569_10_gram35_run32_eq)

def box10569_10_gram35 : Tree 12 := .close 34 0x82a6a2b582b5b2a5a26363a0b2a082a032a0a2b5a0b5b2a3b0625062605232a03290823065a863a860a850a8a2b5b08486ba85b9b387b2a698b4ba94b794b984b7849031
private theorem box10569_10_gram35_checked : box10569_10_gram35.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram31_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram35_run (by decide +kernel)

def box10569_10_gram31 : Tree 12 := .split 8 0x85ba90a4ba94b984b074708340314310 4 11 (-81005383912853) box10569_10_gram32 box10569_10_gram35
private theorem box10569_10_gram31_checked : box10569_10_gram31.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram23_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram31_run box10569_10_gram31_left_eq box10569_10_gram31_right_eq box10569_10_gram32_checked box10569_10_gram35_checked

def box10569_10_gram23 : Tree 12 := .split 48 0x4397b0a680a34031431060a893a7a397439787a380a3403186a0431093a893a7a3974397403193a893a7a39793a893a7a397439793a893a7a397b791a041703193a893a7a387438791a4a17487a37183632060a8a387b784b18498748174a873 4 11 (-92325316922573) box10569_10_gram24 box10569_10_gram31
private theorem box10569_10_gram23_checked : box10569_10_gram23.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram17_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram23_run box10569_10_gram23_left_eq box10569_10_gram23_right_eq box10569_10_gram24_checked box10569_10_gram31_checked

def box10569_10_gram17 : Tree 12 := .split 0 0x0 7 8 (108855660793512) box10569_10_gram18 box10569_10_gram23
private theorem box10569_10_gram17_checked : box10569_10_gram17.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram16_left = true :=
  Tree.checkToFrom_split_eq box10569_10_gram17_run box10569_10_gram17_left_eq box10569_10_gram17_right_eq box10569_10_gram18_checked box10569_10_gram23_checked

private def box10569_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184))).map Grid.toRows)
private def box10569_10_gram36_run0 : Option (Grid 12) := box10569_10_gram36_run0Rows.map Grid.ofRows
private theorem box10569_10_gram36_run0_eq : (box10569_10_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184)) = box10569_10_gram36_run0 := by decide +kernel

private theorem box10569_10_gram36_run : box10569_10_gram16_right.bind (run row10569Orientation.signs 7 0x85baba85b2a698b4ba94b984b184) = box10569_10_gram36_run0 :=
  box10569_10_gram36_run0_eq

private def box10569_10_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram36_run0 0 0 7 8 (108394509901448) false).map Grid.toRows)
private def box10569_10_gram36_left : Option (Grid 12) := box10569_10_gram36_leftRows.map Grid.ofRows
private theorem box10569_10_gram36_left_eq : splitChild? row10569Orientation.signs box10569_10_gram36_run0 0 0 7 8 (108394509901448) false = box10569_10_gram36_left := by decide +kernel

private def box10569_10_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram36_run0 0 0 7 8 (108394509901448) true).map Grid.toRows)
private def box10569_10_gram36_right : Option (Grid 12) := box10569_10_gram36_rightRows.map Grid.ofRows
private theorem box10569_10_gram36_right_eq : splitChild? row10569Orientation.signs box10569_10_gram36_run0 0 0 7 8 (108394509901448) true = box10569_10_gram36_right := by decide +kernel

private def box10569_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram36_left.bind (run row10569Orientation.signs 11 0xba8585baba8585baba8585bab198a894987481747083))).map Grid.toRows)
private def box10569_10_gram37_run0 : Option (Grid 12) := box10569_10_gram37_run0Rows.map Grid.ofRows
private theorem box10569_10_gram37_run0_eq : (box10569_10_gram36_left.bind (run row10569Orientation.signs 11 0xba8585baba8585baba8585bab198a894987481747083)) = box10569_10_gram37_run0 := by decide +kernel

private theorem box10569_10_gram37_run : box10569_10_gram36_left.bind (run row10569Orientation.signs 11 0xba8585baba8585baba8585bab198a894987481747083) = box10569_10_gram37_run0 :=
  box10569_10_gram37_run0_eq

private def box10569_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram37_run0 0 0 4 11 (-47045584883691) false).map Grid.toRows)
private def box10569_10_gram37_left : Option (Grid 12) := box10569_10_gram37_leftRows.map Grid.ofRows
private theorem box10569_10_gram37_left_eq : splitChild? row10569Orientation.signs box10569_10_gram37_run0 0 0 4 11 (-47045584883691) false = box10569_10_gram37_left := by decide +kernel

private def box10569_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram37_run0 0 0 4 11 (-47045584883691) true).map Grid.toRows)
private def box10569_10_gram37_right : Option (Grid 12) := box10569_10_gram37_rightRows.map Grid.ofRows
private theorem box10569_10_gram37_right_eq : splitChild? row10569Orientation.signs box10569_10_gram37_run0 0 0 4 11 (-47045584883691) true = box10569_10_gram37_right := by decide +kernel

private theorem box10569_10_gram38_run : box10569_10_gram37_left.bind (run row10569Orientation.signs 0 0x0) = box10569_10_gram37_left :=
  run_from_zero row10569Orientation.signs 0 box10569_10_gram37_left

private def box10569_10_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram37_left 0 0 7 8 (95451706559322) false).map Grid.toRows)
private def box10569_10_gram38_left : Option (Grid 12) := box10569_10_gram38_leftRows.map Grid.ofRows
private theorem box10569_10_gram38_left_eq : splitChild? row10569Orientation.signs box10569_10_gram37_left 0 0 7 8 (95451706559322) false = box10569_10_gram38_left := by decide +kernel

private def box10569_10_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_10_gram37_left 0 0 7 8 (95451706559322) true).map Grid.toRows)
private def box10569_10_gram38_right : Option (Grid 12) := box10569_10_gram38_rightRows.map Grid.ofRows
private theorem box10569_10_gram38_right_eq : splitChild? row10569Orientation.signs box10569_10_gram37_left 0 0 7 8 (95451706559322) true = box10569_10_gram38_right := by decide +kernel

private def box10569_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram38_left.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_10_gram39_run0 : Option (Grid 12) := box10569_10_gram39_run0Rows.map Grid.ofRows
private theorem box10569_10_gram39_run0_eq : (box10569_10_gram38_left.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_10_gram39_run0 := by decide +kernel

private theorem box10569_10_gram39_run : box10569_10_gram38_left.bind (run row10569Orientation.signs 2 0x30414387) = box10569_10_gram39_run0 :=
  box10569_10_gram39_run0_eq

def box10569_10_gram39 : Tree 12 := .close 2 0x30414387
private theorem box10569_10_gram39_checked : box10569_10_gram39.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram38_left = true :=
  Tree.checkToFrom_close_eq box10569_10_gram39_run (by decide +kernel)

private def box10569_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram38_right.bind (run row10569Orientation.signs 2 0x30414387))).map Grid.toRows)
private def box10569_10_gram40_run0 : Option (Grid 12) := box10569_10_gram40_run0Rows.map Grid.ofRows
private theorem box10569_10_gram40_run0_eq : (box10569_10_gram38_right.bind (run row10569Orientation.signs 2 0x30414387)) = box10569_10_gram40_run0 := by decide +kernel

private theorem box10569_10_gram40_run : box10569_10_gram38_right.bind (run row10569Orientation.signs 2 0x30414387) = box10569_10_gram40_run0 :=
  box10569_10_gram40_run0_eq

def box10569_10_gram40 : Tree 12 := .close 2 0x30414387
private theorem box10569_10_gram40_checked : box10569_10_gram40.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram38_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram40_run (by decide +kernel)

def box10569_10_gram38 : Tree 12 := .split 0 0x0 7 8 (95451706559322) box10569_10_gram39 box10569_10_gram40
private theorem box10569_10_gram38_checked : box10569_10_gram38.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram37_left = true :=
  Tree.checkToFrom_split_eq box10569_10_gram38_run box10569_10_gram38_left_eq box10569_10_gram38_right_eq box10569_10_gram39_checked box10569_10_gram40_checked

private def box10569_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram37_right.bind (run row10569Orientation.signs 25 0x20a88296a2b5a894a07492b1b2a1403182302130321021ba86b943b8b387b2a6a2b5b2a5b1a598b4b1a4ba94b794b984b784))).map Grid.toRows)
private def box10569_10_gram41_run0 : Option (Grid 12) := box10569_10_gram41_run0Rows.map Grid.ofRows
private theorem box10569_10_gram41_run0_eq : (box10569_10_gram37_right.bind (run row10569Orientation.signs 25 0x20a88296a2b5a894a07492b1b2a1403182302130321021ba86b943b8b387b2a6a2b5b2a5b1a598b4b1a4ba94b794b984b784)) = box10569_10_gram41_run0 := by decide +kernel

private theorem box10569_10_gram41_run : box10569_10_gram37_right.bind (run row10569Orientation.signs 25 0x20a88296a2b5a894a07492b1b2a1403182302130321021ba86b943b8b387b2a6a2b5b2a5b1a598b4b1a4ba94b794b984b784) = box10569_10_gram41_run0 :=
  box10569_10_gram41_run0_eq

def box10569_10_gram41 : Tree 12 := .close 25 0x20a88296a2b5a894a07492b1b2a1403182302130321021ba86b943b8b387b2a6a2b5b2a5b1a598b4b1a4ba94b794b984b784
private theorem box10569_10_gram41_checked : box10569_10_gram41.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram41_run (by decide +kernel)

def box10569_10_gram37 : Tree 12 := .split 11 0xba8585baba8585baba8585bab198a894987481747083 4 11 (-47045584883691) box10569_10_gram38 box10569_10_gram41
private theorem box10569_10_gram37_checked : box10569_10_gram37.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram36_left = true :=
  Tree.checkToFrom_split_eq box10569_10_gram37_run box10569_10_gram37_left_eq box10569_10_gram37_right_eq box10569_10_gram38_checked box10569_10_gram41_checked

private def box10569_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_10_gram36_right.bind (run row10569Orientation.signs 26 0x65a0652060a850a880a6a08550626052a04185b995a865a860a850a8a1747183a04186ba85b9ba94b9849874a17481747183a873))).map Grid.toRows)
private def box10569_10_gram42_run0 : Option (Grid 12) := box10569_10_gram42_run0Rows.map Grid.ofRows
private theorem box10569_10_gram42_run0_eq : (box10569_10_gram36_right.bind (run row10569Orientation.signs 26 0x65a0652060a850a880a6a08550626052a04185b995a865a860a850a8a1747183a04186ba85b9ba94b9849874a17481747183a873)) = box10569_10_gram42_run0 := by decide +kernel

private theorem box10569_10_gram42_run : box10569_10_gram36_right.bind (run row10569Orientation.signs 26 0x65a0652060a850a880a6a08550626052a04185b995a865a860a850a8a1747183a04186ba85b9ba94b9849874a17481747183a873) = box10569_10_gram42_run0 :=
  box10569_10_gram42_run0_eq

def box10569_10_gram42 : Tree 12 := .close 26 0x65a0652060a850a880a6a08550626052a04185b995a865a860a850a8a1747183a04186ba85b9ba94b9849874a17481747183a873
private theorem box10569_10_gram42_checked : box10569_10_gram42.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram36_right = true :=
  Tree.checkToFrom_close_eq box10569_10_gram42_run (by decide +kernel)

def box10569_10_gram36 : Tree 12 := .split 7 0x85baba85b2a698b4ba94b984b184 7 8 (108394509901448) box10569_10_gram37 box10569_10_gram42
private theorem box10569_10_gram36_checked : box10569_10_gram36.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram16_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram36_run box10569_10_gram36_left_eq box10569_10_gram36_right_eq box10569_10_gram37_checked box10569_10_gram42_checked

def box10569_10_gram16 : Tree 12 := .split 4 0x87a3987481744310 4 11 (-69685450903132) box10569_10_gram17 box10569_10_gram36
private theorem box10569_10_gram16_checked : box10569_10_gram16.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram14_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram16_run box10569_10_gram16_left_eq box10569_10_gram16_right_eq box10569_10_gram17_checked box10569_10_gram36_checked

def box10569_10_gram14 : Tree 12 := .split 11 0x43804031438043104031438043104031438040314380 7 8 (82508903217197) box10569_10_gram15 box10569_10_gram16
private theorem box10569_10_gram14_checked : box10569_10_gram14.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box10569_10_gram14_run box10569_10_gram14_left_eq box10569_10_gram14_right_eq box10569_10_gram15_checked box10569_10_gram16_checked

def box10569_10_gram0 : Tree 12 := .split 16 0x2130321021303210a0412130321061a991a451a4a1742130b4a8a19792a6a083 4 11 (-114965182942013) box10569_10_gram1 box10569_10_gram14
private theorem box10569_10_gram0_checked : box10569_10_gram0.checkToFrom row10569Orientation.signs (fun _ => false) box10569_10_start = true :=
  Tree.checkToFrom_split_eq box10569_10_gram0_run box10569_10_gram0_left_eq box10569_10_gram0_right_eq box10569_10_gram1_checked box10569_10_gram14_checked

def box10569_10 : CoherenceTree 12 := .box box10569_10_gram0

theorem box10569_10_checked : box10569_10.withAngles row10569Pattern row10569Orientation.signs row10569Cuts
    (fun _ _ => false) (207482242207841, 207851678114774) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row10569Pattern) (s := row10569Orientation.signs) (cuts := row10569Cuts)
    (finish := (fun _ _ => false)) (b := (207482242207841, 207851678114774)) (t := box10569_10_gram0)
    box10569_10_start_eq box10569_10_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
