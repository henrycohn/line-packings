module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box09.Bounds

/-! # Gram checks for row 10569 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_9_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram0_left.bind (run row10569Orientation.signs 11 0x40314380431040314380431040314380431040314380))).map Grid.toRows)
private def box10569_9_gram1_run0 : Option (Grid 12) := box10569_9_gram1_run0Rows.map Grid.ofRows
private theorem box10569_9_gram1_run0_eq : (box10569_9_gram0_left.bind (run row10569Orientation.signs 11 0x40314380431040314380431040314380431040314380)) = box10569_9_gram1_run0 := by decide +kernel

private theorem box10569_9_gram1_run : box10569_9_gram0_left.bind (run row10569Orientation.signs 11 0x40314380431040314380431040314380431040314380) = box10569_9_gram1_run0 :=
  box10569_9_gram1_run0_eq

private def box10569_9_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram1_run0 0 0 7 8 (82039429401664) false).map Grid.toRows)
private def box10569_9_gram1_left : Option (Grid 12) := box10569_9_gram1_leftRows.map Grid.ofRows
private theorem box10569_9_gram1_left_eq : splitChild? row10569Orientation.signs box10569_9_gram1_run0 0 0 7 8 (82039429401664) false = box10569_9_gram1_left := by decide +kernel

private def box10569_9_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram1_run0 0 0 7 8 (82039429401664) true).map Grid.toRows)
private def box10569_9_gram1_right : Option (Grid 12) := box10569_9_gram1_rightRows.map Grid.ofRows
private theorem box10569_9_gram1_right_eq : splitChild? row10569Orientation.signs box10569_9_gram1_run0 0 0 7 8 (82039429401664) true = box10569_9_gram1_right := by decide +kernel

private def box10569_9_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874))).map Grid.toRows)
private def box10569_9_gram2_run0 : Option (Grid 12) := box10569_9_gram2_run0Rows.map Grid.ofRows
private theorem box10569_9_gram2_run0_eq : (box10569_9_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874)) = box10569_9_gram2_run0 := by decide +kernel

private theorem box10569_9_gram2_run : box10569_9_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874) = box10569_9_gram2_run0 :=
  box10569_9_gram2_run0_eq

def box10569_9_gram2 : Tree 12 := .close 8 0xb29692b5b295b9849874b4a898a7a874
private theorem box10569_9_gram2_checked : box10569_9_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram2_run (by decide +kernel)

private def box10569_9_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram1_right.bind (run row10569Orientation.signs 6 0x43109874a341403143804310))).map Grid.toRows)
private def box10569_9_gram3_run0 : Option (Grid 12) := box10569_9_gram3_run0Rows.map Grid.ofRows
private theorem box10569_9_gram3_run0_eq : (box10569_9_gram1_right.bind (run row10569Orientation.signs 6 0x43109874a341403143804310)) = box10569_9_gram3_run0 := by decide +kernel

private theorem box10569_9_gram3_run : box10569_9_gram1_right.bind (run row10569Orientation.signs 6 0x43109874a341403143804310) = box10569_9_gram3_run0 :=
  box10569_9_gram3_run0_eq

private def box10569_9_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram3_run0 0 0 4 11 (-160649832626974) false).map Grid.toRows)
private def box10569_9_gram3_left : Option (Grid 12) := box10569_9_gram3_leftRows.map Grid.ofRows
private theorem box10569_9_gram3_left_eq : splitChild? row10569Orientation.signs box10569_9_gram3_run0 0 0 4 11 (-160649832626974) false = box10569_9_gram3_left := by decide +kernel

private def box10569_9_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram3_run0 0 0 4 11 (-160649832626974) true).map Grid.toRows)
private def box10569_9_gram3_right : Option (Grid 12) := box10569_9_gram3_rightRows.map Grid.ofRows
private theorem box10569_9_gram3_right_eq : splitChild? row10569Orientation.signs box10569_9_gram3_run0 0 0 4 11 (-160649832626974) true = box10569_9_gram3_right := by decide +kernel

private def box10569_9_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram3_left.bind (run row10569Orientation.signs 32 0xb4a0ba80b480a84080baa0b840b8a0b4b084b0524031438043b850b4b384b084b05450624031438043b860a86594b384403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384))).map Grid.toRows)
private def box10569_9_gram4_run0 : Option (Grid 12) := box10569_9_gram4_run0Rows.map Grid.ofRows
private theorem box10569_9_gram4_run0_eq : (box10569_9_gram3_left.bind (run row10569Orientation.signs 32 0xb4a0ba80b480a84080baa0b840b8a0b4b084b0524031438043b850b4b384b084b05450624031438043b860a86594b384403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384)) = box10569_9_gram4_run0 := by decide +kernel

private def box10569_9_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram4_run0.bind (run row10569Orientation.signs 3 0xb4a0ba80b480))).map Grid.toRows)
private def box10569_9_gram4_run32 : Option (Grid 12) := box10569_9_gram4_run32Rows.map Grid.ofRows
private theorem box10569_9_gram4_run32_eq : (box10569_9_gram4_run0.bind (run row10569Orientation.signs 3 0xb4a0ba80b480)) = box10569_9_gram4_run32 := by decide +kernel

private theorem box10569_9_gram4_run : box10569_9_gram3_left.bind (run row10569Orientation.signs 35 0xb4a0ba80b480a84080baa0b840b8a0b4b084b0524031438043b850b4b384b084b05450624031438043b860a86594b384403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384) = box10569_9_gram4_run32 :=
  run_from_eq row10569Orientation.signs 32 3 0xb4a0ba80b480a84080baa0b840b8a0b4b084b0524031438043b850b4b384b084b05450624031438043b860a86594b384403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384 box10569_9_gram4_run0_eq (box10569_9_gram4_run32_eq)

def box10569_9_gram4 : Tree 12 := .close 35 0xb4a0ba80b480a84080baa0b840b8a0b4b084b0524031438043b850b4b384b084b05450624031438043b860a86594b384403186ba64ba54ba43b8b3a7b295b7a4ba94b984b384
private theorem box10569_9_gram4_checked : box10569_9_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram3_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram4_run (by decide +kernel)

private def box10569_9_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4))).map Grid.toRows)
private def box10569_9_gram5_run0 : Option (Grid 12) := box10569_9_gram5_run0Rows.map Grid.ofRows
private theorem box10569_9_gram5_run0_eq : (box10569_9_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4)) = box10569_9_gram5_run0 := by decide +kernel

private theorem box10569_9_gram5_run : box10569_9_gram3_right.bind (run row10569Orientation.signs 2 0xb174b7a4) = box10569_9_gram5_run0 :=
  box10569_9_gram5_run0_eq

private def box10569_9_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram5_run0 0 0 7 8 (108799125623558) false).map Grid.toRows)
private def box10569_9_gram5_left : Option (Grid 12) := box10569_9_gram5_leftRows.map Grid.ofRows
private theorem box10569_9_gram5_left_eq : splitChild? row10569Orientation.signs box10569_9_gram5_run0 0 0 7 8 (108799125623558) false = box10569_9_gram5_left := by decide +kernel

private def box10569_9_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram5_run0 0 0 7 8 (108799125623558) true).map Grid.toRows)
private def box10569_9_gram5_right : Option (Grid 12) := box10569_9_gram5_rightRows.map Grid.ofRows
private theorem box10569_9_gram5_right_eq : splitChild? row10569Orientation.signs box10569_9_gram5_run0 0 0 7 8 (108799125623558) true = box10569_9_gram5_right := by decide +kernel

private def box10569_9_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram5_left.bind (run row10569Orientation.signs 19 0xb931b921b32193212130321021b9b9a892b6b296b295a894b9849874b9a898a7b184a8748174))).map Grid.toRows)
private def box10569_9_gram6_run0 : Option (Grid 12) := box10569_9_gram6_run0Rows.map Grid.ofRows
private theorem box10569_9_gram6_run0_eq : (box10569_9_gram5_left.bind (run row10569Orientation.signs 19 0xb931b921b32193212130321021b9b9a892b6b296b295a894b9849874b9a898a7b184a8748174)) = box10569_9_gram6_run0 := by decide +kernel

private theorem box10569_9_gram6_run : box10569_9_gram5_left.bind (run row10569Orientation.signs 19 0xb931b921b32193212130321021b9b9a892b6b296b295a894b9849874b9a898a7b184a8748174) = box10569_9_gram6_run0 :=
  box10569_9_gram6_run0_eq

def box10569_9_gram6 : Tree 12 := .close 19 0xb931b921b32193212130321021b9b9a892b6b296b295a894b9849874b9a898a7b184a8748174
private theorem box10569_9_gram6_checked : box10569_9_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram5_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram6_run (by decide +kernel)

private def box10569_9_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram5_right.bind (run row10569Orientation.signs 23 0x93a893a7a397439791a490a4a174817487a3718393a893a7a3874387817487a3a387b0a687a3632060a89874a873))).map Grid.toRows)
private def box10569_9_gram7_run0 : Option (Grid 12) := box10569_9_gram7_run0Rows.map Grid.ofRows
private theorem box10569_9_gram7_run0_eq : (box10569_9_gram5_right.bind (run row10569Orientation.signs 23 0x93a893a7a397439791a490a4a174817487a3718393a893a7a3874387817487a3a387b0a687a3632060a89874a873)) = box10569_9_gram7_run0 := by decide +kernel

private theorem box10569_9_gram7_run : box10569_9_gram5_right.bind (run row10569Orientation.signs 23 0x93a893a7a397439791a490a4a174817487a3718393a893a7a3874387817487a3a387b0a687a3632060a89874a873) = box10569_9_gram7_run0 :=
  box10569_9_gram7_run0_eq

private def box10569_9_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram7_run0 0 0 4 11 (-137761094999464) false).map Grid.toRows)
private def box10569_9_gram7_left : Option (Grid 12) := box10569_9_gram7_leftRows.map Grid.ofRows
private theorem box10569_9_gram7_left_eq : splitChild? row10569Orientation.signs box10569_9_gram7_run0 0 0 4 11 (-137761094999464) false = box10569_9_gram7_left := by decide +kernel

private def box10569_9_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram7_run0 0 0 4 11 (-137761094999464) true).map Grid.toRows)
private def box10569_9_gram7_right : Option (Grid 12) := box10569_9_gram7_rightRows.map Grid.ofRows
private theorem box10569_9_gram7_right_eq : splitChild? row10569Orientation.signs box10569_9_gram7_run0 0 0 4 11 (-137761094999464) true = box10569_9_gram7_right := by decide +kernel

private def box10569_9_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram7_left.bind (run row10569Orientation.signs 32 0x40b8b062b2919260213060a8b29590a4b984b184a874b174817498a387a380a3a0419031403186a03290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84a1747183a04190314031))).map Grid.toRows)
private def box10569_9_gram8_run0 : Option (Grid 12) := box10569_9_gram8_run0Rows.map Grid.ofRows
private theorem box10569_9_gram8_run0_eq : (box10569_9_gram7_left.bind (run row10569Orientation.signs 32 0x40b8b062b2919260213060a8b29590a4b984b184a874b174817498a387a380a3a0419031403186a03290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84a1747183a04190314031)) = box10569_9_gram8_run0 := by decide +kernel

private def box10569_9_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram8_run0.bind (run row10569Orientation.signs 6 0x40b8b062b2919260213060a8))).map Grid.toRows)
private def box10569_9_gram8_run32 : Option (Grid 12) := box10569_9_gram8_run32Rows.map Grid.ofRows
private theorem box10569_9_gram8_run32_eq : (box10569_9_gram8_run0.bind (run row10569Orientation.signs 6 0x40b8b062b2919260213060a8)) = box10569_9_gram8_run32 := by decide +kernel

private theorem box10569_9_gram8_run : box10569_9_gram7_left.bind (run row10569Orientation.signs 38 0x40b8b062b2919260213060a8b29590a4b984b184a874b174817498a387a380a3a0419031403186a03290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84a1747183a04190314031) = box10569_9_gram8_run32 :=
  run_from_eq row10569Orientation.signs 32 6 0x40b8b062b2919260213060a8b29590a4b984b184a874b174817498a387a380a3a0419031403186a03290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84a1747183a04190314031 box10569_9_gram8_run0_eq (box10569_9_gram8_run32_eq)

def box10569_9_gram8 : Tree 12 := .close 38 0x40b8b062b2919260213060a8b29590a4b984b184a874b174817498a387a380a3a0419031403186a03290923086ba43b8b3a893a893a7a3974397b9a4b7a490a4ba84a1747183a04190314031
private theorem box10569_9_gram8_checked : box10569_9_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram8_run (by decide +kernel)

private def box10569_9_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram7_right.bind (run row10569Orientation.signs 32 0xb7a893a893a7a397439791a4b184a874a174817487a371834031431093a893a7a397a874817487a37183403193a893a7a397439793a893a7a397a874817487a393a893a7a397))).map Grid.toRows)
private def box10569_9_gram9_run0 : Option (Grid 12) := box10569_9_gram9_run0Rows.map Grid.ofRows
private theorem box10569_9_gram9_run0_eq : (box10569_9_gram7_right.bind (run row10569Orientation.signs 32 0xb7a893a893a7a397439791a4b184a874a174817487a371834031431093a893a7a397a874817487a37183403193a893a7a397439793a893a7a397a874817487a393a893a7a397)) = box10569_9_gram9_run0 := by decide +kernel

private def box10569_9_gram9_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram9_run0.bind (run row10569Orientation.signs 3 0xb7a893a893a7))).map Grid.toRows)
private def box10569_9_gram9_run32 : Option (Grid 12) := box10569_9_gram9_run32Rows.map Grid.ofRows
private theorem box10569_9_gram9_run32_eq : (box10569_9_gram9_run0.bind (run row10569Orientation.signs 3 0xb7a893a893a7)) = box10569_9_gram9_run32 := by decide +kernel

private theorem box10569_9_gram9_run : box10569_9_gram7_right.bind (run row10569Orientation.signs 35 0xb7a893a893a7a397439791a4b184a874a174817487a371834031431093a893a7a397a874817487a37183403193a893a7a397439793a893a7a397a874817487a393a893a7a397) = box10569_9_gram9_run32 :=
  run_from_eq row10569Orientation.signs 32 3 0xb7a893a893a7a397439791a4b184a874a174817487a371834031431093a893a7a397a874817487a37183403193a893a7a397439793a893a7a397a874817487a393a893a7a397 box10569_9_gram9_run0_eq (box10569_9_gram9_run32_eq)

private def box10569_9_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram9_run32 0 0 4 11 (-126316726185709) false).map Grid.toRows)
private def box10569_9_gram9_left : Option (Grid 12) := box10569_9_gram9_leftRows.map Grid.ofRows
private theorem box10569_9_gram9_left_eq : splitChild? row10569Orientation.signs box10569_9_gram9_run32 0 0 4 11 (-126316726185709) false = box10569_9_gram9_left := by decide +kernel

private def box10569_9_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram9_run32 0 0 4 11 (-126316726185709) true).map Grid.toRows)
private def box10569_9_gram9_right : Option (Grid 12) := box10569_9_gram9_rightRows.map Grid.ofRows
private theorem box10569_9_gram9_right_eq : splitChild? row10569Orientation.signs box10569_9_gram9_run32 0 0 4 11 (-126316726185709) true = box10569_9_gram9_right := by decide +kernel

private def box10569_9_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b29121309263639032909260923093a863a860a893a7a397b29590a4b974a87487a380a3b741a0419031403186a09230431086ba93a893a7a397439791a4ba94b184b974a874b174a174817487a37183b741a041903140314310))).map Grid.toRows)
private def box10569_9_gram10_run0 : Option (Grid 12) := box10569_9_gram10_run0Rows.map Grid.ofRows
private theorem box10569_9_gram10_run0_eq : (box10569_9_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b29121309263639032909260923093a863a860a893a7a397b29590a4b974a87487a380a3b741a0419031403186a09230431086ba93a893a7a397439791a4ba94b184b974a874b174a174817487a37183b741a041903140314310)) = box10569_9_gram10_run0 := by decide +kernel

private def box10569_9_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram10_run0.bind (run row10569Orientation.signs 15 0x40b8b062b29121309263639032909260923093a863a860a893a7a397b295))).map Grid.toRows)
private def box10569_9_gram10_run32 : Option (Grid 12) := box10569_9_gram10_run32Rows.map Grid.ofRows
private theorem box10569_9_gram10_run32_eq : (box10569_9_gram10_run0.bind (run row10569Orientation.signs 15 0x40b8b062b29121309263639032909260923093a863a860a893a7a397b295)) = box10569_9_gram10_run32 := by decide +kernel

private theorem box10569_9_gram10_run : box10569_9_gram9_left.bind (run row10569Orientation.signs 47 0x40b8b062b29121309263639032909260923093a863a860a893a7a397b29590a4b974a87487a380a3b741a0419031403186a09230431086ba93a893a7a397439791a4ba94b184b974a874b174a174817487a37183b741a041903140314310) = box10569_9_gram10_run32 :=
  run_from_eq row10569Orientation.signs 32 15 0x40b8b062b29121309263639032909260923093a863a860a893a7a397b29590a4b974a87487a380a3b741a0419031403186a09230431086ba93a893a7a397439791a4ba94b184b974a874b174a174817487a37183b741a041903140314310 box10569_9_gram10_run0_eq (box10569_9_gram10_run32_eq)

def box10569_9_gram10 : Tree 12 := .close 47 0x40b8b062b29121309263639032909260923093a863a860a893a7a397b29590a4b974a87487a380a3b741a0419031403186a09230431086ba93a893a7a397439791a4ba94b184b974a874b174a174817487a37183b741a041903140314310
private theorem box10569_9_gram10_checked : box10569_9_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram10_run (by decide +kernel)

private def box10569_9_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram9_right.bind (run row10569Orientation.signs 6 0x60a8a041903186ba86b4ba94))).map Grid.toRows)
private def box10569_9_gram11_run0 : Option (Grid 12) := box10569_9_gram11_run0Rows.map Grid.ofRows
private theorem box10569_9_gram11_run0_eq : (box10569_9_gram9_right.bind (run row10569Orientation.signs 6 0x60a8a041903186ba86b4ba94)) = box10569_9_gram11_run0 := by decide +kernel

private theorem box10569_9_gram11_run : box10569_9_gram9_right.bind (run row10569Orientation.signs 6 0x60a8a041903186ba86b4ba94) = box10569_9_gram11_run0 :=
  box10569_9_gram11_run0_eq

private def box10569_9_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram11_run0 0 0 7 8 (119031850342408) false).map Grid.toRows)
private def box10569_9_gram11_left : Option (Grid 12) := box10569_9_gram11_leftRows.map Grid.ofRows
private theorem box10569_9_gram11_left_eq : splitChild? row10569Orientation.signs box10569_9_gram11_run0 0 0 7 8 (119031850342408) false = box10569_9_gram11_left := by decide +kernel

private def box10569_9_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_9_gram11_run0 0 0 7 8 (119031850342408) true).map Grid.toRows)
private def box10569_9_gram11_right : Option (Grid 12) := box10569_9_gram11_rightRows.map Grid.ofRows
private theorem box10569_9_gram11_right_eq : splitChild? row10569Orientation.signs box10569_9_gram11_run0 0 0 7 8 (119031850342408) true = box10569_9_gram11_right := by decide +kernel

private def box10569_9_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram11_left.bind (run row10569Orientation.signs 6 0xb09690a4b984b084987498a3))).map Grid.toRows)
private def box10569_9_gram12_run0 : Option (Grid 12) := box10569_9_gram12_run0Rows.map Grid.ofRows
private theorem box10569_9_gram12_run0_eq : (box10569_9_gram11_left.bind (run row10569Orientation.signs 6 0xb09690a4b984b084987498a3)) = box10569_9_gram12_run0 := by decide +kernel

private theorem box10569_9_gram12_run : box10569_9_gram11_left.bind (run row10569Orientation.signs 6 0xb09690a4b984b084987498a3) = box10569_9_gram12_run0 :=
  box10569_9_gram12_run0_eq

def box10569_9_gram12 : Tree 12 := .close 6 0xb09690a4b984b084987498a3
private theorem box10569_9_gram12_checked : box10569_9_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram11_left = true :=
  Tree.checkToFrom_close_eq box10569_9_gram12_run (by decide +kernel)

private def box10569_9_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_9_gram11_right.bind (run row10569Orientation.signs 14 0xb09690a4b984b084987487a39031403143a993a7a387438798a4a873))).map Grid.toRows)
private def box10569_9_gram13_run0 : Option (Grid 12) := box10569_9_gram13_run0Rows.map Grid.ofRows
private theorem box10569_9_gram13_run0_eq : (box10569_9_gram11_right.bind (run row10569Orientation.signs 14 0xb09690a4b984b084987487a39031403143a993a7a387438798a4a873)) = box10569_9_gram13_run0 := by decide +kernel

private theorem box10569_9_gram13_run : box10569_9_gram11_right.bind (run row10569Orientation.signs 14 0xb09690a4b984b084987487a39031403143a993a7a387438798a4a873) = box10569_9_gram13_run0 :=
  box10569_9_gram13_run0_eq

def box10569_9_gram13 : Tree 12 := .close 14 0xb09690a4b984b084987487a39031403143a993a7a387438798a4a873
private theorem box10569_9_gram13_checked : box10569_9_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram11_right = true :=
  Tree.checkToFrom_close_eq box10569_9_gram13_run (by decide +kernel)

def box10569_9_gram11 : Tree 12 := .split 6 0x60a8a041903186ba86b4ba94 7 8 (119031850342408) box10569_9_gram12 box10569_9_gram13
private theorem box10569_9_gram11_checked : box10569_9_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram9_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram11_run box10569_9_gram11_left_eq box10569_9_gram11_right_eq box10569_9_gram12_checked box10569_9_gram13_checked

def box10569_9_gram9 : Tree 12 := .split 35 0xb7a893a893a7a397439791a4b184a874a174817487a371834031431093a893a7a397a874817487a37183403193a893a7a397439793a893a7a397a874817487a393a893a7a397 4 11 (-126316726185709) box10569_9_gram10 box10569_9_gram11
private theorem box10569_9_gram9_checked : box10569_9_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram9_run box10569_9_gram9_left_eq box10569_9_gram9_right_eq box10569_9_gram10_checked box10569_9_gram11_checked

def box10569_9_gram7 : Tree 12 := .split 23 0x93a893a7a397439791a490a4a174817487a3718393a893a7a3874387817487a3a387b0a687a3632060a89874a873 4 11 (-137761094999464) box10569_9_gram8 box10569_9_gram9
private theorem box10569_9_gram7_checked : box10569_9_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram5_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram7_run box10569_9_gram7_left_eq box10569_9_gram7_right_eq box10569_9_gram8_checked box10569_9_gram9_checked

def box10569_9_gram5 : Tree 12 := .split 2 0xb174b7a4 7 8 (108799125623558) box10569_9_gram6 box10569_9_gram7
private theorem box10569_9_gram5_checked : box10569_9_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram5_run box10569_9_gram5_left_eq box10569_9_gram5_right_eq box10569_9_gram6_checked box10569_9_gram7_checked

def box10569_9_gram3 : Tree 12 := .split 6 0x43109874a341403143804310 4 11 (-160649832626974) box10569_9_gram4 box10569_9_gram5
private theorem box10569_9_gram3_checked : box10569_9_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_9_gram3_run box10569_9_gram3_left_eq box10569_9_gram3_right_eq box10569_9_gram4_checked box10569_9_gram5_checked

def box10569_9_gram1 : Tree 12 := .split 11 0x40314380431040314380431040314380431040314380 7 8 (82039429401664) box10569_9_gram2 box10569_9_gram3
theorem box10569_9_gram1_checked : box10569_9_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_9_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_9_gram1_run box10569_9_gram1_left_eq box10569_9_gram1_right_eq box10569_9_gram2_checked box10569_9_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
