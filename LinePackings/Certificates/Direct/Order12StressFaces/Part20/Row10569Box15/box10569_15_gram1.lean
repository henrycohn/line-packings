module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box15.Bounds

/-! # Gram checks for row 10569 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_15_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram0_left.bind (run row10569Orientation.signs 8 0x4380403143804031438043b840314380))).map Grid.toRows)
private def box10569_15_gram1_run0 : Option (Grid 12) := box10569_15_gram1_run0Rows.map Grid.ofRows
private theorem box10569_15_gram1_run0_eq : (box10569_15_gram0_left.bind (run row10569Orientation.signs 8 0x4380403143804031438043b840314380)) = box10569_15_gram1_run0 := by decide +kernel

private theorem box10569_15_gram1_run : box10569_15_gram0_left.bind (run row10569Orientation.signs 8 0x4380403143804031438043b840314380) = box10569_15_gram1_run0 :=
  box10569_15_gram1_run0_eq

private def box10569_15_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram1_run0 0 0 7 8 (84795730577841) false).map Grid.toRows)
private def box10569_15_gram1_left : Option (Grid 12) := box10569_15_gram1_leftRows.map Grid.ofRows
private theorem box10569_15_gram1_left_eq : splitChild? row10569Orientation.signs box10569_15_gram1_run0 0 0 7 8 (84795730577841) false = box10569_15_gram1_left := by decide +kernel

private def box10569_15_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram1_run0 0 0 7 8 (84795730577841) true).map Grid.toRows)
private def box10569_15_gram1_right : Option (Grid 12) := box10569_15_gram1_rightRows.map Grid.ofRows
private theorem box10569_15_gram1_right_eq : splitChild? row10569Orientation.signs box10569_15_gram1_run0 0 0 7 8 (84795730577841) true = box10569_15_gram1_right := by decide +kernel

private def box10569_15_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram1_left.bind (run row10569Orientation.signs 5 0x94bab984987498a7a874))).map Grid.toRows)
private def box10569_15_gram2_run0 : Option (Grid 12) := box10569_15_gram2_run0Rows.map Grid.ofRows
private theorem box10569_15_gram2_run0_eq : (box10569_15_gram1_left.bind (run row10569Orientation.signs 5 0x94bab984987498a7a874)) = box10569_15_gram2_run0 := by decide +kernel

private theorem box10569_15_gram2_run : box10569_15_gram1_left.bind (run row10569Orientation.signs 5 0x94bab984987498a7a874) = box10569_15_gram2_run0 :=
  box10569_15_gram2_run0_eq

def box10569_15_gram2 : Tree 12 := .close 5 0x94bab984987498a7a874
private theorem box10569_15_gram2_checked : box10569_15_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram2_run (by decide +kernel)

private def box10569_15_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram1_right.bind (run row10569Orientation.signs 3 0xa38787a38174))).map Grid.toRows)
private def box10569_15_gram3_run0 : Option (Grid 12) := box10569_15_gram3_run0Rows.map Grid.ofRows
private theorem box10569_15_gram3_run0_eq : (box10569_15_gram1_right.bind (run row10569Orientation.signs 3 0xa38787a38174)) = box10569_15_gram3_run0 := by decide +kernel

private theorem box10569_15_gram3_run : box10569_15_gram1_right.bind (run row10569Orientation.signs 3 0xa38787a38174) = box10569_15_gram3_run0 :=
  box10569_15_gram3_run0_eq

private def box10569_15_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram3_run0 0 0 4 11 (-158078026403057) false).map Grid.toRows)
private def box10569_15_gram3_left : Option (Grid 12) := box10569_15_gram3_leftRows.map Grid.ofRows
private theorem box10569_15_gram3_left_eq : splitChild? row10569Orientation.signs box10569_15_gram3_run0 0 0 4 11 (-158078026403057) false = box10569_15_gram3_left := by decide +kernel

private def box10569_15_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram3_run0 0 0 4 11 (-158078026403057) true).map Grid.toRows)
private def box10569_15_gram3_right : Option (Grid 12) := box10569_15_gram3_rightRows.map Grid.ofRows
private theorem box10569_15_gram3_right_eq : splitChild? row10569Orientation.signs box10569_15_gram3_run0 0 0 4 11 (-158078026403057) true = box10569_15_gram3_right := by decide +kernel

private def box10569_15_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram3_left.bind (run row10569Orientation.signs 21 0x743143b871b8b3a7b1a487a371838143ba41b741b341a34143b8b3a7a1b4b7a4b1a4ba94b984b384b184))).map Grid.toRows)
private def box10569_15_gram4_run0 : Option (Grid 12) := box10569_15_gram4_run0Rows.map Grid.ofRows
private theorem box10569_15_gram4_run0_eq : (box10569_15_gram3_left.bind (run row10569Orientation.signs 21 0x743143b871b8b3a7b1a487a371838143ba41b741b341a34143b8b3a7a1b4b7a4b1a4ba94b984b384b184)) = box10569_15_gram4_run0 := by decide +kernel

private theorem box10569_15_gram4_run : box10569_15_gram3_left.bind (run row10569Orientation.signs 21 0x743143b871b8b3a7b1a487a371838143ba41b741b341a34143b8b3a7a1b4b7a4b1a4ba94b984b384b184) = box10569_15_gram4_run0 :=
  box10569_15_gram4_run0_eq

def box10569_15_gram4 : Tree 12 := .close 21 0x743143b871b8b3a7b1a487a371838143ba41b741b341a34143b8b3a7a1b4b7a4b1a4ba94b984b384b184
private theorem box10569_15_gram4_checked : box10569_15_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram3_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram4_run (by decide +kernel)

private theorem box10569_15_gram5_run : box10569_15_gram3_right.bind (run row10569Orientation.signs 0 0x0) = box10569_15_gram3_right :=
  run_from_zero row10569Orientation.signs 0 box10569_15_gram3_right

private def box10569_15_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram3_right 0 0 7 8 (109025297269214) false).map Grid.toRows)
private def box10569_15_gram5_left : Option (Grid 12) := box10569_15_gram5_leftRows.map Grid.ofRows
private theorem box10569_15_gram5_left_eq : splitChild? row10569Orientation.signs box10569_15_gram3_right 0 0 7 8 (109025297269214) false = box10569_15_gram5_left := by decide +kernel

private def box10569_15_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram3_right 0 0 7 8 (109025297269214) true).map Grid.toRows)
private def box10569_15_gram5_right : Option (Grid 12) := box10569_15_gram5_rightRows.map Grid.ofRows
private theorem box10569_15_gram5_right_eq : splitChild? row10569Orientation.signs box10569_15_gram3_right 0 0 7 8 (109025297269214) true = box10569_15_gram5_right := by decide +kernel

private def box10569_15_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram5_left.bind (run row10569Orientation.signs 32 0x4320431040b8429892b642b682b58592b062b291829182302130321085ba64b921b9b9a8b0a860a892b6b296b295ba94b9849874b17482a3b0734031b9a8b7a8b3a898a7a387ba84b184a87481747083))).map Grid.toRows)
private def box10569_15_gram6_run0 : Option (Grid 12) := box10569_15_gram6_run0Rows.map Grid.ofRows
private theorem box10569_15_gram6_run0_eq : (box10569_15_gram5_left.bind (run row10569Orientation.signs 32 0x4320431040b8429892b642b682b58592b062b291829182302130321085ba64b921b9b9a8b0a860a892b6b296b295ba94b9849874b17482a3b0734031b9a8b7a8b3a898a7a387ba84b184a87481747083)) = box10569_15_gram6_run0 := by decide +kernel

private def box10569_15_gram6_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram6_run0.bind (run row10569Orientation.signs 8 0x4320431040b8429892b642b682b58592))).map Grid.toRows)
private def box10569_15_gram6_run32 : Option (Grid 12) := box10569_15_gram6_run32Rows.map Grid.ofRows
private theorem box10569_15_gram6_run32_eq : (box10569_15_gram6_run0.bind (run row10569Orientation.signs 8 0x4320431040b8429892b642b682b58592)) = box10569_15_gram6_run32 := by decide +kernel

private theorem box10569_15_gram6_run : box10569_15_gram5_left.bind (run row10569Orientation.signs 40 0x4320431040b8429892b642b682b58592b062b291829182302130321085ba64b921b9b9a8b0a860a892b6b296b295ba94b9849874b17482a3b0734031b9a8b7a8b3a898a7a387ba84b184a87481747083) = box10569_15_gram6_run32 :=
  run_from_eq row10569Orientation.signs 32 8 0x4320431040b8429892b642b682b58592b062b291829182302130321085ba64b921b9b9a8b0a860a892b6b296b295ba94b9849874b17482a3b0734031b9a8b7a8b3a898a7a387ba84b184a87481747083 box10569_15_gram6_run0_eq (box10569_15_gram6_run32_eq)

def box10569_15_gram6 : Tree 12 := .close 40 0x4320431040b8429892b642b682b58592b062b291829182302130321085ba64b921b9b9a8b0a860a892b6b296b295ba94b9849874b17482a3b0734031b9a8b7a8b3a898a7a387ba84b184a87481747083
private theorem box10569_15_gram6_checked : box10569_15_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram5_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram6_run (by decide +kernel)

private def box10569_15_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram5_right.bind (run row10569Orientation.signs 19 0x93a893a7a387438790a487a380a3a041a3877084a17487a371836320b9a860a898748174a873))).map Grid.toRows)
private def box10569_15_gram7_run0 : Option (Grid 12) := box10569_15_gram7_run0Rows.map Grid.ofRows
private theorem box10569_15_gram7_run0_eq : (box10569_15_gram5_right.bind (run row10569Orientation.signs 19 0x93a893a7a387438790a487a380a3a041a3877084a17487a371836320b9a860a898748174a873)) = box10569_15_gram7_run0 := by decide +kernel

private theorem box10569_15_gram7_run : box10569_15_gram5_right.bind (run row10569Orientation.signs 19 0x93a893a7a387438790a487a380a3a041a3877084a17487a371836320b9a860a898748174a873) = box10569_15_gram7_run0 :=
  box10569_15_gram7_run0_eq

private def box10569_15_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram7_run0 0 0 4 11 (-136711083994815) false).map Grid.toRows)
private def box10569_15_gram7_left : Option (Grid 12) := box10569_15_gram7_leftRows.map Grid.ofRows
private theorem box10569_15_gram7_left_eq : splitChild? row10569Orientation.signs box10569_15_gram7_run0 0 0 4 11 (-136711083994815) false = box10569_15_gram7_left := by decide +kernel

private def box10569_15_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram7_run0 0 0 4 11 (-136711083994815) true).map Grid.toRows)
private def box10569_15_gram7_right : Option (Grid 12) := box10569_15_gram7_rightRows.map Grid.ofRows
private theorem box10569_15_gram7_right_eq : splitChild? row10569Orientation.signs box10569_15_gram7_run0 0 0 4 11 (-136711083994815) true = box10569_15_gram7_right := by decide +kernel

private def box10569_15_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram7_left.bind (run row10569Orientation.signs 32 0x40b8b062b290923093a7a39790a4b0849263b062b271b741a0419031403163907290329092607230213093a863a860a893a7a397439791a490a4b174a17480a3718370837043a04190314031329086ba43b8b3a893a893a7a3974397b7a491a490a4ba84b184a17487a37183708390314031))).map Grid.toRows)
private def box10569_15_gram8_run0 : Option (Grid 12) := box10569_15_gram8_run0Rows.map Grid.ofRows
private theorem box10569_15_gram8_run0_eq : (box10569_15_gram7_left.bind (run row10569Orientation.signs 32 0x40b8b062b290923093a7a39790a4b0849263b062b271b741a0419031403163907290329092607230213093a863a860a893a7a397439791a490a4b174a17480a3718370837043a04190314031329086ba43b8b3a893a893a7a3974397b7a491a490a4ba84b184a17487a37183708390314031)) = box10569_15_gram8_run0 := by decide +kernel

private def box10569_15_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram8_run0.bind (run row10569Orientation.signs 25 0x40b8b062b290923093a7a39790a4b0849263b062b271b741a0419031403163907290329092607230213093a863a860a893a7))).map Grid.toRows)
private def box10569_15_gram8_run32 : Option (Grid 12) := box10569_15_gram8_run32Rows.map Grid.ofRows
private theorem box10569_15_gram8_run32_eq : (box10569_15_gram8_run0.bind (run row10569Orientation.signs 25 0x40b8b062b290923093a7a39790a4b0849263b062b271b741a0419031403163907290329092607230213093a863a860a893a7)) = box10569_15_gram8_run32 := by decide +kernel

private theorem box10569_15_gram8_run : box10569_15_gram7_left.bind (run row10569Orientation.signs 57 0x40b8b062b290923093a7a39790a4b0849263b062b271b741a0419031403163907290329092607230213093a863a860a893a7a397439791a490a4b174a17480a3718370837043a04190314031329086ba43b8b3a893a893a7a3974397b7a491a490a4ba84b184a17487a37183708390314031) = box10569_15_gram8_run32 :=
  run_from_eq row10569Orientation.signs 32 25 0x40b8b062b290923093a7a39790a4b0849263b062b271b741a0419031403163907290329092607230213093a863a860a893a7a397439791a490a4b174a17480a3718370837043a04190314031329086ba43b8b3a893a893a7a3974397b7a491a490a4ba84b184a17487a37183708390314031 box10569_15_gram8_run0_eq (box10569_15_gram8_run32_eq)

def box10569_15_gram8 : Tree 12 := .close 57 0x40b8b062b290923093a7a39790a4b0849263b062b271b741a0419031403163907290329092607230213093a863a860a893a7a397439791a490a4b174a17480a3718370837043a04190314031329086ba43b8b3a893a893a7a3974397b7a491a490a4ba84b184a17487a37183708390314031
private theorem box10569_15_gram8_checked : box10569_15_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram8_run (by decide +kernel)

private def box10569_15_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram7_right.bind (run row10569Orientation.signs 29 0x9031923093a893a7a3974397a041903193a893a7a397a17487a3718393a893a7a39793a893a7a39791a4a17487a37183b7a893a893a7a397b184))).map Grid.toRows)
private def box10569_15_gram9_run0 : Option (Grid 12) := box10569_15_gram9_run0Rows.map Grid.ofRows
private theorem box10569_15_gram9_run0_eq : (box10569_15_gram7_right.bind (run row10569Orientation.signs 29 0x9031923093a893a7a3974397a041903193a893a7a397a17487a3718393a893a7a39793a893a7a39791a4a17487a37183b7a893a893a7a397b184)) = box10569_15_gram9_run0 := by decide +kernel

private theorem box10569_15_gram9_run : box10569_15_gram7_right.bind (run row10569Orientation.signs 29 0x9031923093a893a7a3974397a041903193a893a7a397a17487a3718393a893a7a39793a893a7a39791a4a17487a37183b7a893a893a7a397b184) = box10569_15_gram9_run0 :=
  box10569_15_gram9_run0_eq

private def box10569_15_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram9_run0 0 0 4 11 (-126027612790694) false).map Grid.toRows)
private def box10569_15_gram9_left : Option (Grid 12) := box10569_15_gram9_leftRows.map Grid.ofRows
private theorem box10569_15_gram9_left_eq : splitChild? row10569Orientation.signs box10569_15_gram9_run0 0 0 4 11 (-126027612790694) false = box10569_15_gram9_left := by decide +kernel

private def box10569_15_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram9_run0 0 0 4 11 (-126027612790694) true).map Grid.toRows)
private def box10569_15_gram9_right : Option (Grid 12) := box10569_15_gram9_rightRows.map Grid.ofRows
private theorem box10569_15_gram9_right_eq : splitChild? row10569Orientation.signs box10569_15_gram9_run0 0 0 4 11 (-126027612790694) true = box10569_15_gram9_right := by decide +kernel

private def box10569_15_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b291213092b6b291329021309263329092636390329063a860a892636390329086ba63bab3a860a890a4ba94b974b741403186ba43b8b3a8ba94b184b974b741))).map Grid.toRows)
private def box10569_15_gram10_run0 : Option (Grid 12) := box10569_15_gram10_run0Rows.map Grid.ofRows
private theorem box10569_15_gram10_run0_eq : (box10569_15_gram9_left.bind (run row10569Orientation.signs 32 0x40b8b062b291213092b6b291329021309263329092636390329063a860a892636390329086ba63bab3a860a890a4ba94b974b741403186ba43b8b3a8ba94b184b974b741)) = box10569_15_gram10_run0 := by decide +kernel

private def box10569_15_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram10_run0.bind (run row10569Orientation.signs 2 0x40b8b062))).map Grid.toRows)
private def box10569_15_gram10_run32 : Option (Grid 12) := box10569_15_gram10_run32Rows.map Grid.ofRows
private theorem box10569_15_gram10_run32_eq : (box10569_15_gram10_run0.bind (run row10569Orientation.signs 2 0x40b8b062)) = box10569_15_gram10_run32 := by decide +kernel

private theorem box10569_15_gram10_run : box10569_15_gram9_left.bind (run row10569Orientation.signs 34 0x40b8b062b291213092b6b291329021309263329092636390329063a860a892636390329086ba63bab3a860a890a4ba94b974b741403186ba43b8b3a8ba94b184b974b741) = box10569_15_gram10_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0x40b8b062b291213092b6b291329021309263329092636390329063a860a892636390329086ba63bab3a860a890a4ba94b974b741403186ba43b8b3a8ba94b184b974b741 box10569_15_gram10_run0_eq (box10569_15_gram10_run32_eq)

def box10569_15_gram10 : Tree 12 := .close 34 0x40b8b062b291213092b6b291329021309263329092636390329063a860a892636390329086ba63bab3a860a890a4ba94b974b741403186ba43b8b3a8ba94b184b974b741
private theorem box10569_15_gram10_checked : box10569_15_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram10_run (by decide +kernel)

private def box10569_15_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94))).map Grid.toRows)
private def box10569_15_gram11_run0 : Option (Grid 12) := box10569_15_gram11_run0Rows.map Grid.ofRows
private theorem box10569_15_gram11_run0_eq : (box10569_15_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94)) = box10569_15_gram11_run0 := by decide +kernel

private theorem box10569_15_gram11_run : box10569_15_gram9_right.bind (run row10569Orientation.signs 3 0x86ba86b4ba94) = box10569_15_gram11_run0 :=
  box10569_15_gram11_run0_eq

private def box10569_15_gram11_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram11_run0 0 0 7 8 (117025421627431) false).map Grid.toRows)
private def box10569_15_gram11_left : Option (Grid 12) := box10569_15_gram11_leftRows.map Grid.ofRows
private theorem box10569_15_gram11_left_eq : splitChild? row10569Orientation.signs box10569_15_gram11_run0 0 0 7 8 (117025421627431) false = box10569_15_gram11_left := by decide +kernel

private def box10569_15_gram11_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_15_gram11_run0 0 0 7 8 (117025421627431) true).map Grid.toRows)
private def box10569_15_gram11_right : Option (Grid 12) := box10569_15_gram11_rightRows.map Grid.ofRows
private theorem box10569_15_gram11_right_eq : splitChild? row10569Orientation.signs box10569_15_gram11_run0 0 0 7 8 (117025421627431) true = box10569_15_gram11_right := by decide +kernel

private def box10569_15_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram11_left.bind (run row10569Orientation.signs 11 0x90b6b09690a4b984b0849874b062403160a898a74387))).map Grid.toRows)
private def box10569_15_gram12_run0 : Option (Grid 12) := box10569_15_gram12_run0Rows.map Grid.ofRows
private theorem box10569_15_gram12_run0_eq : (box10569_15_gram11_left.bind (run row10569Orientation.signs 11 0x90b6b09690a4b984b0849874b062403160a898a74387)) = box10569_15_gram12_run0 := by decide +kernel

private theorem box10569_15_gram12_run : box10569_15_gram11_left.bind (run row10569Orientation.signs 11 0x90b6b09690a4b984b0849874b062403160a898a74387) = box10569_15_gram12_run0 :=
  box10569_15_gram12_run0_eq

def box10569_15_gram12 : Tree 12 := .close 11 0x90b6b09690a4b984b0849874b062403160a898a74387
private theorem box10569_15_gram12_checked : box10569_15_gram12.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram11_left = true :=
  Tree.checkToFrom_close_eq box10569_15_gram12_run (by decide +kernel)

private def box10569_15_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_15_gram11_right.bind (run row10569Orientation.signs 29 0xb09660b490a4b984b084a0747043b06290318031403164b9b9a893a843a860a893a7a387438798a491a481a4ba84b9849874a17481747183a873))).map Grid.toRows)
private def box10569_15_gram13_run0 : Option (Grid 12) := box10569_15_gram13_run0Rows.map Grid.ofRows
private theorem box10569_15_gram13_run0_eq : (box10569_15_gram11_right.bind (run row10569Orientation.signs 29 0xb09660b490a4b984b084a0747043b06290318031403164b9b9a893a843a860a893a7a387438798a491a481a4ba84b9849874a17481747183a873)) = box10569_15_gram13_run0 := by decide +kernel

private theorem box10569_15_gram13_run : box10569_15_gram11_right.bind (run row10569Orientation.signs 29 0xb09660b490a4b984b084a0747043b06290318031403164b9b9a893a843a860a893a7a387438798a491a481a4ba84b9849874a17481747183a873) = box10569_15_gram13_run0 :=
  box10569_15_gram13_run0_eq

def box10569_15_gram13 : Tree 12 := .close 29 0xb09660b490a4b984b084a0747043b06290318031403164b9b9a893a843a860a893a7a387438798a491a481a4ba84b9849874a17481747183a873
private theorem box10569_15_gram13_checked : box10569_15_gram13.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram11_right = true :=
  Tree.checkToFrom_close_eq box10569_15_gram13_run (by decide +kernel)

def box10569_15_gram11 : Tree 12 := .split 3 0x86ba86b4ba94 7 8 (117025421627431) box10569_15_gram12 box10569_15_gram13
private theorem box10569_15_gram11_checked : box10569_15_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram9_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram11_run box10569_15_gram11_left_eq box10569_15_gram11_right_eq box10569_15_gram12_checked box10569_15_gram13_checked

def box10569_15_gram9 : Tree 12 := .split 29 0x9031923093a893a7a3974397a041903193a893a7a397a17487a3718393a893a7a39793a893a7a39791a4a17487a37183b7a893a893a7a397b184 4 11 (-126027612790694) box10569_15_gram10 box10569_15_gram11
private theorem box10569_15_gram9_checked : box10569_15_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram9_run box10569_15_gram9_left_eq box10569_15_gram9_right_eq box10569_15_gram10_checked box10569_15_gram11_checked

def box10569_15_gram7 : Tree 12 := .split 19 0x93a893a7a387438790a487a380a3a041a3877084a17487a371836320b9a860a898748174a873 4 11 (-136711083994815) box10569_15_gram8 box10569_15_gram9
private theorem box10569_15_gram7_checked : box10569_15_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram5_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram7_run box10569_15_gram7_left_eq box10569_15_gram7_right_eq box10569_15_gram8_checked box10569_15_gram9_checked

def box10569_15_gram5 : Tree 12 := .split 0 0x0 7 8 (109025297269214) box10569_15_gram6 box10569_15_gram7
private theorem box10569_15_gram5_checked : box10569_15_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram5_run box10569_15_gram5_left_eq box10569_15_gram5_right_eq box10569_15_gram6_checked box10569_15_gram7_checked

def box10569_15_gram3 : Tree 12 := .split 3 0xa38787a38174 4 11 (-158078026403057) box10569_15_gram4 box10569_15_gram5
private theorem box10569_15_gram3_checked : box10569_15_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_15_gram3_run box10569_15_gram3_left_eq box10569_15_gram3_right_eq box10569_15_gram4_checked box10569_15_gram5_checked

def box10569_15_gram1 : Tree 12 := .split 8 0x4380403143804031438043b840314380 7 8 (84795730577841) box10569_15_gram2 box10569_15_gram3
theorem box10569_15_gram1_checked : box10569_15_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_15_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_15_gram1_run box10569_15_gram1_left_eq box10569_15_gram1_right_eq box10569_15_gram2_checked box10569_15_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
