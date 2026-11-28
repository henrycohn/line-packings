module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part20.Row10569Box08.Bounds

/-! # Gram checks for row 10569 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box10569_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram0_left.bind (run row10569Orientation.signs 32 0x4031431040314380403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310))).map Grid.toRows)
private def box10569_8_gram1_run0 : Option (Grid 12) := box10569_8_gram1_run0Rows.map Grid.ofRows
private theorem box10569_8_gram1_run0_eq : (box10569_8_gram0_left.bind (run row10569Orientation.signs 32 0x4031431040314380403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310)) = box10569_8_gram1_run0 := by decide +kernel

private def box10569_8_gram1_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram1_run0.bind (run row10569Orientation.signs 2 0x40314310))).map Grid.toRows)
private def box10569_8_gram1_run32 : Option (Grid 12) := box10569_8_gram1_run32Rows.map Grid.ofRows
private theorem box10569_8_gram1_run32_eq : (box10569_8_gram1_run0.bind (run row10569Orientation.signs 2 0x40314310)) = box10569_8_gram1_run32 := by decide +kernel

private theorem box10569_8_gram1_run : box10569_8_gram0_left.bind (run row10569Orientation.signs 34 0x4031431040314380403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310) = box10569_8_gram1_run32 :=
  run_from_eq row10569Orientation.signs 32 2 0x4031431040314380403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310 box10569_8_gram1_run0_eq (box10569_8_gram1_run32_eq)

private def box10569_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram1_run32 0 0 7 8 (81579803604007) false).map Grid.toRows)
private def box10569_8_gram1_left : Option (Grid 12) := box10569_8_gram1_leftRows.map Grid.ofRows
private theorem box10569_8_gram1_left_eq : splitChild? row10569Orientation.signs box10569_8_gram1_run32 0 0 7 8 (81579803604007) false = box10569_8_gram1_left := by decide +kernel

private def box10569_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram1_run32 0 0 7 8 (81579803604007) true).map Grid.toRows)
private def box10569_8_gram1_right : Option (Grid 12) := box10569_8_gram1_rightRows.map Grid.ofRows
private theorem box10569_8_gram1_right_eq : splitChild? row10569Orientation.signs box10569_8_gram1_run32 0 0 7 8 (81579803604007) true = box10569_8_gram1_right := by decide +kernel

private def box10569_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874))).map Grid.toRows)
private def box10569_8_gram2_run0 : Option (Grid 12) := box10569_8_gram2_run0Rows.map Grid.ofRows
private theorem box10569_8_gram2_run0_eq : (box10569_8_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874)) = box10569_8_gram2_run0 := by decide +kernel

private theorem box10569_8_gram2_run : box10569_8_gram1_left.bind (run row10569Orientation.signs 8 0xb29692b5b295b9849874b4a898a7a874) = box10569_8_gram2_run0 :=
  box10569_8_gram2_run0_eq

def box10569_8_gram2 : Tree 12 := .close 8 0xb29692b5b295b9849874b4a898a7a874
private theorem box10569_8_gram2_checked : box10569_8_gram2.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram1_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram2_run (by decide +kernel)

private def box10569_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram1_right.bind (run row10569Orientation.signs 3 0xa38781744310))).map Grid.toRows)
private def box10569_8_gram3_run0 : Option (Grid 12) := box10569_8_gram3_run0Rows.map Grid.ofRows
private theorem box10569_8_gram3_run0_eq : (box10569_8_gram1_right.bind (run row10569Orientation.signs 3 0xa38781744310)) = box10569_8_gram3_run0 := by decide +kernel

private theorem box10569_8_gram3_run : box10569_8_gram1_right.bind (run row10569Orientation.signs 3 0xa38781744310) = box10569_8_gram3_run0 :=
  box10569_8_gram3_run0_eq

private def box10569_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram3_run0 0 0 4 11 (-160892363325204) false).map Grid.toRows)
private def box10569_8_gram3_left : Option (Grid 12) := box10569_8_gram3_leftRows.map Grid.ofRows
private theorem box10569_8_gram3_left_eq : splitChild? row10569Orientation.signs box10569_8_gram3_run0 0 0 4 11 (-160892363325204) false = box10569_8_gram3_left := by decide +kernel

private def box10569_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram3_run0 0 0 4 11 (-160892363325204) true).map Grid.toRows)
private def box10569_8_gram3_right : Option (Grid 12) := box10569_8_gram3_rightRows.map Grid.ofRows
private theorem box10569_8_gram3_right_eq : splitChild? row10569Orientation.signs box10569_8_gram3_run0 0 0 4 11 (-160892363325204) true = box10569_8_gram3_right := by decide +kernel

private def box10569_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram3_left.bind (run row10569Orientation.signs 32 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4b08490545062b052403186a043808540652054b843b8a0b860a8a0b450b46594b384b0845062b052403186a043808540652054b843b8a0b450b490a4b384b0845062403143808540652043b850b4b384b084b05450624031438043b860a86594b384403186ba85ba64ba54ba43b8b3a7b295b9a4b7a4b1a4ba94b984b384b184))).map Grid.toRows)
private def box10569_8_gram4_run0 : Option (Grid 12) := box10569_8_gram4_run0Rows.map Grid.ofRows
private theorem box10569_8_gram4_run0_eq : (box10569_8_gram3_left.bind (run row10569Orientation.signs 32 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4b08490545062b052403186a043808540652054b843b8a0b860a8a0b450b46594b384b0845062b052403186a043808540652054b843b8a0b450b490a4b384b0845062403143808540652043b850b4b384b084b05450624031438043b860a86594b384403186ba85ba64ba54ba43b8b3a7b295b9a4b7a4b1a4ba94b984b384b184)) = box10569_8_gram4_run0 := by decide +kernel

private def box10569_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram4_run0.bind (run row10569Orientation.signs 32 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4b08490545062b052403186a043808540652054b843b8a0b860a8a0b450b46594b384b0845062b052403186a043808540652054b843b8a0b450b490a4b384b084))).map Grid.toRows)
private def box10569_8_gram4_run32 : Option (Grid 12) := box10569_8_gram4_run32Rows.map Grid.ofRows
private theorem box10569_8_gram4_run32_eq : (box10569_8_gram4_run0.bind (run row10569Orientation.signs 32 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4b08490545062b052403186a043808540652054b843b8a0b860a8a0b450b46594b384b0845062b052403186a043808540652054b843b8a0b450b490a4b384b084)) = box10569_8_gram4_run32 := by decide +kernel

private def box10569_8_gram4_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram4_run32.bind (run row10569Orientation.signs 22 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4))).map Grid.toRows)
private def box10569_8_gram4_run64 : Option (Grid 12) := box10569_8_gram4_run64Rows.map Grid.ofRows
private theorem box10569_8_gram4_run64_eq : (box10569_8_gram4_run32.bind (run row10569Orientation.signs 22 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4)) = box10569_8_gram4_run64 := by decide +kernel

private theorem box10569_8_gram4_run : box10569_8_gram3_left.bind (run row10569Orientation.signs 86 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4b08490545062b052403186a043808540652054b843b8a0b860a8a0b450b46594b384b0845062b052403186a043808540652054b843b8a0b450b490a4b384b0845062403143808540652043b850b4b384b084b05450624031438043b860a86594b384403186ba85ba64ba54ba43b8b3a7b295b9a4b7a4b1a4ba94b984b384b184) = box10569_8_gram4_run64 :=
  run_from_eq row10569Orientation.signs 32 54 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4b08490545062b052403186a043808540652054b843b8a0b860a8a0b450b46594b384b0845062b052403186a043808540652054b843b8a0b450b490a4b384b0845062403143808540652043b850b4b384b084b05450624031438043b860a86594b384403186ba85ba64ba54ba43b8b3a7b295b9a4b7a4b1a4ba94b984b384b184 box10569_8_gram4_run0_eq (run_from_eq row10569Orientation.signs 32 22 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4b08490545062b052403186a043808540652054b843b8a0b860a8a0b450b46594b384b0845062b052403186a043808540652054b843b8a0b450b490a4b384b084 box10569_8_gram4_run32_eq (box10569_8_gram4_run64_eq))

def box10569_8_gram4 : Tree 12 := .close 86 0x3041438080baa0b840b8a0b4ba94b984b084b052b291403143809260b45080ba54b8a0b860a8a0b450b490a4b08490545062b052403186a043808540652054b843b8a0b860a8a0b450b46594b384b0845062b052403186a043808540652054b843b8a0b450b490a4b384b0845062403143808540652043b850b4b384b084b05450624031438043b860a86594b384403186ba85ba64ba54ba43b8b3a7b295b9a4b7a4b1a4ba94b984b384b184
private theorem box10569_8_gram4_checked : box10569_8_gram4.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram4_run (by decide +kernel)

private def box10569_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram3_right.bind (run row10569Orientation.signs 3 0xb174b9a4b7a4))).map Grid.toRows)
private def box10569_8_gram5_run0 : Option (Grid 12) := box10569_8_gram5_run0Rows.map Grid.ofRows
private theorem box10569_8_gram5_run0_eq : (box10569_8_gram3_right.bind (run row10569Orientation.signs 3 0xb174b9a4b7a4)) = box10569_8_gram5_run0 := by decide +kernel

private theorem box10569_8_gram5_run : box10569_8_gram3_right.bind (run row10569Orientation.signs 3 0xb174b9a4b7a4) = box10569_8_gram5_run0 :=
  box10569_8_gram5_run0_eq

private def box10569_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram5_run0 0 0 7 8 (108742120813861) false).map Grid.toRows)
private def box10569_8_gram5_left : Option (Grid 12) := box10569_8_gram5_leftRows.map Grid.ofRows
private theorem box10569_8_gram5_left_eq : splitChild? row10569Orientation.signs box10569_8_gram5_run0 0 0 7 8 (108742120813861) false = box10569_8_gram5_left := by decide +kernel

private def box10569_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram5_run0 0 0 7 8 (108742120813861) true).map Grid.toRows)
private def box10569_8_gram5_right : Option (Grid 12) := box10569_8_gram5_rightRows.map Grid.ofRows
private theorem box10569_8_gram5_right_eq : splitChild? row10569Orientation.signs box10569_8_gram5_run0 0 0 7 8 (108742120813861) true = box10569_8_gram5_right := by decide +kernel

private def box10569_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram5_left.bind (run row10569Orientation.signs 16 0x92312130321021b9b9a893a7a38792b6b296b295b984987498a7b184a8748174))).map Grid.toRows)
private def box10569_8_gram6_run0 : Option (Grid 12) := box10569_8_gram6_run0Rows.map Grid.ofRows
private theorem box10569_8_gram6_run0_eq : (box10569_8_gram5_left.bind (run row10569Orientation.signs 16 0x92312130321021b9b9a893a7a38792b6b296b295b984987498a7b184a8748174)) = box10569_8_gram6_run0 := by decide +kernel

private theorem box10569_8_gram6_run : box10569_8_gram5_left.bind (run row10569Orientation.signs 16 0x92312130321021b9b9a893a7a38792b6b296b295b984987498a7b184a8748174) = box10569_8_gram6_run0 :=
  box10569_8_gram6_run0_eq

def box10569_8_gram6 : Tree 12 := .close 16 0x92312130321021b9b9a893a7a38792b6b296b295b984987498a7b184a8748174
private theorem box10569_8_gram6_checked : box10569_8_gram6.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram6_run (by decide +kernel)

private def box10569_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram5_right.bind (run row10569Orientation.signs 32 0x93a7a397439790a4a87487a3a04190314031431093a893a7a397439793a893a7a39791a490a4a874a174817487a371834031b7a893a893a7a397439793a893a7a397a874817487a3718393a893a7a39793a870a893a7a387a874817487a37183a041a387a174817487a37183a387b0a687a3632060a89874a873))).map Grid.toRows)
private def box10569_8_gram7_run0 : Option (Grid 12) := box10569_8_gram7_run0Rows.map Grid.ofRows
private theorem box10569_8_gram7_run0_eq : (box10569_8_gram5_right.bind (run row10569Orientation.signs 32 0x93a7a397439790a4a87487a3a04190314031431093a893a7a397439793a893a7a39791a490a4a874a174817487a371834031b7a893a893a7a397439793a893a7a397a874817487a3718393a893a7a39793a870a893a7a387a874817487a37183a041a387a174817487a37183a387b0a687a3632060a89874a873)) = box10569_8_gram7_run0 := by decide +kernel

private def box10569_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram7_run0.bind (run row10569Orientation.signs 29 0x93a7a397439790a4a87487a3a04190314031431093a893a7a397439793a893a7a39791a490a4a874a174817487a371834031b7a893a893a7a397))).map Grid.toRows)
private def box10569_8_gram7_run32 : Option (Grid 12) := box10569_8_gram7_run32Rows.map Grid.ofRows
private theorem box10569_8_gram7_run32_eq : (box10569_8_gram7_run0.bind (run row10569Orientation.signs 29 0x93a7a397439790a4a87487a3a04190314031431093a893a7a397439793a893a7a39791a490a4a874a174817487a371834031b7a893a893a7a397)) = box10569_8_gram7_run32 := by decide +kernel

private theorem box10569_8_gram7_run : box10569_8_gram5_right.bind (run row10569Orientation.signs 61 0x93a7a397439790a4a87487a3a04190314031431093a893a7a397439793a893a7a39791a490a4a874a174817487a371834031b7a893a893a7a397439793a893a7a397a874817487a3718393a893a7a39793a870a893a7a387a874817487a37183a041a387a174817487a37183a387b0a687a3632060a89874a873) = box10569_8_gram7_run32 :=
  run_from_eq row10569Orientation.signs 32 29 0x93a7a397439790a4a87487a3a04190314031431093a893a7a397439793a893a7a39791a490a4a874a174817487a371834031b7a893a893a7a397439793a893a7a397a874817487a3718393a893a7a39793a870a893a7a387a874817487a37183a041a387a174817487a37183a387b0a687a3632060a89874a873 box10569_8_gram7_run0_eq (box10569_8_gram7_run32_eq)

private def box10569_8_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram7_run32 0 0 4 11 (-137782141837352) false).map Grid.toRows)
private def box10569_8_gram7_left : Option (Grid 12) := box10569_8_gram7_leftRows.map Grid.ofRows
private theorem box10569_8_gram7_left_eq : splitChild? row10569Orientation.signs box10569_8_gram7_run32 0 0 4 11 (-137782141837352) false = box10569_8_gram7_left := by decide +kernel

private def box10569_8_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram7_run32 0 0 4 11 (-137782141837352) true).map Grid.toRows)
private def box10569_8_gram7_right : Option (Grid 12) := box10569_8_gram7_rightRows.map Grid.ofRows
private theorem box10569_8_gram7_right_eq : splitChild? row10569Orientation.signs box10569_8_gram7_run32 0 0 4 11 (-137782141837352) true = box10569_8_gram7_right := by decide +kernel

private def box10569_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram7_left.bind (run row10569Orientation.signs 32 0xb062b291b96192306130213063ba60bab3a893a7a39792b6b296b096b295b9a491a490a4ba94b984b184b084b174a1748174a07498a380a37183708340316390329092304310))).map Grid.toRows)
private def box10569_8_gram8_run0 : Option (Grid 12) := box10569_8_gram8_run0Rows.map Grid.ofRows
private theorem box10569_8_gram8_run0_eq : (box10569_8_gram7_left.bind (run row10569Orientation.signs 32 0xb062b291b96192306130213063ba60bab3a893a7a39792b6b296b096b295b9a491a490a4ba94b984b184b084b174a1748174a07498a380a37183708340316390329092304310)) = box10569_8_gram8_run0 := by decide +kernel

private def box10569_8_gram8_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram8_run0.bind (run row10569Orientation.signs 3 0xb062b291b961))).map Grid.toRows)
private def box10569_8_gram8_run32 : Option (Grid 12) := box10569_8_gram8_run32Rows.map Grid.ofRows
private theorem box10569_8_gram8_run32_eq : (box10569_8_gram8_run0.bind (run row10569Orientation.signs 3 0xb062b291b961)) = box10569_8_gram8_run32 := by decide +kernel

private theorem box10569_8_gram8_run : box10569_8_gram7_left.bind (run row10569Orientation.signs 35 0xb062b291b96192306130213063ba60bab3a893a7a39792b6b296b096b295b9a491a490a4ba94b984b184b084b174a1748174a07498a380a37183708340316390329092304310) = box10569_8_gram8_run32 :=
  run_from_eq row10569Orientation.signs 32 3 0xb062b291b96192306130213063ba60bab3a893a7a39792b6b296b096b295b9a491a490a4ba94b984b184b084b174a1748174a07498a380a37183708340316390329092304310 box10569_8_gram8_run0_eq (box10569_8_gram8_run32_eq)

def box10569_8_gram8 : Tree 12 := .close 35 0xb062b291b96192306130213063ba60bab3a893a7a39792b6b296b096b295b9a491a490a4ba94b984b184b084b174a1748174a07498a380a37183708340316390329092304310
private theorem box10569_8_gram8_checked : box10569_8_gram8.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram7_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram8_run (by decide +kernel)

private def box10569_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram7_right.bind (run row10569Orientation.signs 31 0x93a893a7a397439791a4b184a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a397439793a8a874817487a3))).map Grid.toRows)
private def box10569_8_gram9_run0 : Option (Grid 12) := box10569_8_gram9_run0Rows.map Grid.ofRows
private theorem box10569_8_gram9_run0_eq : (box10569_8_gram7_right.bind (run row10569Orientation.signs 31 0x93a893a7a397439791a4b184a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a397439793a8a874817487a3)) = box10569_8_gram9_run0 := by decide +kernel

private theorem box10569_8_gram9_run : box10569_8_gram7_right.bind (run row10569Orientation.signs 31 0x93a893a7a397439791a4b184a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a397439793a8a874817487a3) = box10569_8_gram9_run0 :=
  box10569_8_gram9_run0_eq

private def box10569_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram9_run0 0 0 4 11 (-126227031093426) false).map Grid.toRows)
private def box10569_8_gram9_left : Option (Grid 12) := box10569_8_gram9_leftRows.map Grid.ofRows
private theorem box10569_8_gram9_left_eq : splitChild? row10569Orientation.signs box10569_8_gram9_run0 0 0 4 11 (-126227031093426) false = box10569_8_gram9_left := by decide +kernel

private def box10569_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row10569Orientation.signs box10569_8_gram9_run0 0 0 4 11 (-126227031093426) true).map Grid.toRows)
private def box10569_8_gram9_right : Option (Grid 12) := box10569_8_gram9_rightRows.map Grid.ofRows
private theorem box10569_8_gram9_right_eq : splitChild? row10569Orientation.signs box10569_8_gram9_run0 0 0 4 11 (-126227031093426) true = box10569_8_gram9_right := by decide +kernel

private def box10569_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram9_left.bind (run row10569Orientation.signs 32 0x906292b1b29121b09260213060a8b296b096b29590a4b184b084b974817487a37183b741a0419031403132909230431086ba60ba93a7a3974397b09691a490a4ba94b184b084b974a1748174a07487a380a371837083b741a041903140314310))).map Grid.toRows)
private def box10569_8_gram10_run0 : Option (Grid 12) := box10569_8_gram10_run0Rows.map Grid.ofRows
private theorem box10569_8_gram10_run0_eq : (box10569_8_gram9_left.bind (run row10569Orientation.signs 32 0x906292b1b29121b09260213060a8b296b096b29590a4b184b084b974817487a37183b741a0419031403132909230431086ba60ba93a7a3974397b09691a490a4ba94b184b084b974a1748174a07487a380a371837083b741a041903140314310)) = box10569_8_gram10_run0 := by decide +kernel

private def box10569_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram10_run0.bind (run row10569Orientation.signs 16 0x906292b1b29121b09260213060a8b296b096b29590a4b184b084b974817487a3))).map Grid.toRows)
private def box10569_8_gram10_run32 : Option (Grid 12) := box10569_8_gram10_run32Rows.map Grid.ofRows
private theorem box10569_8_gram10_run32_eq : (box10569_8_gram10_run0.bind (run row10569Orientation.signs 16 0x906292b1b29121b09260213060a8b296b096b29590a4b184b084b974817487a3)) = box10569_8_gram10_run32 := by decide +kernel

private theorem box10569_8_gram10_run : box10569_8_gram9_left.bind (run row10569Orientation.signs 48 0x906292b1b29121b09260213060a8b296b096b29590a4b184b084b974817487a37183b741a0419031403132909230431086ba60ba93a7a3974397b09691a490a4ba94b184b084b974a1748174a07487a380a371837083b741a041903140314310) = box10569_8_gram10_run32 :=
  run_from_eq row10569Orientation.signs 32 16 0x906292b1b29121b09260213060a8b296b096b29590a4b184b084b974817487a37183b741a0419031403132909230431086ba60ba93a7a3974397b09691a490a4ba94b184b084b974a1748174a07487a380a371837083b741a041903140314310 box10569_8_gram10_run0_eq (box10569_8_gram10_run32_eq)

def box10569_8_gram10 : Tree 12 := .close 48 0x906292b1b29121b09260213060a8b296b096b29590a4b184b084b974817487a37183b741a0419031403132909230431086ba60ba93a7a3974397b09691a490a4ba94b184b084b974a1748174a07487a380a371837083b741a041903140314310
private theorem box10569_8_gram10_checked : box10569_8_gram10.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box10569_8_gram10_run (by decide +kernel)

private def box10569_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box10569_8_gram9_right.bind (run row10569Orientation.signs 31 0x40b8b062b291b27172907230213070839263329063a880a3926363903290923086ba63a860a890a4ba94b974b741a041903186ba86b4ba94b984b18498a3))).map Grid.toRows)
private def box10569_8_gram11_run0 : Option (Grid 12) := box10569_8_gram11_run0Rows.map Grid.ofRows
private theorem box10569_8_gram11_run0_eq : (box10569_8_gram9_right.bind (run row10569Orientation.signs 31 0x40b8b062b291b27172907230213070839263329063a880a3926363903290923086ba63a860a890a4ba94b974b741a041903186ba86b4ba94b984b18498a3)) = box10569_8_gram11_run0 := by decide +kernel

private theorem box10569_8_gram11_run : box10569_8_gram9_right.bind (run row10569Orientation.signs 31 0x40b8b062b291b27172907230213070839263329063a880a3926363903290923086ba63a860a890a4ba94b974b741a041903186ba86b4ba94b984b18498a3) = box10569_8_gram11_run0 :=
  box10569_8_gram11_run0_eq

def box10569_8_gram11 : Tree 12 := .close 31 0x40b8b062b291b27172907230213070839263329063a880a3926363903290923086ba63a860a890a4ba94b974b741a041903186ba86b4ba94b984b18498a3
private theorem box10569_8_gram11_checked : box10569_8_gram11.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box10569_8_gram11_run (by decide +kernel)

def box10569_8_gram9 : Tree 12 := .split 31 0x93a893a7a397439791a4b184a874a174817487a371834031431093a893a7a3974397a874817487a371834031431093a893a7a397439793a8a874817487a3 4 11 (-126227031093426) box10569_8_gram10 box10569_8_gram11
private theorem box10569_8_gram9_checked : box10569_8_gram9.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram7_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram9_run box10569_8_gram9_left_eq box10569_8_gram9_right_eq box10569_8_gram10_checked box10569_8_gram11_checked

def box10569_8_gram7 : Tree 12 := .split 61 0x93a7a397439790a4a87487a3a04190314031431093a893a7a397439793a893a7a39791a490a4a874a174817487a371834031b7a893a893a7a397439793a893a7a397a874817487a3718393a893a7a39793a870a893a7a387a874817487a37183a041a387a174817487a37183a387b0a687a3632060a89874a873 4 11 (-137782141837352) box10569_8_gram8 box10569_8_gram9
private theorem box10569_8_gram7_checked : box10569_8_gram7.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram5_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram7_run box10569_8_gram7_left_eq box10569_8_gram7_right_eq box10569_8_gram8_checked box10569_8_gram9_checked

def box10569_8_gram5 : Tree 12 := .split 3 0xb174b9a4b7a4 7 8 (108742120813861) box10569_8_gram6 box10569_8_gram7
private theorem box10569_8_gram5_checked : box10569_8_gram5.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram5_run box10569_8_gram5_left_eq box10569_8_gram5_right_eq box10569_8_gram6_checked box10569_8_gram7_checked

def box10569_8_gram3 : Tree 12 := .split 3 0xa38781744310 4 11 (-160892363325204) box10569_8_gram4 box10569_8_gram5
private theorem box10569_8_gram3_checked : box10569_8_gram3.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box10569_8_gram3_run box10569_8_gram3_left_eq box10569_8_gram3_right_eq box10569_8_gram4_checked box10569_8_gram5_checked

def box10569_8_gram1 : Tree 12 := .split 34 0x4031431040314380403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310403143804310 7 8 (81579803604007) box10569_8_gram2 box10569_8_gram3
theorem box10569_8_gram1_checked : box10569_8_gram1.checkToFrom row10569Orientation.signs (fun _ => false) box10569_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box10569_8_gram1_run box10569_8_gram1_left_eq box10569_8_gram1_right_eq box10569_8_gram2_checked box10569_8_gram3_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
