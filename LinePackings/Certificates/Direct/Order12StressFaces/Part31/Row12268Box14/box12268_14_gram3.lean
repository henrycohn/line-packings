module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12268Box14.Bounds

/-! # Gram checks for row 12268 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12268_14_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram2_left.bind (run row12268Orientation.signs 15 0x86b282b5b285a5b282b5b28563b782b5b685b28564ba64b965b782b6b386))).map Grid.toRows)
private def box12268_14_gram3_run0 : Option (Grid 12) := box12268_14_gram3_run0Rows.map Grid.ofRows
private theorem box12268_14_gram3_run0_eq : (box12268_14_gram2_left.bind (run row12268Orientation.signs 15 0x86b282b5b285a5b282b5b28563b782b5b685b28564ba64b965b782b6b386)) = box12268_14_gram3_run0 := by decide +kernel

private theorem box12268_14_gram3_run : box12268_14_gram2_left.bind (run row12268Orientation.signs 15 0x86b282b5b285a5b282b5b28563b782b5b685b28564ba64b965b782b6b386) = box12268_14_gram3_run0 :=
  box12268_14_gram3_run0_eq

private def box12268_14_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram3_run0 0 0 6 11 (-146048099559393) false).map Grid.toRows)
private def box12268_14_gram3_left : Option (Grid 12) := box12268_14_gram3_leftRows.map Grid.ofRows
private theorem box12268_14_gram3_left_eq : splitChild? row12268Orientation.signs box12268_14_gram3_run0 0 0 6 11 (-146048099559393) false = box12268_14_gram3_left := by decide +kernel

private def box12268_14_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram3_run0 0 0 6 11 (-146048099559393) true).map Grid.toRows)
private def box12268_14_gram3_right : Option (Grid 12) := box12268_14_gram3_rightRows.map Grid.ofRows
private theorem box12268_14_gram3_right_eq : splitChild? row12268Orientation.signs box12268_14_gram3_run0 0 0 6 11 (-146048099559393) true = box12268_14_gram3_right := by decide +kernel

private def box12268_14_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram3_left.bind (run row12268Orientation.signs 1 0x82b6))).map Grid.toRows)
private def box12268_14_gram4_run0 : Option (Grid 12) := box12268_14_gram4_run0Rows.map Grid.ofRows
private theorem box12268_14_gram4_run0_eq : (box12268_14_gram3_left.bind (run row12268Orientation.signs 1 0x82b6)) = box12268_14_gram4_run0 := by decide +kernel

private theorem box12268_14_gram4_run : box12268_14_gram3_left.bind (run row12268Orientation.signs 1 0x82b6) = box12268_14_gram4_run0 :=
  box12268_14_gram4_run0_eq

def box12268_14_gram4 : Tree 12 := .close 1 0x82b6
private theorem box12268_14_gram4_checked : box12268_14_gram4.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram3_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram4_run (by decide +kernel)

private def box12268_14_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram3_right.bind (run row12268Orientation.signs 5 0x74a6a375a3b7a7b692b6))).map Grid.toRows)
private def box12268_14_gram5_run0 : Option (Grid 12) := box12268_14_gram5_run0Rows.map Grid.ofRows
private theorem box12268_14_gram5_run0_eq : (box12268_14_gram3_right.bind (run row12268Orientation.signs 5 0x74a6a375a3b7a7b692b6)) = box12268_14_gram5_run0 := by decide +kernel

private theorem box12268_14_gram5_run : box12268_14_gram3_right.bind (run row12268Orientation.signs 5 0x74a6a375a3b7a7b692b6) = box12268_14_gram5_run0 :=
  box12268_14_gram5_run0_eq

private def box12268_14_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram5_run0 0 0 6 8 (-58535541059017) false).map Grid.toRows)
private def box12268_14_gram5_left : Option (Grid 12) := box12268_14_gram5_leftRows.map Grid.ofRows
private theorem box12268_14_gram5_left_eq : splitChild? row12268Orientation.signs box12268_14_gram5_run0 0 0 6 8 (-58535541059017) false = box12268_14_gram5_left := by decide +kernel

private def box12268_14_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram5_run0 0 0 6 8 (-58535541059017) true).map Grid.toRows)
private def box12268_14_gram5_right : Option (Grid 12) := box12268_14_gram5_rightRows.map Grid.ofRows
private theorem box12268_14_gram5_right_eq : splitChild? row12268Orientation.signs box12268_14_gram5_run0 0 0 6 8 (-58535541059017) true = box12268_14_gram5_right := by decide +kernel

private def box12268_14_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b982a142b132a132213032b882b6b2964296b386a3869286))).map Grid.toRows)
private def box12268_14_gram6_run0 : Option (Grid 12) := box12268_14_gram6_run0Rows.map Grid.ofRows
private theorem box12268_14_gram6_run0_eq : (box12268_14_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b982a142b132a132213032b882b6b2964296b386a3869286)) = box12268_14_gram6_run0 := by decide +kernel

private theorem box12268_14_gram6_run : box12268_14_gram5_left.bind (run row12268Orientation.signs 17 0x91a49174a9b291b2b1a2b982a142b132a132213032b882b6b2964296b386a3869286) = box12268_14_gram6_run0 :=
  box12268_14_gram6_run0_eq

def box12268_14_gram6 : Tree 12 := .close 17 0x91a49174a9b291b2b1a2b982a142b132a132213032b882b6b2964296b386a3869286
private theorem box12268_14_gram6_checked : box12268_14_gram6.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram5_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram6_run (by decide +kernel)

private def box12268_14_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram5_right.bind (run row12268Orientation.signs 1 0xa386))).map Grid.toRows)
private def box12268_14_gram7_run0 : Option (Grid 12) := box12268_14_gram7_run0Rows.map Grid.ofRows
private theorem box12268_14_gram7_run0_eq : (box12268_14_gram5_right.bind (run row12268Orientation.signs 1 0xa386)) = box12268_14_gram7_run0 := by decide +kernel

private theorem box12268_14_gram7_run : box12268_14_gram5_right.bind (run row12268Orientation.signs 1 0xa386) = box12268_14_gram7_run0 :=
  box12268_14_gram7_run0_eq

private def box12268_14_gram7_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram7_run0 0 0 6 11 (-130429247255668) false).map Grid.toRows)
private def box12268_14_gram7_left : Option (Grid 12) := box12268_14_gram7_leftRows.map Grid.ofRows
private theorem box12268_14_gram7_left_eq : splitChild? row12268Orientation.signs box12268_14_gram7_run0 0 0 6 11 (-130429247255668) false = box12268_14_gram7_left := by decide +kernel

private def box12268_14_gram7_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram7_run0 0 0 6 11 (-130429247255668) true).map Grid.toRows)
private def box12268_14_gram7_right : Option (Grid 12) := box12268_14_gram7_rightRows.map Grid.ofRows
private theorem box12268_14_gram7_right_eq : splitChild? row12268Orientation.signs box12268_14_gram7_run0 0 0 6 11 (-130429247255668) true = box12268_14_gram7_right := by decide +kernel

private def box12268_14_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram7_left.bind (run row12268Orientation.signs 18 0x30414321213032b832b643a64296b37682b5b285a37564ba64b963b7a7b692b682b6b386))).map Grid.toRows)
private def box12268_14_gram8_run0 : Option (Grid 12) := box12268_14_gram8_run0Rows.map Grid.ofRows
private theorem box12268_14_gram8_run0_eq : (box12268_14_gram7_left.bind (run row12268Orientation.signs 18 0x30414321213032b832b643a64296b37682b5b285a37564ba64b963b7a7b692b682b6b386)) = box12268_14_gram8_run0 := by decide +kernel

private theorem box12268_14_gram8_run : box12268_14_gram7_left.bind (run row12268Orientation.signs 18 0x30414321213032b832b643a64296b37682b5b285a37564ba64b963b7a7b692b682b6b386) = box12268_14_gram8_run0 :=
  box12268_14_gram8_run0_eq

def box12268_14_gram8 : Tree 12 := .close 18 0x30414321213032b832b643a64296b37682b5b285a37564ba64b963b7a7b692b682b6b386
private theorem box12268_14_gram8_checked : box12268_14_gram8.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram7_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram8_run (by decide +kernel)

private def box12268_14_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram7_right.bind (run row12268Orientation.signs 16 0x403143104031431040314310403174a643a64296a3b7a7b692b672b6b4a6b386))).map Grid.toRows)
private def box12268_14_gram9_run0 : Option (Grid 12) := box12268_14_gram9_run0Rows.map Grid.ofRows
private theorem box12268_14_gram9_run0_eq : (box12268_14_gram7_right.bind (run row12268Orientation.signs 16 0x403143104031431040314310403174a643a64296a3b7a7b692b672b6b4a6b386)) = box12268_14_gram9_run0 := by decide +kernel

private theorem box12268_14_gram9_run : box12268_14_gram7_right.bind (run row12268Orientation.signs 16 0x403143104031431040314310403174a643a64296a3b7a7b692b672b6b4a6b386) = box12268_14_gram9_run0 :=
  box12268_14_gram9_run0_eq

private def box12268_14_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram9_run0 0 0 6 8 (-43656951658864) false).map Grid.toRows)
private def box12268_14_gram9_left : Option (Grid 12) := box12268_14_gram9_leftRows.map Grid.ofRows
private theorem box12268_14_gram9_left_eq : splitChild? row12268Orientation.signs box12268_14_gram9_run0 0 0 6 8 (-43656951658864) false = box12268_14_gram9_left := by decide +kernel

private def box12268_14_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12268Orientation.signs box12268_14_gram9_run0 0 0 6 8 (-43656951658864) true).map Grid.toRows)
private def box12268_14_gram9_right : Option (Grid 12) := box12268_14_gram9_rightRows.map Grid.ofRows
private theorem box12268_14_gram9_right_eq : splitChild? row12268Orientation.signs box12268_14_gram9_run0 0 0 6 8 (-43656951658864) true = box12268_14_gram9_right := by decide +kernel

private def box12268_14_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram9_left.bind (run row12268Orientation.signs 13 0x3241213032b843a64296928682b5b285a3b763b782b6b386a386))).map Grid.toRows)
private def box12268_14_gram10_run0 : Option (Grid 12) := box12268_14_gram10_run0Rows.map Grid.ofRows
private theorem box12268_14_gram10_run0_eq : (box12268_14_gram9_left.bind (run row12268Orientation.signs 13 0x3241213032b843a64296928682b5b285a3b763b782b6b386a386)) = box12268_14_gram10_run0 := by decide +kernel

private theorem box12268_14_gram10_run : box12268_14_gram9_left.bind (run row12268Orientation.signs 13 0x3241213032b843a64296928682b5b285a3b763b782b6b386a386) = box12268_14_gram10_run0 :=
  box12268_14_gram10_run0_eq

def box12268_14_gram10 : Tree 12 := .close 13 0x3241213032b843a64296928682b5b285a3b763b782b6b386a386
private theorem box12268_14_gram10_checked : box12268_14_gram10.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram9_left = true :=
  Tree.checkToFrom_close_eq box12268_14_gram10_run (by decide +kernel)

private def box12268_14_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram9_right.bind (run row12268Orientation.signs 32 0x43b7b4a674a6b3a663a4a36464a343a2a3424271423121304310321021b964b7b186b194619491747453403121304310321054977453403121304310321054978173403121304310321054ba75b872a887a643a6a5869586a28640312130431065b853b8a3b7a8b687b687a643a6b386a386328640314310))).map Grid.toRows)
private def box12268_14_gram11_run0 : Option (Grid 12) := box12268_14_gram11_run0Rows.map Grid.ofRows
private theorem box12268_14_gram11_run0_eq : (box12268_14_gram9_right.bind (run row12268Orientation.signs 32 0x43b7b4a674a6b3a663a4a36464a343a2a3424271423121304310321021b964b7b186b194619491747453403121304310321054977453403121304310321054978173403121304310321054ba75b872a887a643a6a5869586a28640312130431065b853b8a3b7a8b687b687a643a6b386a386328640314310)) = box12268_14_gram11_run0 := by decide +kernel

private def box12268_14_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12268_14_gram11_run0.bind (run row12268Orientation.signs 28 0x43b7b4a674a6b3a663a4a36464a343a2a3424271423121304310321021b964b7b186b1946194917474534031213043103210549774534031))).map Grid.toRows)
private def box12268_14_gram11_run32 : Option (Grid 12) := box12268_14_gram11_run32Rows.map Grid.ofRows
private theorem box12268_14_gram11_run32_eq : (box12268_14_gram11_run0.bind (run row12268Orientation.signs 28 0x43b7b4a674a6b3a663a4a36464a343a2a3424271423121304310321021b964b7b186b1946194917474534031213043103210549774534031)) = box12268_14_gram11_run32 := by decide +kernel

private theorem box12268_14_gram11_run : box12268_14_gram9_right.bind (run row12268Orientation.signs 60 0x43b7b4a674a6b3a663a4a36464a343a2a3424271423121304310321021b964b7b186b194619491747453403121304310321054977453403121304310321054978173403121304310321054ba75b872a887a643a6a5869586a28640312130431065b853b8a3b7a8b687b687a643a6b386a386328640314310) = box12268_14_gram11_run32 :=
  run_from_eq row12268Orientation.signs 32 28 0x43b7b4a674a6b3a663a4a36464a343a2a3424271423121304310321021b964b7b186b194619491747453403121304310321054977453403121304310321054978173403121304310321054ba75b872a887a643a6a5869586a28640312130431065b853b8a3b7a8b687b687a643a6b386a386328640314310 box12268_14_gram11_run0_eq (box12268_14_gram11_run32_eq)

def box12268_14_gram11 : Tree 12 := .close 60 0x43b7b4a674a6b3a663a4a36464a343a2a3424271423121304310321021b964b7b186b194619491747453403121304310321054977453403121304310321054978173403121304310321054ba75b872a887a643a6a5869586a28640312130431065b853b8a3b7a8b687b687a643a6b386a386328640314310
private theorem box12268_14_gram11_checked : box12268_14_gram11.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram9_right = true :=
  Tree.checkToFrom_close_eq box12268_14_gram11_run (by decide +kernel)

def box12268_14_gram9 : Tree 12 := .split 16 0x403143104031431040314310403174a643a64296a3b7a7b692b672b6b4a6b386 6 8 (-43656951658864) box12268_14_gram10 box12268_14_gram11
private theorem box12268_14_gram9_checked : box12268_14_gram9.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram7_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram9_run box12268_14_gram9_left_eq box12268_14_gram9_right_eq box12268_14_gram10_checked box12268_14_gram11_checked

def box12268_14_gram7 : Tree 12 := .split 1 0xa386 6 11 (-130429247255668) box12268_14_gram8 box12268_14_gram9
private theorem box12268_14_gram7_checked : box12268_14_gram7.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram5_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram7_run box12268_14_gram7_left_eq box12268_14_gram7_right_eq box12268_14_gram8_checked box12268_14_gram9_checked

def box12268_14_gram5 : Tree 12 := .split 5 0x74a6a375a3b7a7b692b6 6 8 (-58535541059017) box12268_14_gram6 box12268_14_gram7
private theorem box12268_14_gram5_checked : box12268_14_gram5.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram3_right = true :=
  Tree.checkToFrom_split_eq box12268_14_gram5_run box12268_14_gram5_left_eq box12268_14_gram5_right_eq box12268_14_gram6_checked box12268_14_gram7_checked

def box12268_14_gram3 : Tree 12 := .split 15 0x86b282b5b285a5b282b5b28563b782b5b685b28564ba64b965b782b6b386 6 11 (-146048099559393) box12268_14_gram4 box12268_14_gram5
theorem box12268_14_gram3_checked : box12268_14_gram3.checkToFrom row12268Orientation.signs (fun _ => false) box12268_14_gram2_left = true :=
  Tree.checkToFrom_split_eq box12268_14_gram3_run box12268_14_gram3_left_eq box12268_14_gram3_right_eq box12268_14_gram4_checked box12268_14_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
