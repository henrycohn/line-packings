module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part31.Row12271Box14.Bounds

/-! # Gram checks for row 12271 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12271_14_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram0_right.bind (run row12271Orientation.signs 1 0x90b8))).map Grid.toRows)
private def box12271_14_gram34_run0 : Option (Grid 12) := box12271_14_gram34_run0Rows.map Grid.ofRows
private theorem box12271_14_gram34_run0_eq : (box12271_14_gram0_right.bind (run row12271Orientation.signs 1 0x90b8)) = box12271_14_gram34_run0 := by decide +kernel

private theorem box12271_14_gram34_run : box12271_14_gram0_right.bind (run row12271Orientation.signs 1 0x90b8) = box12271_14_gram34_run0 :=
  box12271_14_gram34_run0_eq

private def box12271_14_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram34_run0 0 0 0 11 (114936726926341) false).map Grid.toRows)
private def box12271_14_gram34_left : Option (Grid 12) := box12271_14_gram34_leftRows.map Grid.ofRows
private theorem box12271_14_gram34_left_eq : splitChild? row12271Orientation.signs box12271_14_gram34_run0 0 0 0 11 (114936726926341) false = box12271_14_gram34_left := by decide +kernel

private def box12271_14_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram34_run0 0 0 0 11 (114936726926341) true).map Grid.toRows)
private def box12271_14_gram34_right : Option (Grid 12) := box12271_14_gram34_rightRows.map Grid.ofRows
private theorem box12271_14_gram34_right_eq : splitChild? row12271Orientation.signs box12271_14_gram34_run0 0 0 0 11 (114936726926341) true = box12271_14_gram34_right := by decide +kernel

private theorem box12271_14_gram35_run : box12271_14_gram34_left.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram34_left :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram34_left

private def box12271_14_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram34_left 0 0 3 11 (-133202044065257) false).map Grid.toRows)
private def box12271_14_gram35_left : Option (Grid 12) := box12271_14_gram35_leftRows.map Grid.ofRows
private theorem box12271_14_gram35_left_eq : splitChild? row12271Orientation.signs box12271_14_gram34_left 0 0 3 11 (-133202044065257) false = box12271_14_gram35_left := by decide +kernel

private def box12271_14_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram34_left 0 0 3 11 (-133202044065257) true).map Grid.toRows)
private def box12271_14_gram35_right : Option (Grid 12) := box12271_14_gram35_rightRows.map Grid.ofRows
private theorem box12271_14_gram35_right_eq : splitChild? row12271Orientation.signs box12271_14_gram34_left 0 0 3 11 (-133202044065257) true = box12271_14_gram35_right := by decide +kernel

private def box12271_14_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram35_left.bind (run row12271Orientation.signs 3 0xa083a3b7b083))).map Grid.toRows)
private def box12271_14_gram36_run0 : Option (Grid 12) := box12271_14_gram36_run0Rows.map Grid.ofRows
private theorem box12271_14_gram36_run0_eq : (box12271_14_gram35_left.bind (run row12271Orientation.signs 3 0xa083a3b7b083)) = box12271_14_gram36_run0 := by decide +kernel

private theorem box12271_14_gram36_run : box12271_14_gram35_left.bind (run row12271Orientation.signs 3 0xa083a3b7b083) = box12271_14_gram36_run0 :=
  box12271_14_gram36_run0_eq

private def box12271_14_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram36_run0 0 0 0 11 (65854928627862) false).map Grid.toRows)
private def box12271_14_gram36_left : Option (Grid 12) := box12271_14_gram36_leftRows.map Grid.ofRows
private theorem box12271_14_gram36_left_eq : splitChild? row12271Orientation.signs box12271_14_gram36_run0 0 0 0 11 (65854928627862) false = box12271_14_gram36_left := by decide +kernel

private def box12271_14_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram36_run0 0 0 0 11 (65854928627862) true).map Grid.toRows)
private def box12271_14_gram36_right : Option (Grid 12) := box12271_14_gram36_rightRows.map Grid.ofRows
private theorem box12271_14_gram36_right_eq : splitChild? row12271Orientation.signs box12271_14_gram36_run0 0 0 0 11 (65854928627862) true = box12271_14_gram36_right := by decide +kernel

private theorem box12271_14_gram37_run : box12271_14_gram36_left.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram36_left :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram36_left

private def box12271_14_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram36_left 0 0 3 11 (-171265732903882) false).map Grid.toRows)
private def box12271_14_gram37_left : Option (Grid 12) := box12271_14_gram37_leftRows.map Grid.ofRows
private theorem box12271_14_gram37_left_eq : splitChild? row12271Orientation.signs box12271_14_gram36_left 0 0 3 11 (-171265732903882) false = box12271_14_gram37_left := by decide +kernel

private def box12271_14_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram36_left 0 0 3 11 (-171265732903882) true).map Grid.toRows)
private def box12271_14_gram37_right : Option (Grid 12) := box12271_14_gram37_rightRows.map Grid.ofRows
private theorem box12271_14_gram37_right_eq : splitChild? row12271Orientation.signs box12271_14_gram36_left 0 0 3 11 (-171265732903882) true = box12271_14_gram37_right := by decide +kernel

private def box12271_14_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram37_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b31050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b310a3b7b1a487b370b3a18350738170b1305120b31050b8b1a4a183b083708380738170b13053b8a3b787b370b3b083))).map Grid.toRows)
private def box12271_14_gram38_run0 : Option (Grid 12) := box12271_14_gram38_run0Rows.map Grid.ofRows
private theorem box12271_14_gram38_run0_eq : (box12271_14_gram37_left.bind (run row12271Orientation.signs 32 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b31050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b310a3b7b1a487b370b3a18350738170b1305120b31050b8b1a4a183b083708380738170b13053b8a3b787b370b3b083)) = box12271_14_gram38_run0 := by decide +kernel

private def box12271_14_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram38_run0.bind (run row12271Orientation.signs 32 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b31050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3))).map Grid.toRows)
private def box12271_14_gram38_run32 : Option (Grid 12) := box12271_14_gram38_run32Rows.map Grid.ofRows
private theorem box12271_14_gram38_run32_eq : (box12271_14_gram38_run0.bind (run row12271Orientation.signs 32 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b31050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3)) = box12271_14_gram38_run32 := by decide +kernel

private def box12271_14_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram38_run32.bind (run row12271Orientation.signs 32 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183))).map Grid.toRows)
private def box12271_14_gram38_run64 : Option (Grid 12) := box12271_14_gram38_run64Rows.map Grid.ofRows
private theorem box12271_14_gram38_run64_eq : (box12271_14_gram38_run32.bind (run row12271Orientation.signs 32 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183)) = box12271_14_gram38_run64 := by decide +kernel

private def box12271_14_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram38_run64.bind (run row12271Orientation.signs 32 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183))).map Grid.toRows)
private def box12271_14_gram38_run96 : Option (Grid 12) := box12271_14_gram38_run96Rows.map Grid.ofRows
private theorem box12271_14_gram38_run96_eq : (box12271_14_gram38_run64.bind (run row12271Orientation.signs 32 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183)) = box12271_14_gram38_run96 := by decide +kernel

private def box12271_14_gram38_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram38_run96.bind (run row12271Orientation.signs 30 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251))).map Grid.toRows)
private def box12271_14_gram38_run128 : Option (Grid 12) := box12271_14_gram38_run128Rows.map Grid.ofRows
private theorem box12271_14_gram38_run128_eq : (box12271_14_gram38_run96.bind (run row12271Orientation.signs 30 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251)) = box12271_14_gram38_run128 := by decide +kernel

private theorem box12271_14_gram38_run : box12271_14_gram37_left.bind (run row12271Orientation.signs 158 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b31050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b310a3b7b1a487b370b3a18350738170b1305120b31050b8b1a4a183b083708380738170b13053b8a3b787b370b3b083) = box12271_14_gram38_run128 :=
  run_from_eq row12271Orientation.signs 32 126 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b31050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b310a3b7b1a487b370b3a18350738170b1305120b31050b8b1a4a183b083708380738170b13053b8a3b787b370b3b083 box12271_14_gram38_run0_eq (run_from_eq row12271Orientation.signs 32 94 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b31050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3 box12271_14_gram38_run32_eq (run_from_eq row12271Orientation.signs 32 62 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183 box12271_14_gram38_run64_eq (run_from_eq row12271Orientation.signs 32 30 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183 box12271_14_gram38_run96_eq (box12271_14_gram38_run128_eq))))

private def box12271_14_gram38_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram38_run128 0 0 3 11 (-186275700355966) false).map Grid.toRows)
private def box12271_14_gram38_left : Option (Grid 12) := box12271_14_gram38_leftRows.map Grid.ofRows
private theorem box12271_14_gram38_left_eq : splitChild? row12271Orientation.signs box12271_14_gram38_run128 0 0 3 11 (-186275700355966) false = box12271_14_gram38_left := by decide +kernel

private def box12271_14_gram38_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram38_run128 0 0 3 11 (-186275700355966) true).map Grid.toRows)
private def box12271_14_gram38_right : Option (Grid 12) := box12271_14_gram38_rightRows.map Grid.ofRows
private theorem box12271_14_gram38_right_eq : splitChild? row12271Orientation.signs box12271_14_gram38_run128 0 0 3 11 (-186275700355966) true = box12271_14_gram38_right := by decide +kernel

private def box12271_14_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram38_left.bind (run row12271Orientation.signs 1 0xb130))).map Grid.toRows)
private def box12271_14_gram39_run0 : Option (Grid 12) := box12271_14_gram39_run0Rows.map Grid.ofRows
private theorem box12271_14_gram39_run0_eq : (box12271_14_gram38_left.bind (run row12271Orientation.signs 1 0xb130)) = box12271_14_gram39_run0 := by decide +kernel

private theorem box12271_14_gram39_run : box12271_14_gram38_left.bind (run row12271Orientation.signs 1 0xb130) = box12271_14_gram39_run0 :=
  box12271_14_gram39_run0_eq

def box12271_14_gram39 : Tree 12 := .close 1 0xb130
private theorem box12271_14_gram39_checked : box12271_14_gram39.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram38_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram39_run (by decide +kernel)

private def box12271_14_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram38_right.bind (run row12271Orientation.signs 8 0x312032b882b5b28582a3a280b2303210))).map Grid.toRows)
private def box12271_14_gram40_run0 : Option (Grid 12) := box12271_14_gram40_run0Rows.map Grid.ofRows
private theorem box12271_14_gram40_run0_eq : (box12271_14_gram38_right.bind (run row12271Orientation.signs 8 0x312032b882b5b28582a3a280b2303210)) = box12271_14_gram40_run0 := by decide +kernel

private theorem box12271_14_gram40_run : box12271_14_gram38_right.bind (run row12271Orientation.signs 8 0x312032b882b5b28582a3a280b2303210) = box12271_14_gram40_run0 :=
  box12271_14_gram40_run0_eq

def box12271_14_gram40 : Tree 12 := .close 8 0x312032b882b5b28582a3a280b2303210
private theorem box12271_14_gram40_checked : box12271_14_gram40.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram38_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram40_run (by decide +kernel)

def box12271_14_gram38 : Tree 12 := .split 158 0x82b5b28582a3a280b2302130321032a8a3b782b5b25151b021b0a280b230b1305120b310a210321050b882b5a1b4b1a4a183b083a083807350b2b251a2b051b021b0b230b1305120321050b8a3b7b1a487b3a0b370b3a183b083a083807350b2b25151b021b0b230b1305120b310321050b8a3b7b1a487b370b3a183b083807350b2b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b08380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b31050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b1305120b310b21050b8a3b7b1a487b370b3a183b083708380735073b25151b021b0b310a3b7b1a487b370b3a18350738170b1305120b31050b8b1a4a183b083708380738170b13053b8a3b787b370b3b083 3 11 (-186275700355966) box12271_14_gram39 box12271_14_gram40
private theorem box12271_14_gram38_checked : box12271_14_gram38.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram37_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram38_run box12271_14_gram38_left_eq box12271_14_gram38_right_eq box12271_14_gram39_checked box12271_14_gram40_checked

private theorem box12271_14_gram41_run : box12271_14_gram37_right.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram37_right :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram37_right

private def box12271_14_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram37_right 0 0 0 11 (43199480369019) false).map Grid.toRows)
private def box12271_14_gram41_left : Option (Grid 12) := box12271_14_gram41_leftRows.map Grid.ofRows
private theorem box12271_14_gram41_left_eq : splitChild? row12271Orientation.signs box12271_14_gram37_right 0 0 0 11 (43199480369019) false = box12271_14_gram41_left := by decide +kernel

private def box12271_14_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram37_right 0 0 0 11 (43199480369019) true).map Grid.toRows)
private def box12271_14_gram41_right : Option (Grid 12) := box12271_14_gram41_rightRows.map Grid.ofRows
private theorem box12271_14_gram41_right_eq : splitChild? row12271Orientation.signs box12271_14_gram37_right 0 0 0 11 (43199480369019) true = box12271_14_gram41_right := by decide +kernel

private def box12271_14_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram41_left.bind (run row12271Orientation.signs 3 0x512050b850b2))).map Grid.toRows)
private def box12271_14_gram42_run0 : Option (Grid 12) := box12271_14_gram42_run0Rows.map Grid.ofRows
private theorem box12271_14_gram42_run0_eq : (box12271_14_gram41_left.bind (run row12271Orientation.signs 3 0x512050b850b2)) = box12271_14_gram42_run0 := by decide +kernel

private theorem box12271_14_gram42_run : box12271_14_gram41_left.bind (run row12271Orientation.signs 3 0x512050b850b2) = box12271_14_gram42_run0 :=
  box12271_14_gram42_run0_eq

private def box12271_14_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram42_run0 0 0 3 11 (-152233888484570) false).map Grid.toRows)
private def box12271_14_gram42_left : Option (Grid 12) := box12271_14_gram42_leftRows.map Grid.ofRows
private theorem box12271_14_gram42_left_eq : splitChild? row12271Orientation.signs box12271_14_gram42_run0 0 0 3 11 (-152233888484570) false = box12271_14_gram42_left := by decide +kernel

private def box12271_14_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram42_run0 0 0 3 11 (-152233888484570) true).map Grid.toRows)
private def box12271_14_gram42_right : Option (Grid 12) := box12271_14_gram42_rightRows.map Grid.ofRows
private theorem box12271_14_gram42_right_eq : splitChild? row12271Orientation.signs box12271_14_gram42_run0 0 0 3 11 (-152233888484570) true = box12271_14_gram42_right := by decide +kernel

private def box12271_14_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram42_left.bind (run row12271Orientation.signs 15 0xb1a4a18381b0b183a08381b0a8b7a0b3b1838173875353b8a3b787b3b130))).map Grid.toRows)
private def box12271_14_gram43_run0 : Option (Grid 12) := box12271_14_gram43_run0Rows.map Grid.ofRows
private theorem box12271_14_gram43_run0_eq : (box12271_14_gram42_left.bind (run row12271Orientation.signs 15 0xb1a4a18381b0b183a08381b0a8b7a0b3b1838173875353b8a3b787b3b130)) = box12271_14_gram43_run0 := by decide +kernel

private theorem box12271_14_gram43_run : box12271_14_gram42_left.bind (run row12271Orientation.signs 15 0xb1a4a18381b0b183a08381b0a8b7a0b3b1838173875353b8a3b787b3b130) = box12271_14_gram43_run0 :=
  box12271_14_gram43_run0_eq

private def box12271_14_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram43_run0 0 0 0 11 (31871756239597) false).map Grid.toRows)
private def box12271_14_gram43_left : Option (Grid 12) := box12271_14_gram43_leftRows.map Grid.ofRows
private theorem box12271_14_gram43_left_eq : splitChild? row12271Orientation.signs box12271_14_gram43_run0 0 0 0 11 (31871756239597) false = box12271_14_gram43_left := by decide +kernel

private def box12271_14_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram43_run0 0 0 0 11 (31871756239597) true).map Grid.toRows)
private def box12271_14_gram43_right : Option (Grid 12) := box12271_14_gram43_rightRows.map Grid.ofRows
private theorem box12271_14_gram43_right_eq : splitChild? row12271Orientation.signs box12271_14_gram43_run0 0 0 0 11 (31871756239597) true = box12271_14_gram43_right := by decide +kernel

private def box12271_14_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram43_left.bind (run row12271Orientation.signs 23 0xa194a9b091b090b660b290b1b25191b021b090b292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b130))).map Grid.toRows)
private def box12271_14_gram44_run0 : Option (Grid 12) := box12271_14_gram44_run0Rows.map Grid.ofRows
private theorem box12271_14_gram44_run0_eq : (box12271_14_gram43_left.bind (run row12271Orientation.signs 23 0xa194a9b091b090b660b290b1b25191b021b090b292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b130)) = box12271_14_gram44_run0 := by decide +kernel

private theorem box12271_14_gram44_run : box12271_14_gram43_left.bind (run row12271Orientation.signs 23 0xa194a9b091b090b660b290b1b25191b021b090b292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b130) = box12271_14_gram44_run0 :=
  box12271_14_gram44_run0_eq

def box12271_14_gram44 : Tree 12 := .close 23 0xa194a9b091b090b660b290b1b25191b021b090b292b1b25151b021b0b250512050b8b1a491a4a18350b281b0b130
private theorem box12271_14_gram44_checked : box12271_14_gram44.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram43_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram44_run (by decide +kernel)

private def box12271_14_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram43_right.bind (run row12271Orientation.signs 23 0xa194a941a9b091b090b690b260b292b1b25151b021b0512050b8b1a491a4a0b3a18350b2b25181b051b021b0b130))).map Grid.toRows)
private def box12271_14_gram45_run0 : Option (Grid 12) := box12271_14_gram45_run0Rows.map Grid.ofRows
private theorem box12271_14_gram45_run0_eq : (box12271_14_gram43_right.bind (run row12271Orientation.signs 23 0xa194a941a9b091b090b690b260b292b1b25151b021b0512050b8b1a491a4a0b3a18350b2b25181b051b021b0b130)) = box12271_14_gram45_run0 := by decide +kernel

private theorem box12271_14_gram45_run : box12271_14_gram43_right.bind (run row12271Orientation.signs 23 0xa194a941a9b091b090b690b260b292b1b25151b021b0512050b8b1a491a4a0b3a18350b2b25181b051b021b0b130) = box12271_14_gram45_run0 :=
  box12271_14_gram45_run0_eq

def box12271_14_gram45 : Tree 12 := .close 23 0xa194a941a9b091b090b690b260b292b1b25151b021b0512050b8b1a491a4a0b3a18350b2b25181b051b021b0b130
private theorem box12271_14_gram45_checked : box12271_14_gram45.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram43_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram45_run (by decide +kernel)

def box12271_14_gram43 : Tree 12 := .split 15 0xb1a4a18381b0b183a08381b0a8b7a0b3b1838173875353b8a3b787b3b130 0 11 (31871756239597) box12271_14_gram44 box12271_14_gram45
private theorem box12271_14_gram43_checked : box12271_14_gram43.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram42_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram43_run box12271_14_gram43_left_eq box12271_14_gram43_right_eq box12271_14_gram44_checked box12271_14_gram45_checked

private def box12271_14_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram42_right.bind (run row12271Orientation.signs 17 0x903191a4a1836052a9b3a8b3a5b365b3b183817393b863b853b8a3b793b763b787b3))).map Grid.toRows)
private def box12271_14_gram46_run0 : Option (Grid 12) := box12271_14_gram46_run0Rows.map Grid.ofRows
private theorem box12271_14_gram46_run0_eq : (box12271_14_gram42_right.bind (run row12271Orientation.signs 17 0x903191a4a1836052a9b3a8b3a5b365b3b183817393b863b853b8a3b793b763b787b3)) = box12271_14_gram46_run0 := by decide +kernel

private theorem box12271_14_gram46_run : box12271_14_gram42_right.bind (run row12271Orientation.signs 17 0x903191a4a1836052a9b3a8b3a5b365b3b183817393b863b853b8a3b793b763b787b3) = box12271_14_gram46_run0 :=
  box12271_14_gram46_run0_eq

private def box12271_14_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram46_run0 0 0 0 11 (31871756239597) false).map Grid.toRows)
private def box12271_14_gram46_left : Option (Grid 12) := box12271_14_gram46_leftRows.map Grid.ofRows
private theorem box12271_14_gram46_left_eq : splitChild? row12271Orientation.signs box12271_14_gram46_run0 0 0 0 11 (31871756239597) false = box12271_14_gram46_left := by decide +kernel

private def box12271_14_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram46_run0 0 0 0 11 (31871756239597) true).map Grid.toRows)
private def box12271_14_gram46_right : Option (Grid 12) := box12271_14_gram46_rightRows.map Grid.ofRows
private theorem box12271_14_gram46_right_eq : splitChild? row12271Orientation.signs box12271_14_gram46_run0 0 0 0 11 (31871756239597) true = box12271_14_gram46_right := by decide +kernel

private def box12271_14_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram46_left.bind (run row12271Orientation.signs 19 0x605265b160b161b051b0b19061b960b961b790b691a450b3a18350b290b1903191b081b0b130))).map Grid.toRows)
private def box12271_14_gram47_run0 : Option (Grid 12) := box12271_14_gram47_run0Rows.map Grid.ofRows
private theorem box12271_14_gram47_run0_eq : (box12271_14_gram46_left.bind (run row12271Orientation.signs 19 0x605265b160b161b051b0b19061b960b961b790b691a450b3a18350b290b1903191b081b0b130)) = box12271_14_gram47_run0 := by decide +kernel

private theorem box12271_14_gram47_run : box12271_14_gram46_left.bind (run row12271Orientation.signs 19 0x605265b160b161b051b0b19061b960b961b790b691a450b3a18350b290b1903191b081b0b130) = box12271_14_gram47_run0 :=
  box12271_14_gram47_run0_eq

def box12271_14_gram47 : Tree 12 := .close 19 0x605265b160b161b051b0b19061b960b961b790b691a450b3a18350b290b1903191b081b0b130
private theorem box12271_14_gram47_checked : box12271_14_gram47.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram46_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram47_run (by decide +kernel)

private def box12271_14_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram46_right.bind (run row12271Orientation.signs 32 0xb19390b191a4b193a15351b091a4b193a15350b251b0b25091a4b193a15351b091a4b193a15350b2903191b051b0b25090b691a4a15350b260529031b250512050b891a4a15351b0b130))).map Grid.toRows)
private def box12271_14_gram48_run0 : Option (Grid 12) := box12271_14_gram48_run0Rows.map Grid.ofRows
private theorem box12271_14_gram48_run0_eq : (box12271_14_gram46_right.bind (run row12271Orientation.signs 32 0xb19390b191a4b193a15351b091a4b193a15350b251b0b25091a4b193a15351b091a4b193a15350b2903191b051b0b25090b691a4a15350b260529031b250512050b891a4a15351b0b130)) = box12271_14_gram48_run0 := by decide +kernel

private def box12271_14_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram48_run0.bind (run row12271Orientation.signs 5 0xb19390b191a4b193a153))).map Grid.toRows)
private def box12271_14_gram48_run32 : Option (Grid 12) := box12271_14_gram48_run32Rows.map Grid.ofRows
private theorem box12271_14_gram48_run32_eq : (box12271_14_gram48_run0.bind (run row12271Orientation.signs 5 0xb19390b191a4b193a153)) = box12271_14_gram48_run32 := by decide +kernel

private theorem box12271_14_gram48_run : box12271_14_gram46_right.bind (run row12271Orientation.signs 37 0xb19390b191a4b193a15351b091a4b193a15350b251b0b25091a4b193a15351b091a4b193a15350b2903191b051b0b25090b691a4a15350b260529031b250512050b891a4a15351b0b130) = box12271_14_gram48_run32 :=
  run_from_eq row12271Orientation.signs 32 5 0xb19390b191a4b193a15351b091a4b193a15350b251b0b25091a4b193a15351b091a4b193a15350b2903191b051b0b25090b691a4a15350b260529031b250512050b891a4a15351b0b130 box12271_14_gram48_run0_eq (box12271_14_gram48_run32_eq)

private def box12271_14_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram48_run32 0 0 3 11 (-142717966274914) false).map Grid.toRows)
private def box12271_14_gram48_left : Option (Grid 12) := box12271_14_gram48_leftRows.map Grid.ofRows
private theorem box12271_14_gram48_left_eq : splitChild? row12271Orientation.signs box12271_14_gram48_run32 0 0 3 11 (-142717966274914) false = box12271_14_gram48_left := by decide +kernel

private def box12271_14_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram48_run32 0 0 3 11 (-142717966274914) true).map Grid.toRows)
private def box12271_14_gram48_right : Option (Grid 12) := box12271_14_gram48_rightRows.map Grid.ofRows
private theorem box12271_14_gram48_right_eq : splitChild? row12271Orientation.signs box12271_14_gram48_run32 0 0 3 11 (-142717966274914) true = box12271_14_gram48_right := by decide +kernel

private def box12271_14_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram48_left.bind (run row12271Orientation.signs 20 0x10a3a093a98390b193a1a94191b0a8b7a3b791a4a194a9b387b3a0b3b153a15390b191b051b0b130))).map Grid.toRows)
private def box12271_14_gram49_run0 : Option (Grid 12) := box12271_14_gram49_run0Rows.map Grid.ofRows
private theorem box12271_14_gram49_run0_eq : (box12271_14_gram48_left.bind (run row12271Orientation.signs 20 0x10a3a093a98390b193a1a94191b0a8b7a3b791a4a194a9b387b3a0b3b153a15390b191b051b0b130)) = box12271_14_gram49_run0 := by decide +kernel

private theorem box12271_14_gram49_run : box12271_14_gram48_left.bind (run row12271Orientation.signs 20 0x10a3a093a98390b193a1a94191b0a8b7a3b791a4a194a9b387b3a0b3b153a15390b191b051b0b130) = box12271_14_gram49_run0 :=
  box12271_14_gram49_run0_eq

def box12271_14_gram49 : Tree 12 := .close 20 0x10a3a093a98390b193a1a94191b0a8b7a3b791a4a194a9b387b3a0b3b153a15390b191b051b0b130
private theorem box12271_14_gram49_checked : box12271_14_gram49.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram48_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram49_run (by decide +kernel)

private def box12271_14_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram48_right.bind (run row12271Orientation.signs 6 0xa194a9b3a18391b081b0b130))).map Grid.toRows)
private def box12271_14_gram50_run0 : Option (Grid 12) := box12271_14_gram50_run0Rows.map Grid.ofRows
private theorem box12271_14_gram50_run0_eq : (box12271_14_gram48_right.bind (run row12271Orientation.signs 6 0xa194a9b3a18391b081b0b130)) = box12271_14_gram50_run0 := by decide +kernel

private theorem box12271_14_gram50_run : box12271_14_gram48_right.bind (run row12271Orientation.signs 6 0xa194a9b3a18391b081b0b130) = box12271_14_gram50_run0 :=
  box12271_14_gram50_run0_eq

def box12271_14_gram50 : Tree 12 := .close 6 0xa194a9b3a18391b081b0b130
private theorem box12271_14_gram50_checked : box12271_14_gram50.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram48_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram50_run (by decide +kernel)

def box12271_14_gram48 : Tree 12 := .split 37 0xb19390b191a4b193a15351b091a4b193a15350b251b0b25091a4b193a15351b091a4b193a15350b2903191b051b0b25090b691a4a15350b260529031b250512050b891a4a15351b0b130 3 11 (-142717966274914) box12271_14_gram49 box12271_14_gram50
private theorem box12271_14_gram48_checked : box12271_14_gram48.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram46_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram48_run box12271_14_gram48_left_eq box12271_14_gram48_right_eq box12271_14_gram49_checked box12271_14_gram50_checked

def box12271_14_gram46 : Tree 12 := .split 17 0x903191a4a1836052a9b3a8b3a5b365b3b183817393b863b853b8a3b793b763b787b3 0 11 (31871756239597) box12271_14_gram47 box12271_14_gram48
private theorem box12271_14_gram46_checked : box12271_14_gram46.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram42_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram46_run box12271_14_gram46_left_eq box12271_14_gram46_right_eq box12271_14_gram47_checked box12271_14_gram48_checked

def box12271_14_gram42 : Tree 12 := .split 3 0x512050b850b2 3 11 (-152233888484570) box12271_14_gram43 box12271_14_gram46
private theorem box12271_14_gram42_checked : box12271_14_gram42.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram41_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram42_run box12271_14_gram42_left_eq box12271_14_gram42_right_eq box12271_14_gram43_checked box12271_14_gram46_checked

private def box12271_14_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram41_right.bind (run row12271Orientation.signs 3 0x512050b8b130))).map Grid.toRows)
private def box12271_14_gram51_run0 : Option (Grid 12) := box12271_14_gram51_run0Rows.map Grid.ofRows
private theorem box12271_14_gram51_run0_eq : (box12271_14_gram41_right.bind (run row12271Orientation.signs 3 0x512050b8b130)) = box12271_14_gram51_run0 := by decide +kernel

private theorem box12271_14_gram51_run : box12271_14_gram41_right.bind (run row12271Orientation.signs 3 0x512050b8b130) = box12271_14_gram51_run0 :=
  box12271_14_gram51_run0_eq

private def box12271_14_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram51_run0 0 0 3 11 (-152233888484570) false).map Grid.toRows)
private def box12271_14_gram51_left : Option (Grid 12) := box12271_14_gram51_leftRows.map Grid.ofRows
private theorem box12271_14_gram51_left_eq : splitChild? row12271Orientation.signs box12271_14_gram51_run0 0 0 3 11 (-152233888484570) false = box12271_14_gram51_left := by decide +kernel

private def box12271_14_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram51_run0 0 0 3 11 (-152233888484570) true).map Grid.toRows)
private def box12271_14_gram51_right : Option (Grid 12) := box12271_14_gram51_rightRows.map Grid.ofRows
private theorem box12271_14_gram51_right_eq : splitChild? row12271Orientation.signs box12271_14_gram51_run0 0 0 3 11 (-152233888484570) true = box12271_14_gram51_right := by decide +kernel

private def box12271_14_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram51_left.bind (run row12271Orientation.signs 24 0xb15251322130b210321032b882b5b25151b021b0512050b8b1a4a18380738170b21053b8a8b7a3b787b370b321b0b130))).map Grid.toRows)
private def box12271_14_gram52_run0 : Option (Grid 12) := box12271_14_gram52_run0Rows.map Grid.ofRows
private theorem box12271_14_gram52_run0_eq : (box12271_14_gram51_left.bind (run row12271Orientation.signs 24 0xb15251322130b210321032b882b5b25151b021b0512050b8b1a4a18380738170b21053b8a8b7a3b787b370b321b0b130)) = box12271_14_gram52_run0 := by decide +kernel

private theorem box12271_14_gram52_run : box12271_14_gram51_left.bind (run row12271Orientation.signs 24 0xb15251322130b210321032b882b5b25151b021b0512050b8b1a4a18380738170b21053b8a8b7a3b787b370b321b0b130) = box12271_14_gram52_run0 :=
  box12271_14_gram52_run0_eq

def box12271_14_gram52 : Tree 12 := .close 24 0xb15251322130b210321032b882b5b25151b021b0512050b8b1a4a18380738170b21053b8a8b7a3b787b370b321b0b130
private theorem box12271_14_gram52_checked : box12271_14_gram52.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram51_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram52_run (by decide +kernel)

private def box12271_14_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram51_right.bind (run row12271Orientation.signs 32 0x10535162506265b160b161b051b021b061b991a4a9b3b1935193506291b061b060b993b891a4a9b3906290b193b092b0b98060b9b19390b1903191a4b193a18360528170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3))).map Grid.toRows)
private def box12271_14_gram53_run0 : Option (Grid 12) := box12271_14_gram53_run0Rows.map Grid.ofRows
private theorem box12271_14_gram53_run0_eq : (box12271_14_gram51_right.bind (run row12271Orientation.signs 32 0x10535162506265b160b161b051b021b061b991a4a9b3b1935193506291b061b060b993b891a4a9b3906290b193b092b0b98060b9b19390b1903191a4b193a18360528170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3)) = box12271_14_gram53_run0 := by decide +kernel

private def box12271_14_gram53_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram53_run0.bind (run row12271Orientation.signs 19 0x10535162506265b160b161b051b021b061b991a4a9b3b1935193506291b061b060b993b891a4))).map Grid.toRows)
private def box12271_14_gram53_run32 : Option (Grid 12) := box12271_14_gram53_run32Rows.map Grid.ofRows
private theorem box12271_14_gram53_run32_eq : (box12271_14_gram53_run0.bind (run row12271Orientation.signs 19 0x10535162506265b160b161b051b021b061b991a4a9b3b1935193506291b061b060b993b891a4)) = box12271_14_gram53_run32 := by decide +kernel

private theorem box12271_14_gram53_run : box12271_14_gram51_right.bind (run row12271Orientation.signs 51 0x10535162506265b160b161b051b021b061b991a4a9b3b1935193506291b061b060b993b891a4a9b3906290b193b092b0b98060b9b19390b1903191a4b193a18360528170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3) = box12271_14_gram53_run32 :=
  run_from_eq row12271Orientation.signs 32 19 0x10535162506265b160b161b051b021b061b991a4a9b3b1935193506291b061b060b993b891a4a9b3906290b193b092b0b98060b9b19390b1903191a4b193a18360528170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3 box12271_14_gram53_run0_eq (box12271_14_gram53_run32_eq)

def box12271_14_gram53 : Tree 12 := .close 51 0x10535162506265b160b161b051b021b061b991a4a9b3b1935193506291b061b060b993b891a4a9b3906290b193b092b0b98060b9b19390b1903191a4b193a18360528170a8b791a4a9b365b3a18370838753817093b863b853b8a8b7a3b793b763b787b370b3
private theorem box12271_14_gram53_checked : box12271_14_gram53.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram51_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram53_run (by decide +kernel)

def box12271_14_gram51 : Tree 12 := .split 3 0x512050b8b130 3 11 (-152233888484570) box12271_14_gram52 box12271_14_gram53
private theorem box12271_14_gram51_checked : box12271_14_gram51.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram41_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram51_run box12271_14_gram51_left_eq box12271_14_gram51_right_eq box12271_14_gram52_checked box12271_14_gram53_checked

def box12271_14_gram41 : Tree 12 := .split 0 0x0 0 11 (43199480369019) box12271_14_gram42 box12271_14_gram51
private theorem box12271_14_gram41_checked : box12271_14_gram41.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram37_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram41_run box12271_14_gram41_left_eq box12271_14_gram41_right_eq box12271_14_gram42_checked box12271_14_gram51_checked

def box12271_14_gram37 : Tree 12 := .split 0 0x0 3 11 (-171265732903882) box12271_14_gram38 box12271_14_gram41
private theorem box12271_14_gram37_checked : box12271_14_gram37.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram36_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram37_run box12271_14_gram37_left_eq box12271_14_gram37_right_eq box12271_14_gram38_checked box12271_14_gram41_checked

private def box12271_14_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram36_right.bind (run row12271Orientation.signs 32 0xb0525032b031b230b130b120321032a882b5b285b031a2b0b2302130b120321032b882b5b285a0b350b32130b210321053b832a8a3b782b5a2b021b0b310b210a210a1b7a0b321b0b380b130b120))).map Grid.toRows)
private def box12271_14_gram54_run0 : Option (Grid 12) := box12271_14_gram54_run0Rows.map Grid.ofRows
private theorem box12271_14_gram54_run0_eq : (box12271_14_gram36_right.bind (run row12271Orientation.signs 32 0xb0525032b031b230b130b120321032a882b5b285b031a2b0b2302130b120321032b882b5b285a0b350b32130b210321053b832a8a3b782b5a2b021b0b310b210a210a1b7a0b321b0b380b130b120)) = box12271_14_gram54_run0 := by decide +kernel

private def box12271_14_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram54_run0.bind (run row12271Orientation.signs 7 0xb0525032b031b230b130b1203210))).map Grid.toRows)
private def box12271_14_gram54_run32 : Option (Grid 12) := box12271_14_gram54_run32Rows.map Grid.ofRows
private theorem box12271_14_gram54_run32_eq : (box12271_14_gram54_run0.bind (run row12271Orientation.signs 7 0xb0525032b031b230b130b1203210)) = box12271_14_gram54_run32 := by decide +kernel

private theorem box12271_14_gram54_run : box12271_14_gram36_right.bind (run row12271Orientation.signs 39 0xb0525032b031b230b130b120321032a882b5b285b031a2b0b2302130b120321032b882b5b285a0b350b32130b210321053b832a8a3b782b5a2b021b0b310b210a210a1b7a0b321b0b380b130b120) = box12271_14_gram54_run32 :=
  run_from_eq row12271Orientation.signs 32 7 0xb0525032b031b230b130b120321032a882b5b285b031a2b0b2302130b120321032b882b5b285a0b350b32130b210321053b832a8a3b782b5a2b021b0b310b210a210a1b7a0b321b0b380b130b120 box12271_14_gram54_run0_eq (box12271_14_gram54_run32_eq)

def box12271_14_gram54 : Tree 12 := .close 39 0xb0525032b031b230b130b120321032a882b5b285b031a2b0b2302130b120321032b882b5b285a0b350b32130b210321053b832a8a3b782b5a2b021b0b310b210a210a1b7a0b321b0b380b130b120
private theorem box12271_14_gram54_checked : box12271_14_gram54.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram36_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram54_run (by decide +kernel)

def box12271_14_gram36 : Tree 12 := .split 3 0xa083a3b7b083 0 11 (65854928627862) box12271_14_gram37 box12271_14_gram54
private theorem box12271_14_gram36_checked : box12271_14_gram36.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram35_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram36_run box12271_14_gram36_left_eq box12271_14_gram36_right_eq box12271_14_gram37_checked box12271_14_gram54_checked

private def box12271_14_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram35_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7))).map Grid.toRows)
private def box12271_14_gram55_run0 : Option (Grid 12) := box12271_14_gram55_run0Rows.map Grid.ofRows
private theorem box12271_14_gram55_run0_eq : (box12271_14_gram35_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7)) = box12271_14_gram55_run0 := by decide +kernel

private theorem box12271_14_gram55_run : box12271_14_gram35_right.bind (run row12271Orientation.signs 5 0xb38693b863b893b763b7) = box12271_14_gram55_run0 :=
  box12271_14_gram55_run0_eq

private def box12271_14_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram55_run0 0 0 0 11 (67740379518258) false).map Grid.toRows)
private def box12271_14_gram55_left : Option (Grid 12) := box12271_14_gram55_leftRows.map Grid.ofRows
private theorem box12271_14_gram55_left_eq : splitChild? row12271Orientation.signs box12271_14_gram55_run0 0 0 0 11 (67740379518258) false = box12271_14_gram55_left := by decide +kernel

private def box12271_14_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram55_run0 0 0 0 11 (67740379518258) true).map Grid.toRows)
private def box12271_14_gram55_right : Option (Grid 12) := box12271_14_gram55_rightRows.map Grid.ofRows
private theorem box12271_14_gram55_right_eq : splitChild? row12271Orientation.signs box12271_14_gram55_run0 0 0 0 11 (67740379518258) true = box12271_14_gram55_right := by decide +kernel

private theorem box12271_14_gram56_run : box12271_14_gram55_left.bind (run row12271Orientation.signs 0 0x0) = box12271_14_gram55_left :=
  run_from_zero row12271Orientation.signs 0 box12271_14_gram55_left

private def box12271_14_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram55_left 0 0 3 11 (-99721014603215) false).map Grid.toRows)
private def box12271_14_gram56_left : Option (Grid 12) := box12271_14_gram56_leftRows.map Grid.ofRows
private theorem box12271_14_gram56_left_eq : splitChild? row12271Orientation.signs box12271_14_gram55_left 0 0 3 11 (-99721014603215) false = box12271_14_gram56_left := by decide +kernel

private def box12271_14_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram55_left 0 0 3 11 (-99721014603215) true).map Grid.toRows)
private def box12271_14_gram56_right : Option (Grid 12) := box12271_14_gram56_rightRows.map Grid.ofRows
private theorem box12271_14_gram56_right_eq : splitChild? row12271Orientation.signs box12271_14_gram55_left 0 0 3 11 (-99721014603215) true = box12271_14_gram56_right := by decide +kernel

private def box12271_14_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram56_left.bind (run row12271Orientation.signs 5 0x65a7a5b353b8a3b7a6b3))).map Grid.toRows)
private def box12271_14_gram57_run0 : Option (Grid 12) := box12271_14_gram57_run0Rows.map Grid.ofRows
private theorem box12271_14_gram57_run0_eq : (box12271_14_gram56_left.bind (run row12271Orientation.signs 5 0x65a7a5b353b8a3b7a6b3)) = box12271_14_gram57_run0 := by decide +kernel

private theorem box12271_14_gram57_run : box12271_14_gram56_left.bind (run row12271Orientation.signs 5 0x65a7a5b353b8a3b7a6b3) = box12271_14_gram57_run0 :=
  box12271_14_gram57_run0_eq

private def box12271_14_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram57_run0 0 0 0 11 (44142205814217) false).map Grid.toRows)
private def box12271_14_gram57_left : Option (Grid 12) := box12271_14_gram57_leftRows.map Grid.ofRows
private theorem box12271_14_gram57_left_eq : splitChild? row12271Orientation.signs box12271_14_gram57_run0 0 0 0 11 (44142205814217) false = box12271_14_gram57_left := by decide +kernel

private def box12271_14_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram57_run0 0 0 0 11 (44142205814217) true).map Grid.toRows)
private def box12271_14_gram57_right : Option (Grid 12) := box12271_14_gram57_rightRows.map Grid.ofRows
private theorem box12271_14_gram57_right_eq : splitChild? row12271Orientation.signs box12271_14_gram57_run0 0 0 0 11 (44142205814217) true = box12271_14_gram57_right := by decide +kernel

private def box12271_14_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram57_left.bind (run row12271Orientation.signs 2 0x605250b8))).map Grid.toRows)
private def box12271_14_gram58_run0 : Option (Grid 12) := box12271_14_gram58_run0Rows.map Grid.ofRows
private theorem box12271_14_gram58_run0_eq : (box12271_14_gram57_left.bind (run row12271Orientation.signs 2 0x605250b8)) = box12271_14_gram58_run0 := by decide +kernel

private theorem box12271_14_gram58_run : box12271_14_gram57_left.bind (run row12271Orientation.signs 2 0x605250b8) = box12271_14_gram58_run0 :=
  box12271_14_gram58_run0_eq

private def box12271_14_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram58_run0 0 0 3 11 (-116461529334236) false).map Grid.toRows)
private def box12271_14_gram58_left : Option (Grid 12) := box12271_14_gram58_leftRows.map Grid.ofRows
private theorem box12271_14_gram58_left_eq : splitChild? row12271Orientation.signs box12271_14_gram58_run0 0 0 3 11 (-116461529334236) false = box12271_14_gram58_left := by decide +kernel

private def box12271_14_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram58_run0 0 0 3 11 (-116461529334236) true).map Grid.toRows)
private def box12271_14_gram58_right : Option (Grid 12) := box12271_14_gram58_rightRows.map Grid.ofRows
private theorem box12271_14_gram58_right_eq : splitChild? row12271Orientation.signs box12271_14_gram58_run0 0 0 3 11 (-116461529334236) true = box12271_14_gram58_right := by decide +kernel

private def box12271_14_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram58_left.bind (run row12271Orientation.signs 14 0xb6306320321060b770b360b3605270b850b865a787b3a6b3a5b380b3))).map Grid.toRows)
private def box12271_14_gram59_run0 : Option (Grid 12) := box12271_14_gram59_run0Rows.map Grid.ofRows
private theorem box12271_14_gram59_run0_eq : (box12271_14_gram58_left.bind (run row12271Orientation.signs 14 0xb6306320321060b770b360b3605270b850b865a787b3a6b3a5b380b3)) = box12271_14_gram59_run0 := by decide +kernel

private theorem box12271_14_gram59_run : box12271_14_gram58_left.bind (run row12271Orientation.signs 14 0xb6306320321060b770b360b3605270b850b865a787b3a6b3a5b380b3) = box12271_14_gram59_run0 :=
  box12271_14_gram59_run0_eq

def box12271_14_gram59 : Tree 12 := .close 14 0xb6306320321060b770b360b3605270b850b865a787b3a6b3a5b380b3
private theorem box12271_14_gram59_checked : box12271_14_gram59.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram58_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram59_run (by decide +kernel)

private def box12271_14_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram58_right.bind (run row12271Orientation.signs 1 0xb630))).map Grid.toRows)
private def box12271_14_gram60_run0 : Option (Grid 12) := box12271_14_gram60_run0Rows.map Grid.ofRows
private theorem box12271_14_gram60_run0_eq : (box12271_14_gram58_right.bind (run row12271Orientation.signs 1 0xb630)) = box12271_14_gram60_run0 := by decide +kernel

private theorem box12271_14_gram60_run : box12271_14_gram58_right.bind (run row12271Orientation.signs 1 0xb630) = box12271_14_gram60_run0 :=
  box12271_14_gram60_run0_eq

def box12271_14_gram60 : Tree 12 := .close 1 0xb630
private theorem box12271_14_gram60_checked : box12271_14_gram60.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram58_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram60_run (by decide +kernel)

def box12271_14_gram58 : Tree 12 := .split 2 0x605250b8 3 11 (-116461529334236) box12271_14_gram59 box12271_14_gram60
private theorem box12271_14_gram58_checked : box12271_14_gram58.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram57_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram58_run box12271_14_gram58_left_eq box12271_14_gram58_right_eq box12271_14_gram59_checked box12271_14_gram60_checked

private def box12271_14_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram57_right.bind (run row12271Orientation.signs 3 0x6052512050b8))).map Grid.toRows)
private def box12271_14_gram61_run0 : Option (Grid 12) := box12271_14_gram61_run0Rows.map Grid.ofRows
private theorem box12271_14_gram61_run0_eq : (box12271_14_gram57_right.bind (run row12271Orientation.signs 3 0x6052512050b8)) = box12271_14_gram61_run0 := by decide +kernel

private theorem box12271_14_gram61_run : box12271_14_gram57_right.bind (run row12271Orientation.signs 3 0x6052512050b8) = box12271_14_gram61_run0 :=
  box12271_14_gram61_run0_eq

private def box12271_14_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram61_run0 0 0 3 11 (-116461529334236) false).map Grid.toRows)
private def box12271_14_gram61_left : Option (Grid 12) := box12271_14_gram61_leftRows.map Grid.ofRows
private theorem box12271_14_gram61_left_eq : splitChild? row12271Orientation.signs box12271_14_gram61_run0 0 0 3 11 (-116461529334236) false = box12271_14_gram61_left := by decide +kernel

private def box12271_14_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram61_run0 0 0 3 11 (-116461529334236) true).map Grid.toRows)
private def box12271_14_gram61_right : Option (Grid 12) := box12271_14_gram61_rightRows.map Grid.ofRows
private theorem box12271_14_gram61_right_eq : splitChild? row12271Orientation.signs box12271_14_gram61_run0 0 0 3 11 (-116461529334236) true = box12271_14_gram61_right := by decide +kernel

private def box12271_14_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram61_left.bind (run row12271Orientation.signs 32 0x71baa1b7b1a771a5a1945193a183816391b061b051b0613090b691a4b193a18360529031817065a791a4a9b3a5b3a1837083817075b853b8a8b7a3b787b3a6b370b3b130))).map Grid.toRows)
private def box12271_14_gram62_run0 : Option (Grid 12) := box12271_14_gram62_run0Rows.map Grid.ofRows
private theorem box12271_14_gram62_run0_eq : (box12271_14_gram61_left.bind (run row12271Orientation.signs 32 0x71baa1b7b1a771a5a1945193a183816391b061b051b0613090b691a4b193a18360529031817065a791a4a9b3a5b3a1837083817075b853b8a8b7a3b787b3a6b370b3b130)) = box12271_14_gram62_run0 := by decide +kernel

private def box12271_14_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram62_run0.bind (run row12271Orientation.signs 2 0x71baa1b7))).map Grid.toRows)
private def box12271_14_gram62_run32 : Option (Grid 12) := box12271_14_gram62_run32Rows.map Grid.ofRows
private theorem box12271_14_gram62_run32_eq : (box12271_14_gram62_run0.bind (run row12271Orientation.signs 2 0x71baa1b7)) = box12271_14_gram62_run32 := by decide +kernel

private theorem box12271_14_gram62_run : box12271_14_gram61_left.bind (run row12271Orientation.signs 34 0x71baa1b7b1a771a5a1945193a183816391b061b051b0613090b691a4b193a18360529031817065a791a4a9b3a5b3a1837083817075b853b8a8b7a3b787b3a6b370b3b130) = box12271_14_gram62_run32 :=
  run_from_eq row12271Orientation.signs 32 2 0x71baa1b7b1a771a5a1945193a183816391b061b051b0613090b691a4b193a18360529031817065a791a4a9b3a5b3a1837083817075b853b8a8b7a3b787b3a6b370b3b130 box12271_14_gram62_run0_eq (box12271_14_gram62_run32_eq)

def box12271_14_gram62 : Tree 12 := .close 34 0x71baa1b7b1a771a5a1945193a183816391b061b051b0613090b691a4b193a18360529031817065a791a4a9b3a5b3a1837083817075b853b8a8b7a3b787b3a6b370b3b130
private theorem box12271_14_gram62_checked : box12271_14_gram62.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram61_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram62_run (by decide +kernel)

private def box12271_14_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram61_right.bind (run row12271Orientation.signs 20 0x931090b691a4a9b360b3a1839083916381636052613093b863b8a3b793b763b765a7a5b380b350b3))).map Grid.toRows)
private def box12271_14_gram63_run0 : Option (Grid 12) := box12271_14_gram63_run0Rows.map Grid.ofRows
private theorem box12271_14_gram63_run0_eq : (box12271_14_gram61_right.bind (run row12271Orientation.signs 20 0x931090b691a4a9b360b3a1839083916381636052613093b863b8a3b793b763b765a7a5b380b350b3)) = box12271_14_gram63_run0 := by decide +kernel

private theorem box12271_14_gram63_run : box12271_14_gram61_right.bind (run row12271Orientation.signs 20 0x931090b691a4a9b360b3a1839083916381636052613093b863b8a3b793b763b765a7a5b380b350b3) = box12271_14_gram63_run0 :=
  box12271_14_gram63_run0_eq

def box12271_14_gram63 : Tree 12 := .close 20 0x931090b691a4a9b360b3a1839083916381636052613093b863b8a3b793b763b765a7a5b380b350b3
private theorem box12271_14_gram63_checked : box12271_14_gram63.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram61_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram63_run (by decide +kernel)

def box12271_14_gram61 : Tree 12 := .split 3 0x6052512050b8 3 11 (-116461529334236) box12271_14_gram62 box12271_14_gram63
private theorem box12271_14_gram61_checked : box12271_14_gram61.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram57_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram61_run box12271_14_gram61_left_eq box12271_14_gram61_right_eq box12271_14_gram62_checked box12271_14_gram63_checked

def box12271_14_gram57 : Tree 12 := .split 5 0x65a7a5b353b8a3b7a6b3 0 11 (44142205814217) box12271_14_gram58 box12271_14_gram61
private theorem box12271_14_gram57_checked : box12271_14_gram57.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram56_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram57_run box12271_14_gram57_left_eq box12271_14_gram57_right_eq box12271_14_gram58_checked box12271_14_gram61_checked

private def box12271_14_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram56_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3))).map Grid.toRows)
private def box12271_14_gram64_run0 : Option (Grid 12) := box12271_14_gram64_run0Rows.map Grid.ofRows
private theorem box12271_14_gram64_run0_eq : (box12271_14_gram56_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3)) = box12271_14_gram64_run0 := by decide +kernel

private theorem box12271_14_gram64_run : box12271_14_gram56_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3) = box12271_14_gram64_run0 :=
  box12271_14_gram64_run0_eq

def box12271_14_gram64 : Tree 12 := .close 5 0x63b863b7b6a7a68787b3
private theorem box12271_14_gram64_checked : box12271_14_gram64.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram56_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram64_run (by decide +kernel)

def box12271_14_gram56 : Tree 12 := .split 0 0x0 3 11 (-99721014603215) box12271_14_gram57 box12271_14_gram64
private theorem box12271_14_gram56_checked : box12271_14_gram56.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram55_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram56_run box12271_14_gram56_left_eq box12271_14_gram56_right_eq box12271_14_gram57_checked box12271_14_gram64_checked

private def box12271_14_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram55_right.bind (run row12271Orientation.signs 2 0x90b8b120))).map Grid.toRows)
private def box12271_14_gram65_run0 : Option (Grid 12) := box12271_14_gram65_run0Rows.map Grid.ofRows
private theorem box12271_14_gram65_run0_eq : (box12271_14_gram55_right.bind (run row12271Orientation.signs 2 0x90b8b120)) = box12271_14_gram65_run0 := by decide +kernel

private theorem box12271_14_gram65_run : box12271_14_gram55_right.bind (run row12271Orientation.signs 2 0x90b8b120) = box12271_14_gram65_run0 :=
  box12271_14_gram65_run0_eq

private def box12271_14_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram65_run0 0 0 3 11 (-99721014603215) false).map Grid.toRows)
private def box12271_14_gram65_left : Option (Grid 12) := box12271_14_gram65_leftRows.map Grid.ofRows
private theorem box12271_14_gram65_left_eq : splitChild? row12271Orientation.signs box12271_14_gram65_run0 0 0 3 11 (-99721014603215) false = box12271_14_gram65_left := by decide +kernel

private def box12271_14_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram65_run0 0 0 3 11 (-99721014603215) true).map Grid.toRows)
private def box12271_14_gram65_right : Option (Grid 12) := box12271_14_gram65_rightRows.map Grid.ofRows
private theorem box12271_14_gram65_right_eq : splitChild? row12271Orientation.signs box12271_14_gram65_run0 0 0 3 11 (-99721014603215) true = box12271_14_gram65_right := by decide +kernel

private def box12271_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram65_left.bind (run row12271Orientation.signs 6 0xa9b397b853b8a3b787b3a5b3))).map Grid.toRows)
private def box12271_14_gram66_run0 : Option (Grid 12) := box12271_14_gram66_run0Rows.map Grid.ofRows
private theorem box12271_14_gram66_run0_eq : (box12271_14_gram65_left.bind (run row12271Orientation.signs 6 0xa9b397b853b8a3b787b3a5b3)) = box12271_14_gram66_run0 := by decide +kernel

private theorem box12271_14_gram66_run : box12271_14_gram65_left.bind (run row12271Orientation.signs 6 0xa9b397b853b8a3b787b3a5b3) = box12271_14_gram66_run0 :=
  box12271_14_gram66_run0_eq

private def box12271_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram66_run0 0 0 0 11 (91338553222299) false).map Grid.toRows)
private def box12271_14_gram66_left : Option (Grid 12) := box12271_14_gram66_leftRows.map Grid.ofRows
private theorem box12271_14_gram66_left_eq : splitChild? row12271Orientation.signs box12271_14_gram66_run0 0 0 0 11 (91338553222299) false = box12271_14_gram66_left := by decide +kernel

private def box12271_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram66_run0 0 0 0 11 (91338553222299) true).map Grid.toRows)
private def box12271_14_gram66_right : Option (Grid 12) := box12271_14_gram66_rightRows.map Grid.ofRows
private theorem box12271_14_gram66_right_eq : splitChild? row12271Orientation.signs box12271_14_gram66_run0 0 0 0 11 (91338553222299) true = box12271_14_gram66_right := by decide +kernel

private def box12271_14_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram66_left.bind (run row12271Orientation.signs 3 0x512050b8b130))).map Grid.toRows)
private def box12271_14_gram67_run0 : Option (Grid 12) := box12271_14_gram67_run0Rows.map Grid.ofRows
private theorem box12271_14_gram67_run0_eq : (box12271_14_gram66_left.bind (run row12271Orientation.signs 3 0x512050b8b130)) = box12271_14_gram67_run0 := by decide +kernel

private theorem box12271_14_gram67_run : box12271_14_gram66_left.bind (run row12271Orientation.signs 3 0x512050b8b130) = box12271_14_gram67_run0 :=
  box12271_14_gram67_run0_eq

private def box12271_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram67_run0 0 0 3 11 (-116461529334236) false).map Grid.toRows)
private def box12271_14_gram67_left : Option (Grid 12) := box12271_14_gram67_leftRows.map Grid.ofRows
private theorem box12271_14_gram67_left_eq : splitChild? row12271Orientation.signs box12271_14_gram67_run0 0 0 3 11 (-116461529334236) false = box12271_14_gram67_left := by decide +kernel

private def box12271_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12271Orientation.signs box12271_14_gram67_run0 0 0 3 11 (-116461529334236) true).map Grid.toRows)
private def box12271_14_gram67_right : Option (Grid 12) := box12271_14_gram67_rightRows.map Grid.ofRows
private theorem box12271_14_gram67_right_eq : splitChild? row12271Orientation.signs box12271_14_gram67_run0 0 0 3 11 (-116461529334236) true = box12271_14_gram67_right := by decide +kernel

private def box12271_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram67_left.bind (run row12271Orientation.signs 14 0xb91091a4b193a1839031817091a4a9b3a8b387b370b3a15351b0b130))).map Grid.toRows)
private def box12271_14_gram68_run0 : Option (Grid 12) := box12271_14_gram68_run0Rows.map Grid.ofRows
private theorem box12271_14_gram68_run0_eq : (box12271_14_gram67_left.bind (run row12271Orientation.signs 14 0xb91091a4b193a1839031817091a4a9b3a8b387b370b3a15351b0b130)) = box12271_14_gram68_run0 := by decide +kernel

private theorem box12271_14_gram68_run : box12271_14_gram67_left.bind (run row12271Orientation.signs 14 0xb91091a4b193a1839031817091a4a9b3a8b387b370b3a15351b0b130) = box12271_14_gram68_run0 :=
  box12271_14_gram68_run0_eq

def box12271_14_gram68 : Tree 12 := .close 14 0xb91091a4b193a1839031817091a4a9b3a8b387b370b3a15351b0b130
private theorem box12271_14_gram68_checked : box12271_14_gram68.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram67_left = true :=
  Tree.checkToFrom_close_eq box12271_14_gram68_run (by decide +kernel)

private def box12271_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram67_right.bind (run row12271Orientation.signs 29 0x861061b991a4b193819361938673a15351b06130b197519791a4a9b39783a1836052817093b863b853b8a8b7a3b793b765a787b3a6b3a5b370b3))).map Grid.toRows)
private def box12271_14_gram69_run0 : Option (Grid 12) := box12271_14_gram69_run0Rows.map Grid.ofRows
private theorem box12271_14_gram69_run0_eq : (box12271_14_gram67_right.bind (run row12271Orientation.signs 29 0x861061b991a4b193819361938673a15351b06130b197519791a4a9b39783a1836052817093b863b853b8a8b7a3b793b765a787b3a6b3a5b370b3)) = box12271_14_gram69_run0 := by decide +kernel

private theorem box12271_14_gram69_run : box12271_14_gram67_right.bind (run row12271Orientation.signs 29 0x861061b991a4b193819361938673a15351b06130b197519791a4a9b39783a1836052817093b863b853b8a8b7a3b793b765a787b3a6b3a5b370b3) = box12271_14_gram69_run0 :=
  box12271_14_gram69_run0_eq

def box12271_14_gram69 : Tree 12 := .close 29 0x861061b991a4b193819361938673a15351b06130b197519791a4a9b39783a1836052817093b863b853b8a8b7a3b793b765a787b3a6b3a5b370b3
private theorem box12271_14_gram69_checked : box12271_14_gram69.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram67_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram69_run (by decide +kernel)

def box12271_14_gram67 : Tree 12 := .split 3 0x512050b8b130 3 11 (-116461529334236) box12271_14_gram68 box12271_14_gram69
private theorem box12271_14_gram67_checked : box12271_14_gram67.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram67_run box12271_14_gram67_left_eq box12271_14_gram67_right_eq box12271_14_gram68_checked box12271_14_gram69_checked

private def box12271_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram66_right.bind (run row12271Orientation.signs 26 0x21b992b8b29882b5b285b19392b1b29192712130321092b872b832a8a2b582b591a4a183a2b021b08170b210a0b370b3b130b120))).map Grid.toRows)
private def box12271_14_gram70_run0 : Option (Grid 12) := box12271_14_gram70_run0Rows.map Grid.ofRows
private theorem box12271_14_gram70_run0_eq : (box12271_14_gram66_right.bind (run row12271Orientation.signs 26 0x21b992b8b29882b5b285b19392b1b29192712130321092b872b832a8a2b582b591a4a183a2b021b08170b210a0b370b3b130b120)) = box12271_14_gram70_run0 := by decide +kernel

private theorem box12271_14_gram70_run : box12271_14_gram66_right.bind (run row12271Orientation.signs 26 0x21b992b8b29882b5b285b19392b1b29192712130321092b872b832a8a2b582b591a4a183a2b021b08170b210a0b370b3b130b120) = box12271_14_gram70_run0 :=
  box12271_14_gram70_run0_eq

def box12271_14_gram70 : Tree 12 := .close 26 0x21b992b8b29882b5b285b19392b1b29192712130321092b872b832a8a2b582b591a4a183a2b021b08170b210a0b370b3b130b120
private theorem box12271_14_gram70_checked : box12271_14_gram70.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram66_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram70_run (by decide +kernel)

def box12271_14_gram66 : Tree 12 := .split 6 0xa9b397b853b8a3b787b3a5b3 0 11 (91338553222299) box12271_14_gram67 box12271_14_gram70
private theorem box12271_14_gram66_checked : box12271_14_gram66.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram65_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram66_run box12271_14_gram66_left_eq box12271_14_gram66_right_eq box12271_14_gram67_checked box12271_14_gram70_checked

private def box12271_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram65_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3))).map Grid.toRows)
private def box12271_14_gram71_run0 : Option (Grid 12) := box12271_14_gram71_run0Rows.map Grid.ofRows
private theorem box12271_14_gram71_run0_eq : (box12271_14_gram65_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3)) = box12271_14_gram71_run0 := by decide +kernel

private theorem box12271_14_gram71_run : box12271_14_gram65_right.bind (run row12271Orientation.signs 5 0x63b863b7b6a7a68787b3) = box12271_14_gram71_run0 :=
  box12271_14_gram71_run0_eq

def box12271_14_gram71 : Tree 12 := .close 5 0x63b863b7b6a7a68787b3
private theorem box12271_14_gram71_checked : box12271_14_gram71.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram65_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram71_run (by decide +kernel)

def box12271_14_gram65 : Tree 12 := .split 2 0x90b8b120 3 11 (-99721014603215) box12271_14_gram66 box12271_14_gram71
private theorem box12271_14_gram65_checked : box12271_14_gram65.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram55_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram65_run box12271_14_gram65_left_eq box12271_14_gram65_right_eq box12271_14_gram66_checked box12271_14_gram71_checked

def box12271_14_gram55 : Tree 12 := .split 5 0xb38693b863b893b763b7 0 11 (67740379518258) box12271_14_gram56 box12271_14_gram65
private theorem box12271_14_gram55_checked : box12271_14_gram55.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram35_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram55_run box12271_14_gram55_left_eq box12271_14_gram55_right_eq box12271_14_gram56_checked box12271_14_gram65_checked

def box12271_14_gram35 : Tree 12 := .split 0 0x0 3 11 (-133202044065257) box12271_14_gram36 box12271_14_gram55
private theorem box12271_14_gram35_checked : box12271_14_gram35.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram34_left = true :=
  Tree.checkToFrom_split_eq box12271_14_gram35_run box12271_14_gram35_left_eq box12271_14_gram35_right_eq box12271_14_gram36_checked box12271_14_gram55_checked

private def box12271_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12271_14_gram34_right.bind (run row12271Orientation.signs 23 0x97309710931091a4a1839031913093b8a9b7a3b793b7978091708170b31070b997b890b890b7b086867387b0b120))).map Grid.toRows)
private def box12271_14_gram72_run0 : Option (Grid 12) := box12271_14_gram72_run0Rows.map Grid.ofRows
private theorem box12271_14_gram72_run0_eq : (box12271_14_gram34_right.bind (run row12271Orientation.signs 23 0x97309710931091a4a1839031913093b8a9b7a3b793b7978091708170b31070b997b890b890b7b086867387b0b120)) = box12271_14_gram72_run0 := by decide +kernel

private theorem box12271_14_gram72_run : box12271_14_gram34_right.bind (run row12271Orientation.signs 23 0x97309710931091a4a1839031913093b8a9b7a3b793b7978091708170b31070b997b890b890b7b086867387b0b120) = box12271_14_gram72_run0 :=
  box12271_14_gram72_run0_eq

def box12271_14_gram72 : Tree 12 := .close 23 0x97309710931091a4a1839031913093b8a9b7a3b793b7978091708170b31070b997b890b890b7b086867387b0b120
private theorem box12271_14_gram72_checked : box12271_14_gram72.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram34_right = true :=
  Tree.checkToFrom_close_eq box12271_14_gram72_run (by decide +kernel)

def box12271_14_gram34 : Tree 12 := .split 1 0x90b8 0 11 (114936726926341) box12271_14_gram35 box12271_14_gram72
theorem box12271_14_gram34_checked : box12271_14_gram34.checkToFrom row12271Orientation.signs (fun _ => false) box12271_14_gram0_right = true :=
  Tree.checkToFrom_split_eq box12271_14_gram34_run box12271_14_gram34_left_eq box12271_14_gram34_right_eq box12271_14_gram35_checked box12271_14_gram72_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
