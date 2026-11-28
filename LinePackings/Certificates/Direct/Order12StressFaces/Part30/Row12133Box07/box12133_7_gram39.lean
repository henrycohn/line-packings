module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box07.Bounds

/-! # Gram checks for row 12133 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_7_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram29_right.bind (run row12133Orientation.signs 1 0x8031))).map Grid.toRows)
private def box12133_7_gram39_run0 : Option (Grid 12) := box12133_7_gram39_run0Rows.map Grid.ofRows
private theorem box12133_7_gram39_run0_eq : (box12133_7_gram29_right.bind (run row12133Orientation.signs 1 0x8031)) = box12133_7_gram39_run0 := by decide +kernel

private theorem box12133_7_gram39_run : box12133_7_gram29_right.bind (run row12133Orientation.signs 1 0x8031) = box12133_7_gram39_run0 :=
  box12133_7_gram39_run0_eq

private def box12133_7_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram39_run0 0 0 4 8 (59749611115153) false).map Grid.toRows)
private def box12133_7_gram39_left : Option (Grid 12) := box12133_7_gram39_leftRows.map Grid.ofRows
private theorem box12133_7_gram39_left_eq : splitChild? row12133Orientation.signs box12133_7_gram39_run0 0 0 4 8 (59749611115153) false = box12133_7_gram39_left := by decide +kernel

private def box12133_7_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram39_run0 0 0 4 8 (59749611115153) true).map Grid.toRows)
private def box12133_7_gram39_right : Option (Grid 12) := box12133_7_gram39_rightRows.map Grid.ofRows
private theorem box12133_7_gram39_right_eq : splitChild? row12133Orientation.signs box12133_7_gram39_run0 0 0 4 8 (59749611115153) true = box12133_7_gram39_right := by decide +kernel

private def box12133_7_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram39_left.bind (run row12133Orientation.signs 2 0xb4989184))).map Grid.toRows)
private def box12133_7_gram40_run0 : Option (Grid 12) := box12133_7_gram40_run0Rows.map Grid.ofRows
private theorem box12133_7_gram40_run0_eq : (box12133_7_gram39_left.bind (run row12133Orientation.signs 2 0xb4989184)) = box12133_7_gram40_run0 := by decide +kernel

private theorem box12133_7_gram40_run : box12133_7_gram39_left.bind (run row12133Orientation.signs 2 0xb4989184) = box12133_7_gram40_run0 :=
  box12133_7_gram40_run0_eq

private def box12133_7_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram40_run0 0 0 1 10 (90745389818228) false).map Grid.toRows)
private def box12133_7_gram40_left : Option (Grid 12) := box12133_7_gram40_leftRows.map Grid.ofRows
private theorem box12133_7_gram40_left_eq : splitChild? row12133Orientation.signs box12133_7_gram40_run0 0 0 1 10 (90745389818228) false = box12133_7_gram40_left := by decide +kernel

private def box12133_7_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram40_run0 0 0 1 10 (90745389818228) true).map Grid.toRows)
private def box12133_7_gram40_right : Option (Grid 12) := box12133_7_gram40_rightRows.map Grid.ofRows
private theorem box12133_7_gram40_right_eq : splitChild? row12133Orientation.signs box12133_7_gram40_run0 0 0 1 10 (90745389818228) true = box12133_7_gram40_right := by decide +kernel

private theorem box12133_7_gram41_run : box12133_7_gram40_left.bind (run row12133Orientation.signs 0 0x0) = box12133_7_gram40_left :=
  run_from_zero row12133Orientation.signs 0 box12133_7_gram40_left

private def box12133_7_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram40_left 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram41_left : Option (Grid 12) := box12133_7_gram41_leftRows.map Grid.ofRows
private theorem box12133_7_gram41_left_eq : splitChild? row12133Orientation.signs box12133_7_gram40_left 0 0 1 8 (93488898500248) false = box12133_7_gram41_left := by decide +kernel

private def box12133_7_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram40_left 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram41_right : Option (Grid 12) := box12133_7_gram41_rightRows.map Grid.ofRows
private theorem box12133_7_gram41_right_eq : splitChild? row12133Orientation.signs box12133_7_gram40_left 0 0 1 8 (93488898500248) true = box12133_7_gram41_right := by decide +kernel

private def box12133_7_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram41_left.bind (run row12133Orientation.signs 11 0x324042a121303240421042a1b580b084438140818031))).map Grid.toRows)
private def box12133_7_gram42_run0 : Option (Grid 12) := box12133_7_gram42_run0Rows.map Grid.ofRows
private theorem box12133_7_gram42_run0_eq : (box12133_7_gram41_left.bind (run row12133Orientation.signs 11 0x324042a121303240421042a1b580b084438140818031)) = box12133_7_gram42_run0 := by decide +kernel

private theorem box12133_7_gram42_run : box12133_7_gram41_left.bind (run row12133Orientation.signs 11 0x324042a121303240421042a1b580b084438140818031) = box12133_7_gram42_run0 :=
  box12133_7_gram42_run0_eq

private def box12133_7_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram42_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram42_left : Option (Grid 12) := box12133_7_gram42_leftRows.map Grid.ofRows
private theorem box12133_7_gram42_left_eq : splitChild? row12133Orientation.signs box12133_7_gram42_run0 0 0 4 8 (40448106293966) false = box12133_7_gram42_left := by decide +kernel

private def box12133_7_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram42_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram42_right : Option (Grid 12) := box12133_7_gram42_rightRows.map Grid.ofRows
private theorem box12133_7_gram42_right_eq : splitChild? row12133Orientation.signs box12133_7_gram42_run0 0 0 4 8 (40448106293966) true = box12133_7_gram42_right := by decide +kernel

private def box12133_7_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram42_left.bind (run row12133Orientation.signs 16 0xa28521308240324042a5421054b8ba85b580b184b084b498b19891844381a841))).map Grid.toRows)
private def box12133_7_gram43_run0 : Option (Grid 12) := box12133_7_gram43_run0Rows.map Grid.ofRows
private theorem box12133_7_gram43_run0_eq : (box12133_7_gram42_left.bind (run row12133Orientation.signs 16 0xa28521308240324042a5421054b8ba85b580b184b084b498b19891844381a841)) = box12133_7_gram43_run0 := by decide +kernel

private theorem box12133_7_gram43_run : box12133_7_gram42_left.bind (run row12133Orientation.signs 16 0xa28521308240324042a5421054b8ba85b580b184b084b498b19891844381a841) = box12133_7_gram43_run0 :=
  box12133_7_gram43_run0_eq

private def box12133_7_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram43_run0 0 0 1 10 (79145591760653) false).map Grid.toRows)
private def box12133_7_gram43_left : Option (Grid 12) := box12133_7_gram43_leftRows.map Grid.ofRows
private theorem box12133_7_gram43_left_eq : splitChild? row12133Orientation.signs box12133_7_gram43_run0 0 0 1 10 (79145591760653) false = box12133_7_gram43_left := by decide +kernel

private def box12133_7_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram43_run0 0 0 1 10 (79145591760653) true).map Grid.toRows)
private def box12133_7_gram43_right : Option (Grid 12) := box12133_7_gram43_rightRows.map Grid.ofRows
private theorem box12133_7_gram43_right_eq : splitChild? row12133Orientation.signs box12133_7_gram43_run0 0 0 1 10 (79145591760653) true = box12133_7_gram43_right := by decide +kernel

private def box12133_7_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram43_left.bind (run row12133Orientation.signs 15 0xb0626032b2a13240214042b882a5ba85a285b2a142a1ba81a84182404210))).map Grid.toRows)
private def box12133_7_gram44_run0 : Option (Grid 12) := box12133_7_gram44_run0Rows.map Grid.ofRows
private theorem box12133_7_gram44_run0_eq : (box12133_7_gram43_left.bind (run row12133Orientation.signs 15 0xb0626032b2a13240214042b882a5ba85a285b2a142a1ba81a84182404210)) = box12133_7_gram44_run0 := by decide +kernel

private theorem box12133_7_gram44_run : box12133_7_gram43_left.bind (run row12133Orientation.signs 15 0xb0626032b2a13240214042b882a5ba85a285b2a142a1ba81a84182404210) = box12133_7_gram44_run0 :=
  box12133_7_gram44_run0_eq

def box12133_7_gram44 : Tree 12 := .close 15 0xb0626032b2a13240214042b882a5ba85a285b2a142a1ba81a84182404210
private theorem box12133_7_gram44_checked : box12133_7_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram43_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram44_run (by decide +kernel)

private def box12133_7_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram43_right.bind (run row12133Orientation.signs 24 0x32b132402130321042b821b88295b1a2b2a192a142a12130321021ba92b882a5ba85a285a984b2a1ba81a84182404210))).map Grid.toRows)
private def box12133_7_gram45_run0 : Option (Grid 12) := box12133_7_gram45_run0Rows.map Grid.ofRows
private theorem box12133_7_gram45_run0_eq : (box12133_7_gram43_right.bind (run row12133Orientation.signs 24 0x32b132402130321042b821b88295b1a2b2a192a142a12130321021ba92b882a5ba85a285a984b2a1ba81a84182404210)) = box12133_7_gram45_run0 := by decide +kernel

private theorem box12133_7_gram45_run : box12133_7_gram43_right.bind (run row12133Orientation.signs 24 0x32b132402130321042b821b88295b1a2b2a192a142a12130321021ba92b882a5ba85a285a984b2a1ba81a84182404210) = box12133_7_gram45_run0 :=
  box12133_7_gram45_run0_eq

def box12133_7_gram45 : Tree 12 := .close 24 0x32b132402130321042b821b88295b1a2b2a192a142a12130321021ba92b882a5ba85a285a984b2a1ba81a84182404210
private theorem box12133_7_gram45_checked : box12133_7_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram43_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram45_run (by decide +kernel)

def box12133_7_gram43 : Tree 12 := .split 16 0xa28521308240324042a5421054b8ba85b580b184b084b498b19891844381a841 1 10 (79145591760653) box12133_7_gram44 box12133_7_gram45
private theorem box12133_7_gram43_checked : box12133_7_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram42_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram43_run box12133_7_gram43_left_eq box12133_7_gram43_right_eq box12133_7_gram44_checked box12133_7_gram45_checked

private def box12133_7_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram42_right.bind (run row12133Orientation.signs 25 0x312021a992b882a5a28532b4b384b243a2b1b2a1ba81a941824032404210b498b198ba85a285918443814081a84182402130))).map Grid.toRows)
private def box12133_7_gram46_run0 : Option (Grid 12) := box12133_7_gram46_run0Rows.map Grid.ofRows
private theorem box12133_7_gram46_run0_eq : (box12133_7_gram42_right.bind (run row12133Orientation.signs 25 0x312021a992b882a5a28532b4b384b243a2b1b2a1ba81a941824032404210b498b198ba85a285918443814081a84182402130)) = box12133_7_gram46_run0 := by decide +kernel

private theorem box12133_7_gram46_run : box12133_7_gram42_right.bind (run row12133Orientation.signs 25 0x312021a992b882a5a28532b4b384b243a2b1b2a1ba81a941824032404210b498b198ba85a285918443814081a84182402130) = box12133_7_gram46_run0 :=
  box12133_7_gram46_run0_eq

def box12133_7_gram46 : Tree 12 := .close 25 0x312021a992b882a5a28532b4b384b243a2b1b2a1ba81a941824032404210b498b198ba85a285918443814081a84182402130
private theorem box12133_7_gram46_checked : box12133_7_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram42_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram46_run (by decide +kernel)

def box12133_7_gram42 : Tree 12 := .split 11 0x324042a121303240421042a1b580b084438140818031 4 8 (40448106293966) box12133_7_gram43 box12133_7_gram46
private theorem box12133_7_gram42_checked : box12133_7_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram41_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram42_run box12133_7_gram42_left_eq box12133_7_gram42_right_eq box12133_7_gram43_checked box12133_7_gram46_checked

private def box12133_7_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram41_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031))).map Grid.toRows)
private def box12133_7_gram47_run0 : Option (Grid 12) := box12133_7_gram47_run0Rows.map Grid.ofRows
private theorem box12133_7_gram47_run0_eq : (box12133_7_gram41_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031)) = box12133_7_gram47_run0 := by decide +kernel

private theorem box12133_7_gram47_run : box12133_7_gram41_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031) = box12133_7_gram47_run0 :=
  box12133_7_gram47_run0_eq

private def box12133_7_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram47_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram47_left : Option (Grid 12) := box12133_7_gram47_leftRows.map Grid.ofRows
private theorem box12133_7_gram47_left_eq : splitChild? row12133Orientation.signs box12133_7_gram47_run0 0 0 4 8 (40448106293966) false = box12133_7_gram47_left := by decide +kernel

private def box12133_7_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram47_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram47_right : Option (Grid 12) := box12133_7_gram47_rightRows.map Grid.ofRows
private theorem box12133_7_gram47_right_eq : splitChild? row12133Orientation.signs box12133_7_gram47_run0 0 0 4 8 (40448106293966) true = box12133_7_gram47_right := by decide +kernel

private def box12133_7_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram47_left.bind (run row12133Orientation.signs 9 0x54b8b580b0849031b4989384b18491844381))).map Grid.toRows)
private def box12133_7_gram48_run0 : Option (Grid 12) := box12133_7_gram48_run0Rows.map Grid.ofRows
private theorem box12133_7_gram48_run0_eq : (box12133_7_gram47_left.bind (run row12133Orientation.signs 9 0x54b8b580b0849031b4989384b18491844381)) = box12133_7_gram48_run0 := by decide +kernel

private theorem box12133_7_gram48_run : box12133_7_gram47_left.bind (run row12133Orientation.signs 9 0x54b8b580b0849031b4989384b18491844381) = box12133_7_gram48_run0 :=
  box12133_7_gram48_run0_eq

private def box12133_7_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram48_run0 0 0 1 10 (79145591760653) false).map Grid.toRows)
private def box12133_7_gram48_left : Option (Grid 12) := box12133_7_gram48_leftRows.map Grid.ofRows
private theorem box12133_7_gram48_left_eq : splitChild? row12133Orientation.signs box12133_7_gram48_run0 0 0 1 10 (79145591760653) false = box12133_7_gram48_left := by decide +kernel

private def box12133_7_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram48_run0 0 0 1 10 (79145591760653) true).map Grid.toRows)
private def box12133_7_gram48_right : Option (Grid 12) := box12133_7_gram48_rightRows.map Grid.ofRows
private theorem box12133_7_gram48_right_eq : splitChild? row12133Orientation.signs box12133_7_gram48_run0 0 0 1 10 (79145591760653) true = box12133_7_gram48_right := by decide +kernel

private def box12133_7_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram48_left.bind (run row12133Orientation.signs 32 0x8295a285b1a292a18295a28592a12130829592a132404210a285829592a12130a28532404210829592a142a1213092b8a285b2a1824032404210a28542a182402130324082a5ba8542a1ba81a941a8414210))).map Grid.toRows)
private def box12133_7_gram49_run0 : Option (Grid 12) := box12133_7_gram49_run0Rows.map Grid.ofRows
private theorem box12133_7_gram49_run0_eq : (box12133_7_gram48_left.bind (run row12133Orientation.signs 32 0x8295a285b1a292a18295a28592a12130829592a132404210a285829592a12130a28532404210829592a142a1213092b8a285b2a1824032404210a28542a182402130324082a5ba8542a1ba81a941a8414210)) = box12133_7_gram49_run0 := by decide +kernel

private def box12133_7_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram49_run0.bind (run row12133Orientation.signs 9 0x8295a285b1a292a18295a28592a121308295))).map Grid.toRows)
private def box12133_7_gram49_run32 : Option (Grid 12) := box12133_7_gram49_run32Rows.map Grid.ofRows
private theorem box12133_7_gram49_run32_eq : (box12133_7_gram49_run0.bind (run row12133Orientation.signs 9 0x8295a285b1a292a18295a28592a121308295)) = box12133_7_gram49_run32 := by decide +kernel

private theorem box12133_7_gram49_run : box12133_7_gram48_left.bind (run row12133Orientation.signs 41 0x8295a285b1a292a18295a28592a12130829592a132404210a285829592a12130a28532404210829592a142a1213092b8a285b2a1824032404210a28542a182402130324082a5ba8542a1ba81a941a8414210) = box12133_7_gram49_run32 :=
  run_from_eq row12133Orientation.signs 32 9 0x8295a285b1a292a18295a28592a12130829592a132404210a285829592a12130a28532404210829592a142a1213092b8a285b2a1824032404210a28542a182402130324082a5ba8542a1ba81a941a8414210 box12133_7_gram49_run0_eq (box12133_7_gram49_run32_eq)

private def box12133_7_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram49_run32 0 0 1 8 (104814345689621) false).map Grid.toRows)
private def box12133_7_gram49_left : Option (Grid 12) := box12133_7_gram49_leftRows.map Grid.ofRows
private theorem box12133_7_gram49_left_eq : splitChild? row12133Orientation.signs box12133_7_gram49_run32 0 0 1 8 (104814345689621) false = box12133_7_gram49_left := by decide +kernel

private def box12133_7_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram49_run32 0 0 1 8 (104814345689621) true).map Grid.toRows)
private def box12133_7_gram49_right : Option (Grid 12) := box12133_7_gram49_rightRows.map Grid.ofRows
private theorem box12133_7_gram49_right_eq : splitChild? row12133Orientation.signs box12133_7_gram49_run32 0 0 1 8 (104814345689621) true = box12133_7_gram49_right := by decide +kernel

private def box12133_7_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram49_left.bind (run row12133Orientation.signs 12 0xa2b1ba212130321021bab198ba85a285b1a2b2a1ba81a841))).map Grid.toRows)
private def box12133_7_gram50_run0 : Option (Grid 12) := box12133_7_gram50_run0Rows.map Grid.ofRows
private theorem box12133_7_gram50_run0_eq : (box12133_7_gram49_left.bind (run row12133Orientation.signs 12 0xa2b1ba212130321021bab198ba85a285b1a2b2a1ba81a841)) = box12133_7_gram50_run0 := by decide +kernel

private theorem box12133_7_gram50_run : box12133_7_gram49_left.bind (run row12133Orientation.signs 12 0xa2b1ba212130321021bab198ba85a285b1a2b2a1ba81a841) = box12133_7_gram50_run0 :=
  box12133_7_gram50_run0_eq

def box12133_7_gram50 : Tree 12 := .close 12 0xa2b1ba212130321021bab198ba85a285b1a2b2a1ba81a841
private theorem box12133_7_gram50_checked : box12133_7_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram49_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram50_run (by decide +kernel)

private def box12133_7_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram49_right.bind (run row12133Orientation.signs 12 0x32b12130321021bab398b198ba85a285b1a2ba819381a841))).map Grid.toRows)
private def box12133_7_gram51_run0 : Option (Grid 12) := box12133_7_gram51_run0Rows.map Grid.ofRows
private theorem box12133_7_gram51_run0_eq : (box12133_7_gram49_right.bind (run row12133Orientation.signs 12 0x32b12130321021bab398b198ba85a285b1a2ba819381a841)) = box12133_7_gram51_run0 := by decide +kernel

private theorem box12133_7_gram51_run : box12133_7_gram49_right.bind (run row12133Orientation.signs 12 0x32b12130321021bab398b198ba85a285b1a2ba819381a841) = box12133_7_gram51_run0 :=
  box12133_7_gram51_run0_eq

def box12133_7_gram51 : Tree 12 := .close 12 0x32b12130321021bab398b198ba85a285b1a2ba819381a841
private theorem box12133_7_gram51_checked : box12133_7_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram49_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram51_run (by decide +kernel)

def box12133_7_gram49 : Tree 12 := .split 41 0x8295a285b1a292a18295a28592a12130829592a132404210a285829592a12130a28532404210829592a142a1213092b8a285b2a1824032404210a28542a182402130324082a5ba8542a1ba81a941a8414210 1 8 (104814345689621) box12133_7_gram50 box12133_7_gram51
private theorem box12133_7_gram49_checked : box12133_7_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram48_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram49_run box12133_7_gram49_left_eq box12133_7_gram49_right_eq box12133_7_gram50_checked box12133_7_gram51_checked

private def box12133_7_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram48_right.bind (run row12133Orientation.signs 18 0x3240421042a121303240421042a121303240421042a12130324042a151a4a941a0414210))).map Grid.toRows)
private def box12133_7_gram52_run0 : Option (Grid 12) := box12133_7_gram52_run0Rows.map Grid.ofRows
private theorem box12133_7_gram52_run0_eq : (box12133_7_gram48_right.bind (run row12133Orientation.signs 18 0x3240421042a121303240421042a121303240421042a12130324042a151a4a941a0414210)) = box12133_7_gram52_run0 := by decide +kernel

private theorem box12133_7_gram52_run : box12133_7_gram48_right.bind (run row12133Orientation.signs 18 0x3240421042a121303240421042a121303240421042a12130324042a151a4a941a0414210) = box12133_7_gram52_run0 :=
  box12133_7_gram52_run0_eq

private def box12133_7_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram52_run0 0 0 1 8 (104814345689621) false).map Grid.toRows)
private def box12133_7_gram52_left : Option (Grid 12) := box12133_7_gram52_leftRows.map Grid.ofRows
private theorem box12133_7_gram52_left_eq : splitChild? row12133Orientation.signs box12133_7_gram52_run0 0 0 1 8 (104814345689621) false = box12133_7_gram52_left := by decide +kernel

private def box12133_7_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram52_run0 0 0 1 8 (104814345689621) true).map Grid.toRows)
private def box12133_7_gram52_right : Option (Grid 12) := box12133_7_gram52_rightRows.map Grid.ofRows
private theorem box12133_7_gram52_right_eq : splitChild? row12133Orientation.signs box12133_7_gram52_run0 0 0 1 8 (104814345689621) true = box12133_7_gram52_right := by decide +kernel

private def box12133_7_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram52_left.bind (run row12133Orientation.signs 18 0xba212130321021baba85a285ba81b580a8408240b198b09882a5a08190814081a8418031))).map Grid.toRows)
private def box12133_7_gram53_run0 : Option (Grid 12) := box12133_7_gram53_run0Rows.map Grid.ofRows
private theorem box12133_7_gram53_run0_eq : (box12133_7_gram52_left.bind (run row12133Orientation.signs 18 0xba212130321021baba85a285ba81b580a8408240b198b09882a5a08190814081a8418031)) = box12133_7_gram53_run0 := by decide +kernel

private theorem box12133_7_gram53_run : box12133_7_gram52_left.bind (run row12133Orientation.signs 18 0xba212130321021baba85a285ba81b580a8408240b198b09882a5a08190814081a8418031) = box12133_7_gram53_run0 :=
  box12133_7_gram53_run0_eq

def box12133_7_gram53 : Tree 12 := .close 18 0xba212130321021baba85a285ba81b580a8408240b198b09882a5a08190814081a8418031
private theorem box12133_7_gram53_checked : box12133_7_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram52_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram53_run (by decide +kernel)

private def box12133_7_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram52_right.bind (run row12133Orientation.signs 32 0xb321b2a02130b120321021bab398ba85a2858243b052b5a1b2a1ba819381a251a041a8403240421051a950a951b8b198b0985098ba8593849184908442a14381a08190814081a84180312130))).map Grid.toRows)
private def box12133_7_gram54_run0 : Option (Grid 12) := box12133_7_gram54_run0Rows.map Grid.ofRows
private theorem box12133_7_gram54_run0_eq : (box12133_7_gram52_right.bind (run row12133Orientation.signs 32 0xb321b2a02130b120321021bab398ba85a2858243b052b5a1b2a1ba819381a251a041a8403240421051a950a951b8b198b0985098ba8593849184908442a14381a08190814081a84180312130)) = box12133_7_gram54_run0 := by decide +kernel

private def box12133_7_gram54_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram54_run0.bind (run row12133Orientation.signs 6 0xb321b2a02130b120321021ba))).map Grid.toRows)
private def box12133_7_gram54_run32 : Option (Grid 12) := box12133_7_gram54_run32Rows.map Grid.ofRows
private theorem box12133_7_gram54_run32_eq : (box12133_7_gram54_run0.bind (run row12133Orientation.signs 6 0xb321b2a02130b120321021ba)) = box12133_7_gram54_run32 := by decide +kernel

private theorem box12133_7_gram54_run : box12133_7_gram52_right.bind (run row12133Orientation.signs 38 0xb321b2a02130b120321021bab398ba85a2858243b052b5a1b2a1ba819381a251a041a8403240421051a950a951b8b198b0985098ba8593849184908442a14381a08190814081a84180312130) = box12133_7_gram54_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb321b2a02130b120321021bab398ba85a2858243b052b5a1b2a1ba819381a251a041a8403240421051a950a951b8b198b0985098ba8593849184908442a14381a08190814081a84180312130 box12133_7_gram54_run0_eq (box12133_7_gram54_run32_eq)

def box12133_7_gram54 : Tree 12 := .close 38 0xb321b2a02130b120321021bab398ba85a2858243b052b5a1b2a1ba819381a251a041a8403240421051a950a951b8b198b0985098ba8593849184908442a14381a08190814081a84180312130
private theorem box12133_7_gram54_checked : box12133_7_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram52_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram54_run (by decide +kernel)

def box12133_7_gram52 : Tree 12 := .split 18 0x3240421042a121303240421042a121303240421042a12130324042a151a4a941a0414210 1 8 (104814345689621) box12133_7_gram53 box12133_7_gram54
private theorem box12133_7_gram52_checked : box12133_7_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram48_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram52_run box12133_7_gram52_left_eq box12133_7_gram52_right_eq box12133_7_gram53_checked box12133_7_gram54_checked

def box12133_7_gram48 : Tree 12 := .split 9 0x54b8b580b0849031b4989384b18491844381 1 10 (79145591760653) box12133_7_gram49 box12133_7_gram52
private theorem box12133_7_gram48_checked : box12133_7_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram47_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram48_run box12133_7_gram48_left_eq box12133_7_gram48_right_eq box12133_7_gram49_checked box12133_7_gram52_checked

private def box12133_7_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram47_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85a285b243ba71b731b580824042a5b384b084ba41421054b8b498b1989184ba8143814081a841))).map Grid.toRows)
private def box12133_7_gram55_run0 : Option (Grid 12) := box12133_7_gram55_run0Rows.map Grid.ofRows
private theorem box12133_7_gram55_run0_eq : (box12133_7_gram47_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85a285b243ba71b731b580824042a5b384b084ba41421054b8b498b1989184ba8143814081a841)) = box12133_7_gram55_run0 := by decide +kernel

private theorem box12133_7_gram55_run : box12133_7_gram47_right.bind (run row12133Orientation.signs 24 0xb3212130321021baba85a285b243ba71b731b580824042a5b384b084ba41421054b8b498b1989184ba8143814081a841) = box12133_7_gram55_run0 :=
  box12133_7_gram55_run0_eq

def box12133_7_gram55 : Tree 12 := .close 24 0xb3212130321021baba85a285b243ba71b731b580824042a5b384b084ba41421054b8b498b1989184ba8143814081a841
private theorem box12133_7_gram55_checked : box12133_7_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram47_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram55_run (by decide +kernel)

def box12133_7_gram47 : Tree 12 := .split 5 0xb580b198b08440818031 4 8 (40448106293966) box12133_7_gram48 box12133_7_gram55
private theorem box12133_7_gram47_checked : box12133_7_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram41_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram47_run box12133_7_gram47_left_eq box12133_7_gram47_right_eq box12133_7_gram48_checked box12133_7_gram55_checked

def box12133_7_gram41 : Tree 12 := .split 0 0x0 1 8 (93488898500248) box12133_7_gram42 box12133_7_gram47
private theorem box12133_7_gram41_checked : box12133_7_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram40_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram41_run box12133_7_gram41_left_eq box12133_7_gram41_right_eq box12133_7_gram42_checked box12133_7_gram47_checked

private def box12133_7_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram40_right.bind (run row12133Orientation.signs 1 0xa941))).map Grid.toRows)
private def box12133_7_gram56_run0 : Option (Grid 12) := box12133_7_gram56_run0Rows.map Grid.ofRows
private theorem box12133_7_gram56_run0_eq : (box12133_7_gram40_right.bind (run row12133Orientation.signs 1 0xa941)) = box12133_7_gram56_run0 := by decide +kernel

private theorem box12133_7_gram56_run : box12133_7_gram40_right.bind (run row12133Orientation.signs 1 0xa941) = box12133_7_gram56_run0 :=
  box12133_7_gram56_run0_eq

private def box12133_7_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram56_run0 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram56_left : Option (Grid 12) := box12133_7_gram56_leftRows.map Grid.ofRows
private theorem box12133_7_gram56_left_eq : splitChild? row12133Orientation.signs box12133_7_gram56_run0 0 0 1 8 (93488898500248) false = box12133_7_gram56_left := by decide +kernel

private def box12133_7_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram56_run0 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram56_right : Option (Grid 12) := box12133_7_gram56_rightRows.map Grid.ofRows
private theorem box12133_7_gram56_right_eq : splitChild? row12133Orientation.signs box12133_7_gram56_run0 0 0 1 8 (93488898500248) true = box12133_7_gram56_right := by decide +kernel

private def box12133_7_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram56_left.bind (run row12133Orientation.signs 7 0x42a0a04190414210b19840818031))).map Grid.toRows)
private def box12133_7_gram57_run0 : Option (Grid 12) := box12133_7_gram57_run0Rows.map Grid.ofRows
private theorem box12133_7_gram57_run0_eq : (box12133_7_gram56_left.bind (run row12133Orientation.signs 7 0x42a0a04190414210b19840818031)) = box12133_7_gram57_run0 := by decide +kernel

private theorem box12133_7_gram57_run : box12133_7_gram56_left.bind (run row12133Orientation.signs 7 0x42a0a04190414210b19840818031) = box12133_7_gram57_run0 :=
  box12133_7_gram57_run0_eq

private def box12133_7_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram57_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram57_left : Option (Grid 12) := box12133_7_gram57_leftRows.map Grid.ofRows
private theorem box12133_7_gram57_left_eq : splitChild? row12133Orientation.signs box12133_7_gram57_run0 0 0 4 8 (40448106293966) false = box12133_7_gram57_left := by decide +kernel

private def box12133_7_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram57_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram57_right : Option (Grid 12) := box12133_7_gram57_rightRows.map Grid.ofRows
private theorem box12133_7_gram57_right_eq : splitChild? row12133Orientation.signs box12133_7_gram57_run0 0 0 4 8 (40448106293966) true = box12133_7_gram57_right := by decide +kernel

private def box12133_7_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram57_left.bind (run row12133Orientation.signs 32 0xb13232b1b231b3212130321021b8b1a2b2a12130321021baa285824042a142a02130a2858240324042102130324042a554b8ba85ba81b580b184b084b498b19882a591844381a841a840))).map Grid.toRows)
private def box12133_7_gram58_run0 : Option (Grid 12) := box12133_7_gram58_run0Rows.map Grid.ofRows
private theorem box12133_7_gram58_run0_eq : (box12133_7_gram57_left.bind (run row12133Orientation.signs 32 0xb13232b1b231b3212130321021b8b1a2b2a12130321021baa285824042a142a02130a2858240324042102130324042a554b8ba85ba81b580b184b084b498b19882a591844381a841a840)) = box12133_7_gram58_run0 := by decide +kernel

private def box12133_7_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram58_run0.bind (run row12133Orientation.signs 5 0xb13232b1b231b3212130))).map Grid.toRows)
private def box12133_7_gram58_run32 : Option (Grid 12) := box12133_7_gram58_run32Rows.map Grid.ofRows
private theorem box12133_7_gram58_run32_eq : (box12133_7_gram58_run0.bind (run row12133Orientation.signs 5 0xb13232b1b231b3212130)) = box12133_7_gram58_run32 := by decide +kernel

private theorem box12133_7_gram58_run : box12133_7_gram57_left.bind (run row12133Orientation.signs 37 0xb13232b1b231b3212130321021b8b1a2b2a12130321021baa285824042a142a02130a2858240324042102130324042a554b8ba85ba81b580b184b084b498b19882a591844381a841a840) = box12133_7_gram58_run32 :=
  run_from_eq row12133Orientation.signs 32 5 0xb13232b1b231b3212130321021b8b1a2b2a12130321021baa285824042a142a02130a2858240324042102130324042a554b8ba85ba81b580b184b084b498b19882a591844381a841a840 box12133_7_gram58_run0_eq (box12133_7_gram58_run32_eq)

def box12133_7_gram58 : Tree 12 := .close 37 0xb13232b1b231b3212130321021b8b1a2b2a12130321021baa285824042a142a02130a2858240324042102130324042a554b8ba85ba81b580b184b084b498b19882a591844381a841a840
private theorem box12133_7_gram58_checked : box12133_7_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram57_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram58_run (by decide +kernel)

private def box12133_7_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram57_right.bind (run row12133Orientation.signs 27 0xb06260a9a6b7b0849084b2439081a041b73142a0ba40a94032404210b498b398b19893849184b0849084ba814381a0814081a841a840))).map Grid.toRows)
private def box12133_7_gram59_run0 : Option (Grid 12) := box12133_7_gram59_run0Rows.map Grid.ofRows
private theorem box12133_7_gram59_run0_eq : (box12133_7_gram57_right.bind (run row12133Orientation.signs 27 0xb06260a9a6b7b0849084b2439081a041b73142a0ba40a94032404210b498b398b19893849184b0849084ba814381a0814081a841a840)) = box12133_7_gram59_run0 := by decide +kernel

private theorem box12133_7_gram59_run : box12133_7_gram57_right.bind (run row12133Orientation.signs 27 0xb06260a9a6b7b0849084b2439081a041b73142a0ba40a94032404210b498b398b19893849184b0849084ba814381a0814081a841a840) = box12133_7_gram59_run0 :=
  box12133_7_gram59_run0_eq

def box12133_7_gram59 : Tree 12 := .close 27 0xb06260a9a6b7b0849084b2439081a041b73142a0ba40a94032404210b498b398b19893849184b0849084ba814381a0814081a841a840
private theorem box12133_7_gram59_checked : box12133_7_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram57_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram59_run (by decide +kernel)

def box12133_7_gram57 : Tree 12 := .split 7 0x42a0a04190414210b19840818031 4 8 (40448106293966) box12133_7_gram58 box12133_7_gram59
private theorem box12133_7_gram57_checked : box12133_7_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram56_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram57_run box12133_7_gram57_left_eq box12133_7_gram57_right_eq box12133_7_gram58_checked box12133_7_gram59_checked

private def box12133_7_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram56_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031))).map Grid.toRows)
private def box12133_7_gram60_run0 : Option (Grid 12) := box12133_7_gram60_run0Rows.map Grid.ofRows
private theorem box12133_7_gram60_run0_eq : (box12133_7_gram56_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031)) = box12133_7_gram60_run0 := by decide +kernel

private theorem box12133_7_gram60_run : box12133_7_gram56_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031) = box12133_7_gram60_run0 :=
  box12133_7_gram60_run0_eq

private def box12133_7_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram60_run0 0 0 4 8 (40448106293966) false).map Grid.toRows)
private def box12133_7_gram60_left : Option (Grid 12) := box12133_7_gram60_leftRows.map Grid.ofRows
private theorem box12133_7_gram60_left_eq : splitChild? row12133Orientation.signs box12133_7_gram60_run0 0 0 4 8 (40448106293966) false = box12133_7_gram60_left := by decide +kernel

private def box12133_7_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram60_run0 0 0 4 8 (40448106293966) true).map Grid.toRows)
private def box12133_7_gram60_right : Option (Grid 12) := box12133_7_gram60_rightRows.map Grid.ofRows
private theorem box12133_7_gram60_right_eq : splitChild? row12133Orientation.signs box12133_7_gram60_run0 0 0 4 8 (40448106293966) true = box12133_7_gram60_right := by decide +kernel

private def box12133_7_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram60_left.bind (run row12133Orientation.signs 12 0x42a554b8b580b08490819031b49893849184908480434381))).map Grid.toRows)
private def box12133_7_gram61_run0 : Option (Grid 12) := box12133_7_gram61_run0Rows.map Grid.ofRows
private theorem box12133_7_gram61_run0_eq : (box12133_7_gram60_left.bind (run row12133Orientation.signs 12 0x42a554b8b580b08490819031b49893849184908480434381)) = box12133_7_gram61_run0 := by decide +kernel

private theorem box12133_7_gram61_run : box12133_7_gram60_left.bind (run row12133Orientation.signs 12 0x42a554b8b580b08490819031b49893849184908480434381) = box12133_7_gram61_run0 :=
  box12133_7_gram61_run0_eq

private def box12133_7_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram61_run0 0 0 1 10 (102345187875803) false).map Grid.toRows)
private def box12133_7_gram61_left : Option (Grid 12) := box12133_7_gram61_leftRows.map Grid.ofRows
private theorem box12133_7_gram61_left_eq : splitChild? row12133Orientation.signs box12133_7_gram61_run0 0 0 1 10 (102345187875803) false = box12133_7_gram61_left := by decide +kernel

private def box12133_7_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram61_run0 0 0 1 10 (102345187875803) true).map Grid.toRows)
private def box12133_7_gram61_right : Option (Grid 12) := box12133_7_gram61_rightRows.map Grid.ofRows
private theorem box12133_7_gram61_right_eq : splitChild? row12133Orientation.signs box12133_7_gram61_run0 0 0 1 10 (102345187875803) true = box12133_7_gram61_right := by decide +kernel

private def box12133_7_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram61_left.bind (run row12133Orientation.signs 18 0x824032404210213042a53240421054b8b580213050a982a5a081a941a841a04132404210))).map Grid.toRows)
private def box12133_7_gram62_run0 : Option (Grid 12) := box12133_7_gram62_run0Rows.map Grid.ofRows
private theorem box12133_7_gram62_run0_eq : (box12133_7_gram61_left.bind (run row12133Orientation.signs 18 0x824032404210213042a53240421054b8b580213050a982a5a081a941a841a04132404210)) = box12133_7_gram62_run0 := by decide +kernel

private theorem box12133_7_gram62_run : box12133_7_gram61_left.bind (run row12133Orientation.signs 18 0x824032404210213042a53240421054b8b580213050a982a5a081a941a841a04132404210) = box12133_7_gram62_run0 :=
  box12133_7_gram62_run0_eq

private def box12133_7_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram62_run0 0 0 1 8 (104814345689621) false).map Grid.toRows)
private def box12133_7_gram62_left : Option (Grid 12) := box12133_7_gram62_leftRows.map Grid.ofRows
private theorem box12133_7_gram62_left_eq : splitChild? row12133Orientation.signs box12133_7_gram62_run0 0 0 1 8 (104814345689621) false = box12133_7_gram62_left := by decide +kernel

private def box12133_7_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram62_run0 0 0 1 8 (104814345689621) true).map Grid.toRows)
private def box12133_7_gram62_right : Option (Grid 12) := box12133_7_gram62_rightRows.map Grid.ofRows
private theorem box12133_7_gram62_right_eq : splitChild? row12133Orientation.signs box12133_7_gram62_run0 0 0 1 8 (104814345689621) true = box12133_7_gram62_right := by decide +kernel

private def box12133_7_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram62_left.bind (run row12133Orientation.signs 24 0xa08550b2b052b2a1ba81b580a8402130321021ba50a9b198b0985098ba85a2859084ba81a08190814081a84180312130))).map Grid.toRows)
private def box12133_7_gram63_run0 : Option (Grid 12) := box12133_7_gram63_run0Rows.map Grid.ofRows
private theorem box12133_7_gram63_run0_eq : (box12133_7_gram62_left.bind (run row12133Orientation.signs 24 0xa08550b2b052b2a1ba81b580a8402130321021ba50a9b198b0985098ba85a2859084ba81a08190814081a84180312130)) = box12133_7_gram63_run0 := by decide +kernel

private theorem box12133_7_gram63_run : box12133_7_gram62_left.bind (run row12133Orientation.signs 24 0xa08550b2b052b2a1ba81b580a8402130321021ba50a9b198b0985098ba85a2859084ba81a08190814081a84180312130) = box12133_7_gram63_run0 :=
  box12133_7_gram63_run0_eq

def box12133_7_gram63 : Tree 12 := .close 24 0xa08550b2b052b2a1ba81b580a8402130321021ba50a9b198b0985098ba85a2859084ba81a08190814081a84180312130
private theorem box12133_7_gram63_checked : box12133_7_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram62_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram63_run (by decide +kernel)

private def box12133_7_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram62_right.bind (run row12133Orientation.signs 17 0xb052b2a1b5802130321021ba50a9b198b0985098ba85a285ba81a0819081a8418031))).map Grid.toRows)
private def box12133_7_gram64_run0 : Option (Grid 12) := box12133_7_gram64_run0Rows.map Grid.ofRows
private theorem box12133_7_gram64_run0_eq : (box12133_7_gram62_right.bind (run row12133Orientation.signs 17 0xb052b2a1b5802130321021ba50a9b198b0985098ba85a285ba81a0819081a8418031)) = box12133_7_gram64_run0 := by decide +kernel

private theorem box12133_7_gram64_run : box12133_7_gram62_right.bind (run row12133Orientation.signs 17 0xb052b2a1b5802130321021ba50a9b198b0985098ba85a285ba81a0819081a8418031) = box12133_7_gram64_run0 :=
  box12133_7_gram64_run0_eq

def box12133_7_gram64 : Tree 12 := .close 17 0xb052b2a1b5802130321021ba50a9b198b0985098ba85a285ba81a0819081a8418031
private theorem box12133_7_gram64_checked : box12133_7_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram62_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram64_run (by decide +kernel)

def box12133_7_gram62 : Tree 12 := .split 18 0x824032404210213042a53240421054b8b580213050a982a5a081a941a841a04132404210 1 8 (104814345689621) box12133_7_gram63 box12133_7_gram64
private theorem box12133_7_gram62_checked : box12133_7_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram61_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram62_run box12133_7_gram62_left_eq box12133_7_gram62_right_eq box12133_7_gram63_checked box12133_7_gram64_checked

private def box12133_7_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram61_right.bind (run row12133Orientation.signs 32 0xb43232b1b2a142a142a02130321021ba42a5ba85a285a8408240213054b842a5b5803240421050a954b8b398b098ba8193819081a941b58050a9b19882a591a4a081a941a841a041))).map Grid.toRows)
private def box12133_7_gram65_run0 : Option (Grid 12) := box12133_7_gram65_run0Rows.map Grid.ofRows
private theorem box12133_7_gram65_run0_eq : (box12133_7_gram61_right.bind (run row12133Orientation.signs 32 0xb43232b1b2a142a142a02130321021ba42a5ba85a285a8408240213054b842a5b5803240421050a954b8b398b098ba8193819081a941b58050a9b19882a591a4a081a941a841a041)) = box12133_7_gram65_run0 := by decide +kernel

private def box12133_7_gram65_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram65_run0.bind (run row12133Orientation.signs 4 0xb43232b1b2a142a1))).map Grid.toRows)
private def box12133_7_gram65_run32 : Option (Grid 12) := box12133_7_gram65_run32Rows.map Grid.ofRows
private theorem box12133_7_gram65_run32_eq : (box12133_7_gram65_run0.bind (run row12133Orientation.signs 4 0xb43232b1b2a142a1)) = box12133_7_gram65_run32 := by decide +kernel

private theorem box12133_7_gram65_run : box12133_7_gram61_right.bind (run row12133Orientation.signs 36 0xb43232b1b2a142a142a02130321021ba42a5ba85a285a8408240213054b842a5b5803240421050a954b8b398b098ba8193819081a941b58050a9b19882a591a4a081a941a841a041) = box12133_7_gram65_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0xb43232b1b2a142a142a02130321021ba42a5ba85a285a8408240213054b842a5b5803240421050a954b8b398b098ba8193819081a941b58050a9b19882a591a4a081a941a841a041 box12133_7_gram65_run0_eq (box12133_7_gram65_run32_eq)

def box12133_7_gram65 : Tree 12 := .close 36 0xb43232b1b2a142a142a02130321021ba42a5ba85a285a8408240213054b842a5b5803240421050a954b8b398b098ba8193819081a941b58050a9b19882a591a4a081a941a841a041
private theorem box12133_7_gram65_checked : box12133_7_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram61_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram65_run (by decide +kernel)

def box12133_7_gram61 : Tree 12 := .split 12 0x42a554b8b580b08490819031b49893849184908480434381 1 10 (102345187875803) box12133_7_gram62 box12133_7_gram65
private theorem box12133_7_gram61_checked : box12133_7_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram60_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram61_run box12133_7_gram61_left_eq box12133_7_gram61_right_eq box12133_7_gram62_checked box12133_7_gram65_checked

private def box12133_7_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram60_right.bind (run row12133Orientation.signs 16 0x312021baba85a285ba41b580824042a5b184b084421054b8b498ba814081a841))).map Grid.toRows)
private def box12133_7_gram66_run0 : Option (Grid 12) := box12133_7_gram66_run0Rows.map Grid.ofRows
private theorem box12133_7_gram66_run0_eq : (box12133_7_gram60_right.bind (run row12133Orientation.signs 16 0x312021baba85a285ba41b580824042a5b184b084421054b8b498ba814081a841)) = box12133_7_gram66_run0 := by decide +kernel

private theorem box12133_7_gram66_run : box12133_7_gram60_right.bind (run row12133Orientation.signs 16 0x312021baba85a285ba41b580824042a5b184b084421054b8b498ba814081a841) = box12133_7_gram66_run0 :=
  box12133_7_gram66_run0_eq

def box12133_7_gram66 : Tree 12 := .close 16 0x312021baba85a285ba41b580824042a5b184b084421054b8b498ba814081a841
private theorem box12133_7_gram66_checked : box12133_7_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram60_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram66_run (by decide +kernel)

def box12133_7_gram60 : Tree 12 := .split 5 0xb580b198b08440818031 4 8 (40448106293966) box12133_7_gram61 box12133_7_gram66
private theorem box12133_7_gram60_checked : box12133_7_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram56_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram60_run box12133_7_gram60_left_eq box12133_7_gram60_right_eq box12133_7_gram61_checked box12133_7_gram66_checked

def box12133_7_gram56 : Tree 12 := .split 1 0xa941 1 8 (93488898500248) box12133_7_gram57 box12133_7_gram60
private theorem box12133_7_gram56_checked : box12133_7_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram40_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram56_run box12133_7_gram56_left_eq box12133_7_gram56_right_eq box12133_7_gram57_checked box12133_7_gram60_checked

def box12133_7_gram40 : Tree 12 := .split 2 0xb4989184 1 10 (90745389818228) box12133_7_gram41 box12133_7_gram56
private theorem box12133_7_gram40_checked : box12133_7_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram39_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram40_run box12133_7_gram40_left_eq box12133_7_gram40_right_eq box12133_7_gram41_checked box12133_7_gram56_checked

private def box12133_7_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram39_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081))).map Grid.toRows)
private def box12133_7_gram67_run0 : Option (Grid 12) := box12133_7_gram67_run0Rows.map Grid.ofRows
private theorem box12133_7_gram67_run0_eq : (box12133_7_gram39_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081)) = box12133_7_gram67_run0 := by decide +kernel

private theorem box12133_7_gram67_run : box12133_7_gram39_right.bind (run row12133Orientation.signs 6 0xb580b0849041b49891844081) = box12133_7_gram67_run0 :=
  box12133_7_gram67_run0_eq

private def box12133_7_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram67_run0 0 0 1 10 (90745389818228) false).map Grid.toRows)
private def box12133_7_gram67_left : Option (Grid 12) := box12133_7_gram67_leftRows.map Grid.ofRows
private theorem box12133_7_gram67_left_eq : splitChild? row12133Orientation.signs box12133_7_gram67_run0 0 0 1 10 (90745389818228) false = box12133_7_gram67_left := by decide +kernel

private def box12133_7_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram67_run0 0 0 1 10 (90745389818228) true).map Grid.toRows)
private def box12133_7_gram67_right : Option (Grid 12) := box12133_7_gram67_rightRows.map Grid.ofRows
private theorem box12133_7_gram67_right_eq : splitChild? row12133Orientation.signs box12133_7_gram67_run0 0 0 1 10 (90745389818228) true = box12133_7_gram67_right := by decide +kernel

private def box12133_7_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram67_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_7_gram68_run0 : Option (Grid 12) := box12133_7_gram68_run0Rows.map Grid.ofRows
private theorem box12133_7_gram68_run0_eq : (box12133_7_gram67_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_7_gram68_run0 := by decide +kernel

private theorem box12133_7_gram68_run : box12133_7_gram67_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_7_gram68_run0 :=
  box12133_7_gram68_run0_eq

private def box12133_7_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram68_run0 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram68_left : Option (Grid 12) := box12133_7_gram68_leftRows.map Grid.ofRows
private theorem box12133_7_gram68_left_eq : splitChild? row12133Orientation.signs box12133_7_gram68_run0 0 0 1 8 (93488898500248) false = box12133_7_gram68_left := by decide +kernel

private def box12133_7_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram68_run0 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram68_right : Option (Grid 12) := box12133_7_gram68_rightRows.map Grid.ofRows
private theorem box12133_7_gram68_right_eq : splitChild? row12133Orientation.signs box12133_7_gram68_run0 0 0 1 8 (93488898500248) true = box12133_7_gram68_right := by decide +kernel

private def box12133_7_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram68_left.bind (run row12133Orientation.signs 22 0xa072a2b172b1b2a1ba71b731213071b3b173b7a1ba40324043104210b198ba85ba849184b084a0814081a841))).map Grid.toRows)
private def box12133_7_gram69_run0 : Option (Grid 12) := box12133_7_gram69_run0Rows.map Grid.ofRows
private theorem box12133_7_gram69_run0_eq : (box12133_7_gram68_left.bind (run row12133Orientation.signs 22 0xa072a2b172b1b2a1ba71b731213071b3b173b7a1ba40324043104210b198ba85ba849184b084a0814081a841)) = box12133_7_gram69_run0 := by decide +kernel

private theorem box12133_7_gram69_run : box12133_7_gram68_left.bind (run row12133Orientation.signs 22 0xa072a2b172b1b2a1ba71b731213071b3b173b7a1ba40324043104210b198ba85ba849184b084a0814081a841) = box12133_7_gram69_run0 :=
  box12133_7_gram69_run0_eq

def box12133_7_gram69 : Tree 12 := .close 22 0xa072a2b172b1b2a1ba71b731213071b3b173b7a1ba40324043104210b198ba85ba849184b084a0814081a841
private theorem box12133_7_gram69_checked : box12133_7_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram68_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram69_run (by decide +kernel)

private def box12133_7_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram68_right.bind (run row12133Orientation.signs 32 0xa152a2b1ba71a25121b0ba40b24042a5ba8551a4b062b271213054b8b59860b3b243b731b580958032404210b1985198ba849184b084908443814081a8418031))).map Grid.toRows)
private def box12133_7_gram70_run0 : Option (Grid 12) := box12133_7_gram70_run0Rows.map Grid.ofRows
private theorem box12133_7_gram70_run0_eq : (box12133_7_gram68_right.bind (run row12133Orientation.signs 32 0xa152a2b1ba71a25121b0ba40b24042a5ba8551a4b062b271213054b8b59860b3b243b731b580958032404210b1985198ba849184b084908443814081a8418031)) = box12133_7_gram70_run0 := by decide +kernel

private theorem box12133_7_gram70_run : box12133_7_gram68_right.bind (run row12133Orientation.signs 32 0xa152a2b1ba71a25121b0ba40b24042a5ba8551a4b062b271213054b8b59860b3b243b731b580958032404210b1985198ba849184b084908443814081a8418031) = box12133_7_gram70_run0 :=
  box12133_7_gram70_run0_eq

def box12133_7_gram70 : Tree 12 := .close 32 0xa152a2b1ba71a25121b0ba40b24042a5ba8551a4b062b271213054b8b59860b3b243b731b580958032404210b1985198ba849184b084908443814081a8418031
private theorem box12133_7_gram70_checked : box12133_7_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram68_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram70_run (by decide +kernel)

def box12133_7_gram68 : Tree 12 := .split 2 0x42a1a041 1 8 (93488898500248) box12133_7_gram69 box12133_7_gram70
private theorem box12133_7_gram68_checked : box12133_7_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram67_left = true :=
  Tree.checkToFrom_split_eq box12133_7_gram68_run box12133_7_gram68_left_eq box12133_7_gram68_right_eq box12133_7_gram69_checked box12133_7_gram70_checked

private def box12133_7_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram67_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_7_gram71_run0 : Option (Grid 12) := box12133_7_gram71_run0Rows.map Grid.ofRows
private theorem box12133_7_gram71_run0_eq : (box12133_7_gram67_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_7_gram71_run0 := by decide +kernel

private theorem box12133_7_gram71_run : box12133_7_gram67_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_7_gram71_run0 :=
  box12133_7_gram71_run0_eq

private def box12133_7_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram71_run0 0 0 1 8 (93488898500248) false).map Grid.toRows)
private def box12133_7_gram71_left : Option (Grid 12) := box12133_7_gram71_leftRows.map Grid.ofRows
private theorem box12133_7_gram71_left_eq : splitChild? row12133Orientation.signs box12133_7_gram71_run0 0 0 1 8 (93488898500248) false = box12133_7_gram71_left := by decide +kernel

private def box12133_7_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_7_gram71_run0 0 0 1 8 (93488898500248) true).map Grid.toRows)
private def box12133_7_gram71_right : Option (Grid 12) := box12133_7_gram71_rightRows.map Grid.ofRows
private theorem box12133_7_gram71_right_eq : splitChild? row12133Orientation.signs box12133_7_gram71_run0 0 0 1 8 (93488898500248) true = box12133_7_gram71_right := by decide +kernel

private def box12133_7_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram71_left.bind (run row12133Orientation.signs 32 0xa2b1ba71a251b72121b021a0ba40b24072b642a5a0b451a471b3b243b0524250324054b8b5985198ba85b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031))).map Grid.toRows)
private def box12133_7_gram72_run0 : Option (Grid 12) := box12133_7_gram72_run0Rows.map Grid.ofRows
private theorem box12133_7_gram72_run0_eq : (box12133_7_gram71_left.bind (run row12133Orientation.signs 32 0xa2b1ba71a251b72121b021a0ba40b24072b642a5a0b451a471b3b243b0524250324054b8b5985198ba85b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031)) = box12133_7_gram72_run0 := by decide +kernel

private def box12133_7_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram72_run0.bind (run row12133Orientation.signs 7 0xa2b1ba71a251b72121b021a0ba40))).map Grid.toRows)
private def box12133_7_gram72_run32 : Option (Grid 12) := box12133_7_gram72_run32Rows.map Grid.ofRows
private theorem box12133_7_gram72_run32_eq : (box12133_7_gram72_run0.bind (run row12133Orientation.signs 7 0xa2b1ba71a251b72121b021a0ba40)) = box12133_7_gram72_run32 := by decide +kernel

private theorem box12133_7_gram72_run : box12133_7_gram71_left.bind (run row12133Orientation.signs 39 0xa2b1ba71a251b72121b021a0ba40b24072b642a5a0b451a471b3b243b0524250324054b8b5985198ba85b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031) = box12133_7_gram72_run32 :=
  run_from_eq row12133Orientation.signs 32 7 0xa2b1ba71a251b72121b021a0ba40b24072b642a5a0b451a471b3b243b0524250324054b8b5985198ba85b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031 box12133_7_gram72_run0_eq (box12133_7_gram72_run32_eq)

def box12133_7_gram72 : Tree 12 := .close 39 0xa2b1ba71a251b72121b021a0ba40b24072b642a5a0b451a471b3b243b0524250324054b8b5985198ba85b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031
private theorem box12133_7_gram72_checked : box12133_7_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram71_left = true :=
  Tree.checkToFrom_close_eq box12133_7_gram72_run (by decide +kernel)

private def box12133_7_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram71_right.bind (run row12133Orientation.signs 32 0xb052b04242a1a25142515021a2b021b02150ba40b24042a5ba85a0b4b1a451a4b243b0524250a84054b8b5985198ba85a085b58095805480a84042105098ba84b084908443814081a8418031))).map Grid.toRows)
private def box12133_7_gram73_run0 : Option (Grid 12) := box12133_7_gram73_run0Rows.map Grid.ofRows
private theorem box12133_7_gram73_run0_eq : (box12133_7_gram71_right.bind (run row12133Orientation.signs 32 0xb052b04242a1a25142515021a2b021b02150ba40b24042a5ba85a0b4b1a451a4b243b0524250a84054b8b5985198ba85a085b58095805480a84042105098ba84b084908443814081a8418031)) = box12133_7_gram73_run0 := by decide +kernel

private def box12133_7_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_7_gram73_run0.bind (run row12133Orientation.signs 6 0xb052b04242a1a25142515021))).map Grid.toRows)
private def box12133_7_gram73_run32 : Option (Grid 12) := box12133_7_gram73_run32Rows.map Grid.ofRows
private theorem box12133_7_gram73_run32_eq : (box12133_7_gram73_run0.bind (run row12133Orientation.signs 6 0xb052b04242a1a25142515021)) = box12133_7_gram73_run32 := by decide +kernel

private theorem box12133_7_gram73_run : box12133_7_gram71_right.bind (run row12133Orientation.signs 38 0xb052b04242a1a25142515021a2b021b02150ba40b24042a5ba85a0b4b1a451a4b243b0524250a84054b8b5985198ba85a085b58095805480a84042105098ba84b084908443814081a8418031) = box12133_7_gram73_run32 :=
  run_from_eq row12133Orientation.signs 32 6 0xb052b04242a1a25142515021a2b021b02150ba40b24042a5ba85a0b4b1a451a4b243b0524250a84054b8b5985198ba85a085b58095805480a84042105098ba84b084908443814081a8418031 box12133_7_gram73_run0_eq (box12133_7_gram73_run32_eq)

def box12133_7_gram73 : Tree 12 := .close 38 0xb052b04242a1a25142515021a2b021b02150ba40b24042a5ba85a0b4b1a451a4b243b0524250a84054b8b5985198ba85a085b58095805480a84042105098ba84b084908443814081a8418031
private theorem box12133_7_gram73_checked : box12133_7_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram71_right = true :=
  Tree.checkToFrom_close_eq box12133_7_gram73_run (by decide +kernel)

def box12133_7_gram71 : Tree 12 := .split 1 0xa041 1 8 (93488898500248) box12133_7_gram72 box12133_7_gram73
private theorem box12133_7_gram71_checked : box12133_7_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram67_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram71_run box12133_7_gram71_left_eq box12133_7_gram71_right_eq box12133_7_gram72_checked box12133_7_gram73_checked

def box12133_7_gram67 : Tree 12 := .split 6 0xb580b0849041b49891844081 1 10 (90745389818228) box12133_7_gram68 box12133_7_gram71
private theorem box12133_7_gram67_checked : box12133_7_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram39_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram67_run box12133_7_gram67_left_eq box12133_7_gram67_right_eq box12133_7_gram68_checked box12133_7_gram71_checked

def box12133_7_gram39 : Tree 12 := .split 1 0x8031 4 8 (59749611115153) box12133_7_gram40 box12133_7_gram67
theorem box12133_7_gram39_checked : box12133_7_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_7_gram29_right = true :=
  Tree.checkToFrom_split_eq box12133_7_gram39_run box12133_7_gram39_left_eq box12133_7_gram39_right_eq box12133_7_gram40_checked box12133_7_gram67_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
