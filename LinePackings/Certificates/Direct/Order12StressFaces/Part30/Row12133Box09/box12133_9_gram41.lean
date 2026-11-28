module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box09.Bounds

/-! # Gram checks for row 12133 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_9_gram41_run : box12133_9_gram29_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram29_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram29_right

private def box12133_9_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram29_right 0 0 4 8 (61625195447456) false).map Grid.toRows)
private def box12133_9_gram41_left : Option (Grid 12) := box12133_9_gram41_leftRows.map Grid.ofRows
private theorem box12133_9_gram41_left_eq : splitChild? row12133Orientation.signs box12133_9_gram29_right 0 0 4 8 (61625195447456) false = box12133_9_gram41_left := by decide +kernel

private def box12133_9_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram29_right 0 0 4 8 (61625195447456) true).map Grid.toRows)
private def box12133_9_gram41_right : Option (Grid 12) := box12133_9_gram41_rightRows.map Grid.ofRows
private theorem box12133_9_gram41_right_eq : splitChild? row12133Orientation.signs box12133_9_gram29_right 0 0 4 8 (61625195447456) true = box12133_9_gram41_right := by decide +kernel

private def box12133_9_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram41_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_9_gram42_run0 : Option (Grid 12) := box12133_9_gram42_run0Rows.map Grid.ofRows
private theorem box12133_9_gram42_run0_eq : (box12133_9_gram41_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_9_gram42_run0 := by decide +kernel

private theorem box12133_9_gram42_run : box12133_9_gram41_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_9_gram42_run0 :=
  box12133_9_gram42_run0_eq

private def box12133_9_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram42_run0 0 0 1 10 (92379220116636) false).map Grid.toRows)
private def box12133_9_gram42_left : Option (Grid 12) := box12133_9_gram42_leftRows.map Grid.ofRows
private theorem box12133_9_gram42_left_eq : splitChild? row12133Orientation.signs box12133_9_gram42_run0 0 0 1 10 (92379220116636) false = box12133_9_gram42_left := by decide +kernel

private def box12133_9_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram42_run0 0 0 1 10 (92379220116636) true).map Grid.toRows)
private def box12133_9_gram42_right : Option (Grid 12) := box12133_9_gram42_rightRows.map Grid.ofRows
private theorem box12133_9_gram42_right_eq : splitChild? row12133Orientation.signs box12133_9_gram42_run0 0 0 1 10 (92379220116636) true = box12133_9_gram42_right := by decide +kernel

private theorem box12133_9_gram43_run : box12133_9_gram42_left.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram42_left :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram42_left

private def box12133_9_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram42_left 0 0 1 8 (95040150798000) false).map Grid.toRows)
private def box12133_9_gram43_left : Option (Grid 12) := box12133_9_gram43_leftRows.map Grid.ofRows
private theorem box12133_9_gram43_left_eq : splitChild? row12133Orientation.signs box12133_9_gram42_left 0 0 1 8 (95040150798000) false = box12133_9_gram43_left := by decide +kernel

private def box12133_9_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram42_left 0 0 1 8 (95040150798000) true).map Grid.toRows)
private def box12133_9_gram43_right : Option (Grid 12) := box12133_9_gram43_rightRows.map Grid.ofRows
private theorem box12133_9_gram43_right_eq : splitChild? row12133Orientation.signs box12133_9_gram42_left 0 0 1 8 (95040150798000) true = box12133_9_gram43_right := by decide +kernel

private def box12133_9_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031))).map Grid.toRows)
private def box12133_9_gram44_run0 : Option (Grid 12) := box12133_9_gram44_run0Rows.map Grid.ofRows
private theorem box12133_9_gram44_run0_eq : (box12133_9_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031)) = box12133_9_gram44_run0 := by decide +kernel

private theorem box12133_9_gram44_run : box12133_9_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031) = box12133_9_gram44_run0 :=
  box12133_9_gram44_run0_eq

private def box12133_9_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram44_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram44_left : Option (Grid 12) := box12133_9_gram44_leftRows.map Grid.ofRows
private theorem box12133_9_gram44_left_eq : splitChild? row12133Orientation.signs box12133_9_gram44_run0 0 0 4 8 (42471301154685) false = box12133_9_gram44_left := by decide +kernel

private def box12133_9_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram44_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram44_right : Option (Grid 12) := box12133_9_gram44_rightRows.map Grid.ofRows
private theorem box12133_9_gram44_right_eq : splitChild? row12133Orientation.signs box12133_9_gram44_run0 0 0 4 8 (42471301154685) true = box12133_9_gram44_right := by decide +kernel

private def box12133_9_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram44_left.bind (run row12133Orientation.signs 15 0x32404210213042a53240421054b8b5802130b184b084b498b19891844381))).map Grid.toRows)
private def box12133_9_gram45_run0 : Option (Grid 12) := box12133_9_gram45_run0Rows.map Grid.ofRows
private theorem box12133_9_gram45_run0_eq : (box12133_9_gram44_left.bind (run row12133Orientation.signs 15 0x32404210213042a53240421054b8b5802130b184b084b498b19891844381)) = box12133_9_gram45_run0 := by decide +kernel

private theorem box12133_9_gram45_run : box12133_9_gram44_left.bind (run row12133Orientation.signs 15 0x32404210213042a53240421054b8b5802130b184b084b498b19891844381) = box12133_9_gram45_run0 :=
  box12133_9_gram45_run0_eq

private def box12133_9_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram45_run0 0 0 1 10 (80868917907515) false).map Grid.toRows)
private def box12133_9_gram45_left : Option (Grid 12) := box12133_9_gram45_leftRows.map Grid.ofRows
private theorem box12133_9_gram45_left_eq : splitChild? row12133Orientation.signs box12133_9_gram45_run0 0 0 1 10 (80868917907515) false = box12133_9_gram45_left := by decide +kernel

private def box12133_9_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram45_run0 0 0 1 10 (80868917907515) true).map Grid.toRows)
private def box12133_9_gram45_right : Option (Grid 12) := box12133_9_gram45_rightRows.map Grid.ofRows
private theorem box12133_9_gram45_right_eq : splitChild? row12133Orientation.signs box12133_9_gram45_run0 0 0 1 10 (80868917907515) true = box12133_9_gram45_right := by decide +kernel

private def box12133_9_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram45_left.bind (run row12133Orientation.signs 24 0xa2b1ba71ba41b731b32132402130b420321042b821b8b1a2b2a142a12130321021baa285824082a5ba8542a1ba81a841))).map Grid.toRows)
private def box12133_9_gram46_run0 : Option (Grid 12) := box12133_9_gram46_run0Rows.map Grid.ofRows
private theorem box12133_9_gram46_run0_eq : (box12133_9_gram45_left.bind (run row12133Orientation.signs 24 0xa2b1ba71ba41b731b32132402130b420321042b821b8b1a2b2a142a12130321021baa285824082a5ba8542a1ba81a841)) = box12133_9_gram46_run0 := by decide +kernel

private theorem box12133_9_gram46_run : box12133_9_gram45_left.bind (run row12133Orientation.signs 24 0xa2b1ba71ba41b731b32132402130b420321042b821b8b1a2b2a142a12130321021baa285824082a5ba8542a1ba81a841) = box12133_9_gram46_run0 :=
  box12133_9_gram46_run0_eq

def box12133_9_gram46 : Tree 12 := .close 24 0xa2b1ba71ba41b731b32132402130b420321042b821b8b1a2b2a142a12130321021baa285824082a5ba8542a1ba81a841
private theorem box12133_9_gram46_checked : box12133_9_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram45_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram46_run (by decide +kernel)

private def box12133_9_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram45_right.bind (run row12133Orientation.signs 27 0xb0626032324042b8b2a142a18240213021baa28542a182403240a28542a142a08240421082a5ba85a28542a1ba81a841a04182402130))).map Grid.toRows)
private def box12133_9_gram47_run0 : Option (Grid 12) := box12133_9_gram47_run0Rows.map Grid.ofRows
private theorem box12133_9_gram47_run0_eq : (box12133_9_gram45_right.bind (run row12133Orientation.signs 27 0xb0626032324042b8b2a142a18240213021baa28542a182403240a28542a142a08240421082a5ba85a28542a1ba81a841a04182402130)) = box12133_9_gram47_run0 := by decide +kernel

private theorem box12133_9_gram47_run : box12133_9_gram45_right.bind (run row12133Orientation.signs 27 0xb0626032324042b8b2a142a18240213021baa28542a182403240a28542a142a08240421082a5ba85a28542a1ba81a841a04182402130) = box12133_9_gram47_run0 :=
  box12133_9_gram47_run0_eq

def box12133_9_gram47 : Tree 12 := .close 27 0xb0626032324042b8b2a142a18240213021baa28542a182403240a28542a142a08240421082a5ba85a28542a1ba81a841a04182402130
private theorem box12133_9_gram47_checked : box12133_9_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram45_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram47_run (by decide +kernel)

def box12133_9_gram45 : Tree 12 := .split 15 0x32404210213042a53240421054b8b5802130b184b084b498b19891844381 1 10 (80868917907515) box12133_9_gram46 box12133_9_gram47
private theorem box12133_9_gram45_checked : box12133_9_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram44_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram45_run box12133_9_gram45_left_eq box12133_9_gram45_right_eq box12133_9_gram46_checked box12133_9_gram47_checked

private def box12133_9_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram44_right.bind (run row12133Orientation.signs 19 0x432042b882a542a5a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130))).map Grid.toRows)
private def box12133_9_gram48_run0 : Option (Grid 12) := box12133_9_gram48_run0Rows.map Grid.ofRows
private theorem box12133_9_gram48_run0_eq : (box12133_9_gram44_right.bind (run row12133Orientation.signs 19 0x432042b882a542a5a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130)) = box12133_9_gram48_run0 := by decide +kernel

private theorem box12133_9_gram48_run : box12133_9_gram44_right.bind (run row12133Orientation.signs 19 0x432042b882a542a5a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130) = box12133_9_gram48_run0 :=
  box12133_9_gram48_run0_eq

def box12133_9_gram48 : Tree 12 := .close 19 0x432042b882a542a5a2b1b2a1ba818240421054b8b498b198ba85a28591844081a84182402130
private theorem box12133_9_gram48_checked : box12133_9_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram44_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram48_run (by decide +kernel)

def box12133_9_gram44 : Tree 12 := .split 9 0x3240421042a0a041b580b084438140818031 4 8 (42471301154685) box12133_9_gram45 box12133_9_gram48
private theorem box12133_9_gram44_checked : box12133_9_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram43_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram44_run box12133_9_gram44_left_eq box12133_9_gram44_right_eq box12133_9_gram45_checked box12133_9_gram48_checked

private def box12133_9_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_9_gram49_run0 : Option (Grid 12) := box12133_9_gram49_run0Rows.map Grid.ofRows
private theorem box12133_9_gram49_run0_eq : (box12133_9_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_9_gram49_run0 := by decide +kernel

private theorem box12133_9_gram49_run : box12133_9_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_9_gram49_run0 :=
  box12133_9_gram49_run0_eq

private def box12133_9_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram49_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram49_left : Option (Grid 12) := box12133_9_gram49_leftRows.map Grid.ofRows
private theorem box12133_9_gram49_left_eq : splitChild? row12133Orientation.signs box12133_9_gram49_run0 0 0 4 8 (42471301154685) false = box12133_9_gram49_left := by decide +kernel

private def box12133_9_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram49_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram49_right : Option (Grid 12) := box12133_9_gram49_rightRows.map Grid.ofRows
private theorem box12133_9_gram49_right_eq : splitChild? row12133Orientation.signs box12133_9_gram49_run0 0 0 4 8 (42471301154685) true = box12133_9_gram49_right := by decide +kernel

private def box12133_9_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram49_left.bind (run row12133Orientation.signs 8 0xb580b0849031b498b198938491844381))).map Grid.toRows)
private def box12133_9_gram50_run0 : Option (Grid 12) := box12133_9_gram50_run0Rows.map Grid.ofRows
private theorem box12133_9_gram50_run0_eq : (box12133_9_gram49_left.bind (run row12133Orientation.signs 8 0xb580b0849031b498b198938491844381)) = box12133_9_gram50_run0 := by decide +kernel

private theorem box12133_9_gram50_run : box12133_9_gram49_left.bind (run row12133Orientation.signs 8 0xb580b0849031b498b198938491844381) = box12133_9_gram50_run0 :=
  box12133_9_gram50_run0_eq

private def box12133_9_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram50_run0 0 0 1 10 (80868917907515) false).map Grid.toRows)
private def box12133_9_gram50_left : Option (Grid 12) := box12133_9_gram50_leftRows.map Grid.ofRows
private theorem box12133_9_gram50_left_eq : splitChild? row12133Orientation.signs box12133_9_gram50_run0 0 0 1 10 (80868917907515) false = box12133_9_gram50_left := by decide +kernel

private def box12133_9_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram50_run0 0 0 1 10 (80868917907515) true).map Grid.toRows)
private def box12133_9_gram50_right : Option (Grid 12) := box12133_9_gram50_rightRows.map Grid.ofRows
private theorem box12133_9_gram50_right_eq : splitChild? row12133Orientation.signs box12133_9_gram50_run0 0 0 1 10 (80868917907515) true = box12133_9_gram50_right := by decide +kernel

private def box12133_9_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram50_left.bind (run row12133Orientation.signs 12 0x82403240421042a121303240421042a121303240421042a1))).map Grid.toRows)
private def box12133_9_gram51_run0 : Option (Grid 12) := box12133_9_gram51_run0Rows.map Grid.ofRows
private theorem box12133_9_gram51_run0_eq : (box12133_9_gram50_left.bind (run row12133Orientation.signs 12 0x82403240421042a121303240421042a121303240421042a1)) = box12133_9_gram51_run0 := by decide +kernel

private theorem box12133_9_gram51_run : box12133_9_gram50_left.bind (run row12133Orientation.signs 12 0x82403240421042a121303240421042a121303240421042a1) = box12133_9_gram51_run0 :=
  box12133_9_gram51_run0_eq

private def box12133_9_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram51_run0 0 0 1 8 (106284359938984) false).map Grid.toRows)
private def box12133_9_gram51_left : Option (Grid 12) := box12133_9_gram51_leftRows.map Grid.ofRows
private theorem box12133_9_gram51_left_eq : splitChild? row12133Orientation.signs box12133_9_gram51_run0 0 0 1 8 (106284359938984) false = box12133_9_gram51_left := by decide +kernel

private def box12133_9_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram51_run0 0 0 1 8 (106284359938984) true).map Grid.toRows)
private def box12133_9_gram51_right : Option (Grid 12) := box12133_9_gram51_rightRows.map Grid.ofRows
private theorem box12133_9_gram51_right_eq : splitChild? row12133Orientation.signs box12133_9_gram51_run0 0 0 1 8 (106284359938984) true = box12133_9_gram51_right := by decide +kernel

private def box12133_9_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram51_left.bind (run row12133Orientation.signs 19 0x312032b421a442b3b43242a121304210321021bab398b198ba85a2859384ba8143814081a841))).map Grid.toRows)
private def box12133_9_gram52_run0 : Option (Grid 12) := box12133_9_gram52_run0Rows.map Grid.ofRows
private theorem box12133_9_gram52_run0_eq : (box12133_9_gram51_left.bind (run row12133Orientation.signs 19 0x312032b421a442b3b43242a121304210321021bab398b198ba85a2859384ba8143814081a841)) = box12133_9_gram52_run0 := by decide +kernel

private theorem box12133_9_gram52_run : box12133_9_gram51_left.bind (run row12133Orientation.signs 19 0x312032b421a442b3b43242a121304210321021bab398b198ba85a2859384ba8143814081a841) = box12133_9_gram52_run0 :=
  box12133_9_gram52_run0_eq

def box12133_9_gram52 : Tree 12 := .close 19 0x312032b421a442b3b43242a121304210321021bab398b198ba85a2859384ba8143814081a841
private theorem box12133_9_gram52_checked : box12133_9_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram51_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram52_run (by decide +kernel)

private def box12133_9_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram51_right.bind (run row12133Orientation.signs 24 0xb062603232b1b2a1ba812130321021bab398b198b098ba85a2859384918490848243ba819381438190814081a8418031))).map Grid.toRows)
private def box12133_9_gram53_run0 : Option (Grid 12) := box12133_9_gram53_run0Rows.map Grid.ofRows
private theorem box12133_9_gram53_run0_eq : (box12133_9_gram51_right.bind (run row12133Orientation.signs 24 0xb062603232b1b2a1ba812130321021bab398b198b098ba85a2859384918490848243ba819381438190814081a8418031)) = box12133_9_gram53_run0 := by decide +kernel

private theorem box12133_9_gram53_run : box12133_9_gram51_right.bind (run row12133Orientation.signs 24 0xb062603232b1b2a1ba812130321021bab398b198b098ba85a2859384918490848243ba819381438190814081a8418031) = box12133_9_gram53_run0 :=
  box12133_9_gram53_run0_eq

def box12133_9_gram53 : Tree 12 := .close 24 0xb062603232b1b2a1ba812130321021bab398b198b098ba85a2859384918490848243ba819381438190814081a8418031
private theorem box12133_9_gram53_checked : box12133_9_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram51_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram53_run (by decide +kernel)

def box12133_9_gram51 : Tree 12 := .split 12 0x82403240421042a121303240421042a121303240421042a1 1 8 (106284359938984) box12133_9_gram52 box12133_9_gram53
private theorem box12133_9_gram51_checked : box12133_9_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram50_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram51_run box12133_9_gram51_left_eq box12133_9_gram51_right_eq box12133_9_gram52_checked box12133_9_gram53_checked

private def box12133_9_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram50_right.bind (run row12133Orientation.signs 5 0x3240421042a1a941a041))).map Grid.toRows)
private def box12133_9_gram54_run0 : Option (Grid 12) := box12133_9_gram54_run0Rows.map Grid.ofRows
private theorem box12133_9_gram54_run0_eq : (box12133_9_gram50_right.bind (run row12133Orientation.signs 5 0x3240421042a1a941a041)) = box12133_9_gram54_run0 := by decide +kernel

private theorem box12133_9_gram54_run : box12133_9_gram50_right.bind (run row12133Orientation.signs 5 0x3240421042a1a941a041) = box12133_9_gram54_run0 :=
  box12133_9_gram54_run0_eq

private def box12133_9_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram54_run0 0 0 1 8 (106284359938984) false).map Grid.toRows)
private def box12133_9_gram54_left : Option (Grid 12) := box12133_9_gram54_leftRows.map Grid.ofRows
private theorem box12133_9_gram54_left_eq : splitChild? row12133Orientation.signs box12133_9_gram54_run0 0 0 1 8 (106284359938984) false = box12133_9_gram54_left := by decide +kernel

private def box12133_9_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram54_run0 0 0 1 8 (106284359938984) true).map Grid.toRows)
private def box12133_9_gram54_right : Option (Grid 12) := box12133_9_gram54_rightRows.map Grid.ofRows
private theorem box12133_9_gram54_right_eq : splitChild? row12133Orientation.signs box12133_9_gram54_run0 0 0 1 8 (106284359938984) true = box12133_9_gram54_right := by decide +kernel

private def box12133_9_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram54_left.bind (run row12133Orientation.signs 22 0xba212130321021baba85a285ba81b580a8408240421050a9b198b098908442a1a08190814081a84180312130))).map Grid.toRows)
private def box12133_9_gram55_run0 : Option (Grid 12) := box12133_9_gram55_run0Rows.map Grid.ofRows
private theorem box12133_9_gram55_run0_eq : (box12133_9_gram54_left.bind (run row12133Orientation.signs 22 0xba212130321021baba85a285ba81b580a8408240421050a9b198b098908442a1a08190814081a84180312130)) = box12133_9_gram55_run0 := by decide +kernel

private theorem box12133_9_gram55_run : box12133_9_gram54_left.bind (run row12133Orientation.signs 22 0xba212130321021baba85a285ba81b580a8408240421050a9b198b098908442a1a08190814081a84180312130) = box12133_9_gram55_run0 :=
  box12133_9_gram55_run0_eq

def box12133_9_gram55 : Tree 12 := .close 22 0xba212130321021baba85a285ba81b580a8408240421050a9b198b098908442a1a08190814081a84180312130
private theorem box12133_9_gram55_checked : box12133_9_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram54_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram55_run (by decide +kernel)

private def box12133_9_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram54_right.bind (run row12133Orientation.signs 29 0xb13232b1b2a12130321021bab398ba85a2858243ba819381b580a8403240421050a9b198b0989184908442a14381a08190814081a84180312130))).map Grid.toRows)
private def box12133_9_gram56_run0 : Option (Grid 12) := box12133_9_gram56_run0Rows.map Grid.ofRows
private theorem box12133_9_gram56_run0_eq : (box12133_9_gram54_right.bind (run row12133Orientation.signs 29 0xb13232b1b2a12130321021bab398ba85a2858243ba819381b580a8403240421050a9b198b0989184908442a14381a08190814081a84180312130)) = box12133_9_gram56_run0 := by decide +kernel

private theorem box12133_9_gram56_run : box12133_9_gram54_right.bind (run row12133Orientation.signs 29 0xb13232b1b2a12130321021bab398ba85a2858243ba819381b580a8403240421050a9b198b0989184908442a14381a08190814081a84180312130) = box12133_9_gram56_run0 :=
  box12133_9_gram56_run0_eq

def box12133_9_gram56 : Tree 12 := .close 29 0xb13232b1b2a12130321021bab398ba85a2858243ba819381b580a8403240421050a9b198b0989184908442a14381a08190814081a84180312130
private theorem box12133_9_gram56_checked : box12133_9_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram54_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram56_run (by decide +kernel)

def box12133_9_gram54 : Tree 12 := .split 5 0x3240421042a1a941a041 1 8 (106284359938984) box12133_9_gram55 box12133_9_gram56
private theorem box12133_9_gram54_checked : box12133_9_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram50_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram54_run box12133_9_gram54_left_eq box12133_9_gram54_right_eq box12133_9_gram55_checked box12133_9_gram56_checked

def box12133_9_gram50 : Tree 12 := .split 8 0xb580b0849031b498b198938491844381 1 10 (80868917907515) box12133_9_gram51 box12133_9_gram54
private theorem box12133_9_gram50_checked : box12133_9_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram49_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram50_run box12133_9_gram50_left_eq box12133_9_gram50_right_eq box12133_9_gram51_checked box12133_9_gram54_checked

private def box12133_9_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b384b084421054b8b4984381))).map Grid.toRows)
private def box12133_9_gram57_run0 : Option (Grid 12) := box12133_9_gram57_run0Rows.map Grid.ofRows
private theorem box12133_9_gram57_run0_eq : (box12133_9_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b384b084421054b8b4984381)) = box12133_9_gram57_run0 := by decide +kernel

private theorem box12133_9_gram57_run : box12133_9_gram49_right.bind (run row12133Orientation.signs 11 0xb06260b3b243324042a5b384b084421054b8b4984381) = box12133_9_gram57_run0 :=
  box12133_9_gram57_run0_eq

def box12133_9_gram57 : Tree 12 := .close 11 0xb06260b3b243324042a5b384b084421054b8b4984381
private theorem box12133_9_gram57_checked : box12133_9_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram49_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram57_run (by decide +kernel)

def box12133_9_gram49 : Tree 12 := .split 4 0xb580b08440818031 4 8 (42471301154685) box12133_9_gram50 box12133_9_gram57
private theorem box12133_9_gram49_checked : box12133_9_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram43_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram49_run box12133_9_gram49_left_eq box12133_9_gram49_right_eq box12133_9_gram50_checked box12133_9_gram57_checked

def box12133_9_gram43 : Tree 12 := .split 0 0x0 1 8 (95040150798000) box12133_9_gram44 box12133_9_gram49
private theorem box12133_9_gram43_checked : box12133_9_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram42_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram43_run box12133_9_gram43_left_eq box12133_9_gram43_right_eq box12133_9_gram44_checked box12133_9_gram49_checked

private theorem box12133_9_gram58_run : box12133_9_gram42_right.bind (run row12133Orientation.signs 0 0x0) = box12133_9_gram42_right :=
  run_from_zero row12133Orientation.signs 0 box12133_9_gram42_right

private def box12133_9_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram42_right 0 0 1 8 (95040150798000) false).map Grid.toRows)
private def box12133_9_gram58_left : Option (Grid 12) := box12133_9_gram58_leftRows.map Grid.ofRows
private theorem box12133_9_gram58_left_eq : splitChild? row12133Orientation.signs box12133_9_gram42_right 0 0 1 8 (95040150798000) false = box12133_9_gram58_left := by decide +kernel

private def box12133_9_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram42_right 0 0 1 8 (95040150798000) true).map Grid.toRows)
private def box12133_9_gram58_right : Option (Grid 12) := box12133_9_gram58_rightRows.map Grid.ofRows
private theorem box12133_9_gram58_right_eq : splitChild? row12133Orientation.signs box12133_9_gram42_right 0 0 1 8 (95040150798000) true = box12133_9_gram58_right := by decide +kernel

private def box12133_9_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031))).map Grid.toRows)
private def box12133_9_gram59_run0 : Option (Grid 12) := box12133_9_gram59_run0Rows.map Grid.ofRows
private theorem box12133_9_gram59_run0_eq : (box12133_9_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031)) = box12133_9_gram59_run0 := by decide +kernel

private theorem box12133_9_gram59_run : box12133_9_gram58_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031) = box12133_9_gram59_run0 :=
  box12133_9_gram59_run0_eq

private def box12133_9_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram59_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram59_left : Option (Grid 12) := box12133_9_gram59_leftRows.map Grid.ofRows
private theorem box12133_9_gram59_left_eq : splitChild? row12133Orientation.signs box12133_9_gram59_run0 0 0 4 8 (42471301154685) false = box12133_9_gram59_left := by decide +kernel

private def box12133_9_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram59_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram59_right : Option (Grid 12) := box12133_9_gram59_rightRows.map Grid.ofRows
private theorem box12133_9_gram59_right_eq : splitChild? row12133Orientation.signs box12133_9_gram59_run0 0 0 4 8 (42471301154685) true = box12133_9_gram59_right := by decide +kernel

private def box12133_9_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram59_left.bind (run row12133Orientation.signs 25 0xa2858240324042102130324042102130324042a5421054b8ba85b580b184b08490819041b498b198918490844381a841a840))).map Grid.toRows)
private def box12133_9_gram60_run0 : Option (Grid 12) := box12133_9_gram60_run0Rows.map Grid.ofRows
private theorem box12133_9_gram60_run0_eq : (box12133_9_gram59_left.bind (run row12133Orientation.signs 25 0xa2858240324042102130324042102130324042a5421054b8ba85b580b184b08490819041b498b198918490844381a841a840)) = box12133_9_gram60_run0 := by decide +kernel

private theorem box12133_9_gram60_run : box12133_9_gram59_left.bind (run row12133Orientation.signs 25 0xa2858240324042102130324042102130324042a5421054b8ba85b580b184b08490819041b498b198918490844381a841a840) = box12133_9_gram60_run0 :=
  box12133_9_gram60_run0_eq

private def box12133_9_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram60_run0 0 0 1 10 (103889522325756) false).map Grid.toRows)
private def box12133_9_gram60_left : Option (Grid 12) := box12133_9_gram60_leftRows.map Grid.ofRows
private theorem box12133_9_gram60_left_eq : splitChild? row12133Orientation.signs box12133_9_gram60_run0 0 0 1 10 (103889522325756) false = box12133_9_gram60_left := by decide +kernel

private def box12133_9_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram60_run0 0 0 1 10 (103889522325756) true).map Grid.toRows)
private def box12133_9_gram60_right : Option (Grid 12) := box12133_9_gram60_rightRows.map Grid.ofRows
private theorem box12133_9_gram60_right_eq : splitChild? row12133Orientation.signs box12133_9_gram60_run0 0 0 1 10 (103889522325756) true = box12133_9_gram60_right := by decide +kernel

private def box12133_9_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram60_left.bind (run row12133Orientation.signs 32 0x403232b142a132402130321042b821b88295a285b1a2b2a192a142a1a9402130321021ba8295ba85a285a0b2b2a192a1a8402130321021ba8295a285a0b2b2a192a182402130321021ba92b8ba85a285b2a142a1a940a840824082a5a28542a1ba81a841a0412130))).map Grid.toRows)
private def box12133_9_gram61_run0 : Option (Grid 12) := box12133_9_gram61_run0Rows.map Grid.ofRows
private theorem box12133_9_gram61_run0_eq : (box12133_9_gram60_left.bind (run row12133Orientation.signs 32 0x403232b142a132402130321042b821b88295a285b1a2b2a192a142a1a9402130321021ba8295ba85a285a0b2b2a192a1a8402130321021ba8295a285a0b2b2a192a182402130321021ba92b8ba85a285b2a142a1a940a840824082a5a28542a1ba81a841a0412130)) = box12133_9_gram61_run0 := by decide +kernel

private def box12133_9_gram61_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram61_run0.bind (run row12133Orientation.signs 20 0x403232b142a132402130321042b821b88295a285b1a2b2a192a142a1a9402130321021ba8295ba85))).map Grid.toRows)
private def box12133_9_gram61_run32 : Option (Grid 12) := box12133_9_gram61_run32Rows.map Grid.ofRows
private theorem box12133_9_gram61_run32_eq : (box12133_9_gram61_run0.bind (run row12133Orientation.signs 20 0x403232b142a132402130321042b821b88295a285b1a2b2a192a142a1a9402130321021ba8295ba85)) = box12133_9_gram61_run32 := by decide +kernel

private theorem box12133_9_gram61_run : box12133_9_gram60_left.bind (run row12133Orientation.signs 52 0x403232b142a132402130321042b821b88295a285b1a2b2a192a142a1a9402130321021ba8295ba85a285a0b2b2a192a1a8402130321021ba8295a285a0b2b2a192a182402130321021ba92b8ba85a285b2a142a1a940a840824082a5a28542a1ba81a841a0412130) = box12133_9_gram61_run32 :=
  run_from_eq row12133Orientation.signs 32 20 0x403232b142a132402130321042b821b88295a285b1a2b2a192a142a1a9402130321021ba8295ba85a285a0b2b2a192a1a8402130321021ba8295a285a0b2b2a192a182402130321021ba92b8ba85a285b2a142a1a940a840824082a5a28542a1ba81a841a0412130 box12133_9_gram61_run0_eq (box12133_9_gram61_run32_eq)

def box12133_9_gram61 : Tree 12 := .close 52 0x403232b142a132402130321042b821b88295a285b1a2b2a192a142a1a9402130321021ba8295ba85a285a0b2b2a192a1a8402130321021ba8295a285a0b2b2a192a182402130321021ba92b8ba85a285b2a142a1a940a840824082a5a28542a1ba81a841a0412130
private theorem box12133_9_gram61_checked : box12133_9_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram60_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram61_run (by decide +kernel)

private def box12133_9_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram60_right.bind (run row12133Orientation.signs 32 0x40b343b2b062b342b432603232b1b2a142a1b481ba412130321021b88295a285b1a2b2a192a1ba81a94082402130321021ba92b8b19882a5a28591a4b2a142a1ba81a841a0412130))).map Grid.toRows)
private def box12133_9_gram62_run0 : Option (Grid 12) := box12133_9_gram62_run0Rows.map Grid.ofRows
private theorem box12133_9_gram62_run0_eq : (box12133_9_gram60_right.bind (run row12133Orientation.signs 32 0x40b343b2b062b342b432603232b1b2a142a1b481ba412130321021b88295a285b1a2b2a192a1ba81a94082402130321021ba92b8b19882a5a28591a4b2a142a1ba81a841a0412130)) = box12133_9_gram62_run0 := by decide +kernel

private def box12133_9_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram62_run0.bind (run row12133Orientation.signs 4 0x40b343b2b062b342))).map Grid.toRows)
private def box12133_9_gram62_run32 : Option (Grid 12) := box12133_9_gram62_run32Rows.map Grid.ofRows
private theorem box12133_9_gram62_run32_eq : (box12133_9_gram62_run0.bind (run row12133Orientation.signs 4 0x40b343b2b062b342)) = box12133_9_gram62_run32 := by decide +kernel

private theorem box12133_9_gram62_run : box12133_9_gram60_right.bind (run row12133Orientation.signs 36 0x40b343b2b062b342b432603232b1b2a142a1b481ba412130321021b88295a285b1a2b2a192a1ba81a94082402130321021ba92b8b19882a5a28591a4b2a142a1ba81a841a0412130) = box12133_9_gram62_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x40b343b2b062b342b432603232b1b2a142a1b481ba412130321021b88295a285b1a2b2a192a1ba81a94082402130321021ba92b8b19882a5a28591a4b2a142a1ba81a841a0412130 box12133_9_gram62_run0_eq (box12133_9_gram62_run32_eq)

def box12133_9_gram62 : Tree 12 := .close 36 0x40b343b2b062b342b432603232b1b2a142a1b481ba412130321021b88295a285b1a2b2a192a1ba81a94082402130321021ba92b8b19882a5a28591a4b2a142a1ba81a841a0412130
private theorem box12133_9_gram62_checked : box12133_9_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram60_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram62_run (by decide +kernel)

def box12133_9_gram60 : Tree 12 := .split 25 0xa2858240324042102130324042102130324042a5421054b8ba85b580b184b08490819041b498b198918490844381a841a840 1 10 (103889522325756) box12133_9_gram61 box12133_9_gram62
private theorem box12133_9_gram60_checked : box12133_9_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram59_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram60_run box12133_9_gram60_left_eq box12133_9_gram60_right_eq box12133_9_gram61_checked box12133_9_gram62_checked

private def box12133_9_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram59_right.bind (run row12133Orientation.signs 21 0xb062b24060a9a6b742a5b0849084b243a941a0419041ba403240421054b8b4989184ba8143814081a841))).map Grid.toRows)
private def box12133_9_gram63_run0 : Option (Grid 12) := box12133_9_gram63_run0Rows.map Grid.ofRows
private theorem box12133_9_gram63_run0_eq : (box12133_9_gram59_right.bind (run row12133Orientation.signs 21 0xb062b24060a9a6b742a5b0849084b243a941a0419041ba403240421054b8b4989184ba8143814081a841)) = box12133_9_gram63_run0 := by decide +kernel

private theorem box12133_9_gram63_run : box12133_9_gram59_right.bind (run row12133Orientation.signs 21 0xb062b24060a9a6b742a5b0849084b243a941a0419041ba403240421054b8b4989184ba8143814081a841) = box12133_9_gram63_run0 :=
  box12133_9_gram63_run0_eq

def box12133_9_gram63 : Tree 12 := .close 21 0xb062b24060a9a6b742a5b0849084b243a941a0419041ba403240421054b8b4989184ba8143814081a841
private theorem box12133_9_gram63_checked : box12133_9_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram59_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram63_run (by decide +kernel)

def box12133_9_gram59 : Tree 12 := .split 7 0x42a0a041b580b198b08440818031 4 8 (42471301154685) box12133_9_gram60 box12133_9_gram63
private theorem box12133_9_gram59_checked : box12133_9_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram58_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram59_run box12133_9_gram59_left_eq box12133_9_gram59_right_eq box12133_9_gram60_checked box12133_9_gram63_checked

private def box12133_9_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram58_right.bind (run row12133Orientation.signs 6 0xb5804210b198b08440818031))).map Grid.toRows)
private def box12133_9_gram64_run0 : Option (Grid 12) := box12133_9_gram64_run0Rows.map Grid.ofRows
private theorem box12133_9_gram64_run0_eq : (box12133_9_gram58_right.bind (run row12133Orientation.signs 6 0xb5804210b198b08440818031)) = box12133_9_gram64_run0 := by decide +kernel

private theorem box12133_9_gram64_run : box12133_9_gram58_right.bind (run row12133Orientation.signs 6 0xb5804210b198b08440818031) = box12133_9_gram64_run0 :=
  box12133_9_gram64_run0_eq

private def box12133_9_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram64_run0 0 0 4 8 (42471301154685) false).map Grid.toRows)
private def box12133_9_gram64_left : Option (Grid 12) := box12133_9_gram64_leftRows.map Grid.ofRows
private theorem box12133_9_gram64_left_eq : splitChild? row12133Orientation.signs box12133_9_gram64_run0 0 0 4 8 (42471301154685) false = box12133_9_gram64_left := by decide +kernel

private def box12133_9_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram64_run0 0 0 4 8 (42471301154685) true).map Grid.toRows)
private def box12133_9_gram64_right : Option (Grid 12) := box12133_9_gram64_rightRows.map Grid.ofRows
private theorem box12133_9_gram64_right_eq : splitChild? row12133Orientation.signs box12133_9_gram64_run0 0 0 4 8 (42471301154685) true = box12133_9_gram64_right := by decide +kernel

private def box12133_9_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram64_left.bind (run row12133Orientation.signs 8 0xb09890819031b4989384918490844381))).map Grid.toRows)
private def box12133_9_gram65_run0 : Option (Grid 12) := box12133_9_gram65_run0Rows.map Grid.ofRows
private theorem box12133_9_gram65_run0_eq : (box12133_9_gram64_left.bind (run row12133Orientation.signs 8 0xb09890819031b4989384918490844381)) = box12133_9_gram65_run0 := by decide +kernel

private theorem box12133_9_gram65_run : box12133_9_gram64_left.bind (run row12133Orientation.signs 8 0xb09890819031b4989384918490844381) = box12133_9_gram65_run0 :=
  box12133_9_gram65_run0_eq

private def box12133_9_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram65_run0 0 0 1 10 (103889522325756) false).map Grid.toRows)
private def box12133_9_gram65_left : Option (Grid 12) := box12133_9_gram65_leftRows.map Grid.ofRows
private theorem box12133_9_gram65_left_eq : splitChild? row12133Orientation.signs box12133_9_gram65_run0 0 0 1 10 (103889522325756) false = box12133_9_gram65_left := by decide +kernel

private def box12133_9_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram65_run0 0 0 1 10 (103889522325756) true).map Grid.toRows)
private def box12133_9_gram65_right : Option (Grid 12) := box12133_9_gram65_rightRows.map Grid.ofRows
private theorem box12133_9_gram65_right_eq : splitChild? row12133Orientation.signs box12133_9_gram65_run0 0 0 1 10 (103889522325756) true = box12133_9_gram65_right := by decide +kernel

private def box12133_9_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram65_left.bind (run row12133Orientation.signs 5 0x42a554b8b580a941a041))).map Grid.toRows)
private def box12133_9_gram66_run0 : Option (Grid 12) := box12133_9_gram66_run0Rows.map Grid.ofRows
private theorem box12133_9_gram66_run0_eq : (box12133_9_gram65_left.bind (run row12133Orientation.signs 5 0x42a554b8b580a941a041)) = box12133_9_gram66_run0 := by decide +kernel

private theorem box12133_9_gram66_run : box12133_9_gram65_left.bind (run row12133Orientation.signs 5 0x42a554b8b580a941a041) = box12133_9_gram66_run0 :=
  box12133_9_gram66_run0_eq

private def box12133_9_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram66_run0 0 0 1 8 (106284359938984) false).map Grid.toRows)
private def box12133_9_gram66_left : Option (Grid 12) := box12133_9_gram66_leftRows.map Grid.ofRows
private theorem box12133_9_gram66_left_eq : splitChild? row12133Orientation.signs box12133_9_gram66_run0 0 0 1 8 (106284359938984) false = box12133_9_gram66_left := by decide +kernel

private def box12133_9_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram66_run0 0 0 1 8 (106284359938984) true).map Grid.toRows)
private def box12133_9_gram66_right : Option (Grid 12) := box12133_9_gram66_rightRows.map Grid.ofRows
private theorem box12133_9_gram66_right_eq : splitChild? row12133Orientation.signs box12133_9_gram66_run0 0 0 1 8 (106284359938984) true = box12133_9_gram66_right := by decide +kernel

private def box12133_9_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram66_left.bind (run row12133Orientation.signs 21 0xa852a2b121308210321021baba85a285ba81b580a8408240421050a9b198b098a08190814081a8418031))).map Grid.toRows)
private def box12133_9_gram67_run0 : Option (Grid 12) := box12133_9_gram67_run0Rows.map Grid.ofRows
private theorem box12133_9_gram67_run0_eq : (box12133_9_gram66_left.bind (run row12133Orientation.signs 21 0xa852a2b121308210321021baba85a285ba81b580a8408240421050a9b198b098a08190814081a8418031)) = box12133_9_gram67_run0 := by decide +kernel

private theorem box12133_9_gram67_run : box12133_9_gram66_left.bind (run row12133Orientation.signs 21 0xa852a2b121308210321021baba85a285ba81b580a8408240421050a9b198b098a08190814081a8418031) = box12133_9_gram67_run0 :=
  box12133_9_gram67_run0_eq

def box12133_9_gram67 : Tree 12 := .close 21 0xa852a2b121308210321021baba85a285ba81b580a8408240421050a9b198b098a08190814081a8418031
private theorem box12133_9_gram67_checked : box12133_9_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram66_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram67_run (by decide +kernel)

private def box12133_9_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram66_right.bind (run row12133Orientation.signs 28 0xb052b5a1b2a1a251213051a950a9ba8551a4ba81a941a041b580a840324050a951b8b198b0985098918490844381a08190814081a8418031))).map Grid.toRows)
private def box12133_9_gram68_run0 : Option (Grid 12) := box12133_9_gram68_run0Rows.map Grid.ofRows
private theorem box12133_9_gram68_run0_eq : (box12133_9_gram66_right.bind (run row12133Orientation.signs 28 0xb052b5a1b2a1a251213051a950a9ba8551a4ba81a941a041b580a840324050a951b8b198b0985098918490844381a08190814081a8418031)) = box12133_9_gram68_run0 := by decide +kernel

private theorem box12133_9_gram68_run : box12133_9_gram66_right.bind (run row12133Orientation.signs 28 0xb052b5a1b2a1a251213051a950a9ba8551a4ba81a941a041b580a840324050a951b8b198b0985098918490844381a08190814081a8418031) = box12133_9_gram68_run0 :=
  box12133_9_gram68_run0_eq

def box12133_9_gram68 : Tree 12 := .close 28 0xb052b5a1b2a1a251213051a950a9ba8551a4ba81a941a041b580a840324050a951b8b198b0985098918490844381a08190814081a8418031
private theorem box12133_9_gram68_checked : box12133_9_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram66_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram68_run (by decide +kernel)

def box12133_9_gram66 : Tree 12 := .split 5 0x42a554b8b580a941a041 1 8 (106284359938984) box12133_9_gram67 box12133_9_gram68
private theorem box12133_9_gram66_checked : box12133_9_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram65_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram66_run box12133_9_gram66_left_eq box12133_9_gram66_right_eq box12133_9_gram67_checked box12133_9_gram68_checked

private def box12133_9_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram65_right.bind (run row12133Orientation.signs 32 0x21a442b3b432b2a142a142a02130321021baba85a2858240213042a5324054b842a5b58050a954b8b098ba819081a941b580a84050a9b19891a4a081a941a841a041))).map Grid.toRows)
private def box12133_9_gram69_run0 : Option (Grid 12) := box12133_9_gram69_run0Rows.map Grid.ofRows
private theorem box12133_9_gram69_run0_eq : (box12133_9_gram65_right.bind (run row12133Orientation.signs 32 0x21a442b3b432b2a142a142a02130321021baba85a2858240213042a5324054b842a5b58050a954b8b098ba819081a941b580a84050a9b19891a4a081a941a841a041)) = box12133_9_gram69_run0 := by decide +kernel

private def box12133_9_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram69_run0.bind (run row12133Orientation.signs 1 0x21a4))).map Grid.toRows)
private def box12133_9_gram69_run32 : Option (Grid 12) := box12133_9_gram69_run32Rows.map Grid.ofRows
private theorem box12133_9_gram69_run32_eq : (box12133_9_gram69_run0.bind (run row12133Orientation.signs 1 0x21a4)) = box12133_9_gram69_run32 := by decide +kernel

private theorem box12133_9_gram69_run : box12133_9_gram65_right.bind (run row12133Orientation.signs 33 0x21a442b3b432b2a142a142a02130321021baba85a2858240213042a5324054b842a5b58050a954b8b098ba819081a941b580a84050a9b19891a4a081a941a841a041) = box12133_9_gram69_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x21a442b3b432b2a142a142a02130321021baba85a2858240213042a5324054b842a5b58050a954b8b098ba819081a941b580a84050a9b19891a4a081a941a841a041 box12133_9_gram69_run0_eq (box12133_9_gram69_run32_eq)

def box12133_9_gram69 : Tree 12 := .close 33 0x21a442b3b432b2a142a142a02130321021baba85a2858240213042a5324054b842a5b58050a954b8b098ba819081a941b580a84050a9b19891a4a081a941a841a041
private theorem box12133_9_gram69_checked : box12133_9_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram65_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram69_run (by decide +kernel)

def box12133_9_gram65 : Tree 12 := .split 8 0xb09890819031b4989384918490844381 1 10 (103889522325756) box12133_9_gram66 box12133_9_gram69
private theorem box12133_9_gram65_checked : box12133_9_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram64_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram65_run box12133_9_gram65_left_eq box12133_9_gram65_right_eq box12133_9_gram66_checked box12133_9_gram69_checked

private def box12133_9_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram64_right.bind (run row12133Orientation.signs 27 0xb3212130b120321021baba85a285b243b5a1ba418240324042a5ba8551a4b384b184421054b8b49851989184b084ba8143814081a841))).map Grid.toRows)
private def box12133_9_gram70_run0 : Option (Grid 12) := box12133_9_gram70_run0Rows.map Grid.ofRows
private theorem box12133_9_gram70_run0_eq : (box12133_9_gram64_right.bind (run row12133Orientation.signs 27 0xb3212130b120321021baba85a285b243b5a1ba418240324042a5ba8551a4b384b184421054b8b49851989184b084ba8143814081a841)) = box12133_9_gram70_run0 := by decide +kernel

private theorem box12133_9_gram70_run : box12133_9_gram64_right.bind (run row12133Orientation.signs 27 0xb3212130b120321021baba85a285b243b5a1ba418240324042a5ba8551a4b384b184421054b8b49851989184b084ba8143814081a841) = box12133_9_gram70_run0 :=
  box12133_9_gram70_run0_eq

def box12133_9_gram70 : Tree 12 := .close 27 0xb3212130b120321021baba85a285b243b5a1ba418240324042a5ba8551a4b384b184421054b8b49851989184b084ba8143814081a841
private theorem box12133_9_gram70_checked : box12133_9_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram64_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram70_run (by decide +kernel)

def box12133_9_gram64 : Tree 12 := .split 6 0xb5804210b198b08440818031 4 8 (42471301154685) box12133_9_gram65 box12133_9_gram70
private theorem box12133_9_gram64_checked : box12133_9_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram58_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram64_run box12133_9_gram64_left_eq box12133_9_gram64_right_eq box12133_9_gram65_checked box12133_9_gram70_checked

def box12133_9_gram58 : Tree 12 := .split 0 0x0 1 8 (95040150798000) box12133_9_gram59 box12133_9_gram64
private theorem box12133_9_gram58_checked : box12133_9_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram42_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram58_run box12133_9_gram58_left_eq box12133_9_gram58_right_eq box12133_9_gram59_checked box12133_9_gram64_checked

def box12133_9_gram42 : Tree 12 := .split 1 0xb498 1 10 (92379220116636) box12133_9_gram43 box12133_9_gram58
private theorem box12133_9_gram42_checked : box12133_9_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram41_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram42_run box12133_9_gram42_left_eq box12133_9_gram42_right_eq box12133_9_gram43_checked box12133_9_gram58_checked

private def box12133_9_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184))).map Grid.toRows)
private def box12133_9_gram71_run0 : Option (Grid 12) := box12133_9_gram71_run0Rows.map Grid.ofRows
private theorem box12133_9_gram71_run0_eq : (box12133_9_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184)) = box12133_9_gram71_run0 := by decide +kernel

private theorem box12133_9_gram71_run : box12133_9_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184) = box12133_9_gram71_run0 :=
  box12133_9_gram71_run0_eq

private def box12133_9_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram71_run0 0 0 1 10 (92379220116636) false).map Grid.toRows)
private def box12133_9_gram71_left : Option (Grid 12) := box12133_9_gram71_leftRows.map Grid.ofRows
private theorem box12133_9_gram71_left_eq : splitChild? row12133Orientation.signs box12133_9_gram71_run0 0 0 1 10 (92379220116636) false = box12133_9_gram71_left := by decide +kernel

private def box12133_9_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram71_run0 0 0 1 10 (92379220116636) true).map Grid.toRows)
private def box12133_9_gram71_right : Option (Grid 12) := box12133_9_gram71_rightRows.map Grid.ofRows
private theorem box12133_9_gram71_right_eq : splitChild? row12133Orientation.signs box12133_9_gram71_run0 0 0 1 10 (92379220116636) true = box12133_9_gram71_right := by decide +kernel

private def box12133_9_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram71_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_9_gram72_run0 : Option (Grid 12) := box12133_9_gram72_run0Rows.map Grid.ofRows
private theorem box12133_9_gram72_run0_eq : (box12133_9_gram71_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_9_gram72_run0 := by decide +kernel

private theorem box12133_9_gram72_run : box12133_9_gram71_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_9_gram72_run0 :=
  box12133_9_gram72_run0_eq

private def box12133_9_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram72_run0 0 0 1 8 (95040150798000) false).map Grid.toRows)
private def box12133_9_gram72_left : Option (Grid 12) := box12133_9_gram72_leftRows.map Grid.ofRows
private theorem box12133_9_gram72_left_eq : splitChild? row12133Orientation.signs box12133_9_gram72_run0 0 0 1 8 (95040150798000) false = box12133_9_gram72_left := by decide +kernel

private def box12133_9_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram72_run0 0 0 1 8 (95040150798000) true).map Grid.toRows)
private def box12133_9_gram72_right : Option (Grid 12) := box12133_9_gram72_rightRows.map Grid.ofRows
private theorem box12133_9_gram72_right_eq : splitChild? row12133Orientation.signs box12133_9_gram72_run0 0 0 1 8 (95040150798000) true = box12133_9_gram72_right := by decide +kernel

private def box12133_9_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram72_left.bind (run row12133Orientation.signs 32 0x432042b8b27682b542a5b243a2b172b1b27182403240213054b8b598ba85b73142a0b5809580b280ba40324043104210b198ba849184b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_9_gram73_run0 : Option (Grid 12) := box12133_9_gram73_run0Rows.map Grid.ofRows
private theorem box12133_9_gram73_run0_eq : (box12133_9_gram72_left.bind (run row12133Orientation.signs 32 0x432042b8b27682b542a5b243a2b172b1b27182403240213054b8b598ba85b73142a0b5809580b280ba40324043104210b198ba849184b0849084a0814081a8418031)) = box12133_9_gram73_run0 := by decide +kernel

private def box12133_9_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram73_run0.bind (run row12133Orientation.signs 1 0x4320))).map Grid.toRows)
private def box12133_9_gram73_run32 : Option (Grid 12) := box12133_9_gram73_run32Rows.map Grid.ofRows
private theorem box12133_9_gram73_run32_eq : (box12133_9_gram73_run0.bind (run row12133Orientation.signs 1 0x4320)) = box12133_9_gram73_run32 := by decide +kernel

private theorem box12133_9_gram73_run : box12133_9_gram72_left.bind (run row12133Orientation.signs 33 0x432042b8b27682b542a5b243a2b172b1b27182403240213054b8b598ba85b73142a0b5809580b280ba40324043104210b198ba849184b0849084a0814081a8418031) = box12133_9_gram73_run32 :=
  run_from_eq row12133Orientation.signs 32 1 0x432042b8b27682b542a5b243a2b172b1b27182403240213054b8b598ba85b73142a0b5809580b280ba40324043104210b198ba849184b0849084a0814081a8418031 box12133_9_gram73_run0_eq (box12133_9_gram73_run32_eq)

def box12133_9_gram73 : Tree 12 := .close 33 0x432042b8b27682b542a5b243a2b172b1b27182403240213054b8b598ba85b73142a0b5809580b280ba40324043104210b198ba849184b0849084a0814081a8418031
private theorem box12133_9_gram73_checked : box12133_9_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram72_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram73_run (by decide +kernel)

private def box12133_9_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram72_right.bind (run row12133Orientation.signs 30 0xa072a2b172b1ba7121b0ba40b24042a5ba85b062b271213054b8b59860b3b243a041b731b580958032404210b198ba84b084908443814081a8418031))).map Grid.toRows)
private def box12133_9_gram74_run0 : Option (Grid 12) := box12133_9_gram74_run0Rows.map Grid.ofRows
private theorem box12133_9_gram74_run0_eq : (box12133_9_gram72_right.bind (run row12133Orientation.signs 30 0xa072a2b172b1ba7121b0ba40b24042a5ba85b062b271213054b8b59860b3b243a041b731b580958032404210b198ba84b084908443814081a8418031)) = box12133_9_gram74_run0 := by decide +kernel

private theorem box12133_9_gram74_run : box12133_9_gram72_right.bind (run row12133Orientation.signs 30 0xa072a2b172b1ba7121b0ba40b24042a5ba85b062b271213054b8b59860b3b243a041b731b580958032404210b198ba84b084908443814081a8418031) = box12133_9_gram74_run0 :=
  box12133_9_gram74_run0_eq

def box12133_9_gram74 : Tree 12 := .close 30 0xa072a2b172b1ba7121b0ba40b24042a5ba85b062b271213054b8b59860b3b243a041b731b580958032404210b198ba84b084908443814081a8418031
private theorem box12133_9_gram74_checked : box12133_9_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram72_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram74_run (by decide +kernel)

def box12133_9_gram72 : Tree 12 := .split 2 0x42a1a041 1 8 (95040150798000) box12133_9_gram73 box12133_9_gram74
private theorem box12133_9_gram72_checked : box12133_9_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram71_left = true :=
  Tree.checkToFrom_split_eq box12133_9_gram72_run box12133_9_gram72_left_eq box12133_9_gram72_right_eq box12133_9_gram73_checked box12133_9_gram74_checked

private def box12133_9_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram71_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_9_gram75_run0 : Option (Grid 12) := box12133_9_gram75_run0Rows.map Grid.ofRows
private theorem box12133_9_gram75_run0_eq : (box12133_9_gram71_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_9_gram75_run0 := by decide +kernel

private theorem box12133_9_gram75_run : box12133_9_gram71_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_9_gram75_run0 :=
  box12133_9_gram75_run0_eq

private def box12133_9_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram75_run0 0 0 1 8 (95040150798000) false).map Grid.toRows)
private def box12133_9_gram75_left : Option (Grid 12) := box12133_9_gram75_leftRows.map Grid.ofRows
private theorem box12133_9_gram75_left_eq : splitChild? row12133Orientation.signs box12133_9_gram75_run0 0 0 1 8 (95040150798000) false = box12133_9_gram75_left := by decide +kernel

private def box12133_9_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_9_gram75_run0 0 0 1 8 (95040150798000) true).map Grid.toRows)
private def box12133_9_gram75_right : Option (Grid 12) := box12133_9_gram75_rightRows.map Grid.ofRows
private theorem box12133_9_gram75_right_eq : splitChild? row12133Orientation.signs box12133_9_gram75_run0 0 0 1 8 (95040150798000) true = box12133_9_gram75_right := by decide +kernel

private def box12133_9_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram75_left.bind (run row12133Orientation.signs 32 0xa052a2b1502121b021a0ba40b240a0b451a4b243b052324054b8b5985198ba8542a0b5809580a84043104210b1985098ba849184b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_9_gram76_run0 : Option (Grid 12) := box12133_9_gram76_run0Rows.map Grid.ofRows
private theorem box12133_9_gram76_run0_eq : (box12133_9_gram75_left.bind (run row12133Orientation.signs 32 0xa052a2b1502121b021a0ba40b240a0b451a4b243b052324054b8b5985198ba8542a0b5809580a84043104210b1985098ba849184b0849084a0814081a8418031)) = box12133_9_gram76_run0 := by decide +kernel

private theorem box12133_9_gram76_run : box12133_9_gram75_left.bind (run row12133Orientation.signs 32 0xa052a2b1502121b021a0ba40b240a0b451a4b243b052324054b8b5985198ba8542a0b5809580a84043104210b1985098ba849184b0849084a0814081a8418031) = box12133_9_gram76_run0 :=
  box12133_9_gram76_run0_eq

def box12133_9_gram76 : Tree 12 := .close 32 0xa052a2b1502121b021a0ba40b240a0b451a4b243b052324054b8b5985198ba8542a0b5809580a84043104210b1985098ba849184b0849084a0814081a8418031
private theorem box12133_9_gram76_checked : box12133_9_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram75_left = true :=
  Tree.checkToFrom_close_eq box12133_9_gram76_run (by decide +kernel)

private def box12133_9_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_9_gram75_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1a2512150ba40ba8551a4b05254b8b598519860b3a041b5809580b1985098b08490844081a8418031))).map Grid.toRows)
private def box12133_9_gram77_run0 : Option (Grid 12) := box12133_9_gram77_run0Rows.map Grid.ofRows
private theorem box12133_9_gram77_run0_eq : (box12133_9_gram75_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1a2512150ba40ba8551a4b05254b8b598519860b3a041b5809580b1985098b08490844081a8418031)) = box12133_9_gram77_run0 := by decide +kernel

private theorem box12133_9_gram77_run : box12133_9_gram75_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1a2512150ba40ba8551a4b05254b8b598519860b3a041b5809580b1985098b08490844081a8418031) = box12133_9_gram77_run0 :=
  box12133_9_gram77_run0_eq

def box12133_9_gram77 : Tree 12 := .close 23 0x40b8b062b2a1a2512150ba40ba8551a4b05254b8b598519860b3a041b5809580b1985098b08490844081a8418031
private theorem box12133_9_gram77_checked : box12133_9_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram75_right = true :=
  Tree.checkToFrom_close_eq box12133_9_gram77_run (by decide +kernel)

def box12133_9_gram75 : Tree 12 := .split 1 0xa041 1 8 (95040150798000) box12133_9_gram76 box12133_9_gram77
private theorem box12133_9_gram75_checked : box12133_9_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram71_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram75_run box12133_9_gram75_left_eq box12133_9_gram75_right_eq box12133_9_gram76_checked box12133_9_gram77_checked

def box12133_9_gram71 : Tree 12 := .split 3 0x9041b4989184 1 10 (92379220116636) box12133_9_gram72 box12133_9_gram75
private theorem box12133_9_gram71_checked : box12133_9_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram41_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram71_run box12133_9_gram71_left_eq box12133_9_gram71_right_eq box12133_9_gram72_checked box12133_9_gram75_checked

def box12133_9_gram41 : Tree 12 := .split 0 0x0 4 8 (61625195447456) box12133_9_gram42 box12133_9_gram71
theorem box12133_9_gram41_checked : box12133_9_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_9_gram29_right = true :=
  Tree.checkToFrom_split_eq box12133_9_gram41_run box12133_9_gram41_left_eq box12133_9_gram41_right_eq box12133_9_gram42_checked box12133_9_gram71_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
