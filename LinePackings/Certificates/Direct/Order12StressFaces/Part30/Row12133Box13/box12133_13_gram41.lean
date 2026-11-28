module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box13.Bounds

/-! # Gram checks for row 12133 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_13_gram41_run : box12133_13_gram29_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram29_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram29_right

private def box12133_13_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram29_right 0 0 4 8 (65394931767721) false).map Grid.toRows)
private def box12133_13_gram41_left : Option (Grid 12) := box12133_13_gram41_leftRows.map Grid.ofRows
private theorem box12133_13_gram41_left_eq : splitChild? row12133Orientation.signs box12133_13_gram29_right 0 0 4 8 (65394931767721) false = box12133_13_gram41_left := by decide +kernel

private def box12133_13_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram29_right 0 0 4 8 (65394931767721) true).map Grid.toRows)
private def box12133_13_gram41_right : Option (Grid 12) := box12133_13_gram41_rightRows.map Grid.ofRows
private theorem box12133_13_gram41_right_eq : splitChild? row12133Orientation.signs box12133_13_gram29_right 0 0 4 8 (65394931767721) true = box12133_13_gram41_right := by decide +kernel

private def box12133_13_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram41_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_13_gram42_run0 : Option (Grid 12) := box12133_13_gram42_run0Rows.map Grid.ofRows
private theorem box12133_13_gram42_run0_eq : (box12133_13_gram41_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_13_gram42_run0 := by decide +kernel

private theorem box12133_13_gram42_run : box12133_13_gram41_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_13_gram42_run0 :=
  box12133_13_gram42_run0_eq

private def box12133_13_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram42_run0 0 0 1 10 (95661427252294) false).map Grid.toRows)
private def box12133_13_gram42_left : Option (Grid 12) := box12133_13_gram42_leftRows.map Grid.ofRows
private theorem box12133_13_gram42_left_eq : splitChild? row12133Orientation.signs box12133_13_gram42_run0 0 0 1 10 (95661427252294) false = box12133_13_gram42_left := by decide +kernel

private def box12133_13_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram42_run0 0 0 1 10 (95661427252294) true).map Grid.toRows)
private def box12133_13_gram42_right : Option (Grid 12) := box12133_13_gram42_rightRows.map Grid.ofRows
private theorem box12133_13_gram42_right_eq : splitChild? row12133Orientation.signs box12133_13_gram42_run0 0 0 1 10 (95661427252294) true = box12133_13_gram42_right := by decide +kernel

private theorem box12133_13_gram43_run : box12133_13_gram42_left.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram42_left :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram42_left

private def box12133_13_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram42_left 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box12133_13_gram43_left : Option (Grid 12) := box12133_13_gram43_leftRows.map Grid.ofRows
private theorem box12133_13_gram43_left_eq : splitChild? row12133Orientation.signs box12133_13_gram42_left 0 0 1 8 (98162346027132) false = box12133_13_gram43_left := by decide +kernel

private def box12133_13_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram42_left 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box12133_13_gram43_right : Option (Grid 12) := box12133_13_gram43_rightRows.map Grid.ofRows
private theorem box12133_13_gram43_right_eq : splitChild? row12133Orientation.signs box12133_13_gram42_left 0 0 1 8 (98162346027132) true = box12133_13_gram43_right := by decide +kernel

private def box12133_13_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031))).map Grid.toRows)
private def box12133_13_gram44_run0 : Option (Grid 12) := box12133_13_gram44_run0Rows.map Grid.ofRows
private theorem box12133_13_gram44_run0_eq : (box12133_13_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031)) = box12133_13_gram44_run0 := by decide +kernel

private theorem box12133_13_gram44_run : box12133_13_gram43_left.bind (run row12133Orientation.signs 9 0x3240421042a0a041b580b084438140818031) = box12133_13_gram44_run0 :=
  box12133_13_gram44_run0_eq

private def box12133_13_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram44_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram44_left : Option (Grid 12) := box12133_13_gram44_leftRows.map Grid.ofRows
private theorem box12133_13_gram44_left_eq : splitChild? row12133Orientation.signs box12133_13_gram44_run0 0 0 4 8 (46538611935024) false = box12133_13_gram44_left := by decide +kernel

private def box12133_13_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram44_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram44_right : Option (Grid 12) := box12133_13_gram44_rightRows.map Grid.ofRows
private theorem box12133_13_gram44_right_eq : splitChild? row12133Orientation.signs box12133_13_gram44_run0 0 0 4 8 (46538611935024) true = box12133_13_gram44_right := by decide +kernel

private def box12133_13_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram44_left.bind (run row12133Orientation.signs 8 0xb580b184b0843240b498b19891844381))).map Grid.toRows)
private def box12133_13_gram45_run0 : Option (Grid 12) := box12133_13_gram45_run0Rows.map Grid.ofRows
private theorem box12133_13_gram45_run0_eq : (box12133_13_gram44_left.bind (run row12133Orientation.signs 8 0xb580b184b0843240b498b19891844381)) = box12133_13_gram45_run0 := by decide +kernel

private theorem box12133_13_gram45_run : box12133_13_gram44_left.bind (run row12133Orientation.signs 8 0xb580b184b0843240b498b19891844381) = box12133_13_gram45_run0 :=
  box12133_13_gram45_run0_eq

private def box12133_13_gram45_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram45_run0 0 0 1 10 (84331571393966) false).map Grid.toRows)
private def box12133_13_gram45_left : Option (Grid 12) := box12133_13_gram45_leftRows.map Grid.ofRows
private theorem box12133_13_gram45_left_eq : splitChild? row12133Orientation.signs box12133_13_gram45_run0 0 0 1 10 (84331571393966) false = box12133_13_gram45_left := by decide +kernel

private def box12133_13_gram45_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram45_run0 0 0 1 10 (84331571393966) true).map Grid.toRows)
private def box12133_13_gram45_right : Option (Grid 12) := box12133_13_gram45_rightRows.map Grid.ofRows
private theorem box12133_13_gram45_right_eq : splitChild? row12133Orientation.signs box12133_13_gram45_run0 0 0 1 10 (84331571393966) true = box12133_13_gram45_right := by decide +kernel

private def box12133_13_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram45_left.bind (run row12133Orientation.signs 26 0x21b0b2402130b12021a4b18442b3b062b4326032b2a142a13240214042b8b2a12130a285824032404210ba8542a1ba81a8412130))).map Grid.toRows)
private def box12133_13_gram46_run0 : Option (Grid 12) := box12133_13_gram46_run0Rows.map Grid.ofRows
private theorem box12133_13_gram46_run0_eq : (box12133_13_gram45_left.bind (run row12133Orientation.signs 26 0x21b0b2402130b12021a4b18442b3b062b4326032b2a142a13240214042b8b2a12130a285824032404210ba8542a1ba81a8412130)) = box12133_13_gram46_run0 := by decide +kernel

private theorem box12133_13_gram46_run : box12133_13_gram45_left.bind (run row12133Orientation.signs 26 0x21b0b2402130b12021a4b18442b3b062b4326032b2a142a13240214042b8b2a12130a285824032404210ba8542a1ba81a8412130) = box12133_13_gram46_run0 :=
  box12133_13_gram46_run0_eq

def box12133_13_gram46 : Tree 12 := .close 26 0x21b0b2402130b12021a4b18442b3b062b4326032b2a142a13240214042b8b2a12130a285824032404210ba8542a1ba81a8412130
private theorem box12133_13_gram46_checked : box12133_13_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram45_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram46_run (by decide +kernel)

private def box12133_13_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram45_right.bind (run row12133Orientation.signs 23 0x312021a442b3324042b8b2a12130a2858240324042a12130a2858240324042a0421082a5ba85ba81a841a0412130))).map Grid.toRows)
private def box12133_13_gram47_run0 : Option (Grid 12) := box12133_13_gram47_run0Rows.map Grid.ofRows
private theorem box12133_13_gram47_run0_eq : (box12133_13_gram45_right.bind (run row12133Orientation.signs 23 0x312021a442b3324042b8b2a12130a2858240324042a12130a2858240324042a0421082a5ba85ba81a841a0412130)) = box12133_13_gram47_run0 := by decide +kernel

private theorem box12133_13_gram47_run : box12133_13_gram45_right.bind (run row12133Orientation.signs 23 0x312021a442b3324042b8b2a12130a2858240324042a12130a2858240324042a0421082a5ba85ba81a841a0412130) = box12133_13_gram47_run0 :=
  box12133_13_gram47_run0_eq

def box12133_13_gram47 : Tree 12 := .close 23 0x312021a442b3324042b8b2a12130a2858240324042a12130a2858240324042a0421082a5ba85ba81a841a0412130
private theorem box12133_13_gram47_checked : box12133_13_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram45_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram47_run (by decide +kernel)

def box12133_13_gram45 : Tree 12 := .split 8 0xb580b184b0843240b498b19891844381 1 10 (84331571393966) box12133_13_gram46 box12133_13_gram47
private theorem box12133_13_gram45_checked : box12133_13_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram44_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram45_run box12133_13_gram45_left_eq box12133_13_gram45_right_eq box12133_13_gram46_checked box12133_13_gram47_checked

private def box12133_13_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram44_right.bind (run row12133Orientation.signs 22 0x432042b882a542a5b243a2b1b2a1ba8182403240421054b8b498b198ba85a285918443814081a84182402130))).map Grid.toRows)
private def box12133_13_gram48_run0 : Option (Grid 12) := box12133_13_gram48_run0Rows.map Grid.ofRows
private theorem box12133_13_gram48_run0_eq : (box12133_13_gram44_right.bind (run row12133Orientation.signs 22 0x432042b882a542a5b243a2b1b2a1ba8182403240421054b8b498b198ba85a285918443814081a84182402130)) = box12133_13_gram48_run0 := by decide +kernel

private theorem box12133_13_gram48_run : box12133_13_gram44_right.bind (run row12133Orientation.signs 22 0x432042b882a542a5b243a2b1b2a1ba8182403240421054b8b498b198ba85a285918443814081a84182402130) = box12133_13_gram48_run0 :=
  box12133_13_gram48_run0_eq

def box12133_13_gram48 : Tree 12 := .close 22 0x432042b882a542a5b243a2b1b2a1ba8182403240421054b8b498b198ba85a285918443814081a84182402130
private theorem box12133_13_gram48_checked : box12133_13_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram44_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram48_run (by decide +kernel)

def box12133_13_gram44 : Tree 12 := .split 9 0x3240421042a0a041b580b084438140818031 4 8 (46538611935024) box12133_13_gram45 box12133_13_gram48
private theorem box12133_13_gram44_checked : box12133_13_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram43_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram44_run box12133_13_gram44_left_eq box12133_13_gram44_right_eq box12133_13_gram45_checked box12133_13_gram48_checked

private def box12133_13_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_13_gram49_run0 : Option (Grid 12) := box12133_13_gram49_run0Rows.map Grid.ofRows
private theorem box12133_13_gram49_run0_eq : (box12133_13_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_13_gram49_run0 := by decide +kernel

private theorem box12133_13_gram49_run : box12133_13_gram43_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_13_gram49_run0 :=
  box12133_13_gram49_run0_eq

private def box12133_13_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram49_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram49_left : Option (Grid 12) := box12133_13_gram49_leftRows.map Grid.ofRows
private theorem box12133_13_gram49_left_eq : splitChild? row12133Orientation.signs box12133_13_gram49_run0 0 0 4 8 (46538611935024) false = box12133_13_gram49_left := by decide +kernel

private def box12133_13_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram49_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram49_right : Option (Grid 12) := box12133_13_gram49_rightRows.map Grid.ofRows
private theorem box12133_13_gram49_right_eq : splitChild? row12133Orientation.signs box12133_13_gram49_run0 0 0 4 8 (46538611935024) true = box12133_13_gram49_right := by decide +kernel

private def box12133_13_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram49_left.bind (run row12133Orientation.signs 7 0x51a454b8b580b084b49891844381))).map Grid.toRows)
private def box12133_13_gram50_run0 : Option (Grid 12) := box12133_13_gram50_run0Rows.map Grid.ofRows
private theorem box12133_13_gram50_run0_eq : (box12133_13_gram49_left.bind (run row12133Orientation.signs 7 0x51a454b8b580b084b49891844381)) = box12133_13_gram50_run0 := by decide +kernel

private theorem box12133_13_gram50_run : box12133_13_gram49_left.bind (run row12133Orientation.signs 7 0x51a454b8b580b084b49891844381) = box12133_13_gram50_run0 :=
  box12133_13_gram50_run0_eq

private def box12133_13_gram50_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram50_run0 0 0 1 10 (84331571393966) false).map Grid.toRows)
private def box12133_13_gram50_left : Option (Grid 12) := box12133_13_gram50_leftRows.map Grid.ofRows
private theorem box12133_13_gram50_left_eq : splitChild? row12133Orientation.signs box12133_13_gram50_run0 0 0 1 10 (84331571393966) false = box12133_13_gram50_left := by decide +kernel

private def box12133_13_gram50_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram50_run0 0 0 1 10 (84331571393966) true).map Grid.toRows)
private def box12133_13_gram50_right : Option (Grid 12) := box12133_13_gram50_rightRows.map Grid.ofRows
private theorem box12133_13_gram50_right_eq : splitChild? row12133Orientation.signs box12133_13_gram50_run0 0 0 1 10 (84331571393966) true = box12133_13_gram50_right := by decide +kernel

private def box12133_13_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram50_left.bind (run row12133Orientation.signs 9 0x324042102130324042a121303240421042a1))).map Grid.toRows)
private def box12133_13_gram51_run0 : Option (Grid 12) := box12133_13_gram51_run0Rows.map Grid.ofRows
private theorem box12133_13_gram51_run0_eq : (box12133_13_gram50_left.bind (run row12133Orientation.signs 9 0x324042102130324042a121303240421042a1)) = box12133_13_gram51_run0 := by decide +kernel

private theorem box12133_13_gram51_run : box12133_13_gram50_left.bind (run row12133Orientation.signs 9 0x324042102130324042a121303240421042a1) = box12133_13_gram51_run0 :=
  box12133_13_gram51_run0_eq

private def box12133_13_gram51_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram51_run0 0 0 1 8 (109242110007976) false).map Grid.toRows)
private def box12133_13_gram51_left : Option (Grid 12) := box12133_13_gram51_leftRows.map Grid.ofRows
private theorem box12133_13_gram51_left_eq : splitChild? row12133Orientation.signs box12133_13_gram51_run0 0 0 1 8 (109242110007976) false = box12133_13_gram51_left := by decide +kernel

private def box12133_13_gram51_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram51_run0 0 0 1 8 (109242110007976) true).map Grid.toRows)
private def box12133_13_gram51_right : Option (Grid 12) := box12133_13_gram51_rightRows.map Grid.ofRows
private theorem box12133_13_gram51_right_eq : splitChild? row12133Orientation.signs box12133_13_gram51_run0 0 0 1 8 (109242110007976) true = box12133_13_gram51_right := by decide +kernel

private def box12133_13_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram51_left.bind (run row12133Orientation.signs 29 0xb13232b1b2a1b32132402130321021ba42b8ba85a285b2a1ba81b58082404210b398b198ba85a2859384b084824342a143814081a84180312130))).map Grid.toRows)
private def box12133_13_gram52_run0 : Option (Grid 12) := box12133_13_gram52_run0Rows.map Grid.ofRows
private theorem box12133_13_gram52_run0_eq : (box12133_13_gram51_left.bind (run row12133Orientation.signs 29 0xb13232b1b2a1b32132402130321021ba42b8ba85a285b2a1ba81b58082404210b398b198ba85a2859384b084824342a143814081a84180312130)) = box12133_13_gram52_run0 := by decide +kernel

private theorem box12133_13_gram52_run : box12133_13_gram51_left.bind (run row12133Orientation.signs 29 0xb13232b1b2a1b32132402130321021ba42b8ba85a285b2a1ba81b58082404210b398b198ba85a2859384b084824342a143814081a84180312130) = box12133_13_gram52_run0 :=
  box12133_13_gram52_run0_eq

def box12133_13_gram52 : Tree 12 := .close 29 0xb13232b1b2a1b32132402130321021ba42b8ba85a285b2a1ba81b58082404210b398b198ba85a2859384b084824342a143814081a84180312130
private theorem box12133_13_gram52_checked : box12133_13_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram51_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram52_run (by decide +kernel)

private def box12133_13_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram51_right.bind (run row12133Orientation.signs 26 0xb13232b1b2a1b3212130321021bab398ba85a2858243b5a1ba813240421051b8b198ba8593849184938143814081a84180312130))).map Grid.toRows)
private def box12133_13_gram53_run0 : Option (Grid 12) := box12133_13_gram53_run0Rows.map Grid.ofRows
private theorem box12133_13_gram53_run0_eq : (box12133_13_gram51_right.bind (run row12133Orientation.signs 26 0xb13232b1b2a1b3212130321021bab398ba85a2858243b5a1ba813240421051b8b198ba8593849184938143814081a84180312130)) = box12133_13_gram53_run0 := by decide +kernel

private theorem box12133_13_gram53_run : box12133_13_gram51_right.bind (run row12133Orientation.signs 26 0xb13232b1b2a1b3212130321021bab398ba85a2858243b5a1ba813240421051b8b198ba8593849184938143814081a84180312130) = box12133_13_gram53_run0 :=
  box12133_13_gram53_run0_eq

def box12133_13_gram53 : Tree 12 := .close 26 0xb13232b1b2a1b3212130321021bab398ba85a2858243b5a1ba813240421051b8b198ba8593849184938143814081a84180312130
private theorem box12133_13_gram53_checked : box12133_13_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram51_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram53_run (by decide +kernel)

def box12133_13_gram51 : Tree 12 := .split 9 0x324042102130324042a121303240421042a1 1 8 (109242110007976) box12133_13_gram52 box12133_13_gram53
private theorem box12133_13_gram51_checked : box12133_13_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram50_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram51_run box12133_13_gram51_left_eq box12133_13_gram51_right_eq box12133_13_gram52_checked box12133_13_gram53_checked

private def box12133_13_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram50_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421042a151a4a041))).map Grid.toRows)
private def box12133_13_gram54_run0 : Option (Grid 12) := box12133_13_gram54_run0Rows.map Grid.ofRows
private theorem box12133_13_gram54_run0_eq : (box12133_13_gram50_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421042a151a4a041)) = box12133_13_gram54_run0 := by decide +kernel

private theorem box12133_13_gram54_run : box12133_13_gram50_right.bind (run row12133Orientation.signs 9 0x3240421042a121303240421042a151a4a041) = box12133_13_gram54_run0 :=
  box12133_13_gram54_run0_eq

private def box12133_13_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram54_run0 0 0 1 8 (109242110007976) false).map Grid.toRows)
private def box12133_13_gram54_left : Option (Grid 12) := box12133_13_gram54_leftRows.map Grid.ofRows
private theorem box12133_13_gram54_left_eq : splitChild? row12133Orientation.signs box12133_13_gram54_run0 0 0 1 8 (109242110007976) false = box12133_13_gram54_left := by decide +kernel

private def box12133_13_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram54_run0 0 0 1 8 (109242110007976) true).map Grid.toRows)
private def box12133_13_gram54_right : Option (Grid 12) := box12133_13_gram54_rightRows.map Grid.ofRows
private theorem box12133_13_gram54_right_eq : splitChild? row12133Orientation.signs box12133_13_gram54_run0 0 0 1 8 (109242110007976) true = box12133_13_gram54_right := by decide +kernel

private def box12133_13_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram54_left.bind (run row12133Orientation.signs 27 0x312032b421a442b3b43242a12130321021baba85a285ba81b580a84082404210b398b1989384b08442a14381a0814081a84180312130))).map Grid.toRows)
private def box12133_13_gram55_run0 : Option (Grid 12) := box12133_13_gram55_run0Rows.map Grid.ofRows
private theorem box12133_13_gram55_run0_eq : (box12133_13_gram54_left.bind (run row12133Orientation.signs 27 0x312032b421a442b3b43242a12130321021baba85a285ba81b580a84082404210b398b1989384b08442a14381a0814081a84180312130)) = box12133_13_gram55_run0 := by decide +kernel

private theorem box12133_13_gram55_run : box12133_13_gram54_left.bind (run row12133Orientation.signs 27 0x312032b421a442b3b43242a12130321021baba85a285ba81b580a84082404210b398b1989384b08442a14381a0814081a84180312130) = box12133_13_gram55_run0 :=
  box12133_13_gram55_run0_eq

def box12133_13_gram55 : Tree 12 := .close 27 0x312032b421a442b3b43242a12130321021baba85a285ba81b580a84082404210b398b1989384b08442a14381a0814081a84180312130
private theorem box12133_13_gram55_checked : box12133_13_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram54_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram55_run (by decide +kernel)

private def box12133_13_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram54_right.bind (run row12133Orientation.signs 27 0xba212130321021baba85a2858243b5a13240421042a5ba85a840213054b8b5a1ba81a0413240421051b8b198ba8543814081a8418031))).map Grid.toRows)
private def box12133_13_gram56_run0 : Option (Grid 12) := box12133_13_gram56_run0Rows.map Grid.ofRows
private theorem box12133_13_gram56_run0_eq : (box12133_13_gram54_right.bind (run row12133Orientation.signs 27 0xba212130321021baba85a2858243b5a13240421042a5ba85a840213054b8b5a1ba81a0413240421051b8b198ba8543814081a8418031)) = box12133_13_gram56_run0 := by decide +kernel

private theorem box12133_13_gram56_run : box12133_13_gram54_right.bind (run row12133Orientation.signs 27 0xba212130321021baba85a2858243b5a13240421042a5ba85a840213054b8b5a1ba81a0413240421051b8b198ba8543814081a8418031) = box12133_13_gram56_run0 :=
  box12133_13_gram56_run0_eq

def box12133_13_gram56 : Tree 12 := .close 27 0xba212130321021baba85a2858243b5a13240421042a5ba85a840213054b8b5a1ba81a0413240421051b8b198ba8543814081a8418031
private theorem box12133_13_gram56_checked : box12133_13_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram54_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram56_run (by decide +kernel)

def box12133_13_gram54 : Tree 12 := .split 9 0x3240421042a121303240421042a151a4a041 1 8 (109242110007976) box12133_13_gram55 box12133_13_gram56
private theorem box12133_13_gram54_checked : box12133_13_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram50_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram54_run box12133_13_gram54_left_eq box12133_13_gram54_right_eq box12133_13_gram55_checked box12133_13_gram56_checked

def box12133_13_gram50 : Tree 12 := .split 7 0x51a454b8b580b084b49891844381 1 10 (84331571393966) box12133_13_gram51 box12133_13_gram54
private theorem box12133_13_gram50_checked : box12133_13_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram49_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram50_run box12133_13_gram50_left_eq box12133_13_gram50_right_eq box12133_13_gram51_checked box12133_13_gram54_checked

private def box12133_13_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram49_right.bind (run row12133Orientation.signs 16 0xb062b24042a560b3b243324054b842a5b084b580421054b8b498b08443814081))).map Grid.toRows)
private def box12133_13_gram57_run0 : Option (Grid 12) := box12133_13_gram57_run0Rows.map Grid.ofRows
private theorem box12133_13_gram57_run0_eq : (box12133_13_gram49_right.bind (run row12133Orientation.signs 16 0xb062b24042a560b3b243324054b842a5b084b580421054b8b498b08443814081)) = box12133_13_gram57_run0 := by decide +kernel

private theorem box12133_13_gram57_run : box12133_13_gram49_right.bind (run row12133Orientation.signs 16 0xb062b24042a560b3b243324054b842a5b084b580421054b8b498b08443814081) = box12133_13_gram57_run0 :=
  box12133_13_gram57_run0_eq

def box12133_13_gram57 : Tree 12 := .close 16 0xb062b24042a560b3b243324054b842a5b084b580421054b8b498b08443814081
private theorem box12133_13_gram57_checked : box12133_13_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram49_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram57_run (by decide +kernel)

def box12133_13_gram49 : Tree 12 := .split 4 0xb580b08440818031 4 8 (46538611935024) box12133_13_gram50 box12133_13_gram57
private theorem box12133_13_gram49_checked : box12133_13_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram43_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram49_run box12133_13_gram49_left_eq box12133_13_gram49_right_eq box12133_13_gram50_checked box12133_13_gram57_checked

def box12133_13_gram43 : Tree 12 := .split 0 0x0 1 8 (98162346027132) box12133_13_gram44 box12133_13_gram49
private theorem box12133_13_gram43_checked : box12133_13_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram42_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram43_run box12133_13_gram43_left_eq box12133_13_gram43_right_eq box12133_13_gram44_checked box12133_13_gram49_checked

private theorem box12133_13_gram58_run : box12133_13_gram42_right.bind (run row12133Orientation.signs 0 0x0) = box12133_13_gram42_right :=
  run_from_zero row12133Orientation.signs 0 box12133_13_gram42_right

private def box12133_13_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram42_right 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box12133_13_gram58_left : Option (Grid 12) := box12133_13_gram58_leftRows.map Grid.ofRows
private theorem box12133_13_gram58_left_eq : splitChild? row12133Orientation.signs box12133_13_gram42_right 0 0 1 8 (98162346027132) false = box12133_13_gram58_left := by decide +kernel

private def box12133_13_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram42_right 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box12133_13_gram58_right : Option (Grid 12) := box12133_13_gram58_rightRows.map Grid.ofRows
private theorem box12133_13_gram58_right_eq : splitChild? row12133Orientation.signs box12133_13_gram42_right 0 0 1 8 (98162346027132) true = box12133_13_gram58_right := by decide +kernel

private def box12133_13_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram58_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031))).map Grid.toRows)
private def box12133_13_gram59_run0 : Option (Grid 12) := box12133_13_gram59_run0Rows.map Grid.ofRows
private theorem box12133_13_gram59_run0_eq : (box12133_13_gram58_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031)) = box12133_13_gram59_run0 := by decide +kernel

private theorem box12133_13_gram59_run : box12133_13_gram58_left.bind (run row12133Orientation.signs 5 0x42a0a041b19840818031) = box12133_13_gram59_run0 :=
  box12133_13_gram59_run0_eq

private def box12133_13_gram59_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram59_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram59_left : Option (Grid 12) := box12133_13_gram59_leftRows.map Grid.ofRows
private theorem box12133_13_gram59_left_eq : splitChild? row12133Orientation.signs box12133_13_gram59_run0 0 0 4 8 (46538611935024) false = box12133_13_gram59_left := by decide +kernel

private def box12133_13_gram59_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram59_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram59_right : Option (Grid 12) := box12133_13_gram59_rightRows.map Grid.ofRows
private theorem box12133_13_gram59_right_eq : splitChild? row12133Orientation.signs box12133_13_gram59_run0 0 0 4 8 (46538611935024) true = box12133_13_gram59_right := by decide +kernel

private def box12133_13_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram59_left.bind (run row12133Orientation.signs 5 0xb580b184b084b4984381))).map Grid.toRows)
private def box12133_13_gram60_run0 : Option (Grid 12) := box12133_13_gram60_run0Rows.map Grid.ofRows
private theorem box12133_13_gram60_run0_eq : (box12133_13_gram59_left.bind (run row12133Orientation.signs 5 0xb580b184b084b4984381)) = box12133_13_gram60_run0 := by decide +kernel

private theorem box12133_13_gram60_run : box12133_13_gram59_left.bind (run row12133Orientation.signs 5 0xb580b184b084b4984381) = box12133_13_gram60_run0 :=
  box12133_13_gram60_run0_eq

private def box12133_13_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram60_run0 0 0 1 10 (106991283110622) false).map Grid.toRows)
private def box12133_13_gram60_left : Option (Grid 12) := box12133_13_gram60_leftRows.map Grid.ofRows
private theorem box12133_13_gram60_left_eq : splitChild? row12133Orientation.signs box12133_13_gram60_run0 0 0 1 10 (106991283110622) false = box12133_13_gram60_left := by decide +kernel

private def box12133_13_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram60_run0 0 0 1 10 (106991283110622) true).map Grid.toRows)
private def box12133_13_gram60_right : Option (Grid 12) := box12133_13_gram60_rightRows.map Grid.ofRows
private theorem box12133_13_gram60_right_eq : splitChild? row12133Orientation.signs box12133_13_gram60_run0 0 0 1 10 (106991283110622) true = box12133_13_gram60_right := by decide +kernel

private def box12133_13_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram60_left.bind (run row12133Orientation.signs 28 0x42a132402130a28542a1824032402130a28542a182403240213042a14210a28582403240213042103240213042a0a84032404210a841a041))).map Grid.toRows)
private def box12133_13_gram61_run0 : Option (Grid 12) := box12133_13_gram61_run0Rows.map Grid.ofRows
private theorem box12133_13_gram61_run0_eq : (box12133_13_gram60_left.bind (run row12133Orientation.signs 28 0x42a132402130a28542a1824032402130a28542a182403240213042a14210a28582403240213042103240213042a0a84032404210a841a041)) = box12133_13_gram61_run0 := by decide +kernel

private theorem box12133_13_gram61_run : box12133_13_gram60_left.bind (run row12133Orientation.signs 28 0x42a132402130a28542a1824032402130a28542a182403240213042a14210a28582403240213042103240213042a0a84032404210a841a041) = box12133_13_gram61_run0 :=
  box12133_13_gram61_run0_eq

private def box12133_13_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram61_run0 0 0 1 8 (87082582046288) false).map Grid.toRows)
private def box12133_13_gram61_left : Option (Grid 12) := box12133_13_gram61_leftRows.map Grid.ofRows
private theorem box12133_13_gram61_left_eq : splitChild? row12133Orientation.signs box12133_13_gram61_run0 0 0 1 8 (87082582046288) false = box12133_13_gram61_left := by decide +kernel

private def box12133_13_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram61_run0 0 0 1 8 (87082582046288) true).map Grid.toRows)
private def box12133_13_gram61_right : Option (Grid 12) := box12133_13_gram61_rightRows.map Grid.ofRows
private theorem box12133_13_gram61_right_eq : splitChild? row12133Orientation.signs box12133_13_gram61_run0 0 0 1 8 (87082582046288) true = box12133_13_gram61_right := by decide +kernel

private def box12133_13_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram61_left.bind (run row12133Orientation.signs 21 0xb062b042b4326032b2a142a1ba812130321021bab198ba85a2859184b084ba814081a841803182402130))).map Grid.toRows)
private def box12133_13_gram62_run0 : Option (Grid 12) := box12133_13_gram62_run0Rows.map Grid.ofRows
private theorem box12133_13_gram62_run0_eq : (box12133_13_gram61_left.bind (run row12133Orientation.signs 21 0xb062b042b4326032b2a142a1ba812130321021bab198ba85a2859184b084ba814081a841803182402130)) = box12133_13_gram62_run0 := by decide +kernel

private theorem box12133_13_gram62_run : box12133_13_gram61_left.bind (run row12133Orientation.signs 21 0xb062b042b4326032b2a142a1ba812130321021bab198ba85a2859184b084ba814081a841803182402130) = box12133_13_gram62_run0 :=
  box12133_13_gram62_run0_eq

def box12133_13_gram62 : Tree 12 := .close 21 0xb062b042b4326032b2a142a1ba812130321021bab198ba85a2859184b084ba814081a841803182402130
private theorem box12133_13_gram62_checked : box12133_13_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram61_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram62_run (by decide +kernel)

private def box12133_13_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram61_right.bind (run row12133Orientation.signs 18 0x21a442b3b432b2a142a12130321021bab398b198ba85a28593849184ba814381a8418240))).map Grid.toRows)
private def box12133_13_gram63_run0 : Option (Grid 12) := box12133_13_gram63_run0Rows.map Grid.ofRows
private theorem box12133_13_gram63_run0_eq : (box12133_13_gram61_right.bind (run row12133Orientation.signs 18 0x21a442b3b432b2a142a12130321021bab398b198ba85a28593849184ba814381a8418240)) = box12133_13_gram63_run0 := by decide +kernel

private theorem box12133_13_gram63_run : box12133_13_gram61_right.bind (run row12133Orientation.signs 18 0x21a442b3b432b2a142a12130321021bab398b198ba85a28593849184ba814381a8418240) = box12133_13_gram63_run0 :=
  box12133_13_gram63_run0_eq

def box12133_13_gram63 : Tree 12 := .close 18 0x21a442b3b432b2a142a12130321021bab398b198ba85a28593849184ba814381a8418240
private theorem box12133_13_gram63_checked : box12133_13_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram61_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram63_run (by decide +kernel)

def box12133_13_gram61 : Tree 12 := .split 28 0x42a132402130a28542a1824032402130a28542a182403240213042a14210a28582403240213042103240213042a0a84032404210a841a041 1 8 (87082582046288) box12133_13_gram62 box12133_13_gram63
private theorem box12133_13_gram61_checked : box12133_13_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram60_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram61_run box12133_13_gram61_left_eq box12133_13_gram61_right_eq box12133_13_gram62_checked box12133_13_gram63_checked

private def box12133_13_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram60_right.bind (run row12133Orientation.signs 6 0x213042a03240421091a4a041))).map Grid.toRows)
private def box12133_13_gram64_run0 : Option (Grid 12) := box12133_13_gram64_run0Rows.map Grid.ofRows
private theorem box12133_13_gram64_run0_eq : (box12133_13_gram60_right.bind (run row12133Orientation.signs 6 0x213042a03240421091a4a041)) = box12133_13_gram64_run0 := by decide +kernel

private theorem box12133_13_gram64_run : box12133_13_gram60_right.bind (run row12133Orientation.signs 6 0x213042a03240421091a4a041) = box12133_13_gram64_run0 :=
  box12133_13_gram64_run0_eq

private def box12133_13_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram64_run0 0 0 1 8 (87082582046288) false).map Grid.toRows)
private def box12133_13_gram64_left : Option (Grid 12) := box12133_13_gram64_leftRows.map Grid.ofRows
private theorem box12133_13_gram64_left_eq : splitChild? row12133Orientation.signs box12133_13_gram64_run0 0 0 1 8 (87082582046288) false = box12133_13_gram64_left := by decide +kernel

private def box12133_13_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram64_run0 0 0 1 8 (87082582046288) true).map Grid.toRows)
private def box12133_13_gram64_right : Option (Grid 12) := box12133_13_gram64_rightRows.map Grid.ofRows
private theorem box12133_13_gram64_right_eq : splitChild? row12133Orientation.signs box12133_13_gram64_run0 0 0 1 8 (87082582046288) true = box12133_13_gram64_right := by decide +kernel

private def box12133_13_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram64_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a840824050a8b1989184b0844081a8418031))).map Grid.toRows)
private def box12133_13_gram65_run0 : Option (Grid 12) := box12133_13_gram65_run0Rows.map Grid.ofRows
private theorem box12133_13_gram65_run0_eq : (box12133_13_gram64_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a840824050a8b1989184b0844081a8418031)) = box12133_13_gram65_run0 := by decide +kernel

private theorem box12133_13_gram65_run : box12133_13_gram64_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a840824050a8b1989184b0844081a8418031) = box12133_13_gram65_run0 :=
  box12133_13_gram65_run0_eq

def box12133_13_gram65 : Tree 12 := .close 17 0xba212130321021baba85a285ba81b580a840824050a8b1989184b0844081a8418031
private theorem box12133_13_gram65_checked : box12133_13_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram64_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram65_run (by decide +kernel)

private def box12133_13_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram64_right.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285ba81b580a840824050a8b1989184b084a0814081a84180314210))).map Grid.toRows)
private def box12133_13_gram66_run0 : Option (Grid 12) := box12133_13_gram66_run0Rows.map Grid.ofRows
private theorem box12133_13_gram66_run0_eq : (box12133_13_gram64_right.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285ba81b580a840824050a8b1989184b084a0814081a84180314210)) = box12133_13_gram66_run0 := by decide +kernel

private theorem box12133_13_gram66_run : box12133_13_gram64_right.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285ba81b580a840824050a8b1989184b084a0814081a84180314210) = box12133_13_gram66_run0 :=
  box12133_13_gram66_run0_eq

def box12133_13_gram66 : Tree 12 := .close 19 0xba212130321021baba85a285ba81b580a840824050a8b1989184b084a0814081a84180314210
private theorem box12133_13_gram66_checked : box12133_13_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram64_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram66_run (by decide +kernel)

def box12133_13_gram64 : Tree 12 := .split 6 0x213042a03240421091a4a041 1 8 (87082582046288) box12133_13_gram65 box12133_13_gram66
private theorem box12133_13_gram64_checked : box12133_13_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram60_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram64_run box12133_13_gram64_left_eq box12133_13_gram64_right_eq box12133_13_gram65_checked box12133_13_gram66_checked

def box12133_13_gram60 : Tree 12 := .split 5 0xb580b184b084b4984381 1 10 (106991283110622) box12133_13_gram61 box12133_13_gram64
private theorem box12133_13_gram60_checked : box12133_13_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram59_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram60_run box12133_13_gram60_left_eq box12133_13_gram60_right_eq box12133_13_gram61_checked box12133_13_gram64_checked

private def box12133_13_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram59_right.bind (run row12133Orientation.signs 20 0x821082a521a551a4a2b1213054b8ba85b184b580ba40a84032404210b498b084ba8143814081a841))).map Grid.toRows)
private def box12133_13_gram67_run0 : Option (Grid 12) := box12133_13_gram67_run0Rows.map Grid.ofRows
private theorem box12133_13_gram67_run0_eq : (box12133_13_gram59_right.bind (run row12133Orientation.signs 20 0x821082a521a551a4a2b1213054b8ba85b184b580ba40a84032404210b498b084ba8143814081a841)) = box12133_13_gram67_run0 := by decide +kernel

private theorem box12133_13_gram67_run : box12133_13_gram59_right.bind (run row12133Orientation.signs 20 0x821082a521a551a4a2b1213054b8ba85b184b580ba40a84032404210b498b084ba8143814081a841) = box12133_13_gram67_run0 :=
  box12133_13_gram67_run0_eq

def box12133_13_gram67 : Tree 12 := .close 20 0x821082a521a551a4a2b1213054b8ba85b184b580ba40a84032404210b498b084ba8143814081a841
private theorem box12133_13_gram67_checked : box12133_13_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram59_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram67_run (by decide +kernel)

def box12133_13_gram59 : Tree 12 := .split 5 0x42a0a041b19840818031 4 8 (46538611935024) box12133_13_gram60 box12133_13_gram67
private theorem box12133_13_gram59_checked : box12133_13_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram58_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram59_run box12133_13_gram59_left_eq box12133_13_gram59_right_eq box12133_13_gram60_checked box12133_13_gram67_checked

private def box12133_13_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram58_right.bind (run row12133Orientation.signs 4 0xb580b08440818031))).map Grid.toRows)
private def box12133_13_gram68_run0 : Option (Grid 12) := box12133_13_gram68_run0Rows.map Grid.ofRows
private theorem box12133_13_gram68_run0_eq : (box12133_13_gram58_right.bind (run row12133Orientation.signs 4 0xb580b08440818031)) = box12133_13_gram68_run0 := by decide +kernel

private theorem box12133_13_gram68_run : box12133_13_gram58_right.bind (run row12133Orientation.signs 4 0xb580b08440818031) = box12133_13_gram68_run0 :=
  box12133_13_gram68_run0_eq

private def box12133_13_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram68_run0 0 0 4 8 (46538611935024) false).map Grid.toRows)
private def box12133_13_gram68_left : Option (Grid 12) := box12133_13_gram68_leftRows.map Grid.ofRows
private theorem box12133_13_gram68_left_eq : splitChild? row12133Orientation.signs box12133_13_gram68_run0 0 0 4 8 (46538611935024) false = box12133_13_gram68_left := by decide +kernel

private def box12133_13_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram68_run0 0 0 4 8 (46538611935024) true).map Grid.toRows)
private def box12133_13_gram68_right : Option (Grid 12) := box12133_13_gram68_rightRows.map Grid.ofRows
private theorem box12133_13_gram68_right_eq : splitChild? row12133Orientation.signs box12133_13_gram68_run0 0 0 4 8 (46538611935024) true = box12133_13_gram68_right := by decide +kernel

private def box12133_13_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram68_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084))).map Grid.toRows)
private def box12133_13_gram69_run0 : Option (Grid 12) := box12133_13_gram69_run0Rows.map Grid.ofRows
private theorem box12133_13_gram69_run0_eq : (box12133_13_gram68_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084)) = box12133_13_gram69_run0 := by decide +kernel

private theorem box12133_13_gram69_run : box12133_13_gram68_left.bind (run row12133Orientation.signs 9 0x51a454b8b580b0849031b498938491849084) = box12133_13_gram69_run0 :=
  box12133_13_gram69_run0_eq

private def box12133_13_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram69_run0 0 0 1 10 (106991283110622) false).map Grid.toRows)
private def box12133_13_gram69_left : Option (Grid 12) := box12133_13_gram69_leftRows.map Grid.ofRows
private theorem box12133_13_gram69_left_eq : splitChild? row12133Orientation.signs box12133_13_gram69_run0 0 0 1 10 (106991283110622) false = box12133_13_gram69_left := by decide +kernel

private def box12133_13_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram69_run0 0 0 1 10 (106991283110622) true).map Grid.toRows)
private def box12133_13_gram69_right : Option (Grid 12) := box12133_13_gram69_rightRows.map Grid.ofRows
private theorem box12133_13_gram69_right_eq : splitChild? row12133Orientation.signs box12133_13_gram69_run0 0 0 1 10 (106991283110622) true = box12133_13_gram69_right := by decide +kernel

private def box12133_13_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram69_left.bind (run row12133Orientation.signs 3 0x51a942a1a941))).map Grid.toRows)
private def box12133_13_gram70_run0 : Option (Grid 12) := box12133_13_gram70_run0Rows.map Grid.ofRows
private theorem box12133_13_gram70_run0_eq : (box12133_13_gram69_left.bind (run row12133Orientation.signs 3 0x51a942a1a941)) = box12133_13_gram70_run0 := by decide +kernel

private theorem box12133_13_gram70_run : box12133_13_gram69_left.bind (run row12133Orientation.signs 3 0x51a942a1a941) = box12133_13_gram70_run0 :=
  box12133_13_gram70_run0_eq

private def box12133_13_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram70_run0 0 0 1 8 (109242110007976) false).map Grid.toRows)
private def box12133_13_gram70_left : Option (Grid 12) := box12133_13_gram70_leftRows.map Grid.ofRows
private theorem box12133_13_gram70_left_eq : splitChild? row12133Orientation.signs box12133_13_gram70_run0 0 0 1 8 (109242110007976) false = box12133_13_gram70_left := by decide +kernel

private def box12133_13_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram70_run0 0 0 1 8 (109242110007976) true).map Grid.toRows)
private def box12133_13_gram70_right : Option (Grid 12) := box12133_13_gram70_rightRows.map Grid.ofRows
private theorem box12133_13_gram70_right_eq : splitChild? row12133Orientation.signs box12133_13_gram70_run0 0 0 1 8 (109242110007976) true = box12133_13_gram70_right := by decide +kernel

private def box12133_13_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram70_left.bind (run row12133Orientation.signs 30 0xba212130321021baba85a285b5a18240421042a5ba8551a4b5a1a840213054b8ba85b5a1ba81a0413240421051b8b198ba854381a0814081a8418031))).map Grid.toRows)
private def box12133_13_gram71_run0 : Option (Grid 12) := box12133_13_gram71_run0Rows.map Grid.ofRows
private theorem box12133_13_gram71_run0_eq : (box12133_13_gram70_left.bind (run row12133Orientation.signs 30 0xba212130321021baba85a285b5a18240421042a5ba8551a4b5a1a840213054b8ba85b5a1ba81a0413240421051b8b198ba854381a0814081a8418031)) = box12133_13_gram71_run0 := by decide +kernel

private theorem box12133_13_gram71_run : box12133_13_gram70_left.bind (run row12133Orientation.signs 30 0xba212130321021baba85a285b5a18240421042a5ba8551a4b5a1a840213054b8ba85b5a1ba81a0413240421051b8b198ba854381a0814081a8418031) = box12133_13_gram71_run0 :=
  box12133_13_gram71_run0_eq

def box12133_13_gram71 : Tree 12 := .close 30 0xba212130321021baba85a285b5a18240421042a5ba8551a4b5a1a840213054b8ba85b5a1ba81a0413240421051b8b198ba854381a0814081a8418031
private theorem box12133_13_gram71_checked : box12133_13_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram70_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram71_run (by decide +kernel)

private def box12133_13_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram70_right.bind (run row12133Orientation.signs 31 0x218021308210321021ba82a5a285a2b0824042a5b052b5a1b2a150a954b8ba85b5a1ba81a941a041421051b8b198b0985098ba85918490814081a8418031))).map Grid.toRows)
private def box12133_13_gram72_run0 : Option (Grid 12) := box12133_13_gram72_run0Rows.map Grid.ofRows
private theorem box12133_13_gram72_run0_eq : (box12133_13_gram70_right.bind (run row12133Orientation.signs 31 0x218021308210321021ba82a5a285a2b0824042a5b052b5a1b2a150a954b8ba85b5a1ba81a941a041421051b8b198b0985098ba85918490814081a8418031)) = box12133_13_gram72_run0 := by decide +kernel

private theorem box12133_13_gram72_run : box12133_13_gram70_right.bind (run row12133Orientation.signs 31 0x218021308210321021ba82a5a285a2b0824042a5b052b5a1b2a150a954b8ba85b5a1ba81a941a041421051b8b198b0985098ba85918490814081a8418031) = box12133_13_gram72_run0 :=
  box12133_13_gram72_run0_eq

def box12133_13_gram72 : Tree 12 := .close 31 0x218021308210321021ba82a5a285a2b0824042a5b052b5a1b2a150a954b8ba85b5a1ba81a941a041421051b8b198b0985098ba85918490814081a8418031
private theorem box12133_13_gram72_checked : box12133_13_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram70_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram72_run (by decide +kernel)

def box12133_13_gram70 : Tree 12 := .split 3 0x51a942a1a941 1 8 (109242110007976) box12133_13_gram71 box12133_13_gram72
private theorem box12133_13_gram70_checked : box12133_13_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram69_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram70_run box12133_13_gram70_left_eq box12133_13_gram70_right_eq box12133_13_gram71_checked box12133_13_gram72_checked

private def box12133_13_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram69_right.bind (run row12133Orientation.signs 12 0x42a551a454b8b58050a9b0989081a94191a4a081a841a041))).map Grid.toRows)
private def box12133_13_gram73_run0 : Option (Grid 12) := box12133_13_gram73_run0Rows.map Grid.ofRows
private theorem box12133_13_gram73_run0_eq : (box12133_13_gram69_right.bind (run row12133Orientation.signs 12 0x42a551a454b8b58050a9b0989081a94191a4a081a841a041)) = box12133_13_gram73_run0 := by decide +kernel

private theorem box12133_13_gram73_run : box12133_13_gram69_right.bind (run row12133Orientation.signs 12 0x42a551a454b8b58050a9b0989081a94191a4a081a841a041) = box12133_13_gram73_run0 :=
  box12133_13_gram73_run0_eq

private def box12133_13_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram73_run0 0 0 1 8 (109242110007976) false).map Grid.toRows)
private def box12133_13_gram73_left : Option (Grid 12) := box12133_13_gram73_leftRows.map Grid.ofRows
private theorem box12133_13_gram73_left_eq : splitChild? row12133Orientation.signs box12133_13_gram73_run0 0 0 1 8 (109242110007976) false = box12133_13_gram73_left := by decide +kernel

private def box12133_13_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram73_run0 0 0 1 8 (109242110007976) true).map Grid.toRows)
private def box12133_13_gram73_right : Option (Grid 12) := box12133_13_gram73_rightRows.map Grid.ofRows
private theorem box12133_13_gram73_right_eq : splitChild? row12133Orientation.signs box12133_13_gram73_run0 0 0 1 8 (109242110007976) true = box12133_13_gram73_right := by decide +kernel

private def box12133_13_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram73_left.bind (run row12133Orientation.signs 26 0xb052b5a1b2a12130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b198b09850989084a08190814081a8418031))).map Grid.toRows)
private def box12133_13_gram74_run0 : Option (Grid 12) := box12133_13_gram74_run0Rows.map Grid.ofRows
private theorem box12133_13_gram74_run0_eq : (box12133_13_gram73_left.bind (run row12133Orientation.signs 26 0xb052b5a1b2a12130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b198b09850989084a08190814081a8418031)) = box12133_13_gram74_run0 := by decide +kernel

private theorem box12133_13_gram74_run : box12133_13_gram73_left.bind (run row12133Orientation.signs 26 0xb052b5a1b2a12130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b198b09850989084a08190814081a8418031) = box12133_13_gram74_run0 :=
  box12133_13_gram74_run0_eq

def box12133_13_gram74 : Tree 12 := .close 26 0xb052b5a1b2a12130321021ba50a9ba85a285ba81a041b580a8408240421050a951b8b198b09850989084a08190814081a8418031
private theorem box12133_13_gram74_checked : box12133_13_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram73_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram74_run (by decide +kernel)

private def box12133_13_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram73_right.bind (run row12133Orientation.signs 15 0x90b8b052b5a1b2a1ba8150a951b8b1985098ba859184a0819081a8418031))).map Grid.toRows)
private def box12133_13_gram75_run0 : Option (Grid 12) := box12133_13_gram75_run0Rows.map Grid.ofRows
private theorem box12133_13_gram75_run0_eq : (box12133_13_gram73_right.bind (run row12133Orientation.signs 15 0x90b8b052b5a1b2a1ba8150a951b8b1985098ba859184a0819081a8418031)) = box12133_13_gram75_run0 := by decide +kernel

private theorem box12133_13_gram75_run : box12133_13_gram73_right.bind (run row12133Orientation.signs 15 0x90b8b052b5a1b2a1ba8150a951b8b1985098ba859184a0819081a8418031) = box12133_13_gram75_run0 :=
  box12133_13_gram75_run0_eq

def box12133_13_gram75 : Tree 12 := .close 15 0x90b8b052b5a1b2a1ba8150a951b8b1985098ba859184a0819081a8418031
private theorem box12133_13_gram75_checked : box12133_13_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram73_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram75_run (by decide +kernel)

def box12133_13_gram73 : Tree 12 := .split 12 0x42a551a454b8b58050a9b0989081a94191a4a081a841a041 1 8 (109242110007976) box12133_13_gram74 box12133_13_gram75
private theorem box12133_13_gram73_checked : box12133_13_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram69_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram73_run box12133_13_gram73_left_eq box12133_13_gram73_right_eq box12133_13_gram74_checked box12133_13_gram75_checked

def box12133_13_gram69 : Tree 12 := .split 9 0x51a454b8b580b0849031b498938491849084 1 10 (106991283110622) box12133_13_gram70 box12133_13_gram73
private theorem box12133_13_gram69_checked : box12133_13_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram68_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram69_run box12133_13_gram69_left_eq box12133_13_gram69_right_eq box12133_13_gram70_checked box12133_13_gram73_checked

private def box12133_13_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram68_right.bind (run row12133Orientation.signs 16 0xb062b24042a560b3b243324054b842a5b084b580421054b8b498b08443814081))).map Grid.toRows)
private def box12133_13_gram76_run0 : Option (Grid 12) := box12133_13_gram76_run0Rows.map Grid.ofRows
private theorem box12133_13_gram76_run0_eq : (box12133_13_gram68_right.bind (run row12133Orientation.signs 16 0xb062b24042a560b3b243324054b842a5b084b580421054b8b498b08443814081)) = box12133_13_gram76_run0 := by decide +kernel

private theorem box12133_13_gram76_run : box12133_13_gram68_right.bind (run row12133Orientation.signs 16 0xb062b24042a560b3b243324054b842a5b084b580421054b8b498b08443814081) = box12133_13_gram76_run0 :=
  box12133_13_gram76_run0_eq

def box12133_13_gram76 : Tree 12 := .close 16 0xb062b24042a560b3b243324054b842a5b084b580421054b8b498b08443814081
private theorem box12133_13_gram76_checked : box12133_13_gram76.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram68_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram76_run (by decide +kernel)

def box12133_13_gram68 : Tree 12 := .split 4 0xb580b08440818031 4 8 (46538611935024) box12133_13_gram69 box12133_13_gram76
private theorem box12133_13_gram68_checked : box12133_13_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram58_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram68_run box12133_13_gram68_left_eq box12133_13_gram68_right_eq box12133_13_gram69_checked box12133_13_gram76_checked

def box12133_13_gram58 : Tree 12 := .split 0 0x0 1 8 (98162346027132) box12133_13_gram59 box12133_13_gram68
private theorem box12133_13_gram58_checked : box12133_13_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram42_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram58_run box12133_13_gram58_left_eq box12133_13_gram58_right_eq box12133_13_gram59_checked box12133_13_gram68_checked

def box12133_13_gram42 : Tree 12 := .split 1 0xb498 1 10 (95661427252294) box12133_13_gram43 box12133_13_gram58
private theorem box12133_13_gram42_checked : box12133_13_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram41_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram42_run box12133_13_gram42_left_eq box12133_13_gram42_right_eq box12133_13_gram43_checked box12133_13_gram58_checked

private def box12133_13_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184))).map Grid.toRows)
private def box12133_13_gram77_run0 : Option (Grid 12) := box12133_13_gram77_run0Rows.map Grid.ofRows
private theorem box12133_13_gram77_run0_eq : (box12133_13_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184)) = box12133_13_gram77_run0 := by decide +kernel

private theorem box12133_13_gram77_run : box12133_13_gram41_right.bind (run row12133Orientation.signs 3 0x9041b4989184) = box12133_13_gram77_run0 :=
  box12133_13_gram77_run0_eq

private def box12133_13_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram77_run0 0 0 1 10 (95661427252294) false).map Grid.toRows)
private def box12133_13_gram77_left : Option (Grid 12) := box12133_13_gram77_leftRows.map Grid.ofRows
private theorem box12133_13_gram77_left_eq : splitChild? row12133Orientation.signs box12133_13_gram77_run0 0 0 1 10 (95661427252294) false = box12133_13_gram77_left := by decide +kernel

private def box12133_13_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram77_run0 0 0 1 10 (95661427252294) true).map Grid.toRows)
private def box12133_13_gram77_right : Option (Grid 12) := box12133_13_gram77_rightRows.map Grid.ofRows
private theorem box12133_13_gram77_right_eq : splitChild? row12133Orientation.signs box12133_13_gram77_run0 0 0 1 10 (95661427252294) true = box12133_13_gram77_right := by decide +kernel

private def box12133_13_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram77_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_13_gram78_run0 : Option (Grid 12) := box12133_13_gram78_run0Rows.map Grid.ofRows
private theorem box12133_13_gram78_run0_eq : (box12133_13_gram77_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_13_gram78_run0 := by decide +kernel

private theorem box12133_13_gram78_run : box12133_13_gram77_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_13_gram78_run0 :=
  box12133_13_gram78_run0_eq

private def box12133_13_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram78_run0 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box12133_13_gram78_left : Option (Grid 12) := box12133_13_gram78_leftRows.map Grid.ofRows
private theorem box12133_13_gram78_left_eq : splitChild? row12133Orientation.signs box12133_13_gram78_run0 0 0 1 8 (98162346027132) false = box12133_13_gram78_left := by decide +kernel

private def box12133_13_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram78_run0 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box12133_13_gram78_right : Option (Grid 12) := box12133_13_gram78_rightRows.map Grid.ofRows
private theorem box12133_13_gram78_right_eq : splitChild? row12133Orientation.signs box12133_13_gram78_run0 0 0 1 8 (98162346027132) true = box12133_13_gram78_right := by decide +kernel

private def box12133_13_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram78_left.bind (run row12133Orientation.signs 23 0xb21021b772b6b276b06272b1b240213060b3b243b73142a0324043104210b1989184b0844381a0814081a8418031))).map Grid.toRows)
private def box12133_13_gram79_run0 : Option (Grid 12) := box12133_13_gram79_run0Rows.map Grid.ofRows
private theorem box12133_13_gram79_run0_eq : (box12133_13_gram78_left.bind (run row12133Orientation.signs 23 0xb21021b772b6b276b06272b1b240213060b3b243b73142a0324043104210b1989184b0844381a0814081a8418031)) = box12133_13_gram79_run0 := by decide +kernel

private theorem box12133_13_gram79_run : box12133_13_gram78_left.bind (run row12133Orientation.signs 23 0xb21021b772b6b276b06272b1b240213060b3b243b73142a0324043104210b1989184b0844381a0814081a8418031) = box12133_13_gram79_run0 :=
  box12133_13_gram79_run0_eq

def box12133_13_gram79 : Tree 12 := .close 23 0xb21021b772b6b276b06272b1b240213060b3b243b73142a0324043104210b1989184b0844381a0814081a8418031
private theorem box12133_13_gram79_checked : box12133_13_gram79.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram78_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram79_run (by decide +kernel)

private def box12133_13_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram78_right.bind (run row12133Orientation.signs 32 0x402142b021b0214042a5b062a2b1b2402130b243ba71ba403240421042a5ba85b052213054b8b59860b3a041b731b580958032404210b1985098ba84b084908443814081a8418031))).map Grid.toRows)
private def box12133_13_gram80_run0 : Option (Grid 12) := box12133_13_gram80_run0Rows.map Grid.ofRows
private theorem box12133_13_gram80_run0_eq : (box12133_13_gram78_right.bind (run row12133Orientation.signs 32 0x402142b021b0214042a5b062a2b1b2402130b243ba71ba403240421042a5ba85b052213054b8b59860b3a041b731b580958032404210b1985098ba84b084908443814081a8418031)) = box12133_13_gram80_run0 := by decide +kernel

private def box12133_13_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram80_run0.bind (run row12133Orientation.signs 4 0x402142b021b02140))).map Grid.toRows)
private def box12133_13_gram80_run32 : Option (Grid 12) := box12133_13_gram80_run32Rows.map Grid.ofRows
private theorem box12133_13_gram80_run32_eq : (box12133_13_gram80_run0.bind (run row12133Orientation.signs 4 0x402142b021b02140)) = box12133_13_gram80_run32 := by decide +kernel

private theorem box12133_13_gram80_run : box12133_13_gram78_right.bind (run row12133Orientation.signs 36 0x402142b021b0214042a5b062a2b1b2402130b243ba71ba403240421042a5ba85b052213054b8b59860b3a041b731b580958032404210b1985098ba84b084908443814081a8418031) = box12133_13_gram80_run32 :=
  run_from_eq row12133Orientation.signs 32 4 0x402142b021b0214042a5b062a2b1b2402130b243ba71ba403240421042a5ba85b052213054b8b59860b3a041b731b580958032404210b1985098ba84b084908443814081a8418031 box12133_13_gram80_run0_eq (box12133_13_gram80_run32_eq)

def box12133_13_gram80 : Tree 12 := .close 36 0x402142b021b0214042a5b062a2b1b2402130b243ba71ba403240421042a5ba85b052213054b8b59860b3a041b731b580958032404210b1985098ba84b084908443814081a8418031
private theorem box12133_13_gram80_checked : box12133_13_gram80.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram78_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram80_run (by decide +kernel)

def box12133_13_gram78 : Tree 12 := .split 2 0x42a1a041 1 8 (98162346027132) box12133_13_gram79 box12133_13_gram80
private theorem box12133_13_gram78_checked : box12133_13_gram78.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram77_left = true :=
  Tree.checkToFrom_split_eq box12133_13_gram78_run box12133_13_gram78_left_eq box12133_13_gram78_right_eq box12133_13_gram79_checked box12133_13_gram80_checked

private def box12133_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram77_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_13_gram81_run0 : Option (Grid 12) := box12133_13_gram81_run0Rows.map Grid.ofRows
private theorem box12133_13_gram81_run0_eq : (box12133_13_gram77_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_13_gram81_run0 := by decide +kernel

private theorem box12133_13_gram81_run : box12133_13_gram77_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_13_gram81_run0 :=
  box12133_13_gram81_run0_eq

private def box12133_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram81_run0 0 0 1 8 (98162346027132) false).map Grid.toRows)
private def box12133_13_gram81_left : Option (Grid 12) := box12133_13_gram81_leftRows.map Grid.ofRows
private theorem box12133_13_gram81_left_eq : splitChild? row12133Orientation.signs box12133_13_gram81_run0 0 0 1 8 (98162346027132) false = box12133_13_gram81_left := by decide +kernel

private def box12133_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_13_gram81_run0 0 0 1 8 (98162346027132) true).map Grid.toRows)
private def box12133_13_gram81_right : Option (Grid 12) := box12133_13_gram81_rightRows.map Grid.ofRows
private theorem box12133_13_gram81_right_eq : splitChild? row12133Orientation.signs box12133_13_gram81_run0 0 0 1 8 (98162346027132) true = box12133_13_gram81_right := by decide +kernel

private def box12133_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram81_left.bind (run row12133Orientation.signs 30 0xb120b21021a551a4b052a2b1b2712130321054b8b5985198ba85b73121a0b5809580b280ba40a840b1985098ba849184b0849084a0814081a8418031))).map Grid.toRows)
private def box12133_13_gram82_run0 : Option (Grid 12) := box12133_13_gram82_run0Rows.map Grid.ofRows
private theorem box12133_13_gram82_run0_eq : (box12133_13_gram81_left.bind (run row12133Orientation.signs 30 0xb120b21021a551a4b052a2b1b2712130321054b8b5985198ba85b73121a0b5809580b280ba40a840b1985098ba849184b0849084a0814081a8418031)) = box12133_13_gram82_run0 := by decide +kernel

private theorem box12133_13_gram82_run : box12133_13_gram81_left.bind (run row12133Orientation.signs 30 0xb120b21021a551a4b052a2b1b2712130321054b8b5985198ba85b73121a0b5809580b280ba40a840b1985098ba849184b0849084a0814081a8418031) = box12133_13_gram82_run0 :=
  box12133_13_gram82_run0_eq

def box12133_13_gram82 : Tree 12 := .close 30 0xb120b21021a551a4b052a2b1b2712130321054b8b5985198ba85b73121a0b5809580b280ba40a840b1985098ba849184b0849084a0814081a8418031
private theorem box12133_13_gram82_checked : box12133_13_gram82.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram81_left = true :=
  Tree.checkToFrom_close_eq box12133_13_gram82_run (by decide +kernel)

private def box12133_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_13_gram81_right.bind (run row12133Orientation.signs 28 0x312021a5a2b121a0ba402130a0b4b243324042a5ba8551a4b05254b8b5985198a041b58095804210b1985098b084908443814081a8418031))).map Grid.toRows)
private def box12133_13_gram83_run0 : Option (Grid 12) := box12133_13_gram83_run0Rows.map Grid.ofRows
private theorem box12133_13_gram83_run0_eq : (box12133_13_gram81_right.bind (run row12133Orientation.signs 28 0x312021a5a2b121a0ba402130a0b4b243324042a5ba8551a4b05254b8b5985198a041b58095804210b1985098b084908443814081a8418031)) = box12133_13_gram83_run0 := by decide +kernel

private theorem box12133_13_gram83_run : box12133_13_gram81_right.bind (run row12133Orientation.signs 28 0x312021a5a2b121a0ba402130a0b4b243324042a5ba8551a4b05254b8b5985198a041b58095804210b1985098b084908443814081a8418031) = box12133_13_gram83_run0 :=
  box12133_13_gram83_run0_eq

def box12133_13_gram83 : Tree 12 := .close 28 0x312021a5a2b121a0ba402130a0b4b243324042a5ba8551a4b05254b8b5985198a041b58095804210b1985098b084908443814081a8418031
private theorem box12133_13_gram83_checked : box12133_13_gram83.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram81_right = true :=
  Tree.checkToFrom_close_eq box12133_13_gram83_run (by decide +kernel)

def box12133_13_gram81 : Tree 12 := .split 1 0xa041 1 8 (98162346027132) box12133_13_gram82 box12133_13_gram83
private theorem box12133_13_gram81_checked : box12133_13_gram81.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram77_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram81_run box12133_13_gram81_left_eq box12133_13_gram81_right_eq box12133_13_gram82_checked box12133_13_gram83_checked

def box12133_13_gram77 : Tree 12 := .split 3 0x9041b4989184 1 10 (95661427252294) box12133_13_gram78 box12133_13_gram81
private theorem box12133_13_gram77_checked : box12133_13_gram77.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram41_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram77_run box12133_13_gram77_left_eq box12133_13_gram77_right_eq box12133_13_gram78_checked box12133_13_gram81_checked

def box12133_13_gram41 : Tree 12 := .split 0 0x0 4 8 (65394931767721) box12133_13_gram42 box12133_13_gram77
theorem box12133_13_gram41_checked : box12133_13_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_13_gram29_right = true :=
  Tree.checkToFrom_split_eq box12133_13_gram41_run box12133_13_gram41_left_eq box12133_13_gram41_right_eq box12133_13_gram42_checked box12133_13_gram77_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
