module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box08.Bounds

/-! # Gram checks for row 12133 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12133_8_gram39_run : box12133_8_gram29_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram29_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram29_right

private def box12133_8_gram39_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram29_right 0 0 4 8 (60686629454510) false).map Grid.toRows)
private def box12133_8_gram39_left : Option (Grid 12) := box12133_8_gram39_leftRows.map Grid.ofRows
private theorem box12133_8_gram39_left_eq : splitChild? row12133Orientation.signs box12133_8_gram29_right 0 0 4 8 (60686629454510) false = box12133_8_gram39_left := by decide +kernel

private def box12133_8_gram39_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram29_right 0 0 4 8 (60686629454510) true).map Grid.toRows)
private def box12133_8_gram39_right : Option (Grid 12) := box12133_8_gram39_rightRows.map Grid.ofRows
private theorem box12133_8_gram39_right_eq : splitChild? row12133Orientation.signs box12133_8_gram29_right 0 0 4 8 (60686629454510) true = box12133_8_gram39_right := by decide +kernel

private def box12133_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram39_left.bind (run row12133Orientation.signs 1 0xb498))).map Grid.toRows)
private def box12133_8_gram40_run0 : Option (Grid 12) := box12133_8_gram40_run0Rows.map Grid.ofRows
private theorem box12133_8_gram40_run0_eq : (box12133_8_gram39_left.bind (run row12133Orientation.signs 1 0xb498)) = box12133_8_gram40_run0 := by decide +kernel

private theorem box12133_8_gram40_run : box12133_8_gram39_left.bind (run row12133Orientation.signs 1 0xb498) = box12133_8_gram40_run0 :=
  box12133_8_gram40_run0_eq

private def box12133_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram40_run0 0 0 1 10 (91561698861648) false).map Grid.toRows)
private def box12133_8_gram40_left : Option (Grid 12) := box12133_8_gram40_leftRows.map Grid.ofRows
private theorem box12133_8_gram40_left_eq : splitChild? row12133Orientation.signs box12133_8_gram40_run0 0 0 1 10 (91561698861648) false = box12133_8_gram40_left := by decide +kernel

private def box12133_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram40_run0 0 0 1 10 (91561698861648) true).map Grid.toRows)
private def box12133_8_gram40_right : Option (Grid 12) := box12133_8_gram40_rightRows.map Grid.ofRows
private theorem box12133_8_gram40_right_eq : splitChild? row12133Orientation.signs box12133_8_gram40_run0 0 0 1 10 (91561698861648) true = box12133_8_gram40_right := by decide +kernel

private theorem box12133_8_gram41_run : box12133_8_gram40_left.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram40_left :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram40_left

private def box12133_8_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram40_left 0 0 1 8 (94263702111541) false).map Grid.toRows)
private def box12133_8_gram41_left : Option (Grid 12) := box12133_8_gram41_leftRows.map Grid.ofRows
private theorem box12133_8_gram41_left_eq : splitChild? row12133Orientation.signs box12133_8_gram40_left 0 0 1 8 (94263702111541) false = box12133_8_gram41_left := by decide +kernel

private def box12133_8_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram40_left 0 0 1 8 (94263702111541) true).map Grid.toRows)
private def box12133_8_gram41_right : Option (Grid 12) := box12133_8_gram41_rightRows.map Grid.ofRows
private theorem box12133_8_gram41_right_eq : splitChild? row12133Orientation.signs box12133_8_gram40_left 0 0 1 8 (94263702111541) true = box12133_8_gram41_right := by decide +kernel

private def box12133_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram41_left.bind (run row12133Orientation.signs 13 0x3240421021303240421042a0a041b580b0844381408187318031))).map Grid.toRows)
private def box12133_8_gram42_run0 : Option (Grid 12) := box12133_8_gram42_run0Rows.map Grid.ofRows
private theorem box12133_8_gram42_run0_eq : (box12133_8_gram41_left.bind (run row12133Orientation.signs 13 0x3240421021303240421042a0a041b580b0844381408187318031)) = box12133_8_gram42_run0 := by decide +kernel

private theorem box12133_8_gram42_run : box12133_8_gram41_left.bind (run row12133Orientation.signs 13 0x3240421021303240421042a0a041b580b0844381408187318031) = box12133_8_gram42_run0 :=
  box12133_8_gram42_run0_eq

private def box12133_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram42_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram42_left : Option (Grid 12) := box12133_8_gram42_leftRows.map Grid.ofRows
private theorem box12133_8_gram42_left_eq : splitChild? row12133Orientation.signs box12133_8_gram42_run0 0 0 4 8 (41458831926301) false = box12133_8_gram42_left := by decide +kernel

private def box12133_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram42_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram42_right : Option (Grid 12) := box12133_8_gram42_rightRows.map Grid.ofRows
private theorem box12133_8_gram42_right_eq : splitChild? row12133Orientation.signs box12133_8_gram42_run0 0 0 4 8 (41458831926301) true = box12133_8_gram42_right := by decide +kernel

private def box12133_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram42_left.bind (run row12133Orientation.signs 20 0xa2858240324042102130324042a5421054b8b781b5802130b184b084b498b19891844381a841a840))).map Grid.toRows)
private def box12133_8_gram43_run0 : Option (Grid 12) := box12133_8_gram43_run0Rows.map Grid.ofRows
private theorem box12133_8_gram43_run0_eq : (box12133_8_gram42_left.bind (run row12133Orientation.signs 20 0xa2858240324042102130324042a5421054b8b781b5802130b184b084b498b19891844381a841a840)) = box12133_8_gram43_run0 := by decide +kernel

private theorem box12133_8_gram43_run : box12133_8_gram42_left.bind (run row12133Orientation.signs 20 0xa2858240324042102130324042a5421054b8b781b5802130b184b084b498b19891844381a841a840) = box12133_8_gram43_run0 :=
  box12133_8_gram43_run0_eq

private def box12133_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram43_run0 0 0 1 10 (80006588117722) false).map Grid.toRows)
private def box12133_8_gram43_left : Option (Grid 12) := box12133_8_gram43_leftRows.map Grid.ofRows
private theorem box12133_8_gram43_left_eq : splitChild? row12133Orientation.signs box12133_8_gram43_run0 0 0 1 10 (80006588117722) false = box12133_8_gram43_left := by decide +kernel

private def box12133_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram43_run0 0 0 1 10 (80006588117722) true).map Grid.toRows)
private def box12133_8_gram43_right : Option (Grid 12) := box12133_8_gram43_rightRows.map Grid.ofRows
private theorem box12133_8_gram43_right_eq : splitChild? row12133Orientation.signs box12133_8_gram43_run0 0 0 1 10 (80006588117722) true = box12133_8_gram43_right := by decide +kernel

private def box12133_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram43_left.bind (run row12133Orientation.signs 17 0xb342b43242a132402130321021ba42b8a285b2a1ba71824082a5ba8542a1ba81a841))).map Grid.toRows)
private def box12133_8_gram44_run0 : Option (Grid 12) := box12133_8_gram44_run0Rows.map Grid.ofRows
private theorem box12133_8_gram44_run0_eq : (box12133_8_gram43_left.bind (run row12133Orientation.signs 17 0xb342b43242a132402130321021ba42b8a285b2a1ba71824082a5ba8542a1ba81a841)) = box12133_8_gram44_run0 := by decide +kernel

private theorem box12133_8_gram44_run : box12133_8_gram43_left.bind (run row12133Orientation.signs 17 0xb342b43242a132402130321021ba42b8a285b2a1ba71824082a5ba8542a1ba81a841) = box12133_8_gram44_run0 :=
  box12133_8_gram44_run0_eq

def box12133_8_gram44 : Tree 12 := .close 17 0xb342b43242a132402130321021ba42b8a285b2a1ba71824082a5ba8542a1ba81a841
private theorem box12133_8_gram44_checked : box12133_8_gram44.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram44_run (by decide +kernel)

private def box12133_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram43_right.bind (run row12133Orientation.signs 26 0xb43242a1b321324021402130321042b821b8b1a2b2a142a182402130321021baba85a28542a1824082a5a28542a1ba81a8412130))).map Grid.toRows)
private def box12133_8_gram45_run0 : Option (Grid 12) := box12133_8_gram45_run0Rows.map Grid.ofRows
private theorem box12133_8_gram45_run0_eq : (box12133_8_gram43_right.bind (run row12133Orientation.signs 26 0xb43242a1b321324021402130321042b821b8b1a2b2a142a182402130321021baba85a28542a1824082a5a28542a1ba81a8412130)) = box12133_8_gram45_run0 := by decide +kernel

private theorem box12133_8_gram45_run : box12133_8_gram43_right.bind (run row12133Orientation.signs 26 0xb43242a1b321324021402130321042b821b8b1a2b2a142a182402130321021baba85a28542a1824082a5a28542a1ba81a8412130) = box12133_8_gram45_run0 :=
  box12133_8_gram45_run0_eq

def box12133_8_gram45 : Tree 12 := .close 26 0xb43242a1b321324021402130321042b821b8b1a2b2a142a182402130321021baba85a28542a1824082a5a28542a1ba81a8412130
private theorem box12133_8_gram45_checked : box12133_8_gram45.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram45_run (by decide +kernel)

def box12133_8_gram43 : Tree 12 := .split 20 0xa2858240324042102130324042a5421054b8b781b5802130b184b084b498b19891844381a841a840 1 10 (80006588117722) box12133_8_gram44 box12133_8_gram45
private theorem box12133_8_gram43_checked : box12133_8_gram43.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram43_run box12133_8_gram43_left_eq box12133_8_gram43_right_eq box12133_8_gram44_checked box12133_8_gram45_checked

private def box12133_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram42_right.bind (run row12133Orientation.signs 26 0x312021a992b8b27682a5a28532b4b384a2b172b1b2a1ba81a941b73182404210b498b198ba85a285918443814081a84182402130))).map Grid.toRows)
private def box12133_8_gram46_run0 : Option (Grid 12) := box12133_8_gram46_run0Rows.map Grid.ofRows
private theorem box12133_8_gram46_run0_eq : (box12133_8_gram42_right.bind (run row12133Orientation.signs 26 0x312021a992b8b27682a5a28532b4b384a2b172b1b2a1ba81a941b73182404210b498b198ba85a285918443814081a84182402130)) = box12133_8_gram46_run0 := by decide +kernel

private theorem box12133_8_gram46_run : box12133_8_gram42_right.bind (run row12133Orientation.signs 26 0x312021a992b8b27682a5a28532b4b384a2b172b1b2a1ba81a941b73182404210b498b198ba85a285918443814081a84182402130) = box12133_8_gram46_run0 :=
  box12133_8_gram46_run0_eq

def box12133_8_gram46 : Tree 12 := .close 26 0x312021a992b8b27682a5a28532b4b384a2b172b1b2a1ba81a941b73182404210b498b198ba85a285918443814081a84182402130
private theorem box12133_8_gram46_checked : box12133_8_gram46.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram46_run (by decide +kernel)

def box12133_8_gram42 : Tree 12 := .split 13 0x3240421021303240421042a0a041b580b0844381408187318031 4 8 (41458831926301) box12133_8_gram43 box12133_8_gram46
private theorem box12133_8_gram42_checked : box12133_8_gram42.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram41_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram42_run box12133_8_gram42_left_eq box12133_8_gram42_right_eq box12133_8_gram43_checked box12133_8_gram46_checked

private def box12133_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram41_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031))).map Grid.toRows)
private def box12133_8_gram47_run0 : Option (Grid 12) := box12133_8_gram47_run0Rows.map Grid.ofRows
private theorem box12133_8_gram47_run0_eq : (box12133_8_gram41_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031)) = box12133_8_gram47_run0 := by decide +kernel

private theorem box12133_8_gram47_run : box12133_8_gram41_right.bind (run row12133Orientation.signs 5 0xb580b198b08440818031) = box12133_8_gram47_run0 :=
  box12133_8_gram47_run0_eq

private def box12133_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram47_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram47_left : Option (Grid 12) := box12133_8_gram47_leftRows.map Grid.ofRows
private theorem box12133_8_gram47_left_eq : splitChild? row12133Orientation.signs box12133_8_gram47_run0 0 0 4 8 (41458831926301) false = box12133_8_gram47_left := by decide +kernel

private def box12133_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram47_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram47_right : Option (Grid 12) := box12133_8_gram47_rightRows.map Grid.ofRows
private theorem box12133_8_gram47_right_eq : splitChild? row12133Orientation.signs box12133_8_gram47_run0 0 0 4 8 (41458831926301) true = box12133_8_gram47_right := by decide +kernel

private def box12133_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram47_left.bind (run row12133Orientation.signs 7 0x54b8b580b084b498b19891844381))).map Grid.toRows)
private def box12133_8_gram48_run0 : Option (Grid 12) := box12133_8_gram48_run0Rows.map Grid.ofRows
private theorem box12133_8_gram48_run0_eq : (box12133_8_gram47_left.bind (run row12133Orientation.signs 7 0x54b8b580b084b498b19891844381)) = box12133_8_gram48_run0 := by decide +kernel

private theorem box12133_8_gram48_run : box12133_8_gram47_left.bind (run row12133Orientation.signs 7 0x54b8b580b084b498b19891844381) = box12133_8_gram48_run0 :=
  box12133_8_gram48_run0_eq

private def box12133_8_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram48_run0 0 0 1 10 (80006588117722) false).map Grid.toRows)
private def box12133_8_gram48_left : Option (Grid 12) := box12133_8_gram48_leftRows.map Grid.ofRows
private theorem box12133_8_gram48_left_eq : splitChild? row12133Orientation.signs box12133_8_gram48_run0 0 0 1 10 (80006588117722) false = box12133_8_gram48_left := by decide +kernel

private def box12133_8_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram48_run0 0 0 1 10 (80006588117722) true).map Grid.toRows)
private def box12133_8_gram48_right : Option (Grid 12) := box12133_8_gram48_rightRows.map Grid.ofRows
private theorem box12133_8_gram48_right_eq : splitChild? row12133Orientation.signs box12133_8_gram48_run0 0 0 1 10 (80006588117722) true = box12133_8_gram48_right := by decide +kernel

private def box12133_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram48_left.bind (run row12133Orientation.signs 29 0xa285829592a12130a28532404210829592a121303240421092b8b2a142a12130a28582403240421042a1213032404210ba8542a1ba81a941a841))).map Grid.toRows)
private def box12133_8_gram49_run0 : Option (Grid 12) := box12133_8_gram49_run0Rows.map Grid.ofRows
private theorem box12133_8_gram49_run0_eq : (box12133_8_gram48_left.bind (run row12133Orientation.signs 29 0xa285829592a12130a28532404210829592a121303240421092b8b2a142a12130a28582403240421042a1213032404210ba8542a1ba81a941a841)) = box12133_8_gram49_run0 := by decide +kernel

private theorem box12133_8_gram49_run : box12133_8_gram48_left.bind (run row12133Orientation.signs 29 0xa285829592a12130a28532404210829592a121303240421092b8b2a142a12130a28582403240421042a1213032404210ba8542a1ba81a941a841) = box12133_8_gram49_run0 :=
  box12133_8_gram49_run0_eq

private def box12133_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram49_run0 0 0 1 8 (105548612530478) false).map Grid.toRows)
private def box12133_8_gram49_left : Option (Grid 12) := box12133_8_gram49_leftRows.map Grid.ofRows
private theorem box12133_8_gram49_left_eq : splitChild? row12133Orientation.signs box12133_8_gram49_run0 0 0 1 8 (105548612530478) false = box12133_8_gram49_left := by decide +kernel

private def box12133_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram49_run0 0 0 1 8 (105548612530478) true).map Grid.toRows)
private def box12133_8_gram49_right : Option (Grid 12) := box12133_8_gram49_rightRows.map Grid.ofRows
private theorem box12133_8_gram49_right_eq : splitChild? row12133Orientation.signs box12133_8_gram49_run0 0 0 1 8 (105548612530478) true = box12133_8_gram49_right := by decide +kernel

private def box12133_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram49_left.bind (run row12133Orientation.signs 21 0xb062603232b1b2a1ba812130321021bab398b198ba85a2859384b084b1a2b2a1ba8143814081a8418031))).map Grid.toRows)
private def box12133_8_gram50_run0 : Option (Grid 12) := box12133_8_gram50_run0Rows.map Grid.ofRows
private theorem box12133_8_gram50_run0_eq : (box12133_8_gram49_left.bind (run row12133Orientation.signs 21 0xb062603232b1b2a1ba812130321021bab398b198ba85a2859384b084b1a2b2a1ba8143814081a8418031)) = box12133_8_gram50_run0 := by decide +kernel

private theorem box12133_8_gram50_run : box12133_8_gram49_left.bind (run row12133Orientation.signs 21 0xb062603232b1b2a1ba812130321021bab398b198ba85a2859384b084b1a2b2a1ba8143814081a8418031) = box12133_8_gram50_run0 :=
  box12133_8_gram50_run0_eq

def box12133_8_gram50 : Tree 12 := .close 21 0xb062603232b1b2a1ba812130321021bab398b198ba85a2859384b084b1a2b2a1ba8143814081a8418031
private theorem box12133_8_gram50_checked : box12133_8_gram50.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram50_run (by decide +kernel)

private def box12133_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram49_right.bind (run row12133Orientation.signs 16 0xb13232b1b231b3212130321021bab398b198ba85a2859384b1a2b2a1ba81a841))).map Grid.toRows)
private def box12133_8_gram51_run0 : Option (Grid 12) := box12133_8_gram51_run0Rows.map Grid.ofRows
private theorem box12133_8_gram51_run0_eq : (box12133_8_gram49_right.bind (run row12133Orientation.signs 16 0xb13232b1b231b3212130321021bab398b198ba85a2859384b1a2b2a1ba81a841)) = box12133_8_gram51_run0 := by decide +kernel

private theorem box12133_8_gram51_run : box12133_8_gram49_right.bind (run row12133Orientation.signs 16 0xb13232b1b231b3212130321021bab398b198ba85a2859384b1a2b2a1ba81a841) = box12133_8_gram51_run0 :=
  box12133_8_gram51_run0_eq

def box12133_8_gram51 : Tree 12 := .close 16 0xb13232b1b231b3212130321021bab398b198ba85a2859384b1a2b2a1ba81a841
private theorem box12133_8_gram51_checked : box12133_8_gram51.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram51_run (by decide +kernel)

def box12133_8_gram49 : Tree 12 := .split 29 0xa285829592a12130a28532404210829592a121303240421092b8b2a142a12130a28582403240421042a1213032404210ba8542a1ba81a941a841 1 8 (105548612530478) box12133_8_gram50 box12133_8_gram51
private theorem box12133_8_gram49_checked : box12133_8_gram49.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram48_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram49_run box12133_8_gram49_left_eq box12133_8_gram49_right_eq box12133_8_gram50_checked box12133_8_gram51_checked

private def box12133_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram48_right.bind (run row12133Orientation.signs 13 0x3240421042a121303240421042a121303240421042a151a4a041))).map Grid.toRows)
private def box12133_8_gram52_run0 : Option (Grid 12) := box12133_8_gram52_run0Rows.map Grid.ofRows
private theorem box12133_8_gram52_run0_eq : (box12133_8_gram48_right.bind (run row12133Orientation.signs 13 0x3240421042a121303240421042a121303240421042a151a4a041)) = box12133_8_gram52_run0 := by decide +kernel

private theorem box12133_8_gram52_run : box12133_8_gram48_right.bind (run row12133Orientation.signs 13 0x3240421042a121303240421042a121303240421042a151a4a041) = box12133_8_gram52_run0 :=
  box12133_8_gram52_run0_eq

private def box12133_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram52_run0 0 0 1 8 (105548612530478) false).map Grid.toRows)
private def box12133_8_gram52_left : Option (Grid 12) := box12133_8_gram52_leftRows.map Grid.ofRows
private theorem box12133_8_gram52_left_eq : splitChild? row12133Orientation.signs box12133_8_gram52_run0 0 0 1 8 (105548612530478) false = box12133_8_gram52_left := by decide +kernel

private def box12133_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram52_run0 0 0 1 8 (105548612530478) true).map Grid.toRows)
private def box12133_8_gram52_right : Option (Grid 12) := box12133_8_gram52_rightRows.map Grid.ofRows
private theorem box12133_8_gram52_right_eq : splitChild? row12133Orientation.signs box12133_8_gram52_run0 0 0 1 8 (105548612530478) true = box12133_8_gram52_right := by decide +kernel

private def box12133_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram52_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a84082404210b198b084a0814081a8418031))).map Grid.toRows)
private def box12133_8_gram53_run0 : Option (Grid 12) := box12133_8_gram53_run0Rows.map Grid.ofRows
private theorem box12133_8_gram53_run0_eq : (box12133_8_gram52_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a84082404210b198b084a0814081a8418031)) = box12133_8_gram53_run0 := by decide +kernel

private theorem box12133_8_gram53_run : box12133_8_gram52_left.bind (run row12133Orientation.signs 17 0xba212130321021baba85a285ba81b580a84082404210b198b084a0814081a8418031) = box12133_8_gram53_run0 :=
  box12133_8_gram53_run0_eq

def box12133_8_gram53 : Tree 12 := .close 17 0xba212130321021baba85a285ba81b580a84082404210b198b084a0814081a8418031
private theorem box12133_8_gram53_checked : box12133_8_gram53.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram53_run (by decide +kernel)

private def box12133_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram52_right.bind (run row12133Orientation.signs 23 0xba212130321021baba85a2858243b5a1ba81a8403240421051b8b198ba85918442a14381a0814081a84180312130))).map Grid.toRows)
private def box12133_8_gram54_run0 : Option (Grid 12) := box12133_8_gram54_run0Rows.map Grid.ofRows
private theorem box12133_8_gram54_run0_eq : (box12133_8_gram52_right.bind (run row12133Orientation.signs 23 0xba212130321021baba85a2858243b5a1ba81a8403240421051b8b198ba85918442a14381a0814081a84180312130)) = box12133_8_gram54_run0 := by decide +kernel

private theorem box12133_8_gram54_run : box12133_8_gram52_right.bind (run row12133Orientation.signs 23 0xba212130321021baba85a2858243b5a1ba81a8403240421051b8b198ba85918442a14381a0814081a84180312130) = box12133_8_gram54_run0 :=
  box12133_8_gram54_run0_eq

def box12133_8_gram54 : Tree 12 := .close 23 0xba212130321021baba85a2858243b5a1ba81a8403240421051b8b198ba85918442a14381a0814081a84180312130
private theorem box12133_8_gram54_checked : box12133_8_gram54.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram54_run (by decide +kernel)

def box12133_8_gram52 : Tree 12 := .split 13 0x3240421042a121303240421042a121303240421042a151a4a041 1 8 (105548612530478) box12133_8_gram53 box12133_8_gram54
private theorem box12133_8_gram52_checked : box12133_8_gram52.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram48_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram52_run box12133_8_gram52_left_eq box12133_8_gram52_right_eq box12133_8_gram53_checked box12133_8_gram54_checked

def box12133_8_gram48 : Tree 12 := .split 7 0x54b8b580b084b498b19891844381 1 10 (80006588117722) box12133_8_gram49 box12133_8_gram52
private theorem box12133_8_gram48_checked : box12133_8_gram48.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram47_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram48_run box12133_8_gram48_left_eq box12133_8_gram48_right_eq box12133_8_gram49_checked box12133_8_gram52_checked

private def box12133_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram47_right.bind (run row12133Orientation.signs 28 0xb3212130b120321021baba85a285b243ba71b731b580a8408240324042a5b384b084ba41a041421054b8b498b1989184ba8143814081a841))).map Grid.toRows)
private def box12133_8_gram55_run0 : Option (Grid 12) := box12133_8_gram55_run0Rows.map Grid.ofRows
private theorem box12133_8_gram55_run0_eq : (box12133_8_gram47_right.bind (run row12133Orientation.signs 28 0xb3212130b120321021baba85a285b243ba71b731b580a8408240324042a5b384b084ba41a041421054b8b498b1989184ba8143814081a841)) = box12133_8_gram55_run0 := by decide +kernel

private theorem box12133_8_gram55_run : box12133_8_gram47_right.bind (run row12133Orientation.signs 28 0xb3212130b120321021baba85a285b243ba71b731b580a8408240324042a5b384b084ba41a041421054b8b498b1989184ba8143814081a841) = box12133_8_gram55_run0 :=
  box12133_8_gram55_run0_eq

def box12133_8_gram55 : Tree 12 := .close 28 0xb3212130b120321021baba85a285b243ba71b731b580a8408240324042a5b384b084ba41a041421054b8b498b1989184ba8143814081a841
private theorem box12133_8_gram55_checked : box12133_8_gram55.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram47_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram55_run (by decide +kernel)

def box12133_8_gram47 : Tree 12 := .split 5 0xb580b198b08440818031 4 8 (41458831926301) box12133_8_gram48 box12133_8_gram55
private theorem box12133_8_gram47_checked : box12133_8_gram47.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram41_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram47_run box12133_8_gram47_left_eq box12133_8_gram47_right_eq box12133_8_gram48_checked box12133_8_gram55_checked

def box12133_8_gram41 : Tree 12 := .split 0 0x0 1 8 (94263702111541) box12133_8_gram42 box12133_8_gram47
private theorem box12133_8_gram41_checked : box12133_8_gram41.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram40_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram41_run box12133_8_gram41_left_eq box12133_8_gram41_right_eq box12133_8_gram42_checked box12133_8_gram47_checked

private theorem box12133_8_gram56_run : box12133_8_gram40_right.bind (run row12133Orientation.signs 0 0x0) = box12133_8_gram40_right :=
  run_from_zero row12133Orientation.signs 0 box12133_8_gram40_right

private def box12133_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram40_right 0 0 1 8 (94263702111541) false).map Grid.toRows)
private def box12133_8_gram56_left : Option (Grid 12) := box12133_8_gram56_leftRows.map Grid.ofRows
private theorem box12133_8_gram56_left_eq : splitChild? row12133Orientation.signs box12133_8_gram40_right 0 0 1 8 (94263702111541) false = box12133_8_gram56_left := by decide +kernel

private def box12133_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram40_right 0 0 1 8 (94263702111541) true).map Grid.toRows)
private def box12133_8_gram56_right : Option (Grid 12) := box12133_8_gram56_rightRows.map Grid.ofRows
private theorem box12133_8_gram56_right_eq : splitChild? row12133Orientation.signs box12133_8_gram40_right 0 0 1 8 (94263702111541) true = box12133_8_gram56_right := by decide +kernel

private def box12133_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram56_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031))).map Grid.toRows)
private def box12133_8_gram57_run0 : Option (Grid 12) := box12133_8_gram57_run0Rows.map Grid.ofRows
private theorem box12133_8_gram57_run0_eq : (box12133_8_gram56_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031)) = box12133_8_gram57_run0 := by decide +kernel

private theorem box12133_8_gram57_run : box12133_8_gram56_left.bind (run row12133Orientation.signs 7 0x42a0a041b580b198b08440818031) = box12133_8_gram57_run0 :=
  box12133_8_gram57_run0_eq

private def box12133_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram57_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram57_left : Option (Grid 12) := box12133_8_gram57_leftRows.map Grid.ofRows
private theorem box12133_8_gram57_left_eq : splitChild? row12133Orientation.signs box12133_8_gram57_run0 0 0 4 8 (41458831926301) false = box12133_8_gram57_left := by decide +kernel

private def box12133_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram57_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram57_right : Option (Grid 12) := box12133_8_gram57_rightRows.map Grid.ofRows
private theorem box12133_8_gram57_right_eq : splitChild? row12133Orientation.signs box12133_8_gram57_run0 0 0 4 8 (41458831926301) true = box12133_8_gram57_right := by decide +kernel

private def box12133_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram57_left.bind (run row12133Orientation.signs 17 0xa285824021303240421042a554b8ba85b580b184b084b498b19882a591844381a840))).map Grid.toRows)
private def box12133_8_gram58_run0 : Option (Grid 12) := box12133_8_gram58_run0Rows.map Grid.ofRows
private theorem box12133_8_gram58_run0_eq : (box12133_8_gram57_left.bind (run row12133Orientation.signs 17 0xa285824021303240421042a554b8ba85b580b184b084b498b19882a591844381a840)) = box12133_8_gram58_run0 := by decide +kernel

private theorem box12133_8_gram58_run : box12133_8_gram57_left.bind (run row12133Orientation.signs 17 0xa285824021303240421042a554b8ba85b580b184b084b498b19882a591844381a840) = box12133_8_gram58_run0 :=
  box12133_8_gram58_run0_eq

private def box12133_8_gram58_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram58_run0 0 0 1 10 (103116809605574) false).map Grid.toRows)
private def box12133_8_gram58_left : Option (Grid 12) := box12133_8_gram58_leftRows.map Grid.ofRows
private theorem box12133_8_gram58_left_eq : splitChild? row12133Orientation.signs box12133_8_gram58_run0 0 0 1 10 (103116809605574) false = box12133_8_gram58_left := by decide +kernel

private def box12133_8_gram58_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram58_run0 0 0 1 10 (103116809605574) true).map Grid.toRows)
private def box12133_8_gram58_right : Option (Grid 12) := box12133_8_gram58_rightRows.map Grid.ofRows
private theorem box12133_8_gram58_right_eq : splitChild? row12133Orientation.signs box12133_8_gram58_run0 0 0 1 10 (103116809605574) true = box12133_8_gram58_right := by decide +kernel

private def box12133_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram58_left.bind (run row12133Orientation.signs 25 0x403232b142a132402130321042b821b88295b1a2b2a192a142a12130321021ba92b882a5a285a984b2a1ba81a84182404210))).map Grid.toRows)
private def box12133_8_gram59_run0 : Option (Grid 12) := box12133_8_gram59_run0Rows.map Grid.ofRows
private theorem box12133_8_gram59_run0_eq : (box12133_8_gram58_left.bind (run row12133Orientation.signs 25 0x403232b142a132402130321042b821b88295b1a2b2a192a142a12130321021ba92b882a5a285a984b2a1ba81a84182404210)) = box12133_8_gram59_run0 := by decide +kernel

private theorem box12133_8_gram59_run : box12133_8_gram58_left.bind (run row12133Orientation.signs 25 0x403232b142a132402130321042b821b88295b1a2b2a192a142a12130321021ba92b882a5a285a984b2a1ba81a84182404210) = box12133_8_gram59_run0 :=
  box12133_8_gram59_run0_eq

def box12133_8_gram59 : Tree 12 := .close 25 0x403232b142a132402130321042b821b88295b1a2b2a192a142a12130321021ba92b882a5a285a984b2a1ba81a84182404210
private theorem box12133_8_gram59_checked : box12133_8_gram59.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram58_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram59_run (by decide +kernel)

private def box12133_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram58_right.bind (run row12133Orientation.signs 16 0x312032b421b3b1a2b2a142a12130321021bab198a28591a4ba81a84182404210))).map Grid.toRows)
private def box12133_8_gram60_run0 : Option (Grid 12) := box12133_8_gram60_run0Rows.map Grid.ofRows
private theorem box12133_8_gram60_run0_eq : (box12133_8_gram58_right.bind (run row12133Orientation.signs 16 0x312032b421b3b1a2b2a142a12130321021bab198a28591a4ba81a84182404210)) = box12133_8_gram60_run0 := by decide +kernel

private theorem box12133_8_gram60_run : box12133_8_gram58_right.bind (run row12133Orientation.signs 16 0x312032b421b3b1a2b2a142a12130321021bab198a28591a4ba81a84182404210) = box12133_8_gram60_run0 :=
  box12133_8_gram60_run0_eq

def box12133_8_gram60 : Tree 12 := .close 16 0x312032b421b3b1a2b2a142a12130321021bab198a28591a4ba81a84182404210
private theorem box12133_8_gram60_checked : box12133_8_gram60.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram58_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram60_run (by decide +kernel)

def box12133_8_gram58 : Tree 12 := .split 17 0xa285824021303240421042a554b8ba85b580b184b084b498b19882a591844381a840 1 10 (103116809605574) box12133_8_gram59 box12133_8_gram60
private theorem box12133_8_gram58_checked : box12133_8_gram58.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram57_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram58_run box12133_8_gram58_left_eq box12133_8_gram58_right_eq box12133_8_gram59_checked box12133_8_gram60_checked

private def box12133_8_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram57_right.bind (run row12133Orientation.signs 21 0xb062b24060a9a6b742a5b0849084b243a941a0419041ba403240421054b8b4989184ba8143814081a841))).map Grid.toRows)
private def box12133_8_gram61_run0 : Option (Grid 12) := box12133_8_gram61_run0Rows.map Grid.ofRows
private theorem box12133_8_gram61_run0_eq : (box12133_8_gram57_right.bind (run row12133Orientation.signs 21 0xb062b24060a9a6b742a5b0849084b243a941a0419041ba403240421054b8b4989184ba8143814081a841)) = box12133_8_gram61_run0 := by decide +kernel

private theorem box12133_8_gram61_run : box12133_8_gram57_right.bind (run row12133Orientation.signs 21 0xb062b24060a9a6b742a5b0849084b243a941a0419041ba403240421054b8b4989184ba8143814081a841) = box12133_8_gram61_run0 :=
  box12133_8_gram61_run0_eq

def box12133_8_gram61 : Tree 12 := .close 21 0xb062b24060a9a6b742a5b0849084b243a941a0419041ba403240421054b8b4989184ba8143814081a841
private theorem box12133_8_gram61_checked : box12133_8_gram61.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram61_run (by decide +kernel)

def box12133_8_gram57 : Tree 12 := .split 7 0x42a0a041b580b198b08440818031 4 8 (41458831926301) box12133_8_gram58 box12133_8_gram61
private theorem box12133_8_gram57_checked : box12133_8_gram57.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram57_run box12133_8_gram57_left_eq box12133_8_gram57_right_eq box12133_8_gram58_checked box12133_8_gram61_checked

private def box12133_8_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram56_right.bind (run row12133Orientation.signs 6 0xb5804210b198b08440818031))).map Grid.toRows)
private def box12133_8_gram62_run0 : Option (Grid 12) := box12133_8_gram62_run0Rows.map Grid.ofRows
private theorem box12133_8_gram62_run0_eq : (box12133_8_gram56_right.bind (run row12133Orientation.signs 6 0xb5804210b198b08440818031)) = box12133_8_gram62_run0 := by decide +kernel

private theorem box12133_8_gram62_run : box12133_8_gram56_right.bind (run row12133Orientation.signs 6 0xb5804210b198b08440818031) = box12133_8_gram62_run0 :=
  box12133_8_gram62_run0_eq

private def box12133_8_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram62_run0 0 0 4 8 (41458831926301) false).map Grid.toRows)
private def box12133_8_gram62_left : Option (Grid 12) := box12133_8_gram62_leftRows.map Grid.ofRows
private theorem box12133_8_gram62_left_eq : splitChild? row12133Orientation.signs box12133_8_gram62_run0 0 0 4 8 (41458831926301) false = box12133_8_gram62_left := by decide +kernel

private def box12133_8_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram62_run0 0 0 4 8 (41458831926301) true).map Grid.toRows)
private def box12133_8_gram62_right : Option (Grid 12) := box12133_8_gram62_rightRows.map Grid.ofRows
private theorem box12133_8_gram62_right_eq : splitChild? row12133Orientation.signs box12133_8_gram62_run0 0 0 4 8 (41458831926301) true = box12133_8_gram62_right := by decide +kernel

private def box12133_8_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram62_left.bind (run row12133Orientation.signs 10 0x51a4b0849081903154b8b4989384918490844381))).map Grid.toRows)
private def box12133_8_gram63_run0 : Option (Grid 12) := box12133_8_gram63_run0Rows.map Grid.ofRows
private theorem box12133_8_gram63_run0_eq : (box12133_8_gram62_left.bind (run row12133Orientation.signs 10 0x51a4b0849081903154b8b4989384918490844381)) = box12133_8_gram63_run0 := by decide +kernel

private theorem box12133_8_gram63_run : box12133_8_gram62_left.bind (run row12133Orientation.signs 10 0x51a4b0849081903154b8b4989384918490844381) = box12133_8_gram63_run0 :=
  box12133_8_gram63_run0_eq

private def box12133_8_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram63_run0 0 0 1 10 (103116809605574) false).map Grid.toRows)
private def box12133_8_gram63_left : Option (Grid 12) := box12133_8_gram63_leftRows.map Grid.ofRows
private theorem box12133_8_gram63_left_eq : splitChild? row12133Orientation.signs box12133_8_gram63_run0 0 0 1 10 (103116809605574) false = box12133_8_gram63_left := by decide +kernel

private def box12133_8_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram63_run0 0 0 1 10 (103116809605574) true).map Grid.toRows)
private def box12133_8_gram63_right : Option (Grid 12) := box12133_8_gram63_rightRows.map Grid.ofRows
private theorem box12133_8_gram63_right_eq : splitChild? row12133Orientation.signs box12133_8_gram63_run0 0 0 1 10 (103116809605574) true = box12133_8_gram63_right := by decide +kernel

private def box12133_8_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram63_left.bind (run row12133Orientation.signs 12 0x324042102130324042a554b8b58050a9a081a941a841a041))).map Grid.toRows)
private def box12133_8_gram64_run0 : Option (Grid 12) := box12133_8_gram64_run0Rows.map Grid.ofRows
private theorem box12133_8_gram64_run0_eq : (box12133_8_gram63_left.bind (run row12133Orientation.signs 12 0x324042102130324042a554b8b58050a9a081a941a841a041)) = box12133_8_gram64_run0 := by decide +kernel

private theorem box12133_8_gram64_run : box12133_8_gram63_left.bind (run row12133Orientation.signs 12 0x324042102130324042a554b8b58050a9a081a941a841a041) = box12133_8_gram64_run0 :=
  box12133_8_gram64_run0_eq

private def box12133_8_gram64_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram64_run0 0 0 1 8 (105548612530478) false).map Grid.toRows)
private def box12133_8_gram64_left : Option (Grid 12) := box12133_8_gram64_leftRows.map Grid.ofRows
private theorem box12133_8_gram64_left_eq : splitChild? row12133Orientation.signs box12133_8_gram64_run0 0 0 1 8 (105548612530478) false = box12133_8_gram64_left := by decide +kernel

private def box12133_8_gram64_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram64_run0 0 0 1 8 (105548612530478) true).map Grid.toRows)
private def box12133_8_gram64_right : Option (Grid 12) := box12133_8_gram64_rightRows.map Grid.ofRows
private theorem box12133_8_gram64_right_eq : splitChild? row12133Orientation.signs box12133_8_gram64_run0 0 0 1 8 (105548612530478) true = box12133_8_gram64_right := by decide +kernel

private def box12133_8_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram64_left.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285ba81b580a8408240421050a9b198b09882a590814081a8418031))).map Grid.toRows)
private def box12133_8_gram65_run0 : Option (Grid 12) := box12133_8_gram65_run0Rows.map Grid.ofRows
private theorem box12133_8_gram65_run0_eq : (box12133_8_gram64_left.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285ba81b580a8408240421050a9b198b09882a590814081a8418031)) = box12133_8_gram65_run0 := by decide +kernel

private theorem box12133_8_gram65_run : box12133_8_gram64_left.bind (run row12133Orientation.signs 19 0xba212130321021baba85a285ba81b580a8408240421050a9b198b09882a590814081a8418031) = box12133_8_gram65_run0 :=
  box12133_8_gram65_run0_eq

def box12133_8_gram65 : Tree 12 := .close 19 0xba212130321021baba85a285ba81b580a8408240421050a9b198b09882a590814081a8418031
private theorem box12133_8_gram65_checked : box12133_8_gram65.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram64_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram65_run (by decide +kernel)

private def box12133_8_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram64_right.bind (run row12133Orientation.signs 32 0xb321b1802130321021bab398ba85a2858243b052b5a1b2a1ba819381a251a8403240421051a950a951b8b198b0985098ba85938491844381a08190814081a84180312130))).map Grid.toRows)
private def box12133_8_gram66_run0 : Option (Grid 12) := box12133_8_gram66_run0Rows.map Grid.ofRows
private theorem box12133_8_gram66_run0_eq : (box12133_8_gram64_right.bind (run row12133Orientation.signs 32 0xb321b1802130321021bab398ba85a2858243b052b5a1b2a1ba819381a251a8403240421051a950a951b8b198b0985098ba85938491844381a08190814081a84180312130)) = box12133_8_gram66_run0 := by decide +kernel

private def box12133_8_gram66_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram66_run0.bind (run row12133Orientation.signs 2 0xb321b180))).map Grid.toRows)
private def box12133_8_gram66_run32 : Option (Grid 12) := box12133_8_gram66_run32Rows.map Grid.ofRows
private theorem box12133_8_gram66_run32_eq : (box12133_8_gram66_run0.bind (run row12133Orientation.signs 2 0xb321b180)) = box12133_8_gram66_run32 := by decide +kernel

private theorem box12133_8_gram66_run : box12133_8_gram64_right.bind (run row12133Orientation.signs 34 0xb321b1802130321021bab398ba85a2858243b052b5a1b2a1ba819381a251a8403240421051a950a951b8b198b0985098ba85938491844381a08190814081a84180312130) = box12133_8_gram66_run32 :=
  run_from_eq row12133Orientation.signs 32 2 0xb321b1802130321021bab398ba85a2858243b052b5a1b2a1ba819381a251a8403240421051a950a951b8b198b0985098ba85938491844381a08190814081a84180312130 box12133_8_gram66_run0_eq (box12133_8_gram66_run32_eq)

def box12133_8_gram66 : Tree 12 := .close 34 0xb321b1802130321021bab398ba85a2858243b052b5a1b2a1ba819381a251a8403240421051a950a951b8b198b0985098ba85938491844381a08190814081a84180312130
private theorem box12133_8_gram66_checked : box12133_8_gram66.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram64_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram66_run (by decide +kernel)

def box12133_8_gram64 : Tree 12 := .split 12 0x324042102130324042a554b8b58050a9a081a941a841a041 1 8 (105548612530478) box12133_8_gram65 box12133_8_gram66
private theorem box12133_8_gram64_checked : box12133_8_gram64.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram63_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram64_run box12133_8_gram64_left_eq box12133_8_gram64_right_eq box12133_8_gram65_checked box12133_8_gram66_checked

private def box12133_8_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram63_right.bind (run row12133Orientation.signs 32 0xba20b09890a5a285a085824350b2b052b2a1b58142512130321021ba42a5ba85a28551a4a840824054b842a554a1b58050a954b8b0985098ba819081a941b58050a951b8b19891a4a081a941a841a041))).map Grid.toRows)
private def box12133_8_gram67_run0 : Option (Grid 12) := box12133_8_gram67_run0Rows.map Grid.ofRows
private theorem box12133_8_gram67_run0_eq : (box12133_8_gram63_right.bind (run row12133Orientation.signs 32 0xba20b09890a5a285a085824350b2b052b2a1b58142512130321021ba42a5ba85a28551a4a840824054b842a554a1b58050a954b8b0985098ba819081a941b58050a951b8b19891a4a081a941a841a041)) = box12133_8_gram67_run0 := by decide +kernel

private def box12133_8_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram67_run0.bind (run row12133Orientation.signs 8 0xba20b09890a5a285a085824350b2b052))).map Grid.toRows)
private def box12133_8_gram67_run32 : Option (Grid 12) := box12133_8_gram67_run32Rows.map Grid.ofRows
private theorem box12133_8_gram67_run32_eq : (box12133_8_gram67_run0.bind (run row12133Orientation.signs 8 0xba20b09890a5a285a085824350b2b052)) = box12133_8_gram67_run32 := by decide +kernel

private theorem box12133_8_gram67_run : box12133_8_gram63_right.bind (run row12133Orientation.signs 40 0xba20b09890a5a285a085824350b2b052b2a1b58142512130321021ba42a5ba85a28551a4a840824054b842a554a1b58050a954b8b0985098ba819081a941b58050a951b8b19891a4a081a941a841a041) = box12133_8_gram67_run32 :=
  run_from_eq row12133Orientation.signs 32 8 0xba20b09890a5a285a085824350b2b052b2a1b58142512130321021ba42a5ba85a28551a4a840824054b842a554a1b58050a954b8b0985098ba819081a941b58050a951b8b19891a4a081a941a841a041 box12133_8_gram67_run0_eq (box12133_8_gram67_run32_eq)

def box12133_8_gram67 : Tree 12 := .close 40 0xba20b09890a5a285a085824350b2b052b2a1b58142512130321021ba42a5ba85a28551a4a840824054b842a554a1b58050a954b8b0985098ba819081a941b58050a951b8b19891a4a081a941a841a041
private theorem box12133_8_gram67_checked : box12133_8_gram67.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram63_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram67_run (by decide +kernel)

def box12133_8_gram63 : Tree 12 := .split 10 0x51a4b0849081903154b8b4989384918490844381 1 10 (103116809605574) box12133_8_gram64 box12133_8_gram67
private theorem box12133_8_gram63_checked : box12133_8_gram63.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram62_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram63_run box12133_8_gram63_left_eq box12133_8_gram63_right_eq box12133_8_gram64_checked box12133_8_gram67_checked

private def box12133_8_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram62_right.bind (run row12133Orientation.signs 18 0x312021baba85a285ba41b580a840824042a5b184b084a041421054b8b498ba814081a841))).map Grid.toRows)
private def box12133_8_gram68_run0 : Option (Grid 12) := box12133_8_gram68_run0Rows.map Grid.ofRows
private theorem box12133_8_gram68_run0_eq : (box12133_8_gram62_right.bind (run row12133Orientation.signs 18 0x312021baba85a285ba41b580a840824042a5b184b084a041421054b8b498ba814081a841)) = box12133_8_gram68_run0 := by decide +kernel

private theorem box12133_8_gram68_run : box12133_8_gram62_right.bind (run row12133Orientation.signs 18 0x312021baba85a285ba41b580a840824042a5b184b084a041421054b8b498ba814081a841) = box12133_8_gram68_run0 :=
  box12133_8_gram68_run0_eq

def box12133_8_gram68 : Tree 12 := .close 18 0x312021baba85a285ba41b580a840824042a5b184b084a041421054b8b498ba814081a841
private theorem box12133_8_gram68_checked : box12133_8_gram68.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram62_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram68_run (by decide +kernel)

def box12133_8_gram62 : Tree 12 := .split 6 0xb5804210b198b08440818031 4 8 (41458831926301) box12133_8_gram63 box12133_8_gram68
private theorem box12133_8_gram62_checked : box12133_8_gram62.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram56_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram62_run box12133_8_gram62_left_eq box12133_8_gram62_right_eq box12133_8_gram63_checked box12133_8_gram68_checked

def box12133_8_gram56 : Tree 12 := .split 0 0x0 1 8 (94263702111541) box12133_8_gram57 box12133_8_gram62
private theorem box12133_8_gram56_checked : box12133_8_gram56.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram56_run box12133_8_gram56_left_eq box12133_8_gram56_right_eq box12133_8_gram57_checked box12133_8_gram62_checked

def box12133_8_gram40 : Tree 12 := .split 1 0xb498 1 10 (91561698861648) box12133_8_gram41 box12133_8_gram56
private theorem box12133_8_gram40_checked : box12133_8_gram40.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram39_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram40_run box12133_8_gram40_left_eq box12133_8_gram40_right_eq box12133_8_gram41_checked box12133_8_gram56_checked

private def box12133_8_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram39_right.bind (run row12133Orientation.signs 3 0x9041b4989184))).map Grid.toRows)
private def box12133_8_gram69_run0 : Option (Grid 12) := box12133_8_gram69_run0Rows.map Grid.ofRows
private theorem box12133_8_gram69_run0_eq : (box12133_8_gram39_right.bind (run row12133Orientation.signs 3 0x9041b4989184)) = box12133_8_gram69_run0 := by decide +kernel

private theorem box12133_8_gram69_run : box12133_8_gram39_right.bind (run row12133Orientation.signs 3 0x9041b4989184) = box12133_8_gram69_run0 :=
  box12133_8_gram69_run0_eq

private def box12133_8_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram69_run0 0 0 1 10 (91561698861648) false).map Grid.toRows)
private def box12133_8_gram69_left : Option (Grid 12) := box12133_8_gram69_leftRows.map Grid.ofRows
private theorem box12133_8_gram69_left_eq : splitChild? row12133Orientation.signs box12133_8_gram69_run0 0 0 1 10 (91561698861648) false = box12133_8_gram69_left := by decide +kernel

private def box12133_8_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram69_run0 0 0 1 10 (91561698861648) true).map Grid.toRows)
private def box12133_8_gram69_right : Option (Grid 12) := box12133_8_gram69_rightRows.map Grid.ofRows
private theorem box12133_8_gram69_right_eq : splitChild? row12133Orientation.signs box12133_8_gram69_run0 0 0 1 10 (91561698861648) true = box12133_8_gram69_right := by decide +kernel

private def box12133_8_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram69_left.bind (run row12133Orientation.signs 2 0x42a1a041))).map Grid.toRows)
private def box12133_8_gram70_run0 : Option (Grid 12) := box12133_8_gram70_run0Rows.map Grid.ofRows
private theorem box12133_8_gram70_run0_eq : (box12133_8_gram69_left.bind (run row12133Orientation.signs 2 0x42a1a041)) = box12133_8_gram70_run0 := by decide +kernel

private theorem box12133_8_gram70_run : box12133_8_gram69_left.bind (run row12133Orientation.signs 2 0x42a1a041) = box12133_8_gram70_run0 :=
  box12133_8_gram70_run0_eq

private def box12133_8_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram70_run0 0 0 1 8 (94263702111541) false).map Grid.toRows)
private def box12133_8_gram70_left : Option (Grid 12) := box12133_8_gram70_leftRows.map Grid.ofRows
private theorem box12133_8_gram70_left_eq : splitChild? row12133Orientation.signs box12133_8_gram70_run0 0 0 1 8 (94263702111541) false = box12133_8_gram70_left := by decide +kernel

private def box12133_8_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram70_run0 0 0 1 8 (94263702111541) true).map Grid.toRows)
private def box12133_8_gram70_right : Option (Grid 12) := box12133_8_gram70_rightRows.map Grid.ofRows
private theorem box12133_8_gram70_right_eq : splitChild? row12133Orientation.signs box12133_8_gram70_run0 0 0 1 8 (94263702111541) true = box12133_8_gram70_right := by decide +kernel

private def box12133_8_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram70_left.bind (run row12133Orientation.signs 26 0x21b772b6b276b24372b1b7a132402130ba8571b3b243b73142a0b580ba40324043104210b198ba849184b084a0814081a8418031))).map Grid.toRows)
private def box12133_8_gram71_run0 : Option (Grid 12) := box12133_8_gram71_run0Rows.map Grid.ofRows
private theorem box12133_8_gram71_run0_eq : (box12133_8_gram70_left.bind (run row12133Orientation.signs 26 0x21b772b6b276b24372b1b7a132402130ba8571b3b243b73142a0b580ba40324043104210b198ba849184b084a0814081a8418031)) = box12133_8_gram71_run0 := by decide +kernel

private theorem box12133_8_gram71_run : box12133_8_gram70_left.bind (run row12133Orientation.signs 26 0x21b772b6b276b24372b1b7a132402130ba8571b3b243b73142a0b580ba40324043104210b198ba849184b084a0814081a8418031) = box12133_8_gram71_run0 :=
  box12133_8_gram71_run0_eq

def box12133_8_gram71 : Tree 12 := .close 26 0x21b772b6b276b24372b1b7a132402130ba8571b3b243b73142a0b580ba40324043104210b198ba849184b084a0814081a8418031
private theorem box12133_8_gram71_checked : box12133_8_gram71.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram70_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram71_run (by decide +kernel)

private def box12133_8_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram70_right.bind (run row12133Orientation.signs 29 0xa072a2b172b1ba7121b0ba40b24042a5ba85b243b052213054b8b598a041b731b580958032404210b1985098ba84b084908443814081a8418031))).map Grid.toRows)
private def box12133_8_gram72_run0 : Option (Grid 12) := box12133_8_gram72_run0Rows.map Grid.ofRows
private theorem box12133_8_gram72_run0_eq : (box12133_8_gram70_right.bind (run row12133Orientation.signs 29 0xa072a2b172b1ba7121b0ba40b24042a5ba85b243b052213054b8b598a041b731b580958032404210b1985098ba84b084908443814081a8418031)) = box12133_8_gram72_run0 := by decide +kernel

private theorem box12133_8_gram72_run : box12133_8_gram70_right.bind (run row12133Orientation.signs 29 0xa072a2b172b1ba7121b0ba40b24042a5ba85b243b052213054b8b598a041b731b580958032404210b1985098ba84b084908443814081a8418031) = box12133_8_gram72_run0 :=
  box12133_8_gram72_run0_eq

def box12133_8_gram72 : Tree 12 := .close 29 0xa072a2b172b1ba7121b0ba40b24042a5ba85b243b052213054b8b598a041b731b580958032404210b1985098ba84b084908443814081a8418031
private theorem box12133_8_gram72_checked : box12133_8_gram72.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram70_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram72_run (by decide +kernel)

def box12133_8_gram70 : Tree 12 := .split 2 0x42a1a041 1 8 (94263702111541) box12133_8_gram71 box12133_8_gram72
private theorem box12133_8_gram70_checked : box12133_8_gram70.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram69_left = true :=
  Tree.checkToFrom_split_eq box12133_8_gram70_run box12133_8_gram70_left_eq box12133_8_gram70_right_eq box12133_8_gram71_checked box12133_8_gram72_checked

private def box12133_8_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram69_right.bind (run row12133Orientation.signs 1 0xa041))).map Grid.toRows)
private def box12133_8_gram73_run0 : Option (Grid 12) := box12133_8_gram73_run0Rows.map Grid.ofRows
private theorem box12133_8_gram73_run0_eq : (box12133_8_gram69_right.bind (run row12133Orientation.signs 1 0xa041)) = box12133_8_gram73_run0 := by decide +kernel

private theorem box12133_8_gram73_run : box12133_8_gram69_right.bind (run row12133Orientation.signs 1 0xa041) = box12133_8_gram73_run0 :=
  box12133_8_gram73_run0_eq

private def box12133_8_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram73_run0 0 0 1 8 (94263702111541) false).map Grid.toRows)
private def box12133_8_gram73_left : Option (Grid 12) := box12133_8_gram73_leftRows.map Grid.ofRows
private theorem box12133_8_gram73_left_eq : splitChild? row12133Orientation.signs box12133_8_gram73_run0 0 0 1 8 (94263702111541) false = box12133_8_gram73_left := by decide +kernel

private def box12133_8_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_8_gram73_run0 0 0 1 8 (94263702111541) true).map Grid.toRows)
private def box12133_8_gram73_right : Option (Grid 12) := box12133_8_gram73_rightRows.map Grid.ofRows
private theorem box12133_8_gram73_right_eq : splitChild? row12133Orientation.signs box12133_8_gram73_run0 0 0 1 8 (94263702111541) true = box12133_8_gram73_right := by decide +kernel

private def box12133_8_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram73_left.bind (run row12133Orientation.signs 32 0xa2b1ba71a251ba21b72121b021a0ba40b240a21072b642a5a0b451a4b243b062b271b28042508240324054b8b5985198ba8571b360b3b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031))).map Grid.toRows)
private def box12133_8_gram74_run0 : Option (Grid 12) := box12133_8_gram74_run0Rows.map Grid.ofRows
private theorem box12133_8_gram74_run0_eq : (box12133_8_gram73_left.bind (run row12133Orientation.signs 32 0xa2b1ba71a251ba21b72121b021a0ba40b240a21072b642a5a0b451a4b243b062b271b28042508240324054b8b5985198ba8571b360b3b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031)) = box12133_8_gram74_run0 := by decide +kernel

private def box12133_8_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram74_run0.bind (run row12133Orientation.signs 13 0xa2b1ba71a251ba21b72121b021a0ba40b240a21072b642a5a0b4))).map Grid.toRows)
private def box12133_8_gram74_run32 : Option (Grid 12) := box12133_8_gram74_run32Rows.map Grid.ofRows
private theorem box12133_8_gram74_run32_eq : (box12133_8_gram74_run0.bind (run row12133Orientation.signs 13 0xa2b1ba71a251ba21b72121b021a0ba40b240a21072b642a5a0b4)) = box12133_8_gram74_run32 := by decide +kernel

private theorem box12133_8_gram74_run : box12133_8_gram73_left.bind (run row12133Orientation.signs 45 0xa2b1ba71a251ba21b72121b021a0ba40b240a21072b642a5a0b451a4b243b062b271b28042508240324054b8b5985198ba8571b360b3b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031) = box12133_8_gram74_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0xa2b1ba71a251ba21b72121b021a0ba40b240a21072b642a5a0b451a4b243b062b271b28042508240324054b8b5985198ba8571b360b3b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031 box12133_8_gram74_run0_eq (box12133_8_gram74_run32_eq)

def box12133_8_gram74 : Tree 12 := .close 45 0xa2b1ba71a251ba21b72121b021a0ba40b240a21072b642a5a0b451a4b243b062b271b28042508240324054b8b5985198ba8571b360b3b73142a0b5809580a84043104210b1985098ba849184b08490844381a0814081a8418031
private theorem box12133_8_gram74_checked : box12133_8_gram74.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram73_left = true :=
  Tree.checkToFrom_close_eq box12133_8_gram74_run (by decide +kernel)

private def box12133_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_8_gram73_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1a251ba40ba85b1a451a4b05254b8b5985198ba8560b3a041b58095805098b08490844081a8418031))).map Grid.toRows)
private def box12133_8_gram75_run0 : Option (Grid 12) := box12133_8_gram75_run0Rows.map Grid.ofRows
private theorem box12133_8_gram75_run0_eq : (box12133_8_gram73_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1a251ba40ba85b1a451a4b05254b8b5985198ba8560b3a041b58095805098b08490844081a8418031)) = box12133_8_gram75_run0 := by decide +kernel

private theorem box12133_8_gram75_run : box12133_8_gram73_right.bind (run row12133Orientation.signs 23 0x40b8b062b2a1a251ba40ba85b1a451a4b05254b8b5985198ba8560b3a041b58095805098b08490844081a8418031) = box12133_8_gram75_run0 :=
  box12133_8_gram75_run0_eq

def box12133_8_gram75 : Tree 12 := .close 23 0x40b8b062b2a1a251ba40ba85b1a451a4b05254b8b5985198ba8560b3a041b58095805098b08490844081a8418031
private theorem box12133_8_gram75_checked : box12133_8_gram75.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram73_right = true :=
  Tree.checkToFrom_close_eq box12133_8_gram75_run (by decide +kernel)

def box12133_8_gram73 : Tree 12 := .split 1 0xa041 1 8 (94263702111541) box12133_8_gram74 box12133_8_gram75
private theorem box12133_8_gram73_checked : box12133_8_gram73.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram69_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram73_run box12133_8_gram73_left_eq box12133_8_gram73_right_eq box12133_8_gram74_checked box12133_8_gram75_checked

def box12133_8_gram69 : Tree 12 := .split 3 0x9041b4989184 1 10 (91561698861648) box12133_8_gram70 box12133_8_gram73
private theorem box12133_8_gram69_checked : box12133_8_gram69.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram39_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram69_run box12133_8_gram69_left_eq box12133_8_gram69_right_eq box12133_8_gram70_checked box12133_8_gram73_checked

def box12133_8_gram39 : Tree 12 := .split 0 0x0 4 8 (60686629454510) box12133_8_gram40 box12133_8_gram69
theorem box12133_8_gram39_checked : box12133_8_gram39.checkToFrom row12133Orientation.signs (fun _ => false) box12133_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box12133_8_gram39_run box12133_8_gram39_left_eq box12133_8_gram39_right_eq box12133_8_gram40_checked box12133_8_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
