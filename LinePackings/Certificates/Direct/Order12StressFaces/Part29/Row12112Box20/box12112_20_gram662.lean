module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box20.Bounds

/-! # Gram checks for row 12112 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_20_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram661_left.bind (run row12112Orientation.signs 2 0x32856582))).map Grid.toRows)
private def box12112_20_gram662_run0 : Option (Grid 12) := box12112_20_gram662_run0Rows.map Grid.ofRows
private theorem box12112_20_gram662_run0_eq : (box12112_20_gram661_left.bind (run row12112Orientation.signs 2 0x32856582)) = box12112_20_gram662_run0 := by decide +kernel

private theorem box12112_20_gram662_run : box12112_20_gram661_left.bind (run row12112Orientation.signs 2 0x32856582) = box12112_20_gram662_run0 :=
  box12112_20_gram662_run0_eq

private def box12112_20_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram662_run0 0 0 3 6 (88867093120948) false).map Grid.toRows)
private def box12112_20_gram662_left : Option (Grid 12) := box12112_20_gram662_leftRows.map Grid.ofRows
private theorem box12112_20_gram662_left_eq : splitChild? row12112Orientation.signs box12112_20_gram662_run0 0 0 3 6 (88867093120948) false = box12112_20_gram662_left := by decide +kernel

private def box12112_20_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram662_run0 0 0 3 6 (88867093120948) true).map Grid.toRows)
private def box12112_20_gram662_right : Option (Grid 12) := box12112_20_gram662_rightRows.map Grid.ofRows
private theorem box12112_20_gram662_right_eq : splitChild? row12112Orientation.signs box12112_20_gram662_run0 0 0 3 6 (88867093120948) true = box12112_20_gram662_right := by decide +kernel

private theorem box12112_20_gram663_run : box12112_20_gram662_left.bind (run row12112Orientation.signs 0 0x0) = box12112_20_gram662_left :=
  run_from_zero row12112Orientation.signs 0 box12112_20_gram662_left

private def box12112_20_gram663_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram662_left 0 0 2 3 (47574847511677) false).map Grid.toRows)
private def box12112_20_gram663_left : Option (Grid 12) := box12112_20_gram663_leftRows.map Grid.ofRows
private theorem box12112_20_gram663_left_eq : splitChild? row12112Orientation.signs box12112_20_gram662_left 0 0 2 3 (47574847511677) false = box12112_20_gram663_left := by decide +kernel

private def box12112_20_gram663_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram662_left 0 0 2 3 (47574847511677) true).map Grid.toRows)
private def box12112_20_gram663_right : Option (Grid 12) := box12112_20_gram663_rightRows.map Grid.ofRows
private theorem box12112_20_gram663_right_eq : splitChild? row12112Orientation.signs box12112_20_gram662_left 0 0 2 3 (47574847511677) true = box12112_20_gram663_right := by decide +kernel

private def box12112_20_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram663_left.bind (run row12112Orientation.signs 9 0xb387b173b26372835162b832653261322130))).map Grid.toRows)
private def box12112_20_gram664_run0 : Option (Grid 12) := box12112_20_gram664_run0Rows.map Grid.ofRows
private theorem box12112_20_gram664_run0_eq : (box12112_20_gram663_left.bind (run row12112Orientation.signs 9 0xb387b173b26372835162b832653261322130)) = box12112_20_gram664_run0 := by decide +kernel

private theorem box12112_20_gram664_run : box12112_20_gram663_left.bind (run row12112Orientation.signs 9 0xb387b173b26372835162b832653261322130) = box12112_20_gram664_run0 :=
  box12112_20_gram664_run0_eq

private def box12112_20_gram664_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram664_run0 0 0 2 8 (-184759304999175) false).map Grid.toRows)
private def box12112_20_gram664_left : Option (Grid 12) := box12112_20_gram664_leftRows.map Grid.ofRows
private theorem box12112_20_gram664_left_eq : splitChild? row12112Orientation.signs box12112_20_gram664_run0 0 0 2 8 (-184759304999175) false = box12112_20_gram664_left := by decide +kernel

private def box12112_20_gram664_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram664_run0 0 0 2 8 (-184759304999175) true).map Grid.toRows)
private def box12112_20_gram664_right : Option (Grid 12) := box12112_20_gram664_rightRows.map Grid.ofRows
private theorem box12112_20_gram664_right_eq : splitChild? row12112Orientation.signs box12112_20_gram664_run0 0 0 2 8 (-184759304999175) true = box12112_20_gram664_right := by decide +kernel

private def box12112_20_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram664_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram665_run0 : Option (Grid 12) := box12112_20_gram665_run0Rows.map Grid.ofRows
private theorem box12112_20_gram665_run0_eq : (box12112_20_gram664_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram665_run0 := by decide +kernel

private theorem box12112_20_gram665_run : box12112_20_gram664_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram665_run0 :=
  box12112_20_gram665_run0_eq

def box12112_20_gram665 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram665_checked : box12112_20_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram664_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram665_run (by decide +kernel)

private def box12112_20_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram664_right.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b3727285756376b27285756376b272857563b26376b2b362b263b387b873b362))).map Grid.toRows)
private def box12112_20_gram666_run0 : Option (Grid 12) := box12112_20_gram666_run0Rows.map Grid.ofRows
private theorem box12112_20_gram666_run0_eq : (box12112_20_gram664_right.bind (run row12112Orientation.signs 32 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b3727285756376b27285756376b272857563b26376b2b362b263b387b873b362)) = box12112_20_gram666_run0 := by decide +kernel

private def box12112_20_gram666_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram666_run0.bind (run row12112Orientation.signs 12 0x72857563b26376b2b372b36272857563b26376b2b372b362))).map Grid.toRows)
private def box12112_20_gram666_run32 : Option (Grid 12) := box12112_20_gram666_run32Rows.map Grid.ofRows
private theorem box12112_20_gram666_run32_eq : (box12112_20_gram666_run0.bind (run row12112Orientation.signs 12 0x72857563b26376b2b372b36272857563b26376b2b372b362)) = box12112_20_gram666_run32 := by decide +kernel

private theorem box12112_20_gram666_run : box12112_20_gram664_right.bind (run row12112Orientation.signs 44 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b3727285756376b27285756376b272857563b26376b2b362b263b387b873b362) = box12112_20_gram666_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b3727285756376b27285756376b272857563b26376b2b362b263b387b873b362 box12112_20_gram666_run0_eq (box12112_20_gram666_run32_eq)

private def box12112_20_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram666_run32 0 0 3 6 (76987106416912) false).map Grid.toRows)
private def box12112_20_gram666_left : Option (Grid 12) := box12112_20_gram666_leftRows.map Grid.ofRows
private theorem box12112_20_gram666_left_eq : splitChild? row12112Orientation.signs box12112_20_gram666_run32 0 0 3 6 (76987106416912) false = box12112_20_gram666_left := by decide +kernel

private def box12112_20_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram666_run32 0 0 3 6 (76987106416912) true).map Grid.toRows)
private def box12112_20_gram666_right : Option (Grid 12) := box12112_20_gram666_rightRows.map Grid.ofRows
private theorem box12112_20_gram666_right_eq : splitChild? row12112Orientation.signs box12112_20_gram666_run32 0 0 3 6 (76987106416912) true = box12112_20_gram666_right := by decide +kernel

private def box12112_20_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram666_left.bind (run row12112Orientation.signs 13 0x72857563b26376b2b372b36272857563b26376b2b372b362b263))).map Grid.toRows)
private def box12112_20_gram667_run0 : Option (Grid 12) := box12112_20_gram667_run0Rows.map Grid.ofRows
private theorem box12112_20_gram667_run0_eq : (box12112_20_gram666_left.bind (run row12112Orientation.signs 13 0x72857563b26376b2b372b36272857563b26376b2b372b362b263)) = box12112_20_gram667_run0 := by decide +kernel

private theorem box12112_20_gram667_run : box12112_20_gram666_left.bind (run row12112Orientation.signs 13 0x72857563b26376b2b372b36272857563b26376b2b372b362b263) = box12112_20_gram667_run0 :=
  box12112_20_gram667_run0_eq

private def box12112_20_gram667_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram667_run0 0 0 2 3 (35990283187963) false).map Grid.toRows)
private def box12112_20_gram667_left : Option (Grid 12) := box12112_20_gram667_leftRows.map Grid.ofRows
private theorem box12112_20_gram667_left_eq : splitChild? row12112Orientation.signs box12112_20_gram667_run0 0 0 2 3 (35990283187963) false = box12112_20_gram667_left := by decide +kernel

private def box12112_20_gram667_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram667_run0 0 0 2 3 (35990283187963) true).map Grid.toRows)
private def box12112_20_gram667_right : Option (Grid 12) := box12112_20_gram667_rightRows.map Grid.ofRows
private theorem box12112_20_gram667_right_eq : splitChild? row12112Orientation.signs box12112_20_gram667_run0 0 0 2 3 (35990283187963) true = box12112_20_gram667_right := by decide +kernel

private def box12112_20_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram667_left.bind (run row12112Orientation.signs 32 0x325151baa165a6b3b5635163b372b362a352a6326532b132a1325132a3b853b8a2b8a8b5a385a2857285b873b5637563b263516376b2b372b362653253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130))).map Grid.toRows)
private def box12112_20_gram668_run0 : Option (Grid 12) := box12112_20_gram668_run0Rows.map Grid.ofRows
private theorem box12112_20_gram668_run0_eq : (box12112_20_gram667_left.bind (run row12112Orientation.signs 32 0x325151baa165a6b3b5635163b372b362a352a6326532b132a1325132a3b853b8a2b8a8b5a385a2857285b873b5637563b263516376b2b372b362653253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130)) = box12112_20_gram668_run0 := by decide +kernel

private def box12112_20_gram668_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram668_run0.bind (run row12112Orientation.signs 12 0x325151baa165a6b3b5635163b372b362a352a6326532b132))).map Grid.toRows)
private def box12112_20_gram668_run32 : Option (Grid 12) := box12112_20_gram668_run32Rows.map Grid.ofRows
private theorem box12112_20_gram668_run32_eq : (box12112_20_gram668_run0.bind (run row12112Orientation.signs 12 0x325151baa165a6b3b5635163b372b362a352a6326532b132)) = box12112_20_gram668_run32 := by decide +kernel

private theorem box12112_20_gram668_run : box12112_20_gram667_left.bind (run row12112Orientation.signs 44 0x325151baa165a6b3b5635163b372b362a352a6326532b132a1325132a3b853b8a2b8a8b5a385a2857285b873b5637563b263516376b2b372b362653253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130) = box12112_20_gram668_run32 :=
  run_from_eq row12112Orientation.signs 32 12 0x325151baa165a6b3b5635163b372b362a352a6326532b132a1325132a3b853b8a2b8a8b5a385a2857285b873b5637563b263516376b2b372b362653253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130 box12112_20_gram668_run0_eq (box12112_20_gram668_run32_eq)

def box12112_20_gram668 : Tree 12 := .close 44 0x325151baa165a6b3b5635163b372b362a352a6326532b132a1325132a3b853b8a2b8a8b5a385a2857285b873b5637563b263516376b2b372b362653253b8a8b5728572b3b873b5637563b26376b2b372b362653261322130
private theorem box12112_20_gram668_checked : box12112_20_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram667_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram668_run (by decide +kernel)

private def box12112_20_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram667_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b372b172b13251325386918672857583728391837183b26386535382b3729362863265328132613292712130))).map Grid.toRows)
private def box12112_20_gram669_run0 : Option (Grid 12) := box12112_20_gram669_run0Rows.map Grid.ofRows
private theorem box12112_20_gram669_run0_eq : (box12112_20_gram667_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b372b172b13251325386918672857583728391837183b26386535382b3729362863265328132613292712130)) = box12112_20_gram669_run0 := by decide +kernel

private theorem box12112_20_gram669_run : box12112_20_gram667_right.bind (run row12112Orientation.signs 25 0xb1a5a194b563b372b172b13251325386918672857583728391837183b26386535382b3729362863265328132613292712130) = box12112_20_gram669_run0 :=
  box12112_20_gram669_run0_eq

def box12112_20_gram669 : Tree 12 := .close 25 0xb1a5a194b563b372b172b13251325386918672857583728391837183b26386535382b3729362863265328132613292712130
private theorem box12112_20_gram669_checked : box12112_20_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram667_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram669_run (by decide +kernel)

def box12112_20_gram667 : Tree 12 := .split 13 0x72857563b26376b2b372b36272857563b26376b2b372b362b263 2 3 (35990283187963) box12112_20_gram668 box12112_20_gram669
private theorem box12112_20_gram667_checked : box12112_20_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram666_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram667_run box12112_20_gram667_left_eq box12112_20_gram667_right_eq box12112_20_gram668_checked box12112_20_gram669_checked

private def box12112_20_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram666_right.bind (run row12112Orientation.signs 32 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5a285728576b372b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b372b362a7b8728576b3b8737563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36265326132))).map Grid.toRows)
private def box12112_20_gram670_run0 : Option (Grid 12) := box12112_20_gram670_run0Rows.map Grid.ofRows
private theorem box12112_20_gram670_run0_eq : (box12112_20_gram666_right.bind (run row12112Orientation.signs 32 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5a285728576b372b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b372b362a7b8728576b3b8737563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36265326132)) = box12112_20_gram670_run0 := by decide +kernel

private def box12112_20_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram670_run0.bind (run row12112Orientation.signs 32 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5a285728576b372b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372))).map Grid.toRows)
private def box12112_20_gram670_run32 : Option (Grid 12) := box12112_20_gram670_run32Rows.map Grid.ofRows
private theorem box12112_20_gram670_run32_eq : (box12112_20_gram670_run0.bind (run row12112Orientation.signs 32 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5a285728576b372b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372)) = box12112_20_gram670_run32 := by decide +kernel

private def box12112_20_gram670_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram670_run32.bind (run row12112Orientation.signs 32 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5))).map Grid.toRows)
private def box12112_20_gram670_run64 : Option (Grid 12) := box12112_20_gram670_run64Rows.map Grid.ofRows
private theorem box12112_20_gram670_run64_eq : (box12112_20_gram670_run32.bind (run row12112Orientation.signs 32 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5)) = box12112_20_gram670_run64 := by decide +kernel

private def box12112_20_gram670_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram670_run64.bind (run row12112Orientation.signs 28 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8))).map Grid.toRows)
private def box12112_20_gram670_run96 : Option (Grid 12) := box12112_20_gram670_run96Rows.map Grid.ofRows
private theorem box12112_20_gram670_run96_eq : (box12112_20_gram670_run64.bind (run row12112Orientation.signs 28 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8)) = box12112_20_gram670_run96 := by decide +kernel

private theorem box12112_20_gram670_run : box12112_20_gram666_right.bind (run row12112Orientation.signs 124 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5a285728576b372b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b372b362a7b8728576b3b8737563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36265326132) = box12112_20_gram670_run96 :=
  run_from_eq row12112Orientation.signs 32 92 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5a285728576b372b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b372b362a7b8728576b3b8737563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36265326132 box12112_20_gram670_run0_eq (run_from_eq row12112Orientation.signs 32 60 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5a285728576b372b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372 box12112_20_gram670_run32_eq (run_from_eq row12112Orientation.signs 32 28 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5 box12112_20_gram670_run64_eq (box12112_20_gram670_run96_eq)))

def box12112_20_gram670 : Tree 12 := .close 124 0xb1a4b4a3b432b1324251a321432142a5215351baa2b842969286a865b5838673b563516386536532b132a132a32154baa6b8a3b853b8a2b8a285a865a36576b3b873b563b263b372b3626532a132a6b8a3b853b8a8b5a3b57285b583b8738673b5637563b263b372b362a6327632653253b8a2b8a8b5a3b5a285728576b372b3b583b873b5637563b263b372b3626532a3b853b8a8b5728576b3b873b5637563b263b372b362653253b8728576b3b873b5637563b263b372b362653253b8a3b7728576b3b873b5637563b263b372b362a7b8728576b3b8737563b26376b2b372b362a8b57285b873b5637563b26376b2b372b36265326132
private theorem box12112_20_gram670_checked : box12112_20_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram666_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram670_run (by decide +kernel)

def box12112_20_gram666 : Tree 12 := .split 44 0x72857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b372b36272857563b26376b2b3727285756376b27285756376b272857563b26376b2b362b263b387b873b362 3 6 (76987106416912) box12112_20_gram667 box12112_20_gram670
private theorem box12112_20_gram666_checked : box12112_20_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram664_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram666_run box12112_20_gram666_left_eq box12112_20_gram666_right_eq box12112_20_gram667_checked box12112_20_gram670_checked

def box12112_20_gram664 : Tree 12 := .split 9 0xb387b173b26372835162b832653261322130 2 8 (-184759304999175) box12112_20_gram665 box12112_20_gram666
private theorem box12112_20_gram664_checked : box12112_20_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram663_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram664_run box12112_20_gram664_left_eq box12112_20_gram664_right_eq box12112_20_gram665_checked box12112_20_gram666_checked

private def box12112_20_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram663_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram671_run0 : Option (Grid 12) := box12112_20_gram671_run0Rows.map Grid.ofRows
private theorem box12112_20_gram671_run0_eq : (box12112_20_gram663_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram671_run0 := by decide +kernel

private theorem box12112_20_gram671_run : box12112_20_gram663_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram671_run0 :=
  box12112_20_gram671_run0_eq

def box12112_20_gram671 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram671_checked : box12112_20_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram663_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram671_run (by decide +kernel)

def box12112_20_gram663 : Tree 12 := .split 0 0x0 2 3 (47574847511677) box12112_20_gram664 box12112_20_gram671
private theorem box12112_20_gram663_checked : box12112_20_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram662_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram663_run box12112_20_gram663_left_eq box12112_20_gram663_right_eq box12112_20_gram664_checked box12112_20_gram671_checked

private def box12112_20_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram662_right.bind (run row12112Orientation.signs 17 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b387b873b362b263))).map Grid.toRows)
private def box12112_20_gram672_run0 : Option (Grid 12) := box12112_20_gram672_run0Rows.map Grid.ofRows
private theorem box12112_20_gram672_run0_eq : (box12112_20_gram662_right.bind (run row12112Orientation.signs 17 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b387b873b362b263)) = box12112_20_gram672_run0 := by decide +kernel

private theorem box12112_20_gram672_run : box12112_20_gram662_right.bind (run row12112Orientation.signs 17 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b387b873b362b263) = box12112_20_gram672_run0 :=
  box12112_20_gram672_run0_eq

private def box12112_20_gram672_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram672_run0 0 0 2 3 (47574847511677) false).map Grid.toRows)
private def box12112_20_gram672_left : Option (Grid 12) := box12112_20_gram672_leftRows.map Grid.ofRows
private theorem box12112_20_gram672_left_eq : splitChild? row12112Orientation.signs box12112_20_gram672_run0 0 0 2 3 (47574847511677) false = box12112_20_gram672_left := by decide +kernel

private def box12112_20_gram672_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram672_run0 0 0 2 3 (47574847511677) true).map Grid.toRows)
private def box12112_20_gram672_right : Option (Grid 12) := box12112_20_gram672_rightRows.map Grid.ofRows
private theorem box12112_20_gram672_right_eq : splitChild? row12112Orientation.signs box12112_20_gram672_run0 0 0 2 3 (47574847511677) true = box12112_20_gram672_right := by decide +kernel

private def box12112_20_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram672_left.bind (run row12112Orientation.signs 32 0x76b35163b36265325120a7b853b8b873b2635063b362b532653253b8b387b873b563b263b362653253b8b387b873b563b263b362b387a285b873b263b362b387b873b263b362b387b873b263b3626532613260322130))).map Grid.toRows)
private def box12112_20_gram673_run0 : Option (Grid 12) := box12112_20_gram673_run0Rows.map Grid.ofRows
private theorem box12112_20_gram673_run0_eq : (box12112_20_gram672_left.bind (run row12112Orientation.signs 32 0x76b35163b36265325120a7b853b8b873b2635063b362b532653253b8b387b873b563b263b362653253b8b387b873b563b263b362b387a285b873b263b362b387b873b263b362b387b873b263b3626532613260322130)) = box12112_20_gram673_run0 := by decide +kernel

private def box12112_20_gram673_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram673_run0.bind (run row12112Orientation.signs 11 0x76b35163b36265325120a7b853b8b873b2635063b362))).map Grid.toRows)
private def box12112_20_gram673_run32 : Option (Grid 12) := box12112_20_gram673_run32Rows.map Grid.ofRows
private theorem box12112_20_gram673_run32_eq : (box12112_20_gram673_run0.bind (run row12112Orientation.signs 11 0x76b35163b36265325120a7b853b8b873b2635063b362)) = box12112_20_gram673_run32 := by decide +kernel

private theorem box12112_20_gram673_run : box12112_20_gram672_left.bind (run row12112Orientation.signs 43 0x76b35163b36265325120a7b853b8b873b2635063b362b532653253b8b387b873b563b263b362653253b8b387b873b563b263b362b387a285b873b263b362b387b873b263b362b387b873b263b3626532613260322130) = box12112_20_gram673_run32 :=
  run_from_eq row12112Orientation.signs 32 11 0x76b35163b36265325120a7b853b8b873b2635063b362b532653253b8b387b873b563b263b362653253b8b387b873b563b263b362b387a285b873b263b362b387b873b263b362b387b873b263b3626532613260322130 box12112_20_gram673_run0_eq (box12112_20_gram673_run32_eq)

private def box12112_20_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram673_run32 0 0 2 8 (-184759304999175) false).map Grid.toRows)
private def box12112_20_gram673_left : Option (Grid 12) := box12112_20_gram673_leftRows.map Grid.ofRows
private theorem box12112_20_gram673_left_eq : splitChild? row12112Orientation.signs box12112_20_gram673_run32 0 0 2 8 (-184759304999175) false = box12112_20_gram673_left := by decide +kernel

private def box12112_20_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_20_gram673_run32 0 0 2 8 (-184759304999175) true).map Grid.toRows)
private def box12112_20_gram673_right : Option (Grid 12) := box12112_20_gram673_rightRows.map Grid.ofRows
private theorem box12112_20_gram673_right_eq : splitChild? row12112Orientation.signs box12112_20_gram673_run32 0 0 2 8 (-184759304999175) true = box12112_20_gram673_right := by decide +kernel

private def box12112_20_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram673_left.bind (run row12112Orientation.signs 1 0x8120))).map Grid.toRows)
private def box12112_20_gram674_run0 : Option (Grid 12) := box12112_20_gram674_run0Rows.map Grid.ofRows
private theorem box12112_20_gram674_run0_eq : (box12112_20_gram673_left.bind (run row12112Orientation.signs 1 0x8120)) = box12112_20_gram674_run0 := by decide +kernel

private theorem box12112_20_gram674_run : box12112_20_gram673_left.bind (run row12112Orientation.signs 1 0x8120) = box12112_20_gram674_run0 :=
  box12112_20_gram674_run0_eq

def box12112_20_gram674 : Tree 12 := .close 1 0x8120
private theorem box12112_20_gram674_checked : box12112_20_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram673_left = true :=
  Tree.checkToFrom_close_eq box12112_20_gram674_run (by decide +kernel)

private def box12112_20_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram673_right.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8728572b3b873b5637563b263b372b36253b8a3b7a8b57285b583b8737563b263b532))).map Grid.toRows)
private def box12112_20_gram675_run0 : Option (Grid 12) := box12112_20_gram675_run0Rows.map Grid.ofRows
private theorem box12112_20_gram675_run0_eq : (box12112_20_gram673_right.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8728572b3b873b5637563b263b372b36253b8a3b7a8b57285b583b8737563b263b532)) = box12112_20_gram675_run0 := by decide +kernel

private def box12112_20_gram675_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram675_run0.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5))).map Grid.toRows)
private def box12112_20_gram675_run32 : Option (Grid 12) := box12112_20_gram675_run32Rows.map Grid.ofRows
private theorem box12112_20_gram675_run32_eq : (box12112_20_gram675_run0.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5)) = box12112_20_gram675_run32 := by decide +kernel

private def box12112_20_gram675_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram675_run32.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2))).map Grid.toRows)
private def box12112_20_gram675_run64 : Option (Grid 12) := box12112_20_gram675_run64Rows.map Grid.ofRows
private theorem box12112_20_gram675_run64_eq : (box12112_20_gram675_run32.bind (run row12112Orientation.signs 32 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2)) = box12112_20_gram675_run64 := by decide +kernel

private def box12112_20_gram675_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram675_run64.bind (run row12112Orientation.signs 24 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b873))).map Grid.toRows)
private def box12112_20_gram675_run96 : Option (Grid 12) := box12112_20_gram675_run96Rows.map Grid.ofRows
private theorem box12112_20_gram675_run96_eq : (box12112_20_gram675_run64.bind (run row12112Orientation.signs 24 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b873)) = box12112_20_gram675_run96 := by decide +kernel

private theorem box12112_20_gram675_run : box12112_20_gram673_right.bind (run row12112Orientation.signs 120 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8728572b3b873b5637563b263b372b36253b8a3b7a8b57285b583b8737563b263b532) = box12112_20_gram675_run96 :=
  run_from_eq row12112Orientation.signs 32 88 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8728572b3b873b5637563b263b372b36253b8a3b7a8b57285b583b8737563b263b532 box12112_20_gram675_run0_eq (run_from_eq row12112Orientation.signs 32 56 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5 box12112_20_gram675_run32_eq (run_from_eq row12112Orientation.signs 32 24 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2 box12112_20_gram675_run64_eq (box12112_20_gram675_run96_eq)))

def box12112_20_gram675 : Tree 12 := .close 120 0xa4b3b4a3a3b243b2b372b362b43242b142a14251a3214321213054ba51baa2b832b642a57285a865a16586b3b183b8737563b2638653a25376b2b372b3628152b5326532b132613251324251a321213054baa6b853b8a2b832b651a67285a865a16572b3b8737563b2638653a25376b2b372b362b532653261325132a3212130a6b853b832b6a8b5728572b3b583b8737563b2638653a25376b2b372b362a632b5326532a132a3b853b8a2b832b6a8b5a3b5728572b3b583b8737563b263a25376b2b372b362b5326532a3b853b8728572b3b873b5637563b263b372b36253b8a3b7a8b57285b583b8737563b263b532
private theorem box12112_20_gram675_checked : box12112_20_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram675_run (by decide +kernel)

def box12112_20_gram673 : Tree 12 := .split 43 0x76b35163b36265325120a7b853b8b873b2635063b362b532653253b8b387b873b563b263b362653253b8b387b873b563b263b362b387a285b873b263b362b387b873b263b362b387b873b263b3626532613260322130 2 8 (-184759304999175) box12112_20_gram674 box12112_20_gram675
private theorem box12112_20_gram673_checked : box12112_20_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram672_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram673_run box12112_20_gram673_left_eq box12112_20_gram673_right_eq box12112_20_gram674_checked box12112_20_gram675_checked

private def box12112_20_gram676_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_20_gram672_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_20_gram676_run0 : Option (Grid 12) := box12112_20_gram676_run0Rows.map Grid.ofRows
private theorem box12112_20_gram676_run0_eq : (box12112_20_gram672_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_20_gram676_run0 := by decide +kernel

private theorem box12112_20_gram676_run : box12112_20_gram672_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_20_gram676_run0 :=
  box12112_20_gram676_run0_eq

def box12112_20_gram676 : Tree 12 := .close 1 0x8032
private theorem box12112_20_gram676_checked : box12112_20_gram676.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram672_right = true :=
  Tree.checkToFrom_close_eq box12112_20_gram676_run (by decide +kernel)

def box12112_20_gram672 : Tree 12 := .split 17 0xb387b873b263b362b387b873b263b362b387b873b263b387b873b387b873b362b263 2 3 (47574847511677) box12112_20_gram673 box12112_20_gram676
private theorem box12112_20_gram672_checked : box12112_20_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram662_right = true :=
  Tree.checkToFrom_split_eq box12112_20_gram672_run box12112_20_gram672_left_eq box12112_20_gram672_right_eq box12112_20_gram673_checked box12112_20_gram676_checked

def box12112_20_gram662 : Tree 12 := .split 2 0x32856582 3 6 (88867093120948) box12112_20_gram663 box12112_20_gram672
theorem box12112_20_gram662_checked : box12112_20_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_20_gram661_left = true :=
  Tree.checkToFrom_split_eq box12112_20_gram662_run box12112_20_gram662_left_eq box12112_20_gram662_right_eq box12112_20_gram663_checked box12112_20_gram672_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
