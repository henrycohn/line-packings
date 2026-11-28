module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box14.Bounds

/-! # Gram checks for row 12112 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_14_gram456_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram428_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130))).map Grid.toRows)
private def box12112_14_gram456_run0 : Option (Grid 12) := box12112_14_gram456_run0Rows.map Grid.ofRows
private theorem box12112_14_gram456_run0_eq : (box12112_14_gram428_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130)) = box12112_14_gram456_run0 := by decide +kernel

private theorem box12112_14_gram456_run : box12112_14_gram428_right.bind (run row12112Orientation.signs 6 0x513272835162653261322130) = box12112_14_gram456_run0 :=
  box12112_14_gram456_run0_eq

private def box12112_14_gram456_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram456_run0 0 0 3 6 (39037442363796) false).map Grid.toRows)
private def box12112_14_gram456_left : Option (Grid 12) := box12112_14_gram456_leftRows.map Grid.ofRows
private theorem box12112_14_gram456_left_eq : splitChild? row12112Orientation.signs box12112_14_gram456_run0 0 0 3 6 (39037442363796) false = box12112_14_gram456_left := by decide +kernel

private def box12112_14_gram456_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram456_run0 0 0 3 6 (39037442363796) true).map Grid.toRows)
private def box12112_14_gram456_right : Option (Grid 12) := box12112_14_gram456_rightRows.map Grid.ofRows
private theorem box12112_14_gram456_right_eq : splitChild? row12112Orientation.signs box12112_14_gram456_run0 0 0 3 6 (39037442363796) true = box12112_14_gram456_right := by decide +kernel

private theorem box12112_14_gram457_run : box12112_14_gram456_left.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram456_left :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram456_left

private def box12112_14_gram457_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram456_left 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram457_left : Option (Grid 12) := box12112_14_gram457_leftRows.map Grid.ofRows
private theorem box12112_14_gram457_left_eq : splitChild? row12112Orientation.signs box12112_14_gram456_left 0 0 2 8 (-137029133327611) false = box12112_14_gram457_left := by decide +kernel

private def box12112_14_gram457_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram456_left 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram457_right : Option (Grid 12) := box12112_14_gram457_rightRows.map Grid.ofRows
private theorem box12112_14_gram457_right_eq : splitChild? row12112Orientation.signs box12112_14_gram456_left 0 0 2 8 (-137029133327611) true = box12112_14_gram457_right := by decide +kernel

private def box12112_14_gram458_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram457_left.bind (run row12112Orientation.signs 9 0x728591839362927175217285752172838132))).map Grid.toRows)
private def box12112_14_gram458_run0 : Option (Grid 12) := box12112_14_gram458_run0Rows.map Grid.ofRows
private theorem box12112_14_gram458_run0_eq : (box12112_14_gram457_left.bind (run row12112Orientation.signs 9 0x728591839362927175217285752172838132)) = box12112_14_gram458_run0 := by decide +kernel

private theorem box12112_14_gram458_run : box12112_14_gram457_left.bind (run row12112Orientation.signs 9 0x728591839362927175217285752172838132) = box12112_14_gram458_run0 :=
  box12112_14_gram458_run0_eq

private def box12112_14_gram458_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram458_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram458_left : Option (Grid 12) := box12112_14_gram458_leftRows.map Grid.ofRows
private theorem box12112_14_gram458_left_eq : splitChild? row12112Orientation.signs box12112_14_gram458_run0 0 0 2 3 (63567992933218) false = box12112_14_gram458_left := by decide +kernel

private def box12112_14_gram458_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram458_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram458_right : Option (Grid 12) := box12112_14_gram458_rightRows.map Grid.ofRows
private theorem box12112_14_gram458_right_eq : splitChild? row12112Orientation.signs box12112_14_gram458_run0 0 0 2 3 (63567992933218) true = box12112_14_gram458_right := by decide +kernel

private def box12112_14_gram459_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram458_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130))).map Grid.toRows)
private def box12112_14_gram459_run0 : Option (Grid 12) := box12112_14_gram459_run0Rows.map Grid.ofRows
private theorem box12112_14_gram459_run0_eq : (box12112_14_gram458_left.bind (run row12112Orientation.signs 32 0x51bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130)) = box12112_14_gram459_run0 := by decide +kernel

private def box12112_14_gram459_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram459_run0.bind (run row12112Orientation.signs 3 0x51bab1a5b563))).map Grid.toRows)
private def box12112_14_gram459_run32 : Option (Grid 12) := box12112_14_gram459_run32Rows.map Grid.ofRows
private theorem box12112_14_gram459_run32_eq : (box12112_14_gram459_run0.bind (run row12112Orientation.signs 3 0x51bab1a5b563)) = box12112_14_gram459_run32 := by decide +kernel

private theorem box12112_14_gram459_run : box12112_14_gram458_left.bind (run row12112Orientation.signs 35 0x51bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130) = box12112_14_gram459_run32 :=
  run_from_eq row12112Orientation.signs 32 3 0x51bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130 box12112_14_gram459_run0_eq (box12112_14_gram459_run32_eq)

def box12112_14_gram459 : Tree 12 := .close 35 0x51bab1a5b563b372b172a152a2b1b321b1a5b563b263b372b1727132b263b3727285b263b37275217285a194728391837183b2639362b1628152753265328132613251322130
private theorem box12112_14_gram459_checked : box12112_14_gram459.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram458_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram459_run (by decide +kernel)

private def box12112_14_gram460_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram458_right.bind (run row12112Orientation.signs 7 0x8032829692868673863292712130))).map Grid.toRows)
private def box12112_14_gram460_run0 : Option (Grid 12) := box12112_14_gram460_run0Rows.map Grid.ofRows
private theorem box12112_14_gram460_run0_eq : (box12112_14_gram458_right.bind (run row12112Orientation.signs 7 0x8032829692868673863292712130)) = box12112_14_gram460_run0 := by decide +kernel

private theorem box12112_14_gram460_run : box12112_14_gram458_right.bind (run row12112Orientation.signs 7 0x8032829692868673863292712130) = box12112_14_gram460_run0 :=
  box12112_14_gram460_run0_eq

def box12112_14_gram460 : Tree 12 := .close 7 0x8032829692868673863292712130
private theorem box12112_14_gram460_checked : box12112_14_gram460.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram458_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram460_run (by decide +kernel)

def box12112_14_gram458 : Tree 12 := .split 9 0x728591839362927175217285752172838132 2 3 (63567992933218) box12112_14_gram459 box12112_14_gram460
private theorem box12112_14_gram458_checked : box12112_14_gram458.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram457_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram458_run box12112_14_gram458_left_eq box12112_14_gram458_right_eq box12112_14_gram459_checked box12112_14_gram460_checked

private theorem box12112_14_gram461_run : box12112_14_gram457_right.bind (run row12112Orientation.signs 0 0x0) = box12112_14_gram457_right :=
  run_from_zero row12112Orientation.signs 0 box12112_14_gram457_right

private def box12112_14_gram461_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram457_right 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram461_left : Option (Grid 12) := box12112_14_gram461_leftRows.map Grid.ofRows
private theorem box12112_14_gram461_left_eq : splitChild? row12112Orientation.signs box12112_14_gram457_right 0 0 2 3 (63567992933218) false = box12112_14_gram461_left := by decide +kernel

private def box12112_14_gram461_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram457_right 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram461_right : Option (Grid 12) := box12112_14_gram461_rightRows.map Grid.ofRows
private theorem box12112_14_gram461_right_eq : splitChild? row12112Orientation.signs box12112_14_gram457_right 0 0 2 3 (63567992933218) true = box12112_14_gram461_right := by decide +kernel

private def box12112_14_gram462_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram461_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130))).map Grid.toRows)
private def box12112_14_gram462_run0 : Option (Grid 12) := box12112_14_gram462_run0Rows.map Grid.ofRows
private theorem box12112_14_gram462_run0_eq : (box12112_14_gram461_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130)) = box12112_14_gram462_run0 := by decide +kernel

private theorem box12112_14_gram462_run : box12112_14_gram461_left.bind (run row12112Orientation.signs 6 0x7283b1628152613251322130) = box12112_14_gram462_run0 :=
  box12112_14_gram462_run0_eq

private def box12112_14_gram462_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram462_run0 0 0 3 6 (27071641644031) false).map Grid.toRows)
private def box12112_14_gram462_left : Option (Grid 12) := box12112_14_gram462_leftRows.map Grid.ofRows
private theorem box12112_14_gram462_left_eq : splitChild? row12112Orientation.signs box12112_14_gram462_run0 0 0 3 6 (27071641644031) false = box12112_14_gram462_left := by decide +kernel

private def box12112_14_gram462_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram462_run0 0 0 3 6 (27071641644031) true).map Grid.toRows)
private def box12112_14_gram462_right : Option (Grid 12) := box12112_14_gram462_rightRows.map Grid.ofRows
private theorem box12112_14_gram462_right_eq : splitChild? row12112Orientation.signs box12112_14_gram462_run0 0 0 3 6 (27071641644031) true = box12112_14_gram462_right := by decide +kernel

private def box12112_14_gram463_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram462_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532))).map Grid.toRows)
private def box12112_14_gram463_run0 : Option (Grid 12) := box12112_14_gram463_run0Rows.map Grid.ofRows
private theorem box12112_14_gram463_run0_eq : (box12112_14_gram462_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532)) = box12112_14_gram463_run0 := by decide +kernel

private theorem box12112_14_gram463_run : box12112_14_gram462_left.bind (run row12112Orientation.signs 5 0x728575637683b2636532) = box12112_14_gram463_run0 :=
  box12112_14_gram463_run0_eq

private def box12112_14_gram463_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram463_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram463_left : Option (Grid 12) := box12112_14_gram463_leftRows.map Grid.ofRows
private theorem box12112_14_gram463_left_eq : splitChild? row12112Orientation.signs box12112_14_gram463_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram463_left := by decide +kernel

private def box12112_14_gram463_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram463_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram463_right : Option (Grid 12) := box12112_14_gram463_rightRows.map Grid.ofRows
private theorem box12112_14_gram463_right_eq : splitChild? row12112Orientation.signs box12112_14_gram463_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram463_right := by decide +kernel

private def box12112_14_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram463_left.bind (run row12112Orientation.signs 27 0xb172713272b1b1a5a1949183b563b263b372b17293627132927172839183b263b3729362713292717285b263b3727521728572838132))).map Grid.toRows)
private def box12112_14_gram464_run0 : Option (Grid 12) := box12112_14_gram464_run0Rows.map Grid.ofRows
private theorem box12112_14_gram464_run0_eq : (box12112_14_gram463_left.bind (run row12112Orientation.signs 27 0xb172713272b1b1a5a1949183b563b263b372b17293627132927172839183b263b3729362713292717285b263b3727521728572838132)) = box12112_14_gram464_run0 := by decide +kernel

private theorem box12112_14_gram464_run : box12112_14_gram463_left.bind (run row12112Orientation.signs 27 0xb172713272b1b1a5a1949183b563b263b372b17293627132927172839183b263b3729362713292717285b263b3727521728572838132) = box12112_14_gram464_run0 :=
  box12112_14_gram464_run0_eq

def box12112_14_gram464 : Tree 12 := .close 27 0xb172713272b1b1a5a1949183b563b263b372b17293627132927172839183b263b3729362713292717285b263b3727521728572838132
private theorem box12112_14_gram464_checked : box12112_14_gram464.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram463_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram464_run (by decide +kernel)

private def box12112_14_gram465_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram463_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b372a194728371835382918251828132))).map Grid.toRows)
private def box12112_14_gram465_run0 : Option (Grid 12) := box12112_14_gram465_run0Rows.map Grid.ofRows
private theorem box12112_14_gram465_run0_eq : (box12112_14_gram463_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b372a194728371835382918251828132)) = box12112_14_gram465_run0 := by decide +kernel

private theorem box12112_14_gram465_run : box12112_14_gram463_right.bind (run row12112Orientation.signs 12 0x21b7b1a5b563b263b372a194728371835382918251828132) = box12112_14_gram465_run0 :=
  box12112_14_gram465_run0_eq

def box12112_14_gram465 : Tree 12 := .close 12 0x21b7b1a5b563b263b372a194728371835382918251828132
private theorem box12112_14_gram465_checked : box12112_14_gram465.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram463_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram465_run (by decide +kernel)

def box12112_14_gram463 : Tree 12 := .split 5 0x728575637683b2636532 2 8 (-125440880142128) box12112_14_gram464 box12112_14_gram465
private theorem box12112_14_gram463_checked : box12112_14_gram463.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram462_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram463_run box12112_14_gram463_left_eq box12112_14_gram463_right_eq box12112_14_gram464_checked box12112_14_gram465_checked

private def box12112_14_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram462_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3729362b263b3729271728575637683b2636532))).map Grid.toRows)
private def box12112_14_gram466_run0 : Option (Grid 12) := box12112_14_gram466_run0Rows.map Grid.ofRows
private theorem box12112_14_gram466_run0_eq : (box12112_14_gram462_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3729362b263b3729271728575637683b2636532)) = box12112_14_gram466_run0 := by decide +kernel

private theorem box12112_14_gram466_run : box12112_14_gram462_right.bind (run row12112Orientation.signs 19 0xb263b372b263b372b263b372b263b372b263b3729362b263b3729271728575637683b2636532) = box12112_14_gram466_run0 :=
  box12112_14_gram466_run0_eq

private def box12112_14_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram466_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram466_left : Option (Grid 12) := box12112_14_gram466_leftRows.map Grid.ofRows
private theorem box12112_14_gram466_left_eq : splitChild? row12112Orientation.signs box12112_14_gram466_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram466_left := by decide +kernel

private def box12112_14_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram466_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram466_right : Option (Grid 12) := box12112_14_gram466_rightRows.map Grid.ofRows
private theorem box12112_14_gram466_right_eq : splitChild? row12112Orientation.signs box12112_14_gram466_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram466_right := by decide +kernel

private def box12112_14_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram466_left.bind (run row12112Orientation.signs 25 0x21838173217371b27132b1a5a19472839183b563b263b37293629271b321b1a57285a19472839183b563b263b372b1328132))).map Grid.toRows)
private def box12112_14_gram467_run0 : Option (Grid 12) := box12112_14_gram467_run0Rows.map Grid.ofRows
private theorem box12112_14_gram467_run0_eq : (box12112_14_gram466_left.bind (run row12112Orientation.signs 25 0x21838173217371b27132b1a5a19472839183b563b263b37293629271b321b1a57285a19472839183b563b263b372b1328132)) = box12112_14_gram467_run0 := by decide +kernel

private theorem box12112_14_gram467_run : box12112_14_gram466_left.bind (run row12112Orientation.signs 25 0x21838173217371b27132b1a5a19472839183b563b263b37293629271b321b1a57285a19472839183b563b263b372b1328132) = box12112_14_gram467_run0 :=
  box12112_14_gram467_run0_eq

def box12112_14_gram467 : Tree 12 := .close 25 0x21838173217371b27132b1a5a19472839183b563b263b37293629271b321b1a57285a19472839183b563b263b372b1328132
private theorem box12112_14_gram467_checked : box12112_14_gram467.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram466_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram467_run (by decide +kernel)

private def box12112_14_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram466_right.bind (run row12112Orientation.signs 14 0xb372b362b271b1a5a19472837183b563538291825182b372b1328132))).map Grid.toRows)
private def box12112_14_gram468_run0 : Option (Grid 12) := box12112_14_gram468_run0Rows.map Grid.ofRows
private theorem box12112_14_gram468_run0_eq : (box12112_14_gram466_right.bind (run row12112Orientation.signs 14 0xb372b362b271b1a5a19472837183b563538291825182b372b1328132)) = box12112_14_gram468_run0 := by decide +kernel

private theorem box12112_14_gram468_run : box12112_14_gram466_right.bind (run row12112Orientation.signs 14 0xb372b362b271b1a5a19472837183b563538291825182b372b1328132) = box12112_14_gram468_run0 :=
  box12112_14_gram468_run0_eq

def box12112_14_gram468 : Tree 12 := .close 14 0xb372b362b271b1a5a19472837183b563538291825182b372b1328132
private theorem box12112_14_gram468_checked : box12112_14_gram468.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram466_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram468_run (by decide +kernel)

def box12112_14_gram466 : Tree 12 := .split 19 0xb263b372b263b372b263b372b263b372b263b3729362b263b3729271728575637683b2636532 2 8 (-125440880142128) box12112_14_gram467 box12112_14_gram468
private theorem box12112_14_gram466_checked : box12112_14_gram466.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram462_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram466_run box12112_14_gram466_left_eq box12112_14_gram466_right_eq box12112_14_gram467_checked box12112_14_gram468_checked

def box12112_14_gram462 : Tree 12 := .split 6 0x7283b1628152613251322130 3 6 (27071641644031) box12112_14_gram463 box12112_14_gram466
private theorem box12112_14_gram462_checked : box12112_14_gram462.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram461_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram462_run box12112_14_gram462_left_eq box12112_14_gram462_right_eq box12112_14_gram463_checked box12112_14_gram466_checked

private def box12112_14_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram461_right.bind (run row12112Orientation.signs 14 0x9271728575217285752172837183b162865281528132613251322130))).map Grid.toRows)
private def box12112_14_gram469_run0 : Option (Grid 12) := box12112_14_gram469_run0Rows.map Grid.ofRows
private theorem box12112_14_gram469_run0_eq : (box12112_14_gram461_right.bind (run row12112Orientation.signs 14 0x9271728575217285752172837183b162865281528132613251322130)) = box12112_14_gram469_run0 := by decide +kernel

private theorem box12112_14_gram469_run : box12112_14_gram461_right.bind (run row12112Orientation.signs 14 0x9271728575217285752172837183b162865281528132613251322130) = box12112_14_gram469_run0 :=
  box12112_14_gram469_run0_eq

private def box12112_14_gram469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram469_run0 0 0 3 6 (27071641644031) false).map Grid.toRows)
private def box12112_14_gram469_left : Option (Grid 12) := box12112_14_gram469_leftRows.map Grid.ofRows
private theorem box12112_14_gram469_left_eq : splitChild? row12112Orientation.signs box12112_14_gram469_run0 0 0 3 6 (27071641644031) false = box12112_14_gram469_left := by decide +kernel

private def box12112_14_gram469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram469_run0 0 0 3 6 (27071641644031) true).map Grid.toRows)
private def box12112_14_gram469_right : Option (Grid 12) := box12112_14_gram469_rightRows.map Grid.ofRows
private theorem box12112_14_gram469_right_eq : splitChild? row12112Orientation.signs box12112_14_gram469_run0 0 0 3 6 (27071641644031) true = box12112_14_gram469_right := by decide +kernel

private def box12112_14_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram469_left.bind (run row12112Orientation.signs 10 0x90717063a1947683918393629062863261326032))).map Grid.toRows)
private def box12112_14_gram470_run0 : Option (Grid 12) := box12112_14_gram470_run0Rows.map Grid.ofRows
private theorem box12112_14_gram470_run0_eq : (box12112_14_gram469_left.bind (run row12112Orientation.signs 10 0x90717063a1947683918393629062863261326032)) = box12112_14_gram470_run0 := by decide +kernel

private theorem box12112_14_gram470_run : box12112_14_gram469_left.bind (run row12112Orientation.signs 10 0x90717063a1947683918393629062863261326032) = box12112_14_gram470_run0 :=
  box12112_14_gram470_run0_eq

private def box12112_14_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram470_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram470_left : Option (Grid 12) := box12112_14_gram470_leftRows.map Grid.ofRows
private theorem box12112_14_gram470_left_eq : splitChild? row12112Orientation.signs box12112_14_gram470_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram470_left := by decide +kernel

private def box12112_14_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram470_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram470_right : Option (Grid 12) := box12112_14_gram470_rightRows.map Grid.ofRows
private theorem box12112_14_gram470_right_eq : splitChild? row12112Orientation.signs box12112_14_gram470_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram470_right := by decide +kernel

private def box12112_14_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram470_left.bind (run row12112Orientation.signs 20 0x61946483849143918690819391838063869293629062927190719286728391837183863281328690))).map Grid.toRows)
private def box12112_14_gram471_run0 : Option (Grid 12) := box12112_14_gram471_run0Rows.map Grid.ofRows
private theorem box12112_14_gram471_run0_eq : (box12112_14_gram470_left.bind (run row12112Orientation.signs 20 0x61946483849143918690819391838063869293629062927190719286728391837183863281328690)) = box12112_14_gram471_run0 := by decide +kernel

private theorem box12112_14_gram471_run : box12112_14_gram470_left.bind (run row12112Orientation.signs 20 0x61946483849143918690819391838063869293629062927190719286728391837183863281328690) = box12112_14_gram471_run0 :=
  box12112_14_gram471_run0_eq

def box12112_14_gram471 : Tree 12 := .close 20 0x61946483849143918690819391838063869293629062927190719286728391837183863281328690
private theorem box12112_14_gram471_checked : box12112_14_gram471.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram470_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram471_run (by decide +kernel)

private def box12112_14_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram470_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285b372752172857183b26381528132))).map Grid.toRows)
private def box12112_14_gram472_run0 : Option (Grid 12) := box12112_14_gram472_run0Rows.map Grid.ofRows
private theorem box12112_14_gram472_run0_eq : (box12112_14_gram470_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285b372752172857183b26381528132)) = box12112_14_gram472_run0 := by decide +kernel

private theorem box12112_14_gram472_run : box12112_14_gram470_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285b372752172857183b26381528132) = box12112_14_gram472_run0 :=
  box12112_14_gram472_run0_eq

private def box12112_14_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram472_run0 0 0 2 3 (70638224843291) false).map Grid.toRows)
private def box12112_14_gram472_left : Option (Grid 12) := box12112_14_gram472_leftRows.map Grid.ofRows
private theorem box12112_14_gram472_left_eq : splitChild? row12112Orientation.signs box12112_14_gram472_run0 0 0 2 3 (70638224843291) false = box12112_14_gram472_left := by decide +kernel

private def box12112_14_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram472_run0 0 0 2 3 (70638224843291) true).map Grid.toRows)
private def box12112_14_gram472_right : Option (Grid 12) := box12112_14_gram472_rightRows.map Grid.ofRows
private theorem box12112_14_gram472_right_eq : splitChild? row12112Orientation.signs box12112_14_gram472_run0 0 0 2 3 (70638224843291) true = box12112_14_gram472_right := by decide +kernel

private def box12112_14_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram472_left.bind (run row12112Orientation.signs 17 0x71b6b1a576837183b56353825182b372b17286326532813271326132513286902130))).map Grid.toRows)
private def box12112_14_gram473_run0 : Option (Grid 12) := box12112_14_gram473_run0Rows.map Grid.ofRows
private theorem box12112_14_gram473_run0_eq : (box12112_14_gram472_left.bind (run row12112Orientation.signs 17 0x71b6b1a576837183b56353825182b372b17286326532813271326132513286902130)) = box12112_14_gram473_run0 := by decide +kernel

private theorem box12112_14_gram473_run : box12112_14_gram472_left.bind (run row12112Orientation.signs 17 0x71b6b1a576837183b56353825182b372b17286326532813271326132513286902130) = box12112_14_gram473_run0 :=
  box12112_14_gram473_run0_eq

def box12112_14_gram473 : Tree 12 := .close 17 0x71b6b1a576837183b56353825182b372b17286326532813271326132513286902130
private theorem box12112_14_gram473_checked : box12112_14_gram473.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram472_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram473_run (by decide +kernel)

private def box12112_14_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram472_right.bind (run row12112Orientation.signs 17 0x91646491648164808163806384918690918393629062815286328132613260322130))).map Grid.toRows)
private def box12112_14_gram474_run0 : Option (Grid 12) := box12112_14_gram474_run0Rows.map Grid.ofRows
private theorem box12112_14_gram474_run0_eq : (box12112_14_gram472_right.bind (run row12112Orientation.signs 17 0x91646491648164808163806384918690918393629062815286328132613260322130)) = box12112_14_gram474_run0 := by decide +kernel

private theorem box12112_14_gram474_run : box12112_14_gram472_right.bind (run row12112Orientation.signs 17 0x91646491648164808163806384918690918393629062815286328132613260322130) = box12112_14_gram474_run0 :=
  box12112_14_gram474_run0_eq

def box12112_14_gram474 : Tree 12 := .close 17 0x91646491648164808163806384918690918393629062815286328132613260322130
private theorem box12112_14_gram474_checked : box12112_14_gram474.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram472_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram474_run (by decide +kernel)

def box12112_14_gram472 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b2637285b372752172857183b26381528132 2 3 (70638224843291) box12112_14_gram473 box12112_14_gram474
private theorem box12112_14_gram472_checked : box12112_14_gram472.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram470_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram472_run box12112_14_gram472_left_eq box12112_14_gram472_right_eq box12112_14_gram473_checked box12112_14_gram474_checked

def box12112_14_gram470 : Tree 12 := .split 10 0x90717063a1947683918393629062863261326032 2 8 (-125440880142128) box12112_14_gram471 box12112_14_gram472
private theorem box12112_14_gram470_checked : box12112_14_gram470.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram469_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram470_run box12112_14_gram470_left_eq box12112_14_gram470_right_eq box12112_14_gram471_checked box12112_14_gram472_checked

private def box12112_14_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram469_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393626532))).map Grid.toRows)
private def box12112_14_gram475_run0 : Option (Grid 12) := box12112_14_gram475_run0Rows.map Grid.ofRows
private theorem box12112_14_gram475_run0_eq : (box12112_14_gram469_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393626532)) = box12112_14_gram475_run0 := by decide +kernel

private theorem box12112_14_gram475_run : box12112_14_gram469_right.bind (run row12112Orientation.signs 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393626532) = box12112_14_gram475_run0 :=
  box12112_14_gram475_run0_eq

private def box12112_14_gram475_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram475_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram475_left : Option (Grid 12) := box12112_14_gram475_leftRows.map Grid.ofRows
private theorem box12112_14_gram475_left_eq : splitChild? row12112Orientation.signs box12112_14_gram475_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram475_left := by decide +kernel

private def box12112_14_gram475_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram475_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram475_right : Option (Grid 12) := box12112_14_gram475_rightRows.map Grid.ofRows
private theorem box12112_14_gram475_right_eq : splitChild? row12112Orientation.signs box12112_14_gram475_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram475_right := by decide +kernel

private def box12112_14_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram475_left.bind (run row12112Orientation.signs 25 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275217285a1947283918371838132))).map Grid.toRows)
private def box12112_14_gram476_run0 : Option (Grid 12) := box12112_14_gram476_run0Rows.map Grid.ofRows
private theorem box12112_14_gram476_run0_eq : (box12112_14_gram475_left.bind (run row12112Orientation.signs 25 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275217285a1947283918371838132)) = box12112_14_gram476_run0 := by decide +kernel

private theorem box12112_14_gram476_run : box12112_14_gram475_left.bind (run row12112Orientation.signs 25 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275217285a1947283918371838132) = box12112_14_gram476_run0 :=
  box12112_14_gram476_run0_eq

def box12112_14_gram476 : Tree 12 := .close 25 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b1a57285b563b263b372b17275217285a1947283918371838132
private theorem box12112_14_gram476_checked : box12112_14_gram476.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram475_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram476_run (by decide +kernel)

private def box12112_14_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram475_right.bind (run row12112Orientation.signs 32 0x21b7b1a57285a19491837183b563b263b37281526532a9417521b321532151bab1a57285b563b263b372b172a152a2b175bab1a57285b563b263b372b172a152a2b1a721b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a5b563b263b372b172b321b1a5b563b263b372b172a7217285b263b372a25175217285a19491837183b263b37281528132))).map Grid.toRows)
private def box12112_14_gram477_run0 : Option (Grid 12) := box12112_14_gram477_run0Rows.map Grid.ofRows
private theorem box12112_14_gram477_run0_eq : (box12112_14_gram475_right.bind (run row12112Orientation.signs 32 0x21b7b1a57285a19491837183b563b263b37281526532a9417521b321532151bab1a57285b563b263b372b172a152a2b175bab1a57285b563b263b372b172a152a2b1a721b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a5b563b263b372b172b321b1a5b563b263b372b172a7217285b263b372a25175217285a19491837183b263b37281528132)) = box12112_14_gram477_run0 := by decide +kernel

private def box12112_14_gram477_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram477_run0.bind (run row12112Orientation.signs 32 0x21b7b1a57285a19491837183b563b263b37281526532a9417521b321532151bab1a57285b563b263b372b172a152a2b175bab1a57285b563b263b372b172a152a2b1a721b32175bab1a57285b563))).map Grid.toRows)
private def box12112_14_gram477_run32 : Option (Grid 12) := box12112_14_gram477_run32Rows.map Grid.ofRows
private theorem box12112_14_gram477_run32_eq : (box12112_14_gram477_run0.bind (run row12112Orientation.signs 32 0x21b7b1a57285a19491837183b563b263b37281526532a9417521b321532151bab1a57285b563b263b372b172a152a2b175bab1a57285b563b263b372b172a152a2b1a721b32175bab1a57285b563)) = box12112_14_gram477_run32 := by decide +kernel

private def box12112_14_gram477_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram477_run32.bind (run row12112Orientation.signs 7 0x21b7b1a57285a19491837183b563))).map Grid.toRows)
private def box12112_14_gram477_run64 : Option (Grid 12) := box12112_14_gram477_run64Rows.map Grid.ofRows
private theorem box12112_14_gram477_run64_eq : (box12112_14_gram477_run32.bind (run row12112Orientation.signs 7 0x21b7b1a57285a19491837183b563)) = box12112_14_gram477_run64 := by decide +kernel

private theorem box12112_14_gram477_run : box12112_14_gram475_right.bind (run row12112Orientation.signs 71 0x21b7b1a57285a19491837183b563b263b37281526532a9417521b321532151bab1a57285b563b263b372b172a152a2b175bab1a57285b563b263b372b172a152a2b1a721b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a5b563b263b372b172b321b1a5b563b263b372b172a7217285b263b372a25175217285a19491837183b263b37281528132) = box12112_14_gram477_run64 :=
  run_from_eq row12112Orientation.signs 32 39 0x21b7b1a57285a19491837183b563b263b37281526532a9417521b321532151bab1a57285b563b263b372b172a152a2b175bab1a57285b563b263b372b172a152a2b1a721b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a5b563b263b372b172b321b1a5b563b263b372b172a7217285b263b372a25175217285a19491837183b263b37281528132 box12112_14_gram477_run0_eq (run_from_eq row12112Orientation.signs 32 7 0x21b7b1a57285a19491837183b563b263b37281526532a9417521b321532151bab1a57285b563b263b372b172a152a2b175bab1a57285b563b263b372b172a152a2b1a721b32175bab1a57285b563 box12112_14_gram477_run32_eq (box12112_14_gram477_run64_eq))

def box12112_14_gram477 : Tree 12 := .close 71 0x21b7b1a57285a19491837183b563b263b37281526532a9417521b321532151bab1a57285b563b263b372b172a152a2b175bab1a57285b563b263b372b172a152a2b1a721b32175bab1a57285b563b263b372b172a152a2b1b32175bab1a5b563b263b372b172b321b1a5b563b263b372b172a7217285b263b372a25175217285a19491837183b263b37281528132
private theorem box12112_14_gram477_checked : box12112_14_gram477.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram475_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram477_run (by decide +kernel)

def box12112_14_gram475 : Tree 12 := .split 21 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b372b26393626532 2 8 (-125440880142128) box12112_14_gram476 box12112_14_gram477
private theorem box12112_14_gram475_checked : box12112_14_gram475.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram469_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram475_run box12112_14_gram475_left_eq box12112_14_gram475_right_eq box12112_14_gram476_checked box12112_14_gram477_checked

def box12112_14_gram469 : Tree 12 := .split 14 0x9271728575217285752172837183b162865281528132613251322130 3 6 (27071641644031) box12112_14_gram470 box12112_14_gram475
private theorem box12112_14_gram469_checked : box12112_14_gram469.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram461_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram469_run box12112_14_gram469_left_eq box12112_14_gram469_right_eq box12112_14_gram470_checked box12112_14_gram475_checked

def box12112_14_gram461 : Tree 12 := .split 0 0x0 2 3 (63567992933218) box12112_14_gram462 box12112_14_gram469
private theorem box12112_14_gram461_checked : box12112_14_gram461.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram457_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram461_run box12112_14_gram461_left_eq box12112_14_gram461_right_eq box12112_14_gram462_checked box12112_14_gram469_checked

def box12112_14_gram457 : Tree 12 := .split 0 0x0 2 8 (-137029133327611) box12112_14_gram458 box12112_14_gram461
private theorem box12112_14_gram457_checked : box12112_14_gram457.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram456_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram457_run box12112_14_gram457_left_eq box12112_14_gram457_right_eq box12112_14_gram458_checked box12112_14_gram461_checked

private def box12112_14_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram456_right.bind (run row12112Orientation.signs 3 0x75637683b263))).map Grid.toRows)
private def box12112_14_gram478_run0 : Option (Grid 12) := box12112_14_gram478_run0Rows.map Grid.ofRows
private theorem box12112_14_gram478_run0_eq : (box12112_14_gram456_right.bind (run row12112Orientation.signs 3 0x75637683b263)) = box12112_14_gram478_run0 := by decide +kernel

private theorem box12112_14_gram478_run : box12112_14_gram456_right.bind (run row12112Orientation.signs 3 0x75637683b263) = box12112_14_gram478_run0 :=
  box12112_14_gram478_run0_eq

private def box12112_14_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram478_run0 0 0 2 8 (-137029133327611) false).map Grid.toRows)
private def box12112_14_gram478_left : Option (Grid 12) := box12112_14_gram478_leftRows.map Grid.ofRows
private theorem box12112_14_gram478_left_eq : splitChild? row12112Orientation.signs box12112_14_gram478_run0 0 0 2 8 (-137029133327611) false = box12112_14_gram478_left := by decide +kernel

private def box12112_14_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram478_run0 0 0 2 8 (-137029133327611) true).map Grid.toRows)
private def box12112_14_gram478_right : Option (Grid 12) := box12112_14_gram478_rightRows.map Grid.ofRows
private theorem box12112_14_gram478_right_eq : splitChild? row12112Orientation.signs box12112_14_gram478_run0 0 0 2 8 (-137029133327611) true = box12112_14_gram478_right := by decide +kernel

private def box12112_14_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram478_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b1627285b263b372b263b3727521728575217285752172857521a28572857283))).map Grid.toRows)
private def box12112_14_gram479_run0 : Option (Grid 12) := box12112_14_gram479_run0Rows.map Grid.ofRows
private theorem box12112_14_gram479_run0_eq : (box12112_14_gram478_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b1627285b263b372b263b3727521728575217285752172857521a28572857283)) = box12112_14_gram479_run0 := by decide +kernel

private theorem box12112_14_gram479_run : box12112_14_gram478_left.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b1627285b263b372b263b3727521728575217285752172857521a28572857283) = box12112_14_gram479_run0 :=
  box12112_14_gram479_run0_eq

private def box12112_14_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram479_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram479_left : Option (Grid 12) := box12112_14_gram479_leftRows.map Grid.ofRows
private theorem box12112_14_gram479_left_eq : splitChild? row12112Orientation.signs box12112_14_gram479_run0 0 0 2 3 (63567992933218) false = box12112_14_gram479_left := by decide +kernel

private def box12112_14_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram479_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram479_right : Option (Grid 12) := box12112_14_gram479_rightRows.map Grid.ofRows
private theorem box12112_14_gram479_right_eq : splitChild? row12112Orientation.signs box12112_14_gram479_run0 0 0 2 3 (63567992933218) true = box12112_14_gram479_right := by decide +kernel

private def box12112_14_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram479_left.bind (run row12112Orientation.signs 32 0xba32a351a251a321532151baa3b8a3b7a8b5b1a5b873b563b372a152a2b1a251a721b321b1a5a194b563b263b372b172917271327285b263b3727521728572837183b263b372815275326532813251322130))).map Grid.toRows)
private def box12112_14_gram480_run0 : Option (Grid 12) := box12112_14_gram480_run0Rows.map Grid.ofRows
private theorem box12112_14_gram480_run0_eq : (box12112_14_gram479_left.bind (run row12112Orientation.signs 32 0xba32a351a251a321532151baa3b8a3b7a8b5b1a5b873b563b372a152a2b1a251a721b321b1a5a194b563b263b372b172917271327285b263b3727521728572837183b263b372815275326532813251322130)) = box12112_14_gram480_run0 := by decide +kernel

private def box12112_14_gram480_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram480_run0.bind (run row12112Orientation.signs 9 0xba32a351a251a321532151baa3b8a3b7a8b5))).map Grid.toRows)
private def box12112_14_gram480_run32 : Option (Grid 12) := box12112_14_gram480_run32Rows.map Grid.ofRows
private theorem box12112_14_gram480_run32_eq : (box12112_14_gram480_run0.bind (run row12112Orientation.signs 9 0xba32a351a251a321532151baa3b8a3b7a8b5)) = box12112_14_gram480_run32 := by decide +kernel

private theorem box12112_14_gram480_run : box12112_14_gram479_left.bind (run row12112Orientation.signs 41 0xba32a351a251a321532151baa3b8a3b7a8b5b1a5b873b563b372a152a2b1a251a721b321b1a5a194b563b263b372b172917271327285b263b3727521728572837183b263b372815275326532813251322130) = box12112_14_gram480_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xba32a351a251a321532151baa3b8a3b7a8b5b1a5b873b563b372a152a2b1a251a721b321b1a5a194b563b263b372b172917271327285b263b3727521728572837183b263b372815275326532813251322130 box12112_14_gram480_run0_eq (box12112_14_gram480_run32_eq)

def box12112_14_gram480 : Tree 12 := .close 41 0xba32a351a251a321532151baa3b8a3b7a8b5b1a5b873b563b372a152a2b1a251a721b321b1a5a194b563b263b372b172917271327285b263b3727521728572837183b263b372815275326532813251322130
private theorem box12112_14_gram480_checked : box12112_14_gram480.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram479_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram480_run (by decide +kernel)

private def box12112_14_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram479_right.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194b563a653b372b172a172a941a321a3b7a3877285b372a172a2518231a72175217285a194728391837183b263b37293628152a6327532653281326132513292712130))).map Grid.toRows)
private def box12112_14_gram481_run0 : Option (Grid 12) := box12112_14_gram481_run0Rows.map Grid.ofRows
private theorem box12112_14_gram481_run0_eq : (box12112_14_gram479_right.bind (run row12112Orientation.signs 32 0x51baa1b6b1a5a194b563a653b372b172a172a941a321a3b7a3877285b372a172a2518231a72175217285a194728391837183b263b37293628152a6327532653281326132513292712130)) = box12112_14_gram481_run0 := by decide +kernel

private def box12112_14_gram481_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram481_run0.bind (run row12112Orientation.signs 5 0x51baa1b6b1a5a194b563))).map Grid.toRows)
private def box12112_14_gram481_run32 : Option (Grid 12) := box12112_14_gram481_run32Rows.map Grid.ofRows
private theorem box12112_14_gram481_run32_eq : (box12112_14_gram481_run0.bind (run row12112Orientation.signs 5 0x51baa1b6b1a5a194b563)) = box12112_14_gram481_run32 := by decide +kernel

private theorem box12112_14_gram481_run : box12112_14_gram479_right.bind (run row12112Orientation.signs 37 0x51baa1b6b1a5a194b563a653b372b172a172a941a321a3b7a3877285b372a172a2518231a72175217285a194728391837183b263b37293628152a6327532653281326132513292712130) = box12112_14_gram481_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b6b1a5a194b563a653b372b172a172a941a321a3b7a3877285b372a172a2518231a72175217285a194728391837183b263b37293628152a6327532653281326132513292712130 box12112_14_gram481_run0_eq (box12112_14_gram481_run32_eq)

def box12112_14_gram481 : Tree 12 := .close 37 0x51baa1b6b1a5a194b563a653b372b172a172a941a321a3b7a3877285b372a172a2518231a72175217285a194728391837183b263b37293628152a6327532653281326132513292712130
private theorem box12112_14_gram481_checked : box12112_14_gram481.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram479_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram481_run (by decide +kernel)

def box12112_14_gram479 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b372b1627285b263b372b263b3727521728575217285752172857521a28572857283 2 3 (63567992933218) box12112_14_gram480 box12112_14_gram481
private theorem box12112_14_gram479_checked : box12112_14_gram479.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram478_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram479_run box12112_14_gram479_left_eq box12112_14_gram479_right_eq box12112_14_gram480_checked box12112_14_gram481_checked

private def box12112_14_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram478_right.bind (run row12112Orientation.signs 2 0x91727285))).map Grid.toRows)
private def box12112_14_gram482_run0 : Option (Grid 12) := box12112_14_gram482_run0Rows.map Grid.ofRows
private theorem box12112_14_gram482_run0_eq : (box12112_14_gram478_right.bind (run row12112Orientation.signs 2 0x91727285)) = box12112_14_gram482_run0 := by decide +kernel

private theorem box12112_14_gram482_run : box12112_14_gram478_right.bind (run row12112Orientation.signs 2 0x91727285) = box12112_14_gram482_run0 :=
  box12112_14_gram482_run0_eq

private def box12112_14_gram482_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram482_run0 0 0 2 3 (63567992933218) false).map Grid.toRows)
private def box12112_14_gram482_left : Option (Grid 12) := box12112_14_gram482_leftRows.map Grid.ofRows
private theorem box12112_14_gram482_left_eq : splitChild? row12112Orientation.signs box12112_14_gram482_run0 0 0 2 3 (63567992933218) false = box12112_14_gram482_left := by decide +kernel

private def box12112_14_gram482_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram482_run0 0 0 2 3 (63567992933218) true).map Grid.toRows)
private def box12112_14_gram482_right : Option (Grid 12) := box12112_14_gram482_rightRows.map Grid.ofRows
private theorem box12112_14_gram482_right_eq : splitChild? row12112Orientation.signs box12112_14_gram482_run0 0 0 2 3 (63567992933218) true = box12112_14_gram482_right := by decide +kernel

private def box12112_14_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram482_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729271728572837563b263b162653251322130))).map Grid.toRows)
private def box12112_14_gram483_run0 : Option (Grid 12) := box12112_14_gram483_run0Rows.map Grid.ofRows
private theorem box12112_14_gram483_run0_eq : (box12112_14_gram482_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729271728572837563b263b162653251322130)) = box12112_14_gram483_run0 := by decide +kernel

private theorem box12112_14_gram483_run : box12112_14_gram482_left.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729271728572837563b263b162653251322130) = box12112_14_gram483_run0 :=
  box12112_14_gram483_run0_eq

private def box12112_14_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram483_run0 0 0 3 6 (51003243083561) false).map Grid.toRows)
private def box12112_14_gram483_left : Option (Grid 12) := box12112_14_gram483_leftRows.map Grid.ofRows
private theorem box12112_14_gram483_left_eq : splitChild? row12112Orientation.signs box12112_14_gram483_run0 0 0 3 6 (51003243083561) false = box12112_14_gram483_left := by decide +kernel

private def box12112_14_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram483_run0 0 0 3 6 (51003243083561) true).map Grid.toRows)
private def box12112_14_gram483_right : Option (Grid 12) := box12112_14_gram483_rightRows.map Grid.ofRows
private theorem box12112_14_gram483_right_eq : splitChild? row12112Orientation.signs box12112_14_gram483_run0 0 0 3 6 (51003243083561) true = box12112_14_gram483_right := by decide +kernel

private def box12112_14_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram483_left.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b17271327283b263b37272857563b263a194768391626132))).map Grid.toRows)
private def box12112_14_gram484_run0 : Option (Grid 12) := box12112_14_gram484_run0Rows.map Grid.ofRows
private theorem box12112_14_gram484_run0_eq : (box12112_14_gram483_left.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b17271327283b263b37272857563b263a194768391626132)) = box12112_14_gram484_run0 := by decide +kernel

private theorem box12112_14_gram484_run : box12112_14_gram483_left.bind (run row12112Orientation.signs 26 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b17271327283b263b37272857563b263a194768391626132) = box12112_14_gram484_run0 :=
  box12112_14_gram484_run0_eq

def box12112_14_gram484 : Tree 12 := .close 26 0xb1a2a152a2b1a25151bab263b372a152b132a2b1b1a5b563b263b372b17271327283b263b37272857563b263a194768391626132
private theorem box12112_14_gram484_checked : box12112_14_gram484.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram483_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram484_run (by decide +kernel)

private def box12112_14_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram483_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b3727132b321b1a57283b563b2637263b3727285a19476837563b263b37291626532b1326132))).map Grid.toRows)
private def box12112_14_gram485_run0 : Option (Grid 12) := box12112_14_gram485_run0Rows.map Grid.ofRows
private theorem box12112_14_gram485_run0_eq : (box12112_14_gram483_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b3727132b321b1a57283b563b2637263b3727285a19476837563b263b37291626532b1326132)) = box12112_14_gram485_run0 := by decide +kernel

private theorem box12112_14_gram485_run : box12112_14_gram483_right.bind (run row12112Orientation.signs 23 0x21b7b1a5b563b263b3727132b321b1a57283b563b2637263b3727285a19476837563b263b37291626532b1326132) = box12112_14_gram485_run0 :=
  box12112_14_gram485_run0_eq

def box12112_14_gram485 : Tree 12 := .close 23 0x21b7b1a5b563b263b3727132b321b1a57283b563b2637263b3727285a19476837563b263b37291626532b1326132
private theorem box12112_14_gram485_checked : box12112_14_gram485.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram483_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram485_run (by decide +kernel)

def box12112_14_gram483 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b3729271728572837563b263b162653251322130 3 6 (51003243083561) box12112_14_gram484 box12112_14_gram485
private theorem box12112_14_gram483_checked : box12112_14_gram483.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram482_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram483_run box12112_14_gram483_left_eq box12112_14_gram483_right_eq box12112_14_gram484_checked box12112_14_gram485_checked

private def box12112_14_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram482_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372728575217285752172837183b16281528132513292712130))).map Grid.toRows)
private def box12112_14_gram486_run0 : Option (Grid 12) := box12112_14_gram486_run0Rows.map Grid.ofRows
private theorem box12112_14_gram486_run0_eq : (box12112_14_gram482_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372728575217285752172837183b16281528132513292712130)) = box12112_14_gram486_run0 := by decide +kernel

private theorem box12112_14_gram486_run : box12112_14_gram482_right.bind (run row12112Orientation.signs 22 0xb263b372b263b372b263b372b263b372b263b372728575217285752172837183b16281528132513292712130) = box12112_14_gram486_run0 :=
  box12112_14_gram486_run0_eq

private def box12112_14_gram486_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram486_run0 0 0 3 6 (51003243083561) false).map Grid.toRows)
private def box12112_14_gram486_left : Option (Grid 12) := box12112_14_gram486_leftRows.map Grid.ofRows
private theorem box12112_14_gram486_left_eq : splitChild? row12112Orientation.signs box12112_14_gram486_run0 0 0 3 6 (51003243083561) false = box12112_14_gram486_left := by decide +kernel

private def box12112_14_gram486_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram486_run0 0 0 3 6 (51003243083561) true).map Grid.toRows)
private def box12112_14_gram486_right : Option (Grid 12) := box12112_14_gram486_rightRows.map Grid.ofRows
private theorem box12112_14_gram486_right_eq : splitChild? row12112Orientation.signs box12112_14_gram486_run0 0 0 3 6 (51003243083561) true = box12112_14_gram486_right := by decide +kernel

private def box12112_14_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram486_left.bind (run row12112Orientation.signs 5 0xb263b3729362b2636532))).map Grid.toRows)
private def box12112_14_gram487_run0 : Option (Grid 12) := box12112_14_gram487_run0Rows.map Grid.ofRows
private theorem box12112_14_gram487_run0_eq : (box12112_14_gram486_left.bind (run row12112Orientation.signs 5 0xb263b3729362b2636532)) = box12112_14_gram487_run0 := by decide +kernel

private theorem box12112_14_gram487_run : box12112_14_gram486_left.bind (run row12112Orientation.signs 5 0xb263b3729362b2636532) = box12112_14_gram487_run0 :=
  box12112_14_gram487_run0_eq

private def box12112_14_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram487_run0 0 0 2 8 (-125440880142128) false).map Grid.toRows)
private def box12112_14_gram487_left : Option (Grid 12) := box12112_14_gram487_leftRows.map Grid.ofRows
private theorem box12112_14_gram487_left_eq : splitChild? row12112Orientation.signs box12112_14_gram487_run0 0 0 2 8 (-125440880142128) false = box12112_14_gram487_left := by decide +kernel

private def box12112_14_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram487_run0 0 0 2 8 (-125440880142128) true).map Grid.toRows)
private def box12112_14_gram487_right : Option (Grid 12) := box12112_14_gram487_rightRows.map Grid.ofRows
private theorem box12112_14_gram487_right_eq : splitChild? row12112Orientation.signs box12112_14_gram487_run0 0 0 2 8 (-125440880142128) true = box12112_14_gram487_right := by decide +kernel

private def box12112_14_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram487_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b263b372b1728132))).map Grid.toRows)
private def box12112_14_gram488_run0 : Option (Grid 12) := box12112_14_gram488_run0Rows.map Grid.ofRows
private theorem box12112_14_gram488_run0_eq : (box12112_14_gram487_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b263b372b1728132)) = box12112_14_gram488_run0 := by decide +kernel

private theorem box12112_14_gram488_run : box12112_14_gram487_left.bind (run row12112Orientation.signs 24 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b263b372b1728132) = box12112_14_gram488_run0 :=
  box12112_14_gram488_run0_eq

def box12112_14_gram488 : Tree 12 := .close 24 0xb1a2a152a2b1a25151bab1a5b563b263b372b172a152a2b1b321b1a57285a194728391837183b563b263b372b1728132
private theorem box12112_14_gram488_checked : box12112_14_gram488.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram487_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram488_run (by decide +kernel)

private def box12112_14_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram487_right.bind (run row12112Orientation.signs 3 0xb263b3727285))).map Grid.toRows)
private def box12112_14_gram489_run0 : Option (Grid 12) := box12112_14_gram489_run0Rows.map Grid.ofRows
private theorem box12112_14_gram489_run0_eq : (box12112_14_gram487_right.bind (run row12112Orientation.signs 3 0xb263b3727285)) = box12112_14_gram489_run0 := by decide +kernel

private theorem box12112_14_gram489_run : box12112_14_gram487_right.bind (run row12112Orientation.signs 3 0xb263b3727285) = box12112_14_gram489_run0 :=
  box12112_14_gram489_run0_eq

private def box12112_14_gram489_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram489_run0 0 0 2 3 (70638224843291) false).map Grid.toRows)
private def box12112_14_gram489_left : Option (Grid 12) := box12112_14_gram489_leftRows.map Grid.ofRows
private theorem box12112_14_gram489_left_eq : splitChild? row12112Orientation.signs box12112_14_gram489_run0 0 0 2 3 (70638224843291) false = box12112_14_gram489_left := by decide +kernel

private def box12112_14_gram489_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_14_gram489_run0 0 0 2 3 (70638224843291) true).map Grid.toRows)
private def box12112_14_gram489_right : Option (Grid 12) := box12112_14_gram489_rightRows.map Grid.ofRows
private theorem box12112_14_gram489_right_eq : splitChild? row12112Orientation.signs box12112_14_gram489_run0 0 0 2 3 (70638224843291) true = box12112_14_gram489_right := by decide +kernel

private def box12112_14_gram490_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram489_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b372b17293626532813271322130))).map Grid.toRows)
private def box12112_14_gram490_run0 : Option (Grid 12) := box12112_14_gram490_run0Rows.map Grid.ofRows
private theorem box12112_14_gram490_run0_eq : (box12112_14_gram489_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b372b17293626532813271322130)) = box12112_14_gram490_run0 := by decide +kernel

private theorem box12112_14_gram490_run : box12112_14_gram489_left.bind (run row12112Orientation.signs 13 0xb1a5a1949183b56353825182b372b17293626532813271322130) = box12112_14_gram490_run0 :=
  box12112_14_gram490_run0_eq

def box12112_14_gram490 : Tree 12 := .close 13 0xb1a5a1949183b56353825182b372b17293626532813271322130
private theorem box12112_14_gram490_checked : box12112_14_gram490.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram489_left = true :=
  Tree.checkToFrom_close_eq box12112_14_gram490_run (by decide +kernel)

private def box12112_14_gram491_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram489_right.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1726532813251322130))).map Grid.toRows)
private def box12112_14_gram491_run0 : Option (Grid 12) := box12112_14_gram491_run0Rows.map Grid.ofRows
private theorem box12112_14_gram491_run0_eq : (box12112_14_gram489_right.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1726532813251322130)) = box12112_14_gram491_run0 := by decide +kernel

private theorem box12112_14_gram491_run : box12112_14_gram489_right.bind (run row12112Orientation.signs 15 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1726532813251322130) = box12112_14_gram491_run0 :=
  box12112_14_gram491_run0_eq

def box12112_14_gram491 : Tree 12 := .close 15 0xb1a2a152a2b1a25151bab1a5a1949183b563b372b1726532813251322130
private theorem box12112_14_gram491_checked : box12112_14_gram491.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram489_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram491_run (by decide +kernel)

def box12112_14_gram489 : Tree 12 := .split 3 0xb263b3727285 2 3 (70638224843291) box12112_14_gram490 box12112_14_gram491
private theorem box12112_14_gram489_checked : box12112_14_gram489.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram487_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram489_run box12112_14_gram489_left_eq box12112_14_gram489_right_eq box12112_14_gram490_checked box12112_14_gram491_checked

def box12112_14_gram487 : Tree 12 := .split 5 0xb263b3729362b2636532 2 8 (-125440880142128) box12112_14_gram488 box12112_14_gram489
private theorem box12112_14_gram487_checked : box12112_14_gram487.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram486_left = true :=
  Tree.checkToFrom_split_eq box12112_14_gram487_run box12112_14_gram487_left_eq box12112_14_gram487_right_eq box12112_14_gram488_checked box12112_14_gram489_checked

private def box12112_14_gram492_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_14_gram486_right.bind (run row12112Orientation.signs 31 0x21b7b1a4a152b432a2b14321421042a5b1a5b563b263b372b172a152a2b14031b321b1a5b563b263b372b17243915461a194b263b3729362916265326132))).map Grid.toRows)
private def box12112_14_gram492_run0 : Option (Grid 12) := box12112_14_gram492_run0Rows.map Grid.ofRows
private theorem box12112_14_gram492_run0_eq : (box12112_14_gram486_right.bind (run row12112Orientation.signs 31 0x21b7b1a4a152b432a2b14321421042a5b1a5b563b263b372b172a152a2b14031b321b1a5b563b263b372b17243915461a194b263b3729362916265326132)) = box12112_14_gram492_run0 := by decide +kernel

private theorem box12112_14_gram492_run : box12112_14_gram486_right.bind (run row12112Orientation.signs 31 0x21b7b1a4a152b432a2b14321421042a5b1a5b563b263b372b172a152a2b14031b321b1a5b563b263b372b17243915461a194b263b3729362916265326132) = box12112_14_gram492_run0 :=
  box12112_14_gram492_run0_eq

def box12112_14_gram492 : Tree 12 := .close 31 0x21b7b1a4a152b432a2b14321421042a5b1a5b563b263b372b172a152a2b14031b321b1a5b563b263b372b17243915461a194b263b3729362916265326132
private theorem box12112_14_gram492_checked : box12112_14_gram492.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram486_right = true :=
  Tree.checkToFrom_close_eq box12112_14_gram492_run (by decide +kernel)

def box12112_14_gram486 : Tree 12 := .split 22 0xb263b372b263b372b263b372b263b372b263b372728575217285752172837183b16281528132513292712130 3 6 (51003243083561) box12112_14_gram487 box12112_14_gram492
private theorem box12112_14_gram486_checked : box12112_14_gram486.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram482_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram486_run box12112_14_gram486_left_eq box12112_14_gram486_right_eq box12112_14_gram487_checked box12112_14_gram492_checked

def box12112_14_gram482 : Tree 12 := .split 2 0x91727285 2 3 (63567992933218) box12112_14_gram483 box12112_14_gram486
private theorem box12112_14_gram482_checked : box12112_14_gram482.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram478_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram482_run box12112_14_gram482_left_eq box12112_14_gram482_right_eq box12112_14_gram483_checked box12112_14_gram486_checked

def box12112_14_gram478 : Tree 12 := .split 3 0x75637683b263 2 8 (-137029133327611) box12112_14_gram479 box12112_14_gram482
private theorem box12112_14_gram478_checked : box12112_14_gram478.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram456_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram478_run box12112_14_gram478_left_eq box12112_14_gram478_right_eq box12112_14_gram479_checked box12112_14_gram482_checked

def box12112_14_gram456 : Tree 12 := .split 6 0x513272835162653261322130 3 6 (39037442363796) box12112_14_gram457 box12112_14_gram478
theorem box12112_14_gram456_checked : box12112_14_gram456.checkToFrom row12112Orientation.signs (fun _ => false) box12112_14_gram428_right = true :=
  Tree.checkToFrom_split_eq box12112_14_gram456_run box12112_14_gram456_left_eq box12112_14_gram456_right_eq box12112_14_gram457_checked box12112_14_gram478_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
