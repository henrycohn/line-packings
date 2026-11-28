module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box22.Bounds

/-! # Gram checks for row 12112 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12112_22_gram651_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram650_left.bind (run row12112Orientation.signs 5 0x50635162653261326032))).map Grid.toRows)
private def box12112_22_gram651_run0 : Option (Grid 12) := box12112_22_gram651_run0Rows.map Grid.ofRows
private theorem box12112_22_gram651_run0_eq : (box12112_22_gram650_left.bind (run row12112Orientation.signs 5 0x50635162653261326032)) = box12112_22_gram651_run0 := by decide +kernel

private theorem box12112_22_gram651_run : box12112_22_gram650_left.bind (run row12112Orientation.signs 5 0x50635162653261326032) = box12112_22_gram651_run0 :=
  box12112_22_gram651_run0_eq

private def box12112_22_gram651_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram651_run0 0 0 2 8 (-139583736444562) false).map Grid.toRows)
private def box12112_22_gram651_left : Option (Grid 12) := box12112_22_gram651_leftRows.map Grid.ofRows
private theorem box12112_22_gram651_left_eq : splitChild? row12112Orientation.signs box12112_22_gram651_run0 0 0 2 8 (-139583736444562) false = box12112_22_gram651_left := by decide +kernel

private def box12112_22_gram651_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram651_run0 0 0 2 8 (-139583736444562) true).map Grid.toRows)
private def box12112_22_gram651_right : Option (Grid 12) := box12112_22_gram651_rightRows.map Grid.ofRows
private theorem box12112_22_gram651_right_eq : splitChild? row12112Orientation.signs box12112_22_gram651_run0 0 0 2 8 (-139583736444562) true = box12112_22_gram651_right := by decide +kernel

private def box12112_22_gram652_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram651_left.bind (run row12112Orientation.signs 1 0x7283))).map Grid.toRows)
private def box12112_22_gram652_run0 : Option (Grid 12) := box12112_22_gram652_run0Rows.map Grid.ofRows
private theorem box12112_22_gram652_run0_eq : (box12112_22_gram651_left.bind (run row12112Orientation.signs 1 0x7283)) = box12112_22_gram652_run0 := by decide +kernel

private theorem box12112_22_gram652_run : box12112_22_gram651_left.bind (run row12112Orientation.signs 1 0x7283) = box12112_22_gram652_run0 :=
  box12112_22_gram652_run0_eq

private def box12112_22_gram652_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram652_run0 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram652_left : Option (Grid 12) := box12112_22_gram652_leftRows.map Grid.ofRows
private theorem box12112_22_gram652_left_eq : splitChild? row12112Orientation.signs box12112_22_gram652_run0 0 0 2 3 (64717047700981) false = box12112_22_gram652_left := by decide +kernel

private def box12112_22_gram652_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram652_run0 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram652_right : Option (Grid 12) := box12112_22_gram652_rightRows.map Grid.ofRows
private theorem box12112_22_gram652_right_eq : splitChild? row12112Orientation.signs box12112_22_gram652_run0 0 0 2 3 (64717047700981) true = box12112_22_gram652_right := by decide +kernel

private def box12112_22_gram653_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram652_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3728690b263b37290717032728591838673b263b37293627632927175217285b2637521a1947283918371839362b162906281528052813251326032503292712130))).map Grid.toRows)
private def box12112_22_gram653_run0 : Option (Grid 12) := box12112_22_gram653_run0Rows.map Grid.ofRows
private theorem box12112_22_gram653_run0_eq : (box12112_22_gram652_left.bind (run row12112Orientation.signs 32 0xb263b372b263b372b263b372b263b372b263b3728690b263b37290717032728591838673b263b37293627632927175217285b2637521a1947283918371839362b162906281528052813251326032503292712130)) = box12112_22_gram653_run0 := by decide +kernel

private def box12112_22_gram653_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram653_run0.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372))).map Grid.toRows)
private def box12112_22_gram653_run32 : Option (Grid 12) := box12112_22_gram653_run32Rows.map Grid.ofRows
private theorem box12112_22_gram653_run32_eq : (box12112_22_gram653_run0.bind (run row12112Orientation.signs 10 0xb263b372b263b372b263b372b263b372b263b372)) = box12112_22_gram653_run32 := by decide +kernel

private theorem box12112_22_gram653_run : box12112_22_gram652_left.bind (run row12112Orientation.signs 42 0xb263b372b263b372b263b372b263b372b263b3728690b263b37290717032728591838673b263b37293627632927175217285b2637521a1947283918371839362b162906281528052813251326032503292712130) = box12112_22_gram653_run32 :=
  run_from_eq row12112Orientation.signs 32 10 0xb263b372b263b372b263b372b263b372b263b3728690b263b37290717032728591838673b263b37293627632927175217285b2637521a1947283918371839362b162906281528052813251326032503292712130 box12112_22_gram653_run0_eq (box12112_22_gram653_run32_eq)

private def box12112_22_gram653_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram653_run32 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram653_left : Option (Grid 12) := box12112_22_gram653_leftRows.map Grid.ofRows
private theorem box12112_22_gram653_left_eq : splitChild? row12112Orientation.signs box12112_22_gram653_run32 0 0 3 6 (30273693016142) false = box12112_22_gram653_left := by decide +kernel

private def box12112_22_gram653_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram653_run32 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram653_right : Option (Grid 12) := box12112_22_gram653_rightRows.map Grid.ofRows
private theorem box12112_22_gram653_right_eq : splitChild? row12112Orientation.signs box12112_22_gram653_run32 0 0 3 6 (30273693016142) true = box12112_22_gram653_right := by decide +kernel

private def box12112_22_gram654_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram653_left.bind (run row12112Orientation.signs 32 0xb142b432b13242818461429681969286b1a5619491839362648186908490648090869062849190714031869092869183b5637063936243919071903186909286768391837063936286327632653261326032))).map Grid.toRows)
private def box12112_22_gram654_run0 : Option (Grid 12) := box12112_22_gram654_run0Rows.map Grid.ofRows
private theorem box12112_22_gram654_run0_eq : (box12112_22_gram653_left.bind (run row12112Orientation.signs 32 0xb142b432b13242818461429681969286b1a5619491839362648186908490648090869062849190714031869092869183b5637063936243919071903186909286768391837063936286327632653261326032)) = box12112_22_gram654_run0 := by decide +kernel

private def box12112_22_gram654_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram654_run0.bind (run row12112Orientation.signs 9 0xb142b432b13242818461429681969286b1a5))).map Grid.toRows)
private def box12112_22_gram654_run32 : Option (Grid 12) := box12112_22_gram654_run32Rows.map Grid.ofRows
private theorem box12112_22_gram654_run32_eq : (box12112_22_gram654_run0.bind (run row12112Orientation.signs 9 0xb142b432b13242818461429681969286b1a5)) = box12112_22_gram654_run32 := by decide +kernel

private theorem box12112_22_gram654_run : box12112_22_gram653_left.bind (run row12112Orientation.signs 41 0xb142b432b13242818461429681969286b1a5619491839362648186908490648090869062849190714031869092869183b5637063936243919071903186909286768391837063936286327632653261326032) = box12112_22_gram654_run32 :=
  run_from_eq row12112Orientation.signs 32 9 0xb142b432b13242818461429681969286b1a5619491839362648186908490648090869062849190714031869092869183b5637063936243919071903186909286768391837063936286327632653261326032 box12112_22_gram654_run0_eq (box12112_22_gram654_run32_eq)

def box12112_22_gram654 : Tree 12 := .close 41 0xb142b432b13242818461429681969286b1a5619491839362648186908490648090869062849190714031869092869183b5637063936243919071903186909286768391837063936286327632653261326032
private theorem box12112_22_gram654_checked : box12112_22_gram654.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram653_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram654_run (by decide +kernel)

private def box12112_22_gram655_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram653_right.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b321b1a5b563b263b3726532b132))).map Grid.toRows)
private def box12112_22_gram655_run0 : Option (Grid 12) := box12112_22_gram655_run0Rows.map Grid.ofRows
private theorem box12112_22_gram655_run0_eq : (box12112_22_gram653_right.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b321b1a5b563b263b3726532b132)) = box12112_22_gram655_run0 := by decide +kernel

private theorem box12112_22_gram655_run : box12112_22_gram653_right.bind (run row12112Orientation.signs 26 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b321b1a5b563b263b3726532b132) = box12112_22_gram655_run0 :=
  box12112_22_gram655_run0_eq

def box12112_22_gram655 : Tree 12 := .close 26 0xa1b2b1a2a152a2b1a25151bab1a5b563b263b372a152b132a2b1b321b1a5b563b263b372b172b321b1a5b563b263b3726532b132
private theorem box12112_22_gram655_checked : box12112_22_gram655.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram653_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram655_run (by decide +kernel)

def box12112_22_gram653 : Tree 12 := .split 42 0xb263b372b263b372b263b372b263b372b263b3728690b263b37290717032728591838673b263b37293627632927175217285b2637521a1947283918371839362b162906281528052813251326032503292712130 3 6 (30273693016142) box12112_22_gram654 box12112_22_gram655
private theorem box12112_22_gram653_checked : box12112_22_gram653.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram652_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram653_run box12112_22_gram653_left_eq box12112_22_gram653_right_eq box12112_22_gram654_checked box12112_22_gram655_checked

private def box12112_22_gram656_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram652_right.bind (run row12112Orientation.signs 1 0x8032))).map Grid.toRows)
private def box12112_22_gram656_run0 : Option (Grid 12) := box12112_22_gram656_run0Rows.map Grid.ofRows
private theorem box12112_22_gram656_run0_eq : (box12112_22_gram652_right.bind (run row12112Orientation.signs 1 0x8032)) = box12112_22_gram656_run0 := by decide +kernel

private theorem box12112_22_gram656_run : box12112_22_gram652_right.bind (run row12112Orientation.signs 1 0x8032) = box12112_22_gram656_run0 :=
  box12112_22_gram656_run0_eq

def box12112_22_gram656 : Tree 12 := .close 1 0x8032
private theorem box12112_22_gram656_checked : box12112_22_gram656.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram652_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram656_run (by decide +kernel)

def box12112_22_gram652 : Tree 12 := .split 1 0x7283 2 3 (64717047700981) box12112_22_gram653 box12112_22_gram656
private theorem box12112_22_gram652_checked : box12112_22_gram652.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram651_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram652_run box12112_22_gram652_left_eq box12112_22_gram652_right_eq box12112_22_gram653_checked box12112_22_gram656_checked

private theorem box12112_22_gram657_run : box12112_22_gram651_right.bind (run row12112Orientation.signs 0 0x0) = box12112_22_gram651_right :=
  run_from_zero row12112Orientation.signs 0 box12112_22_gram651_right

private def box12112_22_gram657_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram651_right 0 0 2 3 (64717047700981) false).map Grid.toRows)
private def box12112_22_gram657_left : Option (Grid 12) := box12112_22_gram657_leftRows.map Grid.ofRows
private theorem box12112_22_gram657_left_eq : splitChild? row12112Orientation.signs box12112_22_gram651_right 0 0 2 3 (64717047700981) false = box12112_22_gram657_left := by decide +kernel

private def box12112_22_gram657_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram651_right 0 0 2 3 (64717047700981) true).map Grid.toRows)
private def box12112_22_gram657_right : Option (Grid 12) := box12112_22_gram657_rightRows.map Grid.ofRows
private theorem box12112_22_gram657_right_eq : splitChild? row12112Orientation.signs box12112_22_gram651_right 0 0 2 3 (64717047700981) true = box12112_22_gram657_right := by decide +kernel

private def box12112_22_gram658_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram657_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130))).map Grid.toRows)
private def box12112_22_gram658_run0 : Option (Grid 12) := box12112_22_gram658_run0Rows.map Grid.ofRows
private theorem box12112_22_gram658_run0_eq : (box12112_22_gram657_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130)) = box12112_22_gram658_run0 := by decide +kernel

private theorem box12112_22_gram658_run : box12112_22_gram657_left.bind (run row12112Orientation.signs 8 0x72857521728575217283b16251322130) = box12112_22_gram658_run0 :=
  box12112_22_gram658_run0_eq

private def box12112_22_gram658_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram658_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram658_left : Option (Grid 12) := box12112_22_gram658_leftRows.map Grid.ofRows
private theorem box12112_22_gram658_left_eq : splitChild? row12112Orientation.signs box12112_22_gram658_run0 0 0 3 6 (30273693016142) false = box12112_22_gram658_left := by decide +kernel

private def box12112_22_gram658_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram658_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram658_right : Option (Grid 12) := box12112_22_gram658_rightRows.map Grid.ofRows
private theorem box12112_22_gram658_right_eq : splitChild? row12112Orientation.signs box12112_22_gram658_run0 0 0 3 6 (30273693016142) true = box12112_22_gram658_right := by decide +kernel

private def box12112_22_gram659_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram658_left.bind (run row12112Orientation.signs 4 0xb263653261326032))).map Grid.toRows)
private def box12112_22_gram659_run0 : Option (Grid 12) := box12112_22_gram659_run0Rows.map Grid.ofRows
private theorem box12112_22_gram659_run0_eq : (box12112_22_gram658_left.bind (run row12112Orientation.signs 4 0xb263653261326032)) = box12112_22_gram659_run0 := by decide +kernel

private theorem box12112_22_gram659_run : box12112_22_gram658_left.bind (run row12112Orientation.signs 4 0xb263653261326032) = box12112_22_gram659_run0 :=
  box12112_22_gram659_run0_eq

private def box12112_22_gram659_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram659_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram659_left : Option (Grid 12) := box12112_22_gram659_leftRows.map Grid.ofRows
private theorem box12112_22_gram659_left_eq : splitChild? row12112Orientation.signs box12112_22_gram659_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram659_left := by decide +kernel

private def box12112_22_gram659_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram659_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram659_right : Option (Grid 12) := box12112_22_gram659_rightRows.map Grid.ofRows
private theorem box12112_22_gram659_right_eq : splitChild? row12112Orientation.signs box12112_22_gram659_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram659_right := by decide +kernel

private def box12112_22_gram660_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram659_left.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563b263b3729362a152b132a2b1b321b1a5b563b263b372a152b132a2b19271b321b1a57285b563b263b372a152b132a2b17521b321b1a5a1949183b563b263b3729362b1327132927172859183b263b372936275217285b263b3727132927175217285b263b372713275217285b263b37275327132728575217283718381528132))).map Grid.toRows)
private def box12112_22_gram660_run0 : Option (Grid 12) := box12112_22_gram660_run0Rows.map Grid.ofRows
private theorem box12112_22_gram660_run0_eq : (box12112_22_gram659_left.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563b263b3729362a152b132a2b1b321b1a5b563b263b372a152b132a2b19271b321b1a57285b563b263b372a152b132a2b17521b321b1a5a1949183b563b263b3729362b1327132927172859183b263b372936275217285b263b3727132927175217285b263b372713275217285b263b37275327132728575217283718381528132)) = box12112_22_gram660_run0 := by decide +kernel

private def box12112_22_gram660_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram660_run0.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563b263b3729362a152b132a2b1b321b1a5b563b263b372a152b132a2b19271b321b1a57285b563b263b372a152b132a2b17521b321b1a5a1949183b563b263b372))).map Grid.toRows)
private def box12112_22_gram660_run32 : Option (Grid 12) := box12112_22_gram660_run32Rows.map Grid.ofRows
private theorem box12112_22_gram660_run32_eq : (box12112_22_gram660_run0.bind (run row12112Orientation.signs 32 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563b263b3729362a152b132a2b1b321b1a5b563b263b372a152b132a2b19271b321b1a57285b563b263b372a152b132a2b17521b321b1a5a1949183b563b263b372)) = box12112_22_gram660_run32 := by decide +kernel

private def box12112_22_gram660_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram660_run32.bind (run row12112Orientation.signs 13 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563))).map Grid.toRows)
private def box12112_22_gram660_run64 : Option (Grid 12) := box12112_22_gram660_run64Rows.map Grid.ofRows
private theorem box12112_22_gram660_run64_eq : (box12112_22_gram660_run32.bind (run row12112Orientation.signs 13 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563)) = box12112_22_gram660_run64 := by decide +kernel

private theorem box12112_22_gram660_run : box12112_22_gram659_left.bind (run row12112Orientation.signs 77 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563b263b3729362a152b132a2b1b321b1a5b563b263b372a152b132a2b19271b321b1a57285b563b263b372a152b132a2b17521b321b1a5a1949183b563b263b3729362b1327132927172859183b263b372936275217285b263b3727132927175217285b263b372713275217285b263b37275327132728575217283718381528132) = box12112_22_gram660_run64 :=
  run_from_eq row12112Orientation.signs 32 45 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563b263b3729362a152b132a2b1b321b1a5b563b263b372a152b132a2b19271b321b1a57285b563b263b372a152b132a2b17521b321b1a5a1949183b563b263b3729362b1327132927172859183b263b372936275217285b263b3727132927175217285b263b372713275217285b263b37275327132728575217283718381528132 box12112_22_gram660_run0_eq (run_from_eq row12112Orientation.signs 32 13 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563b263b3729362a152b132a2b1b321b1a5b563b263b372a152b132a2b19271b321b1a57285b563b263b372a152b132a2b17521b321b1a5a1949183b563b263b372 box12112_22_gram660_run32_eq (box12112_22_gram660_run64_eq))

def box12112_22_gram660 : Tree 12 := .close 77 0xa154a1b2b1a2a152a2b15461a25154ba51bab1a5a1949183b563b263b3729362a152b132a2b1b321b1a5b563b263b372a152b132a2b19271b321b1a57285b563b263b372a152b132a2b17521b321b1a5a1949183b563b263b3729362b1327132927172859183b263b372936275217285b263b3727132927175217285b263b372713275217285b263b37275327132728575217283718381528132
private theorem box12112_22_gram660_checked : box12112_22_gram660.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram659_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram660_run (by decide +kernel)

private def box12112_22_gram661_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram659_right.bind (run row12112Orientation.signs 32 0x5283532151bab1a5a1949183b563b372b1729362a152a2b19271a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a05286326532713251325032927172835382508286528132))).map Grid.toRows)
private def box12112_22_gram661_run0 : Option (Grid 12) := box12112_22_gram661_run0Rows.map Grid.ofRows
private theorem box12112_22_gram661_run0_eq : (box12112_22_gram659_right.bind (run row12112Orientation.signs 32 0x5283532151bab1a5a1949183b563b372b1729362a152a2b19271a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a05286326532713251325032927172835382508286528132)) = box12112_22_gram661_run0 := by decide +kernel

private def box12112_22_gram661_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram661_run0.bind (run row12112Orientation.signs 13 0x5283532151bab1a5a1949183b563b372b1729362a152a2b19271))).map Grid.toRows)
private def box12112_22_gram661_run32 : Option (Grid 12) := box12112_22_gram661_run32Rows.map Grid.ofRows
private theorem box12112_22_gram661_run32_eq : (box12112_22_gram661_run0.bind (run row12112Orientation.signs 13 0x5283532151bab1a5a1949183b563b372b1729362a152a2b19271)) = box12112_22_gram661_run32 := by decide +kernel

private theorem box12112_22_gram661_run : box12112_22_gram659_right.bind (run row12112Orientation.signs 45 0x5283532151bab1a5a1949183b563b372b1729362a152a2b19271a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a05286326532713251325032927172835382508286528132) = box12112_22_gram661_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x5283532151bab1a5a1949183b563b372b1729362a152a2b19271a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a05286326532713251325032927172835382508286528132 box12112_22_gram661_run0_eq (box12112_22_gram661_run32_eq)

def box12112_22_gram661 : Tree 12 := .close 45 0x5283532151bab1a5a1949183b563b372b1729362a152a2b19271a150a0b8a8b5b1a5a1949183b873b863b563b263b063b372b172936292719183b2638063b3729362a05286326532713251325032927172835382508286528132
private theorem box12112_22_gram661_checked : box12112_22_gram661.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram659_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram661_run (by decide +kernel)

def box12112_22_gram659 : Tree 12 := .split 4 0xb263653261326032 2 8 (-128174959840616) box12112_22_gram660 box12112_22_gram661
private theorem box12112_22_gram659_checked : box12112_22_gram659.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram658_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram659_run box12112_22_gram659_left_eq box12112_22_gram659_right_eq box12112_22_gram660_checked box12112_22_gram661_checked

private def box12112_22_gram662_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram658_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b26365326132))).map Grid.toRows)
private def box12112_22_gram662_run0 : Option (Grid 12) := box12112_22_gram662_run0Rows.map Grid.ofRows
private theorem box12112_22_gram662_run0_eq : (box12112_22_gram658_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b26365326132)) = box12112_22_gram662_run0 := by decide +kernel

private theorem box12112_22_gram662_run : box12112_22_gram658_right.bind (run row12112Orientation.signs 18 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b26365326132) = box12112_22_gram662_run0 :=
  box12112_22_gram662_run0_eq

private def box12112_22_gram662_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram662_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram662_left : Option (Grid 12) := box12112_22_gram662_leftRows.map Grid.ofRows
private theorem box12112_22_gram662_left_eq : splitChild? row12112Orientation.signs box12112_22_gram662_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram662_left := by decide +kernel

private def box12112_22_gram662_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram662_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram662_right : Option (Grid 12) := box12112_22_gram662_rightRows.map Grid.ofRows
private theorem box12112_22_gram662_right_eq : splitChild? row12112Orientation.signs box12112_22_gram662_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram662_right := by decide +kernel

private def box12112_22_gram663_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram662_left.bind (run row12112Orientation.signs 32 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372a152b132a2b17521b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b1a57285b563b263b372a152b1327132a2b17521b1a57285a1949183b563b263b3729362b1327132b263b37275217285b263b37271329271752172859183b263b372936271329271752172857521728572837183b263b37281528132))).map Grid.toRows)
private def box12112_22_gram663_run0 : Option (Grid 12) := box12112_22_gram663_run0Rows.map Grid.ofRows
private theorem box12112_22_gram663_run0_eq : (box12112_22_gram662_left.bind (run row12112Orientation.signs 32 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372a152b132a2b17521b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b1a57285b563b263b372a152b1327132a2b17521b1a57285a1949183b563b263b3729362b1327132b263b37275217285b263b37271329271752172859183b263b372936271329271752172857521728572837183b263b37281528132)) = box12112_22_gram663_run0 := by decide +kernel

private def box12112_22_gram663_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram663_run0.bind (run row12112Orientation.signs 32 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372a152b132a2b17521b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b1a57285b563b263b372a152b1327132a2b17521b1a57285a1949183))).map Grid.toRows)
private def box12112_22_gram663_run32 : Option (Grid 12) := box12112_22_gram663_run32Rows.map Grid.ofRows
private theorem box12112_22_gram663_run32_eq : (box12112_22_gram663_run0.bind (run row12112Orientation.signs 32 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372a152b132a2b17521b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b1a57285b563b263b372a152b1327132a2b17521b1a57285a1949183)) = box12112_22_gram663_run32 := by decide +kernel

private def box12112_22_gram663_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram663_run32.bind (run row12112Orientation.signs 25 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372))).map Grid.toRows)
private def box12112_22_gram663_run64 : Option (Grid 12) := box12112_22_gram663_run64Rows.map Grid.ofRows
private theorem box12112_22_gram663_run64_eq : (box12112_22_gram663_run32.bind (run row12112Orientation.signs 25 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372)) = box12112_22_gram663_run64 := by decide +kernel

private theorem box12112_22_gram663_run : box12112_22_gram662_left.bind (run row12112Orientation.signs 89 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372a152b132a2b17521b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b1a57285b563b263b372a152b1327132a2b17521b1a57285a1949183b563b263b3729362b1327132b263b37275217285b263b37271329271752172859183b263b372936271329271752172857521728572837183b263b37281528132) = box12112_22_gram663_run64 :=
  run_from_eq row12112Orientation.signs 32 57 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372a152b132a2b17521b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b1a57285b563b263b372a152b1327132a2b17521b1a57285a1949183b563b263b3729362b1327132b263b37275217285b263b37271329271752172859183b263b372936271329271752172857521728572837183b263b37281528132 box12112_22_gram663_run0_eq (run_from_eq row12112Orientation.signs 32 25 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372a152b132a2b17521b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b1a57285b563b263b372a152b1327132a2b17521b1a57285a1949183 box12112_22_gram663_run32_eq (box12112_22_gram663_run64_eq))

def box12112_22_gram663 : Tree 12 := .close 89 0xb1a5a19491838152a94151baa152b132a2b1b1a5a1949183b563b263b3729362a152b132a2b19271b1a57285b563b263b372a152b132a2b17521b1a57285a1949183b563b263b3729362a152b1327132a2b192717521b1a57285b563b263b372a152b1327132a2b17521b1a57285a1949183b563b263b3729362b1327132b263b37275217285b263b37271329271752172859183b263b372936271329271752172857521728572837183b263b37281528132
private theorem box12112_22_gram663_checked : box12112_22_gram663.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram662_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram663_run (by decide +kernel)

private def box12112_22_gram664_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram662_right.bind (run row12112Orientation.signs 32 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a152b13251324251a2b8549695865386a8b5a194b873b863b563b2639182b37265328132513253869286b2638163b3728632653242857283b2635382b3728652))).map Grid.toRows)
private def box12112_22_gram664_run0 : Option (Grid 12) := box12112_22_gram664_run0Rows.map Grid.ofRows
private theorem box12112_22_gram664_run0_eq : (box12112_22_gram662_right.bind (run row12112Orientation.signs 32 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a152b13251324251a2b8549695865386a8b5a194b873b863b563b2639182b37265328132513253869286b2638163b3728632653242857283b2635382b3728652)) = box12112_22_gram664_run0 := by decide +kernel

private def box12112_22_gram664_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram664_run0.bind (run row12112Orientation.signs 17 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372))).map Grid.toRows)
private def box12112_22_gram664_run32 : Option (Grid 12) := box12112_22_gram664_run32Rows.map Grid.ofRows
private theorem box12112_22_gram664_run32_eq : (box12112_22_gram664_run0.bind (run row12112Orientation.signs 17 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372)) = box12112_22_gram664_run32 := by decide +kernel

private theorem box12112_22_gram664_run : box12112_22_gram662_right.bind (run row12112Orientation.signs 49 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a152b13251324251a2b8549695865386a8b5a194b873b863b563b2639182b37265328132513253869286b2638163b3728632653242857283b2635382b3728652) = box12112_22_gram664_run32 :=
  run_from_eq row12112Orientation.signs 32 17 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a152b13251324251a2b8549695865386a8b5a194b873b863b563b2639182b37265328132513253869286b2638163b3728632653242857283b2635382b3728652 box12112_22_gram664_run0_eq (box12112_22_gram664_run32_eq)

def box12112_22_gram664 : Tree 12 := .close 49 0xa154a1b2a1525432b132a2b142b15461a2514251532151bab1a5b563b26343b2b372a152b13251324251a2b8549695865386a8b5a194b873b863b563b2639182b37265328132513253869286b2638163b3728632653242857283b2635382b3728652
private theorem box12112_22_gram664_checked : box12112_22_gram664.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram662_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram664_run (by decide +kernel)

def box12112_22_gram662 : Tree 12 := .split 18 0xb263b372b263b372b263b372b263b372b263b372b263b372728575637683b26365326132 2 8 (-128174959840616) box12112_22_gram663 box12112_22_gram664
private theorem box12112_22_gram662_checked : box12112_22_gram662.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram658_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram662_run box12112_22_gram662_left_eq box12112_22_gram662_right_eq box12112_22_gram663_checked box12112_22_gram664_checked

def box12112_22_gram658 : Tree 12 := .split 8 0x72857521728575217283b16251322130 3 6 (30273693016142) box12112_22_gram659 box12112_22_gram662
private theorem box12112_22_gram658_checked : box12112_22_gram658.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram657_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram658_run box12112_22_gram658_left_eq box12112_22_gram658_right_eq box12112_22_gram659_checked box12112_22_gram662_checked

private def box12112_22_gram665_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram657_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132513250322130))).map Grid.toRows)
private def box12112_22_gram665_run0 : Option (Grid 12) := box12112_22_gram665_run0Rows.map Grid.ofRows
private theorem box12112_22_gram665_run0_eq : (box12112_22_gram657_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132513250322130)) = box12112_22_gram665_run0 := by decide +kernel

private theorem box12112_22_gram665_run : box12112_22_gram657_right.bind (run row12112Orientation.signs 12 0x7285927175217285752172834253b1628132513250322130) = box12112_22_gram665_run0 :=
  box12112_22_gram665_run0_eq

private def box12112_22_gram665_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram665_run0 0 0 3 6 (30273693016142) false).map Grid.toRows)
private def box12112_22_gram665_left : Option (Grid 12) := box12112_22_gram665_leftRows.map Grid.ofRows
private theorem box12112_22_gram665_left_eq : splitChild? row12112Orientation.signs box12112_22_gram665_run0 0 0 3 6 (30273693016142) false = box12112_22_gram665_left := by decide +kernel

private def box12112_22_gram665_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram665_run0 0 0 3 6 (30273693016142) true).map Grid.toRows)
private def box12112_22_gram665_right : Option (Grid 12) := box12112_22_gram665_rightRows.map Grid.ofRows
private theorem box12112_22_gram665_right_eq : splitChild? row12112Orientation.signs box12112_22_gram665_run0 0 0 3 6 (30273693016142) true = box12112_22_gram665_right := by decide +kernel

private def box12112_22_gram666_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram665_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032))).map Grid.toRows)
private def box12112_22_gram666_run0 : Option (Grid 12) := box12112_22_gram666_run0Rows.map Grid.ofRows
private theorem box12112_22_gram666_run0_eq : (box12112_22_gram665_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032)) = box12112_22_gram666_run0 := by decide +kernel

private theorem box12112_22_gram666_run : box12112_22_gram665_left.bind (run row12112Orientation.signs 12 0x869090717063a19476839183867393629062863261326032) = box12112_22_gram666_run0 :=
  box12112_22_gram666_run0_eq

private def box12112_22_gram666_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram666_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram666_left : Option (Grid 12) := box12112_22_gram666_leftRows.map Grid.ofRows
private theorem box12112_22_gram666_left_eq : splitChild? row12112Orientation.signs box12112_22_gram666_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram666_left := by decide +kernel

private def box12112_22_gram666_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram666_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram666_right : Option (Grid 12) := box12112_22_gram666_rightRows.map Grid.ofRows
private theorem box12112_22_gram666_right_eq : splitChild? row12112Orientation.signs box12112_22_gram666_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram666_right := by decide +kernel

private def box12112_22_gram667_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram666_left.bind (run row12112Orientation.signs 17 0x86418621619881968193918386929362849192719286728391837183815286328132))).map Grid.toRows)
private def box12112_22_gram667_run0 : Option (Grid 12) := box12112_22_gram667_run0Rows.map Grid.ofRows
private theorem box12112_22_gram667_run0_eq : (box12112_22_gram666_left.bind (run row12112Orientation.signs 17 0x86418621619881968193918386929362849192719286728391837183815286328132)) = box12112_22_gram667_run0 := by decide +kernel

private theorem box12112_22_gram667_run : box12112_22_gram666_left.bind (run row12112Orientation.signs 17 0x86418621619881968193918386929362849192719286728391837183815286328132) = box12112_22_gram667_run0 :=
  box12112_22_gram667_run0_eq

def box12112_22_gram667 : Tree 12 := .close 17 0x86418621619881968193918386929362849192719286728391837183815286328132
private theorem box12112_22_gram667_checked : box12112_22_gram667.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram666_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram667_run (by decide +kernel)

private def box12112_22_gram668_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram666_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071728591837183b26381528132))).map Grid.toRows)
private def box12112_22_gram668_run0 : Option (Grid 12) := box12112_22_gram668_run0Rows.map Grid.ofRows
private theorem box12112_22_gram668_run0_eq : (box12112_22_gram666_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071728591837183b26381528132)) = box12112_22_gram668_run0 := by decide +kernel

private theorem box12112_22_gram668_run : box12112_22_gram666_right.bind (run row12112Orientation.signs 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071728591837183b26381528132) = box12112_22_gram668_run0 :=
  box12112_22_gram668_run0_eq

private def box12112_22_gram668_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram668_run0 0 0 2 3 (71253893916962) false).map Grid.toRows)
private def box12112_22_gram668_left : Option (Grid 12) := box12112_22_gram668_leftRows.map Grid.ofRows
private theorem box12112_22_gram668_left_eq : splitChild? row12112Orientation.signs box12112_22_gram668_run0 0 0 2 3 (71253893916962) false = box12112_22_gram668_left := by decide +kernel

private def box12112_22_gram668_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram668_run0 0 0 2 3 (71253893916962) true).map Grid.toRows)
private def box12112_22_gram668_right : Option (Grid 12) := box12112_22_gram668_rightRows.map Grid.ofRows
private theorem box12112_22_gram668_right_eq : splitChild? row12112Orientation.signs box12112_22_gram668_run0 0 0 2 3 (71253893916962) true = box12112_22_gram668_right := by decide +kernel

private def box12112_22_gram669_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram668_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532713251327283b2635382b3722130))).map Grid.toRows)
private def box12112_22_gram669_run0 : Option (Grid 12) := box12112_22_gram669_run0Rows.map Grid.ofRows
private theorem box12112_22_gram669_run0_eq : (box12112_22_gram668_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532713251327283b2635382b3722130)) = box12112_22_gram669_run0 := by decide +kernel

private theorem box12112_22_gram669_run : box12112_22_gram668_left.bind (run row12112Orientation.signs 13 0x21b7b1a5b563b263b3726532713251327283b2635382b3722130) = box12112_22_gram669_run0 :=
  box12112_22_gram669_run0_eq

def box12112_22_gram669 : Tree 12 := .close 13 0x21b7b1a5b563b263b3726532713251327283b2635382b3722130
private theorem box12112_22_gram669_checked : box12112_22_gram669.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram668_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram669_run (by decide +kernel)

private def box12112_22_gram670_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram668_right.bind (run row12112Orientation.signs 32 0x8641869084908196908684938193918393629062403186909286806343919271907190318690728391837183706393629062815280528632763281326132603250322130))).map Grid.toRows)
private def box12112_22_gram670_run0 : Option (Grid 12) := box12112_22_gram670_run0Rows.map Grid.ofRows
private theorem box12112_22_gram670_run0_eq : (box12112_22_gram668_right.bind (run row12112Orientation.signs 32 0x8641869084908196908684938193918393629062403186909286806343919271907190318690728391837183706393629062815280528632763281326132603250322130)) = box12112_22_gram670_run0 := by decide +kernel

private def box12112_22_gram670_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram670_run0.bind (run row12112Orientation.signs 2 0x86418690))).map Grid.toRows)
private def box12112_22_gram670_run32 : Option (Grid 12) := box12112_22_gram670_run32Rows.map Grid.ofRows
private theorem box12112_22_gram670_run32_eq : (box12112_22_gram670_run0.bind (run row12112Orientation.signs 2 0x86418690)) = box12112_22_gram670_run32 := by decide +kernel

private theorem box12112_22_gram670_run : box12112_22_gram668_right.bind (run row12112Orientation.signs 34 0x8641869084908196908684938193918393629062403186909286806343919271907190318690728391837183706393629062815280528632763281326132603250322130) = box12112_22_gram670_run32 :=
  run_from_eq row12112Orientation.signs 32 2 0x8641869084908196908684938193918393629062403186909286806343919271907190318690728391837183706393629062815280528632763281326132603250322130 box12112_22_gram670_run0_eq (box12112_22_gram670_run32_eq)

def box12112_22_gram670 : Tree 12 := .close 34 0x8641869084908196908684938193918393629062403186909286806343919271907190318690728391837183706393629062815280528632763281326132603250322130
private theorem box12112_22_gram670_checked : box12112_22_gram670.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram668_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram670_run (by decide +kernel)

def box12112_22_gram668 : Tree 12 := .split 23 0xb263b372b263b372b263b372b263b372b263b372b263b372b263b372b263b3729071728591837183b26381528132 2 3 (71253893916962) box12112_22_gram669 box12112_22_gram670
private theorem box12112_22_gram668_checked : box12112_22_gram668.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram666_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram668_run box12112_22_gram668_left_eq box12112_22_gram668_right_eq box12112_22_gram669_checked box12112_22_gram670_checked

def box12112_22_gram666 : Tree 12 := .split 12 0x869090717063a19476839183867393629062863261326032 2 8 (-128174959840616) box12112_22_gram667 box12112_22_gram668
private theorem box12112_22_gram666_checked : box12112_22_gram666.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram665_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram666_run box12112_22_gram666_left_eq box12112_22_gram666_right_eq box12112_22_gram667_checked box12112_22_gram668_checked

private def box12112_22_gram671_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram665_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b372936292719183b263936290626032))).map Grid.toRows)
private def box12112_22_gram671_run0 : Option (Grid 12) := box12112_22_gram671_run0Rows.map Grid.ofRows
private theorem box12112_22_gram671_run0_eq : (box12112_22_gram665_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b372936292719183b263936290626032)) = box12112_22_gram671_run0 := by decide +kernel

private theorem box12112_22_gram671_run : box12112_22_gram665_right.bind (run row12112Orientation.signs 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b372936292719183b263936290626032) = box12112_22_gram671_run0 :=
  box12112_22_gram671_run0_eq

private def box12112_22_gram671_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram671_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram671_left : Option (Grid 12) := box12112_22_gram671_leftRows.map Grid.ofRows
private theorem box12112_22_gram671_left_eq : splitChild? row12112Orientation.signs box12112_22_gram671_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram671_left := by decide +kernel

private def box12112_22_gram671_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram671_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram671_right : Option (Grid 12) := box12112_22_gram671_rightRows.map Grid.ofRows
private theorem box12112_22_gram671_right_eq : splitChild? row12112Orientation.signs box12112_22_gram671_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram671_right := by decide +kernel

private def box12112_22_gram672_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram671_left.bind (run row12112Orientation.signs 32 0x214343b2b372b43242514321421054ba42969286b563b2636582b372b43240314321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132))).map Grid.toRows)
private def box12112_22_gram672_run0 : Option (Grid 12) := box12112_22_gram672_run0Rows.map Grid.ofRows
private theorem box12112_22_gram672_run0_eq : (box12112_22_gram671_left.bind (run row12112Orientation.signs 32 0x214343b2b372b43242514321421054ba42969286b563b2636582b372b43240314321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132)) = box12112_22_gram672_run0 := by decide +kernel

private def box12112_22_gram672_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram672_run0.bind (run row12112Orientation.signs 13 0x214343b2b372b43242514321421054ba42969286b563b2636582))).map Grid.toRows)
private def box12112_22_gram672_run32 : Option (Grid 12) := box12112_22_gram672_run32Rows.map Grid.ofRows
private theorem box12112_22_gram672_run32_eq : (box12112_22_gram672_run0.bind (run row12112Orientation.signs 13 0x214343b2b372b43242514321421054ba42969286b563b2636582)) = box12112_22_gram672_run32 := by decide +kernel

private theorem box12112_22_gram672_run : box12112_22_gram671_left.bind (run row12112Orientation.signs 45 0x214343b2b372b43242514321421054ba42969286b563b2636582b372b43240314321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132) = box12112_22_gram672_run32 :=
  run_from_eq row12112Orientation.signs 32 13 0x214343b2b372b43242514321421054ba42969286b563b2636582b372b43240314321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132 box12112_22_gram672_run0_eq (box12112_22_gram672_run32_eq)

def box12112_22_gram672 : Tree 12 := .close 45 0x214343b2b372b43242514321421054ba42969286b563b2636582b372b43240314321869064304210b263b37243919071403143217285b2637063b372936243919271752172857683728391837183b263b3728152805286328132
private theorem box12112_22_gram672_checked : box12112_22_gram672.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram671_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram672_run (by decide +kernel)

private def box12112_22_gram673_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram671_right.bind (run row12112Orientation.signs 11 0xb263b3724031b263b372439172859183718381528132))).map Grid.toRows)
private def box12112_22_gram673_run0 : Option (Grid 12) := box12112_22_gram673_run0Rows.map Grid.ofRows
private theorem box12112_22_gram673_run0_eq : (box12112_22_gram671_right.bind (run row12112Orientation.signs 11 0xb263b3724031b263b372439172859183718381528132)) = box12112_22_gram673_run0 := by decide +kernel

private theorem box12112_22_gram673_run : box12112_22_gram671_right.bind (run row12112Orientation.signs 11 0xb263b3724031b263b372439172859183718381528132) = box12112_22_gram673_run0 :=
  box12112_22_gram673_run0_eq

private def box12112_22_gram673_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram673_run0 0 0 2 3 (71253893916962) false).map Grid.toRows)
private def box12112_22_gram673_left : Option (Grid 12) := box12112_22_gram673_leftRows.map Grid.ofRows
private theorem box12112_22_gram673_left_eq : splitChild? row12112Orientation.signs box12112_22_gram673_run0 0 0 2 3 (71253893916962) false = box12112_22_gram673_left := by decide +kernel

private def box12112_22_gram673_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram673_run0 0 0 2 3 (71253893916962) true).map Grid.toRows)
private def box12112_22_gram673_right : Option (Grid 12) := box12112_22_gram673_rightRows.map Grid.ofRows
private theorem box12112_22_gram673_right_eq : splitChild? row12112Orientation.signs box12112_22_gram673_run0 0 0 2 3 (71253893916962) true = box12112_22_gram673_right := by decide +kernel

private def box12112_22_gram674_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram673_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b2635382b3722130))).map Grid.toRows)
private def box12112_22_gram674_run0 : Option (Grid 12) := box12112_22_gram674_run0Rows.map Grid.ofRows
private theorem box12112_22_gram674_run0_eq : (box12112_22_gram673_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b2635382b3722130)) = box12112_22_gram674_run0 := by decide +kernel

private theorem box12112_22_gram674_run : box12112_22_gram673_left.bind (run row12112Orientation.signs 13 0xb1a5a194b563b372b1726532713251327283b2635382b3722130) = box12112_22_gram674_run0 :=
  box12112_22_gram674_run0_eq

def box12112_22_gram674 : Tree 12 := .close 13 0xb1a5a194b563b372b1726532713251327283b2635382b3722130
private theorem box12112_22_gram674_checked : box12112_22_gram674.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram673_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram674_run (by decide +kernel)

private def box12112_22_gram675_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram673_right.bind (run row12112Orientation.signs 22 0x61946451643054bab563b372b4324391421072839183b2634253b37293628152653281326132513292712130))).map Grid.toRows)
private def box12112_22_gram675_run0 : Option (Grid 12) := box12112_22_gram675_run0Rows.map Grid.ofRows
private theorem box12112_22_gram675_run0_eq : (box12112_22_gram673_right.bind (run row12112Orientation.signs 22 0x61946451643054bab563b372b4324391421072839183b2634253b37293628152653281326132513292712130)) = box12112_22_gram675_run0 := by decide +kernel

private theorem box12112_22_gram675_run : box12112_22_gram673_right.bind (run row12112Orientation.signs 22 0x61946451643054bab563b372b4324391421072839183b2634253b37293628152653281326132513292712130) = box12112_22_gram675_run0 :=
  box12112_22_gram675_run0_eq

def box12112_22_gram675 : Tree 12 := .close 22 0x61946451643054bab563b372b4324391421072839183b2634253b37293628152653281326132513292712130
private theorem box12112_22_gram675_checked : box12112_22_gram675.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram673_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram675_run (by decide +kernel)

def box12112_22_gram673 : Tree 12 := .split 11 0xb263b3724031b263b372439172859183718381528132 2 3 (71253893916962) box12112_22_gram674 box12112_22_gram675
private theorem box12112_22_gram673_checked : box12112_22_gram673.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram671_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram673_run box12112_22_gram673_left_eq box12112_22_gram673_right_eq box12112_22_gram674_checked box12112_22_gram675_checked

def box12112_22_gram671 : Tree 12 := .split 28 0xb263b372b263b372b263b372b263b372b263b372b263b3724210b263b3724031b263b3724391b263b372936292719183b263936290626032 2 8 (-128174959840616) box12112_22_gram672 box12112_22_gram673
private theorem box12112_22_gram671_checked : box12112_22_gram671.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram665_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram671_run box12112_22_gram671_left_eq box12112_22_gram671_right_eq box12112_22_gram672_checked box12112_22_gram673_checked

def box12112_22_gram665 : Tree 12 := .split 12 0x7285927175217285752172834253b1628132513250322130 3 6 (30273693016142) box12112_22_gram666 box12112_22_gram671
private theorem box12112_22_gram665_checked : box12112_22_gram665.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram657_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram665_run box12112_22_gram665_left_eq box12112_22_gram665_right_eq box12112_22_gram666_checked box12112_22_gram671_checked

def box12112_22_gram657 : Tree 12 := .split 0 0x0 2 3 (64717047700981) box12112_22_gram658 box12112_22_gram665
private theorem box12112_22_gram657_checked : box12112_22_gram657.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram651_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram657_run box12112_22_gram657_left_eq box12112_22_gram657_right_eq box12112_22_gram658_checked box12112_22_gram665_checked

def box12112_22_gram651 : Tree 12 := .split 5 0x50635162653261326032 2 8 (-139583736444562) box12112_22_gram652 box12112_22_gram657
theorem box12112_22_gram651_checked : box12112_22_gram651.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram650_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram651_run box12112_22_gram651_left_eq box12112_22_gram651_right_eq box12112_22_gram652_checked box12112_22_gram657_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
