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
private def box12112_22_gram249_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram219_right.bind (run row12112Orientation.signs 1 0x8652))).map Grid.toRows)
private def box12112_22_gram249_run0 : Option (Grid 12) := box12112_22_gram249_run0Rows.map Grid.ofRows
private theorem box12112_22_gram249_run0_eq : (box12112_22_gram219_right.bind (run row12112Orientation.signs 1 0x8652)) = box12112_22_gram249_run0 := by decide +kernel

private theorem box12112_22_gram249_run : box12112_22_gram219_right.bind (run row12112Orientation.signs 1 0x8652) = box12112_22_gram249_run0 :=
  box12112_22_gram249_run0_eq

private def box12112_22_gram249_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram249_run0 0 0 2 3 (38569662837059) false).map Grid.toRows)
private def box12112_22_gram249_left : Option (Grid 12) := box12112_22_gram249_leftRows.map Grid.ofRows
private theorem box12112_22_gram249_left_eq : splitChild? row12112Orientation.signs box12112_22_gram249_run0 0 0 2 3 (38569662837059) false = box12112_22_gram249_left := by decide +kernel

private def box12112_22_gram249_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram249_run0 0 0 2 3 (38569662837059) true).map Grid.toRows)
private def box12112_22_gram249_right : Option (Grid 12) := box12112_22_gram249_rightRows.map Grid.ofRows
private theorem box12112_22_gram249_right_eq : splitChild? row12112Orientation.signs box12112_22_gram249_run0 0 0 2 3 (38569662837059) true = box12112_22_gram249_right := by decide +kernel

private def box12112_22_gram250_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram249_left.bind (run row12112Orientation.signs 13 0xb372b263b37281325386b276b16576837283b263816386322130))).map Grid.toRows)
private def box12112_22_gram250_run0 : Option (Grid 12) := box12112_22_gram250_run0Rows.map Grid.ofRows
private theorem box12112_22_gram250_run0_eq : (box12112_22_gram249_left.bind (run row12112Orientation.signs 13 0xb372b263b37281325386b276b16576837283b263816386322130)) = box12112_22_gram250_run0 := by decide +kernel

private theorem box12112_22_gram250_run : box12112_22_gram249_left.bind (run row12112Orientation.signs 13 0xb372b263b37281325386b276b16576837283b263816386322130) = box12112_22_gram250_run0 :=
  box12112_22_gram250_run0_eq

private def box12112_22_gram250_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram250_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram250_left : Option (Grid 12) := box12112_22_gram250_leftRows.map Grid.ofRows
private theorem box12112_22_gram250_left_eq : splitChild? row12112Orientation.signs box12112_22_gram250_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram250_left := by decide +kernel

private def box12112_22_gram250_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram250_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram250_right : Option (Grid 12) := box12112_22_gram250_rightRows.map Grid.ofRows
private theorem box12112_22_gram250_right_eq : splitChild? row12112Orientation.signs box12112_22_gram250_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram250_right := by decide +kernel

private def box12112_22_gram251_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram250_left.bind (run row12112Orientation.signs 32 0x7263a2535386a8b5a3b5a265a6b376b3b8738673b563b372a3b5a385b563b2637263b372b83265325386a8b576b3b8738673b563b2637263b372b8326532538676b3b263863265326132))).map Grid.toRows)
private def box12112_22_gram251_run0 : Option (Grid 12) := box12112_22_gram251_run0Rows.map Grid.ofRows
private theorem box12112_22_gram251_run0_eq : (box12112_22_gram250_left.bind (run row12112Orientation.signs 32 0x7263a2535386a8b5a3b5a265a6b376b3b8738673b563b372a3b5a385b563b2637263b372b83265325386a8b576b3b8738673b563b2637263b372b8326532538676b3b263863265326132)) = box12112_22_gram251_run0 := by decide +kernel

private def box12112_22_gram251_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram251_run0.bind (run row12112Orientation.signs 5 0x7263a2535386a8b5a3b5))).map Grid.toRows)
private def box12112_22_gram251_run32 : Option (Grid 12) := box12112_22_gram251_run32Rows.map Grid.ofRows
private theorem box12112_22_gram251_run32_eq : (box12112_22_gram251_run0.bind (run row12112Orientation.signs 5 0x7263a2535386a8b5a3b5)) = box12112_22_gram251_run32 := by decide +kernel

private theorem box12112_22_gram251_run : box12112_22_gram250_left.bind (run row12112Orientation.signs 37 0x7263a2535386a8b5a3b5a265a6b376b3b8738673b563b372a3b5a385b563b2637263b372b83265325386a8b576b3b8738673b563b2637263b372b8326532538676b3b263863265326132) = box12112_22_gram251_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x7263a2535386a8b5a3b5a265a6b376b3b8738673b563b372a3b5a385b563b2637263b372b83265325386a8b576b3b8738673b563b2637263b372b8326532538676b3b263863265326132 box12112_22_gram251_run0_eq (box12112_22_gram251_run32_eq)

private def box12112_22_gram251_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram251_run32 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram251_left : Option (Grid 12) := box12112_22_gram251_leftRows.map Grid.ofRows
private theorem box12112_22_gram251_left_eq : splitChild? row12112Orientation.signs box12112_22_gram251_run32 0 0 2 8 (-128174959840616) false = box12112_22_gram251_left := by decide +kernel

private def box12112_22_gram251_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram251_run32 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram251_right : Option (Grid 12) := box12112_22_gram251_rightRows.map Grid.ofRows
private theorem box12112_22_gram251_right_eq : splitChild? row12112Orientation.signs box12112_22_gram251_run32 0 0 2 8 (-128174959840616) true = box12112_22_gram251_right := by decide +kernel

private def box12112_22_gram252_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram251_left.bind (run row12112Orientation.signs 29 0x51baa1b8b1a5a182b532b1325132a2b8a8b5a265a6b3b873b2635163b372b832b5325386a3b5b263b372b53265325386b263b372728386328132))).map Grid.toRows)
private def box12112_22_gram252_run0 : Option (Grid 12) := box12112_22_gram252_run0Rows.map Grid.ofRows
private theorem box12112_22_gram252_run0_eq : (box12112_22_gram251_left.bind (run row12112Orientation.signs 29 0x51baa1b8b1a5a182b532b1325132a2b8a8b5a265a6b3b873b2635163b372b832b5325386a3b5b263b372b53265325386b263b372728386328132)) = box12112_22_gram252_run0 := by decide +kernel

private theorem box12112_22_gram252_run : box12112_22_gram251_left.bind (run row12112Orientation.signs 29 0x51baa1b8b1a5a182b532b1325132a2b8a8b5a265a6b3b873b2635163b372b832b5325386a3b5b263b372b53265325386b263b372728386328132) = box12112_22_gram252_run0 :=
  box12112_22_gram252_run0_eq

def box12112_22_gram252 : Tree 12 := .close 29 0x51baa1b8b1a5a182b532b1325132a2b8a8b5a265a6b3b873b2635163b372b832b5325386a3b5b263b372b53265325386b263b372728386328132
private theorem box12112_22_gram252_checked : box12112_22_gram252.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram251_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram252_run (by decide +kernel)

private def box12112_22_gram253_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram251_right.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b1328132))).map Grid.toRows)
private def box12112_22_gram253_run0 : Option (Grid 12) := box12112_22_gram253_run0Rows.map Grid.ofRows
private theorem box12112_22_gram253_run0_eq : (box12112_22_gram251_right.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b1328132)) = box12112_22_gram253_run0 := by decide +kernel

private theorem box12112_22_gram253_run : box12112_22_gram251_right.bind (run row12112Orientation.signs 14 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b1328132) = box12112_22_gram253_run0 :=
  box12112_22_gram253_run0_eq

def box12112_22_gram253 : Tree 12 := .close 14 0x51baa1b8a8b5b1a5b873b56351635382a182b372b8326532b1328132
private theorem box12112_22_gram253_checked : box12112_22_gram253.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram251_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram253_run (by decide +kernel)

def box12112_22_gram251 : Tree 12 := .split 37 0x7263a2535386a8b5a3b5a265a6b376b3b8738673b563b372a3b5a385b563b2637263b372b83265325386a8b576b3b8738673b563b2637263b372b8326532538676b3b263863265326132 2 8 (-128174959840616) box12112_22_gram252 box12112_22_gram253
private theorem box12112_22_gram251_checked : box12112_22_gram251.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram250_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram251_run box12112_22_gram251_left_eq box12112_22_gram251_right_eq box12112_22_gram252_checked box12112_22_gram253_checked

private def box12112_22_gram254_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram250_right.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a152b83275326532b1325132a2b85386a8b5a26576b3b8738673b563b26372635163b372b8326532538676b3b263863265326132))).map Grid.toRows)
private def box12112_22_gram254_run0 : Option (Grid 12) := box12112_22_gram254_run0Rows.map Grid.ofRows
private theorem box12112_22_gram254_run0_eq : (box12112_22_gram250_right.bind (run row12112Orientation.signs 32 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a152b83275326532b1325132a2b85386a8b5a26576b3b8738673b563b26372635163b372b8326532538676b3b263863265326132)) = box12112_22_gram254_run0 := by decide +kernel

private def box12112_22_gram254_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram254_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a187a8b5a7b5))).map Grid.toRows)
private def box12112_22_gram254_run32 : Option (Grid 12) := box12112_22_gram254_run32Rows.map Grid.ofRows
private theorem box12112_22_gram254_run32_eq : (box12112_22_gram254_run0.bind (run row12112Orientation.signs 5 0x51baa1b8a187a8b5a7b5)) = box12112_22_gram254_run32 := by decide +kernel

private theorem box12112_22_gram254_run : box12112_22_gram250_right.bind (run row12112Orientation.signs 37 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a152b83275326532b1325132a2b85386a8b5a26576b3b8738673b563b26372635163b372b8326532538676b3b263863265326132) = box12112_22_gram254_run32 :=
  run_from_eq row12112Orientation.signs 32 5 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a152b83275326532b1325132a2b85386a8b5a26576b3b8738673b563b26372635163b372b8326532538676b3b263863265326132 box12112_22_gram254_run0_eq (box12112_22_gram254_run32_eq)

def box12112_22_gram254 : Tree 12 := .close 37 0x51baa1b8a187a8b5a7b5b1a5b873b56375635163b372a152b83275326532b1325132a2b85386a8b5a26576b3b8738673b563b26372635163b372b8326532538676b3b263863265326132
private theorem box12112_22_gram254_checked : box12112_22_gram254.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram250_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram254_run (by decide +kernel)

def box12112_22_gram250 : Tree 12 := .split 13 0xb372b263b37281325386b276b16576837283b263816386322130 3 6 (-17129694464417) box12112_22_gram251 box12112_22_gram254
private theorem box12112_22_gram250_checked : box12112_22_gram250.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram249_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram250_run box12112_22_gram250_left_eq box12112_22_gram250_right_eq box12112_22_gram251_checked box12112_22_gram254_checked

private def box12112_22_gram255_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram249_right.bind (run row12112Orientation.signs 1 0x2130))).map Grid.toRows)
private def box12112_22_gram255_run0 : Option (Grid 12) := box12112_22_gram255_run0Rows.map Grid.ofRows
private theorem box12112_22_gram255_run0_eq : (box12112_22_gram249_right.bind (run row12112Orientation.signs 1 0x2130)) = box12112_22_gram255_run0 := by decide +kernel

private theorem box12112_22_gram255_run : box12112_22_gram249_right.bind (run row12112Orientation.signs 1 0x2130) = box12112_22_gram255_run0 :=
  box12112_22_gram255_run0_eq

private def box12112_22_gram255_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram255_run0 0 0 3 6 (-17129694464417) false).map Grid.toRows)
private def box12112_22_gram255_left : Option (Grid 12) := box12112_22_gram255_leftRows.map Grid.ofRows
private theorem box12112_22_gram255_left_eq : splitChild? row12112Orientation.signs box12112_22_gram255_run0 0 0 3 6 (-17129694464417) false = box12112_22_gram255_left := by decide +kernel

private def box12112_22_gram255_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram255_run0 0 0 3 6 (-17129694464417) true).map Grid.toRows)
private def box12112_22_gram255_right : Option (Grid 12) := box12112_22_gram255_rightRows.map Grid.ofRows
private theorem box12112_22_gram255_right_eq : splitChild? row12112Orientation.signs box12112_22_gram255_run0 0 0 3 6 (-17129694464417) true = box12112_22_gram255_right := by decide +kernel

private def box12112_22_gram256_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram255_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b165768372837263816386326032))).map Grid.toRows)
private def box12112_22_gram256_run0 : Option (Grid 12) := box12112_22_gram256_run0Rows.map Grid.ofRows
private theorem box12112_22_gram256_run0_eq : (box12112_22_gram255_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b165768372837263816386326032)) = box12112_22_gram256_run0 := by decide +kernel

private theorem box12112_22_gram256_run : box12112_22_gram255_left.bind (run row12112Orientation.signs 13 0xb263b372b263b372b263b376b165768372837263816386326032) = box12112_22_gram256_run0 :=
  box12112_22_gram256_run0_eq

private def box12112_22_gram256_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram256_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram256_left : Option (Grid 12) := box12112_22_gram256_leftRows.map Grid.ofRows
private theorem box12112_22_gram256_left_eq : splitChild? row12112Orientation.signs box12112_22_gram256_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram256_left := by decide +kernel

private def box12112_22_gram256_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram256_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram256_right : Option (Grid 12) := box12112_22_gram256_rightRows.map Grid.ofRows
private theorem box12112_22_gram256_right_eq : splitChild? row12112Orientation.signs box12112_22_gram256_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram256_right := by decide +kernel

private def box12112_22_gram257_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram256_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a152a2b172b1a15051baa0b8b1a5a182a251a05151baa8b5b1a5a1949183b873b563b263b3729362a052b832b132b0329271b263b372b263b063b3729172653271325132503292867283b2638063506353825082b37286328132))).map Grid.toRows)
private def box12112_22_gram257_run0 : Option (Grid 12) := box12112_22_gram257_run0Rows.map Grid.ofRows
private theorem box12112_22_gram257_run0_eq : (box12112_22_gram256_left.bind (run row12112Orientation.signs 32 0x21a5a1949172a152a2b172b1a15051baa0b8b1a5a182a251a05151baa8b5b1a5a1949183b873b563b263b3729362a052b832b132b0329271b263b372b263b063b3729172653271325132503292867283b2638063506353825082b37286328132)) = box12112_22_gram257_run0 := by decide +kernel

private def box12112_22_gram257_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram257_run0.bind (run row12112Orientation.signs 16 0x21a5a1949172a152a2b172b1a15051baa0b8b1a5a182a251a05151baa8b5b1a5))).map Grid.toRows)
private def box12112_22_gram257_run32 : Option (Grid 12) := box12112_22_gram257_run32Rows.map Grid.ofRows
private theorem box12112_22_gram257_run32_eq : (box12112_22_gram257_run0.bind (run row12112Orientation.signs 16 0x21a5a1949172a152a2b172b1a15051baa0b8b1a5a182a251a05151baa8b5b1a5)) = box12112_22_gram257_run32 := by decide +kernel

private theorem box12112_22_gram257_run : box12112_22_gram256_left.bind (run row12112Orientation.signs 48 0x21a5a1949172a152a2b172b1a15051baa0b8b1a5a182a251a05151baa8b5b1a5a1949183b873b563b263b3729362a052b832b132b0329271b263b372b263b063b3729172653271325132503292867283b2638063506353825082b37286328132) = box12112_22_gram257_run32 :=
  run_from_eq row12112Orientation.signs 32 16 0x21a5a1949172a152a2b172b1a15051baa0b8b1a5a182a251a05151baa8b5b1a5a1949183b873b563b263b3729362a052b832b132b0329271b263b372b263b063b3729172653271325132503292867283b2638063506353825082b37286328132 box12112_22_gram257_run0_eq (box12112_22_gram257_run32_eq)

def box12112_22_gram257 : Tree 12 := .close 48 0x21a5a1949172a152a2b172b1a15051baa0b8b1a5a182a251a05151baa8b5b1a5a1949183b873b563b263b3729362a052b832b132b0329271b263b372b263b063b3729172653271325132503292867283b2638063506353825082b37286328132
private theorem box12112_22_gram257_checked : box12112_22_gram257.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram256_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram257_run (by decide +kernel)

private def box12112_22_gram258_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram256_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a182b372b832b132a251a150a0b8a8b5b873b863b563b263b063b372a0526532513250327283b263806350635382b37286328132))).map Grid.toRows)
private def box12112_22_gram258_run0 : Option (Grid 12) := box12112_22_gram258_run0Rows.map Grid.ofRows
private theorem box12112_22_gram258_run0_eq : (box12112_22_gram256_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a182b372b832b132a251a150a0b8a8b5b873b863b563b263b063b372a0526532513250327283b263806350635382b37286328132)) = box12112_22_gram258_run0 := by decide +kernel

private theorem box12112_22_gram258_run : box12112_22_gram256_right.bind (run row12112Orientation.signs 32 0x51baa1b8a8b5b1a5b873b563a182b372b832b132a251a150a0b8a8b5b873b863b563b263b063b372a0526532513250327283b263806350635382b37286328132) = box12112_22_gram258_run0 :=
  box12112_22_gram258_run0_eq

def box12112_22_gram258 : Tree 12 := .close 32 0x51baa1b8a8b5b1a5b873b563a182b372b832b132a251a150a0b8a8b5b873b863b563b263b063b372a0526532513250327283b263806350635382b37286328132
private theorem box12112_22_gram258_checked : box12112_22_gram258.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram256_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram258_run (by decide +kernel)

def box12112_22_gram256 : Tree 12 := .split 13 0xb263b372b263b372b263b376b165768372837263816386326032 2 8 (-128174959840616) box12112_22_gram257 box12112_22_gram258
private theorem box12112_22_gram256_checked : box12112_22_gram256.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram255_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram256_run box12112_22_gram256_left_eq box12112_22_gram256_right_eq box12112_22_gram257_checked box12112_22_gram258_checked

private def box12112_22_gram259_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram255_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b27676838632b165728372638163865265326132))).map Grid.toRows)
private def box12112_22_gram259_run0 : Option (Grid 12) := box12112_22_gram259_run0Rows.map Grid.ofRows
private theorem box12112_22_gram259_run0_eq : (box12112_22_gram255_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b27676838632b165728372638163865265326132)) = box12112_22_gram259_run0 := by decide +kernel

private theorem box12112_22_gram259_run : box12112_22_gram255_right.bind (run row12112Orientation.signs 16 0xb263b372b263b372b263b372b27676838632b165728372638163865265326132) = box12112_22_gram259_run0 :=
  box12112_22_gram259_run0_eq

private def box12112_22_gram259_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram259_run0 0 0 2 8 (-128174959840616) false).map Grid.toRows)
private def box12112_22_gram259_left : Option (Grid 12) := box12112_22_gram259_leftRows.map Grid.ofRows
private theorem box12112_22_gram259_left_eq : splitChild? row12112Orientation.signs box12112_22_gram259_run0 0 0 2 8 (-128174959840616) false = box12112_22_gram259_left := by decide +kernel

private def box12112_22_gram259_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram259_run0 0 0 2 8 (-128174959840616) true).map Grid.toRows)
private def box12112_22_gram259_right : Option (Grid 12) := box12112_22_gram259_rightRows.map Grid.ofRows
private theorem box12112_22_gram259_right_eq : splitChild? row12112Orientation.signs box12112_22_gram259_run0 0 0 2 8 (-128174959840616) true = box12112_22_gram259_right := by decide +kernel

private def box12112_22_gram260_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram259_left.bind (run row12112Orientation.signs 2 0xb3727283))).map Grid.toRows)
private def box12112_22_gram260_run0 : Option (Grid 12) := box12112_22_gram260_run0Rows.map Grid.ofRows
private theorem box12112_22_gram260_run0_eq : (box12112_22_gram259_left.bind (run row12112Orientation.signs 2 0xb3727283)) = box12112_22_gram260_run0 := by decide +kernel

private theorem box12112_22_gram260_run : box12112_22_gram259_left.bind (run row12112Orientation.signs 2 0xb3727283) = box12112_22_gram260_run0 :=
  box12112_22_gram260_run0_eq

private def box12112_22_gram260_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram260_run0 0 0 2 3 (45106509053039) false).map Grid.toRows)
private def box12112_22_gram260_left : Option (Grid 12) := box12112_22_gram260_leftRows.map Grid.ofRows
private theorem box12112_22_gram260_left_eq : splitChild? row12112Orientation.signs box12112_22_gram260_run0 0 0 2 3 (45106509053039) false = box12112_22_gram260_left := by decide +kernel

private def box12112_22_gram260_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_22_gram260_run0 0 0 2 3 (45106509053039) true).map Grid.toRows)
private def box12112_22_gram260_right : Option (Grid 12) := box12112_22_gram260_rightRows.map Grid.ofRows
private theorem box12112_22_gram260_right_eq : splitChild? row12112Orientation.signs box12112_22_gram260_run0 0 0 2 3 (45106509053039) true = box12112_22_gram260_right := by decide +kernel

private def box12112_22_gram261_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram260_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130))).map Grid.toRows)
private def box12112_22_gram261_run0 : Option (Grid 12) := box12112_22_gram261_run0Rows.map Grid.ofRows
private theorem box12112_22_gram261_run0_eq : (box12112_22_gram260_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130)) = box12112_22_gram261_run0 := by decide +kernel

private theorem box12112_22_gram261_run : box12112_22_gram260_left.bind (run row12112Orientation.signs 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130) = box12112_22_gram261_run0 :=
  box12112_22_gram261_run0_eq

def box12112_22_gram261 : Tree 12 := .close 14 0xb1a5a1949183b56353825182b37293626532b1328132513292712130
private theorem box12112_22_gram261_checked : box12112_22_gram261.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram260_left = true :=
  Tree.checkToFrom_close_eq box12112_22_gram261_run (by decide +kernel)

private def box12112_22_gram262_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram260_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130))).map Grid.toRows)
private def box12112_22_gram262_run0 : Option (Grid 12) := box12112_22_gram262_run0Rows.map Grid.ofRows
private theorem box12112_22_gram262_run0_eq : (box12112_22_gram260_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130)) = box12112_22_gram262_run0 := by decide +kernel

private theorem box12112_22_gram262_run : box12112_22_gram260_right.bind (run row12112Orientation.signs 10 0xb1a5a1949183b5639362b1328132513292712130) = box12112_22_gram262_run0 :=
  box12112_22_gram262_run0_eq

def box12112_22_gram262 : Tree 12 := .close 10 0xb1a5a1949183b5639362b1328132513292712130
private theorem box12112_22_gram262_checked : box12112_22_gram262.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram260_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram262_run (by decide +kernel)

def box12112_22_gram260 : Tree 12 := .split 2 0xb3727283 2 3 (45106509053039) box12112_22_gram261 box12112_22_gram262
private theorem box12112_22_gram260_checked : box12112_22_gram260.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram259_left = true :=
  Tree.checkToFrom_split_eq box12112_22_gram260_run box12112_22_gram260_left_eq box12112_22_gram260_right_eq box12112_22_gram261_checked box12112_22_gram262_checked

private def box12112_22_gram263_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_22_gram259_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b873b563a182b3726532b1325132a8b5a2857283b873b56365825382b372b83286328132))).map Grid.toRows)
private def box12112_22_gram263_run0 : Option (Grid 12) := box12112_22_gram263_run0Rows.map Grid.ofRows
private theorem box12112_22_gram263_run0_eq : (box12112_22_gram259_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b873b563a182b3726532b1325132a8b5a2857283b873b56365825382b372b83286328132)) = box12112_22_gram263_run0 := by decide +kernel

private theorem box12112_22_gram263_run : box12112_22_gram259_right.bind (run row12112Orientation.signs 22 0x51baa1b8a8b5b1a5b873b563a182b3726532b1325132a8b5a2857283b873b56365825382b372b83286328132) = box12112_22_gram263_run0 :=
  box12112_22_gram263_run0_eq

def box12112_22_gram263 : Tree 12 := .close 22 0x51baa1b8a8b5b1a5b873b563a182b3726532b1325132a8b5a2857283b873b56365825382b372b83286328132
private theorem box12112_22_gram263_checked : box12112_22_gram263.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram259_right = true :=
  Tree.checkToFrom_close_eq box12112_22_gram263_run (by decide +kernel)

def box12112_22_gram259 : Tree 12 := .split 16 0xb263b372b263b372b263b372b27676838632b165728372638163865265326132 2 8 (-128174959840616) box12112_22_gram260 box12112_22_gram263
private theorem box12112_22_gram259_checked : box12112_22_gram259.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram255_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram259_run box12112_22_gram259_left_eq box12112_22_gram259_right_eq box12112_22_gram260_checked box12112_22_gram263_checked

def box12112_22_gram255 : Tree 12 := .split 1 0x2130 3 6 (-17129694464417) box12112_22_gram256 box12112_22_gram259
private theorem box12112_22_gram255_checked : box12112_22_gram255.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram249_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram255_run box12112_22_gram255_left_eq box12112_22_gram255_right_eq box12112_22_gram256_checked box12112_22_gram259_checked

def box12112_22_gram249 : Tree 12 := .split 1 0x8652 2 3 (38569662837059) box12112_22_gram250 box12112_22_gram255
theorem box12112_22_gram249_checked : box12112_22_gram249.checkToFrom row12112Orientation.signs (fun _ => false) box12112_22_gram219_right = true :=
  Tree.checkToFrom_split_eq box12112_22_gram249_run box12112_22_gram249_left_eq box12112_22_gram249_right_eq box12112_22_gram250_checked box12112_22_gram255_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
