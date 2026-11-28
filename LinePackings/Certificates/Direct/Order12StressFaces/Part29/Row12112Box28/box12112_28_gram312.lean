module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part29.Row12112Box28.Bounds

/-! # Gram checks for row 12112 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box12112_28_gram312_run : box12112_28_gram278_right.bind (run row12112Orientation.signs 0 0x0) = box12112_28_gram278_right :=
  run_from_zero row12112Orientation.signs 0 box12112_28_gram278_right

private def box12112_28_gram312_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram278_right 0 0 2 3 (41018641933202) false).map Grid.toRows)
private def box12112_28_gram312_left : Option (Grid 12) := box12112_28_gram312_leftRows.map Grid.ofRows
private theorem box12112_28_gram312_left_eq : splitChild? row12112Orientation.signs box12112_28_gram278_right 0 0 2 3 (41018641933202) false = box12112_28_gram312_left := by decide +kernel

private def box12112_28_gram312_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram278_right 0 0 2 3 (41018641933202) true).map Grid.toRows)
private def box12112_28_gram312_right : Option (Grid 12) := box12112_28_gram312_rightRows.map Grid.ofRows
private theorem box12112_28_gram312_right_eq : splitChild? row12112Orientation.signs box12112_28_gram278_right 0 0 2 3 (41018641933202) true = box12112_28_gram312_right := by decide +kernel

private def box12112_28_gram313_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram312_left.bind (run row12112Orientation.signs 30 0xb372b832a38576b3b873b263b3725386a8b5b873b563b263b372b832b263b372653281325386b16572837263816386327683b2638652653261322130))).map Grid.toRows)
private def box12112_28_gram313_run0 : Option (Grid 12) := box12112_28_gram313_run0Rows.map Grid.ofRows
private theorem box12112_28_gram313_run0_eq : (box12112_28_gram312_left.bind (run row12112Orientation.signs 30 0xb372b832a38576b3b873b263b3725386a8b5b873b563b263b372b832b263b372653281325386b16572837263816386327683b2638652653261322130)) = box12112_28_gram313_run0 := by decide +kernel

private theorem box12112_28_gram313_run : box12112_28_gram312_left.bind (run row12112Orientation.signs 30 0xb372b832a38576b3b873b263b3725386a8b5b873b563b263b372b832b263b372653281325386b16572837263816386327683b2638652653261322130) = box12112_28_gram313_run0 :=
  box12112_28_gram313_run0_eq

private def box12112_28_gram313_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram313_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram313_left : Option (Grid 12) := box12112_28_gram313_leftRows.map Grid.ofRows
private theorem box12112_28_gram313_left_eq : splitChild? row12112Orientation.signs box12112_28_gram313_run0 0 0 3 6 (9193845359897) false = box12112_28_gram313_left := by decide +kernel

private def box12112_28_gram313_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram313_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram313_right : Option (Grid 12) := box12112_28_gram313_rightRows.map Grid.ofRows
private theorem box12112_28_gram313_right_eq : splitChild? row12112Orientation.signs box12112_28_gram313_run0 0 0 3 6 (9193845359897) true = box12112_28_gram313_right := by decide +kernel

private def box12112_28_gram314_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram313_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5a6b3b873b563a653b372b832b132a186a8b5a3b5a365a6b3b873b563b2637263a653b372b832653251325386a3b5a36576b3b563b2637263b3726532538676b3b263b372b263726376b3b372653253867263516376b3b263816365326132))).map Grid.toRows)
private def box12112_28_gram314_run0 : Option (Grid 12) := box12112_28_gram314_run0Rows.map Grid.ofRows
private theorem box12112_28_gram314_run0_eq : (box12112_28_gram313_left.bind (run row12112Orientation.signs 32 0x51baa1b8a186a8b5b1a5a6b3b873b563a653b372b832b132a186a8b5a3b5a365a6b3b873b563b2637263a653b372b832653251325386a3b5a36576b3b563b2637263b3726532538676b3b263b372b263726376b3b372653253867263516376b3b263816365326132)) = box12112_28_gram314_run0 := by decide +kernel

private def box12112_28_gram314_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram314_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a186a8b5b1a5a6b3b873b563a653b372b832b132a186a8b5a3b5a365a6b3b873b563b263))).map Grid.toRows)
private def box12112_28_gram314_run32 : Option (Grid 12) := box12112_28_gram314_run32Rows.map Grid.ofRows
private theorem box12112_28_gram314_run32_eq : (box12112_28_gram314_run0.bind (run row12112Orientation.signs 20 0x51baa1b8a186a8b5b1a5a6b3b873b563a653b372b832b132a186a8b5a3b5a365a6b3b873b563b263)) = box12112_28_gram314_run32 := by decide +kernel

private theorem box12112_28_gram314_run : box12112_28_gram313_left.bind (run row12112Orientation.signs 52 0x51baa1b8a186a8b5b1a5a6b3b873b563a653b372b832b132a186a8b5a3b5a365a6b3b873b563b2637263a653b372b832653251325386a3b5a36576b3b563b2637263b3726532538676b3b263b372b263726376b3b372653253867263516376b3b263816365326132) = box12112_28_gram314_run32 :=
  run_from_eq row12112Orientation.signs 32 20 0x51baa1b8a186a8b5b1a5a6b3b873b563a653b372b832b132a186a8b5a3b5a365a6b3b873b563b2637263a653b372b832653251325386a3b5a36576b3b563b2637263b3726532538676b3b263b372b263726376b3b372653253867263516376b3b263816365326132 box12112_28_gram314_run0_eq (box12112_28_gram314_run32_eq)

def box12112_28_gram314 : Tree 12 := .close 52 0x51baa1b8a186a8b5b1a5a6b3b873b563a653b372b832b132a186a8b5a3b5a365a6b3b873b563b2637263a653b372b832653251325386a3b5a36576b3b563b2637263b3726532538676b3b263b372b263726376b3b372653253867263516376b3b263816365326132
private theorem box12112_28_gram314_checked : box12112_28_gram314.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram313_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram314_run (by decide +kernel)

private def box12112_28_gram315_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram313_right.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a5b873b563b372a152b832a6326532b1325132a2b85386a8b5a365b563b263726381635163863265326132))).map Grid.toRows)
private def box12112_28_gram315_run0 : Option (Grid 12) := box12112_28_gram315_run0Rows.map Grid.ofRows
private theorem box12112_28_gram315_run0_eq : (box12112_28_gram313_right.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a5b873b563b372a152b832a6326532b1325132a2b85386a8b5a365b563b263726381635163863265326132)) = box12112_28_gram315_run0 := by decide +kernel

private theorem box12112_28_gram315_run : box12112_28_gram313_right.bind (run row12112Orientation.signs 26 0x51baa1b8a186a8b5b1a5b873b563b372a152b832a6326532b1325132a2b85386a8b5a365b563b263726381635163863265326132) = box12112_28_gram315_run0 :=
  box12112_28_gram315_run0_eq

def box12112_28_gram315 : Tree 12 := .close 26 0x51baa1b8a186a8b5b1a5b873b563b372a152b832a6326532b1325132a2b85386a8b5a365b563b263726381635163863265326132
private theorem box12112_28_gram315_checked : box12112_28_gram315.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram313_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram315_run (by decide +kernel)

def box12112_28_gram313 : Tree 12 := .split 30 0xb372b832a38576b3b873b263b3725386a8b5b873b563b263b372b832b263b372653281325386b16572837263816386327683b2638652653261322130 3 6 (9193845359897) box12112_28_gram314 box12112_28_gram315
private theorem box12112_28_gram313_checked : box12112_28_gram313.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram312_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram313_run box12112_28_gram313_left_eq box12112_28_gram313_right_eq box12112_28_gram314_checked box12112_28_gram315_checked

private def box12112_28_gram316_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram312_right.bind (run row12112Orientation.signs 5 0xb1628652613251322130))).map Grid.toRows)
private def box12112_28_gram316_run0 : Option (Grid 12) := box12112_28_gram316_run0Rows.map Grid.ofRows
private theorem box12112_28_gram316_run0_eq : (box12112_28_gram312_right.bind (run row12112Orientation.signs 5 0xb1628652613251322130)) = box12112_28_gram316_run0 := by decide +kernel

private theorem box12112_28_gram316_run : box12112_28_gram312_right.bind (run row12112Orientation.signs 5 0xb1628652613251322130) = box12112_28_gram316_run0 :=
  box12112_28_gram316_run0_eq

private def box12112_28_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram316_run0 0 0 3 6 (9193845359897) false).map Grid.toRows)
private def box12112_28_gram316_left : Option (Grid 12) := box12112_28_gram316_leftRows.map Grid.ofRows
private theorem box12112_28_gram316_left_eq : splitChild? row12112Orientation.signs box12112_28_gram316_run0 0 0 3 6 (9193845359897) false = box12112_28_gram316_left := by decide +kernel

private def box12112_28_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram316_run0 0 0 3 6 (9193845359897) true).map Grid.toRows)
private def box12112_28_gram316_right : Option (Grid 12) := box12112_28_gram316_rightRows.map Grid.ofRows
private theorem box12112_28_gram316_right_eq : splitChild? row12112Orientation.signs box12112_28_gram316_run0 0 0 3 6 (9193845359897) true = box12112_28_gram316_right := by decide +kernel

private def box12112_28_gram317_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram316_left.bind (run row12112Orientation.signs 3 0x726376836032))).map Grid.toRows)
private def box12112_28_gram317_run0 : Option (Grid 12) := box12112_28_gram317_run0Rows.map Grid.ofRows
private theorem box12112_28_gram317_run0_eq : (box12112_28_gram316_left.bind (run row12112Orientation.signs 3 0x726376836032)) = box12112_28_gram317_run0 := by decide +kernel

private theorem box12112_28_gram317_run : box12112_28_gram316_left.bind (run row12112Orientation.signs 3 0x726376836032) = box12112_28_gram317_run0 :=
  box12112_28_gram317_run0_eq

private def box12112_28_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram317_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram317_left : Option (Grid 12) := box12112_28_gram317_leftRows.map Grid.ofRows
private theorem box12112_28_gram317_left_eq : splitChild? row12112Orientation.signs box12112_28_gram317_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram317_left := by decide +kernel

private def box12112_28_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram317_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram317_right : Option (Grid 12) := box12112_28_gram317_rightRows.map Grid.ofRows
private theorem box12112_28_gram317_right_eq : splitChild? row12112Orientation.signs box12112_28_gram317_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram317_right := by decide +kernel

private def box12112_28_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram317_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b063b372b263b372b2638163b37286328673b26376327132728372855063653275217283))).map Grid.toRows)
private def box12112_28_gram318_run0 : Option (Grid 12) := box12112_28_gram318_run0Rows.map Grid.ofRows
private theorem box12112_28_gram318_run0_eq : (box12112_28_gram317_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b063b372b263b372b2638163b37286328673b26376327132728372855063653275217283)) = box12112_28_gram318_run0 := by decide +kernel

private theorem box12112_28_gram318_run : box12112_28_gram317_left.bind (run row12112Orientation.signs 22 0xb372b263b372b263b063b372b263b372b2638163b37286328673b26376327132728372855063653275217283) = box12112_28_gram318_run0 :=
  box12112_28_gram318_run0_eq

private def box12112_28_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram318_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram318_left : Option (Grid 12) := box12112_28_gram318_leftRows.map Grid.ofRows
private theorem box12112_28_gram318_left_eq : splitChild? row12112Orientation.signs box12112_28_gram318_run0 0 0 2 3 (47138781770448) false = box12112_28_gram318_left := by decide +kernel

private def box12112_28_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram318_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram318_right : Option (Grid 12) := box12112_28_gram318_rightRows.map Grid.ofRows
private theorem box12112_28_gram318_right_eq : splitChild? row12112Orientation.signs box12112_28_gram318_run0 0 0 2 3 (47138781770448) true = box12112_28_gram318_right := by decide +kernel

private def box12112_28_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram318_left.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b873b563b26353825182b3729362a052b8326532b13281325132503292712130))).map Grid.toRows)
private def box12112_28_gram319_run0 : Option (Grid 12) := box12112_28_gram319_run0Rows.map Grid.ofRows
private theorem box12112_28_gram319_run0_eq : (box12112_28_gram318_left.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b873b563b26353825182b3729362a052b8326532b13281325132503292712130)) = box12112_28_gram319_run0 := by decide +kernel

private theorem box12112_28_gram319_run : box12112_28_gram318_left.bind (run row12112Orientation.signs 30 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b873b563b26353825182b3729362a052b8326532b13281325132503292712130) = box12112_28_gram319_run0 :=
  box12112_28_gram319_run0_eq

def box12112_28_gram319 : Tree 12 := .close 30 0xb1a2b172a1527132a2b1a251a15051baa0b8a8b5b1a5a19472839183b873b563b26353825182b3729362a052b8326532b13281325132503292712130
private theorem box12112_28_gram319_checked : box12112_28_gram319.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram318_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram319_run (by decide +kernel)

private def box12112_28_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram318_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram320_run0 : Option (Grid 12) := box12112_28_gram320_run0Rows.map Grid.ofRows
private theorem box12112_28_gram320_run0_eq : (box12112_28_gram318_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130)) = box12112_28_gram320_run0 := by decide +kernel

private theorem box12112_28_gram320_run : box12112_28_gram318_right.bind (run row12112Orientation.signs 13 0xb1a5a1949183b5635382518293626532b1328132513292712130) = box12112_28_gram320_run0 :=
  box12112_28_gram320_run0_eq

def box12112_28_gram320 : Tree 12 := .close 13 0xb1a5a1949183b5635382518293626532b1328132513292712130
private theorem box12112_28_gram320_checked : box12112_28_gram320.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram318_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram320_run (by decide +kernel)

def box12112_28_gram318 : Tree 12 := .split 22 0xb372b263b372b263b063b372b263b372b2638163b37286328673b26376327132728372855063653275217283 2 3 (47138781770448) box12112_28_gram319 box12112_28_gram320
private theorem box12112_28_gram318_checked : box12112_28_gram318.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram317_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram318_run box12112_28_gram318_left_eq box12112_28_gram318_right_eq box12112_28_gram319_checked box12112_28_gram320_checked

private def box12112_28_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram317_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a265b873b863b563b263b37265325386b263b3726532b2767683728353828632))).map Grid.toRows)
private def box12112_28_gram321_run0 : Option (Grid 12) := box12112_28_gram321_run0Rows.map Grid.ofRows
private theorem box12112_28_gram321_run0_eq : (box12112_28_gram317_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a265b873b863b563b263b37265325386b263b3726532b2767683728353828632)) = box12112_28_gram321_run0 := by decide +kernel

private theorem box12112_28_gram321_run : box12112_28_gram317_right.bind (run row12112Orientation.signs 27 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a265b873b863b563b263b37265325386b263b3726532b2767683728353828632) = box12112_28_gram321_run0 :=
  box12112_28_gram321_run0_eq

def box12112_28_gram321 : Tree 12 := .close 27 0x51bab1a5b563b372a1526532b1325132a2b85386a8b5a265b873b863b563b263b37265325386b263b3726532b2767683728353828632
private theorem box12112_28_gram321_checked : box12112_28_gram321.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram317_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram321_run (by decide +kernel)

def box12112_28_gram317 : Tree 12 := .split 3 0x726376836032 2 8 (-130234429369521) box12112_28_gram318 box12112_28_gram321
private theorem box12112_28_gram317_checked : box12112_28_gram317.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram316_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram317_run box12112_28_gram317_left_eq box12112_28_gram317_right_eq box12112_28_gram318_checked box12112_28_gram321_checked

private def box12112_28_gram322_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram316_right.bind (run row12112Orientation.signs 6 0x768372638163865265326132))).map Grid.toRows)
private def box12112_28_gram322_run0 : Option (Grid 12) := box12112_28_gram322_run0Rows.map Grid.ofRows
private theorem box12112_28_gram322_run0_eq : (box12112_28_gram316_right.bind (run row12112Orientation.signs 6 0x768372638163865265326132)) = box12112_28_gram322_run0 := by decide +kernel

private theorem box12112_28_gram322_run : box12112_28_gram316_right.bind (run row12112Orientation.signs 6 0x768372638163865265326132) = box12112_28_gram322_run0 :=
  box12112_28_gram322_run0_eq

private def box12112_28_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram322_run0 0 0 2 8 (-130234429369521) false).map Grid.toRows)
private def box12112_28_gram322_left : Option (Grid 12) := box12112_28_gram322_leftRows.map Grid.ofRows
private theorem box12112_28_gram322_left_eq : splitChild? row12112Orientation.signs box12112_28_gram322_run0 0 0 2 8 (-130234429369521) false = box12112_28_gram322_left := by decide +kernel

private def box12112_28_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram322_run0 0 0 2 8 (-130234429369521) true).map Grid.toRows)
private def box12112_28_gram322_right : Option (Grid 12) := box12112_28_gram322_rightRows.map Grid.ofRows
private theorem box12112_28_gram322_right_eq : splitChild? row12112Orientation.signs box12112_28_gram322_run0 0 0 2 8 (-130234429369521) true = box12112_28_gram322_right := by decide +kernel

private def box12112_28_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram322_left.bind (run row12112Orientation.signs 31 0xa8b5a285b873b563b372a8b5b873b563b263b372b263b3729183b2638163b3728673b263b37293627632713292717283b263728575217285728375635382))).map Grid.toRows)
private def box12112_28_gram323_run0 : Option (Grid 12) := box12112_28_gram323_run0Rows.map Grid.ofRows
private theorem box12112_28_gram323_run0_eq : (box12112_28_gram322_left.bind (run row12112Orientation.signs 31 0xa8b5a285b873b563b372a8b5b873b563b263b372b263b3729183b2638163b3728673b263b37293627632713292717283b263728575217285728375635382)) = box12112_28_gram323_run0 := by decide +kernel

private theorem box12112_28_gram323_run : box12112_28_gram322_left.bind (run row12112Orientation.signs 31 0xa8b5a285b873b563b372a8b5b873b563b263b372b263b3729183b2638163b3728673b263b37293627632713292717283b263728575217285728375635382) = box12112_28_gram323_run0 :=
  box12112_28_gram323_run0_eq

private def box12112_28_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram323_run0 0 0 2 3 (47138781770448) false).map Grid.toRows)
private def box12112_28_gram323_left : Option (Grid 12) := box12112_28_gram323_leftRows.map Grid.ofRows
private theorem box12112_28_gram323_left_eq : splitChild? row12112Orientation.signs box12112_28_gram323_run0 0 0 2 3 (47138781770448) false = box12112_28_gram323_left := by decide +kernel

private def box12112_28_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12112Orientation.signs box12112_28_gram323_run0 0 0 2 3 (47138781770448) true).map Grid.toRows)
private def box12112_28_gram323_right : Option (Grid 12) := box12112_28_gram323_rightRows.map Grid.ofRows
private theorem box12112_28_gram323_right_eq : splitChild? row12112Orientation.signs box12112_28_gram323_run0 0 0 2 3 (47138781770448) true = box12112_28_gram323_right := by decide +kernel

private def box12112_28_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram323_left.bind (run row12112Orientation.signs 24 0x543254b142b154616451425151bab1a5a1949183b563b2635382a1825182b37293626532b13281326132513292712130))).map Grid.toRows)
private def box12112_28_gram324_run0 : Option (Grid 12) := box12112_28_gram324_run0Rows.map Grid.ofRows
private theorem box12112_28_gram324_run0_eq : (box12112_28_gram323_left.bind (run row12112Orientation.signs 24 0x543254b142b154616451425151bab1a5a1949183b563b2635382a1825182b37293626532b13281326132513292712130)) = box12112_28_gram324_run0 := by decide +kernel

private theorem box12112_28_gram324_run : box12112_28_gram323_left.bind (run row12112Orientation.signs 24 0x543254b142b154616451425151bab1a5a1949183b563b2635382a1825182b37293626532b13281326132513292712130) = box12112_28_gram324_run0 :=
  box12112_28_gram324_run0_eq

def box12112_28_gram324 : Tree 12 := .close 24 0x543254b142b154616451425151bab1a5a1949183b563b2635382a1825182b37293626532b13281326132513292712130
private theorem box12112_28_gram324_checked : box12112_28_gram324.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram323_left = true :=
  Tree.checkToFrom_close_eq box12112_28_gram324_run (by decide +kernel)

private def box12112_28_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram323_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130))).map Grid.toRows)
private def box12112_28_gram325_run0 : Option (Grid 12) := box12112_28_gram325_run0Rows.map Grid.ofRows
private theorem box12112_28_gram325_run0_eq : (box12112_28_gram323_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130)) = box12112_28_gram325_run0 := by decide +kernel

private theorem box12112_28_gram325_run : box12112_28_gram323_right.bind (run row12112Orientation.signs 9 0xb1a5a19491839362b1328132513292712130) = box12112_28_gram325_run0 :=
  box12112_28_gram325_run0_eq

def box12112_28_gram325 : Tree 12 := .close 9 0xb1a5a19491839362b1328132513292712130
private theorem box12112_28_gram325_checked : box12112_28_gram325.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram323_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram325_run (by decide +kernel)

def box12112_28_gram323 : Tree 12 := .split 31 0xa8b5a285b873b563b372a8b5b873b563b263b372b263b3729183b2638163b3728673b263b37293627632713292717283b263728575217285728375635382 2 3 (47138781770448) box12112_28_gram324 box12112_28_gram325
private theorem box12112_28_gram323_checked : box12112_28_gram323.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram322_left = true :=
  Tree.checkToFrom_split_eq box12112_28_gram323_run box12112_28_gram323_left_eq box12112_28_gram323_right_eq box12112_28_gram324_checked box12112_28_gram325_checked

private def box12112_28_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12112_28_gram322_right.bind (run row12112Orientation.signs 29 0x51baa1b8a186a8b5b1a5b873b563a653a182b372b17265325132a3b65386a8b5a265b873b863b563b263b3726532b27676837283538286328132))).map Grid.toRows)
private def box12112_28_gram326_run0 : Option (Grid 12) := box12112_28_gram326_run0Rows.map Grid.ofRows
private theorem box12112_28_gram326_run0_eq : (box12112_28_gram322_right.bind (run row12112Orientation.signs 29 0x51baa1b8a186a8b5b1a5b873b563a653a182b372b17265325132a3b65386a8b5a265b873b863b563b263b3726532b27676837283538286328132)) = box12112_28_gram326_run0 := by decide +kernel

private theorem box12112_28_gram326_run : box12112_28_gram322_right.bind (run row12112Orientation.signs 29 0x51baa1b8a186a8b5b1a5b873b563a653a182b372b17265325132a3b65386a8b5a265b873b863b563b263b3726532b27676837283538286328132) = box12112_28_gram326_run0 :=
  box12112_28_gram326_run0_eq

def box12112_28_gram326 : Tree 12 := .close 29 0x51baa1b8a186a8b5b1a5b873b563a653a182b372b17265325132a3b65386a8b5a265b873b863b563b263b3726532b27676837283538286328132
private theorem box12112_28_gram326_checked : box12112_28_gram326.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram322_right = true :=
  Tree.checkToFrom_close_eq box12112_28_gram326_run (by decide +kernel)

def box12112_28_gram322 : Tree 12 := .split 6 0x768372638163865265326132 2 8 (-130234429369521) box12112_28_gram323 box12112_28_gram326
private theorem box12112_28_gram322_checked : box12112_28_gram322.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram316_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram322_run box12112_28_gram322_left_eq box12112_28_gram322_right_eq box12112_28_gram323_checked box12112_28_gram326_checked

def box12112_28_gram316 : Tree 12 := .split 5 0xb1628652613251322130 3 6 (9193845359897) box12112_28_gram317 box12112_28_gram322
private theorem box12112_28_gram316_checked : box12112_28_gram316.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram312_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram316_run box12112_28_gram316_left_eq box12112_28_gram316_right_eq box12112_28_gram317_checked box12112_28_gram322_checked

def box12112_28_gram312 : Tree 12 := .split 0 0x0 2 3 (41018641933202) box12112_28_gram313 box12112_28_gram316
theorem box12112_28_gram312_checked : box12112_28_gram312.checkToFrom row12112Orientation.signs (fun _ => false) box12112_28_gram278_right = true :=
  Tree.checkToFrom_split_eq box12112_28_gram312_run box12112_28_gram312_left_eq box12112_28_gram312_right_eq box12112_28_gram313_checked box12112_28_gram316_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
