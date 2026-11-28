module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box28.Bounds

/-! # Gram checks for row 30328 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_28_gram216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram215_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150))).map Grid.toRows)
private def box30328_28_gram216_run0 : Option (Grid 12) := box30328_28_gram216_run0Rows.map Grid.ofRows
private theorem box30328_28_gram216_run0_eq : (box30328_28_gram215_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150)) = box30328_28_gram216_run0 := by decide +kernel

private theorem box30328_28_gram216_run : box30328_28_gram215_left.bind (run row30328Orientation.signs 5 0xa0b5b0a5b052a0512150) = box30328_28_gram216_run0 :=
  box30328_28_gram216_run0_eq

private def box30328_28_gram216_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram216_run0 0 0 0 7 (51324154950001) false).map Grid.toRows)
private def box30328_28_gram216_left : Option (Grid 12) := box30328_28_gram216_leftRows.map Grid.ofRows
private theorem box30328_28_gram216_left_eq : splitChild? row30328Orientation.signs box30328_28_gram216_run0 0 0 0 7 (51324154950001) false = box30328_28_gram216_left := by decide +kernel

private def box30328_28_gram216_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram216_run0 0 0 0 7 (51324154950001) true).map Grid.toRows)
private def box30328_28_gram216_right : Option (Grid 12) := box30328_28_gram216_rightRows.map Grid.ofRows
private theorem box30328_28_gram216_right_eq : splitChild? row30328Orientation.signs box30328_28_gram216_run0 0 0 0 7 (51324154950001) true = box30328_28_gram216_right := by decide +kernel

private def box30328_28_gram217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram216_left.bind (run row30328Orientation.signs 23 0x20a772b5a0755072705275a072a0a27050a772b5a072b271a051a120721072b5b2a571a5a172a072ba7071207210))).map Grid.toRows)
private def box30328_28_gram217_run0 : Option (Grid 12) := box30328_28_gram217_run0Rows.map Grid.ofRows
private theorem box30328_28_gram217_run0_eq : (box30328_28_gram216_left.bind (run row30328Orientation.signs 23 0x20a772b5a0755072705275a072a0a27050a772b5a072b271a051a120721072b5b2a571a5a172a072ba7071207210)) = box30328_28_gram217_run0 := by decide +kernel

private theorem box30328_28_gram217_run : box30328_28_gram216_left.bind (run row30328Orientation.signs 23 0x20a772b5a0755072705275a072a0a27050a772b5a072b271a051a120721072b5b2a571a5a172a072ba7071207210) = box30328_28_gram217_run0 :=
  box30328_28_gram217_run0_eq

def box30328_28_gram217 : Tree 12 := .close 23 0x20a772b5a0755072705275a072a0a27050a772b5a072b271a051a120721072b5b2a571a5a172a072ba7071207210
private theorem box30328_28_gram217_checked : box30328_28_gram217.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram216_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram217_run (by decide +kernel)

private theorem box30328_28_gram218_run : box30328_28_gram216_right.bind (run row30328Orientation.signs 0 0x0) = box30328_28_gram216_right :=
  run_from_zero row30328Orientation.signs 0 box30328_28_gram216_right

private def box30328_28_gram218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram216_right 0 0 5 7 (-189036698875532) false).map Grid.toRows)
private def box30328_28_gram218_left : Option (Grid 12) := box30328_28_gram218_leftRows.map Grid.ofRows
private theorem box30328_28_gram218_left_eq : splitChild? row30328Orientation.signs box30328_28_gram216_right 0 0 5 7 (-189036698875532) false = box30328_28_gram218_left := by decide +kernel

private def box30328_28_gram218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram216_right 0 0 5 7 (-189036698875532) true).map Grid.toRows)
private def box30328_28_gram218_right : Option (Grid 12) := box30328_28_gram218_rightRows.map Grid.ofRows
private theorem box30328_28_gram218_right_eq : splitChild? row30328Orientation.signs box30328_28_gram216_right 0 0 5 7 (-189036698875532) true = box30328_28_gram218_right := by decide +kernel

private def box30328_28_gram219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram218_left.bind (run row30328Orientation.signs 18 0xa370a072b07172b571a5b27171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75))).map Grid.toRows)
private def box30328_28_gram219_run0 : Option (Grid 12) := box30328_28_gram219_run0Rows.map Grid.ofRows
private theorem box30328_28_gram219_run0_eq : (box30328_28_gram218_left.bind (run row30328Orientation.signs 18 0xa370a072b07172b571a5b27171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75)) = box30328_28_gram219_run0 := by decide +kernel

private theorem box30328_28_gram219_run : box30328_28_gram218_left.bind (run row30328Orientation.signs 18 0xa370a072b07172b571a5b27171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75) = box30328_28_gram219_run0 :=
  box30328_28_gram219_run0_eq

private def box30328_28_gram219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram219_run0 0 0 0 5 (130234429369519) false).map Grid.toRows)
private def box30328_28_gram219_left : Option (Grid 12) := box30328_28_gram219_leftRows.map Grid.ofRows
private theorem box30328_28_gram219_left_eq : splitChild? row30328Orientation.signs box30328_28_gram219_run0 0 0 0 5 (130234429369519) false = box30328_28_gram219_left := by decide +kernel

private def box30328_28_gram219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram219_run0 0 0 0 5 (130234429369519) true).map Grid.toRows)
private def box30328_28_gram219_right : Option (Grid 12) := box30328_28_gram219_rightRows.map Grid.ofRows
private theorem box30328_28_gram219_right_eq : splitChild? row30328Orientation.signs box30328_28_gram219_run0 0 0 0 5 (130234429369519) true = box30328_28_gram219_right := by decide +kernel

private def box30328_28_gram220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram219_left.bind (run row30328Orientation.signs 32 0x65b097a063b8865363b8865390a2637276b053b792a6b3a0321031b7a37260726052a6b076b065b0b3a0a120b410321031b7a672a372a0726072b071b3a0b2a032a0ba70a270b17071207210b0524251a0512150))).map Grid.toRows)
private def box30328_28_gram220_run0 : Option (Grid 12) := box30328_28_gram220_run0Rows.map Grid.ofRows
private theorem box30328_28_gram220_run0_eq : (box30328_28_gram219_left.bind (run row30328Orientation.signs 32 0x65b097a063b8865363b8865390a2637276b053b792a6b3a0321031b7a37260726052a6b076b065b0b3a0a120b410321031b7a672a372a0726072b071b3a0b2a032a0ba70a270b17071207210b0524251a0512150)) = box30328_28_gram220_run0 := by decide +kernel

private def box30328_28_gram220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram220_run0.bind (run row30328Orientation.signs 10 0x65b097a063b8865363b8865390a2637276b053b7))).map Grid.toRows)
private def box30328_28_gram220_run32 : Option (Grid 12) := box30328_28_gram220_run32Rows.map Grid.ofRows
private theorem box30328_28_gram220_run32_eq : (box30328_28_gram220_run0.bind (run row30328Orientation.signs 10 0x65b097a063b8865363b8865390a2637276b053b7)) = box30328_28_gram220_run32 := by decide +kernel

private theorem box30328_28_gram220_run : box30328_28_gram219_left.bind (run row30328Orientation.signs 42 0x65b097a063b8865363b8865390a2637276b053b792a6b3a0321031b7a37260726052a6b076b065b0b3a0a120b410321031b7a672a372a0726072b071b3a0b2a032a0ba70a270b17071207210b0524251a0512150) = box30328_28_gram220_run32 :=
  run_from_eq row30328Orientation.signs 32 10 0x65b097a063b8865363b8865390a2637276b053b792a6b3a0321031b7a37260726052a6b076b065b0b3a0a120b410321031b7a672a372a0726072b071b3a0b2a032a0ba70a270b17071207210b0524251a0512150 box30328_28_gram220_run0_eq (box30328_28_gram220_run32_eq)

private def box30328_28_gram220_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram220_run32 0 0 0 7 (62597051295646) false).map Grid.toRows)
private def box30328_28_gram220_left : Option (Grid 12) := box30328_28_gram220_leftRows.map Grid.ofRows
private theorem box30328_28_gram220_left_eq : splitChild? row30328Orientation.signs box30328_28_gram220_run32 0 0 0 7 (62597051295646) false = box30328_28_gram220_left := by decide +kernel

private def box30328_28_gram220_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram220_run32 0 0 0 7 (62597051295646) true).map Grid.toRows)
private def box30328_28_gram220_right : Option (Grid 12) := box30328_28_gram220_rightRows.map Grid.ofRows
private theorem box30328_28_gram220_right_eq : splitChild? row30328Orientation.signs box30328_28_gram220_run32 0 0 0 7 (62597051295646) true = box30328_28_gram220_right := by decide +kernel

private def box30328_28_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram220_left.bind (run row30328Orientation.signs 3 0x70a5a075a072))).map Grid.toRows)
private def box30328_28_gram221_run0 : Option (Grid 12) := box30328_28_gram221_run0Rows.map Grid.ofRows
private theorem box30328_28_gram221_run0_eq : (box30328_28_gram220_left.bind (run row30328Orientation.signs 3 0x70a5a075a072)) = box30328_28_gram221_run0 := by decide +kernel

private theorem box30328_28_gram221_run : box30328_28_gram220_left.bind (run row30328Orientation.signs 3 0x70a5a075a072) = box30328_28_gram221_run0 :=
  box30328_28_gram221_run0_eq

def box30328_28_gram221 : Tree 12 := .close 3 0x70a5a075a072
private theorem box30328_28_gram221_checked : box30328_28_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram220_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram221_run (by decide +kernel)

private def box30328_28_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram220_right.bind (run row30328Orientation.signs 32 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b642969184987286729172617287329761643187b0a6b076b065b097a0813064a961a963b882b69184865390a298726372917261726072805260528732a4328132427176b065b063b882b692a67483807386538253a37263726072605287324231403187b0a6b076b065b087308130321063b843b853b782b680b68653607276b0b37063703170))).map Grid.toRows)
private def box30328_28_gram222_run0 : Option (Grid 12) := box30328_28_gram222_run0Rows.map Grid.ofRows
private theorem box30328_28_gram222_run0_eq : (box30328_28_gram220_right.bind (run row30328Orientation.signs 32 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b642969184987286729172617287329761643187b0a6b076b065b097a0813064a961a963b882b69184865390a298726372917261726072805260528732a4328132427176b065b063b882b692a67483807386538253a37263726072605287324231403187b0a6b076b065b087308130321063b843b853b782b680b68653607276b0b37063703170)) = box30328_28_gram222_run0 := by decide +kernel

private def box30328_28_gram222_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram222_run0.bind (run row30328Orientation.signs 32 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b642969184987286729172617287329761643187b0a6b076b065b097a0813064a961a963b882b69184865390a298726372917261726072805260528732a4328132427176b065b0))).map Grid.toRows)
private def box30328_28_gram222_run32 : Option (Grid 12) := box30328_28_gram222_run32Rows.map Grid.ofRows
private theorem box30328_28_gram222_run32_eq : (box30328_28_gram222_run0.bind (run row30328Orientation.signs 32 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b642969184987286729172617287329761643187b0a6b076b065b097a0813064a961a963b882b69184865390a298726372917261726072805260528732a4328132427176b065b0)) = box30328_28_gram222_run32 := by decide +kernel

private def box30328_28_gram222_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram222_run32.bind (run row30328Orientation.signs 25 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b6429691849872))).map Grid.toRows)
private def box30328_28_gram222_run64 : Option (Grid 12) := box30328_28_gram222_run64Rows.map Grid.ofRows
private theorem box30328_28_gram222_run64_eq : (box30328_28_gram222_run32.bind (run row30328Orientation.signs 25 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b6429691849872)) = box30328_28_gram222_run64 := by decide +kernel

private theorem box30328_28_gram222_run : box30328_28_gram220_right.bind (run row30328Orientation.signs 89 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b642969184987286729172617287329761643187b0a6b076b065b097a0813064a961a963b882b69184865390a298726372917261726072805260528732a4328132427176b065b063b882b692a67483807386538253a37263726072605287324231403187b0a6b076b065b087308130321063b843b853b782b680b68653607276b0b37063703170) = box30328_28_gram222_run64 :=
  run_from_eq row30328Orientation.signs 32 57 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b642969184987286729172617287329761643187b0a6b076b065b097a0813064a961a963b882b69184865390a298726372917261726072805260528732a4328132427176b065b063b882b692a67483807386538253a37263726072605287324231403187b0a6b076b065b087308130321063b843b853b782b680b68653607276b0b37063703170 box30328_28_gram222_run0_eq (run_from_eq row30328Orientation.signs 32 25 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b642969184987286729172617287329761643187b0a6b076b065b097a0813064a961a963b882b69184865390a298726372917261726072805260528732a4328132427176b065b0 box30328_28_gram222_run32_eq (box30328_28_gram222_run64_eq))

def box30328_28_gram222 : Tree 12 := .close 89 0x7641746076a974a964a960a990a7a496a096748343829072607260528732a43290719761905161a995a782b642969184987286729172617287329761643187b0a6b076b065b097a0813064a961a963b882b69184865390a298726372917261726072805260528732a4328132427176b065b063b882b692a67483807386538253a37263726072605287324231403187b0a6b076b065b087308130321063b843b853b782b680b68653607276b0b37063703170
private theorem box30328_28_gram222_checked : box30328_28_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram220_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram222_run (by decide +kernel)

def box30328_28_gram220 : Tree 12 := .split 42 0x65b097a063b8865363b8865390a2637276b053b792a6b3a0321031b7a37260726052a6b076b065b0b3a0a120b410321031b7a672a372a0726072b071b3a0b2a032a0ba70a270b17071207210b0524251a0512150 0 7 (62597051295646) box30328_28_gram221 box30328_28_gram222
private theorem box30328_28_gram220_checked : box30328_28_gram220.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram219_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram220_run box30328_28_gram220_left_eq box30328_28_gram220_right_eq box30328_28_gram221_checked box30328_28_gram222_checked

private def box30328_28_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram219_right.bind (run row30328Orientation.signs 27 0x53b731b792a6b3a0b2a0a37263726052a6b065b032a0a8b5a672a372a0726072b07171b072a032a0ba70a270b170b0524251a0512150))).map Grid.toRows)
private def box30328_28_gram223_run0 : Option (Grid 12) := box30328_28_gram223_run0Rows.map Grid.ofRows
private theorem box30328_28_gram223_run0_eq : (box30328_28_gram219_right.bind (run row30328Orientation.signs 27 0x53b731b792a6b3a0b2a0a37263726052a6b065b032a0a8b5a672a372a0726072b07171b072a032a0ba70a270b170b0524251a0512150)) = box30328_28_gram223_run0 := by decide +kernel

private theorem box30328_28_gram223_run : box30328_28_gram219_right.bind (run row30328Orientation.signs 27 0x53b731b792a6b3a0b2a0a37263726052a6b065b032a0a8b5a672a372a0726072b07171b072a032a0ba70a270b170b0524251a0512150) = box30328_28_gram223_run0 :=
  box30328_28_gram223_run0_eq

private def box30328_28_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram223_run0 0 0 0 7 (62597051295646) false).map Grid.toRows)
private def box30328_28_gram223_left : Option (Grid 12) := box30328_28_gram223_leftRows.map Grid.ofRows
private theorem box30328_28_gram223_left_eq : splitChild? row30328Orientation.signs box30328_28_gram223_run0 0 0 0 7 (62597051295646) false = box30328_28_gram223_left := by decide +kernel

private def box30328_28_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram223_run0 0 0 0 7 (62597051295646) true).map Grid.toRows)
private def box30328_28_gram223_right : Option (Grid 12) := box30328_28_gram223_rightRows.map Grid.ofRows
private theorem box30328_28_gram223_right_eq : splitChild? row30328Orientation.signs box30328_28_gram223_run0 0 0 0 7 (62597051295646) true = box30328_28_gram223_right := by decide +kernel

private def box30328_28_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram223_left.bind (run row30328Orientation.signs 32 0x218581949184825398729172873287b097a072a0873081305310321080b782b680b692769076865397a290a260a265726372a0726072b271b071a6b076b071b072a0ba706370a270b17031707120))).map Grid.toRows)
private def box30328_28_gram224_run0 : Option (Grid 12) := box30328_28_gram224_run0Rows.map Grid.ofRows
private theorem box30328_28_gram224_run0_eq : (box30328_28_gram223_left.bind (run row30328Orientation.signs 32 0x218581949184825398729172873287b097a072a0873081305310321080b782b680b692769076865397a290a260a265726372a0726072b271b071a6b076b071b072a0ba706370a270b17031707120)) = box30328_28_gram224_run0 := by decide +kernel

private def box30328_28_gram224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram224_run0.bind (run row30328Orientation.signs 7 0x2185819491848253987291728732))).map Grid.toRows)
private def box30328_28_gram224_run32 : Option (Grid 12) := box30328_28_gram224_run32Rows.map Grid.ofRows
private theorem box30328_28_gram224_run32_eq : (box30328_28_gram224_run0.bind (run row30328Orientation.signs 7 0x2185819491848253987291728732)) = box30328_28_gram224_run32 := by decide +kernel

private theorem box30328_28_gram224_run : box30328_28_gram223_left.bind (run row30328Orientation.signs 39 0x218581949184825398729172873287b097a072a0873081305310321080b782b680b692769076865397a290a260a265726372a0726072b271b071a6b076b071b072a0ba706370a270b17031707120) = box30328_28_gram224_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x218581949184825398729172873287b097a072a0873081305310321080b782b680b692769076865397a290a260a265726372a0726072b271b071a6b076b071b072a0ba706370a270b17031707120 box30328_28_gram224_run0_eq (box30328_28_gram224_run32_eq)

def box30328_28_gram224 : Tree 12 := .close 39 0x218581949184825398729172873287b097a072a0873081305310321080b782b680b692769076865397a290a260a265726372a0726072b271b071a6b076b071b072a0ba706370a270b17031707120
private theorem box30328_28_gram224_checked : box30328_28_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram223_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram224_run (by decide +kernel)

private def box30328_28_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram223_right.bind (run row30328Orientation.signs 30 0x63b8865363b892a686538253a6b065b06370741063b882b6a8538653a372617260726052403176b065b063705310321043b853b7607276b0b3703170))).map Grid.toRows)
private def box30328_28_gram225_run0 : Option (Grid 12) := box30328_28_gram225_run0Rows.map Grid.ofRows
private theorem box30328_28_gram225_run0_eq : (box30328_28_gram223_right.bind (run row30328Orientation.signs 30 0x63b8865363b892a686538253a6b065b06370741063b882b6a8538653a372617260726052403176b065b063705310321043b853b7607276b0b3703170)) = box30328_28_gram225_run0 := by decide +kernel

private theorem box30328_28_gram225_run : box30328_28_gram223_right.bind (run row30328Orientation.signs 30 0x63b8865363b892a686538253a6b065b06370741063b882b6a8538653a372617260726052403176b065b063705310321043b853b7607276b0b3703170) = box30328_28_gram225_run0 :=
  box30328_28_gram225_run0_eq

private def box30328_28_gram225_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram225_run0 0 0 5 7 (-199090701332286) false).map Grid.toRows)
private def box30328_28_gram225_left : Option (Grid 12) := box30328_28_gram225_leftRows.map Grid.ofRows
private theorem box30328_28_gram225_left_eq : splitChild? row30328Orientation.signs box30328_28_gram225_run0 0 0 5 7 (-199090701332286) false = box30328_28_gram225_left := by decide +kernel

private def box30328_28_gram225_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_28_gram225_run0 0 0 5 7 (-199090701332286) true).map Grid.toRows)
private def box30328_28_gram225_right : Option (Grid 12) := box30328_28_gram225_rightRows.map Grid.ofRows
private theorem box30328_28_gram225_right_eq : splitChild? row30328Orientation.signs box30328_28_gram225_run0 0 0 5 7 (-199090701332286) true = box30328_28_gram225_right := by decide +kernel

private def box30328_28_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram225_left.bind (run row30328Orientation.signs 32 0x762176b072a0716061a991849872a6729172a072607260528732b07187b0a6b076b065b0a1b071b097a072a08130321082b692a68653825390a2a67265726372a07260728052b07171b072a0a270b170317063b853b782b672b571a5ba7586536572))).map Grid.toRows)
private def box30328_28_gram226_run0 : Option (Grid 12) := box30328_28_gram226_run0Rows.map Grid.ofRows
private theorem box30328_28_gram226_run0_eq : (box30328_28_gram225_left.bind (run row30328Orientation.signs 32 0x762176b072a0716061a991849872a6729172a072607260528732b07187b0a6b076b065b0a1b071b097a072a08130321082b692a68653825390a2a67265726372a07260728052b07171b072a0a270b170317063b853b782b672b571a5ba7586536572)) = box30328_28_gram226_run0 := by decide +kernel

private def box30328_28_gram226_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram226_run0.bind (run row30328Orientation.signs 17 0x762176b072a0716061a991849872a6729172a072607260528732b07187b0a6b076b0))).map Grid.toRows)
private def box30328_28_gram226_run32 : Option (Grid 12) := box30328_28_gram226_run32Rows.map Grid.ofRows
private theorem box30328_28_gram226_run32_eq : (box30328_28_gram226_run0.bind (run row30328Orientation.signs 17 0x762176b072a0716061a991849872a6729172a072607260528732b07187b0a6b076b0)) = box30328_28_gram226_run32 := by decide +kernel

private theorem box30328_28_gram226_run : box30328_28_gram225_left.bind (run row30328Orientation.signs 49 0x762176b072a0716061a991849872a6729172a072607260528732b07187b0a6b076b065b0a1b071b097a072a08130321082b692a68653825390a2a67265726372a07260728052b07171b072a0a270b170317063b853b782b672b571a5ba7586536572) = box30328_28_gram226_run32 :=
  run_from_eq row30328Orientation.signs 32 17 0x762176b072a0716061a991849872a6729172a072607260528732b07187b0a6b076b065b0a1b071b097a072a08130321082b692a68653825390a2a67265726372a07260728052b07171b072a0a270b170317063b853b782b672b571a5ba7586536572 box30328_28_gram226_run0_eq (box30328_28_gram226_run32_eq)

def box30328_28_gram226 : Tree 12 := .close 49 0x762176b072a0716061a991849872a6729172a072607260528732b07187b0a6b076b065b0a1b071b097a072a08130321082b692a68653825390a2a67265726372a07260728052b07171b072a0a270b170317063b853b782b672b571a5ba7586536572
private theorem box30328_28_gram226_checked : box30328_28_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram225_left = true :=
  Tree.checkToFrom_close_eq box30328_28_gram226_run (by decide +kernel)

private def box30328_28_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram225_right.bind (run row30328Orientation.signs 32 0x64b1b471b4617461643176b03170746064a97483a482637261726072a8328732a4324271643142314031a6b071b072a0a270b17031707120b0a782b672b571a5ba75))).map Grid.toRows)
private def box30328_28_gram227_run0 : Option (Grid 12) := box30328_28_gram227_run0Rows.map Grid.ofRows
private theorem box30328_28_gram227_run0_eq : (box30328_28_gram225_right.bind (run row30328Orientation.signs 32 0x64b1b471b4617461643176b03170746064a97483a482637261726072a8328732a4324271643142314031a6b071b072a0a270b17031707120b0a782b672b571a5ba75)) = box30328_28_gram227_run0 := by decide +kernel

private def box30328_28_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram227_run0.bind (run row30328Orientation.signs 1 0x64b1))).map Grid.toRows)
private def box30328_28_gram227_run32 : Option (Grid 12) := box30328_28_gram227_run32Rows.map Grid.ofRows
private theorem box30328_28_gram227_run32_eq : (box30328_28_gram227_run0.bind (run row30328Orientation.signs 1 0x64b1)) = box30328_28_gram227_run32 := by decide +kernel

private theorem box30328_28_gram227_run : box30328_28_gram225_right.bind (run row30328Orientation.signs 33 0x64b1b471b4617461643176b03170746064a97483a482637261726072a8328732a4324271643142314031a6b071b072a0a270b17031707120b0a782b672b571a5ba75) = box30328_28_gram227_run32 :=
  run_from_eq row30328Orientation.signs 32 1 0x64b1b471b4617461643176b03170746064a97483a482637261726072a8328732a4324271643142314031a6b071b072a0a270b17031707120b0a782b672b571a5ba75 box30328_28_gram227_run0_eq (box30328_28_gram227_run32_eq)

def box30328_28_gram227 : Tree 12 := .close 33 0x64b1b471b4617461643176b03170746064a97483a482637261726072a8328732a4324271643142314031a6b071b072a0a270b17031707120b0a782b672b571a5ba75
private theorem box30328_28_gram227_checked : box30328_28_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram225_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram227_run (by decide +kernel)

def box30328_28_gram225 : Tree 12 := .split 30 0x63b8865363b892a686538253a6b065b06370741063b882b6a8538653a372617260726052403176b065b063705310321043b853b7607276b0b3703170 5 7 (-199090701332286) box30328_28_gram226 box30328_28_gram227
private theorem box30328_28_gram225_checked : box30328_28_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram223_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram225_run box30328_28_gram225_left_eq box30328_28_gram225_right_eq box30328_28_gram226_checked box30328_28_gram227_checked

def box30328_28_gram223 : Tree 12 := .split 27 0x53b731b792a6b3a0b2a0a37263726052a6b065b032a0a8b5a672a372a0726072b07171b072a032a0ba70a270b170b0524251a0512150 0 7 (62597051295646) box30328_28_gram224 box30328_28_gram225
private theorem box30328_28_gram223_checked : box30328_28_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram219_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram223_run box30328_28_gram223_left_eq box30328_28_gram223_right_eq box30328_28_gram224_checked box30328_28_gram225_checked

def box30328_28_gram219 : Tree 12 := .split 18 0xa370a072b07172b571a5b27171b072a0a12071a5b0a5a072b052a05172b5a1b5b2a5ba75 0 5 (130234429369519) box30328_28_gram220 box30328_28_gram223
private theorem box30328_28_gram219_checked : box30328_28_gram219.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram218_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram219_run box30328_28_gram219_left_eq box30328_28_gram219_right_eq box30328_28_gram220_checked box30328_28_gram223_checked

private def box30328_28_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_28_gram218_right.bind (run row30328Orientation.signs 20 0x70b5b07550727052b07171b0721072b571a5a172b052b271b07171207210b0a772b5b2a571a5ba75))).map Grid.toRows)
private def box30328_28_gram228_run0 : Option (Grid 12) := box30328_28_gram228_run0Rows.map Grid.ofRows
private theorem box30328_28_gram228_run0_eq : (box30328_28_gram218_right.bind (run row30328Orientation.signs 20 0x70b5b07550727052b07171b0721072b571a5a172b052b271b07171207210b0a772b5b2a571a5ba75)) = box30328_28_gram228_run0 := by decide +kernel

private theorem box30328_28_gram228_run : box30328_28_gram218_right.bind (run row30328Orientation.signs 20 0x70b5b07550727052b07171b0721072b571a5a172b052b271b07171207210b0a772b5b2a571a5ba75) = box30328_28_gram228_run0 :=
  box30328_28_gram228_run0_eq

def box30328_28_gram228 : Tree 12 := .close 20 0x70b5b07550727052b07171b0721072b571a5a172b052b271b07171207210b0a772b5b2a571a5ba75
private theorem box30328_28_gram228_checked : box30328_28_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram218_right = true :=
  Tree.checkToFrom_close_eq box30328_28_gram228_run (by decide +kernel)

def box30328_28_gram218 : Tree 12 := .split 0 0x0 5 7 (-189036698875532) box30328_28_gram219 box30328_28_gram228
private theorem box30328_28_gram218_checked : box30328_28_gram218.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram216_right = true :=
  Tree.checkToFrom_split_eq box30328_28_gram218_run box30328_28_gram218_left_eq box30328_28_gram218_right_eq box30328_28_gram219_checked box30328_28_gram228_checked

def box30328_28_gram216 : Tree 12 := .split 5 0xa0b5b0a5b052a0512150 0 7 (51324154950001) box30328_28_gram217 box30328_28_gram218
theorem box30328_28_gram216_checked : box30328_28_gram216.checkToFrom row30328Orientation.signs (fun _ => false) box30328_28_gram215_left = true :=
  Tree.checkToFrom_split_eq box30328_28_gram216_run box30328_28_gram216_left_eq box30328_28_gram216_right_eq box30328_28_gram217_checked box30328_28_gram218_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
