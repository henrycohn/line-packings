module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box21.Bounds

/-! # Gram checks for row 27686 on coherence interval 21

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_21_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1428_left.bind (run row27686Orientation.signs 2 0x76a2a471))).map Grid.toRows)
private def box27686_21_gram1429_run0 : Option (Grid 12) := box27686_21_gram1429_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1429_run0_eq : (box27686_21_gram1428_left.bind (run row27686Orientation.signs 2 0x76a2a471)) = box27686_21_gram1429_run0 := by decide +kernel

private theorem box27686_21_gram1429_run : box27686_21_gram1428_left.bind (run row27686Orientation.signs 2 0x76a2a471) = box27686_21_gram1429_run0 :=
  box27686_21_gram1429_run0_eq

private def box27686_21_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1429_run0 0 0 3 7 (29869923550216) false).map Grid.toRows)
private def box27686_21_gram1429_left : Option (Grid 12) := box27686_21_gram1429_leftRows.map Grid.ofRows
private theorem box27686_21_gram1429_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1429_run0 0 0 3 7 (29869923550216) false = box27686_21_gram1429_left := by decide +kernel

private def box27686_21_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1429_run0 0 0 3 7 (29869923550216) true).map Grid.toRows)
private def box27686_21_gram1429_right : Option (Grid 12) := box27686_21_gram1429_rightRows.map Grid.ofRows
private theorem box27686_21_gram1429_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1429_run0 0 0 3 7 (29869923550216) true = box27686_21_gram1429_right := by decide +kernel

private def box27686_21_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1429_left.bind (run row27686Orientation.signs 22 0x321061a5217371327032a371a62121303210a273217371322130321021303210217321303210213032102173))).map Grid.toRows)
private def box27686_21_gram1430_run0 : Option (Grid 12) := box27686_21_gram1430_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1430_run0_eq : (box27686_21_gram1429_left.bind (run row27686Orientation.signs 22 0x321061a5217371327032a371a62121303210a273217371322130321021303210217321303210213032102173)) = box27686_21_gram1430_run0 := by decide +kernel

private theorem box27686_21_gram1430_run : box27686_21_gram1429_left.bind (run row27686Orientation.signs 22 0x321061a5217371327032a371a62121303210a273217371322130321021303210217321303210213032102173) = box27686_21_gram1430_run0 :=
  box27686_21_gram1430_run0_eq

private def box27686_21_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1430_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1430_left : Option (Grid 12) := box27686_21_gram1430_leftRows.map Grid.ofRows
private theorem box27686_21_gram1430_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1430_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1430_left := by decide +kernel

private def box27686_21_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1430_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1430_right : Option (Grid 12) := box27686_21_gram1430_rightRows.map Grid.ofRows
private theorem box27686_21_gram1430_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1430_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1430_right := by decide +kernel

private def box27686_21_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1430_left.bind (run row27686Orientation.signs 16 0x4031914043a761a54031a621a32143a761a5a273a321a27387a1a471a621a321))).map Grid.toRows)
private def box27686_21_gram1431_run0 : Option (Grid 12) := box27686_21_gram1431_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1431_run0_eq : (box27686_21_gram1430_left.bind (run row27686Orientation.signs 16 0x4031914043a761a54031a621a32143a761a5a273a321a27387a1a471a621a321)) = box27686_21_gram1431_run0 := by decide +kernel

private theorem box27686_21_gram1431_run : box27686_21_gram1430_left.bind (run row27686Orientation.signs 16 0x4031914043a761a54031a621a32143a761a5a273a321a27387a1a471a621a321) = box27686_21_gram1431_run0 :=
  box27686_21_gram1431_run0_eq

private def box27686_21_gram1431_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1431_run0 0 0 1 7 (-37967220398095) false).map Grid.toRows)
private def box27686_21_gram1431_left : Option (Grid 12) := box27686_21_gram1431_leftRows.map Grid.ofRows
private theorem box27686_21_gram1431_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1431_run0 0 0 1 7 (-37967220398095) false = box27686_21_gram1431_left := by decide +kernel

private def box27686_21_gram1431_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1431_run0 0 0 1 7 (-37967220398095) true).map Grid.toRows)
private def box27686_21_gram1431_right : Option (Grid 12) := box27686_21_gram1431_rightRows.map Grid.ofRows
private theorem box27686_21_gram1431_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1431_run0 0 0 1 7 (-37967220398095) true = box27686_21_gram1431_right := by decide +kernel

private def box27686_21_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1431_left.bind (run row27686Orientation.signs 32 0x2186817686a5617587a376a385a375a382a381a3a6738573a2736173a653a3827632813263715371826186b963b996b8b39898b661a575a3827381739671867153719731a621984084a787a380a3a273a0738073914375a1a471a371437170317621))).map Grid.toRows)
private def box27686_21_gram1432_run0 : Option (Grid 12) := box27686_21_gram1432_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1432_run0_eq : (box27686_21_gram1431_left.bind (run row27686Orientation.signs 32 0x2186817686a5617587a376a385a375a382a381a3a6738573a2736173a653a3827632813263715371826186b963b996b8b39898b661a575a3827381739671867153719731a621984084a787a380a3a273a0738073914375a1a471a371437170317621)) = box27686_21_gram1432_run0 := by decide +kernel

private def box27686_21_gram1432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1432_run0.bind (run row27686Orientation.signs 17 0x2186817686a5617587a376a385a375a382a381a3a6738573a2736173a653a3827632))).map Grid.toRows)
private def box27686_21_gram1432_run32 : Option (Grid 12) := box27686_21_gram1432_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1432_run32_eq : (box27686_21_gram1432_run0.bind (run row27686Orientation.signs 17 0x2186817686a5617587a376a385a375a382a381a3a6738573a2736173a653a3827632)) = box27686_21_gram1432_run32 := by decide +kernel

private theorem box27686_21_gram1432_run : box27686_21_gram1431_left.bind (run row27686Orientation.signs 49 0x2186817686a5617587a376a385a375a382a381a3a6738573a2736173a653a3827632813263715371826186b963b996b8b39898b661a575a3827381739671867153719731a621984084a787a380a3a273a0738073914375a1a471a371437170317621) = box27686_21_gram1432_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x2186817686a5617587a376a385a375a382a381a3a6738573a2736173a653a3827632813263715371826186b963b996b8b39898b661a575a3827381739671867153719731a621984084a787a380a3a273a0738073914375a1a471a371437170317621 box27686_21_gram1432_run0_eq (box27686_21_gram1432_run32_eq)

def box27686_21_gram1432 : Tree 12 := .close 49 0x2186817686a5617587a376a385a375a382a381a3a6738573a2736173a653a3827632813263715371826186b963b996b8b39898b661a575a3827381739671867153719731a621984084a787a380a3a273a0738073914375a1a471a371437170317621
private theorem box27686_21_gram1432_checked : box27686_21_gram1432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1431_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1432_run (by decide +kernel)

private def box27686_21_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1431_right.bind (run row27686Orientation.signs 30 0x63b8b3a6ba8686a585a385738571a3715371a621a32163212130321061a5617587a375a3a27321737132a3715371a6217621a3217321213032102173))).map Grid.toRows)
private def box27686_21_gram1433_run0 : Option (Grid 12) := box27686_21_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1433_run0_eq : (box27686_21_gram1431_right.bind (run row27686Orientation.signs 30 0x63b8b3a6ba8686a585a385738571a3715371a621a32163212130321061a5617587a375a3a27321737132a3715371a6217621a3217321213032102173)) = box27686_21_gram1433_run0 := by decide +kernel

private theorem box27686_21_gram1433_run : box27686_21_gram1431_right.bind (run row27686Orientation.signs 30 0x63b8b3a6ba8686a585a385738571a3715371a621a32163212130321061a5617587a375a3a27321737132a3715371a6217621a3217321213032102173) = box27686_21_gram1433_run0 :=
  box27686_21_gram1433_run0_eq

def box27686_21_gram1433 : Tree 12 := .close 30 0x63b8b3a6ba8686a585a385738571a3715371a621a32163212130321061a5617587a375a3a27321737132a3715371a6217621a3217321213032102173
private theorem box27686_21_gram1433_checked : box27686_21_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1431_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1433_run (by decide +kernel)

def box27686_21_gram1431 : Tree 12 := .split 16 0x4031914043a761a54031a621a32143a761a5a273a321a27387a1a471a621a321 1 7 (-37967220398095) box27686_21_gram1432 box27686_21_gram1433
private theorem box27686_21_gram1431_checked : box27686_21_gram1431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1430_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1431_run box27686_21_gram1431_left_eq box27686_21_gram1431_right_eq box27686_21_gram1432_checked box27686_21_gram1433_checked

private def box27686_21_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1430_right.bind (run row27686Orientation.signs 16 0xb1626021914061a54031a621a02143a761a5a273a07387a182a1a471a371a621))).map Grid.toRows)
private def box27686_21_gram1434_run0 : Option (Grid 12) := box27686_21_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1434_run0_eq : (box27686_21_gram1430_right.bind (run row27686Orientation.signs 16 0xb1626021914061a54031a621a02143a761a5a273a07387a182a1a471a371a621)) = box27686_21_gram1434_run0 := by decide +kernel

private theorem box27686_21_gram1434_run : box27686_21_gram1430_right.bind (run row27686Orientation.signs 16 0xb1626021914061a54031a621a02143a761a5a273a07387a182a1a471a371a621) = box27686_21_gram1434_run0 :=
  box27686_21_gram1434_run0_eq

private def box27686_21_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1434_run0 0 0 1 7 (-37967220398095) false).map Grid.toRows)
private def box27686_21_gram1434_left : Option (Grid 12) := box27686_21_gram1434_leftRows.map Grid.ofRows
private theorem box27686_21_gram1434_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1434_run0 0 0 1 7 (-37967220398095) false = box27686_21_gram1434_left := by decide +kernel

private def box27686_21_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1434_run0 0 0 1 7 (-37967220398095) true).map Grid.toRows)
private def box27686_21_gram1434_right : Option (Grid 12) := box27686_21_gram1434_rightRows.map Grid.ofRows
private theorem box27686_21_gram1434_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1434_run0 0 0 1 7 (-37967220398095) true = box27686_21_gram1434_right := by decide +kernel

private def box27686_21_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1434_left.bind (run row27686Orientation.signs 32 0x21a5a2735263a382826186b963b9b39898b6964086b998b690a39853954396716471547197318621762160216490a9409640914061a56475957475a390a3857382735471537197314031a621a021a940a97487a3a273a0739143607275a164a1a4716471a37143717621))).map Grid.toRows)
private def box27686_21_gram1435_run0 : Option (Grid 12) := box27686_21_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1435_run0_eq : (box27686_21_gram1434_left.bind (run row27686Orientation.signs 32 0x21a5a2735263a382826186b963b9b39898b6964086b998b690a39853954396716471547197318621762160216490a9409640914061a56475957475a390a3857382735471537197314031a621a021a940a97487a3a273a0739143607275a164a1a4716471a37143717621)) = box27686_21_gram1435_run0 := by decide +kernel

private def box27686_21_gram1435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1435_run0.bind (run row27686Orientation.signs 21 0x21a5a2735263a382826186b963b9b39898b6964086b998b690a398539543967164715471973186217621))).map Grid.toRows)
private def box27686_21_gram1435_run32 : Option (Grid 12) := box27686_21_gram1435_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1435_run32_eq : (box27686_21_gram1435_run0.bind (run row27686Orientation.signs 21 0x21a5a2735263a382826186b963b9b39898b6964086b998b690a398539543967164715471973186217621)) = box27686_21_gram1435_run32 := by decide +kernel

private theorem box27686_21_gram1435_run : box27686_21_gram1434_left.bind (run row27686Orientation.signs 53 0x21a5a2735263a382826186b963b9b39898b6964086b998b690a39853954396716471547197318621762160216490a9409640914061a56475957475a390a3857382735471537197314031a621a021a940a97487a3a273a0739143607275a164a1a4716471a37143717621) = box27686_21_gram1435_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x21a5a2735263a382826186b963b9b39898b6964086b998b690a39853954396716471547197318621762160216490a9409640914061a56475957475a390a3857382735471537197314031a621a021a940a97487a3a273a0739143607275a164a1a4716471a37143717621 box27686_21_gram1435_run0_eq (box27686_21_gram1435_run32_eq)

def box27686_21_gram1435 : Tree 12 := .close 53 0x21a5a2735263a382826186b963b9b39898b6964086b998b690a39853954396716471547197318621762160216490a9409640914061a56475957475a390a3857382735471537197314031a621a021a940a97487a3a273a0739143607275a164a1a4716471a37143717621
private theorem box27686_21_gram1435_checked : box27686_21_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1434_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1435_run (by decide +kernel)

private def box27686_21_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1434_right.bind (run row27686Orientation.signs 24 0x63b8b376b375637575a38671b571a371537176217321632121303210b1766175b79487a3b783217387a175a197317621))).map Grid.toRows)
private def box27686_21_gram1436_run0 : Option (Grid 12) := box27686_21_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1436_run0_eq : (box27686_21_gram1434_right.bind (run row27686Orientation.signs 24 0x63b8b376b375637575a38671b571a371537176217321632121303210b1766175b79487a3b783217387a175a197317621)) = box27686_21_gram1436_run0 := by decide +kernel

private theorem box27686_21_gram1436_run : box27686_21_gram1434_right.bind (run row27686Orientation.signs 24 0x63b8b376b375637575a38671b571a371537176217321632121303210b1766175b79487a3b783217387a175a197317621) = box27686_21_gram1436_run0 :=
  box27686_21_gram1436_run0_eq

def box27686_21_gram1436 : Tree 12 := .close 24 0x63b8b376b375637575a38671b571a371537176217321632121303210b1766175b79487a3b783217387a175a197317621
private theorem box27686_21_gram1436_checked : box27686_21_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1434_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1436_run (by decide +kernel)

def box27686_21_gram1434 : Tree 12 := .split 16 0xb1626021914061a54031a621a02143a761a5a273a07387a182a1a471a371a621 1 7 (-37967220398095) box27686_21_gram1435 box27686_21_gram1436
private theorem box27686_21_gram1434_checked : box27686_21_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1430_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1434_run box27686_21_gram1434_left_eq box27686_21_gram1434_right_eq box27686_21_gram1435_checked box27686_21_gram1436_checked

def box27686_21_gram1430 : Tree 12 := .split 22 0x321061a5217371327032a371a62121303210a273217371322130321021303210217321303210213032102173 1 10 (127608652450449) box27686_21_gram1431 box27686_21_gram1434
private theorem box27686_21_gram1430_checked : box27686_21_gram1430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1429_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1430_run box27686_21_gram1430_left_eq box27686_21_gram1430_right_eq box27686_21_gram1431_checked box27686_21_gram1434_checked

private def box27686_21_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1429_right.bind (run row27686Orientation.signs 19 0x61a5a62161a5a6212130321061a5a273a62121303210a273217332102130321043a72173a371))).map Grid.toRows)
private def box27686_21_gram1437_run0 : Option (Grid 12) := box27686_21_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1437_run0_eq : (box27686_21_gram1429_right.bind (run row27686Orientation.signs 19 0x61a5a62161a5a6212130321061a5a273a62121303210a273217332102130321043a72173a371)) = box27686_21_gram1437_run0 := by decide +kernel

private theorem box27686_21_gram1437_run : box27686_21_gram1429_right.bind (run row27686Orientation.signs 19 0x61a5a62161a5a6212130321061a5a273a62121303210a273217332102130321043a72173a371) = box27686_21_gram1437_run0 :=
  box27686_21_gram1437_run0_eq

private def box27686_21_gram1437_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1437_run0 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1437_left : Option (Grid 12) := box27686_21_gram1437_leftRows.map Grid.ofRows
private theorem box27686_21_gram1437_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1437_run0 0 0 1 7 (-36381919437511) false = box27686_21_gram1437_left := by decide +kernel

private def box27686_21_gram1437_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1437_run0 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1437_right : Option (Grid 12) := box27686_21_gram1437_rightRows.map Grid.ofRows
private theorem box27686_21_gram1437_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1437_run0 0 0 1 7 (-36381919437511) true = box27686_21_gram1437_right := by decide +kernel

private def box27686_21_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1437_left.bind (run row27686Orientation.signs 3 0x437170317621))).map Grid.toRows)
private def box27686_21_gram1438_run0 : Option (Grid 12) := box27686_21_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1438_run0_eq : (box27686_21_gram1437_left.bind (run row27686Orientation.signs 3 0x437170317621)) = box27686_21_gram1438_run0 := by decide +kernel

private theorem box27686_21_gram1438_run : box27686_21_gram1437_left.bind (run row27686Orientation.signs 3 0x437170317621) = box27686_21_gram1438_run0 :=
  box27686_21_gram1438_run0_eq

private def box27686_21_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1438_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1438_left : Option (Grid 12) := box27686_21_gram1438_leftRows.map Grid.ofRows
private theorem box27686_21_gram1438_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1438_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1438_left := by decide +kernel

private def box27686_21_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1438_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1438_right : Option (Grid 12) := box27686_21_gram1438_rightRows.map Grid.ofRows
private theorem box27686_21_gram1438_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1438_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1438_right := by decide +kernel

private def box27686_21_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1438_left.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a381a38573a273a3827632826186b963b996b8b39898b6817387a196716371973186219840914061a582a3827381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371))).map Grid.toRows)
private def box27686_21_gram1439_run0 : Option (Grid 12) := box27686_21_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1439_run0_eq : (box27686_21_gram1438_left.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a381a38573a273a3827632826186b963b996b8b39898b6817387a196716371973186219840914061a582a3827381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371)) = box27686_21_gram1439_run0 := by decide +kernel

private def box27686_21_gram1439_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1439_run0.bind (run row27686Orientation.signs 15 0x218661a5a6858675617587a385a375a382a381a38573a273a38276328261))).map Grid.toRows)
private def box27686_21_gram1439_run32 : Option (Grid 12) := box27686_21_gram1439_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1439_run32_eq : (box27686_21_gram1439_run0.bind (run row27686Orientation.signs 15 0x218661a5a6858675617587a385a375a382a381a38573a273a38276328261)) = box27686_21_gram1439_run32 := by decide +kernel

private theorem box27686_21_gram1439_run : box27686_21_gram1438_left.bind (run row27686Orientation.signs 47 0x218661a5a6858675617587a385a375a382a381a38573a273a3827632826186b963b996b8b39898b6817387a196716371973186219840914061a582a3827381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371) = box27686_21_gram1439_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x218661a5a6858675617587a385a375a382a381a38573a273a3827632826186b963b996b8b39898b6817387a196716371973186219840914061a582a3827381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371 box27686_21_gram1439_run0_eq (box27686_21_gram1439_run32_eq)

def box27686_21_gram1439 : Tree 12 := .close 47 0x218661a5a6858675617587a385a375a382a381a38573a273a3827632826186b963b996b8b39898b6817387a196716371973186219840914061a582a3827381738073914353714031a62184a743a7617587a3a27387a175a182a1a471a371
private theorem box27686_21_gram1439_checked : box27686_21_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1438_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1439_run (by decide +kernel)

private def box27686_21_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1438_right.bind (run row27686Orientation.signs 4 0x5471537175a1a471))).map Grid.toRows)
private def box27686_21_gram1440_run0 : Option (Grid 12) := box27686_21_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1440_run0_eq : (box27686_21_gram1438_right.bind (run row27686Orientation.signs 4 0x5471537175a1a471)) = box27686_21_gram1440_run0 := by decide +kernel

private theorem box27686_21_gram1440_run : box27686_21_gram1438_right.bind (run row27686Orientation.signs 4 0x5471537175a1a471) = box27686_21_gram1440_run0 :=
  box27686_21_gram1440_run0_eq

private def box27686_21_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1440_run0 0 0 3 7 (35802648702368) false).map Grid.toRows)
private def box27686_21_gram1440_left : Option (Grid 12) := box27686_21_gram1440_leftRows.map Grid.ofRows
private theorem box27686_21_gram1440_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1440_run0 0 0 3 7 (35802648702368) false = box27686_21_gram1440_left := by decide +kernel

private def box27686_21_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1440_run0 0 0 3 7 (35802648702368) true).map Grid.toRows)
private def box27686_21_gram1440_right : Option (Grid 12) := box27686_21_gram1440_rightRows.map Grid.ofRows
private theorem box27686_21_gram1440_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1440_run0 0 0 3 7 (35802648702368) true = box27686_21_gram1440_right := by decide +kernel

private def box27686_21_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1440_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b29661a5b1629671a621862176212130321086b998b6b29661a5b79492a3b783a2738273817321739853954387a182a19671547163719731a62186217621a940954091402130321061a5b1938573a27382732173a073507391439043703282a1537150314031a6212130321043a76175a974957487a375a3a2732173a37153714371))).map Grid.toRows)
private def box27686_21_gram1441_run0 : Option (Grid 12) := box27686_21_gram1441_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1441_run0_eq : (box27686_21_gram1440_left.bind (run row27686Orientation.signs 32 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b29661a5b1629671a621862176212130321086b998b6b29661a5b79492a3b783a2738273817321739853954387a182a19671547163719731a62186217621a940954091402130321061a5b1938573a27382732173a073507391439043703282a1537150314031a6212130321043a76175a974957487a375a3a2732173a37153714371)) = box27686_21_gram1441_run0 := by decide +kernel

private def box27686_21_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1441_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b29661a5b1629671a621862176212130321086b998b6b29661a5b79492a3b783a2738273817321739853954387a182a19671547163719731a62186217621a9409540))).map Grid.toRows)
private def box27686_21_gram1441_run32 : Option (Grid 12) := box27686_21_gram1441_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1441_run32_eq : (box27686_21_gram1441_run0.bind (run row27686Orientation.signs 32 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b29661a5b1629671a621862176212130321086b998b6b29661a5b79492a3b783a2738273817321739853954387a182a19671547163719731a62186217621a9409540)) = box27686_21_gram1441_run32 := by decide +kernel

private def box27686_21_gram1441_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1441_run32.bind (run row27686Orientation.signs 14 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b296))).map Grid.toRows)
private def box27686_21_gram1441_run64 : Option (Grid 12) := box27686_21_gram1441_run64Rows.map Grid.ofRows
private theorem box27686_21_gram1441_run64_eq : (box27686_21_gram1441_run32.bind (run row27686Orientation.signs 14 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b296)) = box27686_21_gram1441_run64 := by decide +kernel

private theorem box27686_21_gram1441_run : box27686_21_gram1440_left.bind (run row27686Orientation.signs 78 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b29661a5b1629671a621862176212130321086b998b6b29661a5b79492a3b783a2738273817321739853954387a182a19671547163719731a62186217621a940954091402130321061a5b1938573a27382732173a073507391439043703282a1537150314031a6212130321043a76175a974957487a375a3a2732173a37153714371) = box27686_21_gram1441_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b29661a5b1629671a621862176212130321086b998b6b29661a5b79492a3b783a2738273817321739853954387a182a19671547163719731a62186217621a940954091402130321061a5b1938573a27382732173a073507391439043703282a1537150314031a6212130321043a76175a974957487a375a3a2732173a37153714371 box27686_21_gram1441_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b29661a5b1629671a621862176212130321086b998b6b29661a5b79492a3b783a2738273817321739853954387a182a19671547163719731a62186217621a9409540 box27686_21_gram1441_run32_eq (box27686_21_gram1441_run64_eq))

def box27686_21_gram1441 : Tree 12 := .close 78 0x81b6b17661a5617575a3b193a653b1627632b78163b9b39898b6b29661a5b1629671a621862176212130321086b998b6b29661a5b79492a3b783a2738273817321739853954387a182a19671547163719731a62186217621a940954091402130321061a5b1938573a27382732173a073507391439043703282a1537150314031a6212130321043a76175a974957487a375a3a2732173a37153714371
private theorem box27686_21_gram1441_checked : box27686_21_gram1441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1440_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1441_run (by decide +kernel)

private def box27686_21_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1440_right.bind (run row27686Orientation.signs 23 0xb16261a5a621862161a58573a2738273817387a182a1a621914021303210a27321739143403143a7957487a3a371))).map Grid.toRows)
private def box27686_21_gram1442_run0 : Option (Grid 12) := box27686_21_gram1442_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1442_run0_eq : (box27686_21_gram1440_right.bind (run row27686Orientation.signs 23 0xb16261a5a621862161a58573a2738273817387a182a1a621914021303210a27321739143403143a7957487a3a371)) = box27686_21_gram1442_run0 := by decide +kernel

private theorem box27686_21_gram1442_run : box27686_21_gram1440_right.bind (run row27686Orientation.signs 23 0xb16261a5a621862161a58573a2738273817387a182a1a621914021303210a27321739143403143a7957487a3a371) = box27686_21_gram1442_run0 :=
  box27686_21_gram1442_run0_eq

private def box27686_21_gram1442_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1442_run0 0 0 1 7 (-42097578060087) false).map Grid.toRows)
private def box27686_21_gram1442_left : Option (Grid 12) := box27686_21_gram1442_leftRows.map Grid.ofRows
private theorem box27686_21_gram1442_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1442_run0 0 0 1 7 (-42097578060087) false = box27686_21_gram1442_left := by decide +kernel

private def box27686_21_gram1442_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1442_run0 0 0 1 7 (-42097578060087) true).map Grid.toRows)
private def box27686_21_gram1442_right : Option (Grid 12) := box27686_21_gram1442_rightRows.map Grid.ofRows
private theorem box27686_21_gram1442_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1442_run0 0 0 1 7 (-42097578060087) true = box27686_21_gram1442_right := by decide +kernel

private def box27686_21_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1442_left.bind (run row27686Orientation.signs 32 0x81b6b17686a561a5b785a685617587a385a375a3b193b792a382b1628532826185419731a621762192a08490a9409840321086b9b39884a798b66175b79482a380a3a27381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621))).map Grid.toRows)
private def box27686_21_gram1443_run0 : Option (Grid 12) := box27686_21_gram1443_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1443_run0_eq : (box27686_21_gram1442_left.bind (run row27686Orientation.signs 32 0x81b6b17686a561a5b785a685617587a385a375a3b193b792a382b1628532826185419731a621762192a08490a9409840321086b9b39884a798b66175b79482a380a3a27381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621)) = box27686_21_gram1443_run0 := by decide +kernel

private def box27686_21_gram1443_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1443_run0.bind (run row27686Orientation.signs 21 0x81b6b17686a561a5b785a685617587a385a375a3b193b792a382b1628532826185419731a621762192a0))).map Grid.toRows)
private def box27686_21_gram1443_run32 : Option (Grid 12) := box27686_21_gram1443_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1443_run32_eq : (box27686_21_gram1443_run0.bind (run row27686Orientation.signs 21 0x81b6b17686a561a5b785a685617587a385a375a3b193b792a382b1628532826185419731a621762192a0)) = box27686_21_gram1443_run32 := by decide +kernel

private theorem box27686_21_gram1443_run : box27686_21_gram1442_left.bind (run row27686Orientation.signs 53 0x81b6b17686a561a5b785a685617587a385a375a3b193b792a382b1628532826185419731a621762192a08490a9409840321086b9b39884a798b66175b79482a380a3a27381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621) = box27686_21_gram1443_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x81b6b17686a561a5b785a685617587a385a375a3b193b792a382b1628532826185419731a621762192a08490a9409840321086b9b39884a798b66175b79482a380a3a27381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621 box27686_21_gram1443_run0_eq (box27686_21_gram1443_run32_eq)

def box27686_21_gram1443 : Tree 12 := .close 53 0x81b6b17686a561a5b785a685617587a385a375a3b193b792a382b1628532826185419731a621762192a08490a9409840321086b9b39884a798b66175b79482a380a3a27381732173a0738073985395439143904375a196719571a4715471a37153714371973170317621
private theorem box27686_21_gram1443_checked : box27686_21_gram1443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1442_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1443_run (by decide +kernel)

private def box27686_21_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1442_right.bind (run row27686Orientation.signs 32 0xb198819798b6b1766175b1938173b162b781987196718671973176212130321086b9b39898b66175b79487a3b1938173217398539543914387a175a1967195715471a3715371437197317621))).map Grid.toRows)
private def box27686_21_gram1444_run0 : Option (Grid 12) := box27686_21_gram1444_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1444_run0_eq : (box27686_21_gram1442_right.bind (run row27686Orientation.signs 32 0xb198819798b6b1766175b1938173b162b781987196718671973176212130321086b9b39898b66175b79487a3b1938173217398539543914387a175a1967195715471a3715371437197317621)) = box27686_21_gram1444_run0 := by decide +kernel

private def box27686_21_gram1444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1444_run0.bind (run row27686Orientation.signs 6 0xb198819798b6b1766175b193))).map Grid.toRows)
private def box27686_21_gram1444_run32 : Option (Grid 12) := box27686_21_gram1444_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1444_run32_eq : (box27686_21_gram1444_run0.bind (run row27686Orientation.signs 6 0xb198819798b6b1766175b193)) = box27686_21_gram1444_run32 := by decide +kernel

private theorem box27686_21_gram1444_run : box27686_21_gram1442_right.bind (run row27686Orientation.signs 38 0xb198819798b6b1766175b1938173b162b781987196718671973176212130321086b9b39898b66175b79487a3b1938173217398539543914387a175a1967195715471a3715371437197317621) = box27686_21_gram1444_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0xb198819798b6b1766175b1938173b162b781987196718671973176212130321086b9b39898b66175b79487a3b1938173217398539543914387a175a1967195715471a3715371437197317621 box27686_21_gram1444_run0_eq (box27686_21_gram1444_run32_eq)

def box27686_21_gram1444 : Tree 12 := .close 38 0xb198819798b6b1766175b1938173b162b781987196718671973176212130321086b9b39898b66175b79487a3b1938173217398539543914387a175a1967195715471a3715371437197317621
private theorem box27686_21_gram1444_checked : box27686_21_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1442_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1444_run (by decide +kernel)

def box27686_21_gram1442 : Tree 12 := .split 23 0xb16261a5a621862161a58573a2738273817387a182a1a621914021303210a27321739143403143a7957487a3a371 1 7 (-42097578060087) box27686_21_gram1443 box27686_21_gram1444
private theorem box27686_21_gram1442_checked : box27686_21_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1440_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1442_run box27686_21_gram1442_left_eq box27686_21_gram1442_right_eq box27686_21_gram1443_checked box27686_21_gram1444_checked

def box27686_21_gram1440 : Tree 12 := .split 4 0x5471537175a1a471 3 7 (35802648702368) box27686_21_gram1441 box27686_21_gram1442
private theorem box27686_21_gram1440_checked : box27686_21_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1438_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1440_run box27686_21_gram1440_left_eq box27686_21_gram1440_right_eq box27686_21_gram1441_checked box27686_21_gram1442_checked

def box27686_21_gram1438 : Tree 12 := .split 3 0x437170317621 1 10 (127608652450449) box27686_21_gram1439 box27686_21_gram1440
private theorem box27686_21_gram1438_checked : box27686_21_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1437_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1438_run box27686_21_gram1438_left_eq box27686_21_gram1438_right_eq box27686_21_gram1439_checked box27686_21_gram1440_checked

private def box27686_21_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1437_right.bind (run row27686Orientation.signs 32 0x6021213032106175b79475a3a27321736471537197314231914021303210617575a3217391437032403176212130321043a7617521735471a3715371437170317621))).map Grid.toRows)
private def box27686_21_gram1445_run0 : Option (Grid 12) := box27686_21_gram1445_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1445_run0_eq : (box27686_21_gram1437_right.bind (run row27686Orientation.signs 32 0x6021213032106175b79475a3a27321736471537197314231914021303210617575a3217391437032403176212130321043a7617521735471a3715371437170317621)) = box27686_21_gram1445_run0 := by decide +kernel

private def box27686_21_gram1445_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1445_run0.bind (run row27686Orientation.signs 1 0x6021))).map Grid.toRows)
private def box27686_21_gram1445_run32 : Option (Grid 12) := box27686_21_gram1445_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1445_run32_eq : (box27686_21_gram1445_run0.bind (run row27686Orientation.signs 1 0x6021)) = box27686_21_gram1445_run32 := by decide +kernel

private theorem box27686_21_gram1445_run : box27686_21_gram1437_right.bind (run row27686Orientation.signs 33 0x6021213032106175b79475a3a27321736471537197314231914021303210617575a3217391437032403176212130321043a7617521735471a3715371437170317621) = box27686_21_gram1445_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x6021213032106175b79475a3a27321736471537197314231914021303210617575a3217391437032403176212130321043a7617521735471a3715371437170317621 box27686_21_gram1445_run0_eq (box27686_21_gram1445_run32_eq)

private def box27686_21_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1445_run32 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1445_left : Option (Grid 12) := box27686_21_gram1445_leftRows.map Grid.ofRows
private theorem box27686_21_gram1445_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1445_run32 0 0 1 10 (127608652450449) false = box27686_21_gram1445_left := by decide +kernel

private def box27686_21_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1445_run32 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1445_right : Option (Grid 12) := box27686_21_gram1445_rightRows.map Grid.ofRows
private theorem box27686_21_gram1445_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1445_run32 0 0 1 10 (127608652450449) true = box27686_21_gram1445_right := by decide +kernel

private def box27686_21_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1445_left.bind (run row27686Orientation.signs 32 0x326163b996b898b6b37661a5b783b7816371a621862176219840964063b8b39898b6b17664a561a5b193b7838173807384a2803287a164718261a6218621602198409640b39898b664a561a582a38273817380736072b16286716471a6217621964084a764a561a587a3a27387a154a182a1a471a371a621))).map Grid.toRows)
private def box27686_21_gram1446_run0 : Option (Grid 12) := box27686_21_gram1446_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1446_run0_eq : (box27686_21_gram1445_left.bind (run row27686Orientation.signs 32 0x326163b996b898b6b37661a5b783b7816371a621862176219840964063b8b39898b6b17664a561a5b193b7838173807384a2803287a164718261a6218621602198409640b39898b664a561a582a38273817380736072b16286716471a6217621964084a764a561a587a3a27387a154a182a1a471a371a621)) = box27686_21_gram1446_run0 := by decide +kernel

private def box27686_21_gram1446_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1446_run0.bind (run row27686Orientation.signs 28 0x326163b996b898b6b37661a5b783b7816371a621862176219840964063b8b39898b6b17664a561a5b193b7838173807384a2803287a16471))).map Grid.toRows)
private def box27686_21_gram1446_run32 : Option (Grid 12) := box27686_21_gram1446_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1446_run32_eq : (box27686_21_gram1446_run0.bind (run row27686Orientation.signs 28 0x326163b996b898b6b37661a5b783b7816371a621862176219840964063b8b39898b6b17664a561a5b193b7838173807384a2803287a16471)) = box27686_21_gram1446_run32 := by decide +kernel

private theorem box27686_21_gram1446_run : box27686_21_gram1445_left.bind (run row27686Orientation.signs 60 0x326163b996b898b6b37661a5b783b7816371a621862176219840964063b8b39898b6b17664a561a5b193b7838173807384a2803287a164718261a6218621602198409640b39898b664a561a582a38273817380736072b16286716471a6217621964084a764a561a587a3a27387a154a182a1a471a371a621) = box27686_21_gram1446_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0x326163b996b898b6b37661a5b783b7816371a621862176219840964063b8b39898b6b17664a561a5b193b7838173807384a2803287a164718261a6218621602198409640b39898b664a561a582a38273817380736072b16286716471a6217621964084a764a561a587a3a27387a154a182a1a471a371a621 box27686_21_gram1446_run0_eq (box27686_21_gram1446_run32_eq)

def box27686_21_gram1446 : Tree 12 := .close 60 0x326163b996b898b6b37661a5b783b7816371a621862176219840964063b8b39898b6b17664a561a5b193b7838173807384a2803287a164718261a6218621602198409640b39898b664a561a582a38273817380736072b16286716471a6217621964084a764a561a587a3a27387a154a182a1a471a371a621
private theorem box27686_21_gram1446_checked : box27686_21_gram1446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1445_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1446_run (by decide +kernel)

private def box27686_21_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1445_right.bind (run row27686Orientation.signs 32 0xb1766175b764b493b1937632b781b37163b9b17661a5b37575a3b193b783b781b57163715371b39898b6b176b79475a3b19398539543b381867153719731a621762196409140b17661a56475857391436072b16264714031a6217621602143a7b1756175957487a375a3b783a27387a164a154a1a371a621))).map Grid.toRows)
private def box27686_21_gram1447_run0 : Option (Grid 12) := box27686_21_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1447_run0_eq : (box27686_21_gram1445_right.bind (run row27686Orientation.signs 32 0xb1766175b764b493b1937632b781b37163b9b17661a5b37575a3b193b783b781b57163715371b39898b6b176b79475a3b19398539543b381867153719731a621762196409140b17661a56475857391436072b16264714031a6217621602143a7b1756175957487a375a3b783a27387a164a154a1a371a621)) = box27686_21_gram1447_run0 := by decide +kernel

private def box27686_21_gram1447_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1447_run0.bind (run row27686Orientation.signs 28 0xb1766175b764b493b1937632b781b37163b9b17661a5b37575a3b193b783b781b57163715371b39898b6b176b79475a3b19398539543b381))).map Grid.toRows)
private def box27686_21_gram1447_run32 : Option (Grid 12) := box27686_21_gram1447_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1447_run32_eq : (box27686_21_gram1447_run0.bind (run row27686Orientation.signs 28 0xb1766175b764b493b1937632b781b37163b9b17661a5b37575a3b193b783b781b57163715371b39898b6b176b79475a3b19398539543b381)) = box27686_21_gram1447_run32 := by decide +kernel

private theorem box27686_21_gram1447_run : box27686_21_gram1445_right.bind (run row27686Orientation.signs 60 0xb1766175b764b493b1937632b781b37163b9b17661a5b37575a3b193b783b781b57163715371b39898b6b176b79475a3b19398539543b381867153719731a621762196409140b17661a56475857391436072b16264714031a6217621602143a7b1756175957487a375a3b783a27387a164a154a1a371a621) = box27686_21_gram1447_run32 :=
  run_from_eq row27686Orientation.signs 32 28 0xb1766175b764b493b1937632b781b37163b9b17661a5b37575a3b193b783b781b57163715371b39898b6b176b79475a3b19398539543b381867153719731a621762196409140b17661a56475857391436072b16264714031a6217621602143a7b1756175957487a375a3b783a27387a164a154a1a371a621 box27686_21_gram1447_run0_eq (box27686_21_gram1447_run32_eq)

def box27686_21_gram1447 : Tree 12 := .close 60 0xb1766175b764b493b1937632b781b37163b9b17661a5b37575a3b193b783b781b57163715371b39898b6b176b79475a3b19398539543b381867153719731a621762196409140b17661a56475857391436072b16264714031a6217621602143a7b1756175957487a375a3b783a27387a164a154a1a371a621
private theorem box27686_21_gram1447_checked : box27686_21_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1445_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1447_run (by decide +kernel)

def box27686_21_gram1445 : Tree 12 := .split 33 0x6021213032106175b79475a3a27321736471537197314231914021303210617575a3217391437032403176212130321043a7617521735471a3715371437170317621 1 10 (127608652450449) box27686_21_gram1446 box27686_21_gram1447
private theorem box27686_21_gram1445_checked : box27686_21_gram1445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1437_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1445_run box27686_21_gram1445_left_eq box27686_21_gram1445_right_eq box27686_21_gram1446_checked box27686_21_gram1447_checked

def box27686_21_gram1437 : Tree 12 := .split 19 0x61a5a62161a5a6212130321061a5a273a62121303210a273217332102130321043a72173a371 1 7 (-36381919437511) box27686_21_gram1438 box27686_21_gram1445
private theorem box27686_21_gram1437_checked : box27686_21_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1429_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1437_run box27686_21_gram1437_left_eq box27686_21_gram1437_right_eq box27686_21_gram1438_checked box27686_21_gram1445_checked

def box27686_21_gram1429 : Tree 12 := .split 2 0x76a2a471 3 7 (29869923550216) box27686_21_gram1430 box27686_21_gram1437
theorem box27686_21_gram1429_checked : box27686_21_gram1429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1428_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1429_run box27686_21_gram1429_left_eq box27686_21_gram1429_right_eq box27686_21_gram1430_checked box27686_21_gram1437_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
