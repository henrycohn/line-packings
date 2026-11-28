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
private def box27686_21_gram1515_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1514_left.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a52173a6212130321061a52173a62121303210a273213032102173321061a5a65376536352213032105273217321306320321043a721736072a37153717031))).map Grid.toRows)
private def box27686_21_gram1515_run0 : Option (Grid 12) := box27686_21_gram1515_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1515_run0_eq : (box27686_21_gram1514_left.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a52173a6212130321061a52173a62121303210a273213032102173321061a5a65376536352213032105273217321306320321043a721736072a37153717031)) = box27686_21_gram1515_run0 := by decide +kernel

private def box27686_21_gram1515_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1515_run0.bind (run row27686Orientation.signs 4 0x61a5a62121303210))).map Grid.toRows)
private def box27686_21_gram1515_run32 : Option (Grid 12) := box27686_21_gram1515_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1515_run32_eq : (box27686_21_gram1515_run0.bind (run row27686Orientation.signs 4 0x61a5a62121303210)) = box27686_21_gram1515_run32 := by decide +kernel

private theorem box27686_21_gram1515_run : box27686_21_gram1514_left.bind (run row27686Orientation.signs 36 0x61a5a6212130321061a52173a6212130321061a52173a62121303210a273213032102173321061a5a65376536352213032105273217321306320321043a721736072a37153717031) = box27686_21_gram1515_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5a6212130321061a52173a6212130321061a52173a62121303210a273213032102173321061a5a65376536352213032105273217321306320321043a721736072a37153717031 box27686_21_gram1515_run0_eq (box27686_21_gram1515_run32_eq)

private def box27686_21_gram1515_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1515_run32 0 0 1 7 (-36381919437511) false).map Grid.toRows)
private def box27686_21_gram1515_left : Option (Grid 12) := box27686_21_gram1515_leftRows.map Grid.ofRows
private theorem box27686_21_gram1515_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1515_run32 0 0 1 7 (-36381919437511) false = box27686_21_gram1515_left := by decide +kernel

private def box27686_21_gram1515_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1515_run32 0 0 1 7 (-36381919437511) true).map Grid.toRows)
private def box27686_21_gram1515_right : Option (Grid 12) := box27686_21_gram1515_rightRows.map Grid.ofRows
private theorem box27686_21_gram1515_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1515_run32 0 0 1 7 (-36381919437511) true = box27686_21_gram1515_right := by decide +kernel

private def box27686_21_gram1516_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1515_left.bind (run row27686Orientation.signs 7 0x76219740617575a1437170317621))).map Grid.toRows)
private def box27686_21_gram1516_run0 : Option (Grid 12) := box27686_21_gram1516_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1516_run0_eq : (box27686_21_gram1515_left.bind (run row27686Orientation.signs 7 0x76219740617575a1437170317621)) = box27686_21_gram1516_run0 := by decide +kernel

private theorem box27686_21_gram1516_run : box27686_21_gram1515_left.bind (run row27686Orientation.signs 7 0x76219740617575a1437170317621) = box27686_21_gram1516_run0 :=
  box27686_21_gram1516_run0_eq

private def box27686_21_gram1516_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1516_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1516_left : Option (Grid 12) := box27686_21_gram1516_leftRows.map Grid.ofRows
private theorem box27686_21_gram1516_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1516_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1516_left := by decide +kernel

private def box27686_21_gram1516_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1516_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1516_right : Option (Grid 12) := box27686_21_gram1516_rightRows.map Grid.ofRows
private theorem box27686_21_gram1516_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1516_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1516_right := by decide +kernel

private def box27686_21_gram1517_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1516_left.bind (run row27686Orientation.signs 32 0x61828132826186b996b898b68621984086b996b884a798b68173807387a19671973186219840914082a382738173807397539543914354715371403184a743a76175957487a3a27387a175a154a182a1a471a371))).map Grid.toRows)
private def box27686_21_gram1517_run0 : Option (Grid 12) := box27686_21_gram1517_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1517_run0_eq : (box27686_21_gram1516_left.bind (run row27686Orientation.signs 32 0x61828132826186b996b898b68621984086b996b884a798b68173807387a19671973186219840914082a382738173807397539543914354715371403184a743a76175957487a3a27387a175a154a182a1a471a371)) = box27686_21_gram1517_run0 := by decide +kernel

private def box27686_21_gram1517_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1517_run0.bind (run row27686Orientation.signs 10 0x61828132826186b996b898b68621984086b996b8))).map Grid.toRows)
private def box27686_21_gram1517_run32 : Option (Grid 12) := box27686_21_gram1517_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1517_run32_eq : (box27686_21_gram1517_run0.bind (run row27686Orientation.signs 10 0x61828132826186b996b898b68621984086b996b8)) = box27686_21_gram1517_run32 := by decide +kernel

private theorem box27686_21_gram1517_run : box27686_21_gram1516_left.bind (run row27686Orientation.signs 42 0x61828132826186b996b898b68621984086b996b884a798b68173807387a19671973186219840914082a382738173807397539543914354715371403184a743a76175957487a3a27387a175a154a182a1a471a371) = box27686_21_gram1517_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x61828132826186b996b898b68621984086b996b884a798b68173807387a19671973186219840914082a382738173807397539543914354715371403184a743a76175957487a3a27387a175a154a182a1a471a371 box27686_21_gram1517_run0_eq (box27686_21_gram1517_run32_eq)

def box27686_21_gram1517 : Tree 12 := .close 42 0x61828132826186b996b898b68621984086b996b884a798b68173807387a19671973186219840914082a382738173807397539543914354715371403184a743a76175957487a3a27387a175a154a182a1a471a371
private theorem box27686_21_gram1517_checked : box27686_21_gram1517.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1516_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1517_run (by decide +kernel)

private def box27686_21_gram1518_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1516_right.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_21_gram1518_run0 : Option (Grid 12) := box27686_21_gram1518_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1518_run0_eq : (box27686_21_gram1516_right.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_21_gram1518_run0 := by decide +kernel

private theorem box27686_21_gram1518_run : box27686_21_gram1516_right.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_21_gram1518_run0 :=
  box27686_21_gram1518_run0_eq

private def box27686_21_gram1518_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1518_run0 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1518_left : Option (Grid 12) := box27686_21_gram1518_leftRows.map Grid.ofRows
private theorem box27686_21_gram1518_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1518_run0 0 0 3 7 (47668099006672) false = box27686_21_gram1518_left := by decide +kernel

private def box27686_21_gram1518_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1518_run0 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1518_right : Option (Grid 12) := box27686_21_gram1518_rightRows.map Grid.ofRows
private theorem box27686_21_gram1518_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1518_run0 0 0 3 7 (47668099006672) true = box27686_21_gram1518_right := by decide +kernel

private def box27686_21_gram1519_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1518_left.bind (run row27686Orientation.signs 32 0xa273a263a653a382a6326371826186b963b996b8b39898b661a582a39671a621862176219840321086b984a798b661a582a3a27381732173807387a182a196719731a62186217621984091403210617582a3a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031))).map Grid.toRows)
private def box27686_21_gram1519_run0 : Option (Grid 12) := box27686_21_gram1519_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1519_run0_eq : (box27686_21_gram1518_left.bind (run row27686Orientation.signs 32 0xa273a263a653a382a6326371826186b963b996b8b39898b661a582a39671a621862176219840321086b984a798b661a582a3a27381732173807387a182a196719731a62186217621984091403210617582a3a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031)) = box27686_21_gram1519_run0 := by decide +kernel

private def box27686_21_gram1519_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1519_run0.bind (run row27686Orientation.signs 29 0xa273a263a653a382a6326371826186b963b996b8b39898b661a582a39671a621862176219840321086b984a798b661a582a3a273817321738073))).map Grid.toRows)
private def box27686_21_gram1519_run32 : Option (Grid 12) := box27686_21_gram1519_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1519_run32_eq : (box27686_21_gram1519_run0.bind (run row27686Orientation.signs 29 0xa273a263a653a382a6326371826186b963b996b8b39898b661a582a39671a621862176219840321086b984a798b661a582a3a273817321738073)) = box27686_21_gram1519_run32 := by decide +kernel

private theorem box27686_21_gram1519_run : box27686_21_gram1518_left.bind (run row27686Orientation.signs 61 0xa273a263a653a382a6326371826186b963b996b8b39898b661a582a39671a621862176219840321086b984a798b661a582a3a27381732173807387a182a196719731a62186217621984091403210617582a3a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031) = box27686_21_gram1519_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xa273a263a653a382a6326371826186b963b996b8b39898b661a582a39671a621862176219840321086b984a798b661a582a3a27381732173807387a182a196719731a62186217621984091403210617582a3a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031 box27686_21_gram1519_run0_eq (box27686_21_gram1519_run32_eq)

def box27686_21_gram1519 : Tree 12 := .close 61 0xa273a263a653a382a6326371826186b963b996b8b39898b661a582a39671a621862176219840321086b984a798b661a582a3a27381732173807387a182a196719731a62186217621984091403210617582a3a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031
private theorem box27686_21_gram1519_checked : box27686_21_gram1519.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1518_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1519_run (by decide +kernel)

private def box27686_21_gram1520_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1518_right.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a3a38276328261321086b963b996b8b39898b6617596719731862176219840617582a38573a27382738173217380739143904382a140317621321084a743a787a32173a37153717031))).map Grid.toRows)
private def box27686_21_gram1520_run0 : Option (Grid 12) := box27686_21_gram1520_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1520_run0_eq : (box27686_21_gram1518_right.bind (run row27686Orientation.signs 32 0x218661a5a6858675617587a385a375a382a3a38276328261321086b963b996b8b39898b6617596719731862176219840617582a38573a27382738173217380739143904382a140317621321084a743a787a32173a37153717031)) = box27686_21_gram1520_run0 := by decide +kernel

private def box27686_21_gram1520_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1520_run0.bind (run row27686Orientation.signs 13 0x218661a5a6858675617587a385a375a382a3a382763282613210))).map Grid.toRows)
private def box27686_21_gram1520_run32 : Option (Grid 12) := box27686_21_gram1520_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1520_run32_eq : (box27686_21_gram1520_run0.bind (run row27686Orientation.signs 13 0x218661a5a6858675617587a385a375a382a3a382763282613210)) = box27686_21_gram1520_run32 := by decide +kernel

private theorem box27686_21_gram1520_run : box27686_21_gram1518_right.bind (run row27686Orientation.signs 45 0x218661a5a6858675617587a385a375a382a3a38276328261321086b963b996b8b39898b6617596719731862176219840617582a38573a27382738173217380739143904382a140317621321084a743a787a32173a37153717031) = box27686_21_gram1520_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x218661a5a6858675617587a385a375a382a3a38276328261321086b963b996b8b39898b6617596719731862176219840617582a38573a27382738173217380739143904382a140317621321084a743a787a32173a37153717031 box27686_21_gram1520_run0_eq (box27686_21_gram1520_run32_eq)

def box27686_21_gram1520 : Tree 12 := .close 45 0x218661a5a6858675617587a385a375a382a3a38276328261321086b963b996b8b39898b6617596719731862176219840617582a38573a27382738173217380739143904382a140317621321084a743a787a32173a37153717031
private theorem box27686_21_gram1520_checked : box27686_21_gram1520.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1518_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1520_run (by decide +kernel)

def box27686_21_gram1518 : Tree 12 := .split 3 0x87a175a1a471 3 7 (47668099006672) box27686_21_gram1519 box27686_21_gram1520
private theorem box27686_21_gram1518_checked : box27686_21_gram1518.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1516_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1518_run box27686_21_gram1518_left_eq box27686_21_gram1518_right_eq box27686_21_gram1519_checked box27686_21_gram1520_checked

def box27686_21_gram1516 : Tree 12 := .split 7 0x76219740617575a1437170317621 1 10 (127608652450449) box27686_21_gram1517 box27686_21_gram1518
private theorem box27686_21_gram1516_checked : box27686_21_gram1516.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1515_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1516_run box27686_21_gram1516_left_eq box27686_21_gram1516_right_eq box27686_21_gram1517_checked box27686_21_gram1518_checked

private def box27686_21_gram1521_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1515_right.bind (run row27686Orientation.signs 14 0x21303210703276212130321061752173213032102173437170317621))).map Grid.toRows)
private def box27686_21_gram1521_run0 : Option (Grid 12) := box27686_21_gram1521_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1521_run0_eq : (box27686_21_gram1515_right.bind (run row27686Orientation.signs 14 0x21303210703276212130321061752173213032102173437170317621)) = box27686_21_gram1521_run0 := by decide +kernel

private theorem box27686_21_gram1521_run : box27686_21_gram1515_right.bind (run row27686Orientation.signs 14 0x21303210703276212130321061752173213032102173437170317621) = box27686_21_gram1521_run0 :=
  box27686_21_gram1521_run0_eq

private def box27686_21_gram1521_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1521_run0 0 0 1 10 (127608652450449) false).map Grid.toRows)
private def box27686_21_gram1521_left : Option (Grid 12) := box27686_21_gram1521_leftRows.map Grid.ofRows
private theorem box27686_21_gram1521_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1521_run0 0 0 1 10 (127608652450449) false = box27686_21_gram1521_left := by decide +kernel

private def box27686_21_gram1521_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1521_run0 0 0 1 10 (127608652450449) true).map Grid.toRows)
private def box27686_21_gram1521_right : Option (Grid 12) := box27686_21_gram1521_rightRows.map Grid.ofRows
private theorem box27686_21_gram1521_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1521_run0 0 0 1 10 (127608652450449) true = box27686_21_gram1521_right := by decide +kernel

private def box27686_21_gram1522_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1521_left.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b696b898b68621984096b898b68173807384a287a18261862196b898b6817387a1984084a286718471826186219640647582a382738173807364a1647142314031a621602143a7617587a3a27387a175a154a1a471a371))).map Grid.toRows)
private def box27686_21_gram1522_run0 : Option (Grid 12) := box27686_21_gram1522_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1522_run0_eq : (box27686_21_gram1521_left.bind (run row27686Orientation.signs 32 0x96b898b696b898b696b898b696b898b696b898b696b898b68621984096b898b68173807384a287a18261862196b898b6817387a1984084a286718471826186219640647582a382738173807364a1647142314031a621602143a7617587a3a27387a175a154a1a471a371)) = box27686_21_gram1522_run0 := by decide +kernel

private def box27686_21_gram1522_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1522_run0.bind (run row27686Orientation.signs 21 0x96b898b696b898b696b898b696b898b696b898b696b898b68621984096b898b68173807384a287a18261))).map Grid.toRows)
private def box27686_21_gram1522_run32 : Option (Grid 12) := box27686_21_gram1522_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1522_run32_eq : (box27686_21_gram1522_run0.bind (run row27686Orientation.signs 21 0x96b898b696b898b696b898b696b898b696b898b696b898b68621984096b898b68173807384a287a18261)) = box27686_21_gram1522_run32 := by decide +kernel

private theorem box27686_21_gram1522_run : box27686_21_gram1521_left.bind (run row27686Orientation.signs 53 0x96b898b696b898b696b898b696b898b696b898b696b898b68621984096b898b68173807384a287a18261862196b898b6817387a1984084a286718471826186219640647582a382738173807364a1647142314031a621602143a7617587a3a27387a175a154a1a471a371) = box27686_21_gram1522_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x96b898b696b898b696b898b696b898b696b898b696b898b68621984096b898b68173807384a287a18261862196b898b6817387a1984084a286718471826186219640647582a382738173807364a1647142314031a621602143a7617587a3a27387a175a154a1a471a371 box27686_21_gram1522_run0_eq (box27686_21_gram1522_run32_eq)

private def box27686_21_gram1522_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1522_run32 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1522_left : Option (Grid 12) := box27686_21_gram1522_leftRows.map Grid.ofRows
private theorem box27686_21_gram1522_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1522_run32 0 0 3 7 (47668099006672) false = box27686_21_gram1522_left := by decide +kernel

private def box27686_21_gram1522_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1522_run32 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1522_right : Option (Grid 12) := box27686_21_gram1522_rightRows.map Grid.ofRows
private theorem box27686_21_gram1522_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1522_run32 0 0 3 7 (47668099006672) true = box27686_21_gram1522_right := by decide +kernel

private def box27686_21_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1522_left.bind (run row27686Orientation.signs 24 0x5362321063b996b8b39898b6527321738671762198402130321096b884a798b687a38173217380737032a37153717031))).map Grid.toRows)
private def box27686_21_gram1523_run0 : Option (Grid 12) := box27686_21_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1523_run0_eq : (box27686_21_gram1522_left.bind (run row27686Orientation.signs 24 0x5362321063b996b8b39898b6527321738671762198402130321096b884a798b687a38173217380737032a37153717031)) = box27686_21_gram1523_run0 := by decide +kernel

private theorem box27686_21_gram1523_run : box27686_21_gram1522_left.bind (run row27686Orientation.signs 24 0x5362321063b996b8b39898b6527321738671762198402130321096b884a798b687a38173217380737032a37153717031) = box27686_21_gram1523_run0 :=
  box27686_21_gram1523_run0_eq

def box27686_21_gram1523 : Tree 12 := .close 24 0x5362321063b996b8b39898b6527321738671762198402130321096b884a798b687a38173217380737032a37153717031
private theorem box27686_21_gram1523_checked : box27686_21_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1522_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1523_run (by decide +kernel)

private def box27686_21_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1522_right.bind (run row27686Orientation.signs 23 0x816281326132826186b963b996b8b39898b682a3a2738671762198402130321084a787a3817321738073a3717031))).map Grid.toRows)
private def box27686_21_gram1524_run0 : Option (Grid 12) := box27686_21_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1524_run0_eq : (box27686_21_gram1522_right.bind (run row27686Orientation.signs 23 0x816281326132826186b963b996b8b39898b682a3a2738671762198402130321084a787a3817321738073a3717031)) = box27686_21_gram1524_run0 := by decide +kernel

private theorem box27686_21_gram1524_run : box27686_21_gram1522_right.bind (run row27686Orientation.signs 23 0x816281326132826186b963b996b8b39898b682a3a2738671762198402130321084a787a3817321738073a3717031) = box27686_21_gram1524_run0 :=
  box27686_21_gram1524_run0_eq

def box27686_21_gram1524 : Tree 12 := .close 23 0x816281326132826186b963b996b8b39898b682a3a2738671762198402130321084a787a3817321738073a3717031
private theorem box27686_21_gram1524_checked : box27686_21_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1522_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1524_run (by decide +kernel)

def box27686_21_gram1522 : Tree 12 := .split 53 0x96b898b696b898b696b898b696b898b696b898b696b898b68621984096b898b68173807384a287a18261862196b898b6817387a1984084a286718471826186219640647582a382738173807364a1647142314031a621602143a7617587a3a27387a175a154a1a471a371 3 7 (47668099006672) box27686_21_gram1523 box27686_21_gram1524
private theorem box27686_21_gram1522_checked : box27686_21_gram1522.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1521_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1522_run box27686_21_gram1522_left_eq box27686_21_gram1522_right_eq box27686_21_gram1523_checked box27686_21_gram1524_checked

private def box27686_21_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1521_right.bind (run row27686Orientation.signs 3 0x75a154a1a471))).map Grid.toRows)
private def box27686_21_gram1525_run0 : Option (Grid 12) := box27686_21_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1525_run0_eq : (box27686_21_gram1521_right.bind (run row27686Orientation.signs 3 0x75a154a1a471)) = box27686_21_gram1525_run0 := by decide +kernel

private theorem box27686_21_gram1525_run : box27686_21_gram1521_right.bind (run row27686Orientation.signs 3 0x75a154a1a471) = box27686_21_gram1525_run0 :=
  box27686_21_gram1525_run0_eq

private def box27686_21_gram1525_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1525_run0 0 0 3 7 (47668099006672) false).map Grid.toRows)
private def box27686_21_gram1525_left : Option (Grid 12) := box27686_21_gram1525_leftRows.map Grid.ofRows
private theorem box27686_21_gram1525_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1525_run0 0 0 3 7 (47668099006672) false = box27686_21_gram1525_left := by decide +kernel

private def box27686_21_gram1525_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1525_run0 0 0 3 7 (47668099006672) true).map Grid.toRows)
private def box27686_21_gram1525_right : Option (Grid 12) := box27686_21_gram1525_rightRows.map Grid.ofRows
private theorem box27686_21_gram1525_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1525_run0 0 0 3 7 (47668099006672) true = box27686_21_gram1525_right := by decide +kernel

private def box27686_21_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1525_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b3719574b193b78397539543b381b1766175b7949574b7838173b16287a1537197317621213032106175b1932173914343a787a375a3a3715371))).map Grid.toRows)
private def box27686_21_gram1526_run0 : Option (Grid 12) := box27686_21_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1526_run0_eq : (box27686_21_gram1525_left.bind (run row27686Orientation.signs 32 0x21b6b265b593b193b2838273b3719574b193b78397539543b381b1766175b7949574b7838173b16287a1537197317621213032106175b1932173914343a787a375a3a3715371)) = box27686_21_gram1526_run0 := by decide +kernel

private def box27686_21_gram1526_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1526_run0.bind (run row27686Orientation.signs 3 0x21b6b265b593))).map Grid.toRows)
private def box27686_21_gram1526_run32 : Option (Grid 12) := box27686_21_gram1526_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1526_run32_eq : (box27686_21_gram1526_run0.bind (run row27686Orientation.signs 3 0x21b6b265b593)) = box27686_21_gram1526_run32 := by decide +kernel

private theorem box27686_21_gram1526_run : box27686_21_gram1525_left.bind (run row27686Orientation.signs 35 0x21b6b265b593b193b2838273b3719574b193b78397539543b381b1766175b7949574b7838173b16287a1537197317621213032106175b1932173914343a787a375a3a3715371) = box27686_21_gram1526_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x21b6b265b593b193b2838273b3719574b193b78397539543b381b1766175b7949574b7838173b16287a1537197317621213032106175b1932173914343a787a375a3a3715371 box27686_21_gram1526_run0_eq (box27686_21_gram1526_run32_eq)

def box27686_21_gram1526 : Tree 12 := .close 35 0x21b6b265b593b193b2838273b3719574b193b78397539543b381b1766175b7949574b7838173b16287a1537197317621213032106175b1932173914343a787a375a3a3715371
private theorem box27686_21_gram1526_checked : box27686_21_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1525_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1526_run (by decide +kernel)

private def box27686_21_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1525_right.bind (run row27686Orientation.signs 14 0x8173b16287a161759574827382a15341973143a787a39143a3714371))).map Grid.toRows)
private def box27686_21_gram1527_run0 : Option (Grid 12) := box27686_21_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1527_run0_eq : (box27686_21_gram1525_right.bind (run row27686Orientation.signs 14 0x8173b16287a161759574827382a15341973143a787a39143a3714371)) = box27686_21_gram1527_run0 := by decide +kernel

private theorem box27686_21_gram1527_run : box27686_21_gram1525_right.bind (run row27686Orientation.signs 14 0x8173b16287a161759574827382a15341973143a787a39143a3714371) = box27686_21_gram1527_run0 :=
  box27686_21_gram1527_run0_eq

private def box27686_21_gram1527_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1527_run0 0 0 1 7 (-30666260814936) false).map Grid.toRows)
private def box27686_21_gram1527_left : Option (Grid 12) := box27686_21_gram1527_leftRows.map Grid.ofRows
private theorem box27686_21_gram1527_left_eq : splitChild? row27686Orientation.signs box27686_21_gram1527_run0 0 0 1 7 (-30666260814936) false = box27686_21_gram1527_left := by decide +kernel

private def box27686_21_gram1527_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_21_gram1527_run0 0 0 1 7 (-30666260814936) true).map Grid.toRows)
private def box27686_21_gram1527_right : Option (Grid 12) := box27686_21_gram1527_rightRows.map Grid.ofRows
private theorem box27686_21_gram1527_right_eq : splitChild? row27686Orientation.signs box27686_21_gram1527_run0 0 0 1 7 (-30666260814936) true = box27686_21_gram1527_right := by decide +kernel

private def box27686_21_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1527_left.bind (run row27686Orientation.signs 25 0x96b898b698a2967197318621762192a06175a97482a3a27381732173a073975395439143a07275a15471a371537143717031))).map Grid.toRows)
private def box27686_21_gram1528_run0 : Option (Grid 12) := box27686_21_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1528_run0_eq : (box27686_21_gram1527_left.bind (run row27686Orientation.signs 25 0x96b898b698a2967197318621762192a06175a97482a3a27381732173a073975395439143a07275a15471a371537143717031)) = box27686_21_gram1528_run0 := by decide +kernel

private theorem box27686_21_gram1528_run : box27686_21_gram1527_left.bind (run row27686Orientation.signs 25 0x96b898b698a2967197318621762192a06175a97482a3a27381732173a073975395439143a07275a15471a371537143717031) = box27686_21_gram1528_run0 :=
  box27686_21_gram1528_run0_eq

def box27686_21_gram1528 : Tree 12 := .close 25 0x96b898b698a2967197318621762192a06175a97482a3a27381732173a073975395439143a07275a15471a371537143717031
private theorem box27686_21_gram1528_checked : box27686_21_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1527_left = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1528_run (by decide +kernel)

private def box27686_21_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1527_right.bind (run row27686Orientation.signs 32 0xb176b7856175b76587a3b593b193b78385739543914387a175a154a1b381b5718571a37153719541534176212130321043a7b1766175b794a17487a375a3b193b7838173217397539543914387a175a1a4715471a371537143717621))).map Grid.toRows)
private def box27686_21_gram1529_run0 : Option (Grid 12) := box27686_21_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_21_gram1529_run0_eq : (box27686_21_gram1527_right.bind (run row27686Orientation.signs 32 0xb176b7856175b76587a3b593b193b78385739543914387a175a154a1b381b5718571a37153719541534176212130321043a7b1766175b794a17487a375a3b193b7838173217397539543914387a175a1a4715471a371537143717621)) = box27686_21_gram1529_run0 := by decide +kernel

private def box27686_21_gram1529_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_21_gram1529_run0.bind (run row27686Orientation.signs 14 0xb176b7856175b76587a3b593b193b78385739543914387a175a154a1))).map Grid.toRows)
private def box27686_21_gram1529_run32 : Option (Grid 12) := box27686_21_gram1529_run32Rows.map Grid.ofRows
private theorem box27686_21_gram1529_run32_eq : (box27686_21_gram1529_run0.bind (run row27686Orientation.signs 14 0xb176b7856175b76587a3b593b193b78385739543914387a175a154a1)) = box27686_21_gram1529_run32 := by decide +kernel

private theorem box27686_21_gram1529_run : box27686_21_gram1527_right.bind (run row27686Orientation.signs 46 0xb176b7856175b76587a3b593b193b78385739543914387a175a154a1b381b5718571a37153719541534176212130321043a7b1766175b794a17487a375a3b193b7838173217397539543914387a175a1a4715471a371537143717621) = box27686_21_gram1529_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0xb176b7856175b76587a3b593b193b78385739543914387a175a154a1b381b5718571a37153719541534176212130321043a7b1766175b794a17487a375a3b193b7838173217397539543914387a175a1a4715471a371537143717621 box27686_21_gram1529_run0_eq (box27686_21_gram1529_run32_eq)

def box27686_21_gram1529 : Tree 12 := .close 46 0xb176b7856175b76587a3b593b193b78385739543914387a175a154a1b381b5718571a37153719541534176212130321043a7b1766175b794a17487a375a3b193b7838173217397539543914387a175a1a4715471a371537143717621
private theorem box27686_21_gram1529_checked : box27686_21_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1527_right = true :=
  Tree.checkToFrom_close_eq box27686_21_gram1529_run (by decide +kernel)

def box27686_21_gram1527 : Tree 12 := .split 14 0x8173b16287a161759574827382a15341973143a787a39143a3714371 1 7 (-30666260814936) box27686_21_gram1528 box27686_21_gram1529
private theorem box27686_21_gram1527_checked : box27686_21_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1525_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1527_run box27686_21_gram1527_left_eq box27686_21_gram1527_right_eq box27686_21_gram1528_checked box27686_21_gram1529_checked

def box27686_21_gram1525 : Tree 12 := .split 3 0x75a154a1a471 3 7 (47668099006672) box27686_21_gram1526 box27686_21_gram1527
private theorem box27686_21_gram1525_checked : box27686_21_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1521_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1525_run box27686_21_gram1525_left_eq box27686_21_gram1525_right_eq box27686_21_gram1526_checked box27686_21_gram1527_checked

def box27686_21_gram1521 : Tree 12 := .split 14 0x21303210703276212130321061752173213032102173437170317621 1 10 (127608652450449) box27686_21_gram1522 box27686_21_gram1525
private theorem box27686_21_gram1521_checked : box27686_21_gram1521.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1515_right = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1521_run box27686_21_gram1521_left_eq box27686_21_gram1521_right_eq box27686_21_gram1522_checked box27686_21_gram1525_checked

def box27686_21_gram1515 : Tree 12 := .split 36 0x61a5a6212130321061a52173a6212130321061a52173a62121303210a273213032102173321061a5a65376536352213032105273217321306320321043a721736072a37153717031 1 7 (-36381919437511) box27686_21_gram1516 box27686_21_gram1521
theorem box27686_21_gram1515_checked : box27686_21_gram1515.checkToFrom row27686Orientation.signs (fun _ => false) box27686_21_gram1514_left = true :=
  Tree.checkToFrom_split_eq box27686_21_gram1515_run box27686_21_gram1515_left_eq box27686_21_gram1515_right_eq box27686_21_gram1516_checked box27686_21_gram1521_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
