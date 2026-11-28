module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box20.Bounds

/-! # Gram checks for row 27686 on coherence interval 20

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_20_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1432_left.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a62161a52173a621a2732130321061a52173a65363522130321043a75273217376536372a3715371))).map Grid.toRows)
private def box27686_20_gram1433_run0 : Option (Grid 12) := box27686_20_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1433_run0_eq : (box27686_20_gram1432_left.bind (run row27686Orientation.signs 32 0x61a5a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a62161a52173a621a2732130321061a52173a65363522130321043a75273217376536372a3715371)) = box27686_20_gram1433_run0 := by decide +kernel

private def box27686_20_gram1433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1433_run0.bind (run row27686Orientation.signs 4 0x61a5a62121303210))).map Grid.toRows)
private def box27686_20_gram1433_run32 : Option (Grid 12) := box27686_20_gram1433_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1433_run32_eq : (box27686_20_gram1433_run0.bind (run row27686Orientation.signs 4 0x61a5a62121303210)) = box27686_20_gram1433_run32 := by decide +kernel

private theorem box27686_20_gram1433_run : box27686_20_gram1432_left.bind (run row27686Orientation.signs 36 0x61a5a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a62161a52173a621a2732130321061a52173a65363522130321043a75273217376536372a3715371) = box27686_20_gram1433_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x61a5a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a62161a52173a621a2732130321061a52173a65363522130321043a75273217376536372a3715371 box27686_20_gram1433_run0_eq (box27686_20_gram1433_run32_eq)

private def box27686_20_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1433_run32 0 0 1 7 (-35859546445317) false).map Grid.toRows)
private def box27686_20_gram1433_left : Option (Grid 12) := box27686_20_gram1433_leftRows.map Grid.ofRows
private theorem box27686_20_gram1433_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1433_run32 0 0 1 7 (-35859546445317) false = box27686_20_gram1433_left := by decide +kernel

private def box27686_20_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1433_run32 0 0 1 7 (-35859546445317) true).map Grid.toRows)
private def box27686_20_gram1433_right : Option (Grid 12) := box27686_20_gram1433_rightRows.map Grid.ofRows
private theorem box27686_20_gram1433_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1433_run32 0 0 1 7 (-35859546445317) true = box27686_20_gram1433_right := by decide +kernel

private def box27686_20_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1433_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621))).map Grid.toRows)
private def box27686_20_gram1434_run0 : Option (Grid 12) := box27686_20_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1434_run0_eq : (box27686_20_gram1433_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621)) = box27686_20_gram1434_run0 := by decide +kernel

private theorem box27686_20_gram1434_run : box27686_20_gram1433_left.bind (run row27686Orientation.signs 10 0x97319140403187a39143a072a371437170317621) = box27686_20_gram1434_run0 :=
  box27686_20_gram1434_run0_eq

private def box27686_20_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1434_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1434_left : Option (Grid 12) := box27686_20_gram1434_leftRows.map Grid.ofRows
private theorem box27686_20_gram1434_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1434_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1434_left := by decide +kernel

private def box27686_20_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1434_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1434_right : Option (Grid 12) := box27686_20_gram1434_rightRows.map Grid.ofRows
private theorem box27686_20_gram1434_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1434_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1434_right := by decide +kernel

private def box27686_20_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1434_left.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b898b6817387a19671973186219840914096b898b6817380739143967140318621984084a743a7617587a382a380a3a2738273a073807387a175a182a1a471a371))).map Grid.toRows)
private def box27686_20_gram1435_run0 : Option (Grid 12) := box27686_20_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1435_run0_eq : (box27686_20_gram1434_left.bind (run row27686Orientation.signs 32 0x10838173807281628732826186b996b898b6817387a19671973186219840914096b898b6817380739143967140318621984084a743a7617587a382a380a3a2738273a073807387a175a182a1a471a371)) = box27686_20_gram1435_run0 := by decide +kernel

private def box27686_20_gram1435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1435_run0.bind (run row27686Orientation.signs 8 0x10838173807281628732826186b996b8))).map Grid.toRows)
private def box27686_20_gram1435_run32 : Option (Grid 12) := box27686_20_gram1435_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1435_run32_eq : (box27686_20_gram1435_run0.bind (run row27686Orientation.signs 8 0x10838173807281628732826186b996b8)) = box27686_20_gram1435_run32 := by decide +kernel

private theorem box27686_20_gram1435_run : box27686_20_gram1434_left.bind (run row27686Orientation.signs 40 0x10838173807281628732826186b996b898b6817387a19671973186219840914096b898b6817380739143967140318621984084a743a7617587a382a380a3a2738273a073807387a175a182a1a471a371) = box27686_20_gram1435_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x10838173807281628732826186b996b898b6817387a19671973186219840914096b898b6817380739143967140318621984084a743a7617587a382a380a3a2738273a073807387a175a182a1a471a371 box27686_20_gram1435_run0_eq (box27686_20_gram1435_run32_eq)

def box27686_20_gram1435 : Tree 12 := .close 40 0x10838173807281628732826186b996b898b6817387a19671973186219840914096b898b6817380739143967140318621984084a743a7617587a382a380a3a2738273a073807387a175a182a1a471a371
private theorem box27686_20_gram1435_checked : box27686_20_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1434_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1435_run (by decide +kernel)

private def box27686_20_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1434_right.bind (run row27686Orientation.signs 3 0x87a175a1a471))).map Grid.toRows)
private def box27686_20_gram1436_run0 : Option (Grid 12) := box27686_20_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1436_run0_eq : (box27686_20_gram1434_right.bind (run row27686Orientation.signs 3 0x87a175a1a471)) = box27686_20_gram1436_run0 := by decide +kernel

private theorem box27686_20_gram1436_run : box27686_20_gram1434_right.bind (run row27686Orientation.signs 3 0x87a175a1a471) = box27686_20_gram1436_run0 :=
  box27686_20_gram1436_run0_eq

private def box27686_20_gram1436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1436_run0 0 0 3 7 (47287139656823) false).map Grid.toRows)
private def box27686_20_gram1436_left : Option (Grid 12) := box27686_20_gram1436_leftRows.map Grid.ofRows
private theorem box27686_20_gram1436_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1436_run0 0 0 3 7 (47287139656823) false = box27686_20_gram1436_left := by decide +kernel

private def box27686_20_gram1436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1436_run0 0 0 3 7 (47287139656823) true).map Grid.toRows)
private def box27686_20_gram1436_right : Option (Grid 12) := box27686_20_gram1436_rightRows.map Grid.ofRows
private theorem box27686_20_gram1436_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1436_run0 0 0 3 7 (47287139656823) true = box27686_20_gram1436_right := by decide +kernel

private def box27686_20_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1436_left.bind (run row27686Orientation.signs 32 0x8576867587a385a375a3a382763263718261321086b963b996b8b39898b6967197318621762198409140617582a38573a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031))).map Grid.toRows)
private def box27686_20_gram1437_run0 : Option (Grid 12) := box27686_20_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1437_run0_eq : (box27686_20_gram1436_left.bind (run row27686Orientation.signs 32 0x8576867587a385a375a3a382763263718261321086b963b996b8b39898b6967197318621762198409140617582a38573a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031)) = box27686_20_gram1437_run0 := by decide +kernel

private def box27686_20_gram1437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1437_run0.bind (run row27686Orientation.signs 12 0x8576867587a385a375a3a382763263718261321086b963b9))).map Grid.toRows)
private def box27686_20_gram1437_run32 : Option (Grid 12) := box27686_20_gram1437_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1437_run32_eq : (box27686_20_gram1437_run0.bind (run row27686Orientation.signs 12 0x8576867587a385a375a3a382763263718261321086b963b9)) = box27686_20_gram1437_run32 := by decide +kernel

private theorem box27686_20_gram1437_run : box27686_20_gram1436_left.bind (run row27686Orientation.signs 44 0x8576867587a385a375a3a382763263718261321086b963b996b8b39898b6967197318621762198409140617582a38573a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031) = box27686_20_gram1437_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x8576867587a385a375a3a382763263718261321086b963b996b8b39898b6967197318621762198409140617582a38573a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031 box27686_20_gram1437_run0_eq (box27686_20_gram1437_run32_eq)

def box27686_20_gram1437 : Tree 12 := .close 44 0x8576867587a385a375a3a382763263718261321086b963b996b8b39898b6967197318621762198409140617582a38573a27382738173217380739143904382a1403176212130321084a743a787a32173a371537143717031
private theorem box27686_20_gram1437_checked : box27686_20_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1436_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1437_run (by decide +kernel)

private def box27686_20_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1436_right.bind (run row27686Orientation.signs 32 0x76327681321086b963b996b8b39898b69671973186217621984091406375617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031))).map Grid.toRows)
private def box27686_20_gram1438_run0 : Option (Grid 12) := box27686_20_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1438_run0_eq : (box27686_20_gram1436_right.bind (run row27686Orientation.signs 32 0x76327681321086b963b996b8b39898b69671973186217621984091406375617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031)) = box27686_20_gram1438_run0 := by decide +kernel

private def box27686_20_gram1438_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1438_run0.bind (run row27686Orientation.signs 1 0x7632))).map Grid.toRows)
private def box27686_20_gram1438_run32 : Option (Grid 12) := box27686_20_gram1438_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1438_run32_eq : (box27686_20_gram1438_run0.bind (run row27686Orientation.signs 1 0x7632)) = box27686_20_gram1438_run32 := by decide +kernel

private theorem box27686_20_gram1438_run : box27686_20_gram1436_right.bind (run row27686Orientation.signs 33 0x76327681321086b963b996b8b39898b69671973186217621984091406375617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031) = box27686_20_gram1438_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x76327681321086b963b996b8b39898b69671973186217621984091406375617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031 box27686_20_gram1438_run0_eq (box27686_20_gram1438_run32_eq)

def box27686_20_gram1438 : Tree 12 := .close 33 0x76327681321086b963b996b8b39898b69671973186217621984091406375617582a3a2738273817321738073914382a140317621321084a743a787a32173a3717031
private theorem box27686_20_gram1438_checked : box27686_20_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1436_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1438_run (by decide +kernel)

def box27686_20_gram1436 : Tree 12 := .split 3 0x87a175a1a471 3 7 (47287139656823) box27686_20_gram1437 box27686_20_gram1438
private theorem box27686_20_gram1436_checked : box27686_20_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1434_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1436_run box27686_20_gram1436_left_eq box27686_20_gram1436_right_eq box27686_20_gram1437_checked box27686_20_gram1438_checked

def box27686_20_gram1434 : Tree 12 := .split 10 0x97319140403187a39143a072a371437170317621 1 10 (127298699148774) box27686_20_gram1435 box27686_20_gram1436
private theorem box27686_20_gram1434_checked : box27686_20_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1433_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1434_run box27686_20_gram1434_left_eq box27686_20_gram1434_right_eq box27686_20_gram1435_checked box27686_20_gram1436_checked

private def box27686_20_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1433_right.bind (run row27686Orientation.signs 19 0xa273703276212130321064a56175762121303210217321303210217375a1547143717031a621))).map Grid.toRows)
private def box27686_20_gram1439_run0 : Option (Grid 12) := box27686_20_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1439_run0_eq : (box27686_20_gram1433_right.bind (run row27686Orientation.signs 19 0xa273703276212130321064a56175762121303210217321303210217375a1547143717031a621)) = box27686_20_gram1439_run0 := by decide +kernel

private theorem box27686_20_gram1439_run : box27686_20_gram1433_right.bind (run row27686Orientation.signs 19 0xa273703276212130321064a56175762121303210217321303210217375a1547143717031a621) = box27686_20_gram1439_run0 :=
  box27686_20_gram1439_run0_eq

private def box27686_20_gram1439_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1439_run0 0 0 1 10 (127298699148774) false).map Grid.toRows)
private def box27686_20_gram1439_left : Option (Grid 12) := box27686_20_gram1439_leftRows.map Grid.ofRows
private theorem box27686_20_gram1439_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1439_run0 0 0 1 10 (127298699148774) false = box27686_20_gram1439_left := by decide +kernel

private def box27686_20_gram1439_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1439_run0 0 0 1 10 (127298699148774) true).map Grid.toRows)
private def box27686_20_gram1439_right : Option (Grid 12) := box27686_20_gram1439_rightRows.map Grid.ofRows
private theorem box27686_20_gram1439_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1439_run0 0 0 1 10 (127298699148774) true = box27686_20_gram1439_right := by decide +kernel

private def box27686_20_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1439_left.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b68621984096b898b6817384a287a186718261862198409640647582a3827352738173807364715371423140317621602184a743a7617587a3a27387a175a164a154a1a471a371a621))).map Grid.toRows)
private def box27686_20_gram1440_run0 : Option (Grid 12) := box27686_20_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1440_run0_eq : (box27686_20_gram1439_left.bind (run row27686Orientation.signs 32 0x536263b996b8b39898b68621984096b898b6817384a287a186718261862198409640647582a3827352738173807364715371423140317621602184a743a7617587a3a27387a175a164a154a1a471a371a621)) = box27686_20_gram1440_run0 := by decide +kernel

private def box27686_20_gram1440_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1440_run0.bind (run row27686Orientation.signs 9 0x536263b996b8b39898b68621984096b898b6))).map Grid.toRows)
private def box27686_20_gram1440_run32 : Option (Grid 12) := box27686_20_gram1440_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1440_run32_eq : (box27686_20_gram1440_run0.bind (run row27686Orientation.signs 9 0x536263b996b8b39898b68621984096b898b6)) = box27686_20_gram1440_run32 := by decide +kernel

private theorem box27686_20_gram1440_run : box27686_20_gram1439_left.bind (run row27686Orientation.signs 41 0x536263b996b8b39898b68621984096b898b6817384a287a186718261862198409640647582a3827352738173807364715371423140317621602184a743a7617587a3a27387a175a164a154a1a471a371a621) = box27686_20_gram1440_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x536263b996b8b39898b68621984096b898b6817384a287a186718261862198409640647582a3827352738173807364715371423140317621602184a743a7617587a3a27387a175a164a154a1a471a371a621 box27686_20_gram1440_run0_eq (box27686_20_gram1440_run32_eq)

def box27686_20_gram1440 : Tree 12 := .close 41 0x536263b996b8b39898b68621984096b898b6817384a287a186718261862198409640647582a3827352738173807364715371423140317621602184a743a7617587a3a27387a175a164a154a1a471a371a621
private theorem box27686_20_gram1440_checked : box27686_20_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1439_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1440_run (by decide +kernel)

private def box27686_20_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1439_right.bind (run row27686Orientation.signs 10 0x9143403143a787a175a164a154a1a471a371a621))).map Grid.toRows)
private def box27686_20_gram1441_run0 : Option (Grid 12) := box27686_20_gram1441_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1441_run0_eq : (box27686_20_gram1439_right.bind (run row27686Orientation.signs 10 0x9143403143a787a175a164a154a1a471a371a621)) = box27686_20_gram1441_run0 := by decide +kernel

private theorem box27686_20_gram1441_run : box27686_20_gram1439_right.bind (run row27686Orientation.signs 10 0x9143403143a787a175a164a154a1a471a371a621) = box27686_20_gram1441_run0 :=
  box27686_20_gram1441_run0_eq

private def box27686_20_gram1441_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1441_run0 0 0 3 7 (47287139656823) false).map Grid.toRows)
private def box27686_20_gram1441_left : Option (Grid 12) := box27686_20_gram1441_leftRows.map Grid.ofRows
private theorem box27686_20_gram1441_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1441_run0 0 0 3 7 (47287139656823) false = box27686_20_gram1441_left := by decide +kernel

private def box27686_20_gram1441_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1441_run0 0 0 3 7 (47287139656823) true).map Grid.toRows)
private def box27686_20_gram1441_right : Option (Grid 12) := box27686_20_gram1441_rightRows.map Grid.ofRows
private theorem box27686_20_gram1441_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1441_run0 0 0 3 7 (47287139656823) true = box27686_20_gram1441_right := by decide +kernel

private def box27686_20_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1441_left.bind (run row27686Orientation.signs 32 0xb17661a5b764b493b193b781b371a6217621914021303210b17661a5647590a3b193b783a273817387a1b781b381a6217621a940914021303210b176617575a390a3b193a27381739143a072b162537140317621a9402130321043a76175b79487a375a3b7832173a0737032a371537197317031))).map Grid.toRows)
private def box27686_20_gram1442_run0 : Option (Grid 12) := box27686_20_gram1442_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1442_run0_eq : (box27686_20_gram1441_left.bind (run row27686Orientation.signs 32 0xb17661a5b764b493b193b781b371a6217621914021303210b17661a5647590a3b193b783a273817387a1b781b381a6217621a940914021303210b176617575a390a3b193a27381739143a072b162537140317621a9402130321043a76175b79487a375a3b7832173a0737032a371537197317031)) = box27686_20_gram1442_run0 := by decide +kernel

private def box27686_20_gram1442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1442_run0.bind (run row27686Orientation.signs 26 0xb17661a5b764b493b193b781b371a6217621914021303210b17661a5647590a3b193b783a273817387a1b781b381a6217621a940))).map Grid.toRows)
private def box27686_20_gram1442_run32 : Option (Grid 12) := box27686_20_gram1442_run32Rows.map Grid.ofRows
private theorem box27686_20_gram1442_run32_eq : (box27686_20_gram1442_run0.bind (run row27686Orientation.signs 26 0xb17661a5b764b493b193b781b371a6217621914021303210b17661a5647590a3b193b783a273817387a1b781b381a6217621a940)) = box27686_20_gram1442_run32 := by decide +kernel

private theorem box27686_20_gram1442_run : box27686_20_gram1441_left.bind (run row27686Orientation.signs 58 0xb17661a5b764b493b193b781b371a6217621914021303210b17661a5647590a3b193b783a273817387a1b781b381a6217621a940914021303210b176617575a390a3b193a27381739143a072b162537140317621a9402130321043a76175b79487a375a3b7832173a0737032a371537197317031) = box27686_20_gram1442_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xb17661a5b764b493b193b781b371a6217621914021303210b17661a5647590a3b193b783a273817387a1b781b381a6217621a940914021303210b176617575a390a3b193a27381739143a072b162537140317621a9402130321043a76175b79487a375a3b7832173a0737032a371537197317031 box27686_20_gram1442_run0_eq (box27686_20_gram1442_run32_eq)

def box27686_20_gram1442 : Tree 12 := .close 58 0xb17661a5b764b493b193b781b371a6217621914021303210b17661a5647590a3b193b783a273817387a1b781b381a6217621a940914021303210b176617575a390a3b193a27381739143a072b162537140317621a9402130321043a76175b79487a375a3b7832173a0737032a371537197317031
private theorem box27686_20_gram1442_checked : box27686_20_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1441_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1442_run (by decide +kernel)

private def box27686_20_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1441_right.bind (run row27686Orientation.signs 15 0x6175957482738173b1625341973176212130321043a787a32173a3714371))).map Grid.toRows)
private def box27686_20_gram1443_run0 : Option (Grid 12) := box27686_20_gram1443_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1443_run0_eq : (box27686_20_gram1441_right.bind (run row27686Orientation.signs 15 0x6175957482738173b1625341973176212130321043a787a32173a3714371)) = box27686_20_gram1443_run0 := by decide +kernel

private theorem box27686_20_gram1443_run : box27686_20_gram1441_right.bind (run row27686Orientation.signs 15 0x6175957482738173b1625341973176212130321043a787a32173a3714371) = box27686_20_gram1443_run0 :=
  box27686_20_gram1443_run0_eq

private def box27686_20_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1443_run0 0 0 1 7 (-30132632654784) false).map Grid.toRows)
private def box27686_20_gram1443_left : Option (Grid 12) := box27686_20_gram1443_leftRows.map Grid.ofRows
private theorem box27686_20_gram1443_left_eq : splitChild? row27686Orientation.signs box27686_20_gram1443_run0 0 0 1 7 (-30132632654784) false = box27686_20_gram1443_left := by decide +kernel

private def box27686_20_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_20_gram1443_run0 0 0 1 7 (-30132632654784) true).map Grid.toRows)
private def box27686_20_gram1443_right : Option (Grid 12) := box27686_20_gram1443_rightRows.map Grid.ofRows
private theorem box27686_20_gram1443_right_eq : splitChild? row27686Orientation.signs box27686_20_gram1443_run0 0 0 1 7 (-30132632654784) true = box27686_20_gram1443_right := by decide +kernel

private def box27686_20_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1443_left.bind (run row27686Orientation.signs 18 0x96b898b698a2967197318621762192a0a94082a3a2732173a07391439043a072a3714371))).map Grid.toRows)
private def box27686_20_gram1444_run0 : Option (Grid 12) := box27686_20_gram1444_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1444_run0_eq : (box27686_20_gram1443_left.bind (run row27686Orientation.signs 18 0x96b898b698a2967197318621762192a0a94082a3a2732173a07391439043a072a3714371)) = box27686_20_gram1444_run0 := by decide +kernel

private theorem box27686_20_gram1444_run : box27686_20_gram1443_left.bind (run row27686Orientation.signs 18 0x96b898b698a2967197318621762192a0a94082a3a2732173a07391439043a072a3714371) = box27686_20_gram1444_run0 :=
  box27686_20_gram1444_run0_eq

def box27686_20_gram1444 : Tree 12 := .close 18 0x96b898b698a2967197318621762192a0a94082a3a2732173a07391439043a072a3714371
private theorem box27686_20_gram1444_checked : box27686_20_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1443_left = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1444_run (by decide +kernel)

private def box27686_20_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_20_gram1443_right.bind (run row27686Orientation.signs 25 0xb193b173b763b791b781b38163719731b1766175b79475a3b193b783817397539543914387a175a15471a371537143717621))).map Grid.toRows)
private def box27686_20_gram1445_run0 : Option (Grid 12) := box27686_20_gram1445_run0Rows.map Grid.ofRows
private theorem box27686_20_gram1445_run0_eq : (box27686_20_gram1443_right.bind (run row27686Orientation.signs 25 0xb193b173b763b791b781b38163719731b1766175b79475a3b193b783817397539543914387a175a15471a371537143717621)) = box27686_20_gram1445_run0 := by decide +kernel

private theorem box27686_20_gram1445_run : box27686_20_gram1443_right.bind (run row27686Orientation.signs 25 0xb193b173b763b791b781b38163719731b1766175b79475a3b193b783817397539543914387a175a15471a371537143717621) = box27686_20_gram1445_run0 :=
  box27686_20_gram1445_run0_eq

def box27686_20_gram1445 : Tree 12 := .close 25 0xb193b173b763b791b781b38163719731b1766175b79475a3b193b783817397539543914387a175a15471a371537143717621
private theorem box27686_20_gram1445_checked : box27686_20_gram1445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1443_right = true :=
  Tree.checkToFrom_close_eq box27686_20_gram1445_run (by decide +kernel)

def box27686_20_gram1443 : Tree 12 := .split 15 0x6175957482738173b1625341973176212130321043a787a32173a3714371 1 7 (-30132632654784) box27686_20_gram1444 box27686_20_gram1445
private theorem box27686_20_gram1443_checked : box27686_20_gram1443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1441_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1443_run box27686_20_gram1443_left_eq box27686_20_gram1443_right_eq box27686_20_gram1444_checked box27686_20_gram1445_checked

def box27686_20_gram1441 : Tree 12 := .split 10 0x9143403143a787a175a164a154a1a471a371a621 3 7 (47287139656823) box27686_20_gram1442 box27686_20_gram1443
private theorem box27686_20_gram1441_checked : box27686_20_gram1441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1439_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1441_run box27686_20_gram1441_left_eq box27686_20_gram1441_right_eq box27686_20_gram1442_checked box27686_20_gram1443_checked

def box27686_20_gram1439 : Tree 12 := .split 19 0xa273703276212130321064a56175762121303210217321303210217375a1547143717031a621 1 10 (127298699148774) box27686_20_gram1440 box27686_20_gram1441
private theorem box27686_20_gram1439_checked : box27686_20_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1433_right = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1439_run box27686_20_gram1439_left_eq box27686_20_gram1439_right_eq box27686_20_gram1440_checked box27686_20_gram1441_checked

def box27686_20_gram1433 : Tree 12 := .split 36 0x61a5a6212130321061a5a2732173a6212130321061a5a273a6212130321061a5a62161a52173a621a2732130321061a52173a65363522130321043a75273217376536372a3715371 1 7 (-35859546445317) box27686_20_gram1434 box27686_20_gram1439
theorem box27686_20_gram1433_checked : box27686_20_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_20_gram1432_left = true :=
  Tree.checkToFrom_split_eq box27686_20_gram1433_run box27686_20_gram1433_left_eq box27686_20_gram1433_right_eq box27686_20_gram1434_checked box27686_20_gram1439_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
