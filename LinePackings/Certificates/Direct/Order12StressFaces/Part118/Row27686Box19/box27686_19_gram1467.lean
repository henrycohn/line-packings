module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1425_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531))).map Grid.toRows)
private def box27686_19_gram1467_run0 : Option (Grid 12) := box27686_19_gram1467_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1467_run0_eq : (box27686_19_gram1425_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531)) = box27686_19_gram1467_run0 := by decide +kernel

private theorem box27686_19_gram1467_run : box27686_19_gram1425_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531) = box27686_19_gram1467_run0 :=
  box27686_19_gram1467_run0_eq

private def box27686_19_gram1467_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1467_run0 0 0 1 7 (-92719166090921) false).map Grid.toRows)
private def box27686_19_gram1467_left : Option (Grid 12) := box27686_19_gram1467_leftRows.map Grid.ofRows
private theorem box27686_19_gram1467_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1467_run0 0 0 1 7 (-92719166090921) false = box27686_19_gram1467_left := by decide +kernel

private def box27686_19_gram1467_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1467_run0 0 0 1 7 (-92719166090921) true).map Grid.toRows)
private def box27686_19_gram1467_right : Option (Grid 12) := box27686_19_gram1467_rightRows.map Grid.ofRows
private theorem box27686_19_gram1467_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1467_run0 0 0 1 7 (-92719166090921) true = box27686_19_gram1467_right := by decide +kernel

private def box27686_19_gram1468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1467_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_19_gram1468_run0 : Option (Grid 12) := box27686_19_gram1468_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1468_run0_eq : (box27686_19_gram1467_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_19_gram1468_run0 := by decide +kernel

private theorem box27686_19_gram1468_run : box27686_19_gram1467_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_19_gram1468_run0 :=
  box27686_19_gram1468_run0_eq

def box27686_19_gram1468 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_19_gram1468_checked : box27686_19_gram1468.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1467_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1468_run (by decide +kernel)

private def box27686_19_gram1469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1467_right.bind (run row27686Orientation.signs 2 0x97318731))).map Grid.toRows)
private def box27686_19_gram1469_run0 : Option (Grid 12) := box27686_19_gram1469_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1469_run0_eq : (box27686_19_gram1467_right.bind (run row27686Orientation.signs 2 0x97318731)) = box27686_19_gram1469_run0 := by decide +kernel

private theorem box27686_19_gram1469_run : box27686_19_gram1467_right.bind (run row27686Orientation.signs 2 0x97318731) = box27686_19_gram1469_run0 :=
  box27686_19_gram1469_run0_eq

private def box27686_19_gram1469_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1469_run0 0 0 1 10 (138624396537688) false).map Grid.toRows)
private def box27686_19_gram1469_left : Option (Grid 12) := box27686_19_gram1469_leftRows.map Grid.ofRows
private theorem box27686_19_gram1469_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1469_run0 0 0 1 10 (138624396537688) false = box27686_19_gram1469_left := by decide +kernel

private def box27686_19_gram1469_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1469_run0 0 0 1 10 (138624396537688) true).map Grid.toRows)
private def box27686_19_gram1469_right : Option (Grid 12) := box27686_19_gram1469_rightRows.map Grid.ofRows
private theorem box27686_19_gram1469_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1469_run0 0 0 1 10 (138624396537688) true = box27686_19_gram1469_right := by decide +kernel

private def box27686_19_gram1470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1469_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471))).map Grid.toRows)
private def box27686_19_gram1470_run0 : Option (Grid 12) := box27686_19_gram1470_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1470_run0_eq : (box27686_19_gram1469_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471)) = box27686_19_gram1470_run0 := by decide +kernel

private theorem box27686_19_gram1470_run : box27686_19_gram1469_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471) = box27686_19_gram1470_run0 :=
  box27686_19_gram1470_run0_eq

private def box27686_19_gram1470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1470_run0 0 0 3 7 (100432137046965) false).map Grid.toRows)
private def box27686_19_gram1470_left : Option (Grid 12) := box27686_19_gram1470_leftRows.map Grid.ofRows
private theorem box27686_19_gram1470_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1470_run0 0 0 3 7 (100432137046965) false = box27686_19_gram1470_left := by decide +kernel

private def box27686_19_gram1470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1470_run0 0 0 3 7 (100432137046965) true).map Grid.toRows)
private def box27686_19_gram1470_right : Option (Grid 12) := box27686_19_gram1470_rightRows.map Grid.ofRows
private theorem box27686_19_gram1470_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1470_run0 0 0 3 7 (100432137046965) true = box27686_19_gram1470_right := by decide +kernel

private def box27686_19_gram1471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1470_left.bind (run row27686Orientation.signs 24 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_19_gram1471_run0 : Option (Grid 12) := box27686_19_gram1471_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1471_run0_eq : (box27686_19_gram1470_left.bind (run row27686Orientation.signs 24 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031)) = box27686_19_gram1471_run0 := by decide +kernel

private theorem box27686_19_gram1471_run : box27686_19_gram1470_left.bind (run row27686Orientation.signs 24 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031) = box27686_19_gram1471_run0 :=
  box27686_19_gram1471_run0_eq

private def box27686_19_gram1471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1471_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1471_left : Option (Grid 12) := box27686_19_gram1471_leftRows.map Grid.ofRows
private theorem box27686_19_gram1471_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1471_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1471_left := by decide +kernel

private def box27686_19_gram1471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1471_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1471_right : Option (Grid 12) := box27686_19_gram1471_rightRows.map Grid.ofRows
private theorem box27686_19_gram1471_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1471_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1471_right := by decide +kernel

private def box27686_19_gram1472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1471_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_19_gram1472_run0 : Option (Grid 12) := box27686_19_gram1472_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1472_run0_eq : (box27686_19_gram1471_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_19_gram1472_run0 := by decide +kernel

private theorem box27686_19_gram1472_run : box27686_19_gram1471_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_19_gram1472_run0 :=
  box27686_19_gram1472_run0_eq

def box27686_19_gram1472 : Tree 12 := .close 2 0xa1757531
private theorem box27686_19_gram1472_checked : box27686_19_gram1472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1471_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1472_run (by decide +kernel)

private def box27686_19_gram1473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1471_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762182a0984096b861a58273807376538741a621862187a084a082a09840632061a5827380738741a621602187a084a097409540807361529571a271403187a02130849381935273a073807391434351503187a0327098409740a3758073547153717051403187a084a0807375a1a471a3714371703187a0))).map Grid.toRows)
private def box27686_19_gram1473_run0 : Option (Grid 12) := box27686_19_gram1473_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1473_run0_eq : (box27686_19_gram1471_right.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762182a0984096b861a58273807376538741a621862187a084a082a09840632061a5827380738741a621602187a084a097409540807361529571a271403187a02130849381935273a073807391434351503187a0327098409740a3758073547153717051403187a084a0807375a1a471a3714371703187a0)) = box27686_19_gram1473_run0 := by decide +kernel

private def box27686_19_gram1473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1473_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762182a0984096b861a58273807376538741a621862187a084a082a09840632061a5827380738741a621602187a084a09740954080736152))).map Grid.toRows)
private def box27686_19_gram1473_run32 : Option (Grid 12) := box27686_19_gram1473_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1473_run32_eq : (box27686_19_gram1473_run0.bind (run row27686Orientation.signs 32 0x63b996b8b39898b69675637596718621762182a0984096b861a58273807376538741a621862187a084a082a09840632061a5827380738741a621602187a084a09740954080736152)) = box27686_19_gram1473_run32 := by decide +kernel

private def box27686_19_gram1473_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1473_run32.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6))).map Grid.toRows)
private def box27686_19_gram1473_run64 : Option (Grid 12) := box27686_19_gram1473_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1473_run64_eq : (box27686_19_gram1473_run32.bind (run row27686Orientation.signs 4 0x63b996b8b39898b6)) = box27686_19_gram1473_run64 := by decide +kernel

private theorem box27686_19_gram1473_run : box27686_19_gram1471_right.bind (run row27686Orientation.signs 68 0x63b996b8b39898b69675637596718621762182a0984096b861a58273807376538741a621862187a084a082a09840632061a5827380738741a621602187a084a097409540807361529571a271403187a02130849381935273a073807391434351503187a0327098409740a3758073547153717051403187a084a0807375a1a471a3714371703187a0) = box27686_19_gram1473_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x63b996b8b39898b69675637596718621762182a0984096b861a58273807376538741a621862187a084a082a09840632061a5827380738741a621602187a084a097409540807361529571a271403187a02130849381935273a073807391434351503187a0327098409740a3758073547153717051403187a084a0807375a1a471a3714371703187a0 box27686_19_gram1473_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x63b996b8b39898b69675637596718621762182a0984096b861a58273807376538741a621862187a084a082a09840632061a5827380738741a621602187a084a09740954080736152 box27686_19_gram1473_run32_eq (box27686_19_gram1473_run64_eq))

def box27686_19_gram1473 : Tree 12 := .close 68 0x63b996b8b39898b69675637596718621762182a0984096b861a58273807376538741a621862187a084a082a09840632061a5827380738741a621602187a084a097409540807361529571a271403187a02130849381935273a073807391434351503187a0327098409740a3758073547153717051403187a084a0807375a1a471a3714371703187a0
private theorem box27686_19_gram1473_checked : box27686_19_gram1473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1471_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1473_run (by decide +kernel)

def box27686_19_gram1471 : Tree 12 := .split 24 0x807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0807387a0a0738073a3717031 1 7 (-81242858479229) box27686_19_gram1472 box27686_19_gram1473
private theorem box27686_19_gram1471_checked : box27686_19_gram1471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1470_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1471_run box27686_19_gram1471_left_eq box27686_19_gram1471_right_eq box27686_19_gram1472_checked box27686_19_gram1473_checked

private def box27686_19_gram1474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1470_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_19_gram1474_run0 : Option (Grid 12) := box27686_19_gram1474_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1474_run0_eq : (box27686_19_gram1470_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_19_gram1474_run0 := by decide +kernel

private theorem box27686_19_gram1474_run : box27686_19_gram1470_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_19_gram1474_run0 :=
  box27686_19_gram1474_run0_eq

def box27686_19_gram1474 : Tree 12 := .close 2 0x71a57531
private theorem box27686_19_gram1474_checked : box27686_19_gram1474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1470_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1474_run (by decide +kernel)

def box27686_19_gram1470 : Tree 12 := .split 7 0xa05150735371705184a775a1a471 3 7 (100432137046965) box27686_19_gram1471 box27686_19_gram1474
private theorem box27686_19_gram1470_checked : box27686_19_gram1470.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1469_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1470_run box27686_19_gram1470_left_eq box27686_19_gram1470_right_eq box27686_19_gram1471_checked box27686_19_gram1474_checked

private def box27686_19_gram1475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1469_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_19_gram1475_run0 : Option (Grid 12) := box27686_19_gram1475_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1475_run0_eq : (box27686_19_gram1469_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_19_gram1475_run0 := by decide +kernel

private theorem box27686_19_gram1475_run : box27686_19_gram1469_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_19_gram1475_run0 :=
  box27686_19_gram1475_run0_eq

def box27686_19_gram1475 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_19_gram1475_checked : box27686_19_gram1475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1469_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1475_run (by decide +kernel)

def box27686_19_gram1469 : Tree 12 := .split 2 0x97318731 1 10 (138624396537688) box27686_19_gram1470 box27686_19_gram1475
private theorem box27686_19_gram1469_checked : box27686_19_gram1469.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1467_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1469_run box27686_19_gram1469_left_eq box27686_19_gram1469_right_eq box27686_19_gram1470_checked box27686_19_gram1475_checked

def box27686_19_gram1467 : Tree 12 := .split 5 0xa2733210213032717531 1 7 (-92719166090921) box27686_19_gram1468 box27686_19_gram1469
theorem box27686_19_gram1467_checked : box27686_19_gram1467.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1425_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1467_run box27686_19_gram1467_left_eq box27686_19_gram1467_right_eq box27686_19_gram1468_checked box27686_19_gram1469_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
