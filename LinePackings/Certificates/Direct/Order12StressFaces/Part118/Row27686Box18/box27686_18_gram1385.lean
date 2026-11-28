module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box18.Bounds

/-! # Gram checks for row 27686 on coherence interval 18

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_18_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1343_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531))).map Grid.toRows)
private def box27686_18_gram1385_run0 : Option (Grid 12) := box27686_18_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1385_run0_eq : (box27686_18_gram1343_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531)) = box27686_18_gram1385_run0 := by decide +kernel

private theorem box27686_18_gram1385_run : box27686_18_gram1343_right.bind (run row27686Orientation.signs 5 0xa2733210213032717531) = box27686_18_gram1385_run0 :=
  box27686_18_gram1385_run0_eq

private def box27686_18_gram1385_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1385_run0 0 0 1 7 (-92309950884087) false).map Grid.toRows)
private def box27686_18_gram1385_left : Option (Grid 12) := box27686_18_gram1385_leftRows.map Grid.ofRows
private theorem box27686_18_gram1385_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1385_run0 0 0 1 7 (-92309950884087) false = box27686_18_gram1385_left := by decide +kernel

private def box27686_18_gram1385_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1385_run0 0 0 1 7 (-92309950884087) true).map Grid.toRows)
private def box27686_18_gram1385_right : Option (Grid 12) := box27686_18_gram1385_rightRows.map Grid.ofRows
private theorem box27686_18_gram1385_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1385_run0 0 0 1 7 (-92309950884087) true = box27686_18_gram1385_right := by decide +kernel

private def box27686_18_gram1386_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1385_left.bind (run row27686Orientation.signs 3 0xa17575a17531))).map Grid.toRows)
private def box27686_18_gram1386_run0 : Option (Grid 12) := box27686_18_gram1386_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1386_run0_eq : (box27686_18_gram1385_left.bind (run row27686Orientation.signs 3 0xa17575a17531)) = box27686_18_gram1386_run0 := by decide +kernel

private theorem box27686_18_gram1386_run : box27686_18_gram1385_left.bind (run row27686Orientation.signs 3 0xa17575a17531) = box27686_18_gram1386_run0 :=
  box27686_18_gram1386_run0_eq

def box27686_18_gram1386 : Tree 12 := .close 3 0xa17575a17531
private theorem box27686_18_gram1386_checked : box27686_18_gram1386.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1385_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1386_run (by decide +kernel)

private def box27686_18_gram1387_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1385_right.bind (run row27686Orientation.signs 2 0x97318731))).map Grid.toRows)
private def box27686_18_gram1387_run0 : Option (Grid 12) := box27686_18_gram1387_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1387_run0_eq : (box27686_18_gram1385_right.bind (run row27686Orientation.signs 2 0x97318731)) = box27686_18_gram1387_run0 := by decide +kernel

private theorem box27686_18_gram1387_run : box27686_18_gram1385_right.bind (run row27686Orientation.signs 2 0x97318731) = box27686_18_gram1387_run0 :=
  box27686_18_gram1387_run0_eq

private def box27686_18_gram1387_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1387_run0 0 0 1 10 (138304980232201) false).map Grid.toRows)
private def box27686_18_gram1387_left : Option (Grid 12) := box27686_18_gram1387_leftRows.map Grid.ofRows
private theorem box27686_18_gram1387_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1387_run0 0 0 1 10 (138304980232201) false = box27686_18_gram1387_left := by decide +kernel

private def box27686_18_gram1387_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1387_run0 0 0 1 10 (138304980232201) true).map Grid.toRows)
private def box27686_18_gram1387_right : Option (Grid 12) := box27686_18_gram1387_rightRows.map Grid.ofRows
private theorem box27686_18_gram1387_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1387_run0 0 0 1 10 (138304980232201) true = box27686_18_gram1387_right := by decide +kernel

private def box27686_18_gram1388_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1387_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471))).map Grid.toRows)
private def box27686_18_gram1388_run0 : Option (Grid 12) := box27686_18_gram1388_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1388_run0_eq : (box27686_18_gram1387_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471)) = box27686_18_gram1388_run0 := by decide +kernel

private theorem box27686_18_gram1388_run : box27686_18_gram1387_left.bind (run row27686Orientation.signs 7 0xa05150735371705184a775a1a471) = box27686_18_gram1388_run0 :=
  box27686_18_gram1388_run0_eq

private def box27686_18_gram1388_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1388_run0 0 0 3 7 (100117796505132) false).map Grid.toRows)
private def box27686_18_gram1388_left : Option (Grid 12) := box27686_18_gram1388_leftRows.map Grid.ofRows
private theorem box27686_18_gram1388_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1388_run0 0 0 3 7 (100117796505132) false = box27686_18_gram1388_left := by decide +kernel

private def box27686_18_gram1388_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1388_run0 0 0 3 7 (100117796505132) true).map Grid.toRows)
private def box27686_18_gram1388_right : Option (Grid 12) := box27686_18_gram1388_rightRows.map Grid.ofRows
private theorem box27686_18_gram1388_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1388_run0 0 0 3 7 (100117796505132) true = box27686_18_gram1388_right := by decide +kernel

private def box27686_18_gram1389_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1388_left.bind (run row27686Orientation.signs 6 0x807387a0a0738073a3717031))).map Grid.toRows)
private def box27686_18_gram1389_run0 : Option (Grid 12) := box27686_18_gram1389_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1389_run0_eq : (box27686_18_gram1388_left.bind (run row27686Orientation.signs 6 0x807387a0a0738073a3717031)) = box27686_18_gram1389_run0 := by decide +kernel

private theorem box27686_18_gram1389_run : box27686_18_gram1388_left.bind (run row27686Orientation.signs 6 0x807387a0a0738073a3717031) = box27686_18_gram1389_run0 :=
  box27686_18_gram1389_run0_eq

private def box27686_18_gram1389_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1389_run0 0 0 1 7 (-80811193547058) false).map Grid.toRows)
private def box27686_18_gram1389_left : Option (Grid 12) := box27686_18_gram1389_leftRows.map Grid.ofRows
private theorem box27686_18_gram1389_left_eq : splitChild? row27686Orientation.signs box27686_18_gram1389_run0 0 0 1 7 (-80811193547058) false = box27686_18_gram1389_left := by decide +kernel

private def box27686_18_gram1389_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_18_gram1389_run0 0 0 1 7 (-80811193547058) true).map Grid.toRows)
private def box27686_18_gram1389_right : Option (Grid 12) := box27686_18_gram1389_rightRows.map Grid.ofRows
private theorem box27686_18_gram1389_right_eq : splitChild? row27686Orientation.signs box27686_18_gram1389_run0 0 0 1 7 (-80811193547058) true = box27686_18_gram1389_right := by decide +kernel

private def box27686_18_gram1390_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1389_left.bind (run row27686Orientation.signs 2 0xa1757531))).map Grid.toRows)
private def box27686_18_gram1390_run0 : Option (Grid 12) := box27686_18_gram1390_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1390_run0_eq : (box27686_18_gram1389_left.bind (run row27686Orientation.signs 2 0xa1757531)) = box27686_18_gram1390_run0 := by decide +kernel

private theorem box27686_18_gram1390_run : box27686_18_gram1389_left.bind (run row27686Orientation.signs 2 0xa1757531) = box27686_18_gram1390_run0 :=
  box27686_18_gram1390_run0_eq

def box27686_18_gram1390 : Tree 12 := .close 2 0xa1757531
private theorem box27686_18_gram1390_checked : box27686_18_gram1390.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1389_left = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1390_run (by decide +kernel)

private def box27686_18_gram1391_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1389_right.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b882a796a561a5807376538741a621862187a084a082a0a9809840632061a58073a62187a061a582738073a62187a084a097409540807361529571a2718741403187a084a02130849381935273a073807391434351503187a03270a94098409740a375a0738073547153717051403187a084a0807375a1a471a3714371703187a0))).map Grid.toRows)
private def box27686_18_gram1391_run0 : Option (Grid 12) := box27686_18_gram1391_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1391_run0_eq : (box27686_18_gram1389_right.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b882a796a561a5807376538741a621862187a084a082a0a9809840632061a58073a62187a061a582738073a62187a084a097409540807361529571a2718741403187a084a02130849381935273a073807391434351503187a03270a94098409740a375a0738073547153717051403187a084a0807375a1a471a3714371703187a0)) = box27686_18_gram1391_run0 := by decide +kernel

private def box27686_18_gram1391_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1391_run0.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b882a796a561a5807376538741a621862187a084a082a0a9809840632061a58073a62187a061a582738073a62187a084a097409540807361529571a27187414031))).map Grid.toRows)
private def box27686_18_gram1391_run32 : Option (Grid 12) := box27686_18_gram1391_run32Rows.map Grid.ofRows
private theorem box27686_18_gram1391_run32_eq : (box27686_18_gram1391_run0.bind (run row27686Orientation.signs 32 0x98b696758621762182a0984086b996b882a796a561a5807376538741a621862187a084a082a0a9809840632061a58073a62187a061a582738073a62187a084a097409540807361529571a27187414031)) = box27686_18_gram1391_run32 := by decide +kernel

private def box27686_18_gram1391_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1391_run32.bind (run row27686Orientation.signs 8 0x98b696758621762182a0984086b996b8))).map Grid.toRows)
private def box27686_18_gram1391_run64 : Option (Grid 12) := box27686_18_gram1391_run64Rows.map Grid.ofRows
private theorem box27686_18_gram1391_run64_eq : (box27686_18_gram1391_run32.bind (run row27686Orientation.signs 8 0x98b696758621762182a0984086b996b8)) = box27686_18_gram1391_run64 := by decide +kernel

private theorem box27686_18_gram1391_run : box27686_18_gram1389_right.bind (run row27686Orientation.signs 72 0x98b696758621762182a0984086b996b882a796a561a5807376538741a621862187a084a082a0a9809840632061a58073a62187a061a582738073a62187a084a097409540807361529571a2718741403187a084a02130849381935273a073807391434351503187a03270a94098409740a375a0738073547153717051403187a084a0807375a1a471a3714371703187a0) = box27686_18_gram1391_run64 :=
  run_from_eq row27686Orientation.signs 32 40 0x98b696758621762182a0984086b996b882a796a561a5807376538741a621862187a084a082a0a9809840632061a58073a62187a061a582738073a62187a084a097409540807361529571a2718741403187a084a02130849381935273a073807391434351503187a03270a94098409740a375a0738073547153717051403187a084a0807375a1a471a3714371703187a0 box27686_18_gram1391_run0_eq (run_from_eq row27686Orientation.signs 32 8 0x98b696758621762182a0984086b996b882a796a561a5807376538741a621862187a084a082a0a9809840632061a58073a62187a061a582738073a62187a084a097409540807361529571a27187414031 box27686_18_gram1391_run32_eq (box27686_18_gram1391_run64_eq))

def box27686_18_gram1391 : Tree 12 := .close 72 0x98b696758621762182a0984086b996b882a796a561a5807376538741a621862187a084a082a0a9809840632061a58073a62187a061a582738073a62187a084a097409540807361529571a2718741403187a084a02130849381935273a073807391434351503187a03270a94098409740a375a0738073547153717051403187a084a0807375a1a471a3714371703187a0
private theorem box27686_18_gram1391_checked : box27686_18_gram1391.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1389_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1391_run (by decide +kernel)

def box27686_18_gram1389 : Tree 12 := .split 6 0x807387a0a0738073a3717031 1 7 (-80811193547058) box27686_18_gram1390 box27686_18_gram1391
private theorem box27686_18_gram1389_checked : box27686_18_gram1389.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1388_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1389_run box27686_18_gram1389_left_eq box27686_18_gram1389_right_eq box27686_18_gram1390_checked box27686_18_gram1391_checked

private def box27686_18_gram1392_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1388_right.bind (run row27686Orientation.signs 2 0x71a57531))).map Grid.toRows)
private def box27686_18_gram1392_run0 : Option (Grid 12) := box27686_18_gram1392_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1392_run0_eq : (box27686_18_gram1388_right.bind (run row27686Orientation.signs 2 0x71a57531)) = box27686_18_gram1392_run0 := by decide +kernel

private theorem box27686_18_gram1392_run : box27686_18_gram1388_right.bind (run row27686Orientation.signs 2 0x71a57531) = box27686_18_gram1392_run0 :=
  box27686_18_gram1392_run0_eq

def box27686_18_gram1392 : Tree 12 := .close 2 0x71a57531
private theorem box27686_18_gram1392_checked : box27686_18_gram1392.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1388_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1392_run (by decide +kernel)

def box27686_18_gram1388 : Tree 12 := .split 7 0xa05150735371705184a775a1a471 3 7 (100117796505132) box27686_18_gram1389 box27686_18_gram1392
private theorem box27686_18_gram1388_checked : box27686_18_gram1388.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1387_left = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1388_run box27686_18_gram1388_left_eq box27686_18_gram1388_right_eq box27686_18_gram1389_checked box27686_18_gram1392_checked

private def box27686_18_gram1393_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_18_gram1387_right.bind (run row27686Orientation.signs 3 0x753171a575a1))).map Grid.toRows)
private def box27686_18_gram1393_run0 : Option (Grid 12) := box27686_18_gram1393_run0Rows.map Grid.ofRows
private theorem box27686_18_gram1393_run0_eq : (box27686_18_gram1387_right.bind (run row27686Orientation.signs 3 0x753171a575a1)) = box27686_18_gram1393_run0 := by decide +kernel

private theorem box27686_18_gram1393_run : box27686_18_gram1387_right.bind (run row27686Orientation.signs 3 0x753171a575a1) = box27686_18_gram1393_run0 :=
  box27686_18_gram1393_run0_eq

def box27686_18_gram1393 : Tree 12 := .close 3 0x753171a575a1
private theorem box27686_18_gram1393_checked : box27686_18_gram1393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1387_right = true :=
  Tree.checkToFrom_close_eq box27686_18_gram1393_run (by decide +kernel)

def box27686_18_gram1387 : Tree 12 := .split 2 0x97318731 1 10 (138304980232201) box27686_18_gram1388 box27686_18_gram1393
private theorem box27686_18_gram1387_checked : box27686_18_gram1387.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1385_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1387_run box27686_18_gram1387_left_eq box27686_18_gram1387_right_eq box27686_18_gram1388_checked box27686_18_gram1393_checked

def box27686_18_gram1385 : Tree 12 := .split 5 0xa2733210213032717531 1 7 (-92309950884087) box27686_18_gram1386 box27686_18_gram1387
theorem box27686_18_gram1385_checked : box27686_18_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_18_gram1343_right = true :=
  Tree.checkToFrom_split_eq box27686_18_gram1385_run box27686_18_gram1385_left_eq box27686_18_gram1385_right_eq box27686_18_gram1386_checked box27686_18_gram1387_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
