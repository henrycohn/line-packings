module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box02.Bounds

/-! # Gram checks for row 27686 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_2_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram470_left.bind (run row27686Orientation.signs 1 0x87a1))).map Grid.toRows)
private def box27686_2_gram471_run0 : Option (Grid 12) := box27686_2_gram471_run0Rows.map Grid.ofRows
private theorem box27686_2_gram471_run0_eq : (box27686_2_gram470_left.bind (run row27686Orientation.signs 1 0x87a1)) = box27686_2_gram471_run0 := by decide +kernel

private theorem box27686_2_gram471_run : box27686_2_gram470_left.bind (run row27686Orientation.signs 1 0x87a1) = box27686_2_gram471_run0 :=
  box27686_2_gram471_run0_eq

private def box27686_2_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram471_run0 0 0 3 7 (95169813882844) false).map Grid.toRows)
private def box27686_2_gram471_left : Option (Grid 12) := box27686_2_gram471_leftRows.map Grid.ofRows
private theorem box27686_2_gram471_left_eq : splitChild? row27686Orientation.signs box27686_2_gram471_run0 0 0 3 7 (95169813882844) false = box27686_2_gram471_left := by decide +kernel

private def box27686_2_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram471_run0 0 0 3 7 (95169813882844) true).map Grid.toRows)
private def box27686_2_gram471_right : Option (Grid 12) := box27686_2_gram471_rightRows.map Grid.ofRows
private theorem box27686_2_gram471_right_eq : splitChild? row27686Orientation.signs box27686_2_gram471_run0 0 0 3 7 (95169813882844) true = box27686_2_gram471_right := by decide +kernel

private def box27686_2_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram471_left.bind (run row27686Orientation.signs 5 0x97833270983080737031))).map Grid.toRows)
private def box27686_2_gram472_run0 : Option (Grid 12) := box27686_2_gram472_run0Rows.map Grid.ofRows
private theorem box27686_2_gram472_run0_eq : (box27686_2_gram471_left.bind (run row27686Orientation.signs 5 0x97833270983080737031)) = box27686_2_gram472_run0 := by decide +kernel

private theorem box27686_2_gram472_run : box27686_2_gram471_left.bind (run row27686Orientation.signs 5 0x97833270983080737031) = box27686_2_gram472_run0 :=
  box27686_2_gram472_run0_eq

private def box27686_2_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram472_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram472_left : Option (Grid 12) := box27686_2_gram472_leftRows.map Grid.ofRows
private theorem box27686_2_gram472_left_eq : splitChild? row27686Orientation.signs box27686_2_gram472_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram472_left := by decide +kernel

private def box27686_2_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram472_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram472_right : Option (Grid 12) := box27686_2_gram472_rightRows.map Grid.ofRows
private theorem box27686_2_gram472_right_eq : splitChild? row27686Orientation.signs box27686_2_gram472_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram472_right := by decide +kernel

private def box27686_2_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram472_left.bind (run row27686Orientation.signs 32 0xa871874184909840719491748193978391838173807387a1408184718741903184909180917481939783984387a184a1987143719731403184a08490918043a791748173a073807387a1a471a3717031))).map Grid.toRows)
private def box27686_2_gram473_run0 : Option (Grid 12) := box27686_2_gram473_run0Rows.map Grid.ofRows
private theorem box27686_2_gram473_run0_eq : (box27686_2_gram472_left.bind (run row27686Orientation.signs 32 0xa871874184909840719491748193978391838173807387a1408184718741903184909180917481939783984387a184a1987143719731403184a08490918043a791748173a073807387a1a471a3717031)) = box27686_2_gram473_run0 := by decide +kernel

private def box27686_2_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram473_run0.bind (run row27686Orientation.signs 8 0xa8718741849098407194917481939783))).map Grid.toRows)
private def box27686_2_gram473_run32 : Option (Grid 12) := box27686_2_gram473_run32Rows.map Grid.ofRows
private theorem box27686_2_gram473_run32_eq : (box27686_2_gram473_run0.bind (run row27686Orientation.signs 8 0xa8718741849098407194917481939783)) = box27686_2_gram473_run32 := by decide +kernel

private theorem box27686_2_gram473_run : box27686_2_gram472_left.bind (run row27686Orientation.signs 40 0xa871874184909840719491748193978391838173807387a1408184718741903184909180917481939783984387a184a1987143719731403184a08490918043a791748173a073807387a1a471a3717031) = box27686_2_gram473_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0xa871874184909840719491748193978391838173807387a1408184718741903184909180917481939783984387a184a1987143719731403184a08490918043a791748173a073807387a1a471a3717031 box27686_2_gram473_run0_eq (box27686_2_gram473_run32_eq)

def box27686_2_gram473 : Tree 12 := .close 40 0xa871874184909840719491748193978391838173807387a1408184718741903184909180917481939783984387a184a1987143719731403184a08490918043a791748173a073807387a1a471a3717031
private theorem box27686_2_gram473_checked : box27686_2_gram473.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram472_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram473_run (by decide +kernel)

private def box27686_2_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram472_right.bind (run row27686Orientation.signs 15 0x3210765321306320321081732130607287a1537176513270217375a17031))).map Grid.toRows)
private def box27686_2_gram474_run0 : Option (Grid 12) := box27686_2_gram474_run0Rows.map Grid.ofRows
private theorem box27686_2_gram474_run0_eq : (box27686_2_gram472_right.bind (run row27686Orientation.signs 15 0x3210765321306320321081732130607287a1537176513270217375a17031)) = box27686_2_gram474_run0 := by decide +kernel

private theorem box27686_2_gram474_run : box27686_2_gram472_right.bind (run row27686Orientation.signs 15 0x3210765321306320321081732130607287a1537176513270217375a17031) = box27686_2_gram474_run0 :=
  box27686_2_gram474_run0_eq

private def box27686_2_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram474_run0 0 0 1 10 (73949891345037) false).map Grid.toRows)
private def box27686_2_gram474_left : Option (Grid 12) := box27686_2_gram474_leftRows.map Grid.ofRows
private theorem box27686_2_gram474_left_eq : splitChild? row27686Orientation.signs box27686_2_gram474_run0 0 0 1 10 (73949891345037) false = box27686_2_gram474_left := by decide +kernel

private def box27686_2_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram474_run0 0 0 1 10 (73949891345037) true).map Grid.toRows)
private def box27686_2_gram474_right : Option (Grid 12) := box27686_2_gram474_rightRows.map Grid.ofRows
private theorem box27686_2_gram474_right_eq : splitChild? row27686Orientation.signs box27686_2_gram474_run0 0 0 1 10 (73949891345037) true = box27686_2_gram474_right := by decide +kernel

private def box27686_2_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram474_left.bind (run row27686Orientation.signs 25 0x817661757653763263a886a5a6858173a6537653635287a1857153718620632085738273527381738073607287a175a1a371))).map Grid.toRows)
private def box27686_2_gram475_run0 : Option (Grid 12) := box27686_2_gram475_run0Rows.map Grid.ofRows
private theorem box27686_2_gram475_run0_eq : (box27686_2_gram474_left.bind (run row27686Orientation.signs 25 0x817661757653763263a886a5a6858173a6537653635287a1857153718620632085738273527381738073607287a175a1a371)) = box27686_2_gram475_run0 := by decide +kernel

private theorem box27686_2_gram475_run : box27686_2_gram474_left.bind (run row27686Orientation.signs 25 0x817661757653763263a886a5a6858173a6537653635287a1857153718620632085738273527381738073607287a175a1a371) = box27686_2_gram475_run0 :=
  box27686_2_gram475_run0_eq

def box27686_2_gram475 : Tree 12 := .close 25 0x817661757653763263a886a5a6858173a6537653635287a1857153718620632085738273527381738073607287a175a1a371
private theorem box27686_2_gram475_checked : box27686_2_gram475.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram474_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram475_run (by decide +kernel)

private def box27686_2_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram474_right.bind (run row27686Orientation.signs 29 0x8261213082103210218661a5a68586756175826586718571762161a585738273527381738073a6537653635287a153715273817387a175a1a371))).map Grid.toRows)
private def box27686_2_gram476_run0 : Option (Grid 12) := box27686_2_gram476_run0Rows.map Grid.ofRows
private theorem box27686_2_gram476_run0_eq : (box27686_2_gram474_right.bind (run row27686Orientation.signs 29 0x8261213082103210218661a5a68586756175826586718571762161a585738273527381738073a6537653635287a153715273817387a175a1a371)) = box27686_2_gram476_run0 := by decide +kernel

private theorem box27686_2_gram476_run : box27686_2_gram474_right.bind (run row27686Orientation.signs 29 0x8261213082103210218661a5a68586756175826586718571762161a585738273527381738073a6537653635287a153715273817387a175a1a371) = box27686_2_gram476_run0 :=
  box27686_2_gram476_run0_eq

def box27686_2_gram476 : Tree 12 := .close 29 0x8261213082103210218661a5a68586756175826586718571762161a585738273527381738073a6537653635287a153715273817387a175a1a371
private theorem box27686_2_gram476_checked : box27686_2_gram476.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram474_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram476_run (by decide +kernel)

def box27686_2_gram474 : Tree 12 := .split 15 0x3210765321306320321081732130607287a1537176513270217375a17031 1 10 (73949891345037) box27686_2_gram475 box27686_2_gram476
private theorem box27686_2_gram474_checked : box27686_2_gram474.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram472_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram474_run box27686_2_gram474_left_eq box27686_2_gram474_right_eq box27686_2_gram475_checked box27686_2_gram476_checked

def box27686_2_gram472 : Tree 12 := .split 5 0x97833270983080737031 1 7 (-26534565652720) box27686_2_gram473 box27686_2_gram474
private theorem box27686_2_gram472_checked : box27686_2_gram472.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram471_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram472_run box27686_2_gram472_left_eq box27686_2_gram472_right_eq box27686_2_gram473_checked box27686_2_gram474_checked

private def box27686_2_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram471_right.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_2_gram477_run0 : Option (Grid 12) := box27686_2_gram477_run0Rows.map Grid.ofRows
private theorem box27686_2_gram477_run0_eq : (box27686_2_gram471_right.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_2_gram477_run0 := by decide +kernel

private theorem box27686_2_gram477_run : box27686_2_gram471_right.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_2_gram477_run0 :=
  box27686_2_gram477_run0_eq

private def box27686_2_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram477_run0 0 0 1 7 (-26534565652720) false).map Grid.toRows)
private def box27686_2_gram477_left : Option (Grid 12) := box27686_2_gram477_leftRows.map Grid.ofRows
private theorem box27686_2_gram477_left_eq : splitChild? row27686Orientation.signs box27686_2_gram477_run0 0 0 1 7 (-26534565652720) false = box27686_2_gram477_left := by decide +kernel

private def box27686_2_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram477_run0 0 0 1 7 (-26534565652720) true).map Grid.toRows)
private def box27686_2_gram477_right : Option (Grid 12) := box27686_2_gram477_rightRows.map Grid.ofRows
private theorem box27686_2_gram477_right_eq : splitChild? row27686Orientation.signs box27686_2_gram477_run0 0 0 1 7 (-26534565652720) true = box27686_2_gram477_right := by decide +kernel

private def box27686_2_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram477_left.bind (run row27686Orientation.signs 32 0xa8718741849081938173807387a1408198718471974187419031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031))).map Grid.toRows)
private def box27686_2_gram478_run0 : Option (Grid 12) := box27686_2_gram478_run0Rows.map Grid.ofRows
private theorem box27686_2_gram478_run0_eq : (box27686_2_gram477_left.bind (run row27686Orientation.signs 32 0xa8718741849081938173807387a1408198718471974187419031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031)) = box27686_2_gram478_run0 := by decide +kernel

private def box27686_2_gram478_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram478_run0.bind (run row27686Orientation.signs 2 0xa8718741))).map Grid.toRows)
private def box27686_2_gram478_run32 : Option (Grid 12) := box27686_2_gram478_run32Rows.map Grid.ofRows
private theorem box27686_2_gram478_run32_eq : (box27686_2_gram478_run0.bind (run row27686Orientation.signs 2 0xa8718741)) = box27686_2_gram478_run32 := by decide +kernel

private theorem box27686_2_gram478_run : box27686_2_gram477_left.bind (run row27686Orientation.signs 34 0xa8718741849081938173807387a1408198718471974187419031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031) = box27686_2_gram478_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0xa8718741849081938173807387a1408198718471974187419031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031 box27686_2_gram478_run0_eq (box27686_2_gram478_run32_eq)

def box27686_2_gram478 : Tree 12 := .close 34 0xa8718741849081938173807387a1408198718471974187419031917481939783918381739843914387a184a1437184a08490983084a743a78173a0738073a471a3717031
private theorem box27686_2_gram478_checked : box27686_2_gram478.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram477_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram478_run (by decide +kernel)

private def box27686_2_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram477_right.bind (run row27686Orientation.signs 5 0x81732173327043717031))).map Grid.toRows)
private def box27686_2_gram479_run0 : Option (Grid 12) := box27686_2_gram479_run0Rows.map Grid.ofRows
private theorem box27686_2_gram479_run0_eq : (box27686_2_gram477_right.bind (run row27686Orientation.signs 5 0x81732173327043717031)) = box27686_2_gram479_run0 := by decide +kernel

private theorem box27686_2_gram479_run : box27686_2_gram477_right.bind (run row27686Orientation.signs 5 0x81732173327043717031) = box27686_2_gram479_run0 :=
  box27686_2_gram479_run0_eq

private def box27686_2_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram479_run0 0 0 1 10 (73949891345037) false).map Grid.toRows)
private def box27686_2_gram479_left : Option (Grid 12) := box27686_2_gram479_leftRows.map Grid.ofRows
private theorem box27686_2_gram479_left_eq : splitChild? row27686Orientation.signs box27686_2_gram479_run0 0 0 1 10 (73949891345037) false = box27686_2_gram479_left := by decide +kernel

private def box27686_2_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram479_run0 0 0 1 10 (73949891345037) true).map Grid.toRows)
private def box27686_2_gram479_right : Option (Grid 12) := box27686_2_gram479_rightRows.map Grid.ofRows
private theorem box27686_2_gram479_right_eq : splitChild? row27686Orientation.signs box27686_2_gram479_run0 0 0 1 10 (73949891345037) true = box27686_2_gram479_right := by decide +kernel

private def box27686_2_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram479_left.bind (run row27686Orientation.signs 24 0x7653b39898406320978384a19143607287a14051503184909840b7838173807350735471537184a787a175a1a471a271))).map Grid.toRows)
private def box27686_2_gram480_run0 : Option (Grid 12) := box27686_2_gram480_run0Rows.map Grid.ofRows
private theorem box27686_2_gram480_run0_eq : (box27686_2_gram479_left.bind (run row27686Orientation.signs 24 0x7653b39898406320978384a19143607287a14051503184909840b7838173807350735471537184a787a175a1a471a271)) = box27686_2_gram480_run0 := by decide +kernel

private theorem box27686_2_gram480_run : box27686_2_gram479_left.bind (run row27686Orientation.signs 24 0x7653b39898406320978384a19143607287a14051503184909840b7838173807350735471537184a787a175a1a471a271) = box27686_2_gram480_run0 :=
  box27686_2_gram480_run0_eq

private def box27686_2_gram480_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram480_run0 0 0 3 7 (101234937389292) false).map Grid.toRows)
private def box27686_2_gram480_left : Option (Grid 12) := box27686_2_gram480_leftRows.map Grid.ofRows
private theorem box27686_2_gram480_left_eq : splitChild? row27686Orientation.signs box27686_2_gram480_run0 0 0 3 7 (101234937389292) false = box27686_2_gram480_left := by decide +kernel

private def box27686_2_gram480_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram480_run0 0 0 3 7 (101234937389292) true).map Grid.toRows)
private def box27686_2_gram480_right : Option (Grid 12) := box27686_2_gram480_rightRows.map Grid.ofRows
private theorem box27686_2_gram480_right_eq : splitChild? row27686Orientation.signs box27686_2_gram480_run0 0 0 3 7 (101234937389292) true = box27686_2_gram480_right := by decide +kernel

private def box27686_2_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram480_left.bind (run row27686Orientation.signs 23 0x82655263856263a886a5a6858265857382735273a6536352857132708640632064a552736072a371537170313270))).map Grid.toRows)
private def box27686_2_gram481_run0 : Option (Grid 12) := box27686_2_gram481_run0Rows.map Grid.ofRows
private theorem box27686_2_gram481_run0_eq : (box27686_2_gram480_left.bind (run row27686Orientation.signs 23 0x82655263856263a886a5a6858265857382735273a6536352857132708640632064a552736072a371537170313270)) = box27686_2_gram481_run0 := by decide +kernel

private theorem box27686_2_gram481_run : box27686_2_gram480_left.bind (run row27686Orientation.signs 23 0x82655263856263a886a5a6858265857382735273a6536352857132708640632064a552736072a371537170313270) = box27686_2_gram481_run0 :=
  box27686_2_gram481_run0_eq

def box27686_2_gram481 : Tree 12 := .close 23 0x82655263856263a886a5a6858265857382735273a6536352857132708640632064a552736072a371537170313270
private theorem box27686_2_gram481_checked : box27686_2_gram481.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram480_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram481_run (by decide +kernel)

private def box27686_2_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram480_right.bind (run row27686Orientation.signs 32 0x856252a1867182717621218086b996b882b686a561a5a65396726352857192a098406320b297a9749783827352738073975387a184a1b781a0814051954198319031503192a0b1803270b098a974b193a9839183b083857381732173a07380735073a0726072b062a37153717031))).map Grid.toRows)
private def box27686_2_gram482_run0 : Option (Grid 12) := box27686_2_gram482_run0Rows.map Grid.ofRows
private theorem box27686_2_gram482_run0_eq : (box27686_2_gram480_right.bind (run row27686Orientation.signs 32 0x856252a1867182717621218086b996b882b686a561a5a65396726352857192a098406320b297a9749783827352738073975387a184a1b781a0814051954198319031503192a0b1803270b098a974b193a9839183b083857381732173a07380735073a0726072b062a37153717031)) = box27686_2_gram482_run0 := by decide +kernel

private def box27686_2_gram482_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram482_run0.bind (run row27686Orientation.signs 23 0x856252a1867182717621218086b996b882b686a561a5a65396726352857192a098406320b297a974978382735273))).map Grid.toRows)
private def box27686_2_gram482_run32 : Option (Grid 12) := box27686_2_gram482_run32Rows.map Grid.ofRows
private theorem box27686_2_gram482_run32_eq : (box27686_2_gram482_run0.bind (run row27686Orientation.signs 23 0x856252a1867182717621218086b996b882b686a561a5a65396726352857192a098406320b297a974978382735273)) = box27686_2_gram482_run32 := by decide +kernel

private theorem box27686_2_gram482_run : box27686_2_gram480_right.bind (run row27686Orientation.signs 55 0x856252a1867182717621218086b996b882b686a561a5a65396726352857192a098406320b297a9749783827352738073975387a184a1b781a0814051954198319031503192a0b1803270b098a974b193a9839183b083857381732173a07380735073a0726072b062a37153717031) = box27686_2_gram482_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x856252a1867182717621218086b996b882b686a561a5a65396726352857192a098406320b297a9749783827352738073975387a184a1b781a0814051954198319031503192a0b1803270b098a974b193a9839183b083857381732173a07380735073a0726072b062a37153717031 box27686_2_gram482_run0_eq (box27686_2_gram482_run32_eq)

def box27686_2_gram482 : Tree 12 := .close 55 0x856252a1867182717621218086b996b882b686a561a5a65396726352857192a098406320b297a9749783827352738073975387a184a1b781a0814051954198319031503192a0b1803270b098a974b193a9839183b083857381732173a07380735073a0726072b062a37153717031
private theorem box27686_2_gram482_checked : box27686_2_gram482.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram480_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram482_run (by decide +kernel)

def box27686_2_gram480 : Tree 12 := .split 24 0x7653b39898406320978384a19143607287a14051503184909840b7838173807350735471537184a787a175a1a471a271 3 7 (101234937389292) box27686_2_gram481 box27686_2_gram482
private theorem box27686_2_gram480_checked : box27686_2_gram480.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram479_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram480_run box27686_2_gram480_left_eq box27686_2_gram480_right_eq box27686_2_gram481_checked box27686_2_gram482_checked

private def box27686_2_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram479_right.bind (run row27686Orientation.signs 18 0x765384a164516320607287a1547153714051849084a781738073507387a175a154a1a471))).map Grid.toRows)
private def box27686_2_gram483_run0 : Option (Grid 12) := box27686_2_gram483_run0Rows.map Grid.ofRows
private theorem box27686_2_gram483_run0_eq : (box27686_2_gram479_right.bind (run row27686Orientation.signs 18 0x765384a164516320607287a1547153714051849084a781738073507387a175a154a1a471)) = box27686_2_gram483_run0 := by decide +kernel

private theorem box27686_2_gram483_run : box27686_2_gram479_right.bind (run row27686Orientation.signs 18 0x765384a164516320607287a1547153714051849084a781738073507387a175a154a1a471) = box27686_2_gram483_run0 :=
  box27686_2_gram483_run0_eq

private def box27686_2_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram483_run0 0 0 3 7 (101234937389292) false).map Grid.toRows)
private def box27686_2_gram483_left : Option (Grid 12) := box27686_2_gram483_leftRows.map Grid.ofRows
private theorem box27686_2_gram483_left_eq : splitChild? row27686Orientation.signs box27686_2_gram483_run0 0 0 3 7 (101234937389292) false = box27686_2_gram483_left := by decide +kernel

private def box27686_2_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_2_gram483_run0 0 0 3 7 (101234937389292) true).map Grid.toRows)
private def box27686_2_gram483_right : Option (Grid 12) := box27686_2_gram483_rightRows.map Grid.ofRows
private theorem box27686_2_gram483_right_eq : splitChild? row27686Orientation.signs box27686_2_gram483_run0 0 0 3 7 (101234937389292) true = box27686_2_gram483_right := by decide +kernel

private def box27686_2_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram483_left.bind (run row27686Orientation.signs 32 0x8265857382735263856287a186718571762163a886a561a5a685826585738273527381732173a6537653635287a185713270864063205273817380736072a37153717031))).map Grid.toRows)
private def box27686_2_gram484_run0 : Option (Grid 12) := box27686_2_gram484_run0Rows.map Grid.ofRows
private theorem box27686_2_gram484_run0_eq : (box27686_2_gram483_left.bind (run row27686Orientation.signs 32 0x8265857382735263856287a186718571762163a886a561a5a685826585738273527381732173a6537653635287a185713270864063205273817380736072a37153717031)) = box27686_2_gram484_run0 := by decide +kernel

private def box27686_2_gram484_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram484_run0.bind (run row27686Orientation.signs 2 0x82658573))).map Grid.toRows)
private def box27686_2_gram484_run32 : Option (Grid 12) := box27686_2_gram484_run32Rows.map Grid.ofRows
private theorem box27686_2_gram484_run32_eq : (box27686_2_gram484_run0.bind (run row27686Orientation.signs 2 0x82658573)) = box27686_2_gram484_run32 := by decide +kernel

private theorem box27686_2_gram484_run : box27686_2_gram483_left.bind (run row27686Orientation.signs 34 0x8265857382735263856287a186718571762163a886a561a5a685826585738273527381732173a6537653635287a185713270864063205273817380736072a37153717031) = box27686_2_gram484_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x8265857382735263856287a186718571762163a886a561a5a685826585738273527381732173a6537653635287a185713270864063205273817380736072a37153717031 box27686_2_gram484_run0_eq (box27686_2_gram484_run32_eq)

def box27686_2_gram484 : Tree 12 := .close 34 0x8265857382735263856287a186718571762163a886a561a5a685826585738273527381732173a6537653635287a185713270864063205273817380736072a37153717031
private theorem box27686_2_gram484_checked : box27686_2_gram484.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram483_left = true :=
  Tree.checkToFrom_close_eq box27686_2_gram484_run (by decide +kernel)

private def box27686_2_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_2_gram483_right.bind (run row27686Orientation.signs 27 0x528686758265827352637632762163a886a561a5a6858573a65376536352857186406320527387a184a1327081736072a37153717031))).map Grid.toRows)
private def box27686_2_gram485_run0 : Option (Grid 12) := box27686_2_gram485_run0Rows.map Grid.ofRows
private theorem box27686_2_gram485_run0_eq : (box27686_2_gram483_right.bind (run row27686Orientation.signs 27 0x528686758265827352637632762163a886a561a5a6858573a65376536352857186406320527387a184a1327081736072a37153717031)) = box27686_2_gram485_run0 := by decide +kernel

private theorem box27686_2_gram485_run : box27686_2_gram483_right.bind (run row27686Orientation.signs 27 0x528686758265827352637632762163a886a561a5a6858573a65376536352857186406320527387a184a1327081736072a37153717031) = box27686_2_gram485_run0 :=
  box27686_2_gram485_run0_eq

def box27686_2_gram485 : Tree 12 := .close 27 0x528686758265827352637632762163a886a561a5a6858573a65376536352857186406320527387a184a1327081736072a37153717031
private theorem box27686_2_gram485_checked : box27686_2_gram485.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram483_right = true :=
  Tree.checkToFrom_close_eq box27686_2_gram485_run (by decide +kernel)

def box27686_2_gram483 : Tree 12 := .split 18 0x765384a164516320607287a1547153714051849084a781738073507387a175a154a1a471 3 7 (101234937389292) box27686_2_gram484 box27686_2_gram485
private theorem box27686_2_gram483_checked : box27686_2_gram483.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram479_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram483_run box27686_2_gram483_left_eq box27686_2_gram483_right_eq box27686_2_gram484_checked box27686_2_gram485_checked

def box27686_2_gram479 : Tree 12 := .split 5 0x81732173327043717031 1 10 (73949891345037) box27686_2_gram480 box27686_2_gram483
private theorem box27686_2_gram479_checked : box27686_2_gram479.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram477_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram479_run box27686_2_gram479_left_eq box27686_2_gram479_right_eq box27686_2_gram480_checked box27686_2_gram483_checked

def box27686_2_gram477 : Tree 12 := .split 3 0x923032707031 1 7 (-26534565652720) box27686_2_gram478 box27686_2_gram479
private theorem box27686_2_gram477_checked : box27686_2_gram477.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram471_right = true :=
  Tree.checkToFrom_split_eq box27686_2_gram477_run box27686_2_gram477_left_eq box27686_2_gram477_right_eq box27686_2_gram478_checked box27686_2_gram479_checked

def box27686_2_gram471 : Tree 12 := .split 1 0x87a1 3 7 (95169813882844) box27686_2_gram472 box27686_2_gram477
theorem box27686_2_gram471_checked : box27686_2_gram471.checkToFrom row27686Orientation.signs (fun _ => false) box27686_2_gram470_left = true :=
  Tree.checkToFrom_split_eq box27686_2_gram471_run box27686_2_gram471_left_eq box27686_2_gram471_right_eq box27686_2_gram472_checked box27686_2_gram477_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
