module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box28.Bounds

/-! # Gram checks for row 27686 on coherence interval 28

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_28_gram1523_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1493_right.bind (run row27686Orientation.signs 10 0x983092738173807387a13270a073914343717031))).map Grid.toRows)
private def box27686_28_gram1523_run0 : Option (Grid 12) := box27686_28_gram1523_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1523_run0_eq : (box27686_28_gram1493_right.bind (run row27686Orientation.signs 10 0x983092738173807387a13270a073914343717031)) = box27686_28_gram1523_run0 := by decide +kernel

private theorem box27686_28_gram1523_run : box27686_28_gram1493_right.bind (run row27686Orientation.signs 10 0x983092738173807387a13270a073914343717031) = box27686_28_gram1523_run0 :=
  box27686_28_gram1523_run0_eq

private def box27686_28_gram1523_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1523_run0 0 0 1 10 (62597051295646) false).map Grid.toRows)
private def box27686_28_gram1523_left : Option (Grid 12) := box27686_28_gram1523_leftRows.map Grid.ofRows
private theorem box27686_28_gram1523_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1523_run0 0 0 1 10 (62597051295646) false = box27686_28_gram1523_left := by decide +kernel

private def box27686_28_gram1523_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1523_run0 0 0 1 10 (62597051295646) true).map Grid.toRows)
private def box27686_28_gram1523_right : Option (Grid 12) := box27686_28_gram1523_rightRows.map Grid.ofRows
private theorem box27686_28_gram1523_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1523_run0 0 0 1 10 (62597051295646) true = box27686_28_gram1523_right := by decide +kernel

private def box27686_28_gram1524_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1523_left.bind (run row27686Orientation.signs 29 0x8490b18380736372708140819031b3989183983181737653637287a184a13270b0a8b783918370838473817380737653637287a175a1a081a471))).map Grid.toRows)
private def box27686_28_gram1524_run0 : Option (Grid 12) := box27686_28_gram1524_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1524_run0_eq : (box27686_28_gram1523_left.bind (run row27686Orientation.signs 29 0x8490b18380736372708140819031b3989183983181737653637287a184a13270b0a8b783918370838473817380737653637287a175a1a081a471)) = box27686_28_gram1524_run0 := by decide +kernel

private theorem box27686_28_gram1524_run : box27686_28_gram1523_left.bind (run row27686Orientation.signs 29 0x8490b18380736372708140819031b3989183983181737653637287a184a13270b0a8b783918370838473817380737653637287a175a1a081a471) = box27686_28_gram1524_run0 :=
  box27686_28_gram1524_run0_eq

private def box27686_28_gram1524_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1524_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1524_left : Option (Grid 12) := box27686_28_gram1524_leftRows.map Grid.ofRows
private theorem box27686_28_gram1524_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1524_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1524_left := by decide +kernel

private def box27686_28_gram1524_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1524_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1524_right : Option (Grid 12) := box27686_28_gram1524_rightRows.map Grid.ofRows
private theorem box27686_28_gram1524_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1524_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1524_right := by decide +kernel

private def box27686_28_gram1525_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1524_left.bind (run row27686Orientation.signs 24 0x409884a7a487809487a14081987184719741874190318490984091748174978391838173807387a184a1a47187317031))).map Grid.toRows)
private def box27686_28_gram1525_run0 : Option (Grid 12) := box27686_28_gram1525_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1525_run0_eq : (box27686_28_gram1524_left.bind (run row27686Orientation.signs 24 0x409884a7a487809487a14081987184719741874190318490984091748174978391838173807387a184a1a47187317031)) = box27686_28_gram1525_run0 := by decide +kernel

private theorem box27686_28_gram1525_run : box27686_28_gram1524_left.bind (run row27686Orientation.signs 24 0x409884a7a487809487a14081987184719741874190318490984091748174978391838173807387a184a1a47187317031) = box27686_28_gram1525_run0 :=
  box27686_28_gram1525_run0_eq

def box27686_28_gram1525 : Tree 12 := .close 24 0x409884a7a487809487a14081987184719741874190318490984091748174978391838173807387a184a1a47187317031
private theorem box27686_28_gram1525_checked : box27686_28_gram1525.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1524_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1525_run (by decide +kernel)

private def box27686_28_gram1526_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1524_right.bind (run row27686Orientation.signs 22 0x92a0b781a271b19721737653b781a081637153713270b1976175a9839783607287a175a17081a37197317031))).map Grid.toRows)
private def box27686_28_gram1526_run0 : Option (Grid 12) := box27686_28_gram1526_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1526_run0_eq : (box27686_28_gram1524_right.bind (run row27686Orientation.signs 22 0x92a0b781a271b19721737653b781a081637153713270b1976175a9839783607287a175a17081a37197317031)) = box27686_28_gram1526_run0 := by decide +kernel

private theorem box27686_28_gram1526_run : box27686_28_gram1524_right.bind (run row27686Orientation.signs 22 0x92a0b781a271b19721737653b781a081637153713270b1976175a9839783607287a175a17081a37197317031) = box27686_28_gram1526_run0 :=
  box27686_28_gram1526_run0_eq

private def box27686_28_gram1526_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1526_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1526_left : Option (Grid 12) := box27686_28_gram1526_leftRows.map Grid.ofRows
private theorem box27686_28_gram1526_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1526_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1526_left := by decide +kernel

private def box27686_28_gram1526_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1526_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1526_right : Option (Grid 12) := box27686_28_gram1526_rightRows.map Grid.ofRows
private theorem box27686_28_gram1526_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1526_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1526_right := by decide +kernel

private def box27686_28_gram1527_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1526_left.bind (run row27686Orientation.signs 32 0x80b990b88073b06287a1b2819831218060b8b098b19782b6978386738273817380736073b072763287a1b781b2819831973121a063703270b297b1979783918382738173a07360727632a371703163703270))).map Grid.toRows)
private def box27686_28_gram1527_run0 : Option (Grid 12) := box27686_28_gram1527_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1527_run0_eq : (box27686_28_gram1526_left.bind (run row27686Orientation.signs 32 0x80b990b88073b06287a1b2819831218060b8b098b19782b6978386738273817380736073b072763287a1b781b2819831973121a063703270b297b1979783918382738173a07360727632a371703163703270)) = box27686_28_gram1527_run0 := by decide +kernel

private def box27686_28_gram1527_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1527_run0.bind (run row27686Orientation.signs 9 0x80b990b88073b06287a1b2819831218060b8))).map Grid.toRows)
private def box27686_28_gram1527_run32 : Option (Grid 12) := box27686_28_gram1527_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1527_run32_eq : (box27686_28_gram1527_run0.bind (run row27686Orientation.signs 9 0x80b990b88073b06287a1b2819831218060b8)) = box27686_28_gram1527_run32 := by decide +kernel

private theorem box27686_28_gram1527_run : box27686_28_gram1526_left.bind (run row27686Orientation.signs 41 0x80b990b88073b06287a1b2819831218060b8b098b19782b6978386738273817380736073b072763287a1b781b2819831973121a063703270b297b1979783918382738173a07360727632a371703163703270) = box27686_28_gram1527_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x80b990b88073b06287a1b2819831218060b8b098b19782b6978386738273817380736073b072763287a1b781b2819831973121a063703270b297b1979783918382738173a07360727632a371703163703270 box27686_28_gram1527_run0_eq (box27686_28_gram1527_run32_eq)

def box27686_28_gram1527 : Tree 12 := .close 41 0x80b990b88073b06287a1b2819831218060b8b098b19782b6978386738273817380736073b072763287a1b781b2819831973121a063703270b297b1979783918382738173a07360727632a371703163703270
private theorem box27686_28_gram1527_checked : box27686_28_gram1527.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1526_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1527_run (by decide +kernel)

private def box27686_28_gram1528_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1526_right.bind (run row27686Orientation.signs 19 0x80b990b88073b072b781b28170819831b297b197978391838273817321733271973187317031))).map Grid.toRows)
private def box27686_28_gram1528_run0 : Option (Grid 12) := box27686_28_gram1528_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1528_run0_eq : (box27686_28_gram1526_right.bind (run row27686Orientation.signs 19 0x80b990b88073b072b781b28170819831b297b197978391838273817321733271973187317031)) = box27686_28_gram1528_run0 := by decide +kernel

private theorem box27686_28_gram1528_run : box27686_28_gram1526_right.bind (run row27686Orientation.signs 19 0x80b990b88073b072b781b28170819831b297b197978391838273817321733271973187317031) = box27686_28_gram1528_run0 :=
  box27686_28_gram1528_run0_eq

def box27686_28_gram1528 : Tree 12 := .close 19 0x80b990b88073b072b781b28170819831b297b197978391838273817321733271973187317031
private theorem box27686_28_gram1528_checked : box27686_28_gram1528.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1526_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1528_run (by decide +kernel)

def box27686_28_gram1526 : Tree 12 := .split 22 0x92a0b781a271b19721737653b781a081637153713270b1976175a9839783607287a175a17081a37197317031 3 7 (109169274574467) box27686_28_gram1527 box27686_28_gram1528
private theorem box27686_28_gram1526_checked : box27686_28_gram1526.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1524_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1526_run box27686_28_gram1526_left_eq box27686_28_gram1526_right_eq box27686_28_gram1527_checked box27686_28_gram1528_checked

def box27686_28_gram1524 : Tree 12 := .split 29 0x8490b18380736372708140819031b3989183983181737653637287a184a13270b0a8b783918370838473817380737653637287a175a1a081a471 1 7 (-39887057426491) box27686_28_gram1525 box27686_28_gram1526
private theorem box27686_28_gram1524_checked : box27686_28_gram1524.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1523_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1524_run box27686_28_gram1524_left_eq box27686_28_gram1524_right_eq box27686_28_gram1525_checked box27686_28_gram1526_checked

private def box27686_28_gram1529_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1523_right.bind (run row27686Orientation.signs 8 0x9831b0a8918384738173807387a1a081))).map Grid.toRows)
private def box27686_28_gram1529_run0 : Option (Grid 12) := box27686_28_gram1529_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1529_run0_eq : (box27686_28_gram1523_right.bind (run row27686Orientation.signs 8 0x9831b0a8918384738173807387a1a081)) = box27686_28_gram1529_run0 := by decide +kernel

private theorem box27686_28_gram1529_run : box27686_28_gram1523_right.bind (run row27686Orientation.signs 8 0x9831b0a8918384738173807387a1a081) = box27686_28_gram1529_run0 :=
  box27686_28_gram1529_run0_eq

private def box27686_28_gram1529_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1529_run0 0 0 1 7 (-39887057426491) false).map Grid.toRows)
private def box27686_28_gram1529_left : Option (Grid 12) := box27686_28_gram1529_leftRows.map Grid.ofRows
private theorem box27686_28_gram1529_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1529_run0 0 0 1 7 (-39887057426491) false = box27686_28_gram1529_left := by decide +kernel

private def box27686_28_gram1529_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1529_run0 0 0 1 7 (-39887057426491) true).map Grid.toRows)
private def box27686_28_gram1529_right : Option (Grid 12) := box27686_28_gram1529_rightRows.map Grid.ofRows
private theorem box27686_28_gram1529_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1529_run0 0 0 1 7 (-39887057426491) true = box27686_28_gram1529_right := by decide +kernel

private def box27686_28_gram1530_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1529_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281b1809840b098b19770848193b07287a1b781b28170818471827187418490b18098402130b098b19791748193978391838173807387a1b781408184719741983190318490b1803270b0989174b193b7839783918382738173807387a184a1a471327187317031))).map Grid.toRows)
private def box27686_28_gram1530_run0 : Option (Grid 12) := box27686_28_gram1530_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1530_run0_eq : (box27686_28_gram1529_left.bind (run row27686Orientation.signs 32 0x90b88073b07287a1b781b281b1809840b098b19770848193b07287a1b781b28170818471827187418490b18098402130b098b19791748193978391838173807387a1b781408184719741983190318490b1803270b0989174b193b7839783918382738173807387a184a1a471327187317031)) = box27686_28_gram1530_run0 := by decide +kernel

private def box27686_28_gram1530_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1530_run0.bind (run row27686Orientation.signs 25 0x90b88073b07287a1b781b281b1809840b098b19770848193b07287a1b781b28170818471827187418490b18098402130b098))).map Grid.toRows)
private def box27686_28_gram1530_run32 : Option (Grid 12) := box27686_28_gram1530_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1530_run32_eq : (box27686_28_gram1530_run0.bind (run row27686Orientation.signs 25 0x90b88073b07287a1b781b281b1809840b098b19770848193b07287a1b781b28170818471827187418490b18098402130b098)) = box27686_28_gram1530_run32 := by decide +kernel

private theorem box27686_28_gram1530_run : box27686_28_gram1529_left.bind (run row27686Orientation.signs 57 0x90b88073b07287a1b781b281b1809840b098b19770848193b07287a1b781b28170818471827187418490b18098402130b098b19791748193978391838173807387a1b781408184719741983190318490b1803270b0989174b193b7839783918382738173807387a184a1a471327187317031) = box27686_28_gram1530_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0x90b88073b07287a1b781b281b1809840b098b19770848193b07287a1b781b28170818471827187418490b18098402130b098b19791748193978391838173807387a1b781408184719741983190318490b1803270b0989174b193b7839783918382738173807387a184a1a471327187317031 box27686_28_gram1530_run0_eq (box27686_28_gram1530_run32_eq)

def box27686_28_gram1530 : Tree 12 := .close 57 0x90b88073b07287a1b781b281b1809840b098b19770848193b07287a1b781b28170818471827187418490b18098402130b098b19791748193978391838173807387a1b781408184719741983190318490b1803270b0989174b193b7839783918382738173807387a184a1a471327187317031
private theorem box27686_28_gram1530_checked : box27686_28_gram1530.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1529_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1530_run (by decide +kernel)

private def box27686_28_gram1531_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1529_right.bind (run row27686Orientation.signs 12 0x76536372a271217376536372637153713270617575a17031))).map Grid.toRows)
private def box27686_28_gram1531_run0 : Option (Grid 12) := box27686_28_gram1531_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1531_run0_eq : (box27686_28_gram1529_right.bind (run row27686Orientation.signs 12 0x76536372a271217376536372637153713270617575a17031)) = box27686_28_gram1531_run0 := by decide +kernel

private theorem box27686_28_gram1531_run : box27686_28_gram1529_right.bind (run row27686Orientation.signs 12 0x76536372a271217376536372637153713270617575a17031) = box27686_28_gram1531_run0 :=
  box27686_28_gram1531_run0_eq

private def box27686_28_gram1531_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1531_run0 0 0 3 7 (109169274574467) false).map Grid.toRows)
private def box27686_28_gram1531_left : Option (Grid 12) := box27686_28_gram1531_leftRows.map Grid.ofRows
private theorem box27686_28_gram1531_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1531_run0 0 0 3 7 (109169274574467) false = box27686_28_gram1531_left := by decide +kernel

private def box27686_28_gram1531_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1531_run0 0 0 3 7 (109169274574467) true).map Grid.toRows)
private def box27686_28_gram1531_right : Option (Grid 12) := box27686_28_gram1531_rightRows.map Grid.ofRows
private theorem box27686_28_gram1531_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1531_run0 0 0 3 7 (109169274574467) true = box27686_28_gram1531_right := by decide +kernel

private def box27686_28_gram1532_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1531_left.bind (run row27686Orientation.signs 19 0x637060737632b78163707632637021736073763263703270b783765363726072537170313270))).map Grid.toRows)
private def box27686_28_gram1532_run0 : Option (Grid 12) := box27686_28_gram1532_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1532_run0_eq : (box27686_28_gram1531_left.bind (run row27686Orientation.signs 19 0x637060737632b78163707632637021736073763263703270b783765363726072537170313270)) = box27686_28_gram1532_run0 := by decide +kernel

private theorem box27686_28_gram1532_run : box27686_28_gram1531_left.bind (run row27686Orientation.signs 19 0x637060737632b78163707632637021736073763263703270b783765363726072537170313270) = box27686_28_gram1532_run0 :=
  box27686_28_gram1532_run0_eq

private def box27686_28_gram1532_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1532_run0 0 0 1 10 (68233499468469) false).map Grid.toRows)
private def box27686_28_gram1532_left : Option (Grid 12) := box27686_28_gram1532_leftRows.map Grid.ofRows
private theorem box27686_28_gram1532_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1532_run0 0 0 1 10 (68233499468469) false = box27686_28_gram1532_left := by decide +kernel

private def box27686_28_gram1532_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1532_run0 0 0 1 10 (68233499468469) true).map Grid.toRows)
private def box27686_28_gram1532_right : Option (Grid 12) := box27686_28_gram1532_rightRows.map Grid.ofRows
private theorem box27686_28_gram1532_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1532_run0 0 0 1 10 (68233499468469) true = box27686_28_gram1532_right := by decide +kernel

private def box27686_28_gram1533_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1532_left.bind (run row27686Orientation.signs 32 0x98b0b062b28160b8b098b19782b69783b062b781b2819831b180b098b297b1979783918386738273817380736073763287a182a1b7816371983192a021a0b180b098b1976175a983978391838173a0738073b06287a175a1a081a371a271))).map Grid.toRows)
private def box27686_28_gram1533_run0 : Option (Grid 12) := box27686_28_gram1533_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1533_run0_eq : (box27686_28_gram1532_left.bind (run row27686Orientation.signs 32 0x98b0b062b28160b8b098b19782b69783b062b781b2819831b180b098b297b1979783918386738273817380736073763287a182a1b7816371983192a021a0b180b098b1976175a983978391838173a0738073b06287a175a1a081a371a271)) = box27686_28_gram1533_run0 := by decide +kernel

private def box27686_28_gram1533_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1533_run0.bind (run row27686Orientation.signs 15 0x98b0b062b28160b8b098b19782b69783b062b781b2819831b180b098b297))).map Grid.toRows)
private def box27686_28_gram1533_run32 : Option (Grid 12) := box27686_28_gram1533_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1533_run32_eq : (box27686_28_gram1533_run0.bind (run row27686Orientation.signs 15 0x98b0b062b28160b8b098b19782b69783b062b781b2819831b180b098b297)) = box27686_28_gram1533_run32 := by decide +kernel

private theorem box27686_28_gram1533_run : box27686_28_gram1532_left.bind (run row27686Orientation.signs 47 0x98b0b062b28160b8b098b19782b69783b062b781b2819831b180b098b297b1979783918386738273817380736073763287a182a1b7816371983192a021a0b180b098b1976175a983978391838173a0738073b06287a175a1a081a371a271) = box27686_28_gram1533_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x98b0b062b28160b8b098b19782b69783b062b781b2819831b180b098b297b1979783918386738273817380736073763287a182a1b7816371983192a021a0b180b098b1976175a983978391838173a0738073b06287a175a1a081a371a271 box27686_28_gram1533_run0_eq (box27686_28_gram1533_run32_eq)

def box27686_28_gram1533 : Tree 12 := .close 47 0x98b0b062b28160b8b098b19782b69783b062b781b2819831b180b098b297b1979783918386738273817380736073763287a182a1b7816371983192a021a0b180b098b1976175a983978391838173a0738073b06287a175a1a081a371a271
private theorem box27686_28_gram1533_checked : box27686_28_gram1533.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1532_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1533_run (by decide +kernel)

private def box27686_28_gram1534_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1532_right.bind (run row27686Orientation.signs 32 0x6175607376216175762161757621617576216175762161a5a65321a063706073a271762121a04390637061a56073a653a081a271983190317621637061a5918381736073a653762121a0637061a56073a653763287a1a081a27121a0637080736073763263715371a27121a061758173a07387a175a1a371a271))).map Grid.toRows)
private def box27686_28_gram1534_run0 : Option (Grid 12) := box27686_28_gram1534_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1534_run0_eq : (box27686_28_gram1532_right.bind (run row27686Orientation.signs 32 0x6175607376216175762161757621617576216175762161a5a65321a063706073a271762121a04390637061a56073a653a081a271983190317621637061a5918381736073a653762121a0637061a56073a653763287a1a081a27121a0637080736073763263715371a27121a061758173a07387a175a1a371a271)) = box27686_28_gram1534_run0 := by decide +kernel

private def box27686_28_gram1534_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1534_run0.bind (run row27686Orientation.signs 29 0x6175607376216175762161757621617576216175762161a5a65321a063706073a271762121a04390637061a56073a653a081a271983190317621))).map Grid.toRows)
private def box27686_28_gram1534_run32 : Option (Grid 12) := box27686_28_gram1534_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1534_run32_eq : (box27686_28_gram1534_run0.bind (run row27686Orientation.signs 29 0x6175607376216175762161757621617576216175762161a5a65321a063706073a271762121a04390637061a56073a653a081a271983190317621)) = box27686_28_gram1534_run32 := by decide +kernel

private theorem box27686_28_gram1534_run : box27686_28_gram1532_right.bind (run row27686Orientation.signs 61 0x6175607376216175762161757621617576216175762161a5a65321a063706073a271762121a04390637061a56073a653a081a271983190317621637061a5918381736073a653762121a0637061a56073a653763287a1a081a27121a0637080736073763263715371a27121a061758173a07387a175a1a371a271) = box27686_28_gram1534_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x6175607376216175762161757621617576216175762161a5a65321a063706073a271762121a04390637061a56073a653a081a271983190317621637061a5918381736073a653762121a0637061a56073a653763287a1a081a27121a0637080736073763263715371a27121a061758173a07387a175a1a371a271 box27686_28_gram1534_run0_eq (box27686_28_gram1534_run32_eq)

private def box27686_28_gram1534_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1534_run32 0 0 1 7 (-34332709842601) false).map Grid.toRows)
private def box27686_28_gram1534_left : Option (Grid 12) := box27686_28_gram1534_leftRows.map Grid.ofRows
private theorem box27686_28_gram1534_left_eq : splitChild? row27686Orientation.signs box27686_28_gram1534_run32 0 0 1 7 (-34332709842601) false = box27686_28_gram1534_left := by decide +kernel

private def box27686_28_gram1534_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_28_gram1534_run32 0 0 1 7 (-34332709842601) true).map Grid.toRows)
private def box27686_28_gram1534_right : Option (Grid 12) := box27686_28_gram1534_rightRows.map Grid.ofRows
private theorem box27686_28_gram1534_right_eq : splitChild? row27686Orientation.signs box27686_28_gram1534_run32 0 0 1 7 (-34332709842601) true = box27686_28_gram1534_right := by decide +kernel

private def box27686_28_gram1535_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1534_left.bind (run row27686Orientation.signs 25 0x98b6967586759783975387a185a1537195418541762121a0983096b86175918386738173a07380735471a371703176216370))).map Grid.toRows)
private def box27686_28_gram1535_run0 : Option (Grid 12) := box27686_28_gram1535_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1535_run0_eq : (box27686_28_gram1534_left.bind (run row27686Orientation.signs 25 0x98b6967586759783975387a185a1537195418541762121a0983096b86175918386738173a07380735471a371703176216370)) = box27686_28_gram1535_run0 := by decide +kernel

private theorem box27686_28_gram1535_run : box27686_28_gram1534_left.bind (run row27686Orientation.signs 25 0x98b6967586759783975387a185a1537195418541762121a0983096b86175918386738173a07380735471a371703176216370) = box27686_28_gram1535_run0 :=
  box27686_28_gram1535_run0_eq

def box27686_28_gram1535 : Tree 12 := .close 25 0x98b6967586759783975387a185a1537195418541762121a0983096b86175918386738173a07380735471a371703176216370
private theorem box27686_28_gram1535_checked : box27686_28_gram1535.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1534_left = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1535_run (by decide +kernel)

private def box27686_28_gram1536_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1534_right.bind (run row27686Orientation.signs 25 0x819798b69675978387a1867195719731762121a096b8617586738173a073914387a175a1a37163714371a271703176216370))).map Grid.toRows)
private def box27686_28_gram1536_run0 : Option (Grid 12) := box27686_28_gram1536_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1536_run0_eq : (box27686_28_gram1534_right.bind (run row27686Orientation.signs 25 0x819798b69675978387a1867195719731762121a096b8617586738173a073914387a175a1a37163714371a271703176216370)) = box27686_28_gram1536_run0 := by decide +kernel

private theorem box27686_28_gram1536_run : box27686_28_gram1534_right.bind (run row27686Orientation.signs 25 0x819798b69675978387a1867195719731762121a096b8617586738173a073914387a175a1a37163714371a271703176216370) = box27686_28_gram1536_run0 :=
  box27686_28_gram1536_run0_eq

def box27686_28_gram1536 : Tree 12 := .close 25 0x819798b69675978387a1867195719731762121a096b8617586738173a073914387a175a1a37163714371a271703176216370
private theorem box27686_28_gram1536_checked : box27686_28_gram1536.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1534_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1536_run (by decide +kernel)

def box27686_28_gram1534 : Tree 12 := .split 61 0x6175607376216175762161757621617576216175762161a5a65321a063706073a271762121a04390637061a56073a653a081a271983190317621637061a5918381736073a653762121a0637061a56073a653763287a1a081a27121a0637080736073763263715371a27121a061758173a07387a175a1a371a271 1 7 (-34332709842601) box27686_28_gram1535 box27686_28_gram1536
private theorem box27686_28_gram1534_checked : box27686_28_gram1534.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1532_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1534_run box27686_28_gram1534_left_eq box27686_28_gram1534_right_eq box27686_28_gram1535_checked box27686_28_gram1536_checked

def box27686_28_gram1532 : Tree 12 := .split 19 0x637060737632b78163707632637021736073763263703270b783765363726072537170313270 1 10 (68233499468469) box27686_28_gram1533 box27686_28_gram1534
private theorem box27686_28_gram1532_checked : box27686_28_gram1532.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1531_left = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1532_run box27686_28_gram1532_left_eq box27686_28_gram1532_right_eq box27686_28_gram1533_checked box27686_28_gram1534_checked

private def box27686_28_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1531_right.bind (run row27686Orientation.signs 32 0xb098b072b2a1b781983198b0b180b1a9b0a9b072b781b1a0ba80a980b072b781a081ba71a971b1978073b79287a1b781b2819731903192a021a0b180b098b297b197b0849783918382738173807387a182a1b781a081a971a27198319731903192a021a08490b1803270b098b197a983b783978391838173a0738073b781a3713271973187317031))).map Grid.toRows)
private def box27686_28_gram1537_run0 : Option (Grid 12) := box27686_28_gram1537_run0Rows.map Grid.ofRows
private theorem box27686_28_gram1537_run0_eq : (box27686_28_gram1531_right.bind (run row27686Orientation.signs 32 0xb098b072b2a1b781983198b0b180b1a9b0a9b072b781b1a0ba80a980b072b781a081ba71a971b1978073b79287a1b781b2819731903192a021a0b180b098b297b197b0849783918382738173807387a182a1b781a081a971a27198319731903192a021a08490b1803270b098b197a983b783978391838173a0738073b781a3713271973187317031)) = box27686_28_gram1537_run0 := by decide +kernel

private def box27686_28_gram1537_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1537_run0.bind (run row27686Orientation.signs 32 0xb098b072b2a1b781983198b0b180b1a9b0a9b072b781b1a0ba80a980b072b781a081ba71a971b1978073b79287a1b781b2819731903192a021a0b180b098b297b197b08497839183))).map Grid.toRows)
private def box27686_28_gram1537_run32 : Option (Grid 12) := box27686_28_gram1537_run32Rows.map Grid.ofRows
private theorem box27686_28_gram1537_run32_eq : (box27686_28_gram1537_run0.bind (run row27686Orientation.signs 32 0xb098b072b2a1b781983198b0b180b1a9b0a9b072b781b1a0ba80a980b072b781a081ba71a971b1978073b79287a1b781b2819731903192a021a0b180b098b297b197b08497839183)) = box27686_28_gram1537_run32 := by decide +kernel

private def box27686_28_gram1537_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_28_gram1537_run32.bind (run row27686Orientation.signs 4 0xb098b072b2a1b781))).map Grid.toRows)
private def box27686_28_gram1537_run64 : Option (Grid 12) := box27686_28_gram1537_run64Rows.map Grid.ofRows
private theorem box27686_28_gram1537_run64_eq : (box27686_28_gram1537_run32.bind (run row27686Orientation.signs 4 0xb098b072b2a1b781)) = box27686_28_gram1537_run64 := by decide +kernel

private theorem box27686_28_gram1537_run : box27686_28_gram1531_right.bind (run row27686Orientation.signs 68 0xb098b072b2a1b781983198b0b180b1a9b0a9b072b781b1a0ba80a980b072b781a081ba71a971b1978073b79287a1b781b2819731903192a021a0b180b098b297b197b0849783918382738173807387a182a1b781a081a971a27198319731903192a021a08490b1803270b098b197a983b783978391838173a0738073b781a3713271973187317031) = box27686_28_gram1537_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb098b072b2a1b781983198b0b180b1a9b0a9b072b781b1a0ba80a980b072b781a081ba71a971b1978073b79287a1b781b2819731903192a021a0b180b098b297b197b0849783918382738173807387a182a1b781a081a971a27198319731903192a021a08490b1803270b098b197a983b783978391838173a0738073b781a3713271973187317031 box27686_28_gram1537_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb098b072b2a1b781983198b0b180b1a9b0a9b072b781b1a0ba80a980b072b781a081ba71a971b1978073b79287a1b781b2819731903192a021a0b180b098b297b197b08497839183 box27686_28_gram1537_run32_eq (box27686_28_gram1537_run64_eq))

def box27686_28_gram1537 : Tree 12 := .close 68 0xb098b072b2a1b781983198b0b180b1a9b0a9b072b781b1a0ba80a980b072b781a081ba71a971b1978073b79287a1b781b2819731903192a021a0b180b098b297b197b0849783918382738173807387a182a1b781a081a971a27198319731903192a021a08490b1803270b098b197a983b783978391838173a0738073b781a3713271973187317031
private theorem box27686_28_gram1537_checked : box27686_28_gram1537.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1531_right = true :=
  Tree.checkToFrom_close_eq box27686_28_gram1537_run (by decide +kernel)

def box27686_28_gram1531 : Tree 12 := .split 12 0x76536372a271217376536372637153713270617575a17031 3 7 (109169274574467) box27686_28_gram1532 box27686_28_gram1537
private theorem box27686_28_gram1531_checked : box27686_28_gram1531.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1529_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1531_run box27686_28_gram1531_left_eq box27686_28_gram1531_right_eq box27686_28_gram1532_checked box27686_28_gram1537_checked

def box27686_28_gram1529 : Tree 12 := .split 8 0x9831b0a8918384738173807387a1a081 1 7 (-39887057426491) box27686_28_gram1530 box27686_28_gram1531
private theorem box27686_28_gram1529_checked : box27686_28_gram1529.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1523_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1529_run box27686_28_gram1529_left_eq box27686_28_gram1529_right_eq box27686_28_gram1530_checked box27686_28_gram1531_checked

def box27686_28_gram1523 : Tree 12 := .split 10 0x983092738173807387a13270a073914343717031 1 10 (62597051295646) box27686_28_gram1524 box27686_28_gram1529
theorem box27686_28_gram1523_checked : box27686_28_gram1523.checkToFrom row27686Orientation.signs (fun _ => false) box27686_28_gram1493_right = true :=
  Tree.checkToFrom_split_eq box27686_28_gram1523_run box27686_28_gram1523_left_eq box27686_28_gram1523_right_eq box27686_28_gram1524_checked box27686_28_gram1529_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
