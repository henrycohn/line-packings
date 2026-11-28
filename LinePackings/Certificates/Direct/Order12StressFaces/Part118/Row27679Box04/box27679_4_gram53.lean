module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box04.Bounds

/-! # Gram checks for row 27679 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_4_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram52_left.bind (run row27679Orientation.signs 2 0x54935431))).map Grid.toRows)
private def box27679_4_gram53_run0 : Option (Grid 12) := box27679_4_gram53_run0Rows.map Grid.ofRows
private theorem box27679_4_gram53_run0_eq : (box27679_4_gram52_left.bind (run row27679Orientation.signs 2 0x54935431)) = box27679_4_gram53_run0 := by decide +kernel

private theorem box27679_4_gram53_run : box27679_4_gram52_left.bind (run row27679Orientation.signs 2 0x54935431) = box27679_4_gram53_run0 :=
  box27679_4_gram53_run0_eq

private def box27679_4_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram53_run0 0 0 1 7 (-59454850430669) false).map Grid.toRows)
private def box27679_4_gram53_left : Option (Grid 12) := box27679_4_gram53_leftRows.map Grid.ofRows
private theorem box27679_4_gram53_left_eq : splitChild? row27679Orientation.signs box27679_4_gram53_run0 0 0 1 7 (-59454850430669) false = box27679_4_gram53_left := by decide +kernel

private def box27679_4_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram53_run0 0 0 1 7 (-59454850430669) true).map Grid.toRows)
private def box27679_4_gram53_right : Option (Grid 12) := box27679_4_gram53_rightRows.map Grid.ofRows
private theorem box27679_4_gram53_right_eq : splitChild? row27679Orientation.signs box27679_4_gram53_run0 0 0 1 7 (-59454850430669) true = box27679_4_gram53_right := by decide +kernel

private theorem box27679_4_gram54_run : box27679_4_gram53_left.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram53_left :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram53_left

private def box27679_4_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram53_left 0 0 3 4 (84221221598420) false).map Grid.toRows)
private def box27679_4_gram54_left : Option (Grid 12) := box27679_4_gram54_leftRows.map Grid.ofRows
private theorem box27679_4_gram54_left_eq : splitChild? row27679Orientation.signs box27679_4_gram53_left 0 0 3 4 (84221221598420) false = box27679_4_gram54_left := by decide +kernel

private def box27679_4_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram53_left 0 0 3 4 (84221221598420) true).map Grid.toRows)
private def box27679_4_gram54_right : Option (Grid 12) := box27679_4_gram54_rightRows.map Grid.ofRows
private theorem box27679_4_gram54_right_eq : splitChild? row27679Orientation.signs box27679_4_gram53_left 0 0 3 4 (84221221598420) true = box27679_4_gram54_right := by decide +kernel

private def box27679_4_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram54_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_4_gram55_run0 : Option (Grid 12) := box27679_4_gram55_run0Rows.map Grid.ofRows
private theorem box27679_4_gram55_run0_eq : (box27679_4_gram54_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_4_gram55_run0 := by decide +kernel

private theorem box27679_4_gram55_run : box27679_4_gram54_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_4_gram55_run0 :=
  box27679_4_gram55_run0_eq

def box27679_4_gram55 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_4_gram55_checked : box27679_4_gram55.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram54_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram55_run (by decide +kernel)

private def box27679_4_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram54_right.bind (run row27679Orientation.signs 1 0xb384))).map Grid.toRows)
private def box27679_4_gram56_run0 : Option (Grid 12) := box27679_4_gram56_run0Rows.map Grid.ofRows
private theorem box27679_4_gram56_run0_eq : (box27679_4_gram54_right.bind (run row27679Orientation.signs 1 0xb384)) = box27679_4_gram56_run0 := by decide +kernel

private theorem box27679_4_gram56_run : box27679_4_gram54_right.bind (run row27679Orientation.signs 1 0xb384) = box27679_4_gram56_run0 :=
  box27679_4_gram56_run0_eq

private def box27679_4_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram56_run0 0 0 1 7 (-80229805682049) false).map Grid.toRows)
private def box27679_4_gram56_left : Option (Grid 12) := box27679_4_gram56_leftRows.map Grid.ofRows
private theorem box27679_4_gram56_left_eq : splitChild? row27679Orientation.signs box27679_4_gram56_run0 0 0 1 7 (-80229805682049) false = box27679_4_gram56_left := by decide +kernel

private def box27679_4_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram56_run0 0 0 1 7 (-80229805682049) true).map Grid.toRows)
private def box27679_4_gram56_right : Option (Grid 12) := box27679_4_gram56_rightRows.map Grid.ofRows
private theorem box27679_4_gram56_right_eq : splitChild? row27679Orientation.signs box27679_4_gram56_run0 0 0 1 7 (-80229805682049) true = box27679_4_gram56_right := by decide +kernel

private def box27679_4_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram56_left.bind (run row27679Orientation.signs 1 0x7541))).map Grid.toRows)
private def box27679_4_gram57_run0 : Option (Grid 12) := box27679_4_gram57_run0Rows.map Grid.ofRows
private theorem box27679_4_gram57_run0_eq : (box27679_4_gram56_left.bind (run row27679Orientation.signs 1 0x7541)) = box27679_4_gram57_run0 := by decide +kernel

private theorem box27679_4_gram57_run : box27679_4_gram56_left.bind (run row27679Orientation.signs 1 0x7541) = box27679_4_gram57_run0 :=
  box27679_4_gram57_run0_eq

private def box27679_4_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram57_run0 0 0 3 4 (104456861777546) false).map Grid.toRows)
private def box27679_4_gram57_left : Option (Grid 12) := box27679_4_gram57_leftRows.map Grid.ofRows
private theorem box27679_4_gram57_left_eq : splitChild? row27679Orientation.signs box27679_4_gram57_run0 0 0 3 4 (104456861777546) false = box27679_4_gram57_left := by decide +kernel

private def box27679_4_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram57_run0 0 0 3 4 (104456861777546) true).map Grid.toRows)
private def box27679_4_gram57_right : Option (Grid 12) := box27679_4_gram57_rightRows.map Grid.ofRows
private theorem box27679_4_gram57_right_eq : splitChild? row27679Orientation.signs box27679_4_gram57_run0 0 0 3 4 (104456861777546) true = box27679_4_gram57_right := by decide +kernel

private def box27679_4_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram57_left.bind (run row27679Orientation.signs 30 0xa17575a4a1745483a45385435481a3b885a7a39781939843a4719741a821984021303210a175b384b364217375639143804332717541734164315431))).map Grid.toRows)
private def box27679_4_gram58_run0 : Option (Grid 12) := box27679_4_gram58_run0Rows.map Grid.ofRows
private theorem box27679_4_gram58_run0_eq : (box27679_4_gram57_left.bind (run row27679Orientation.signs 30 0xa17575a4a1745483a45385435481a3b885a7a39781939843a4719741a821984021303210a175b384b364217375639143804332717541734164315431)) = box27679_4_gram58_run0 := by decide +kernel

private theorem box27679_4_gram58_run : box27679_4_gram57_left.bind (run row27679Orientation.signs 30 0xa17575a4a1745483a45385435481a3b885a7a39781939843a4719741a821984021303210a175b384b364217375639143804332717541734164315431) = box27679_4_gram58_run0 :=
  box27679_4_gram58_run0_eq

def box27679_4_gram58 : Tree 12 := .close 30 0xa17575a4a1745483a45385435481a3b885a7a39781939843a4719741a821984021303210a175b384b364217375639143804332717541734164315431
private theorem box27679_4_gram58_checked : box27679_4_gram58.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram57_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram58_run (by decide +kernel)

private def box27679_4_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram57_right.bind (run row27679Orientation.signs 32 0x8043803184a781a7a475a175758375815481a871a4518051534185a7a187a175a174a4537581548185ba75baa8b7a387b543b7815481854185baa8b7b384b184819398435043b781b5718471b18481939843b7818471b184819398438471a39781939843b543547197419840b1939143804373414031))).map Grid.toRows)
private def box27679_4_gram59_run0 : Option (Grid 12) := box27679_4_gram59_run0Rows.map Grid.ofRows
private theorem box27679_4_gram59_run0_eq : (box27679_4_gram57_right.bind (run row27679Orientation.signs 32 0x8043803184a781a7a475a175758375815481a871a4518051534185a7a187a175a174a4537581548185ba75baa8b7a387b543b7815481854185baa8b7b384b184819398435043b781b5718471b18481939843b7818471b184819398438471a39781939843b543547197419840b1939143804373414031)) = box27679_4_gram59_run0 := by decide +kernel

private def box27679_4_gram59_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram59_run0.bind (run row27679Orientation.signs 27 0x8043803184a781a7a475a175758375815481a871a4518051534185a7a187a175a174a4537581548185ba75baa8b7a387b543b7815481))).map Grid.toRows)
private def box27679_4_gram59_run32 : Option (Grid 12) := box27679_4_gram59_run32Rows.map Grid.ofRows
private theorem box27679_4_gram59_run32_eq : (box27679_4_gram59_run0.bind (run row27679Orientation.signs 27 0x8043803184a781a7a475a175758375815481a871a4518051534185a7a187a175a174a4537581548185ba75baa8b7a387b543b7815481)) = box27679_4_gram59_run32 := by decide +kernel

private theorem box27679_4_gram59_run : box27679_4_gram57_right.bind (run row27679Orientation.signs 59 0x8043803184a781a7a475a175758375815481a871a4518051534185a7a187a175a174a4537581548185ba75baa8b7a387b543b7815481854185baa8b7b384b184819398435043b781b5718471b18481939843b7818471b184819398438471a39781939843b543547197419840b1939143804373414031) = box27679_4_gram59_run32 :=
  run_from_eq row27679Orientation.signs 32 27 0x8043803184a781a7a475a175758375815481a871a4518051534185a7a187a175a174a4537581548185ba75baa8b7a387b543b7815481854185baa8b7b384b184819398435043b781b5718471b18481939843b7818471b184819398438471a39781939843b543547197419840b1939143804373414031 box27679_4_gram59_run0_eq (box27679_4_gram59_run32_eq)

def box27679_4_gram59 : Tree 12 := .close 59 0x8043803184a781a7a475a175758375815481a871a4518051534185a7a187a175a174a4537581548185ba75baa8b7a387b543b7815481854185baa8b7b384b184819398435043b781b5718471b18481939843b7818471b184819398438471a39781939843b543547197419840b1939143804373414031
private theorem box27679_4_gram59_checked : box27679_4_gram59.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram57_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram59_run (by decide +kernel)

def box27679_4_gram57 : Tree 12 := .split 1 0x7541 3 4 (104456861777546) box27679_4_gram58 box27679_4_gram59
private theorem box27679_4_gram57_checked : box27679_4_gram57.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram56_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram57_run box27679_4_gram57_left_eq box27679_4_gram57_right_eq box27679_4_gram58_checked box27679_4_gram59_checked

private theorem box27679_4_gram60_run : box27679_4_gram56_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram56_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram56_right

private def box27679_4_gram60_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram56_right 0 0 3 4 (104456861777546) false).map Grid.toRows)
private def box27679_4_gram60_left : Option (Grid 12) := box27679_4_gram60_leftRows.map Grid.ofRows
private theorem box27679_4_gram60_left_eq : splitChild? row27679Orientation.signs box27679_4_gram56_right 0 0 3 4 (104456861777546) false = box27679_4_gram60_left := by decide +kernel

private def box27679_4_gram60_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram56_right 0 0 3 4 (104456861777546) true).map Grid.toRows)
private def box27679_4_gram60_right : Option (Grid 12) := box27679_4_gram60_rightRows.map Grid.ofRows
private theorem box27679_4_gram60_right_eq : splitChild? row27679Orientation.signs box27679_4_gram56_right 0 0 3 4 (104456861777546) true = box27679_4_gram60_right := by decide +kernel

private def box27679_4_gram61_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram60_left.bind (run row27679Orientation.signs 21 0x54838543548185baa8b7b563b78163b9b19381939843b643b5439840b384b36464939143804364315431))).map Grid.toRows)
private def box27679_4_gram61_run0 : Option (Grid 12) := box27679_4_gram61_run0Rows.map Grid.ofRows
private theorem box27679_4_gram61_run0_eq : (box27679_4_gram60_left.bind (run row27679Orientation.signs 21 0x54838543548185baa8b7b563b78163b9b19381939843b643b5439840b384b36464939143804364315431)) = box27679_4_gram61_run0 := by decide +kernel

private theorem box27679_4_gram61_run : box27679_4_gram60_left.bind (run row27679Orientation.signs 21 0x54838543548185baa8b7b563b78163b9b19381939843b643b5439840b384b36464939143804364315431) = box27679_4_gram61_run0 :=
  box27679_4_gram61_run0_eq

def box27679_4_gram61 : Tree 12 := .close 21 0x54838543548185baa8b7b563b78163b9b19381939843b643b5439840b384b36464939143804364315431
private theorem box27679_4_gram61_checked : box27679_4_gram61.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram60_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram61_run (by decide +kernel)

private def box27679_4_gram62_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram60_right.bind (run row27679Orientation.signs 32 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653a45364539843604360725481a871a051705184a7a3877385b084a3547583765384536453758180515341a49085ba7385a175758154815081a871b57195718571a451a05185baa387a175b58475815481508185ba5043b571547175a1a871a187a8b7b7818541b1848193984397419840b1936193b08391439043804373414031))).map Grid.toRows)
private def box27679_4_gram62_run0 : Option (Grid 12) := box27679_4_gram62_run0Rows.map Grid.ofRows
private theorem box27679_4_gram62_run0_eq : (box27679_4_gram60_right.bind (run row27679Orientation.signs 32 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653a45364539843604360725481a871a051705184a7a3877385b084a3547583765384536453758180515341a49085ba7385a175758154815081a871b57195718571a451a05185baa387a175b58475815481508185ba5043b571547175a1a871a187a8b7b7818541b1848193984397419840b1936193b08391439043804373414031)) = box27679_4_gram62_run0 := by decide +kernel

private def box27679_4_gram62_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram62_run0.bind (run row27679Orientation.signs 32 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653a45364539843604360725481a871a051705184a7a3877385b084a3547583765384536453758180515341a49085ba7385a175758154815081a871b57195718571))).map Grid.toRows)
private def box27679_4_gram62_run32 : Option (Grid 12) := box27679_4_gram62_run32Rows.map Grid.ofRows
private theorem box27679_4_gram62_run32_eq : (box27679_4_gram62_run0.bind (run row27679Orientation.signs 32 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653a45364539843604360725481a871a051705184a7a3877385b084a3547583765384536453758180515341a49085ba7385a175758154815081a871b57195718571)) = box27679_4_gram62_run32 := by decide +kernel

private def box27679_4_gram62_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram62_run32.bind (run row27679Orientation.signs 23 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653))).map Grid.toRows)
private def box27679_4_gram62_run64 : Option (Grid 12) := box27679_4_gram62_run64Rows.map Grid.ofRows
private theorem box27679_4_gram62_run64_eq : (box27679_4_gram62_run32.bind (run row27679Orientation.signs 23 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653)) = box27679_4_gram62_run64 := by decide +kernel

private theorem box27679_4_gram62_run : box27679_4_gram60_right.bind (run row27679Orientation.signs 87 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653a45364539843604360725481a871a051705184a7a3877385b084a3547583765384536453758180515341a49085ba7385a175758154815081a871b57195718571a451a05185baa387a175b58475815481508185ba5043b571547175a1a871a187a8b7b7818541b1848193984397419840b1936193b08391439043804373414031) = box27679_4_gram62_run64 :=
  run_from_eq row27679Orientation.signs 32 55 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653a45364539843604360725481a871a051705184a7a3877385b084a3547583765384536453758180515341a49085ba7385a175758154815081a871b57195718571a451a05185baa387a175b58475815481508185ba5043b571547175a1a871a187a8b7b7818541b1848193984397419840b1936193b08391439043804373414031 box27679_4_gram62_run0_eq (run_from_eq row27679Orientation.signs 32 23 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653a45364539843604360725481a871a051705184a7a3877385b084a3547583765384536453758180515341a49085ba7385a175758154815081a871b57195718571 box27679_4_gram62_run32_eq (box27679_4_gram62_run64_eq))

def box27679_4_gram62 : Tree 12 := .close 87 0x10636072768160316180861086b963b9b3a5a395b384a354819395839853804360725341a490a940b64085ba7653a45364539843604360725481a871a051705184a7a3877385b084a3547583765384536453758180515341a49085ba7385a175758154815081a871b57195718571a451a05185baa387a175b58475815481508185ba5043b571547175a1a871a187a8b7b7818541b1848193984397419840b1936193b08391439043804373414031
private theorem box27679_4_gram62_checked : box27679_4_gram62.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram60_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram62_run (by decide +kernel)

def box27679_4_gram60 : Tree 12 := .split 0 0x0 3 4 (104456861777546) box27679_4_gram61 box27679_4_gram62
private theorem box27679_4_gram60_checked : box27679_4_gram60.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram56_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram60_run box27679_4_gram60_left_eq box27679_4_gram60_right_eq box27679_4_gram61_checked box27679_4_gram62_checked

def box27679_4_gram56 : Tree 12 := .split 1 0xb384 1 7 (-80229805682049) box27679_4_gram57 box27679_4_gram60
private theorem box27679_4_gram56_checked : box27679_4_gram56.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram54_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram56_run box27679_4_gram56_left_eq box27679_4_gram56_right_eq box27679_4_gram57_checked box27679_4_gram60_checked

def box27679_4_gram54 : Tree 12 := .split 0 0x0 3 4 (84221221598420) box27679_4_gram55 box27679_4_gram56
private theorem box27679_4_gram54_checked : box27679_4_gram54.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram53_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram54_run box27679_4_gram54_left_eq box27679_4_gram54_right_eq box27679_4_gram55_checked box27679_4_gram56_checked

private theorem box27679_4_gram63_run : box27679_4_gram53_right.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram53_right :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram53_right

private def box27679_4_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram53_right 0 0 3 4 (84221221598420) false).map Grid.toRows)
private def box27679_4_gram63_left : Option (Grid 12) := box27679_4_gram63_leftRows.map Grid.ofRows
private theorem box27679_4_gram63_left_eq : splitChild? row27679Orientation.signs box27679_4_gram53_right 0 0 3 4 (84221221598420) false = box27679_4_gram63_left := by decide +kernel

private def box27679_4_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram53_right 0 0 3 4 (84221221598420) true).map Grid.toRows)
private def box27679_4_gram63_right : Option (Grid 12) := box27679_4_gram63_rightRows.map Grid.ofRows
private theorem box27679_4_gram63_right_eq : splitChild? row27679Orientation.signs box27679_4_gram53_right 0 0 3 4 (84221221598420) true = box27679_4_gram63_right := by decide +kernel

private def box27679_4_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram63_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431))).map Grid.toRows)
private def box27679_4_gram64_run0 : Option (Grid 12) := box27679_4_gram64_run0Rows.map Grid.ofRows
private theorem box27679_4_gram64_run0_eq : (box27679_4_gram63_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431)) = box27679_4_gram64_run0 := by decide +kernel

private theorem box27679_4_gram64_run : box27679_4_gram63_left.bind (run row27679Orientation.signs 7 0x319663b46194b384b64391436431) = box27679_4_gram64_run0 :=
  box27679_4_gram64_run0_eq

def box27679_4_gram64 : Tree 12 := .close 7 0x319663b46194b384b64391436431
private theorem box27679_4_gram64_checked : box27679_4_gram64.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram63_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram64_run (by decide +kernel)

private def box27679_4_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram63_right.bind (run row27679Orientation.signs 3 0xb38491434031))).map Grid.toRows)
private def box27679_4_gram65_run0 : Option (Grid 12) := box27679_4_gram65_run0Rows.map Grid.ofRows
private theorem box27679_4_gram65_run0_eq : (box27679_4_gram63_right.bind (run row27679Orientation.signs 3 0xb38491434031)) = box27679_4_gram65_run0 := by decide +kernel

private theorem box27679_4_gram65_run : box27679_4_gram63_right.bind (run row27679Orientation.signs 3 0xb38491434031) = box27679_4_gram65_run0 :=
  box27679_4_gram65_run0_eq

private def box27679_4_gram65_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram65_run0 0 0 1 7 (-38679895179290) false).map Grid.toRows)
private def box27679_4_gram65_left : Option (Grid 12) := box27679_4_gram65_leftRows.map Grid.ofRows
private theorem box27679_4_gram65_left_eq : splitChild? row27679Orientation.signs box27679_4_gram65_run0 0 0 1 7 (-38679895179290) false = box27679_4_gram65_left := by decide +kernel

private def box27679_4_gram65_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram65_run0 0 0 1 7 (-38679895179290) true).map Grid.toRows)
private def box27679_4_gram65_right : Option (Grid 12) := box27679_4_gram65_rightRows.map Grid.ofRows
private theorem box27679_4_gram65_right_eq : splitChild? row27679Orientation.signs box27679_4_gram65_run0 0 0 1 7 (-38679895179290) true = box27679_4_gram65_right := by decide +kernel

private theorem box27679_4_gram66_run : box27679_4_gram65_left.bind (run row27679Orientation.signs 0 0x0) = box27679_4_gram65_left :=
  run_from_zero row27679Orientation.signs 0 box27679_4_gram65_left

private def box27679_4_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram65_left 0 0 3 4 (104456861777546) false).map Grid.toRows)
private def box27679_4_gram66_left : Option (Grid 12) := box27679_4_gram66_leftRows.map Grid.ofRows
private theorem box27679_4_gram66_left_eq : splitChild? row27679Orientation.signs box27679_4_gram65_left 0 0 3 4 (104456861777546) false = box27679_4_gram66_left := by decide +kernel

private def box27679_4_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_4_gram65_left 0 0 3 4 (104456861777546) true).map Grid.toRows)
private def box27679_4_gram66_right : Option (Grid 12) := box27679_4_gram66_rightRows.map Grid.ofRows
private theorem box27679_4_gram66_right_eq : splitChild? row27679Orientation.signs box27679_4_gram65_left 0 0 3 4 (104456861777546) true = box27679_4_gram66_right := by decide +kernel

private def box27679_4_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram66_left.bind (run row27679Orientation.signs 32 0x431040a5a095a965a074a653a453a0537062768154816081508185ba86b963b9a3b8a8b7a39761946094b36464b381939843b643b543b781957197419840b740b140b194b384b084b36464935493b08391438043504373417041643154314031))).map Grid.toRows)
private def box27679_4_gram67_run0 : Option (Grid 12) := box27679_4_gram67_run0Rows.map Grid.ofRows
private theorem box27679_4_gram67_run0_eq : (box27679_4_gram66_left.bind (run row27679Orientation.signs 32 0x431040a5a095a965a074a653a453a0537062768154816081508185ba86b963b9a3b8a8b7a39761946094b36464b381939843b643b543b781957197419840b740b140b194b384b084b36464935493b08391438043504373417041643154314031)) = box27679_4_gram67_run0 := by decide +kernel

private def box27679_4_gram67_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram67_run0.bind (run row27679Orientation.signs 16 0x431040a5a095a965a074a653a453a0537062768154816081508185ba86b963b9))).map Grid.toRows)
private def box27679_4_gram67_run32 : Option (Grid 12) := box27679_4_gram67_run32Rows.map Grid.ofRows
private theorem box27679_4_gram67_run32_eq : (box27679_4_gram67_run0.bind (run row27679Orientation.signs 16 0x431040a5a095a965a074a653a453a0537062768154816081508185ba86b963b9)) = box27679_4_gram67_run32 := by decide +kernel

private theorem box27679_4_gram67_run : box27679_4_gram66_left.bind (run row27679Orientation.signs 48 0x431040a5a095a965a074a653a453a0537062768154816081508185ba86b963b9a3b8a8b7a39761946094b36464b381939843b643b543b781957197419840b740b140b194b384b084b36464935493b08391438043504373417041643154314031) = box27679_4_gram67_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x431040a5a095a965a074a653a453a0537062768154816081508185ba86b963b9a3b8a8b7a39761946094b36464b381939843b643b543b781957197419840b740b140b194b384b084b36464935493b08391438043504373417041643154314031 box27679_4_gram67_run0_eq (box27679_4_gram67_run32_eq)

def box27679_4_gram67 : Tree 12 := .close 48 0x431040a5a095a965a074a653a453a0537062768154816081508185ba86b963b9a3b8a8b7a39761946094b36464b381939843b643b543b781957197419840b740b140b194b384b084b36464935493b08391438043504373417041643154314031
private theorem box27679_4_gram67_checked : box27679_4_gram67.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram66_left = true :=
  Tree.checkToFrom_close_eq box27679_4_gram67_run (by decide +kernel)

private def box27679_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram66_right.bind (run row27679Orientation.signs 32 0x40636453604360727051765375815481508185ba73857581a871b571857185baa175504375a154a1a871b571a471a187a17575a1a8b7a187b184b781a8b781939843b7819840b740a175b184b0846493b193b0837563b5439143804373417041))).map Grid.toRows)
private def box27679_4_gram68_run0 : Option (Grid 12) := box27679_4_gram68_run0Rows.map Grid.ofRows
private theorem box27679_4_gram68_run0_eq : (box27679_4_gram66_right.bind (run row27679Orientation.signs 32 0x40636453604360727051765375815481508185ba73857581a871b571857185baa175504375a154a1a871b571a471a187a17575a1a8b7a187b184b781a8b781939843b7819840b740a175b184b0846493b193b0837563b5439143804373417041)) = box27679_4_gram68_run0 := by decide +kernel

private def box27679_4_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram68_run0.bind (run row27679Orientation.signs 16 0x40636453604360727051765375815481508185ba73857581a871b571857185ba))).map Grid.toRows)
private def box27679_4_gram68_run32 : Option (Grid 12) := box27679_4_gram68_run32Rows.map Grid.ofRows
private theorem box27679_4_gram68_run32_eq : (box27679_4_gram68_run0.bind (run row27679Orientation.signs 16 0x40636453604360727051765375815481508185ba73857581a871b571857185ba)) = box27679_4_gram68_run32 := by decide +kernel

private theorem box27679_4_gram68_run : box27679_4_gram66_right.bind (run row27679Orientation.signs 48 0x40636453604360727051765375815481508185ba73857581a871b571857185baa175504375a154a1a871b571a471a187a17575a1a8b7a187b184b781a8b781939843b7819840b740a175b184b0846493b193b0837563b5439143804373417041) = box27679_4_gram68_run32 :=
  run_from_eq row27679Orientation.signs 32 16 0x40636453604360727051765375815481508185ba73857581a871b571857185baa175504375a154a1a871b571a471a187a17575a1a8b7a187b184b781a8b781939843b7819840b740a175b184b0846493b193b0837563b5439143804373417041 box27679_4_gram68_run0_eq (box27679_4_gram68_run32_eq)

def box27679_4_gram68 : Tree 12 := .close 48 0x40636453604360727051765375815481508185ba73857581a871b571857185baa175504375a154a1a871b571a471a187a17575a1a8b7a187b184b781a8b781939843b7819840b740a175b184b0846493b193b0837563b5439143804373417041
private theorem box27679_4_gram68_checked : box27679_4_gram68.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram66_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram68_run (by decide +kernel)

def box27679_4_gram66 : Tree 12 := .split 0 0x0 3 4 (104456861777546) box27679_4_gram67 box27679_4_gram68
private theorem box27679_4_gram66_checked : box27679_4_gram66.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram65_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram66_run box27679_4_gram66_left_eq box27679_4_gram66_right_eq box27679_4_gram67_checked box27679_4_gram68_checked

private def box27679_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_4_gram65_right.bind (run row27679Orientation.signs 28 0x8043438184318031817575818571805185ba5043b571a8b775a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a4718471))).map Grid.toRows)
private def box27679_4_gram69_run0 : Option (Grid 12) := box27679_4_gram69_run0Rows.map Grid.ofRows
private theorem box27679_4_gram69_run0_eq : (box27679_4_gram65_right.bind (run row27679Orientation.signs 28 0x8043438184318031817575818571805185ba5043b571a8b775a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a4718471)) = box27679_4_gram69_run0 := by decide +kernel

private theorem box27679_4_gram69_run : box27679_4_gram65_right.bind (run row27679Orientation.signs 28 0x8043438184318031817575818571805185ba5043b571a8b775a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a4718471) = box27679_4_gram69_run0 :=
  box27679_4_gram69_run0_eq

def box27679_4_gram69 : Tree 12 := .close 28 0x8043438184318031817575818571805185ba5043b571a8b775a1b781a187a8b4b184b1938043a471a187a8b4b384b174a1748174a4718471
private theorem box27679_4_gram69_checked : box27679_4_gram69.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram65_right = true :=
  Tree.checkToFrom_close_eq box27679_4_gram69_run (by decide +kernel)

def box27679_4_gram65 : Tree 12 := .split 3 0xb38491434031 1 7 (-38679895179290) box27679_4_gram66 box27679_4_gram69
private theorem box27679_4_gram65_checked : box27679_4_gram65.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram63_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram65_run box27679_4_gram65_left_eq box27679_4_gram65_right_eq box27679_4_gram66_checked box27679_4_gram69_checked

def box27679_4_gram63 : Tree 12 := .split 0 0x0 3 4 (84221221598420) box27679_4_gram64 box27679_4_gram65
private theorem box27679_4_gram63_checked : box27679_4_gram63.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram53_right = true :=
  Tree.checkToFrom_split_eq box27679_4_gram63_run box27679_4_gram63_left_eq box27679_4_gram63_right_eq box27679_4_gram64_checked box27679_4_gram65_checked

def box27679_4_gram53 : Tree 12 := .split 2 0x54935431 1 7 (-59454850430669) box27679_4_gram54 box27679_4_gram63
theorem box27679_4_gram53_checked : box27679_4_gram53.checkToFrom row27679Orientation.signs (fun _ => false) box27679_4_gram52_left = true :=
  Tree.checkToFrom_split_eq box27679_4_gram53_run box27679_4_gram53_left_eq box27679_4_gram53_right_eq box27679_4_gram54_checked box27679_4_gram63_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
