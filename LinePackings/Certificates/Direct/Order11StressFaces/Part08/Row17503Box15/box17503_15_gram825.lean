module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_15_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram781_right.bind (run row17503Orientation.signs 2 0x53a8a381))).map Grid.toRows)
private def box17503_15_gram825_run0 : Option (Grid 11) := box17503_15_gram825_run0Rows.map Grid.ofRows
private theorem box17503_15_gram825_run0_eq : (box17503_15_gram781_right.bind (run row17503Orientation.signs 2 0x53a8a381)) = box17503_15_gram825_run0 := by decide +kernel

private theorem box17503_15_gram825_run : box17503_15_gram781_right.bind (run row17503Orientation.signs 2 0x53a8a381) = box17503_15_gram825_run0 :=
  box17503_15_gram825_run0_eq

private def box17503_15_gram825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram825_run0 0 0 1 8 (177226635255925) false).map Grid.toRows)
private def box17503_15_gram825_left : Option (Grid 11) := box17503_15_gram825_leftRows.map Grid.ofRows
private theorem box17503_15_gram825_left_eq : splitChild? row17503Orientation.signs box17503_15_gram825_run0 0 0 1 8 (177226635255925) false = box17503_15_gram825_left := by decide +kernel

private def box17503_15_gram825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram825_run0 0 0 1 8 (177226635255925) true).map Grid.toRows)
private def box17503_15_gram825_right : Option (Grid 11) := box17503_15_gram825_rightRows.map Grid.ofRows
private theorem box17503_15_gram825_right_eq : splitChild? row17503Orientation.signs box17503_15_gram825_run0 0 0 1 8 (177226635255925) true = box17503_15_gram825_right := by decide +kernel

private def box17503_15_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram825_left.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97484a174a197817481a87182707230a187918371837083817387a187a575a171a851a887a35183a3818031))).map Grid.toRows)
private def box17503_15_gram826_run0 : Option (Grid 11) := box17503_15_gram826_run0Rows.map Grid.ofRows
private theorem box17503_15_gram826_run0_eq : (box17503_15_gram825_left.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97484a174a197817481a87182707230a187918371837083817387a187a575a171a851a887a35183a3818031)) = box17503_15_gram826_run0 := by decide +kernel

private def box17503_15_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram826_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97484a174a197817481a87182707230a187918371837083817387a1))).map Grid.toRows)
private def box17503_15_gram826_run8 : Option (Grid 11) := box17503_15_gram826_run8Rows.map Grid.ofRows
private theorem box17503_15_gram826_run8_eq : (box17503_15_gram826_run0.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97484a174a197817481a87182707230a187918371837083817387a1)) = box17503_15_gram826_run8 := by decide +kernel

private def box17503_15_gram826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram826_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97484a174a197817481a871))).map Grid.toRows)
private def box17503_15_gram826_run16 : Option (Grid 11) := box17503_15_gram826_run16Rows.map Grid.ofRows
private theorem box17503_15_gram826_run16_eq : (box17503_15_gram826_run8.bind (run row17503Orientation.signs 8 0x312021a99276a2859184a97484a174a197817481a871)) = box17503_15_gram826_run16 := by decide +kernel

private def box17503_15_gram826_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram826_run16.bind (run row17503Orientation.signs 3 0x312021a99276))).map Grid.toRows)
private def box17503_15_gram826_run24 : Option (Grid 11) := box17503_15_gram826_run24Rows.map Grid.ofRows
private theorem box17503_15_gram826_run24_eq : (box17503_15_gram826_run16.bind (run row17503Orientation.signs 3 0x312021a99276)) = box17503_15_gram826_run24 := by decide +kernel

private theorem box17503_15_gram826_run : box17503_15_gram825_left.bind (run row17503Orientation.signs 27 0x312021a99276a2859184a97484a174a197817481a87182707230a187918371837083817387a187a575a171a851a887a35183a3818031) = box17503_15_gram826_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x312021a99276a2859184a97484a174a197817481a87182707230a187918371837083817387a187a575a171a851a887a35183a3818031 box17503_15_gram826_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x312021a99276a2859184a97484a174a197817481a87182707230a187918371837083817387a1 box17503_15_gram826_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x312021a99276a2859184a97484a174a197817481a871 box17503_15_gram826_run16_eq (box17503_15_gram826_run24_eq)))

def box17503_15_gram826 : Tree 11 := .close 27 0x312021a99276a2859184a97484a174a197817481a87182707230a187918371837083817387a187a575a171a851a887a35183a3818031
private theorem box17503_15_gram826_checked : box17503_15_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram825_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram826_run (by decide +kernel)

private def box17503_15_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram825_right.bind (run row17503Orientation.signs 3 0x51a884318031))).map Grid.toRows)
private def box17503_15_gram827_run0 : Option (Grid 11) := box17503_15_gram827_run0Rows.map Grid.ofRows
private theorem box17503_15_gram827_run0_eq : (box17503_15_gram825_right.bind (run row17503Orientation.signs 3 0x51a884318031)) = box17503_15_gram827_run0 := by decide +kernel

private theorem box17503_15_gram827_run : box17503_15_gram825_right.bind (run row17503Orientation.signs 3 0x51a884318031) = box17503_15_gram827_run0 :=
  box17503_15_gram827_run0_eq

private def box17503_15_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram827_run0 0 0 1 10 (90587810997658) false).map Grid.toRows)
private def box17503_15_gram827_left : Option (Grid 11) := box17503_15_gram827_leftRows.map Grid.ofRows
private theorem box17503_15_gram827_left_eq : splitChild? row17503Orientation.signs box17503_15_gram827_run0 0 0 1 10 (90587810997658) false = box17503_15_gram827_left := by decide +kernel

private def box17503_15_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram827_run0 0 0 1 10 (90587810997658) true).map Grid.toRows)
private def box17503_15_gram827_right : Option (Grid 11) := box17503_15_gram827_rightRows.map Grid.ofRows
private theorem box17503_15_gram827_right_eq : splitChild? row17503Orientation.signs box17503_15_gram827_run0 0 0 1 10 (90587810997658) true = box17503_15_gram827_right := by decide +kernel

private def box17503_15_gram828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram827_left.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a8718031703175a871a881a7a3879183708387a1745154a871a887a5918475a184a1))).map Grid.toRows)
private def box17503_15_gram828_run0 : Option (Grid 11) := box17503_15_gram828_run0Rows.map Grid.ofRows
private theorem box17503_15_gram828_run0_eq : (box17503_15_gram827_left.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a8718031703175a871a881a7a3879183708387a1745154a871a887a5918475a184a1)) = box17503_15_gram828_run0 := by decide +kernel

private def box17503_15_gram828_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram828_run0.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a8718031703175a871a881a7a38791837083))).map Grid.toRows)
private def box17503_15_gram828_run8 : Option (Grid 11) := box17503_15_gram828_run8Rows.map Grid.ofRows
private theorem box17503_15_gram828_run8_eq : (box17503_15_gram828_run0.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a8718031703175a871a881a7a38791837083)) = box17503_15_gram828_run8 := by decide +kernel

private def box17503_15_gram828_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram828_run8.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a871))).map Grid.toRows)
private def box17503_15_gram828_run16 : Option (Grid 11) := box17503_15_gram828_run16Rows.map Grid.ofRows
private theorem box17503_15_gram828_run16_eq : (box17503_15_gram828_run8.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a871)) = box17503_15_gram828_run16 := by decide +kernel

private def box17503_15_gram828_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram828_run16.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a08750877285))).map Grid.toRows)
private def box17503_15_gram828_run24 : Option (Grid 11) := box17503_15_gram828_run24Rows.map Grid.ofRows
private theorem box17503_15_gram828_run24_eq : (box17503_15_gram828_run16.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a08750877285)) = box17503_15_gram828_run24 := by decide +kernel

private def box17503_15_gram828_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram828_run24.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a371))).map Grid.toRows)
private def box17503_15_gram828_run32 : Option (Grid 11) := box17503_15_gram828_run32Rows.map Grid.ofRows
private theorem box17503_15_gram828_run32_eq : (box17503_15_gram828_run24.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a371)) = box17503_15_gram828_run32 := by decide +kernel

private def box17503_15_gram828_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram828_run32.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a2874287))).map Grid.toRows)
private def box17503_15_gram828_run40 : Option (Grid 11) := box17503_15_gram828_run40Rows.map Grid.ofRows
private theorem box17503_15_gram828_run40_eq : (box17503_15_gram828_run32.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a2874287)) = box17503_15_gram828_run40 := by decide +kernel

private def box17503_15_gram828_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram828_run40.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a0))).map Grid.toRows)
private def box17503_15_gram828_run48 : Option (Grid 11) := box17503_15_gram828_run48Rows.map Grid.ofRows
private theorem box17503_15_gram828_run48_eq : (box17503_15_gram828_run40.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a0)) = box17503_15_gram828_run48 := by decide +kernel

private def box17503_15_gram828_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram828_run48.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a4))).map Grid.toRows)
private def box17503_15_gram828_run56 : Option (Grid 11) := box17503_15_gram828_run56Rows.map Grid.ofRows
private theorem box17503_15_gram828_run56_eq : (box17503_15_gram828_run48.bind (run row17503Orientation.signs 8 0x943242a13291a251a241932121402130321043985187927621a4)) = box17503_15_gram828_run56 := by decide +kernel

private def box17503_15_gram828_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram828_run56.bind (run row17503Orientation.signs 5 0x943242a13291a251a241))).map Grid.toRows)
private def box17503_15_gram828_run64 : Option (Grid 11) := box17503_15_gram828_run64Rows.map Grid.ofRows
private theorem box17503_15_gram828_run64_eq : (box17503_15_gram828_run56.bind (run row17503Orientation.signs 5 0x943242a13291a251a241)) = box17503_15_gram828_run64 := by decide +kernel

private theorem box17503_15_gram828_run : box17503_15_gram827_left.bind (run row17503Orientation.signs 69 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a8718031703175a871a881a7a3879183708387a1745154a871a887a5918475a184a1) = box17503_15_gram828_run64 :=
  run_from_eq row17503Orientation.signs 8 61 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a8718031703175a871a881a7a3879183708387a1745154a871a887a5918475a184a1 box17503_15_gram828_run0_eq (run_from_eq row17503Orientation.signs 8 53 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a8718031703175a871a881a7a38791837083 box17503_15_gram828_run8_eq (run_from_eq row17503Orientation.signs 8 45 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a871 box17503_15_gram828_run16_eq (run_from_eq row17503Orientation.signs 8 37 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a08750877285 box17503_15_gram828_run24_eq (run_from_eq row17503Orientation.signs 8 29 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a371 box17503_15_gram828_run32_eq (run_from_eq row17503Orientation.signs 8 21 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a2874287 box17503_15_gram828_run40_eq (run_from_eq row17503Orientation.signs 8 13 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a0 box17503_15_gram828_run48_eq (run_from_eq row17503Orientation.signs 8 5 0x943242a13291a251a241932121402130321043985187927621a4 box17503_15_gram828_run56_eq (box17503_15_gram828_run64_eq))))))))

def box17503_15_gram828 : Tree 11 := .close 69 0x943242a13291a251a241932121402130321043985187927621a49184a254429375a19781923184a054a03270213093a884a743a781a7a28742875187927642767285918340a19381a37182703270723097a875a8a087508772859184a974918384a174a197819381a8718031703175a871a881a7a3879183708387a1745154a871a887a5918475a184a1
private theorem box17503_15_gram828_checked : box17503_15_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram827_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram828_run (by decide +kernel)

private def box17503_15_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram827_right.bind (run row17503Orientation.signs 8 0x9031708387a19381745187a5918375a154a151a4918484a1))).map Grid.toRows)
private def box17503_15_gram829_run0 : Option (Grid 11) := box17503_15_gram829_run0Rows.map Grid.ofRows
private theorem box17503_15_gram829_run0_eq : (box17503_15_gram827_right.bind (run row17503Orientation.signs 8 0x9031708387a19381745187a5918375a154a151a4918484a1)) = box17503_15_gram829_run0 := by decide +kernel

private def box17503_15_gram829_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram829_run0.bind (run row17503Orientation.signs 4 0x9031708387a19381))).map Grid.toRows)
private def box17503_15_gram829_run8 : Option (Grid 11) := box17503_15_gram829_run8Rows.map Grid.ofRows
private theorem box17503_15_gram829_run8_eq : (box17503_15_gram829_run0.bind (run row17503Orientation.signs 4 0x9031708387a19381)) = box17503_15_gram829_run8 := by decide +kernel

private theorem box17503_15_gram829_run : box17503_15_gram827_right.bind (run row17503Orientation.signs 12 0x9031708387a19381745187a5918375a154a151a4918484a1) = box17503_15_gram829_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x9031708387a19381745187a5918375a154a151a4918484a1 box17503_15_gram829_run0_eq (box17503_15_gram829_run8_eq)

private def box17503_15_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram829_run8 0 0 8 10 (-16915968338578) false).map Grid.toRows)
private def box17503_15_gram829_left : Option (Grid 11) := box17503_15_gram829_leftRows.map Grid.ofRows
private theorem box17503_15_gram829_left_eq : splitChild? row17503Orientation.signs box17503_15_gram829_run8 0 0 8 10 (-16915968338578) false = box17503_15_gram829_left := by decide +kernel

private def box17503_15_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram829_run8 0 0 8 10 (-16915968338578) true).map Grid.toRows)
private def box17503_15_gram829_right : Option (Grid 11) := box17503_15_gram829_rightRows.map Grid.ofRows
private theorem box17503_15_gram829_right_eq : splitChild? row17503Orientation.signs box17503_15_gram829_run8 0 0 8 10 (-16915968338578) true = box17503_15_gram829_right := by decide +kernel

private def box17503_15_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram829_left.bind (run row17503Orientation.signs 1 0xa087))).map Grid.toRows)
private def box17503_15_gram830_run0 : Option (Grid 11) := box17503_15_gram830_run0Rows.map Grid.ofRows
private theorem box17503_15_gram830_run0_eq : (box17503_15_gram829_left.bind (run row17503Orientation.signs 1 0xa087)) = box17503_15_gram830_run0 := by decide +kernel

private theorem box17503_15_gram830_run : box17503_15_gram829_left.bind (run row17503Orientation.signs 1 0xa087) = box17503_15_gram830_run0 :=
  box17503_15_gram830_run0_eq

private def box17503_15_gram830_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram830_run0 0 0 1 8 (189161105121101) false).map Grid.toRows)
private def box17503_15_gram830_left : Option (Grid 11) := box17503_15_gram830_leftRows.map Grid.ofRows
private theorem box17503_15_gram830_left_eq : splitChild? row17503Orientation.signs box17503_15_gram830_run0 0 0 1 8 (189161105121101) false = box17503_15_gram830_left := by decide +kernel

private def box17503_15_gram830_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram830_run0 0 0 1 8 (189161105121101) true).map Grid.toRows)
private def box17503_15_gram830_right : Option (Grid 11) := box17503_15_gram830_rightRows.map Grid.ofRows
private theorem box17503_15_gram830_right_eq : splitChild? row17503Orientation.signs box17503_15_gram830_run0 0 0 1 8 (189161105121101) true = box17503_15_gram830_right := by decide +kernel

private def box17503_15_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram830_left.bind (run row17503Orientation.signs 8 0x9231213032109276918421939781938184a0327072302130a087927672859184918397819381703184a03270723075a871a870a89184918387a184a140a19381a0818031))).map Grid.toRows)
private def box17503_15_gram831_run0 : Option (Grid 11) := box17503_15_gram831_run0Rows.map Grid.ofRows
private theorem box17503_15_gram831_run0_eq : (box17503_15_gram830_left.bind (run row17503Orientation.signs 8 0x9231213032109276918421939781938184a0327072302130a087927672859184918397819381703184a03270723075a871a870a89184918387a184a140a19381a0818031)) = box17503_15_gram831_run0 := by decide +kernel

private def box17503_15_gram831_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram831_run0.bind (run row17503Orientation.signs 8 0x9231213032109276918421939781938184a0327072302130a087927672859184918397819381703184a03270723075a871a870a8))).map Grid.toRows)
private def box17503_15_gram831_run8 : Option (Grid 11) := box17503_15_gram831_run8Rows.map Grid.ofRows
private theorem box17503_15_gram831_run8_eq : (box17503_15_gram831_run0.bind (run row17503Orientation.signs 8 0x9231213032109276918421939781938184a0327072302130a087927672859184918397819381703184a03270723075a871a870a8)) = box17503_15_gram831_run8 := by decide +kernel

private def box17503_15_gram831_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram831_run8.bind (run row17503Orientation.signs 8 0x9231213032109276918421939781938184a0327072302130a08792767285918491839781))).map Grid.toRows)
private def box17503_15_gram831_run16 : Option (Grid 11) := box17503_15_gram831_run16Rows.map Grid.ofRows
private theorem box17503_15_gram831_run16_eq : (box17503_15_gram831_run8.bind (run row17503Orientation.signs 8 0x9231213032109276918421939781938184a0327072302130a08792767285918491839781)) = box17503_15_gram831_run16 := by decide +kernel

private def box17503_15_gram831_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram831_run16.bind (run row17503Orientation.signs 8 0x9231213032109276918421939781938184a03270))).map Grid.toRows)
private def box17503_15_gram831_run24 : Option (Grid 11) := box17503_15_gram831_run24Rows.map Grid.ofRows
private theorem box17503_15_gram831_run24_eq : (box17503_15_gram831_run16.bind (run row17503Orientation.signs 8 0x9231213032109276918421939781938184a03270)) = box17503_15_gram831_run24 := by decide +kernel

private def box17503_15_gram831_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram831_run24.bind (run row17503Orientation.signs 2 0x92312130))).map Grid.toRows)
private def box17503_15_gram831_run32 : Option (Grid 11) := box17503_15_gram831_run32Rows.map Grid.ofRows
private theorem box17503_15_gram831_run32_eq : (box17503_15_gram831_run24.bind (run row17503Orientation.signs 2 0x92312130)) = box17503_15_gram831_run32 := by decide +kernel

private theorem box17503_15_gram831_run : box17503_15_gram830_left.bind (run row17503Orientation.signs 34 0x9231213032109276918421939781938184a0327072302130a087927672859184918397819381703184a03270723075a871a870a89184918387a184a140a19381a0818031) = box17503_15_gram831_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x9231213032109276918421939781938184a0327072302130a087927672859184918397819381703184a03270723075a871a870a89184918387a184a140a19381a0818031 box17503_15_gram831_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x9231213032109276918421939781938184a0327072302130a087927672859184918397819381703184a03270723075a871a870a8 box17503_15_gram831_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x9231213032109276918421939781938184a0327072302130a08792767285918491839781 box17503_15_gram831_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x9231213032109276918421939781938184a03270 box17503_15_gram831_run24_eq (box17503_15_gram831_run32_eq))))

def box17503_15_gram831 : Tree 11 := .close 34 0x9231213032109276918421939781938184a0327072302130a087927672859184918397819381703184a03270723075a871a870a89184918387a184a140a19381a0818031
private theorem box17503_15_gram831_checked : box17503_15_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram830_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram831_run (by decide +kernel)

private def box17503_15_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram830_right.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a193817031215053a871a851a850a843989184918384a1a38193814381a0818031))).map Grid.toRows)
private def box17503_15_gram832_run0 : Option (Grid 11) := box17503_15_gram832_run0Rows.map Grid.ofRows
private theorem box17503_15_gram832_run0_eq : (box17503_15_gram830_right.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a193817031215053a871a851a850a843989184918384a1a38193814381a0818031)) = box17503_15_gram832_run0 := by decide +kernel

private def box17503_15_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a193817031215053a871a851a850a84398))).map Grid.toRows)
private def box17503_15_gram832_run8 : Option (Grid 11) := box17503_15_gram832_run8Rows.map Grid.ofRows
private theorem box17503_15_gram832_run8_eq : (box17503_15_gram832_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a193817031215053a871a851a850a84398)) = box17503_15_gram832_run8 := by decide +kernel

private def box17503_15_gram832_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a1))).map Grid.toRows)
private def box17503_15_gram832_run16 : Option (Grid 11) := box17503_15_gram832_run16Rows.map Grid.ofRows
private theorem box17503_15_gram832_run16_eq : (box17503_15_gram832_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a1)) = box17503_15_gram832_run16 := by decide +kernel

private def box17503_15_gram832_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941))).map Grid.toRows)
private def box17503_15_gram832_run24 : Option (Grid 11) := box17503_15_gram832_run24Rows.map Grid.ofRows
private theorem box17503_15_gram832_run24_eq : (box17503_15_gram832_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941)) = box17503_15_gram832_run24 := by decide +kernel

private def box17503_15_gram832_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981))).map Grid.toRows)
private def box17503_15_gram832_run32 : Option (Grid 11) := box17503_15_gram832_run32Rows.map Grid.ofRows
private theorem box17503_15_gram832_run32_eq : (box17503_15_gram832_run24.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981)) = box17503_15_gram832_run32 := by decide +kernel

private def box17503_15_gram832_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_run32.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a941))).map Grid.toRows)
private def box17503_15_gram832_run40 : Option (Grid 11) := box17503_15_gram832_run40Rows.map Grid.ofRows
private theorem box17503_15_gram832_run40_eq : (box17503_15_gram832_run32.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a941)) = box17503_15_gram832_run40 := by decide +kernel

private def box17503_15_gram832_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_run40.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a8))).map Grid.toRows)
private def box17503_15_gram832_run48 : Option (Grid 11) := box17503_15_gram832_run48Rows.map Grid.ofRows
private theorem box17503_15_gram832_run48_eq : (box17503_15_gram832_run40.bind (run row17503Orientation.signs 8 0x93a891a89183a981a94193a891a89183a981a94193a891a8)) = box17503_15_gram832_run48 := by decide +kernel

private def box17503_15_gram832_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_run48.bind (run row17503Orientation.signs 4 0x93a891a89183a981))).map Grid.toRows)
private def box17503_15_gram832_run56 : Option (Grid 11) := box17503_15_gram832_run56Rows.map Grid.ofRows
private theorem box17503_15_gram832_run56_eq : (box17503_15_gram832_run48.bind (run row17503Orientation.signs 4 0x93a891a89183a981)) = box17503_15_gram832_run56 := by decide +kernel

private theorem box17503_15_gram832_run : box17503_15_gram830_right.bind (run row17503Orientation.signs 60 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a193817031215053a871a851a850a843989184918384a1a38193814381a0818031) = box17503_15_gram832_run56 :=
  run_from_eq row17503Orientation.signs 8 52 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a193817031215053a871a851a850a843989184918384a1a38193814381a0818031 box17503_15_gram832_run0_eq (run_from_eq row17503Orientation.signs 8 44 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a193817031215053a871a851a850a84398 box17503_15_gram832_run8_eq (run_from_eq row17503Orientation.signs 8 36 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a1 box17503_15_gram832_run16_eq (run_from_eq row17503Orientation.signs 8 28 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941 box17503_15_gram832_run24_eq (run_from_eq row17503Orientation.signs 8 20 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981 box17503_15_gram832_run32_eq (run_from_eq row17503Orientation.signs 8 12 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a941 box17503_15_gram832_run40_eq (run_from_eq row17503Orientation.signs 8 4 0x93a891a89183a981a94193a891a89183a981a94193a891a8 box17503_15_gram832_run48_eq (box17503_15_gram832_run56_eq)))))))

private def box17503_15_gram832_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram832_run56 0 0 1 10 (96727131219248) false).map Grid.toRows)
private def box17503_15_gram832_left : Option (Grid 11) := box17503_15_gram832_leftRows.map Grid.ofRows
private theorem box17503_15_gram832_left_eq : splitChild? row17503Orientation.signs box17503_15_gram832_run56 0 0 1 10 (96727131219248) false = box17503_15_gram832_left := by decide +kernel

private def box17503_15_gram832_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram832_run56 0 0 1 10 (96727131219248) true).map Grid.toRows)
private def box17503_15_gram832_right : Option (Grid 11) := box17503_15_gram832_rightRows.map Grid.ofRows
private theorem box17503_15_gram832_right_eq : splitChild? row17503Orientation.signs box17503_15_gram832_run56 0 0 1 10 (96727131219248) true = box17503_15_gram832_right := by decide +kernel

private def box17503_15_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_left.bind (run row17503Orientation.signs 8 0x84909076607240a1a087729692319031703121503240723097a891a871a851a870a850a887a184a140a1a981a081a941))).map Grid.toRows)
private def box17503_15_gram833_run0 : Option (Grid 11) := box17503_15_gram833_run0Rows.map Grid.ofRows
private theorem box17503_15_gram833_run0_eq : (box17503_15_gram832_left.bind (run row17503Orientation.signs 8 0x84909076607240a1a087729692319031703121503240723097a891a871a851a870a850a887a184a140a1a981a081a941)) = box17503_15_gram833_run0 := by decide +kernel

private def box17503_15_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram833_run0.bind (run row17503Orientation.signs 8 0x84909076607240a1a087729692319031703121503240723097a891a871a851a8))).map Grid.toRows)
private def box17503_15_gram833_run8 : Option (Grid 11) := box17503_15_gram833_run8Rows.map Grid.ofRows
private theorem box17503_15_gram833_run8_eq : (box17503_15_gram833_run0.bind (run row17503Orientation.signs 8 0x84909076607240a1a087729692319031703121503240723097a891a871a851a8)) = box17503_15_gram833_run8 := by decide +kernel

private def box17503_15_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram833_run8.bind (run row17503Orientation.signs 8 0x84909076607240a1a087729692319031))).map Grid.toRows)
private def box17503_15_gram833_run16 : Option (Grid 11) := box17503_15_gram833_run16Rows.map Grid.ofRows
private theorem box17503_15_gram833_run16_eq : (box17503_15_gram833_run8.bind (run row17503Orientation.signs 8 0x84909076607240a1a087729692319031)) = box17503_15_gram833_run16 := by decide +kernel

private theorem box17503_15_gram833_run : box17503_15_gram832_left.bind (run row17503Orientation.signs 24 0x84909076607240a1a087729692319031703121503240723097a891a871a851a870a850a887a184a140a1a981a081a941) = box17503_15_gram833_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x84909076607240a1a087729692319031703121503240723097a891a871a851a870a850a887a184a140a1a981a081a941 box17503_15_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x84909076607240a1a087729692319031703121503240723097a891a871a851a8 box17503_15_gram833_run8_eq (box17503_15_gram833_run16_eq))

def box17503_15_gram833 : Tree 11 := .close 24 0x84909076607240a1a087729692319031703121503240723097a891a871a851a870a850a887a184a140a1a981a081a941
private theorem box17503_15_gram833_checked : box17503_15_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram832_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram833_run (by decide +kernel)

private def box17503_15_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram832_right.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a9413240213093a891a851a843983254918384a174a154a140a1a981a381a371a941))).map Grid.toRows)
private def box17503_15_gram834_run0 : Option (Grid 11) := box17503_15_gram834_run0Rows.map Grid.ofRows
private theorem box17503_15_gram834_run0_eq : (box17503_15_gram832_right.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a9413240213093a891a851a843983254918384a174a154a140a1a981a381a371a941)) = box17503_15_gram834_run0 := by decide +kernel

private def box17503_15_gram834_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram834_run0.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a9413240213093a891a851a8439832549183))).map Grid.toRows)
private def box17503_15_gram834_run8 : Option (Grid 11) := box17503_15_gram834_run8Rows.map Grid.ofRows
private theorem box17503_15_gram834_run8_eq : (box17503_15_gram834_run0.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a9413240213093a891a851a8439832549183)) = box17503_15_gram834_run8 := by decide +kernel

private def box17503_15_gram834_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram834_run8.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a941))).map Grid.toRows)
private def box17503_15_gram834_run16 : Option (Grid 11) := box17503_15_gram834_run16Rows.map Grid.ofRows
private theorem box17503_15_gram834_run16_eq : (box17503_15_gram834_run8.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a941)) = box17503_15_gram834_run16 := by decide +kernel

private def box17503_15_gram834_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram834_run16.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a8))).map Grid.toRows)
private def box17503_15_gram834_run24 : Option (Grid 11) := box17503_15_gram834_run24Rows.map Grid.ofRows
private theorem box17503_15_gram834_run24_eq : (box17503_15_gram834_run16.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a8)) = box17503_15_gram834_run24 := by decide +kernel

private def box17503_15_gram834_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram834_run24.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183))).map Grid.toRows)
private def box17503_15_gram834_run32 : Option (Grid 11) := box17503_15_gram834_run32Rows.map Grid.ofRows
private theorem box17503_15_gram834_run32_eq : (box17503_15_gram834_run24.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183)) = box17503_15_gram834_run32 := by decide +kernel

private def box17503_15_gram834_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram834_run32.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072))).map Grid.toRows)
private def box17503_15_gram834_run40 : Option (Grid 11) := box17503_15_gram834_run40Rows.map Grid.ofRows
private theorem box17503_15_gram834_run40_eq : (box17503_15_gram834_run32.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072)) = box17503_15_gram834_run40 := by decide +kernel

private def box17503_15_gram834_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram834_run40.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941))).map Grid.toRows)
private def box17503_15_gram834_run48 : Option (Grid 11) := box17503_15_gram834_run48Rows.map Grid.ofRows
private theorem box17503_15_gram834_run48_eq : (box17503_15_gram834_run40.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941)) = box17503_15_gram834_run48 := by decide +kernel

private def box17503_15_gram834_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram834_run48.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a8))).map Grid.toRows)
private def box17503_15_gram834_run56 : Option (Grid 11) := box17503_15_gram834_run56Rows.map Grid.ofRows
private theorem box17503_15_gram834_run56_eq : (box17503_15_gram834_run48.bind (run row17503Orientation.signs 8 0x976161a0a690613063a961a960a990a8)) = box17503_15_gram834_run56 := by decide +kernel

private theorem box17503_15_gram834_run : box17503_15_gram832_right.bind (run row17503Orientation.signs 64 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a9413240213093a891a851a843983254918384a174a154a140a1a981a381a371a941) = box17503_15_gram834_run56 :=
  run_from_eq row17503Orientation.signs 8 56 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a9413240213093a891a851a843983254918384a174a154a140a1a981a381a371a941 box17503_15_gram834_run0_eq (run_from_eq row17503Orientation.signs 8 48 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a9413240213093a891a851a8439832549183 box17503_15_gram834_run8_eq (run_from_eq row17503Orientation.signs 8 40 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a941 box17503_15_gram834_run16_eq (run_from_eq row17503Orientation.signs 8 32 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a8 box17503_15_gram834_run24_eq (run_from_eq row17503Orientation.signs 8 24 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183 box17503_15_gram834_run32_eq (run_from_eq row17503Orientation.signs 8 16 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072 box17503_15_gram834_run40_eq (run_from_eq row17503Orientation.signs 8 8 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941 box17503_15_gram834_run48_eq (box17503_15_gram834_run56_eq)))))))

def box17503_15_gram834 : Tree 11 := .close 64 0x976161a0a690613063a961a960a990a86198a098a697907697a491a46072a941a9809380918091a890a8729690766072a94192313240213097a891a872969183a9814251a941923140313240213097a893a891a8918354a1a98143814251a9413240213093a891a851a843983254918384a174a154a140a1a981a381a371a941
private theorem box17503_15_gram834_checked : box17503_15_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram832_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram834_run (by decide +kernel)

def box17503_15_gram832 : Tree 11 := .split 60 0x93a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a981a94193a891a89183a94193a891a89183a981a94193a891a89183a94193a891a8a941918393a84251a941a380a087918354a193817031215053a871a851a850a843989184918384a1a38193814381a0818031 1 10 (96727131219248) box17503_15_gram833 box17503_15_gram834
private theorem box17503_15_gram832_checked : box17503_15_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram830_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram832_run box17503_15_gram832_left_eq box17503_15_gram832_right_eq box17503_15_gram833_checked box17503_15_gram834_checked

def box17503_15_gram830 : Tree 11 := .split 1 0xa087 1 8 (189161105121101) box17503_15_gram831 box17503_15_gram832
private theorem box17503_15_gram830_checked : box17503_15_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram829_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram830_run box17503_15_gram830_left_eq box17503_15_gram830_right_eq box17503_15_gram831_checked box17503_15_gram832_checked

private def box17503_15_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram829_right.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a850a8a087a9749183607374a197819381a371703171a8a3879184918387a184a1))).map Grid.toRows)
private def box17503_15_gram835_run0 : Option (Grid 11) := box17503_15_gram835_run0Rows.map Grid.ofRows
private theorem box17503_15_gram835_run0_eq : (box17503_15_gram829_right.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a850a8a087a9749183607374a197819381a371703171a8a3879184918387a184a1)) = box17503_15_gram835_run0 := by decide +kernel

private def box17503_15_gram835_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram835_run0.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a850a8a087a9749183607374a197819381))).map Grid.toRows)
private def box17503_15_gram835_run8 : Option (Grid 11) := box17503_15_gram835_run8Rows.map Grid.ofRows
private theorem box17503_15_gram835_run8_eq : (box17503_15_gram835_run0.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a850a8a087a9749183607374a197819381)) = box17503_15_gram835_run8 := by decide +kernel

private def box17503_15_gram835_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram835_run8.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a8))).map Grid.toRows)
private def box17503_15_gram835_run16 : Option (Grid 11) := box17503_15_gram835_run16Rows.map Grid.ofRows
private theorem box17503_15_gram835_run16_eq : (box17503_15_gram835_run8.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a8)) = box17503_15_gram835_run16 := by decide +kernel

private def box17503_15_gram835_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram835_run16.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5))).map Grid.toRows)
private def box17503_15_gram835_run24 : Option (Grid 11) := box17503_15_gram835_run24Rows.map Grid.ofRows
private theorem box17503_15_gram835_run24_eq : (box17503_15_gram835_run16.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5)) = box17503_15_gram835_run24 := by decide +kernel

private def box17503_15_gram835_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram835_run24.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a28591849062913293819231))).map Grid.toRows)
private def box17503_15_gram835_run32 : Option (Grid 11) := box17503_15_gram835_run32Rows.map Grid.ofRows
private theorem box17503_15_gram835_run32_eq : (box17503_15_gram835_run24.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130729632a5a28591849062913293819231)) = box17503_15_gram835_run32 := by decide +kernel

private def box17503_15_gram835_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram835_run32.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130))).map Grid.toRows)
private def box17503_15_gram835_run40 : Option (Grid 11) := box17503_15_gram835_run40Rows.map Grid.ofRows
private theorem box17503_15_gram835_run40_eq : (box17503_15_gram835_run32.bind (run row17503Orientation.signs 8 0x4098907697a460729762923121a0a9802130)) = box17503_15_gram835_run40 := by decide +kernel

private def box17503_15_gram835_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram835_run40.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_15_gram835_run48 : Option (Grid 11) := box17503_15_gram835_run48Rows.map Grid.ofRows
private theorem box17503_15_gram835_run48_eq : (box17503_15_gram835_run40.bind (run row17503Orientation.signs 1 0x4098)) = box17503_15_gram835_run48 := by decide +kernel

private theorem box17503_15_gram835_run : box17503_15_gram829_right.bind (run row17503Orientation.signs 49 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a850a8a087a9749183607374a197819381a371703171a8a3879184918387a184a1) = box17503_15_gram835_run48 :=
  run_from_eq row17503Orientation.signs 8 41 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a850a8a087a9749183607374a197819381a371703171a8a3879184918387a184a1 box17503_15_gram835_run0_eq (run_from_eq row17503Orientation.signs 8 33 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a850a8a087a9749183607374a197819381 box17503_15_gram835_run8_eq (run_from_eq row17503Orientation.signs 8 25 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a8 box17503_15_gram835_run16_eq (run_from_eq row17503Orientation.signs 8 17 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5 box17503_15_gram835_run24_eq (run_from_eq row17503Orientation.signs 8 9 0x4098907697a460729762923121a0a9802130729632a5a28591849062913293819231 box17503_15_gram835_run32_eq (run_from_eq row17503Orientation.signs 8 1 0x4098907697a460729762923121a0a9802130 box17503_15_gram835_run40_eq (box17503_15_gram835_run48_eq))))))

def box17503_15_gram835 : Tree 11 := .close 49 0x4098907697a460729762923121a0a9802130729632a5a2859184906291329381923184a082a021a02130a287927682a532a5a285918340a19381a250723097a853a850a8a087a9749183607374a197819381a371703171a8a3879184918387a184a1
private theorem box17503_15_gram835_checked : box17503_15_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram829_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram835_run (by decide +kernel)

def box17503_15_gram829 : Tree 11 := .split 12 0x9031708387a19381745187a5918375a154a151a4918484a1 8 10 (-16915968338578) box17503_15_gram830 box17503_15_gram835
private theorem box17503_15_gram829_checked : box17503_15_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram827_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram829_run box17503_15_gram829_left_eq box17503_15_gram829_right_eq box17503_15_gram830_checked box17503_15_gram835_checked

def box17503_15_gram827 : Tree 11 := .split 3 0x51a884318031 1 10 (90587810997658) box17503_15_gram828 box17503_15_gram829
private theorem box17503_15_gram827_checked : box17503_15_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram825_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram827_run box17503_15_gram827_left_eq box17503_15_gram827_right_eq box17503_15_gram828_checked box17503_15_gram829_checked

def box17503_15_gram825 : Tree 11 := .split 2 0x53a8a381 1 8 (177226635255925) box17503_15_gram826 box17503_15_gram827
theorem box17503_15_gram825_checked : box17503_15_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram781_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram825_run box17503_15_gram825_left_eq box17503_15_gram825_right_eq box17503_15_gram826_checked box17503_15_gram827_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
