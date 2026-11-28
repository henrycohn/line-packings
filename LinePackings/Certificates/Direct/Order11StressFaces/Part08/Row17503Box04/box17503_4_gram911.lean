module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_4_gram911_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram875_right.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_4_gram911_run0 : Option (Grid 11) := box17503_4_gram911_run0Rows.map Grid.ofRows
private theorem box17503_4_gram911_run0_eq : (box17503_4_gram875_right.bind (run row17503Orientation.signs 1 0xa083)) = box17503_4_gram911_run0 := by decide +kernel

private theorem box17503_4_gram911_run : box17503_4_gram875_right.bind (run row17503Orientation.signs 1 0xa083) = box17503_4_gram911_run0 :=
  box17503_4_gram911_run0_eq

private def box17503_4_gram911_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram911_run0 0 0 1 10 (119471492268051) false).map Grid.toRows)
private def box17503_4_gram911_left : Option (Grid 11) := box17503_4_gram911_leftRows.map Grid.ofRows
private theorem box17503_4_gram911_left_eq : splitChild? row17503Orientation.signs box17503_4_gram911_run0 0 0 1 10 (119471492268051) false = box17503_4_gram911_left := by decide +kernel

private def box17503_4_gram911_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram911_run0 0 0 1 10 (119471492268051) true).map Grid.toRows)
private def box17503_4_gram911_right : Option (Grid 11) := box17503_4_gram911_rightRows.map Grid.ofRows
private theorem box17503_4_gram911_right_eq : splitChild? row17503Orientation.signs box17503_4_gram911_run0 0 0 1 10 (119471492268051) true = box17503_4_gram911_right := by decide +kernel

private def box17503_4_gram912_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram911_left.bind (run row17503Orientation.signs 1 0xa387))).map Grid.toRows)
private def box17503_4_gram912_run0 : Option (Grid 11) := box17503_4_gram912_run0Rows.map Grid.ofRows
private theorem box17503_4_gram912_run0_eq : (box17503_4_gram911_left.bind (run row17503Orientation.signs 1 0xa387)) = box17503_4_gram912_run0 := by decide +kernel

private theorem box17503_4_gram912_run : box17503_4_gram911_left.bind (run row17503Orientation.signs 1 0xa387) = box17503_4_gram912_run0 :=
  box17503_4_gram912_run0_eq

private def box17503_4_gram912_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram912_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram912_left : Option (Grid 11) := box17503_4_gram912_leftRows.map Grid.ofRows
private theorem box17503_4_gram912_left_eq : splitChild? row17503Orientation.signs box17503_4_gram912_run0 0 0 1 8 (171556306646228) false = box17503_4_gram912_left := by decide +kernel

private def box17503_4_gram912_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram912_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram912_right : Option (Grid 11) := box17503_4_gram912_rightRows.map Grid.ofRows
private theorem box17503_4_gram912_right_eq : splitChild? row17503Orientation.signs box17503_4_gram912_run0 0 0 1 8 (171556306646228) true = box17503_4_gram912_right := by decide +kernel

private def box17503_4_gram913_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram912_left.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381))).map Grid.toRows)
private def box17503_4_gram913_run0 : Option (Grid 11) := box17503_4_gram913_run0Rows.map Grid.ofRows
private theorem box17503_4_gram913_run0_eq : (box17503_4_gram912_left.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381)) = box17503_4_gram913_run0 := by decide +kernel

private theorem box17503_4_gram913_run : box17503_4_gram912_left.bind (run row17503Orientation.signs 5 0x817387a171a887a3a381) = box17503_4_gram913_run0 :=
  box17503_4_gram913_run0_eq

def box17503_4_gram913 : Tree 11 := .close 5 0x817387a171a887a3a381
private theorem box17503_4_gram913_checked : box17503_4_gram913.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram912_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram913_run (by decide +kernel)

private def box17503_4_gram914_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram912_right.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941918393a89381a941a38791839381918393819041918487a3918384a1a38143818431))).map Grid.toRows)
private def box17503_4_gram914_run0 : Option (Grid 11) := box17503_4_gram914_run0Rows.map Grid.ofRows
private theorem box17503_4_gram914_run0_eq : (box17503_4_gram912_right.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941918393a89381a941a38791839381918393819041918487a3918384a1a38143818431)) = box17503_4_gram914_run0 := by decide +kernel

private def box17503_4_gram914_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram914_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941918393a89381a941a3879183938191839381))).map Grid.toRows)
private def box17503_4_gram914_run8 : Option (Grid 11) := box17503_4_gram914_run8Rows.map Grid.ofRows
private theorem box17503_4_gram914_run8_eq : (box17503_4_gram914_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a941918393a89381a941a3879183938191839381)) = box17503_4_gram914_run8 := by decide +kernel

private def box17503_4_gram914_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram914_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a9419183))).map Grid.toRows)
private def box17503_4_gram914_run16 : Option (Grid 11) := box17503_4_gram914_run16Rows.map Grid.ofRows
private theorem box17503_4_gram914_run16_eq : (box17503_4_gram914_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a89183a94193a891a8a9419183)) = box17503_4_gram914_run16 := by decide +kernel

private def box17503_4_gram914_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram914_run16.bind (run row17503Orientation.signs 3 0x91a89183a941))).map Grid.toRows)
private def box17503_4_gram914_run24 : Option (Grid 11) := box17503_4_gram914_run24Rows.map Grid.ofRows
private theorem box17503_4_gram914_run24_eq : (box17503_4_gram914_run16.bind (run row17503Orientation.signs 3 0x91a89183a941)) = box17503_4_gram914_run24 := by decide +kernel

private theorem box17503_4_gram914_run : box17503_4_gram912_right.bind (run row17503Orientation.signs 27 0x91a89183a94193a891a89183a94193a891a8a941918393a89381a941a38791839381918393819041918487a3918384a1a38143818431) = box17503_4_gram914_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x91a89183a94193a891a89183a94193a891a8a941918393a89381a941a38791839381918393819041918487a3918384a1a38143818431 box17503_4_gram914_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x91a89183a94193a891a89183a94193a891a8a941918393a89381a941a3879183938191839381 box17503_4_gram914_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x91a89183a94193a891a89183a94193a891a8a9419183 box17503_4_gram914_run16_eq (box17503_4_gram914_run24_eq)))

private def box17503_4_gram914_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram914_run24 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram914_left : Option (Grid 11) := box17503_4_gram914_leftRows.map Grid.ofRows
private theorem box17503_4_gram914_left_eq : splitChild? row17503Orientation.signs box17503_4_gram914_run24 0 0 8 10 (-4128141779637) false = box17503_4_gram914_left := by decide +kernel

private def box17503_4_gram914_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram914_run24 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram914_right : Option (Grid 11) := box17503_4_gram914_rightRows.map Grid.ofRows
private theorem box17503_4_gram914_right_eq : splitChild? row17503Orientation.signs box17503_4_gram914_run24 0 0 8 10 (-4128141779637) true = box17503_4_gram914_right := by decide +kernel

private def box17503_4_gram915_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram914_left.bind (run row17503Orientation.signs 8 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4a9839183a371a941703175a893a891a871a8a387a187708387a187a3a381a941))).map Grid.toRows)
private def box17503_4_gram915_run0 : Option (Grid 11) := box17503_4_gram915_run0Rows.map Grid.ofRows
private theorem box17503_4_gram915_run0_eq : (box17503_4_gram914_left.bind (run row17503Orientation.signs 8 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4a9839183a371a941703175a893a891a871a8a387a187708387a187a3a381a941)) = box17503_4_gram915_run0 := by decide +kernel

private def box17503_4_gram915_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram915_run0.bind (run row17503Orientation.signs 8 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4a9839183a371a941703175a893a891a8))).map Grid.toRows)
private def box17503_4_gram915_run8 : Option (Grid 11) := box17503_4_gram915_run8Rows.map Grid.ofRows
private theorem box17503_4_gram915_run8_eq : (box17503_4_gram915_run0.bind (run row17503Orientation.signs 8 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4a9839183a371a941703175a893a891a8)) = box17503_4_gram915_run8 := by decide +kernel

private def box17503_4_gram915_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram915_run8.bind (run row17503Orientation.signs 8 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4))).map Grid.toRows)
private def box17503_4_gram915_run16 : Option (Grid 11) := box17503_4_gram915_run16Rows.map Grid.ofRows
private theorem box17503_4_gram915_run16_eq : (box17503_4_gram915_run8.bind (run row17503Orientation.signs 8 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4)) = box17503_4_gram915_run16 := by decide +kernel

private def box17503_4_gram915_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram915_run16.bind (run row17503Orientation.signs 8 0x93212130321021a92197a2877296927691a4a983a251a941))).map Grid.toRows)
private def box17503_4_gram915_run24 : Option (Grid 11) := box17503_4_gram915_run24Rows.map Grid.ofRows
private theorem box17503_4_gram915_run24_eq : (box17503_4_gram915_run16.bind (run row17503Orientation.signs 8 0x93212130321021a92197a2877296927691a4a983a251a941)) = box17503_4_gram915_run24 := by decide +kernel

private def box17503_4_gram915_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram915_run24.bind (run row17503Orientation.signs 4 0x93212130321021a9))).map Grid.toRows)
private def box17503_4_gram915_run32 : Option (Grid 11) := box17503_4_gram915_run32Rows.map Grid.ofRows
private theorem box17503_4_gram915_run32_eq : (box17503_4_gram915_run24.bind (run row17503Orientation.signs 4 0x93212130321021a9)) = box17503_4_gram915_run32 := by decide +kernel

private theorem box17503_4_gram915_run : box17503_4_gram914_left.bind (run row17503Orientation.signs 36 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4a9839183a371a941703175a893a891a871a8a387a187708387a187a3a381a941) = box17503_4_gram915_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4a9839183a371a941703175a893a891a871a8a387a187708387a187a3a381a941 box17503_4_gram915_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4a9839183a371a941703175a893a891a8 box17503_4_gram915_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4 box17503_4_gram915_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x93212130321021a92197a2877296927691a4a983a251a941 box17503_4_gram915_run24_eq (box17503_4_gram915_run32_eq))))

def box17503_4_gram915 : Tree 11 := .close 36 0x93212130321021a92197a2877296927691a4a983a251a9419231723097a893a851a8a187518791a4a9839183a371a941703175a893a891a871a8a387a187708387a187a3a381a941
private theorem box17503_4_gram915_checked : box17503_4_gram915.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram914_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram915_run (by decide +kernel)

private def box17503_4_gram916_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram914_right.bind (run row17503Orientation.signs 8 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a087729692769783708387a174a17451a941923154a893a891a851a8a38787a3a981a381a941))).map Grid.toRows)
private def box17503_4_gram916_run0 : Option (Grid 11) := box17503_4_gram916_run0Rows.map Grid.ofRows
private theorem box17503_4_gram916_run0_eq : (box17503_4_gram914_right.bind (run row17503Orientation.signs 8 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a087729692769783708387a174a17451a941923154a893a891a851a8a38787a3a981a381a941)) = box17503_4_gram916_run0 := by decide +kernel

private def box17503_4_gram916_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram916_run0.bind (run row17503Orientation.signs 8 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a087729692769783708387a174a17451a941923154a8))).map Grid.toRows)
private def box17503_4_gram916_run8 : Option (Grid 11) := box17503_4_gram916_run8Rows.map Grid.ofRows
private theorem box17503_4_gram916_run8_eq : (box17503_4_gram916_run0.bind (run row17503Orientation.signs 8 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a087729692769783708387a174a17451a941923154a8)) = box17503_4_gram916_run8 := by decide +kernel

private def box17503_4_gram916_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram916_run8.bind (run row17503Orientation.signs 8 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a08772969276))).map Grid.toRows)
private def box17503_4_gram916_run16 : Option (Grid 11) := box17503_4_gram916_run16Rows.map Grid.ofRows
private theorem box17503_4_gram916_run16_eq : (box17503_4_gram916_run8.bind (run row17503Orientation.signs 8 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a08772969276)) = box17503_4_gram916_run16 := by decide +kernel

private def box17503_4_gram916_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram916_run16.bind (run row17503Orientation.signs 8 0x80944093906284a14381923140313270723093a891a890a860a84398))).map Grid.toRows)
private def box17503_4_gram916_run24 : Option (Grid 11) := box17503_4_gram916_run24Rows.map Grid.ofRows
private theorem box17503_4_gram916_run24_eq : (box17503_4_gram916_run16.bind (run row17503Orientation.signs 8 0x80944093906284a14381923140313270723093a891a890a860a84398)) = box17503_4_gram916_run24 := by decide +kernel

private def box17503_4_gram916_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram916_run24.bind (run row17503Orientation.signs 6 0x80944093906284a143819231))).map Grid.toRows)
private def box17503_4_gram916_run32 : Option (Grid 11) := box17503_4_gram916_run32Rows.map Grid.ofRows
private theorem box17503_4_gram916_run32_eq : (box17503_4_gram916_run24.bind (run row17503Orientation.signs 6 0x80944093906284a143819231)) = box17503_4_gram916_run32 := by decide +kernel

private theorem box17503_4_gram916_run : box17503_4_gram914_right.bind (run row17503Orientation.signs 38 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a087729692769783708387a174a17451a941923154a893a891a851a8a38787a3a981a381a941) = box17503_4_gram916_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a087729692769783708387a174a17451a941923154a893a891a851a8a38787a3a981a381a941 box17503_4_gram916_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a087729692769783708387a174a17451a941923154a8 box17503_4_gram916_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a08772969276 box17503_4_gram916_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x80944093906284a14381923140313270723093a891a890a860a84398 box17503_4_gram916_run24_eq (box17503_4_gram916_run32_eq))))

def box17503_4_gram916 : Tree 11 := .close 38 0x80944093906284a14381923140313270723093a891a890a860a8439884a781a7a697a387a187a087729692769783708387a174a17451a941923154a893a891a851a8a38787a3a981a381a941
private theorem box17503_4_gram916_checked : box17503_4_gram916.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram914_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram916_run (by decide +kernel)

def box17503_4_gram914 : Tree 11 := .split 27 0x91a89183a94193a891a89183a94193a891a8a941918393a89381a941a38791839381918393819041918487a3918384a1a38143818431 8 10 (-4128141779637) box17503_4_gram915 box17503_4_gram916
private theorem box17503_4_gram914_checked : box17503_4_gram914.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram912_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram914_run box17503_4_gram914_left_eq box17503_4_gram914_right_eq box17503_4_gram915_checked box17503_4_gram916_checked

def box17503_4_gram912 : Tree 11 := .split 1 0xa387 1 8 (171556306646228) box17503_4_gram913 box17503_4_gram914
private theorem box17503_4_gram912_checked : box17503_4_gram912.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram911_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram912_run box17503_4_gram912_left_eq box17503_4_gram912_right_eq box17503_4_gram913_checked box17503_4_gram914_checked

private def box17503_4_gram917_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram911_right.bind (run row17503Orientation.signs 6 0x84a554a151a851a4a371a041))).map Grid.toRows)
private def box17503_4_gram917_run0 : Option (Grid 11) := box17503_4_gram917_run0Rows.map Grid.ofRows
private theorem box17503_4_gram917_run0_eq : (box17503_4_gram911_right.bind (run row17503Orientation.signs 6 0x84a554a151a851a4a371a041)) = box17503_4_gram917_run0 := by decide +kernel

private theorem box17503_4_gram917_run : box17503_4_gram911_right.bind (run row17503Orientation.signs 6 0x84a554a151a851a4a371a041) = box17503_4_gram917_run0 :=
  box17503_4_gram917_run0_eq

private def box17503_4_gram917_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram917_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram917_left : Option (Grid 11) := box17503_4_gram917_leftRows.map Grid.ofRows
private theorem box17503_4_gram917_left_eq : splitChild? row17503Orientation.signs box17503_4_gram917_run0 0 0 1 8 (171556306646228) false = box17503_4_gram917_left := by decide +kernel

private def box17503_4_gram917_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram917_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram917_right : Option (Grid 11) := box17503_4_gram917_rightRows.map Grid.ofRows
private theorem box17503_4_gram917_right_eq : splitChild? row17503Orientation.signs box17503_4_gram917_run0 0 0 1 8 (171556306646228) true = box17503_4_gram917_right := by decide +kernel

private def box17503_4_gram918_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram917_left.bind (run row17503Orientation.signs 8 0x938140819184918384a140a14381a0818031))).map Grid.toRows)
private def box17503_4_gram918_run0 : Option (Grid 11) := box17503_4_gram918_run0Rows.map Grid.ofRows
private theorem box17503_4_gram918_run0_eq : (box17503_4_gram917_left.bind (run row17503Orientation.signs 8 0x938140819184918384a140a14381a0818031)) = box17503_4_gram918_run0 := by decide +kernel

private def box17503_4_gram918_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram918_run0.bind (run row17503Orientation.signs 1 0x9381))).map Grid.toRows)
private def box17503_4_gram918_run8 : Option (Grid 11) := box17503_4_gram918_run8Rows.map Grid.ofRows
private theorem box17503_4_gram918_run8_eq : (box17503_4_gram918_run0.bind (run row17503Orientation.signs 1 0x9381)) = box17503_4_gram918_run8 := by decide +kernel

private theorem box17503_4_gram918_run : box17503_4_gram917_left.bind (run row17503Orientation.signs 9 0x938140819184918384a140a14381a0818031) = box17503_4_gram918_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x938140819184918384a140a14381a0818031 box17503_4_gram918_run0_eq (box17503_4_gram918_run8_eq)

private def box17503_4_gram918_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram918_run8 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram918_left : Option (Grid 11) := box17503_4_gram918_leftRows.map Grid.ofRows
private theorem box17503_4_gram918_left_eq : splitChild? row17503Orientation.signs box17503_4_gram918_run8 0 0 8 10 (-4128141779637) false = box17503_4_gram918_left := by decide +kernel

private def box17503_4_gram918_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram918_run8 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram918_right : Option (Grid 11) := box17503_4_gram918_rightRows.map Grid.ofRows
private theorem box17503_4_gram918_right_eq : splitChild? row17503Orientation.signs box17503_4_gram918_run8 0 0 8 10 (-4128141779637) true = box17503_4_gram918_right := by decide +kernel

private def box17503_4_gram919_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram918_left.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_4_gram919_run0 : Option (Grid 11) := box17503_4_gram919_run0Rows.map Grid.ofRows
private theorem box17503_4_gram919_run0_eq : (box17503_4_gram918_left.bind (run row17503Orientation.signs 1 0x9183)) = box17503_4_gram919_run0 := by decide +kernel

private theorem box17503_4_gram919_run : box17503_4_gram918_left.bind (run row17503Orientation.signs 1 0x9183) = box17503_4_gram919_run0 :=
  box17503_4_gram919_run0_eq

private def box17503_4_gram919_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram919_run0 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram919_left : Option (Grid 11) := box17503_4_gram919_leftRows.map Grid.ofRows
private theorem box17503_4_gram919_left_eq : splitChild? row17503Orientation.signs box17503_4_gram919_run0 0 0 1 10 (132287420100097) false = box17503_4_gram919_left := by decide +kernel

private def box17503_4_gram919_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram919_run0 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram919_right : Option (Grid 11) := box17503_4_gram919_rightRows.map Grid.ofRows
private theorem box17503_4_gram919_right_eq : splitChild? row17503Orientation.signs box17503_4_gram919_run0 0 0 1 10 (132287420100097) true = box17503_4_gram919_right := by decide +kernel

private def box17503_4_gram920_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram919_left.bind (run row17503Orientation.signs 8 0x92767285978192717251923182a021a093a871a8a387a08772969783918387a175a192a1a251a94193a871a851a8918487a384a1a381a081a941))).map Grid.toRows)
private def box17503_4_gram920_run0 : Option (Grid 11) := box17503_4_gram920_run0Rows.map Grid.ofRows
private theorem box17503_4_gram920_run0_eq : (box17503_4_gram919_left.bind (run row17503Orientation.signs 8 0x92767285978192717251923182a021a093a871a8a387a08772969783918387a175a192a1a251a94193a871a851a8918487a384a1a381a081a941)) = box17503_4_gram920_run0 := by decide +kernel

private def box17503_4_gram920_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram920_run0.bind (run row17503Orientation.signs 8 0x92767285978192717251923182a021a093a871a8a387a08772969783918387a175a192a1a251a94193a8))).map Grid.toRows)
private def box17503_4_gram920_run8 : Option (Grid 11) := box17503_4_gram920_run8Rows.map Grid.ofRows
private theorem box17503_4_gram920_run8_eq : (box17503_4_gram920_run0.bind (run row17503Orientation.signs 8 0x92767285978192717251923182a021a093a871a8a387a08772969783918387a175a192a1a251a94193a8)) = box17503_4_gram920_run8 := by decide +kernel

private def box17503_4_gram920_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram920_run8.bind (run row17503Orientation.signs 8 0x92767285978192717251923182a021a093a871a8a387a0877296))).map Grid.toRows)
private def box17503_4_gram920_run16 : Option (Grid 11) := box17503_4_gram920_run16Rows.map Grid.ofRows
private theorem box17503_4_gram920_run16_eq : (box17503_4_gram920_run8.bind (run row17503Orientation.signs 8 0x92767285978192717251923182a021a093a871a8a387a0877296)) = box17503_4_gram920_run16 := by decide +kernel

private def box17503_4_gram920_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram920_run16.bind (run row17503Orientation.signs 5 0x92767285978192717251))).map Grid.toRows)
private def box17503_4_gram920_run24 : Option (Grid 11) := box17503_4_gram920_run24Rows.map Grid.ofRows
private theorem box17503_4_gram920_run24_eq : (box17503_4_gram920_run16.bind (run row17503Orientation.signs 5 0x92767285978192717251)) = box17503_4_gram920_run24 := by decide +kernel

private theorem box17503_4_gram920_run : box17503_4_gram919_left.bind (run row17503Orientation.signs 29 0x92767285978192717251923182a021a093a871a8a387a08772969783918387a175a192a1a251a94193a871a851a8918487a384a1a381a081a941) = box17503_4_gram920_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x92767285978192717251923182a021a093a871a8a387a08772969783918387a175a192a1a251a94193a871a851a8918487a384a1a381a081a941 box17503_4_gram920_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x92767285978192717251923182a021a093a871a8a387a08772969783918387a175a192a1a251a94193a8 box17503_4_gram920_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x92767285978192717251923182a021a093a871a8a387a0877296 box17503_4_gram920_run16_eq (box17503_4_gram920_run24_eq)))

def box17503_4_gram920 : Tree 11 := .close 29 0x92767285978192717251923182a021a093a871a8a387a08772969783918387a175a192a1a251a94193a871a851a8918487a384a1a381a081a941
private theorem box17503_4_gram920_checked : box17503_4_gram920.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram919_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram920_run (by decide +kernel)

private def box17503_4_gram921_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram919_right.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285328582a0a285403182a053a843989184a25184a0a38051a851a440a1a381a041))).map Grid.toRows)
private def box17503_4_gram921_run0 : Option (Grid 11) := box17503_4_gram921_run0Rows.map Grid.ofRows
private theorem box17503_4_gram921_run0_eq : (box17503_4_gram919_right.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285328582a0a285403182a053a843989184a25184a0a38051a851a440a1a381a041)) = box17503_4_gram921_run0 := by decide +kernel

private def box17503_4_gram921_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram921_run0.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285328582a0a285403182a053a843989184))).map Grid.toRows)
private def box17503_4_gram921_run8 : Option (Grid 11) := box17503_4_gram921_run8Rows.map Grid.ofRows
private theorem box17503_4_gram921_run8_eq : (box17503_4_gram921_run0.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285328582a0a285403182a053a843989184)) = box17503_4_gram921_run8 := by decide +kernel

private def box17503_4_gram921_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram921_run8.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285))).map Grid.toRows)
private def box17503_4_gram921_run16 : Option (Grid 11) := box17503_4_gram921_run16Rows.map Grid.ofRows
private theorem box17503_4_gram921_run16_eq : (box17503_4_gram921_run8.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285)) = box17503_4_gram921_run16 := by decide +kernel

private def box17503_4_gram921_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram921_run16.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a84298a285a94182a042a0a28591839231))).map Grid.toRows)
private def box17503_4_gram921_run24 : Option (Grid 11) := box17503_4_gram921_run24Rows.map Grid.ofRows
private theorem box17503_4_gram921_run24_eq : (box17503_4_gram921_run16.bind (run row17503Orientation.signs 8 0x312021a44293324093a892a84298a285a94182a042a0a28591839231)) = box17503_4_gram921_run24 := by decide +kernel

private def box17503_4_gram921_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram921_run24.bind (run row17503Orientation.signs 6 0x312021a44293324093a892a8))).map Grid.toRows)
private def box17503_4_gram921_run32 : Option (Grid 11) := box17503_4_gram921_run32Rows.map Grid.ofRows
private theorem box17503_4_gram921_run32_eq : (box17503_4_gram921_run24.bind (run row17503Orientation.signs 6 0x312021a44293324093a892a8)) = box17503_4_gram921_run32 := by decide +kernel

private theorem box17503_4_gram921_run : box17503_4_gram919_right.bind (run row17503Orientation.signs 38 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285328582a0a285403182a053a843989184a25184a0a38051a851a440a1a381a041) = box17503_4_gram921_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285328582a0a285403182a053a843989184a25184a0a38051a851a440a1a381a041 box17503_4_gram921_run0_eq (run_from_eq row17503Orientation.signs 8 22 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285328582a0a285403182a053a843989184 box17503_4_gram921_run8_eq (run_from_eq row17503Orientation.signs 8 14 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285 box17503_4_gram921_run16_eq (run_from_eq row17503Orientation.signs 8 6 0x312021a44293324093a892a84298a285a94182a042a0a28591839231 box17503_4_gram921_run24_eq (box17503_4_gram921_run32_eq))))

def box17503_4_gram921 : Tree 11 := .close 38 0x312021a44293324093a892a84298a285a94182a042a0a2859183923182a093a8a2853285a94182a02130a285328582a0a285403182a053a843989184a25184a0a38051a851a440a1a381a041
private theorem box17503_4_gram921_checked : box17503_4_gram921.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram919_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram921_run (by decide +kernel)

def box17503_4_gram919 : Tree 11 := .split 1 0x9183 1 10 (132287420100097) box17503_4_gram920 box17503_4_gram921
private theorem box17503_4_gram919_checked : box17503_4_gram919.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram918_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram919_run box17503_4_gram919_left_eq box17503_4_gram919_right_eq box17503_4_gram920_checked box17503_4_gram921_checked

private def box17503_4_gram922_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram918_right.bind (run row17503Orientation.signs 8 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184a9816571a941403184a0a38075a851a850a8439891849183a381a081408184a0))).map Grid.toRows)
private def box17503_4_gram922_run0 : Option (Grid 11) := box17503_4_gram922_run0Rows.map Grid.ofRows
private theorem box17503_4_gram922_run0_eq : (box17503_4_gram918_right.bind (run row17503Orientation.signs 8 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184a9816571a941403184a0a38075a851a850a8439891849183a381a081408184a0)) = box17503_4_gram922_run0 := by decide +kernel

private def box17503_4_gram922_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram922_run0.bind (run row17503Orientation.signs 8 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184a9816571a941403184a0a38075a851a8))).map Grid.toRows)
private def box17503_4_gram922_run8 : Option (Grid 11) := box17503_4_gram922_run8Rows.map Grid.ofRows
private theorem box17503_4_gram922_run8_eq : (box17503_4_gram922_run0.bind (run row17503Orientation.signs 8 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184a9816571a941403184a0a38075a851a8)) = box17503_4_gram922_run8 := by decide +kernel

private def box17503_4_gram922_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram922_run8.bind (run row17503Orientation.signs 8 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184))).map Grid.toRows)
private def box17503_4_gram922_run16 : Option (Grid 11) := box17503_4_gram922_run16Rows.map Grid.ofRows
private theorem box17503_4_gram922_run16_eq : (box17503_4_gram922_run8.bind (run row17503Orientation.signs 8 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184)) = box17503_4_gram922_run16 := by decide +kernel

private def box17503_4_gram922_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram922_run16.bind (run row17503Orientation.signs 8 0x8094906292717251403160a8439886949184645054a890314031))).map Grid.toRows)
private def box17503_4_gram922_run24 : Option (Grid 11) := box17503_4_gram922_run24Rows.map Grid.ofRows
private theorem box17503_4_gram922_run24_eq : (box17503_4_gram922_run16.bind (run row17503Orientation.signs 8 0x8094906292717251403160a8439886949184645054a890314031)) = box17503_4_gram922_run24 := by decide +kernel

private def box17503_4_gram922_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram922_run24.bind (run row17503Orientation.signs 5 0x80949062927172514031))).map Grid.toRows)
private def box17503_4_gram922_run32 : Option (Grid 11) := box17503_4_gram922_run32Rows.map Grid.ofRows
private theorem box17503_4_gram922_run32_eq : (box17503_4_gram922_run24.bind (run row17503Orientation.signs 5 0x80949062927172514031)) = box17503_4_gram922_run32 := by decide +kernel

private theorem box17503_4_gram922_run : box17503_4_gram918_right.bind (run row17503Orientation.signs 37 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184a9816571a941403184a0a38075a851a850a8439891849183a381a081408184a0) = box17503_4_gram922_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184a9816571a941403184a0a38075a851a850a8439891849183a381a081408184a0 box17503_4_gram922_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184a9816571a941403184a0a38075a851a8 box17503_4_gram922_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184 box17503_4_gram922_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x8094906292717251403160a8439886949184645054a890314031 box17503_4_gram922_run24_eq (box17503_4_gram922_run32_eq))))

def box17503_4_gram922 : Tree 11 := .close 37 0x8094906292717251403160a8439886949184645054a89031403184a043989231403184a093a843989184a9816571a941403184a0a38075a851a850a8439891849183a381a081408184a0
private theorem box17503_4_gram922_checked : box17503_4_gram922.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram918_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram922_run (by decide +kernel)

def box17503_4_gram918 : Tree 11 := .split 9 0x938140819184918384a140a14381a0818031 8 10 (-4128141779637) box17503_4_gram919 box17503_4_gram922
private theorem box17503_4_gram918_checked : box17503_4_gram918.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram917_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram918_run box17503_4_gram918_left_eq box17503_4_gram918_right_eq box17503_4_gram919_checked box17503_4_gram922_checked

private def box17503_4_gram923_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram917_right.bind (run row17503Orientation.signs 8 0x9183938191849183a08384a1a381438184318031))).map Grid.toRows)
private def box17503_4_gram923_run0 : Option (Grid 11) := box17503_4_gram923_run0Rows.map Grid.ofRows
private theorem box17503_4_gram923_run0_eq : (box17503_4_gram917_right.bind (run row17503Orientation.signs 8 0x9183938191849183a08384a1a381438184318031)) = box17503_4_gram923_run0 := by decide +kernel

private def box17503_4_gram923_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram923_run0.bind (run row17503Orientation.signs 2 0x91839381))).map Grid.toRows)
private def box17503_4_gram923_run8 : Option (Grid 11) := box17503_4_gram923_run8Rows.map Grid.ofRows
private theorem box17503_4_gram923_run8_eq : (box17503_4_gram923_run0.bind (run row17503Orientation.signs 2 0x91839381)) = box17503_4_gram923_run8 := by decide +kernel

private theorem box17503_4_gram923_run : box17503_4_gram917_right.bind (run row17503Orientation.signs 10 0x9183938191849183a08384a1a381438184318031) = box17503_4_gram923_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x9183938191849183a08384a1a381438184318031 box17503_4_gram923_run0_eq (box17503_4_gram923_run8_eq)

private def box17503_4_gram923_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram923_run8 0 0 8 10 (-4128141779637) false).map Grid.toRows)
private def box17503_4_gram923_left : Option (Grid 11) := box17503_4_gram923_leftRows.map Grid.ofRows
private theorem box17503_4_gram923_left_eq : splitChild? row17503Orientation.signs box17503_4_gram923_run8 0 0 8 10 (-4128141779637) false = box17503_4_gram923_left := by decide +kernel

private def box17503_4_gram923_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram923_run8 0 0 8 10 (-4128141779637) true).map Grid.toRows)
private def box17503_4_gram923_right : Option (Grid 11) := box17503_4_gram923_rightRows.map Grid.ofRows
private theorem box17503_4_gram923_right_eq : splitChild? row17503Orientation.signs box17503_4_gram923_run8 0 0 8 10 (-4128141779637) true = box17503_4_gram923_right := by decide +kernel

private def box17503_4_gram924_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram923_left.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8a94191a8918393a8a941918393a87451a941918354a151a8a2859381))).map Grid.toRows)
private def box17503_4_gram924_run0 : Option (Grid 11) := box17503_4_gram924_run0Rows.map Grid.ofRows
private theorem box17503_4_gram924_run0_eq : (box17503_4_gram923_left.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8a94191a8918393a8a941918393a87451a941918354a151a8a2859381)) = box17503_4_gram924_run0 := by decide +kernel

private def box17503_4_gram924_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram924_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8a94191a8918393a8a9419183))).map Grid.toRows)
private def box17503_4_gram924_run8 : Option (Grid 11) := box17503_4_gram924_run8Rows.map Grid.ofRows
private theorem box17503_4_gram924_run8_eq : (box17503_4_gram924_run0.bind (run row17503Orientation.signs 8 0x93a891a8a94191a8a94191a8918393a8a9419183)) = box17503_4_gram924_run8 := by decide +kernel

private def box17503_4_gram924_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram924_run8.bind (run row17503Orientation.signs 2 0x93a891a8))).map Grid.toRows)
private def box17503_4_gram924_run16 : Option (Grid 11) := box17503_4_gram924_run16Rows.map Grid.ofRows
private theorem box17503_4_gram924_run16_eq : (box17503_4_gram924_run8.bind (run row17503Orientation.signs 2 0x93a891a8)) = box17503_4_gram924_run16 := by decide +kernel

private theorem box17503_4_gram924_run : box17503_4_gram923_left.bind (run row17503Orientation.signs 18 0x93a891a8a94191a8a94191a8918393a8a941918393a87451a941918354a151a8a2859381) = box17503_4_gram924_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x93a891a8a94191a8a94191a8918393a8a941918393a87451a941918354a151a8a2859381 box17503_4_gram924_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x93a891a8a94191a8a94191a8918393a8a9419183 box17503_4_gram924_run8_eq (box17503_4_gram924_run16_eq))

private def box17503_4_gram924_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram924_run16 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram924_left : Option (Grid 11) := box17503_4_gram924_leftRows.map Grid.ofRows
private theorem box17503_4_gram924_left_eq : splitChild? row17503Orientation.signs box17503_4_gram924_run16 0 0 1 10 (132287420100097) false = box17503_4_gram924_left := by decide +kernel

private def box17503_4_gram924_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram924_run16 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram924_right : Option (Grid 11) := box17503_4_gram924_rightRows.map Grid.ofRows
private theorem box17503_4_gram924_right_eq : splitChild? row17503Orientation.signs box17503_4_gram924_run16 0 0 1 10 (132287420100097) true = box17503_4_gram924_right := by decide +kernel

private def box17503_4_gram925_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram924_left.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8918387a1a371a251a94193a891a851a887a571a4918375a174a1a081a371a941))).map Grid.toRows)
private def box17503_4_gram925_run0 : Option (Grid 11) := box17503_4_gram925_run0Rows.map Grid.ofRows
private theorem box17503_4_gram925_run0_eq : (box17503_4_gram924_left.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8918387a1a371a251a94193a891a851a887a571a4918375a174a1a081a371a941)) = box17503_4_gram925_run0 := by decide +kernel

private def box17503_4_gram925_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram925_run0.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8918387a1a371a251a94193a891a851a8))).map Grid.toRows)
private def box17503_4_gram925_run8 : Option (Grid 11) := box17503_4_gram925_run8Rows.map Grid.ofRows
private theorem box17503_4_gram925_run8_eq : (box17503_4_gram925_run0.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8918387a1a371a251a94193a891a851a8)) = box17503_4_gram925_run8 := by decide +kernel

private def box17503_4_gram925_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram925_run8.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8))).map Grid.toRows)
private def box17503_4_gram925_run16 : Option (Grid 11) := box17503_4_gram925_run16Rows.map Grid.ofRows
private theorem box17503_4_gram925_run16_eq : (box17503_4_gram925_run8.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8)) = box17503_4_gram925_run16 := by decide +kernel

private def box17503_4_gram925_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram925_run16.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a8))).map Grid.toRows)
private def box17503_4_gram925_run24 : Option (Grid 11) := box17503_4_gram925_run24Rows.map Grid.ofRows
private theorem box17503_4_gram925_run24_eq : (box17503_4_gram925_run16.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a8)) = box17503_4_gram925_run24 := by decide +kernel

private def box17503_4_gram925_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram925_run24.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296))).map Grid.toRows)
private def box17503_4_gram925_run32 : Option (Grid 11) := box17503_4_gram925_run32Rows.map Grid.ofRows
private theorem box17503_4_gram925_run32_eq : (box17503_4_gram925_run24.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296)) = box17503_4_gram925_run32 := by decide +kernel

private def box17503_4_gram925_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram925_run32.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a591836072))).map Grid.toRows)
private def box17503_4_gram925_run40 : Option (Grid 11) := box17503_4_gram925_run40Rows.map Grid.ofRows
private theorem box17503_4_gram925_run40_eq : (box17503_4_gram925_run32.bind (run row17503Orientation.signs 8 0x906292a1a25121a091a890a8a098a287729682a591836072)) = box17503_4_gram925_run40 := by decide +kernel

private def box17503_4_gram925_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram925_run40.bind (run row17503Orientation.signs 4 0x906292a1a25121a0))).map Grid.toRows)
private def box17503_4_gram925_run48 : Option (Grid 11) := box17503_4_gram925_run48Rows.map Grid.ofRows
private theorem box17503_4_gram925_run48_eq : (box17503_4_gram925_run40.bind (run row17503Orientation.signs 4 0x906292a1a25121a0)) = box17503_4_gram925_run48 := by decide +kernel

private theorem box17503_4_gram925_run : box17503_4_gram924_left.bind (run row17503Orientation.signs 52 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8918387a1a371a251a94193a891a851a887a571a4918375a174a1a081a371a941) = box17503_4_gram925_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8918387a1a371a251a94193a891a851a887a571a4918375a174a1a081a371a941 box17503_4_gram925_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8918387a1a371a251a94193a891a851a8 box17503_4_gram925_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8 box17503_4_gram925_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a8 box17503_4_gram925_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296 box17503_4_gram925_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x906292a1a25121a091a890a8a098a287729682a591836072 box17503_4_gram925_run40_eq (box17503_4_gram925_run48_eq))))))

def box17503_4_gram925 : Tree 11 := .close 52 0x906292a1a25121a091a890a8a098a287729682a5918360729062a2719271a94197a893a891a87296918360729271a941903197a893a891a87296918392a1a94197a893a891a870a8918387a1a371a251a94193a891a851a887a571a4918375a174a1a081a371a941
private theorem box17503_4_gram925_checked : box17503_4_gram925.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram924_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram925_run (by decide +kernel)

private def box17503_4_gram926_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram924_right.bind (run row17503Orientation.signs 8 0x97a893a891a8918387a1a94193a891a887a5918375a154a1a251a94193a891a851a851a4918374a1a371a941a041))).map Grid.toRows)
private def box17503_4_gram926_run0 : Option (Grid 11) := box17503_4_gram926_run0Rows.map Grid.ofRows
private theorem box17503_4_gram926_run0_eq : (box17503_4_gram924_right.bind (run row17503Orientation.signs 8 0x97a893a891a8918387a1a94193a891a887a5918375a154a1a251a94193a891a851a851a4918374a1a371a941a041)) = box17503_4_gram926_run0 := by decide +kernel

private def box17503_4_gram926_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram926_run0.bind (run row17503Orientation.signs 8 0x97a893a891a8918387a1a94193a891a887a5918375a154a1a251a94193a8))).map Grid.toRows)
private def box17503_4_gram926_run8 : Option (Grid 11) := box17503_4_gram926_run8Rows.map Grid.ofRows
private theorem box17503_4_gram926_run8_eq : (box17503_4_gram926_run0.bind (run row17503Orientation.signs 8 0x97a893a891a8918387a1a94193a891a887a5918375a154a1a251a94193a8)) = box17503_4_gram926_run8 := by decide +kernel

private def box17503_4_gram926_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram926_run8.bind (run row17503Orientation.signs 7 0x97a893a891a8918387a1a94193a8))).map Grid.toRows)
private def box17503_4_gram926_run16 : Option (Grid 11) := box17503_4_gram926_run16Rows.map Grid.ofRows
private theorem box17503_4_gram926_run16_eq : (box17503_4_gram926_run8.bind (run row17503Orientation.signs 7 0x97a893a891a8918387a1a94193a8)) = box17503_4_gram926_run16 := by decide +kernel

private theorem box17503_4_gram926_run : box17503_4_gram924_right.bind (run row17503Orientation.signs 23 0x97a893a891a8918387a1a94193a891a887a5918375a154a1a251a94193a891a851a851a4918374a1a371a941a041) = box17503_4_gram926_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x97a893a891a8918387a1a94193a891a887a5918375a154a1a251a94193a891a851a851a4918374a1a371a941a041 box17503_4_gram926_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x97a893a891a8918387a1a94193a891a887a5918375a154a1a251a94193a8 box17503_4_gram926_run8_eq (box17503_4_gram926_run16_eq))

private def box17503_4_gram926_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram926_run16 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram926_left : Option (Grid 11) := box17503_4_gram926_leftRows.map Grid.ofRows
private theorem box17503_4_gram926_left_eq : splitChild? row17503Orientation.signs box17503_4_gram926_run16 0 0 1 8 (183961682953278) false = box17503_4_gram926_left := by decide +kernel

private def box17503_4_gram926_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram926_run16 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram926_right : Option (Grid 11) := box17503_4_gram926_rightRows.map Grid.ofRows
private theorem box17503_4_gram926_right_eq : splitChild? row17503Orientation.signs box17503_4_gram926_run16 0 0 1 8 (183961682953278) true = box17503_4_gram926_right := by decide +kernel

private def box17503_4_gram927_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram926_left.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a860a8a697a28772969285918395a1a941903182a097a893a891a851a8918387a1a981a381a081a9418031))).map Grid.toRows)
private def box17503_4_gram927_run0 : Option (Grid 11) := box17503_4_gram927_run0Rows.map Grid.ofRows
private theorem box17503_4_gram927_run0_eq : (box17503_4_gram926_left.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a860a8a697a28772969285918395a1a941903182a097a893a891a851a8918387a1a981a381a081a9418031)) = box17503_4_gram927_run0 := by decide +kernel

private def box17503_4_gram927_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram927_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a860a8a697a28772969285918395a1a941903182a097a893a891a8))).map Grid.toRows)
private def box17503_4_gram927_run8 : Option (Grid 11) := box17503_4_gram927_run8Rows.map Grid.ofRows
private theorem box17503_4_gram927_run8_eq : (box17503_4_gram927_run0.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a860a8a697a28772969285918395a1a941903182a097a893a891a8)) = box17503_4_gram927_run8 := by decide +kernel

private def box17503_4_gram927_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram927_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a860a8a697a28772969285))).map Grid.toRows)
private def box17503_4_gram927_run16 : Option (Grid 11) := box17503_4_gram927_run16Rows.map Grid.ofRows
private theorem box17503_4_gram927_run16_eq : (box17503_4_gram927_run8.bind (run row17503Orientation.signs 8 0x906292a1a251a94191a890a860a8a697a28772969285)) = box17503_4_gram927_run16 := by decide +kernel

private def box17503_4_gram927_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram927_run16.bind (run row17503Orientation.signs 3 0x906292a1a251))).map Grid.toRows)
private def box17503_4_gram927_run24 : Option (Grid 11) := box17503_4_gram927_run24Rows.map Grid.ofRows
private theorem box17503_4_gram927_run24_eq : (box17503_4_gram927_run16.bind (run row17503Orientation.signs 3 0x906292a1a251)) = box17503_4_gram927_run24 := by decide +kernel

private theorem box17503_4_gram927_run : box17503_4_gram926_left.bind (run row17503Orientation.signs 27 0x906292a1a251a94191a890a860a8a697a28772969285918395a1a941903182a097a893a891a851a8918387a1a981a381a081a9418031) = box17503_4_gram927_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x906292a1a251a94191a890a860a8a697a28772969285918395a1a941903182a097a893a891a851a8918387a1a981a381a081a9418031 box17503_4_gram927_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x906292a1a251a94191a890a860a8a697a28772969285918395a1a941903182a097a893a891a8 box17503_4_gram927_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x906292a1a251a94191a890a860a8a697a28772969285 box17503_4_gram927_run16_eq (box17503_4_gram927_run24_eq)))

def box17503_4_gram927 : Tree 11 := .close 27 0x906292a1a251a94191a890a860a8a697a28772969285918395a1a941903182a097a893a891a851a8918387a1a981a381a081a9418031
private theorem box17503_4_gram927_checked : box17503_4_gram927.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram926_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram927_run (by decide +kernel)

private def box17503_4_gram928_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram926_right.bind (run row17503Orientation.signs 8 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941403193a851a850a8439872968493918384a192a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_4_gram928_run0 : Option (Grid 11) := box17503_4_gram928_run0Rows.map Grid.ofRows
private theorem box17503_4_gram928_run0_eq : (box17503_4_gram926_right.bind (run row17503Orientation.signs 8 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941403193a851a850a8439872968493918384a192a1a3814381a081508190318031)) = box17503_4_gram928_run0 := by decide +kernel

private def box17503_4_gram928_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram928_run0.bind (run row17503Orientation.signs 8 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941403193a851a850a84398729684939183))).map Grid.toRows)
private def box17503_4_gram928_run8 : Option (Grid 11) := box17503_4_gram928_run8Rows.map Grid.ofRows
private theorem box17503_4_gram928_run8_eq : (box17503_4_gram928_run0.bind (run row17503Orientation.signs 8 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941403193a851a850a84398729684939183)) = box17503_4_gram928_run8 := by decide +kernel

private def box17503_4_gram928_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram928_run8.bind (run row17503Orientation.signs 8 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941))).map Grid.toRows)
private def box17503_4_gram928_run16 : Option (Grid 11) := box17503_4_gram928_run16Rows.map Grid.ofRows
private theorem box17503_4_gram928_run16_eq : (box17503_4_gram928_run8.bind (run row17503Orientation.signs 8 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941)) = box17503_4_gram928_run16 := by decide +kernel

private def box17503_4_gram928_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram928_run16.bind (run row17503Orientation.signs 8 0x5420421050a8a0984098849321939052a94195414031324093a8))).map Grid.toRows)
private def box17503_4_gram928_run24 : Option (Grid 11) := box17503_4_gram928_run24Rows.map Grid.ofRows
private theorem box17503_4_gram928_run24_eq : (box17503_4_gram928_run16.bind (run row17503Orientation.signs 8 0x5420421050a8a0984098849321939052a94195414031324093a8)) = box17503_4_gram928_run24 := by decide +kernel

private def box17503_4_gram928_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram928_run24.bind (run row17503Orientation.signs 5 0x5420421050a8a0984098))).map Grid.toRows)
private def box17503_4_gram928_run32 : Option (Grid 11) := box17503_4_gram928_run32Rows.map Grid.ofRows
private theorem box17503_4_gram928_run32_eq : (box17503_4_gram928_run24.bind (run row17503Orientation.signs 5 0x5420421050a8a0984098)) = box17503_4_gram928_run32 := by decide +kernel

private theorem box17503_4_gram928_run : box17503_4_gram926_right.bind (run row17503Orientation.signs 37 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941403193a851a850a8439872968493918384a192a1a3814381a081508190318031) = box17503_4_gram928_run32 :=
  run_from_eq row17503Orientation.signs 8 29 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941403193a851a850a8439872968493918384a192a1a3814381a081508190318031 box17503_4_gram928_run0_eq (run_from_eq row17503Orientation.signs 8 21 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941403193a851a850a84398729684939183 box17503_4_gram928_run8_eq (run_from_eq row17503Orientation.signs 8 13 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941 box17503_4_gram928_run16_eq (run_from_eq row17503Orientation.signs 8 5 0x5420421050a8a0984098849321939052a94195414031324093a8 box17503_4_gram928_run24_eq (box17503_4_gram928_run32_eq))))

def box17503_4_gram928 : Tree 11 := .close 37 0x5420421050a8a0984098849321939052a94195414031324093a891a84276918354a1438172514251a941403193a851a850a8439872968493918384a192a1a3814381a081508190318031
private theorem box17503_4_gram928_checked : box17503_4_gram928.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram926_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram928_run (by decide +kernel)

def box17503_4_gram926 : Tree 11 := .split 23 0x97a893a891a8918387a1a94193a891a887a5918375a154a1a251a94193a891a851a851a4918374a1a371a941a041 1 8 (183961682953278) box17503_4_gram927 box17503_4_gram928
private theorem box17503_4_gram926_checked : box17503_4_gram926.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram924_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram926_run box17503_4_gram926_left_eq box17503_4_gram926_right_eq box17503_4_gram927_checked box17503_4_gram928_checked

def box17503_4_gram924 : Tree 11 := .split 18 0x93a891a8a94191a8a94191a8918393a8a941918393a87451a941918354a151a8a2859381 1 10 (132287420100097) box17503_4_gram925 box17503_4_gram926
private theorem box17503_4_gram924_checked : box17503_4_gram924.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram923_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram924_run box17503_4_gram924_left_eq box17503_4_gram924_right_eq box17503_4_gram925_checked box17503_4_gram926_checked

private def box17503_4_gram929_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram923_right.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a94151a850a8a387a285918487a384a19381a081))).map Grid.toRows)
private def box17503_4_gram929_run0 : Option (Grid 11) := box17503_4_gram929_run0Rows.map Grid.ofRows
private theorem box17503_4_gram929_run0_eq : (box17503_4_gram923_right.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a94151a850a8a387a285918487a384a19381a081)) = box17503_4_gram929_run0 := by decide +kernel

private def box17503_4_gram929_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram929_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a94151a8))).map Grid.toRows)
private def box17503_4_gram929_run8 : Option (Grid 11) := box17503_4_gram929_run8Rows.map Grid.ofRows
private theorem box17503_4_gram929_run8_eq : (box17503_4_gram929_run0.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a94151a8)) = box17503_4_gram929_run8 := by decide +kernel

private def box17503_4_gram929_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram929_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a94191a89183a94193a891a89183))).map Grid.toRows)
private def box17503_4_gram929_run16 : Option (Grid 11) := box17503_4_gram929_run16Rows.map Grid.ofRows
private theorem box17503_4_gram929_run16_eq : (box17503_4_gram929_run8.bind (run row17503Orientation.signs 8 0x91a89183a94193a891a8a94191a89183a94193a891a89183)) = box17503_4_gram929_run16 := by decide +kernel

private def box17503_4_gram929_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram929_run16.bind (run row17503Orientation.signs 4 0x91a89183a94193a8))).map Grid.toRows)
private def box17503_4_gram929_run24 : Option (Grid 11) := box17503_4_gram929_run24Rows.map Grid.ofRows
private theorem box17503_4_gram929_run24_eq : (box17503_4_gram929_run16.bind (run row17503Orientation.signs 4 0x91a89183a94193a8)) = box17503_4_gram929_run24 := by decide +kernel

private theorem box17503_4_gram929_run : box17503_4_gram923_right.bind (run row17503Orientation.signs 28 0x91a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a94151a850a8a387a285918487a384a19381a081) = box17503_4_gram929_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x91a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a94151a850a8a387a285918487a384a19381a081 box17503_4_gram929_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x91a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a94151a8 box17503_4_gram929_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x91a89183a94193a891a8a94191a89183a94193a891a89183 box17503_4_gram929_run16_eq (box17503_4_gram929_run24_eq)))

private def box17503_4_gram929_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram929_run24 0 0 1 10 (132287420100097) false).map Grid.toRows)
private def box17503_4_gram929_left : Option (Grid 11) := box17503_4_gram929_leftRows.map Grid.ofRows
private theorem box17503_4_gram929_left_eq : splitChild? row17503Orientation.signs box17503_4_gram929_run24 0 0 1 10 (132287420100097) false = box17503_4_gram929_left := by decide +kernel

private def box17503_4_gram929_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram929_run24 0 0 1 10 (132287420100097) true).map Grid.toRows)
private def box17503_4_gram929_right : Option (Grid 11) := box17503_4_gram929_rightRows.map Grid.ofRows
private theorem box17503_4_gram929_right_eq : splitChild? row17503Orientation.signs box17503_4_gram929_run24 0 0 1 10 (132287420100097) true = box17503_4_gram929_right := by decide +kernel

private def box17503_4_gram930_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram929_left.bind (run row17503Orientation.signs 8 0x4310409890766054607254a1657190317031403197a875a871a851a870a850a84398729687a5619497a175a184a192a1a981a081a251a941))).map Grid.toRows)
private def box17503_4_gram930_run0 : Option (Grid 11) := box17503_4_gram930_run0Rows.map Grid.ofRows
private theorem box17503_4_gram930_run0_eq : (box17503_4_gram929_left.bind (run row17503Orientation.signs 8 0x4310409890766054607254a1657190317031403197a875a871a851a870a850a84398729687a5619497a175a184a192a1a981a081a251a941)) = box17503_4_gram930_run0 := by decide +kernel

private def box17503_4_gram930_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram930_run0.bind (run row17503Orientation.signs 8 0x4310409890766054607254a1657190317031403197a875a871a851a870a850a84398729687a56194))).map Grid.toRows)
private def box17503_4_gram930_run8 : Option (Grid 11) := box17503_4_gram930_run8Rows.map Grid.ofRows
private theorem box17503_4_gram930_run8_eq : (box17503_4_gram930_run0.bind (run row17503Orientation.signs 8 0x4310409890766054607254a1657190317031403197a875a871a851a870a850a84398729687a56194)) = box17503_4_gram930_run8 := by decide +kernel

private def box17503_4_gram930_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram930_run8.bind (run row17503Orientation.signs 8 0x4310409890766054607254a1657190317031403197a875a8))).map Grid.toRows)
private def box17503_4_gram930_run16 : Option (Grid 11) := box17503_4_gram930_run16Rows.map Grid.ofRows
private theorem box17503_4_gram930_run16_eq : (box17503_4_gram930_run8.bind (run row17503Orientation.signs 8 0x4310409890766054607254a1657190317031403197a875a8)) = box17503_4_gram930_run16 := by decide +kernel

private def box17503_4_gram930_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram930_run16.bind (run row17503Orientation.signs 4 0x4310409890766054))).map Grid.toRows)
private def box17503_4_gram930_run24 : Option (Grid 11) := box17503_4_gram930_run24Rows.map Grid.ofRows
private theorem box17503_4_gram930_run24_eq : (box17503_4_gram930_run16.bind (run row17503Orientation.signs 4 0x4310409890766054)) = box17503_4_gram930_run24 := by decide +kernel

private theorem box17503_4_gram930_run : box17503_4_gram929_left.bind (run row17503Orientation.signs 28 0x4310409890766054607254a1657190317031403197a875a871a851a870a850a84398729687a5619497a175a184a192a1a981a081a251a941) = box17503_4_gram930_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x4310409890766054607254a1657190317031403197a875a871a851a870a850a84398729687a5619497a175a184a192a1a981a081a251a941 box17503_4_gram930_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x4310409890766054607254a1657190317031403197a875a871a851a870a850a84398729687a56194 box17503_4_gram930_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x4310409890766054607254a1657190317031403197a875a8 box17503_4_gram930_run16_eq (box17503_4_gram930_run24_eq)))

def box17503_4_gram930 : Tree 11 := .close 28 0x4310409890766054607254a1657190317031403197a875a871a851a870a850a84398729687a5619497a175a184a192a1a981a081a251a941
private theorem box17503_4_gram930_checked : box17503_4_gram930.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram929_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram930_run (by decide +kernel)

private def box17503_4_gram931_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram929_right.bind (run row17503Orientation.signs 8 0x90629251954195a86054607290a870a87296978387a154a192a16571a251a9419031403175a893a891a851a8439887a551a475a184a1a391a941))).map Grid.toRows)
private def box17503_4_gram931_run0 : Option (Grid 11) := box17503_4_gram931_run0Rows.map Grid.ofRows
private theorem box17503_4_gram931_run0_eq : (box17503_4_gram929_right.bind (run row17503Orientation.signs 8 0x90629251954195a86054607290a870a87296978387a154a192a16571a251a9419031403175a893a891a851a8439887a551a475a184a1a391a941)) = box17503_4_gram931_run0 := by decide +kernel

private def box17503_4_gram931_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram931_run0.bind (run row17503Orientation.signs 8 0x90629251954195a86054607290a870a87296978387a154a192a16571a251a9419031403175a893a891a8))).map Grid.toRows)
private def box17503_4_gram931_run8 : Option (Grid 11) := box17503_4_gram931_run8Rows.map Grid.ofRows
private theorem box17503_4_gram931_run8_eq : (box17503_4_gram931_run0.bind (run row17503Orientation.signs 8 0x90629251954195a86054607290a870a87296978387a154a192a16571a251a9419031403175a893a891a8)) = box17503_4_gram931_run8 := by decide +kernel

private def box17503_4_gram931_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram931_run8.bind (run row17503Orientation.signs 8 0x90629251954195a86054607290a870a87296978387a154a192a1))).map Grid.toRows)
private def box17503_4_gram931_run16 : Option (Grid 11) := box17503_4_gram931_run16Rows.map Grid.ofRows
private theorem box17503_4_gram931_run16_eq : (box17503_4_gram931_run8.bind (run row17503Orientation.signs 8 0x90629251954195a86054607290a870a87296978387a154a192a1)) = box17503_4_gram931_run16 := by decide +kernel

private def box17503_4_gram931_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram931_run16.bind (run row17503Orientation.signs 5 0x90629251954195a86054))).map Grid.toRows)
private def box17503_4_gram931_run24 : Option (Grid 11) := box17503_4_gram931_run24Rows.map Grid.ofRows
private theorem box17503_4_gram931_run24_eq : (box17503_4_gram931_run16.bind (run row17503Orientation.signs 5 0x90629251954195a86054)) = box17503_4_gram931_run24 := by decide +kernel

private theorem box17503_4_gram931_run : box17503_4_gram929_right.bind (run row17503Orientation.signs 29 0x90629251954195a86054607290a870a87296978387a154a192a16571a251a9419031403175a893a891a851a8439887a551a475a184a1a391a941) = box17503_4_gram931_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x90629251954195a86054607290a870a87296978387a154a192a16571a251a9419031403175a893a891a851a8439887a551a475a184a1a391a941 box17503_4_gram931_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x90629251954195a86054607290a870a87296978387a154a192a16571a251a9419031403175a893a891a8 box17503_4_gram931_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x90629251954195a86054607290a870a87296978387a154a192a1 box17503_4_gram931_run16_eq (box17503_4_gram931_run24_eq)))

def box17503_4_gram931 : Tree 11 := .close 29 0x90629251954195a86054607290a870a87296978387a154a192a16571a251a9419031403175a893a891a851a8439887a551a475a184a1a391a941
private theorem box17503_4_gram931_checked : box17503_4_gram931.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram929_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram931_run (by decide +kernel)

def box17503_4_gram929 : Tree 11 := .split 28 0x91a89183a94193a891a8a94191a89183a94193a891a89183a94193a891a8a941918393a8a94151a850a8a387a285918487a384a19381a081 1 10 (132287420100097) box17503_4_gram930 box17503_4_gram931
private theorem box17503_4_gram929_checked : box17503_4_gram929.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram923_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram929_run box17503_4_gram929_left_eq box17503_4_gram929_right_eq box17503_4_gram930_checked box17503_4_gram931_checked

def box17503_4_gram923 : Tree 11 := .split 10 0x9183938191849183a08384a1a381438184318031 8 10 (-4128141779637) box17503_4_gram924 box17503_4_gram929
private theorem box17503_4_gram923_checked : box17503_4_gram923.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram917_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram923_run box17503_4_gram923_left_eq box17503_4_gram923_right_eq box17503_4_gram924_checked box17503_4_gram929_checked

def box17503_4_gram917 : Tree 11 := .split 6 0x84a554a151a851a4a371a041 1 8 (171556306646228) box17503_4_gram918 box17503_4_gram923
private theorem box17503_4_gram917_checked : box17503_4_gram917.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram911_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram917_run box17503_4_gram917_left_eq box17503_4_gram917_right_eq box17503_4_gram918_checked box17503_4_gram923_checked

def box17503_4_gram911 : Tree 11 := .split 1 0xa083 1 10 (119471492268051) box17503_4_gram912 box17503_4_gram917
theorem box17503_4_gram911_checked : box17503_4_gram911.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram875_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram911_run box17503_4_gram911_left_eq box17503_4_gram911_right_eq box17503_4_gram912_checked box17503_4_gram917_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
