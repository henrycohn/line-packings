module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box10.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part14.Row8145Box10.Bounds

/-! # Gram checks for row 8145 on coherence interval 10

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box8145_10_gram18_run : box8145_10_gram0_right.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram0_right :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram0_right

private def box8145_10_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram0_right 0 0 4 5 (114884056888827) false).map Grid.toRows)
private def box8145_10_gram18_left : Option (Grid 12) := box8145_10_gram18_leftRows.map Grid.ofRows
private theorem box8145_10_gram18_left_eq : splitChild? row8145Orientation.signs box8145_10_gram0_right 0 0 4 5 (114884056888827) false = box8145_10_gram18_left := by decide +kernel

private def box8145_10_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram0_right 0 0 4 5 (114884056888827) true).map Grid.toRows)
private def box8145_10_gram18_right : Option (Grid 12) := box8145_10_gram18_rightRows.map Grid.ofRows
private theorem box8145_10_gram18_right_eq : splitChild? row8145Orientation.signs box8145_10_gram0_right 0 0 4 5 (114884056888827) true = box8145_10_gram18_right := by decide +kernel

private theorem box8145_10_gram19_run : box8145_10_gram18_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram18_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram18_left

private def box8145_10_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram18_left 0 0 5 6 (109098606414040) false).map Grid.toRows)
private def box8145_10_gram19_left : Option (Grid 12) := box8145_10_gram19_leftRows.map Grid.ofRows
private theorem box8145_10_gram19_left_eq : splitChild? row8145Orientation.signs box8145_10_gram18_left 0 0 5 6 (109098606414040) false = box8145_10_gram19_left := by decide +kernel

private def box8145_10_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram18_left 0 0 5 6 (109098606414040) true).map Grid.toRows)
private def box8145_10_gram19_right : Option (Grid 12) := box8145_10_gram19_rightRows.map Grid.ofRows
private theorem box8145_10_gram19_right_eq : splitChild? row8145Orientation.signs box8145_10_gram18_left 0 0 5 6 (109098606414040) true = box8145_10_gram19_right := by decide +kernel

private theorem box8145_10_gram20_run : box8145_10_gram19_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram19_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram19_left

private def box8145_10_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram19_left 0 0 1 5 (136429311912781) false).map Grid.toRows)
private def box8145_10_gram20_left : Option (Grid 12) := box8145_10_gram20_leftRows.map Grid.ofRows
private theorem box8145_10_gram20_left_eq : splitChild? row8145Orientation.signs box8145_10_gram19_left 0 0 1 5 (136429311912781) false = box8145_10_gram20_left := by decide +kernel

private def box8145_10_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram19_left 0 0 1 5 (136429311912781) true).map Grid.toRows)
private def box8145_10_gram20_right : Option (Grid 12) := box8145_10_gram20_rightRows.map Grid.ofRows
private theorem box8145_10_gram20_right_eq : splitChild? row8145Orientation.signs box8145_10_gram19_left 0 0 1 5 (136429311912781) true = box8145_10_gram20_right := by decide +kernel

private theorem box8145_10_gram21_run : box8145_10_gram20_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram20_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram20_left

private def box8145_10_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram20_left 0 0 4 5 (69644887876538) false).map Grid.toRows)
private def box8145_10_gram21_left : Option (Grid 12) := box8145_10_gram21_leftRows.map Grid.ofRows
private theorem box8145_10_gram21_left_eq : splitChild? row8145Orientation.signs box8145_10_gram20_left 0 0 4 5 (69644887876538) false = box8145_10_gram21_left := by decide +kernel

private def box8145_10_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram20_left 0 0 4 5 (69644887876538) true).map Grid.toRows)
private def box8145_10_gram21_right : Option (Grid 12) := box8145_10_gram21_rightRows.map Grid.ofRows
private theorem box8145_10_gram21_right_eq : splitChild? row8145Orientation.signs box8145_10_gram20_left 0 0 4 5 (69644887876538) true = box8145_10_gram21_right := by decide +kernel

private theorem box8145_10_gram22_run : box8145_10_gram21_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram21_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram21_left

private def box8145_10_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram21_left 0 0 5 6 (66752162639145) false).map Grid.toRows)
private def box8145_10_gram22_left : Option (Grid 12) := box8145_10_gram22_leftRows.map Grid.ofRows
private theorem box8145_10_gram22_left_eq : splitChild? row8145Orientation.signs box8145_10_gram21_left 0 0 5 6 (66752162639145) false = box8145_10_gram22_left := by decide +kernel

private def box8145_10_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram21_left 0 0 5 6 (66752162639145) true).map Grid.toRows)
private def box8145_10_gram22_right : Option (Grid 12) := box8145_10_gram22_rightRows.map Grid.ofRows
private theorem box8145_10_gram22_right_eq : splitChild? row8145Orientation.signs box8145_10_gram21_left 0 0 5 6 (66752162639145) true = box8145_10_gram22_right := by decide +kernel

private def box8145_10_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram22_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_10_gram23_run0 : Option (Grid 12) := box8145_10_gram23_run0Rows.map Grid.ofRows
private theorem box8145_10_gram23_run0_eq : (box8145_10_gram22_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_10_gram23_run0 := by decide +kernel

private theorem box8145_10_gram23_run : box8145_10_gram22_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_10_gram23_run0 :=
  box8145_10_gram23_run0_eq

def box8145_10_gram23 : Tree 12 := .close 2 0xa652a265
private theorem box8145_10_gram23_checked : box8145_10_gram23.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram22_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram23_run (by decide +kernel)

private def box8145_10_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram22_right.bind (run row8145Orientation.signs 1 0xa265))).map Grid.toRows)
private def box8145_10_gram24_run0 : Option (Grid 12) := box8145_10_gram24_run0Rows.map Grid.ofRows
private theorem box8145_10_gram24_run0_eq : (box8145_10_gram22_right.bind (run row8145Orientation.signs 1 0xa265)) = box8145_10_gram24_run0 := by decide +kernel

private theorem box8145_10_gram24_run : box8145_10_gram22_right.bind (run row8145Orientation.signs 1 0xa265) = box8145_10_gram24_run0 :=
  box8145_10_gram24_run0_eq

private def box8145_10_gram24_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram24_run0 0 0 1 5 (100718128811784) false).map Grid.toRows)
private def box8145_10_gram24_left : Option (Grid 12) := box8145_10_gram24_leftRows.map Grid.ofRows
private theorem box8145_10_gram24_left_eq : splitChild? row8145Orientation.signs box8145_10_gram24_run0 0 0 1 5 (100718128811784) false = box8145_10_gram24_left := by decide +kernel

private def box8145_10_gram24_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram24_run0 0 0 1 5 (100718128811784) true).map Grid.toRows)
private def box8145_10_gram24_right : Option (Grid 12) := box8145_10_gram24_rightRows.map Grid.ofRows
private theorem box8145_10_gram24_right_eq : splitChild? row8145Orientation.signs box8145_10_gram24_run0 0 0 1 5 (100718128811784) true = box8145_10_gram24_right := by decide +kernel

private def box8145_10_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram24_left.bind (run row8145Orientation.signs 10 0x5042405150424051504240515042405150424051))).map Grid.toRows)
private def box8145_10_gram25_run0 : Option (Grid 12) := box8145_10_gram25_run0Rows.map Grid.ofRows
private theorem box8145_10_gram25_run0_eq : (box8145_10_gram24_left.bind (run row8145Orientation.signs 10 0x5042405150424051504240515042405150424051)) = box8145_10_gram25_run0 := by decide +kernel

private theorem box8145_10_gram25_run : box8145_10_gram24_left.bind (run row8145Orientation.signs 10 0x5042405150424051504240515042405150424051) = box8145_10_gram25_run0 :=
  box8145_10_gram25_run0_eq

private def box8145_10_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram25_run0 0 0 4 5 (47025303370394) false).map Grid.toRows)
private def box8145_10_gram25_left : Option (Grid 12) := box8145_10_gram25_leftRows.map Grid.ofRows
private theorem box8145_10_gram25_left_eq : splitChild? row8145Orientation.signs box8145_10_gram25_run0 0 0 4 5 (47025303370394) false = box8145_10_gram25_left := by decide +kernel

private def box8145_10_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram25_run0 0 0 4 5 (47025303370394) true).map Grid.toRows)
private def box8145_10_gram25_right : Option (Grid 12) := box8145_10_gram25_rightRows.map Grid.ofRows
private theorem box8145_10_gram25_right_eq : splitChild? row8145Orientation.signs box8145_10_gram25_run0 0 0 4 5 (47025303370394) true = box8145_10_gram25_right := by decide +kernel

private def box8145_10_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram25_left.bind (run row8145Orientation.signs 32 0x605283426152a4325341804121304310321043514051534021303210a3876054a39283425042405193212130321082a6a36250424051824121306320321086b99654865463549254915421546054a452504240519341504153104310))).map Grid.toRows)
private def box8145_10_gram26_run0 : Option (Grid 12) := box8145_10_gram26_run0Rows.map Grid.ofRows
private theorem box8145_10_gram26_run0_eq : (box8145_10_gram25_left.bind (run row8145Orientation.signs 32 0x605283426152a4325341804121304310321043514051534021303210a3876054a39283425042405193212130321082a6a36250424051824121306320321086b99654865463549254915421546054a452504240519341504153104310)) = box8145_10_gram26_run0 := by decide +kernel

private def box8145_10_gram26_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram26_run0.bind (run row8145Orientation.signs 14 0x605283426152a4325341804121304310321043514051534021303210))).map Grid.toRows)
private def box8145_10_gram26_run32 : Option (Grid 12) := box8145_10_gram26_run32Rows.map Grid.ofRows
private theorem box8145_10_gram26_run32_eq : (box8145_10_gram26_run0.bind (run row8145Orientation.signs 14 0x605283426152a4325341804121304310321043514051534021303210)) = box8145_10_gram26_run32 := by decide +kernel

private theorem box8145_10_gram26_run : box8145_10_gram25_left.bind (run row8145Orientation.signs 46 0x605283426152a4325341804121304310321043514051534021303210a3876054a39283425042405193212130321082a6a36250424051824121306320321086b99654865463549254915421546054a452504240519341504153104310) = box8145_10_gram26_run32 :=
  run_from_eq row8145Orientation.signs 32 14 0x605283426152a4325341804121304310321043514051534021303210a3876054a39283425042405193212130321082a6a36250424051824121306320321086b99654865463549254915421546054a452504240519341504153104310 box8145_10_gram26_run0_eq (box8145_10_gram26_run32_eq)

private def box8145_10_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram26_run32 0 0 5 6 (87925384526592) false).map Grid.toRows)
private def box8145_10_gram26_left : Option (Grid 12) := box8145_10_gram26_leftRows.map Grid.ofRows
private theorem box8145_10_gram26_left_eq : splitChild? row8145Orientation.signs box8145_10_gram26_run32 0 0 5 6 (87925384526592) false = box8145_10_gram26_left := by decide +kernel

private def box8145_10_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram26_run32 0 0 5 6 (87925384526592) true).map Grid.toRows)
private def box8145_10_gram26_right : Option (Grid 12) := box8145_10_gram26_rightRows.map Grid.ofRows
private theorem box8145_10_gram26_right_eq : splitChild? row8145Orientation.signs box8145_10_gram26_run32 0 0 5 6 (87925384526592) true = box8145_10_gram26_right := by decide +kernel

private def box8145_10_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram26_left.bind (run row8145Orientation.signs 21 0x7431743043a870a471a3a362a0626352a152534263212130321074a842a6a465a2652165635461546054))).map Grid.toRows)
private def box8145_10_gram27_run0 : Option (Grid 12) := box8145_10_gram27_run0Rows.map Grid.ofRows
private theorem box8145_10_gram27_run0_eq : (box8145_10_gram26_left.bind (run row8145Orientation.signs 21 0x7431743043a870a471a3a362a0626352a152534263212130321074a842a6a465a2652165635461546054)) = box8145_10_gram27_run0 := by decide +kernel

private theorem box8145_10_gram27_run : box8145_10_gram26_left.bind (run row8145Orientation.signs 21 0x7431743043a870a471a3a362a0626352a152534263212130321074a842a6a465a2652165635461546054) = box8145_10_gram27_run0 :=
  box8145_10_gram27_run0_eq

def box8145_10_gram27 : Tree 12 := .close 21 0x7431743043a870a471a3a362a0626352a152534263212130321074a842a6a465a2652165635461546054
private theorem box8145_10_gram27_checked : box8145_10_gram27.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram26_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram27_run (by decide +kernel)

private def box8145_10_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram26_right.bind (run row8145Orientation.signs 20 0x504242514051504121305410321040a842a6a465a2652165806551648654a0625062615260528032))).map Grid.toRows)
private def box8145_10_gram28_run0 : Option (Grid 12) := box8145_10_gram28_run0Rows.map Grid.ofRows
private theorem box8145_10_gram28_run0_eq : (box8145_10_gram26_right.bind (run row8145Orientation.signs 20 0x504242514051504121305410321040a842a6a465a2652165806551648654a0625062615260528032)) = box8145_10_gram28_run0 := by decide +kernel

private theorem box8145_10_gram28_run : box8145_10_gram26_right.bind (run row8145Orientation.signs 20 0x504242514051504121305410321040a842a6a465a2652165806551648654a0625062615260528032) = box8145_10_gram28_run0 :=
  box8145_10_gram28_run0_eq

def box8145_10_gram28 : Tree 12 := .close 20 0x504242514051504121305410321040a842a6a465a2652165806551648654a0625062615260528032
private theorem box8145_10_gram28_checked : box8145_10_gram28.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram26_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram28_run (by decide +kernel)

def box8145_10_gram26 : Tree 12 := .split 46 0x605283426152a4325341804121304310321043514051534021303210a3876054a39283425042405193212130321082a6a36250424051824121306320321086b99654865463549254915421546054a452504240519341504153104310 5 6 (87925384526592) box8145_10_gram27 box8145_10_gram28
private theorem box8145_10_gram26_checked : box8145_10_gram26.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram25_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram26_run box8145_10_gram26_left_eq box8145_10_gram26_right_eq box8145_10_gram27_checked box8145_10_gram28_checked

private def box8145_10_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram25_right.bind (run row8145Orientation.signs 32 0x743272412130321072a972a57465218471a3a3924382754182412130321093877465218471a3a392a362a152834275416341824193216321713021304310321070a9a387a18421848192a062a05283425042829190516051405182412130321082a9a4b874b882a6b46575648654925491542154a4525042405193414310))).map Grid.toRows)
private def box8145_10_gram29_run0 : Option (Grid 12) := box8145_10_gram29_run0Rows.map Grid.ofRows
private theorem box8145_10_gram29_run0_eq : (box8145_10_gram25_right.bind (run row8145Orientation.signs 32 0x743272412130321072a972a57465218471a3a3924382754182412130321093877465218471a3a392a362a152834275416341824193216321713021304310321070a9a387a18421848192a062a05283425042829190516051405182412130321082a9a4b874b882a6b46575648654925491542154a4525042405193414310)) = box8145_10_gram29_run0 := by decide +kernel

private def box8145_10_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram29_run0.bind (run row8145Orientation.signs 31 0x743272412130321072a972a57465218471a3a3924382754182412130321093877465218471a3a392a362a152834275416341824193216321713021304310))).map Grid.toRows)
private def box8145_10_gram29_run32 : Option (Grid 12) := box8145_10_gram29_run32Rows.map Grid.ofRows
private theorem box8145_10_gram29_run32_eq : (box8145_10_gram29_run0.bind (run row8145Orientation.signs 31 0x743272412130321072a972a57465218471a3a3924382754182412130321093877465218471a3a392a362a152834275416341824193216321713021304310)) = box8145_10_gram29_run32 := by decide +kernel

private theorem box8145_10_gram29_run : box8145_10_gram25_right.bind (run row8145Orientation.signs 63 0x743272412130321072a972a57465218471a3a3924382754182412130321093877465218471a3a392a362a152834275416341824193216321713021304310321070a9a387a18421848192a062a05283425042829190516051405182412130321082a9a4b874b882a6b46575648654925491542154a4525042405193414310) = box8145_10_gram29_run32 :=
  run_from_eq row8145Orientation.signs 32 31 0x743272412130321072a972a57465218471a3a3924382754182412130321093877465218471a3a392a362a152834275416341824193216321713021304310321070a9a387a18421848192a062a05283425042829190516051405182412130321082a9a4b874b882a6b46575648654925491542154a4525042405193414310 box8145_10_gram29_run0_eq (box8145_10_gram29_run32_eq)

def box8145_10_gram29 : Tree 12 := .close 63 0x743272412130321072a972a57465218471a3a3924382754182412130321093877465218471a3a392a362a152834275416341824193216321713021304310321070a9a387a18421848192a062a05283425042829190516051405182412130321082a9a4b874b882a6b46575648654925491542154a4525042405193414310
private theorem box8145_10_gram29_checked : box8145_10_gram29.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram25_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram29_run (by decide +kernel)

def box8145_10_gram25 : Tree 12 := .split 10 0x5042405150424051504240515042405150424051 4 5 (47025303370394) box8145_10_gram26 box8145_10_gram29
private theorem box8145_10_gram25_checked : box8145_10_gram25.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram24_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram25_run box8145_10_gram25_left_eq box8145_10_gram25_right_eq box8145_10_gram26_checked box8145_10_gram29_checked

private def box8145_10_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram24_right.bind (run row8145Orientation.signs 7 0x5042405150424051504240515041))).map Grid.toRows)
private def box8145_10_gram30_run0 : Option (Grid 12) := box8145_10_gram30_run0Rows.map Grid.ofRows
private theorem box8145_10_gram30_run0_eq : (box8145_10_gram24_right.bind (run row8145Orientation.signs 7 0x5042405150424051504240515041)) = box8145_10_gram30_run0 := by decide +kernel

private theorem box8145_10_gram30_run : box8145_10_gram24_right.bind (run row8145Orientation.signs 7 0x5042405150424051504240515041) = box8145_10_gram30_run0 :=
  box8145_10_gram30_run0_eq

private def box8145_10_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram30_run0 0 0 4 5 (47025303370394) false).map Grid.toRows)
private def box8145_10_gram30_left : Option (Grid 12) := box8145_10_gram30_leftRows.map Grid.ofRows
private theorem box8145_10_gram30_left_eq : splitChild? row8145Orientation.signs box8145_10_gram30_run0 0 0 4 5 (47025303370394) false = box8145_10_gram30_left := by decide +kernel

private def box8145_10_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram30_run0 0 0 4 5 (47025303370394) true).map Grid.toRows)
private def box8145_10_gram30_right : Option (Grid 12) := box8145_10_gram30_rightRows.map Grid.ofRows
private theorem box8145_10_gram30_right_eq : splitChild? row8145Orientation.signs box8145_10_gram30_run0 0 0 4 5 (47025303370394) true = box8145_10_gram30_right := by decide +kernel

private def box8145_10_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram30_left.bind (run row8145Orientation.signs 3 0x541040525041))).map Grid.toRows)
private def box8145_10_gram31_run0 : Option (Grid 12) := box8145_10_gram31_run0Rows.map Grid.ofRows
private theorem box8145_10_gram31_run0_eq : (box8145_10_gram30_left.bind (run row8145Orientation.signs 3 0x541040525041)) = box8145_10_gram31_run0 := by decide +kernel

private theorem box8145_10_gram31_run : box8145_10_gram30_left.bind (run row8145Orientation.signs 3 0x541040525041) = box8145_10_gram31_run0 :=
  box8145_10_gram31_run0_eq

def box8145_10_gram31 : Tree 12 := .close 3 0x541040525041
private theorem box8145_10_gram31_checked : box8145_10_gram31.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram30_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram31_run (by decide +kernel)

private def box8145_10_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram30_right.bind (run row8145Orientation.signs 15 0x70417430713070a99054a052504290514051904150414310915450424051))).map Grid.toRows)
private def box8145_10_gram32_run0 : Option (Grid 12) := box8145_10_gram32_run0Rows.map Grid.ofRows
private theorem box8145_10_gram32_run0_eq : (box8145_10_gram30_right.bind (run row8145Orientation.signs 15 0x70417430713070a99054a052504290514051904150414310915450424051)) = box8145_10_gram32_run0 := by decide +kernel

private theorem box8145_10_gram32_run : box8145_10_gram30_right.bind (run row8145Orientation.signs 15 0x70417430713070a99054a052504290514051904150414310915450424051) = box8145_10_gram32_run0 :=
  box8145_10_gram32_run0_eq

def box8145_10_gram32 : Tree 12 := .close 15 0x70417430713070a99054a052504290514051904150414310915450424051
private theorem box8145_10_gram32_checked : box8145_10_gram32.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram30_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram32_run (by decide +kernel)

def box8145_10_gram30 : Tree 12 := .split 7 0x5042405150424051504240515041 4 5 (47025303370394) box8145_10_gram31 box8145_10_gram32
private theorem box8145_10_gram30_checked : box8145_10_gram30.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram24_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram30_run box8145_10_gram30_left_eq box8145_10_gram30_right_eq box8145_10_gram31_checked box8145_10_gram32_checked

def box8145_10_gram24 : Tree 12 := .split 1 0xa265 1 5 (100718128811784) box8145_10_gram25 box8145_10_gram30
private theorem box8145_10_gram24_checked : box8145_10_gram24.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram22_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram24_run box8145_10_gram24_left_eq box8145_10_gram24_right_eq box8145_10_gram25_checked box8145_10_gram30_checked

def box8145_10_gram22 : Tree 12 := .split 0 0x0 5 6 (66752162639145) box8145_10_gram23 box8145_10_gram24
private theorem box8145_10_gram22_checked : box8145_10_gram22.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram21_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram22_run box8145_10_gram22_left_eq box8145_10_gram22_right_eq box8145_10_gram23_checked box8145_10_gram24_checked

private def box8145_10_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram21_right.bind (run row8145Orientation.signs 4 0x925482549154a452))).map Grid.toRows)
private def box8145_10_gram33_run0 : Option (Grid 12) := box8145_10_gram33_run0Rows.map Grid.ofRows
private theorem box8145_10_gram33_run0_eq : (box8145_10_gram21_right.bind (run row8145Orientation.signs 4 0x925482549154a452)) = box8145_10_gram33_run0 := by decide +kernel

private theorem box8145_10_gram33_run : box8145_10_gram21_right.bind (run row8145Orientation.signs 4 0x925482549154a452) = box8145_10_gram33_run0 :=
  box8145_10_gram33_run0_eq

private def box8145_10_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram33_run0 0 0 5 6 (66752162639145) false).map Grid.toRows)
private def box8145_10_gram33_left : Option (Grid 12) := box8145_10_gram33_leftRows.map Grid.ofRows
private theorem box8145_10_gram33_left_eq : splitChild? row8145Orientation.signs box8145_10_gram33_run0 0 0 5 6 (66752162639145) false = box8145_10_gram33_left := by decide +kernel

private def box8145_10_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram33_run0 0 0 5 6 (66752162639145) true).map Grid.toRows)
private def box8145_10_gram33_right : Option (Grid 12) := box8145_10_gram33_rightRows.map Grid.ofRows
private theorem box8145_10_gram33_right_eq : splitChild? row8145Orientation.signs box8145_10_gram33_run0 0 0 5 6 (66752162639145) true = box8145_10_gram33_right := by decide +kernel

private def box8145_10_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram33_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_10_gram34_run0 : Option (Grid 12) := box8145_10_gram34_run0Rows.map Grid.ofRows
private theorem box8145_10_gram34_run0_eq : (box8145_10_gram33_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_10_gram34_run0 := by decide +kernel

private theorem box8145_10_gram34_run : box8145_10_gram33_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_10_gram34_run0 :=
  box8145_10_gram34_run0_eq

def box8145_10_gram34 : Tree 12 := .close 2 0xa652a265
private theorem box8145_10_gram34_checked : box8145_10_gram34.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram33_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram34_run (by decide +kernel)

private def box8145_10_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram33_right.bind (run row8145Orientation.signs 12 0x82a6a184819286b9a4b874b882a6b465a265756496548654))).map Grid.toRows)
private def box8145_10_gram35_run0 : Option (Grid 12) := box8145_10_gram35_run0Rows.map Grid.ofRows
private theorem box8145_10_gram35_run0_eq : (box8145_10_gram33_right.bind (run row8145Orientation.signs 12 0x82a6a184819286b9a4b874b882a6b465a265756496548654)) = box8145_10_gram35_run0 := by decide +kernel

private theorem box8145_10_gram35_run : box8145_10_gram33_right.bind (run row8145Orientation.signs 12 0x82a6a184819286b9a4b874b882a6b465a265756496548654) = box8145_10_gram35_run0 :=
  box8145_10_gram35_run0_eq

private def box8145_10_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram35_run0 0 0 1 5 (100718128811784) false).map Grid.toRows)
private def box8145_10_gram35_left : Option (Grid 12) := box8145_10_gram35_leftRows.map Grid.ofRows
private theorem box8145_10_gram35_left_eq : splitChild? row8145Orientation.signs box8145_10_gram35_run0 0 0 1 5 (100718128811784) false = box8145_10_gram35_left := by decide +kernel

private def box8145_10_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram35_run0 0 0 1 5 (100718128811784) true).map Grid.toRows)
private def box8145_10_gram35_right : Option (Grid 12) := box8145_10_gram35_rightRows.map Grid.ofRows
private theorem box8145_10_gram35_right_eq : splitChild? row8145Orientation.signs box8145_10_gram35_run0 0 0 1 5 (100718128811784) true = box8145_10_gram35_right := by decide +kernel

private def box8145_10_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram35_left.bind (run row8145Orientation.signs 29 0x2173723072a972a5754171307043703143214021713021304310321071a9a1842184703140212130321071a981a6a184218481a6a1659154a152))).map Grid.toRows)
private def box8145_10_gram36_run0 : Option (Grid 12) := box8145_10_gram36_run0Rows.map Grid.ofRows
private theorem box8145_10_gram36_run0_eq : (box8145_10_gram35_left.bind (run row8145Orientation.signs 29 0x2173723072a972a5754171307043703143214021713021304310321071a9a1842184703140212130321071a981a6a184218481a6a1659154a152)) = box8145_10_gram36_run0 := by decide +kernel

private theorem box8145_10_gram36_run : box8145_10_gram35_left.bind (run row8145Orientation.signs 29 0x2173723072a972a5754171307043703143214021713021304310321071a9a1842184703140212130321071a981a6a184218481a6a1659154a152) = box8145_10_gram36_run0 :=
  box8145_10_gram36_run0_eq

def box8145_10_gram36 : Tree 12 := .close 29 0x2173723072a972a5754171307043703143214021713021304310321071a9a1842184703140212130321071a981a6a184218481a6a1659154a152
private theorem box8145_10_gram36_checked : box8145_10_gram36.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram35_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram36_run (by decide +kernel)

private def box8145_10_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram35_right.bind (run row8145Orientation.signs 32 0x6152934121303210a16581926152824121303210213032108192824121303210a3878192834243212130321021303210216521848192214043109154a192a1524051))).map Grid.toRows)
private def box8145_10_gram37_run0 : Option (Grid 12) := box8145_10_gram37_run0Rows.map Grid.ofRows
private theorem box8145_10_gram37_run0_eq : (box8145_10_gram35_right.bind (run row8145Orientation.signs 32 0x6152934121303210a16581926152824121303210213032108192824121303210a3878192834243212130321021303210216521848192214043109154a192a1524051)) = box8145_10_gram37_run0 := by decide +kernel

private def box8145_10_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram37_run0.bind (run row8145Orientation.signs 1 0x6152))).map Grid.toRows)
private def box8145_10_gram37_run32 : Option (Grid 12) := box8145_10_gram37_run32Rows.map Grid.ofRows
private theorem box8145_10_gram37_run32_eq : (box8145_10_gram37_run0.bind (run row8145Orientation.signs 1 0x6152)) = box8145_10_gram37_run32 := by decide +kernel

private theorem box8145_10_gram37_run : box8145_10_gram35_right.bind (run row8145Orientation.signs 33 0x6152934121303210a16581926152824121303210213032108192824121303210a3878192834243212130321021303210216521848192214043109154a192a1524051) = box8145_10_gram37_run32 :=
  run_from_eq row8145Orientation.signs 32 1 0x6152934121303210a16581926152824121303210213032108192824121303210a3878192834243212130321021303210216521848192214043109154a192a1524051 box8145_10_gram37_run0_eq (box8145_10_gram37_run32_eq)

private def box8145_10_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram37_run32 0 0 4 5 (92264472382682) false).map Grid.toRows)
private def box8145_10_gram37_left : Option (Grid 12) := box8145_10_gram37_leftRows.map Grid.ofRows
private theorem box8145_10_gram37_left_eq : splitChild? row8145Orientation.signs box8145_10_gram37_run32 0 0 4 5 (92264472382682) false = box8145_10_gram37_left := by decide +kernel

private def box8145_10_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram37_run32 0 0 4 5 (92264472382682) true).map Grid.toRows)
private def box8145_10_gram37_right : Option (Grid 12) := box8145_10_gram37_rightRows.map Grid.ofRows
private theorem box8145_10_gram37_right_eq : splitChild? row8145Orientation.signs box8145_10_gram37_run32 0 0 4 5 (92264472382682) true = box8145_10_gram37_right := by decide +kernel

private def box8145_10_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram37_left.bind (run row8145Orientation.signs 32 0x107371434382743272618241724171302130321071a970a921a6a1849154a473a3924382a36251626152a05283425042a03290514051634182419321632143212130321082a661842184a19281925042405186b982a9965486549254915450424051))).map Grid.toRows)
private def box8145_10_gram38_run0 : Option (Grid 12) := box8145_10_gram38_run0Rows.map Grid.ofRows
private theorem box8145_10_gram38_run0_eq : (box8145_10_gram37_left.bind (run row8145Orientation.signs 32 0x107371434382743272618241724171302130321071a970a921a6a1849154a473a3924382a36251626152a05283425042a03290514051634182419321632143212130321082a661842184a19281925042405186b982a9965486549254915450424051)) = box8145_10_gram38_run0 := by decide +kernel

private def box8145_10_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram38_run0.bind (run row8145Orientation.signs 17 0x107371434382743272618241724171302130321071a970a921a6a1849154a473a392))).map Grid.toRows)
private def box8145_10_gram38_run32 : Option (Grid 12) := box8145_10_gram38_run32Rows.map Grid.ofRows
private theorem box8145_10_gram38_run32_eq : (box8145_10_gram38_run0.bind (run row8145Orientation.signs 17 0x107371434382743272618241724171302130321071a970a921a6a1849154a473a392)) = box8145_10_gram38_run32 := by decide +kernel

private theorem box8145_10_gram38_run : box8145_10_gram37_left.bind (run row8145Orientation.signs 49 0x107371434382743272618241724171302130321071a970a921a6a1849154a473a3924382a36251626152a05283425042a03290514051634182419321632143212130321082a661842184a19281925042405186b982a9965486549254915450424051) = box8145_10_gram38_run32 :=
  run_from_eq row8145Orientation.signs 32 17 0x107371434382743272618241724171302130321071a970a921a6a1849154a473a3924382a36251626152a05283425042a03290514051634182419321632143212130321082a661842184a19281925042405186b982a9965486549254915450424051 box8145_10_gram38_run0_eq (box8145_10_gram38_run32_eq)

def box8145_10_gram38 : Tree 12 := .close 49 0x107371434382743272618241724171302130321071a970a921a6a1849154a473a3924382a36251626152a05283425042a03290514051634182419321632143212130321082a661842184a19281925042405186b982a9965486549254915450424051
private theorem box8145_10_gram38_checked : box8145_10_gram38.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram37_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram38_run (by decide +kernel)

private def box8145_10_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram37_right.bind (run row8145Orientation.signs 30 0x704343827032829140517231432150212130321072a971a9a9b8a7b897b874b8729882a642a681a621a672a5b465a184b8648654925482549154a452))).map Grid.toRows)
private def box8145_10_gram39_run0 : Option (Grid 12) := box8145_10_gram39_run0Rows.map Grid.ofRows
private theorem box8145_10_gram39_run0_eq : (box8145_10_gram37_right.bind (run row8145Orientation.signs 30 0x704343827032829140517231432150212130321072a971a9a9b8a7b897b874b8729882a642a681a621a672a5b465a184b8648654925482549154a452)) = box8145_10_gram39_run0 := by decide +kernel

private theorem box8145_10_gram39_run : box8145_10_gram37_right.bind (run row8145Orientation.signs 30 0x704343827032829140517231432150212130321072a971a9a9b8a7b897b874b8729882a642a681a621a672a5b465a184b8648654925482549154a452) = box8145_10_gram39_run0 :=
  box8145_10_gram39_run0_eq

def box8145_10_gram39 : Tree 12 := .close 30 0x704343827032829140517231432150212130321072a971a9a9b8a7b897b874b8729882a642a681a621a672a5b465a184b8648654925482549154a452
private theorem box8145_10_gram39_checked : box8145_10_gram39.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram37_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram39_run (by decide +kernel)

def box8145_10_gram37 : Tree 12 := .split 33 0x6152934121303210a16581926152824121303210213032108192824121303210a3878192834243212130321021303210216521848192214043109154a192a1524051 4 5 (92264472382682) box8145_10_gram38 box8145_10_gram39
private theorem box8145_10_gram37_checked : box8145_10_gram37.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram35_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram37_run box8145_10_gram37_left_eq box8145_10_gram37_right_eq box8145_10_gram38_checked box8145_10_gram39_checked

def box8145_10_gram35 : Tree 12 := .split 12 0x82a6a184819286b9a4b874b882a6b465a265756496548654 1 5 (100718128811784) box8145_10_gram36 box8145_10_gram37
private theorem box8145_10_gram35_checked : box8145_10_gram35.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram33_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram35_run box8145_10_gram35_left_eq box8145_10_gram35_right_eq box8145_10_gram36_checked box8145_10_gram37_checked

def box8145_10_gram33 : Tree 12 := .split 4 0x925482549154a452 5 6 (66752162639145) box8145_10_gram34 box8145_10_gram35
private theorem box8145_10_gram33_checked : box8145_10_gram33.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram21_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram33_run box8145_10_gram33_left_eq box8145_10_gram33_right_eq box8145_10_gram34_checked box8145_10_gram35_checked

def box8145_10_gram21 : Tree 12 := .split 0 0x0 4 5 (69644887876538) box8145_10_gram22 box8145_10_gram33
private theorem box8145_10_gram21_checked : box8145_10_gram21.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram20_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram21_run box8145_10_gram21_left_eq box8145_10_gram21_right_eq box8145_10_gram22_checked box8145_10_gram33_checked

private def box8145_10_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram20_right.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_10_gram40_run0 : Option (Grid 12) := box8145_10_gram40_run0Rows.map Grid.ofRows
private theorem box8145_10_gram40_run0_eq : (box8145_10_gram20_right.bind (run row8145Orientation.signs 1 0x5041)) = box8145_10_gram40_run0 := by decide +kernel

private theorem box8145_10_gram40_run : box8145_10_gram20_right.bind (run row8145Orientation.signs 1 0x5041) = box8145_10_gram40_run0 :=
  box8145_10_gram40_run0_eq

private def box8145_10_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram40_run0 0 0 4 5 (69644887876538) false).map Grid.toRows)
private def box8145_10_gram40_left : Option (Grid 12) := box8145_10_gram40_leftRows.map Grid.ofRows
private theorem box8145_10_gram40_left_eq : splitChild? row8145Orientation.signs box8145_10_gram40_run0 0 0 4 5 (69644887876538) false = box8145_10_gram40_left := by decide +kernel

private def box8145_10_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram40_run0 0 0 4 5 (69644887876538) true).map Grid.toRows)
private def box8145_10_gram40_right : Option (Grid 12) := box8145_10_gram40_rightRows.map Grid.ofRows
private theorem box8145_10_gram40_right_eq : splitChild? row8145Orientation.signs box8145_10_gram40_run0 0 0 4 5 (69644887876538) true = box8145_10_gram40_right := by decide +kernel

private def box8145_10_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram40_left.bind (run row8145Orientation.signs 1 0x5041))).map Grid.toRows)
private def box8145_10_gram41_run0 : Option (Grid 12) := box8145_10_gram41_run0Rows.map Grid.ofRows
private theorem box8145_10_gram41_run0_eq : (box8145_10_gram40_left.bind (run row8145Orientation.signs 1 0x5041)) = box8145_10_gram41_run0 := by decide +kernel

private theorem box8145_10_gram41_run : box8145_10_gram40_left.bind (run row8145Orientation.signs 1 0x5041) = box8145_10_gram41_run0 :=
  box8145_10_gram41_run0_eq

private def box8145_10_gram41_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram41_run0 0 0 5 6 (66752162639145) false).map Grid.toRows)
private def box8145_10_gram41_left : Option (Grid 12) := box8145_10_gram41_leftRows.map Grid.ofRows
private theorem box8145_10_gram41_left_eq : splitChild? row8145Orientation.signs box8145_10_gram41_run0 0 0 5 6 (66752162639145) false = box8145_10_gram41_left := by decide +kernel

private def box8145_10_gram41_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram41_run0 0 0 5 6 (66752162639145) true).map Grid.toRows)
private def box8145_10_gram41_right : Option (Grid 12) := box8145_10_gram41_rightRows.map Grid.ofRows
private theorem box8145_10_gram41_right_eq : splitChild? row8145Orientation.signs box8145_10_gram41_run0 0 0 5 6 (66752162639145) true = box8145_10_gram41_right := by decide +kernel

private def box8145_10_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram41_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_10_gram42_run0 : Option (Grid 12) := box8145_10_gram42_run0Rows.map Grid.ofRows
private theorem box8145_10_gram42_run0_eq : (box8145_10_gram41_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_10_gram42_run0 := by decide +kernel

private theorem box8145_10_gram42_run : box8145_10_gram41_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_10_gram42_run0 :=
  box8145_10_gram42_run0_eq

def box8145_10_gram42 : Tree 12 := .close 2 0xa652a265
private theorem box8145_10_gram42_checked : box8145_10_gram42.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram41_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram42_run (by decide +kernel)

private theorem box8145_10_gram43_run : box8145_10_gram41_right.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram41_right :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram41_right

private def box8145_10_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram41_right 0 0 1 5 (172140495013777) false).map Grid.toRows)
private def box8145_10_gram43_left : Option (Grid 12) := box8145_10_gram43_leftRows.map Grid.ofRows
private theorem box8145_10_gram43_left_eq : splitChild? row8145Orientation.signs box8145_10_gram41_right 0 0 1 5 (172140495013777) false = box8145_10_gram43_left := by decide +kernel

private def box8145_10_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram41_right 0 0 1 5 (172140495013777) true).map Grid.toRows)
private def box8145_10_gram43_right : Option (Grid 12) := box8145_10_gram43_rightRows.map Grid.ofRows
private theorem box8145_10_gram43_right_eq : splitChild? row8145Orientation.signs box8145_10_gram41_right 0 0 1 5 (172140495013777) true = box8145_10_gram43_right := by decide +kernel

private def box8145_10_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram43_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051))).map Grid.toRows)
private def box8145_10_gram44_run0 : Option (Grid 12) := box8145_10_gram44_run0Rows.map Grid.ofRows
private theorem box8145_10_gram44_run0_eq : (box8145_10_gram43_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051)) = box8145_10_gram44_run0 := by decide +kernel

private theorem box8145_10_gram44_run : box8145_10_gram43_left.bind (run row8145Orientation.signs 7 0x5410405250424051504150424051) = box8145_10_gram44_run0 :=
  box8145_10_gram44_run0_eq

def box8145_10_gram44 : Tree 12 := .close 7 0x5410405250424051504150424051
private theorem box8145_10_gram44_checked : box8145_10_gram44.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram43_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram44_run (by decide +kernel)

private def box8145_10_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram43_right.bind (run row8145Orientation.signs 3 0x541040525041))).map Grid.toRows)
private def box8145_10_gram45_run0 : Option (Grid 12) := box8145_10_gram45_run0Rows.map Grid.ofRows
private theorem box8145_10_gram45_run0_eq : (box8145_10_gram43_right.bind (run row8145Orientation.signs 3 0x541040525041)) = box8145_10_gram45_run0 := by decide +kernel

private theorem box8145_10_gram45_run : box8145_10_gram43_right.bind (run row8145Orientation.signs 3 0x541040525041) = box8145_10_gram45_run0 :=
  box8145_10_gram45_run0_eq

def box8145_10_gram45 : Tree 12 := .close 3 0x541040525041
private theorem box8145_10_gram45_checked : box8145_10_gram45.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram43_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram45_run (by decide +kernel)

def box8145_10_gram43 : Tree 12 := .split 0 0x0 1 5 (172140495013777) box8145_10_gram44 box8145_10_gram45
private theorem box8145_10_gram43_checked : box8145_10_gram43.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram41_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram43_run box8145_10_gram43_left_eq box8145_10_gram43_right_eq box8145_10_gram44_checked box8145_10_gram45_checked

def box8145_10_gram41 : Tree 12 := .split 1 0x5041 5 6 (66752162639145) box8145_10_gram42 box8145_10_gram43
private theorem box8145_10_gram41_checked : box8145_10_gram41.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram40_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram41_run box8145_10_gram41_left_eq box8145_10_gram41_right_eq box8145_10_gram42_checked box8145_10_gram43_checked

private theorem box8145_10_gram46_run : box8145_10_gram40_right.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram40_right :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram40_right

private def box8145_10_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram40_right 0 0 5 6 (66752162639145) false).map Grid.toRows)
private def box8145_10_gram46_left : Option (Grid 12) := box8145_10_gram46_leftRows.map Grid.ofRows
private theorem box8145_10_gram46_left_eq : splitChild? row8145Orientation.signs box8145_10_gram40_right 0 0 5 6 (66752162639145) false = box8145_10_gram46_left := by decide +kernel

private def box8145_10_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram40_right 0 0 5 6 (66752162639145) true).map Grid.toRows)
private def box8145_10_gram46_right : Option (Grid 12) := box8145_10_gram46_rightRows.map Grid.ofRows
private theorem box8145_10_gram46_right_eq : splitChild? row8145Orientation.signs box8145_10_gram40_right 0 0 5 6 (66752162639145) true = box8145_10_gram46_right := by decide +kernel

private def box8145_10_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram46_left.bind (run row8145Orientation.signs 2 0xa652a265))).map Grid.toRows)
private def box8145_10_gram47_run0 : Option (Grid 12) := box8145_10_gram47_run0Rows.map Grid.ofRows
private theorem box8145_10_gram47_run0_eq : (box8145_10_gram46_left.bind (run row8145Orientation.signs 2 0xa652a265)) = box8145_10_gram47_run0 := by decide +kernel

private theorem box8145_10_gram47_run : box8145_10_gram46_left.bind (run row8145Orientation.signs 2 0xa652a265) = box8145_10_gram47_run0 :=
  box8145_10_gram47_run0_eq

def box8145_10_gram47 : Tree 12 := .close 2 0xa652a265
private theorem box8145_10_gram47_checked : box8145_10_gram47.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram46_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram47_run (by decide +kernel)

private def box8145_10_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram46_right.bind (run row8145Orientation.signs 4 0x74b8b465a2658654))).map Grid.toRows)
private def box8145_10_gram48_run0 : Option (Grid 12) := box8145_10_gram48_run0Rows.map Grid.ofRows
private theorem box8145_10_gram48_run0_eq : (box8145_10_gram46_right.bind (run row8145Orientation.signs 4 0x74b8b465a2658654)) = box8145_10_gram48_run0 := by decide +kernel

private theorem box8145_10_gram48_run : box8145_10_gram46_right.bind (run row8145Orientation.signs 4 0x74b8b465a2658654) = box8145_10_gram48_run0 :=
  box8145_10_gram48_run0_eq

private def box8145_10_gram48_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram48_run0 0 0 1 5 (172140495013777) false).map Grid.toRows)
private def box8145_10_gram48_left : Option (Grid 12) := box8145_10_gram48_leftRows.map Grid.ofRows
private theorem box8145_10_gram48_left_eq : splitChild? row8145Orientation.signs box8145_10_gram48_run0 0 0 1 5 (172140495013777) false = box8145_10_gram48_left := by decide +kernel

private def box8145_10_gram48_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram48_run0 0 0 1 5 (172140495013777) true).map Grid.toRows)
private def box8145_10_gram48_right : Option (Grid 12) := box8145_10_gram48_rightRows.map Grid.ofRows
private theorem box8145_10_gram48_right_eq : splitChild? row8145Orientation.signs box8145_10_gram48_run0 0 0 1 5 (172140495013777) true = box8145_10_gram48_right := by decide +kernel

private theorem box8145_10_gram49_run : box8145_10_gram48_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram48_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram48_left

private def box8145_10_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram48_left 0 0 4 5 (92264472382682) false).map Grid.toRows)
private def box8145_10_gram49_left : Option (Grid 12) := box8145_10_gram49_leftRows.map Grid.ofRows
private theorem box8145_10_gram49_left_eq : splitChild? row8145Orientation.signs box8145_10_gram48_left 0 0 4 5 (92264472382682) false = box8145_10_gram49_left := by decide +kernel

private def box8145_10_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram48_left 0 0 4 5 (92264472382682) true).map Grid.toRows)
private def box8145_10_gram49_right : Option (Grid 12) := box8145_10_gram49_rightRows.map Grid.ofRows
private theorem box8145_10_gram49_right_eq : splitChild? row8145Orientation.signs box8145_10_gram48_left 0 0 4 5 (92264472382682) true = box8145_10_gram49_right := by decide +kernel

private def box8145_10_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram49_left.bind (run row8145Orientation.signs 32 0x70434382834243616310321070a982a661842184905481926352a052534290425042405150412130632053104310321086b982a982a69654865492548254915421546052504240515041))).map Grid.toRows)
private def box8145_10_gram50_run0 : Option (Grid 12) := box8145_10_gram50_run0Rows.map Grid.ofRows
private theorem box8145_10_gram50_run0_eq : (box8145_10_gram49_left.bind (run row8145Orientation.signs 32 0x70434382834243616310321070a982a661842184905481926352a052534290425042405150412130632053104310321086b982a982a69654865492548254915421546052504240515041)) = box8145_10_gram50_run0 := by decide +kernel

private def box8145_10_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram50_run0.bind (run row8145Orientation.signs 5 0x70434382834243616310))).map Grid.toRows)
private def box8145_10_gram50_run32 : Option (Grid 12) := box8145_10_gram50_run32Rows.map Grid.ofRows
private theorem box8145_10_gram50_run32_eq : (box8145_10_gram50_run0.bind (run row8145Orientation.signs 5 0x70434382834243616310)) = box8145_10_gram50_run32 := by decide +kernel

private theorem box8145_10_gram50_run : box8145_10_gram49_left.bind (run row8145Orientation.signs 37 0x70434382834243616310321070a982a661842184905481926352a052534290425042405150412130632053104310321086b982a982a69654865492548254915421546052504240515041) = box8145_10_gram50_run32 :=
  run_from_eq row8145Orientation.signs 32 5 0x70434382834243616310321070a982a661842184905481926352a052534290425042405150412130632053104310321086b982a982a69654865492548254915421546052504240515041 box8145_10_gram50_run0_eq (box8145_10_gram50_run32_eq)

def box8145_10_gram50 : Tree 12 := .close 37 0x70434382834243616310321070a982a661842184905481926352a052534290425042405150412130632053104310321086b982a982a69654865492548254915421546052504240515041
private theorem box8145_10_gram50_checked : box8145_10_gram50.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram49_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram50_run (by decide +kernel)

private def box8145_10_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram49_right.bind (run row8145Orientation.signs 32 0x7241723171302130321072a971a9a9b8a7b897b842a621a670a4a1846184b8649864a1928192a452a152a0522130321086b9a9b8a7b896b8a4b874b882a672a52195b465b864756496548654925491544051))).map Grid.toRows)
private def box8145_10_gram51_run0 : Option (Grid 12) := box8145_10_gram51_run0Rows.map Grid.ofRows
private theorem box8145_10_gram51_run0_eq : (box8145_10_gram49_right.bind (run row8145Orientation.signs 32 0x7241723171302130321072a971a9a9b8a7b897b842a621a670a4a1846184b8649864a1928192a452a152a0522130321086b9a9b8a7b896b8a4b874b882a672a52195b465b864756496548654925491544051)) = box8145_10_gram51_run0 := by decide +kernel

private def box8145_10_gram51_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram51_run0.bind (run row8145Orientation.signs 9 0x7241723171302130321072a971a9a9b8a7b8))).map Grid.toRows)
private def box8145_10_gram51_run32 : Option (Grid 12) := box8145_10_gram51_run32Rows.map Grid.ofRows
private theorem box8145_10_gram51_run32_eq : (box8145_10_gram51_run0.bind (run row8145Orientation.signs 9 0x7241723171302130321072a971a9a9b8a7b8)) = box8145_10_gram51_run32 := by decide +kernel

private theorem box8145_10_gram51_run : box8145_10_gram49_right.bind (run row8145Orientation.signs 41 0x7241723171302130321072a971a9a9b8a7b897b842a621a670a4a1846184b8649864a1928192a452a152a0522130321086b9a9b8a7b896b8a4b874b882a672a52195b465b864756496548654925491544051) = box8145_10_gram51_run32 :=
  run_from_eq row8145Orientation.signs 32 9 0x7241723171302130321072a971a9a9b8a7b897b842a621a670a4a1846184b8649864a1928192a452a152a0522130321086b9a9b8a7b896b8a4b874b882a672a52195b465b864756496548654925491544051 box8145_10_gram51_run0_eq (box8145_10_gram51_run32_eq)

def box8145_10_gram51 : Tree 12 := .close 41 0x7241723171302130321072a971a9a9b8a7b897b842a621a670a4a1846184b8649864a1928192a452a152a0522130321086b9a9b8a7b896b8a4b874b882a672a52195b465b864756496548654925491544051
private theorem box8145_10_gram51_checked : box8145_10_gram51.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram49_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram51_run (by decide +kernel)

def box8145_10_gram49 : Tree 12 := .split 0 0x0 4 5 (92264472382682) box8145_10_gram50 box8145_10_gram51
private theorem box8145_10_gram49_checked : box8145_10_gram49.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram48_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram49_run box8145_10_gram49_left_eq box8145_10_gram49_right_eq box8145_10_gram50_checked box8145_10_gram51_checked

private def box8145_10_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram48_right.bind (run row8145Orientation.signs 27 0x312032a6638483644310a38783766384a362436140516310431032106052504121306320321060524051504121303210219540515041))).map Grid.toRows)
private def box8145_10_gram52_run0 : Option (Grid 12) := box8145_10_gram52_run0Rows.map Grid.ofRows
private theorem box8145_10_gram52_run0_eq : (box8145_10_gram48_right.bind (run row8145Orientation.signs 27 0x312032a6638483644310a38783766384a362436140516310431032106052504121306320321060524051504121303210219540515041)) = box8145_10_gram52_run0 := by decide +kernel

private theorem box8145_10_gram52_run : box8145_10_gram48_right.bind (run row8145Orientation.signs 27 0x312032a6638483644310a38783766384a362436140516310431032106052504121306320321060524051504121303210219540515041) = box8145_10_gram52_run0 :=
  box8145_10_gram52_run0_eq

def box8145_10_gram52 : Tree 12 := .close 27 0x312032a6638483644310a38783766384a362436140516310431032106052504121306320321060524051504121303210219540515041
private theorem box8145_10_gram52_checked : box8145_10_gram52.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram48_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram52_run (by decide +kernel)

def box8145_10_gram48 : Tree 12 := .split 4 0x74b8b465a2658654 1 5 (172140495013777) box8145_10_gram49 box8145_10_gram52
private theorem box8145_10_gram48_checked : box8145_10_gram48.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram46_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram48_run box8145_10_gram48_left_eq box8145_10_gram48_right_eq box8145_10_gram49_checked box8145_10_gram52_checked

def box8145_10_gram46 : Tree 12 := .split 0 0x0 5 6 (66752162639145) box8145_10_gram47 box8145_10_gram48
private theorem box8145_10_gram46_checked : box8145_10_gram46.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram40_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram46_run box8145_10_gram46_left_eq box8145_10_gram46_right_eq box8145_10_gram47_checked box8145_10_gram48_checked

def box8145_10_gram40 : Tree 12 := .split 1 0x5041 4 5 (69644887876538) box8145_10_gram41 box8145_10_gram46
private theorem box8145_10_gram40_checked : box8145_10_gram40.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram20_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram40_run box8145_10_gram40_left_eq box8145_10_gram40_right_eq box8145_10_gram41_checked box8145_10_gram46_checked

def box8145_10_gram20 : Tree 12 := .split 0 0x0 1 5 (136429311912781) box8145_10_gram21 box8145_10_gram40
private theorem box8145_10_gram20_checked : box8145_10_gram20.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram19_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram20_run box8145_10_gram20_left_eq box8145_10_gram20_right_eq box8145_10_gram21_checked box8145_10_gram40_checked

private def box8145_10_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram19_right.bind (run row8145Orientation.signs 7 0x96b8a4b874b8b465756486545062))).map Grid.toRows)
private def box8145_10_gram53_run0 : Option (Grid 12) := box8145_10_gram53_run0Rows.map Grid.ofRows
private theorem box8145_10_gram53_run0_eq : (box8145_10_gram19_right.bind (run row8145Orientation.signs 7 0x96b8a4b874b8b465756486545062)) = box8145_10_gram53_run0 := by decide +kernel

private theorem box8145_10_gram53_run : box8145_10_gram19_right.bind (run row8145Orientation.signs 7 0x96b8a4b874b8b465756486545062) = box8145_10_gram53_run0 :=
  box8145_10_gram53_run0_eq

private def box8145_10_gram53_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram53_run0 0 0 1 5 (136429311912781) false).map Grid.toRows)
private def box8145_10_gram53_left : Option (Grid 12) := box8145_10_gram53_leftRows.map Grid.ofRows
private theorem box8145_10_gram53_left_eq : splitChild? row8145Orientation.signs box8145_10_gram53_run0 0 0 1 5 (136429311912781) false = box8145_10_gram53_left := by decide +kernel

private def box8145_10_gram53_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram53_run0 0 0 1 5 (136429311912781) true).map Grid.toRows)
private def box8145_10_gram53_right : Option (Grid 12) := box8145_10_gram53_rightRows.map Grid.ofRows
private theorem box8145_10_gram53_right_eq : splitChild? row8145Orientation.signs box8145_10_gram53_run0 0 0 1 5 (136429311912781) true = box8145_10_gram53_right := by decide +kernel

private theorem box8145_10_gram54_run : box8145_10_gram53_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram53_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram53_left

private def box8145_10_gram54_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram53_left 0 0 5 6 (151445050188935) false).map Grid.toRows)
private def box8145_10_gram54_left : Option (Grid 12) := box8145_10_gram54_leftRows.map Grid.ofRows
private theorem box8145_10_gram54_left_eq : splitChild? row8145Orientation.signs box8145_10_gram53_left 0 0 5 6 (151445050188935) false = box8145_10_gram54_left := by decide +kernel

private def box8145_10_gram54_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram53_left 0 0 5 6 (151445050188935) true).map Grid.toRows)
private def box8145_10_gram54_right : Option (Grid 12) := box8145_10_gram54_rightRows.map Grid.ofRows
private theorem box8145_10_gram54_right_eq : splitChild? row8145Orientation.signs box8145_10_gram53_left 0 0 5 6 (151445050188935) true = box8145_10_gram54_right := by decide +kernel

private def box8145_10_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram54_left.bind (run row8145Orientation.signs 2 0x72a5a265))).map Grid.toRows)
private def box8145_10_gram55_run0 : Option (Grid 12) := box8145_10_gram55_run0Rows.map Grid.ofRows
private theorem box8145_10_gram55_run0_eq : (box8145_10_gram54_left.bind (run row8145Orientation.signs 2 0x72a5a265)) = box8145_10_gram55_run0 := by decide +kernel

private theorem box8145_10_gram55_run : box8145_10_gram54_left.bind (run row8145Orientation.signs 2 0x72a5a265) = box8145_10_gram55_run0 :=
  box8145_10_gram55_run0_eq

private def box8145_10_gram55_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram55_run0 0 0 4 5 (65722933663958) false).map Grid.toRows)
private def box8145_10_gram55_left : Option (Grid 12) := box8145_10_gram55_leftRows.map Grid.ofRows
private theorem box8145_10_gram55_left_eq : splitChild? row8145Orientation.signs box8145_10_gram55_run0 0 0 4 5 (65722933663958) false = box8145_10_gram55_left := by decide +kernel

private def box8145_10_gram55_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram55_run0 0 0 4 5 (65722933663958) true).map Grid.toRows)
private def box8145_10_gram55_right : Option (Grid 12) := box8145_10_gram55_rightRows.map Grid.ofRows
private theorem box8145_10_gram55_right_eq : splitChild? row8145Orientation.signs box8145_10_gram55_run0 0 0 4 5 (65722933663958) true = box8145_10_gram55_right := by decide +kernel

private def box8145_10_gram56_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram55_left.bind (run row8145Orientation.signs 10 0xa18482a68196214086b996548654925421544051))).map Grid.toRows)
private def box8145_10_gram56_run0 : Option (Grid 12) := box8145_10_gram56_run0Rows.map Grid.ofRows
private theorem box8145_10_gram56_run0_eq : (box8145_10_gram55_left.bind (run row8145Orientation.signs 10 0xa18482a68196214086b996548654925421544051)) = box8145_10_gram56_run0 := by decide +kernel

private theorem box8145_10_gram56_run : box8145_10_gram55_left.bind (run row8145Orientation.signs 10 0xa18482a68196214086b996548654925421544051) = box8145_10_gram56_run0 :=
  box8145_10_gram56_run0_eq

private def box8145_10_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram56_run0 0 0 1 5 (100718128811784) false).map Grid.toRows)
private def box8145_10_gram56_left : Option (Grid 12) := box8145_10_gram56_leftRows.map Grid.ofRows
private theorem box8145_10_gram56_left_eq : splitChild? row8145Orientation.signs box8145_10_gram56_run0 0 0 1 5 (100718128811784) false = box8145_10_gram56_left := by decide +kernel

private def box8145_10_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram56_run0 0 0 1 5 (100718128811784) true).map Grid.toRows)
private def box8145_10_gram56_right : Option (Grid 12) := box8145_10_gram56_rightRows.map Grid.ofRows
private theorem box8145_10_gram56_right_eq : splitChild? row8145Orientation.signs box8145_10_gram56_run0 0 0 1 5 (100718128811784) true = box8145_10_gram56_right := by decide +kernel

private def box8145_10_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram56_left.bind (run row8145Orientation.signs 24 0x823183212130321082a681a621a686a5a284a1848654615283428541824121304310321081a6a1652165a15261524051))).map Grid.toRows)
private def box8145_10_gram57_run0 : Option (Grid 12) := box8145_10_gram57_run0Rows.map Grid.ofRows
private theorem box8145_10_gram57_run0_eq : (box8145_10_gram56_left.bind (run row8145Orientation.signs 24 0x823183212130321082a681a621a686a5a284a1848654615283428541824121304310321081a6a1652165a15261524051)) = box8145_10_gram57_run0 := by decide +kernel

private theorem box8145_10_gram57_run : box8145_10_gram56_left.bind (run row8145Orientation.signs 24 0x823183212130321082a681a621a686a5a284a1848654615283428541824121304310321081a6a1652165a15261524051) = box8145_10_gram57_run0 :=
  box8145_10_gram57_run0_eq

def box8145_10_gram57 : Tree 12 := .close 24 0x823183212130321082a681a621a686a5a284a1848654615283428541824121304310321081a6a1652165a15261524051
private theorem box8145_10_gram57_checked : box8145_10_gram57.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram56_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram57_run (by decide +kernel)

private def box8145_10_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram56_right.bind (run row8145Orientation.signs 20 0x743243617241713063104310321072a9705450614051213063203210215461526052504240515041))).map Grid.toRows)
private def box8145_10_gram58_run0 : Option (Grid 12) := box8145_10_gram58_run0Rows.map Grid.ofRows
private theorem box8145_10_gram58_run0_eq : (box8145_10_gram56_right.bind (run row8145Orientation.signs 20 0x743243617241713063104310321072a9705450614051213063203210215461526052504240515041)) = box8145_10_gram58_run0 := by decide +kernel

private theorem box8145_10_gram58_run : box8145_10_gram56_right.bind (run row8145Orientation.signs 20 0x743243617241713063104310321072a9705450614051213063203210215461526052504240515041) = box8145_10_gram58_run0 :=
  box8145_10_gram58_run0_eq

def box8145_10_gram58 : Tree 12 := .close 20 0x743243617241713063104310321072a9705450614051213063203210215461526052504240515041
private theorem box8145_10_gram58_checked : box8145_10_gram58.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram56_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram58_run (by decide +kernel)

def box8145_10_gram56 : Tree 12 := .split 10 0xa18482a68196214086b996548654925421544051 1 5 (100718128811784) box8145_10_gram57 box8145_10_gram58
private theorem box8145_10_gram56_checked : box8145_10_gram56.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram55_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram56_run box8145_10_gram56_left_eq box8145_10_gram56_right_eq box8145_10_gram57_checked box8145_10_gram58_checked

private def box8145_10_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram55_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_10_gram59_run0 : Option (Grid 12) := box8145_10_gram59_run0Rows.map Grid.ofRows
private theorem box8145_10_gram59_run0_eq : (box8145_10_gram55_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_10_gram59_run0 := by decide +kernel

private theorem box8145_10_gram59_run : box8145_10_gram55_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_10_gram59_run0 :=
  box8145_10_gram59_run0_eq

def box8145_10_gram59 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_10_gram59_checked : box8145_10_gram59.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram55_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram59_run (by decide +kernel)

def box8145_10_gram55 : Tree 12 := .split 2 0x72a5a265 4 5 (65722933663958) box8145_10_gram56 box8145_10_gram59
private theorem box8145_10_gram55_checked : box8145_10_gram55.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram54_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram55_run box8145_10_gram55_left_eq box8145_10_gram55_right_eq box8145_10_gram56_checked box8145_10_gram59_checked

private def box8145_10_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram54_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_10_gram60_run0 : Option (Grid 12) := box8145_10_gram60_run0Rows.map Grid.ofRows
private theorem box8145_10_gram60_run0_eq : (box8145_10_gram54_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_10_gram60_run0 := by decide +kernel

private theorem box8145_10_gram60_run : box8145_10_gram54_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_10_gram60_run0 :=
  box8145_10_gram60_run0_eq

def box8145_10_gram60 : Tree 12 := .close 1 0x9065
private theorem box8145_10_gram60_checked : box8145_10_gram60.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram54_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram60_run (by decide +kernel)

def box8145_10_gram54 : Tree 12 := .split 0 0x0 5 6 (151445050188935) box8145_10_gram55 box8145_10_gram60
private theorem box8145_10_gram54_checked : box8145_10_gram54.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram53_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram54_run box8145_10_gram54_left_eq box8145_10_gram54_right_eq box8145_10_gram55_checked box8145_10_gram60_checked

private theorem box8145_10_gram61_run : box8145_10_gram53_right.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram53_right :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram53_right

private def box8145_10_gram61_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram53_right 0 0 5 6 (151445050188935) false).map Grid.toRows)
private def box8145_10_gram61_left : Option (Grid 12) := box8145_10_gram61_leftRows.map Grid.ofRows
private theorem box8145_10_gram61_left_eq : splitChild? row8145Orientation.signs box8145_10_gram53_right 0 0 5 6 (151445050188935) false = box8145_10_gram61_left := by decide +kernel

private def box8145_10_gram61_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram53_right 0 0 5 6 (151445050188935) true).map Grid.toRows)
private def box8145_10_gram61_right : Option (Grid 12) := box8145_10_gram61_rightRows.map Grid.ofRows
private theorem box8145_10_gram61_right_eq : splitChild? row8145Orientation.signs box8145_10_gram53_right 0 0 5 6 (151445050188935) true = box8145_10_gram61_right := by decide +kernel

private theorem box8145_10_gram62_run : box8145_10_gram61_left.bind (run row8145Orientation.signs 0 0x0) = box8145_10_gram61_left :=
  run_from_zero row8145Orientation.signs 0 box8145_10_gram61_left

private def box8145_10_gram62_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram61_left 0 0 4 5 (65722933663958) false).map Grid.toRows)
private def box8145_10_gram62_left : Option (Grid 12) := box8145_10_gram62_leftRows.map Grid.ofRows
private theorem box8145_10_gram62_left_eq : splitChild? row8145Orientation.signs box8145_10_gram61_left 0 0 4 5 (65722933663958) false = box8145_10_gram62_left := by decide +kernel

private def box8145_10_gram62_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram61_left 0 0 4 5 (65722933663958) true).map Grid.toRows)
private def box8145_10_gram62_right : Option (Grid 12) := box8145_10_gram62_rightRows.map Grid.ofRows
private theorem box8145_10_gram62_right_eq : splitChild? row8145Orientation.signs box8145_10_gram61_left 0 0 4 5 (65722933663958) true = box8145_10_gram62_right := by decide +kernel

private def box8145_10_gram63_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram62_left.bind (run row8145Orientation.signs 9 0x405290418041504186b996b8965486549154))).map Grid.toRows)
private def box8145_10_gram63_run0 : Option (Grid 12) := box8145_10_gram63_run0Rows.map Grid.ofRows
private theorem box8145_10_gram63_run0_eq : (box8145_10_gram62_left.bind (run row8145Orientation.signs 9 0x405290418041504186b996b8965486549154)) = box8145_10_gram63_run0 := by decide +kernel

private theorem box8145_10_gram63_run : box8145_10_gram62_left.bind (run row8145Orientation.signs 9 0x405290418041504186b996b8965486549154) = box8145_10_gram63_run0 :=
  box8145_10_gram63_run0_eq

private def box8145_10_gram63_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram63_run0 0 0 1 5 (172140495013777) false).map Grid.toRows)
private def box8145_10_gram63_left : Option (Grid 12) := box8145_10_gram63_leftRows.map Grid.ofRows
private theorem box8145_10_gram63_left_eq : splitChild? row8145Orientation.signs box8145_10_gram63_run0 0 0 1 5 (172140495013777) false = box8145_10_gram63_left := by decide +kernel

private def box8145_10_gram63_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row8145Orientation.signs box8145_10_gram63_run0 0 0 1 5 (172140495013777) true).map Grid.toRows)
private def box8145_10_gram63_right : Option (Grid 12) := box8145_10_gram63_rightRows.map Grid.ofRows
private theorem box8145_10_gram63_right_eq : splitChild? row8145Orientation.signs box8145_10_gram63_run0 0 0 1 5 (172140495013777) true = box8145_10_gram63_right := by decide +kernel

private def box8145_10_gram64_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram63_left.bind (run row8145Orientation.signs 11 0xb094b084906480646052405250429051405150415410))).map Grid.toRows)
private def box8145_10_gram64_run0 : Option (Grid 12) := box8145_10_gram64_run0Rows.map Grid.ofRows
private theorem box8145_10_gram64_run0_eq : (box8145_10_gram63_left.bind (run row8145Orientation.signs 11 0xb094b084906480646052405250429051405150415410)) = box8145_10_gram64_run0 := by decide +kernel

private theorem box8145_10_gram64_run : box8145_10_gram63_left.bind (run row8145Orientation.signs 11 0xb094b084906480646052405250429051405150415410) = box8145_10_gram64_run0 :=
  box8145_10_gram64_run0_eq

def box8145_10_gram64 : Tree 12 := .close 11 0xb094b084906480646052405250429051405150415410
private theorem box8145_10_gram64_checked : box8145_10_gram64.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram63_left = true :=
  Tree.checkToFrom_close_eq box8145_10_gram64_run (by decide +kernel)

private def box8145_10_gram65_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram63_right.bind (run row8145Orientation.signs 8 0x90649054605240525042405150415410))).map Grid.toRows)
private def box8145_10_gram65_run0 : Option (Grid 12) := box8145_10_gram65_run0Rows.map Grid.ofRows
private theorem box8145_10_gram65_run0_eq : (box8145_10_gram63_right.bind (run row8145Orientation.signs 8 0x90649054605240525042405150415410)) = box8145_10_gram65_run0 := by decide +kernel

private theorem box8145_10_gram65_run : box8145_10_gram63_right.bind (run row8145Orientation.signs 8 0x90649054605240525042405150415410) = box8145_10_gram65_run0 :=
  box8145_10_gram65_run0_eq

def box8145_10_gram65 : Tree 12 := .close 8 0x90649054605240525042405150415410
private theorem box8145_10_gram65_checked : box8145_10_gram65.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram63_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram65_run (by decide +kernel)

def box8145_10_gram63 : Tree 12 := .split 9 0x405290418041504186b996b8965486549154 1 5 (172140495013777) box8145_10_gram64 box8145_10_gram65
private theorem box8145_10_gram63_checked : box8145_10_gram63.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram62_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram63_run box8145_10_gram63_left_eq box8145_10_gram63_right_eq box8145_10_gram64_checked box8145_10_gram65_checked

private def box8145_10_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram62_right.bind (run row8145Orientation.signs 2 0x40b7b465))).map Grid.toRows)
private def box8145_10_gram66_run0 : Option (Grid 12) := box8145_10_gram66_run0Rows.map Grid.ofRows
private theorem box8145_10_gram66_run0_eq : (box8145_10_gram62_right.bind (run row8145Orientation.signs 2 0x40b7b465)) = box8145_10_gram66_run0 := by decide +kernel

private theorem box8145_10_gram66_run : box8145_10_gram62_right.bind (run row8145Orientation.signs 2 0x40b7b465) = box8145_10_gram66_run0 :=
  box8145_10_gram66_run0_eq

def box8145_10_gram66 : Tree 12 := .close 2 0x40b7b465
private theorem box8145_10_gram66_checked : box8145_10_gram66.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram62_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram66_run (by decide +kernel)

def box8145_10_gram62 : Tree 12 := .split 0 0x0 4 5 (65722933663958) box8145_10_gram63 box8145_10_gram66
private theorem box8145_10_gram62_checked : box8145_10_gram62.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram61_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram62_run box8145_10_gram62_left_eq box8145_10_gram62_right_eq box8145_10_gram63_checked box8145_10_gram66_checked

private def box8145_10_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram61_right.bind (run row8145Orientation.signs 1 0x9065))).map Grid.toRows)
private def box8145_10_gram67_run0 : Option (Grid 12) := box8145_10_gram67_run0Rows.map Grid.ofRows
private theorem box8145_10_gram67_run0_eq : (box8145_10_gram61_right.bind (run row8145Orientation.signs 1 0x9065)) = box8145_10_gram67_run0 := by decide +kernel

private theorem box8145_10_gram67_run : box8145_10_gram61_right.bind (run row8145Orientation.signs 1 0x9065) = box8145_10_gram67_run0 :=
  box8145_10_gram67_run0_eq

def box8145_10_gram67 : Tree 12 := .close 1 0x9065
private theorem box8145_10_gram67_checked : box8145_10_gram67.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram61_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram67_run (by decide +kernel)

def box8145_10_gram61 : Tree 12 := .split 0 0x0 5 6 (151445050188935) box8145_10_gram62 box8145_10_gram67
private theorem box8145_10_gram61_checked : box8145_10_gram61.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram53_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram61_run box8145_10_gram61_left_eq box8145_10_gram61_right_eq box8145_10_gram62_checked box8145_10_gram67_checked

def box8145_10_gram53 : Tree 12 := .split 7 0x96b8a4b874b8b465756486545062 1 5 (136429311912781) box8145_10_gram54 box8145_10_gram61
private theorem box8145_10_gram53_checked : box8145_10_gram53.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram19_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram53_run box8145_10_gram53_left_eq box8145_10_gram53_right_eq box8145_10_gram54_checked box8145_10_gram61_checked

def box8145_10_gram19 : Tree 12 := .split 0 0x0 5 6 (109098606414040) box8145_10_gram20 box8145_10_gram53
private theorem box8145_10_gram19_checked : box8145_10_gram19.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram18_left = true :=
  Tree.checkToFrom_split_eq box8145_10_gram19_run box8145_10_gram19_left_eq box8145_10_gram19_right_eq box8145_10_gram20_checked box8145_10_gram53_checked

private def box8145_10_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram18_right.bind (run row8145Orientation.signs 32 0x21842173819271929142724171302130321097b874a874a682a5928572a470a4986472642164a452a05296428542504296b8a4b874a874a682a64295b4658654a2548254a452))).map Grid.toRows)
private def box8145_10_gram68_run0 : Option (Grid 12) := box8145_10_gram68_run0Rows.map Grid.ofRows
private theorem box8145_10_gram68_run0_eq : (box8145_10_gram18_right.bind (run row8145Orientation.signs 32 0x21842173819271929142724171302130321097b874a874a682a5928572a470a4986472642164a452a05296428542504296b8a4b874a874a682a64295b4658654a2548254a452)) = box8145_10_gram68_run0 := by decide +kernel

private def box8145_10_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box8145_10_gram68_run0.bind (run row8145Orientation.signs 3 0x218421738192))).map Grid.toRows)
private def box8145_10_gram68_run32 : Option (Grid 12) := box8145_10_gram68_run32Rows.map Grid.ofRows
private theorem box8145_10_gram68_run32_eq : (box8145_10_gram68_run0.bind (run row8145Orientation.signs 3 0x218421738192)) = box8145_10_gram68_run32 := by decide +kernel

private theorem box8145_10_gram68_run : box8145_10_gram18_right.bind (run row8145Orientation.signs 35 0x21842173819271929142724171302130321097b874a874a682a5928572a470a4986472642164a452a05296428542504296b8a4b874a874a682a64295b4658654a2548254a452) = box8145_10_gram68_run32 :=
  run_from_eq row8145Orientation.signs 32 3 0x21842173819271929142724171302130321097b874a874a682a5928572a470a4986472642164a452a05296428542504296b8a4b874a874a682a64295b4658654a2548254a452 box8145_10_gram68_run0_eq (box8145_10_gram68_run32_eq)

def box8145_10_gram68 : Tree 12 := .close 35 0x21842173819271929142724171302130321097b874a874a682a5928572a470a4986472642164a452a05296428542504296b8a4b874a874a682a64295b4658654a2548254a452
private theorem box8145_10_gram68_checked : box8145_10_gram68.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram18_right = true :=
  Tree.checkToFrom_close_eq box8145_10_gram68_run (by decide +kernel)

def box8145_10_gram18 : Tree 12 := .split 0 0x0 4 5 (114884056888827) box8145_10_gram19 box8145_10_gram68
theorem box8145_10_gram18_checked : box8145_10_gram18.checkToFrom row8145Orientation.signs (fun _ => false) box8145_10_gram0_right = true :=
  Tree.checkToFrom_split_eq box8145_10_gram18_run box8145_10_gram18_left_eq box8145_10_gram18_right_eq box8145_10_gram19_checked box8145_10_gram68_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
