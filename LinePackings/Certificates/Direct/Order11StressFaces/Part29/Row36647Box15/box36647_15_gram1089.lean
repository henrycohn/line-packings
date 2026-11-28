module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36647Box15.Bounds

/-! # Gram checks for row 36647 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36647_15_gram1089_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1088_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265))).map Grid.toRows)
private def box36647_15_gram1089_run0 : Option (Grid 11) := box36647_15_gram1089_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1089_run0_eq : (box36647_15_gram1088_left.bind (run row36647Orientation.signs 8 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265)) = box36647_15_gram1089_run0 := by decide +kernel

private def box36647_15_gram1089_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1089_run0.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2))).map Grid.toRows)
private def box36647_15_gram1089_run8 : Option (Grid 11) := box36647_15_gram1089_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1089_run8_eq : (box36647_15_gram1089_run0.bind (run row36647Orientation.signs 4 0xa26565a2a26565a2)) = box36647_15_gram1089_run8 := by decide +kernel

private theorem box36647_15_gram1089_run : box36647_15_gram1088_left.bind (run row36647Orientation.signs 12 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265) = box36647_15_gram1089_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265 box36647_15_gram1089_run0_eq (box36647_15_gram1089_run8_eq)

private def box36647_15_gram1089_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1089_run8 0 0 4 5 (127423732327198) false).map Grid.toRows)
private def box36647_15_gram1089_left : Option (Grid 11) := box36647_15_gram1089_leftRows.map Grid.ofRows
private theorem box36647_15_gram1089_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1089_run8 0 0 4 5 (127423732327198) false = box36647_15_gram1089_left := by decide +kernel

private def box36647_15_gram1089_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1089_run8 0 0 4 5 (127423732327198) true).map Grid.toRows)
private def box36647_15_gram1089_right : Option (Grid 11) := box36647_15_gram1089_rightRows.map Grid.ofRows
private theorem box36647_15_gram1089_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1089_run8 0 0 4 5 (127423732327198) true = box36647_15_gram1089_right := by decide +kernel

private def box36647_15_gram1090_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1089_left.bind (run row36647Orientation.signs 5 0x65a2a26565a2a26565a2))).map Grid.toRows)
private def box36647_15_gram1090_run0 : Option (Grid 11) := box36647_15_gram1090_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1090_run0_eq : (box36647_15_gram1089_left.bind (run row36647Orientation.signs 5 0x65a2a26565a2a26565a2)) = box36647_15_gram1090_run0 := by decide +kernel

private theorem box36647_15_gram1090_run : box36647_15_gram1089_left.bind (run row36647Orientation.signs 5 0x65a2a26565a2a26565a2) = box36647_15_gram1090_run0 :=
  box36647_15_gram1090_run0_eq

private def box36647_15_gram1090_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1090_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
private def box36647_15_gram1090_left : Option (Grid 11) := box36647_15_gram1090_leftRows.map Grid.ofRows
private theorem box36647_15_gram1090_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1090_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram1090_left := by decide +kernel

private def box36647_15_gram1090_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1090_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
private def box36647_15_gram1090_right : Option (Grid 11) := box36647_15_gram1090_rightRows.map Grid.ofRows
private theorem box36647_15_gram1090_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1090_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram1090_right := by decide +kernel

private def box36647_15_gram1091_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1090_left.bind (run row36647Orientation.signs 8 0x619491a4a964a465915442a6a496a4659564))).map Grid.toRows)
private def box36647_15_gram1091_run0 : Option (Grid 11) := box36647_15_gram1091_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1091_run0_eq : (box36647_15_gram1090_left.bind (run row36647Orientation.signs 8 0x619491a4a964a465915442a6a496a4659564)) = box36647_15_gram1091_run0 := by decide +kernel

private def box36647_15_gram1091_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1091_run0.bind (run row36647Orientation.signs 1 0x6194))).map Grid.toRows)
private def box36647_15_gram1091_run8 : Option (Grid 11) := box36647_15_gram1091_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1091_run8_eq : (box36647_15_gram1091_run0.bind (run row36647Orientation.signs 1 0x6194)) = box36647_15_gram1091_run8 := by decide +kernel

private theorem box36647_15_gram1091_run : box36647_15_gram1090_left.bind (run row36647Orientation.signs 9 0x619491a4a964a465915442a6a496a4659564) = box36647_15_gram1091_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0x619491a4a964a465915442a6a496a4659564 box36647_15_gram1091_run0_eq (box36647_15_gram1091_run8_eq)

private def box36647_15_gram1091_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1091_run8 0 0 4 5 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram1091_left : Option (Grid 11) := box36647_15_gram1091_leftRows.map Grid.ofRows
private theorem box36647_15_gram1091_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1091_run8 0 0 4 5 (115145091884018) false = box36647_15_gram1091_left := by decide +kernel

private def box36647_15_gram1091_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1091_run8 0 0 4 5 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram1091_right : Option (Grid 11) := box36647_15_gram1091_rightRows.map Grid.ofRows
private theorem box36647_15_gram1091_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1091_run8 0 0 4 5 (115145091884018) true = box36647_15_gram1091_right := by decide +kernel

private def box36647_15_gram1092_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1091_left.bind (run row36647Orientation.signs 8 0x86a49154a062605242519051502121a6a46542656154))).map Grid.toRows)
private def box36647_15_gram1092_run0 : Option (Grid 11) := box36647_15_gram1092_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1092_run0_eq : (box36647_15_gram1091_left.bind (run row36647Orientation.signs 8 0x86a49154a062605242519051502121a6a46542656154)) = box36647_15_gram1092_run0 := by decide +kernel

private def box36647_15_gram1092_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1092_run0.bind (run row36647Orientation.signs 3 0x86a49154a062))).map Grid.toRows)
private def box36647_15_gram1092_run8 : Option (Grid 11) := box36647_15_gram1092_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1092_run8_eq : (box36647_15_gram1092_run0.bind (run row36647Orientation.signs 3 0x86a49154a062)) = box36647_15_gram1092_run8 := by decide +kernel

private theorem box36647_15_gram1092_run : box36647_15_gram1091_left.bind (run row36647Orientation.signs 11 0x86a49154a062605242519051502121a6a46542656154) = box36647_15_gram1092_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x86a49154a062605242519051502121a6a46542656154 box36647_15_gram1092_run0_eq (box36647_15_gram1092_run8_eq)

private def box36647_15_gram1092_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1092_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1092_left : Option (Grid 11) := box36647_15_gram1092_leftRows.map Grid.ofRows
private theorem box36647_15_gram1092_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1092_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram1092_left := by decide +kernel

private def box36647_15_gram1092_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1092_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1092_right : Option (Grid 11) := box36647_15_gram1092_rightRows.map Grid.ofRows
private theorem box36647_15_gram1092_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1092_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram1092_right := by decide +kernel

private def box36647_15_gram1093_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1092_left.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a686a4a964765491547154a06260525042405150217495a465a165216595646154))).map Grid.toRows)
private def box36647_15_gram1093_run0 : Option (Grid 11) := box36647_15_gram1093_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1093_run0_eq : (box36647_15_gram1092_left.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a686a4a964765491547154a06260525042405150217495a465a165216595646154)) = box36647_15_gram1093_run0 := by decide +kernel

private def box36647_15_gram1093_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_run0.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a686a4a964765491547154a06260525042))).map Grid.toRows)
private def box36647_15_gram1093_run8 : Option (Grid 11) := box36647_15_gram1093_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1093_run8_eq : (box36647_15_gram1093_run0.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a686a4a964765491547154a06260525042)) = box36647_15_gram1093_run8 := by decide +kernel

private def box36647_15_gram1093_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_run8.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a6))).map Grid.toRows)
private def box36647_15_gram1093_run16 : Option (Grid 11) := box36647_15_gram1093_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1093_run16_eq : (box36647_15_gram1093_run8.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a6)) = box36647_15_gram1093_run16 := by decide +kernel

private def box36647_15_gram1093_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_run16.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a9))).map Grid.toRows)
private def box36647_15_gram1093_run24 : Option (Grid 11) := box36647_15_gram1093_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1093_run24_eq : (box36647_15_gram1093_run16.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a9)) = box36647_15_gram1093_run24 := by decide +kernel

private def box36647_15_gram1093_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_run24.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a06270836072874270427083749287427691))).map Grid.toRows)
private def box36647_15_gram1093_run32 : Option (Grid 11) := box36647_15_gram1093_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1093_run32_eq : (box36647_15_gram1093_run24.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a06270836072874270427083749287427691)) = box36647_15_gram1093_run32 := by decide +kernel

private def box36647_15_gram1093_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_run32.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a062))).map Grid.toRows)
private def box36647_15_gram1093_run40 : Option (Grid 11) := box36647_15_gram1093_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1093_run40_eq : (box36647_15_gram1093_run32.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a062)) = box36647_15_gram1093_run40 := by decide +kernel

private def box36647_15_gram1093_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_run40.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072))).map Grid.toRows)
private def box36647_15_gram1093_run48 : Option (Grid 11) := box36647_15_gram1093_run48Rows.map Grid.ofRows
private theorem box36647_15_gram1093_run48_eq : (box36647_15_gram1093_run40.bind (run row36647Orientation.signs 8 0x72a5a76571657694765470837451712080a970839072a06280a970839072)) = box36647_15_gram1093_run48 := by decide +kernel

private def box36647_15_gram1093_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_run48.bind (run row36647Orientation.signs 7 0x72a5a76571657694765470837451))).map Grid.toRows)
private def box36647_15_gram1093_run56 : Option (Grid 11) := box36647_15_gram1093_run56Rows.map Grid.ofRows
private theorem box36647_15_gram1093_run56_eq : (box36647_15_gram1093_run48.bind (run row36647Orientation.signs 7 0x72a5a76571657694765470837451)) = box36647_15_gram1093_run56 := by decide +kernel

private theorem box36647_15_gram1093_run : box36647_15_gram1092_left.bind (run row36647Orientation.signs 63 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a686a4a964765491547154a06260525042405150217495a465a165216595646154) = box36647_15_gram1093_run56 :=
  run_from_eq row36647Orientation.signs 8 55 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a686a4a964765491547154a06260525042405150217495a465a165216595646154 box36647_15_gram1093_run0_eq (run_from_eq row36647Orientation.signs 8 47 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a686a4a964765491547154a06260525042 box36647_15_gram1093_run8_eq (run_from_eq row36647Orientation.signs 8 39 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a6 box36647_15_gram1093_run16_eq (run_from_eq row36647Orientation.signs 8 31 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a9 box36647_15_gram1093_run24_eq (run_from_eq row36647Orientation.signs 8 23 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a06270836072874270427083749287427691 box36647_15_gram1093_run32_eq (run_from_eq row36647Orientation.signs 8 15 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a062 box36647_15_gram1093_run40_eq (run_from_eq row36647Orientation.signs 8 7 0x72a5a76571657694765470837451712080a970839072a06280a970839072 box36647_15_gram1093_run48_eq (box36647_15_gram1093_run56_eq)))))))

private def box36647_15_gram1093_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1093_run56 0 0 4 5 (109005771662428) false).map Grid.toRows)
private def box36647_15_gram1093_left : Option (Grid 11) := box36647_15_gram1093_leftRows.map Grid.ofRows
private theorem box36647_15_gram1093_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1093_run56 0 0 4 5 (109005771662428) false = box36647_15_gram1093_left := by decide +kernel

private def box36647_15_gram1093_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1093_run56 0 0 4 5 (109005771662428) true).map Grid.toRows)
private def box36647_15_gram1093_right : Option (Grid 11) := box36647_15_gram1093_rightRows.map Grid.ofRows
private theorem box36647_15_gram1093_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1093_run56 0 0 4 5 (109005771662428) true = box36647_15_gram1093_right := by decide +kernel

private def box36647_15_gram1094_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_left.bind (run row36647Orientation.signs 2 0x21707210))).map Grid.toRows)
private def box36647_15_gram1094_run0 : Option (Grid 11) := box36647_15_gram1094_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1094_run0_eq : (box36647_15_gram1093_left.bind (run row36647Orientation.signs 2 0x21707210)) = box36647_15_gram1094_run0 := by decide +kernel

private theorem box36647_15_gram1094_run : box36647_15_gram1093_left.bind (run row36647Orientation.signs 2 0x21707210) = box36647_15_gram1094_run0 :=
  box36647_15_gram1094_run0_eq

def box36647_15_gram1094 : Tree 11 := .close 2 0x21707210
private theorem box36647_15_gram1094_checked : box36647_15_gram1094.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1093_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1094_run (by decide +kernel)

private def box36647_15_gram1095_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1093_right.bind (run row36647Orientation.signs 2 0x21707210))).map Grid.toRows)
private def box36647_15_gram1095_run0 : Option (Grid 11) := box36647_15_gram1095_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1095_run0_eq : (box36647_15_gram1093_right.bind (run row36647Orientation.signs 2 0x21707210)) = box36647_15_gram1095_run0 := by decide +kernel

private theorem box36647_15_gram1095_run : box36647_15_gram1093_right.bind (run row36647Orientation.signs 2 0x21707210) = box36647_15_gram1095_run0 :=
  box36647_15_gram1095_run0_eq

def box36647_15_gram1095 : Tree 11 := .close 2 0x21707210
private theorem box36647_15_gram1095_checked : box36647_15_gram1095.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1093_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1095_run (by decide +kernel)

def box36647_15_gram1093 : Tree 11 := .split 63 0x72a5a76571657694765470837451712080a970839072a06280a970839072607280a97083a06280a990726072a0627083607287427042708374928742769172a5a765a76171658042769182a980a971659864749290a140a17691405192a686a4a964765491547154a06260525042405150217495a465a165216595646154 4 5 (109005771662428) box36647_15_gram1094 box36647_15_gram1095
private theorem box36647_15_gram1093_checked : box36647_15_gram1093.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1092_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1093_run box36647_15_gram1093_left_eq box36647_15_gram1093_right_eq box36647_15_gram1094_checked box36647_15_gram1095_checked

private def box36647_15_gram1096_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1092_right.bind (run row36647Orientation.signs 8 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052504290a1a9614051a021502182a9a46592654265a1652165a964986495646154))).map Grid.toRows)
private def box36647_15_gram1096_run0 : Option (Grid 11) := box36647_15_gram1096_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1096_run0_eq : (box36647_15_gram1092_right.bind (run row36647Orientation.signs 8 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052504290a1a9614051a021502182a9a46592654265a1652165a964986495646154)) = box36647_15_gram1096_run0 := by decide +kernel

private def box36647_15_gram1096_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1096_run0.bind (run row36647Orientation.signs 8 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052504290a1a9614051a021502182a9a465))).map Grid.toRows)
private def box36647_15_gram1096_run8 : Option (Grid 11) := box36647_15_gram1096_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1096_run8_eq : (box36647_15_gram1096_run0.bind (run row36647Orientation.signs 8 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052504290a1a9614051a021502182a9a465)) = box36647_15_gram1096_run8 := by decide +kernel

private def box36647_15_gram1096_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1096_run8.bind (run row36647Orientation.signs 8 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052))).map Grid.toRows)
private def box36647_15_gram1096_run16 : Option (Grid 11) := box36647_15_gram1096_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1096_run16_eq : (box36647_15_gram1096_run8.bind (run row36647Orientation.signs 8 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052)) = box36647_15_gram1096_run16 := by decide +kernel

private def box36647_15_gram1096_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1096_run16.bind (run row36647Orientation.signs 8 0x742040a870838073a062874280427042))).map Grid.toRows)
private def box36647_15_gram1096_run24 : Option (Grid 11) := box36647_15_gram1096_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1096_run24_eq : (box36647_15_gram1096_run16.bind (run row36647Orientation.signs 8 0x742040a870838073a062874280427042)) = box36647_15_gram1096_run24 := by decide +kernel

private theorem box36647_15_gram1096_run : box36647_15_gram1092_right.bind (run row36647Orientation.signs 32 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052504290a1a9614051a021502182a9a46592654265a1652165a964986495646154) = box36647_15_gram1096_run24 :=
  run_from_eq row36647Orientation.signs 8 24 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052504290a1a9614051a021502182a9a46592654265a1652165a964986495646154 box36647_15_gram1096_run0_eq (run_from_eq row36647Orientation.signs 8 16 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052504290a1a9614051a021502182a9a465 box36647_15_gram1096_run8_eq (run_from_eq row36647Orientation.signs 8 8 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052 box36647_15_gram1096_run16_eq (box36647_15_gram1096_run24_eq)))

def box36647_15_gram1096 : Tree 11 := .close 32 0x742040a870838073a06287428042704260a140a182a980a982a47492a0626052504290a1a9614051a021502182a9a46592654265a1652165a964986495646154
private theorem box36647_15_gram1096_checked : box36647_15_gram1096.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1092_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1096_run (by decide +kernel)

def box36647_15_gram1092 : Tree 11 := .split 11 0x86a49154a062605242519051502121a6a46542656154 4 6 (-188816934543098) box36647_15_gram1093 box36647_15_gram1096
private theorem box36647_15_gram1092_checked : box36647_15_gram1092.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1091_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1092_run box36647_15_gram1092_left_eq box36647_15_gram1092_right_eq box36647_15_gram1093_checked box36647_15_gram1096_checked

private def box36647_15_gram1097_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1091_right.bind (run row36647Orientation.signs 8 0x92a6a96186a491a442519051502121a6a4654265a16591546154a06260525041))).map Grid.toRows)
private def box36647_15_gram1097_run0 : Option (Grid 11) := box36647_15_gram1097_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1097_run0_eq : (box36647_15_gram1091_right.bind (run row36647Orientation.signs 8 0x92a6a96186a491a442519051502121a6a4654265a16591546154a06260525041)) = box36647_15_gram1097_run0 := by decide +kernel

private def box36647_15_gram1097_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1097_run0.bind (run row36647Orientation.signs 8 0x92a6a96186a491a442519051502121a6))).map Grid.toRows)
private def box36647_15_gram1097_run8 : Option (Grid 11) := box36647_15_gram1097_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1097_run8_eq : (box36647_15_gram1097_run0.bind (run row36647Orientation.signs 8 0x92a6a96186a491a442519051502121a6)) = box36647_15_gram1097_run8 := by decide +kernel

private theorem box36647_15_gram1097_run : box36647_15_gram1091_right.bind (run row36647Orientation.signs 16 0x92a6a96186a491a442519051502121a6a4654265a16591546154a06260525041) = box36647_15_gram1097_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x92a6a96186a491a442519051502121a6a4654265a16591546154a06260525041 box36647_15_gram1097_run0_eq (box36647_15_gram1097_run8_eq)

private def box36647_15_gram1097_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1097_run8 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1097_left : Option (Grid 11) := box36647_15_gram1097_leftRows.map Grid.ofRows
private theorem box36647_15_gram1097_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1097_run8 0 0 4 6 (-188816934543098) false = box36647_15_gram1097_left := by decide +kernel

private def box36647_15_gram1097_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1097_run8 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1097_right : Option (Grid 11) := box36647_15_gram1097_rightRows.map Grid.ofRows
private theorem box36647_15_gram1097_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1097_run8 0 0 4 6 (-188816934543098) true = box36647_15_gram1097_right := by decide +kernel

private def box36647_15_gram1098_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1097_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a964765471547492a0626052504290a140515021a4967495a46521659864956486546154))).map Grid.toRows)
private def box36647_15_gram1098_run0 : Option (Grid 11) := box36647_15_gram1098_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1098_run0_eq : (box36647_15_gram1097_left.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a964765471547492a0626052504290a140515021a4967495a46521659864956486546154)) = box36647_15_gram1098_run0 := by decide +kernel

private def box36647_15_gram1098_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1098_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a964765471547492a0626052504290a140515021))).map Grid.toRows)
private def box36647_15_gram1098_run8 : Option (Grid 11) := box36647_15_gram1098_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1098_run8_eq : (box36647_15_gram1098_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a964765471547492a0626052504290a140515021)) = box36647_15_gram1098_run8 := by decide +kernel

private def box36647_15_gram1098_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1098_run8.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a9647654))).map Grid.toRows)
private def box36647_15_gram1098_run16 : Option (Grid 11) := box36647_15_gram1098_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1098_run16_eq : (box36647_15_gram1098_run8.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a9647654)) = box36647_15_gram1098_run16 := by decide +kernel

private def box36647_15_gram1098_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1098_run16.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691))).map Grid.toRows)
private def box36647_15_gram1098_run24 : Option (Grid 11) := box36647_15_gram1098_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1098_run24_eq : (box36647_15_gram1098_run16.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691)) = box36647_15_gram1098_run24 := by decide +kernel

private def box36647_15_gram1098_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1098_run24.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a880737492874280427042))).map Grid.toRows)
private def box36647_15_gram1098_run32 : Option (Grid 11) := box36647_15_gram1098_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1098_run32_eq : (box36647_15_gram1098_run24.bind (run row36647Orientation.signs 8 0x40a880738742a0427042824040a880737492874280427042)) = box36647_15_gram1098_run32 := by decide +kernel

private def box36647_15_gram1098_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1098_run32.bind (run row36647Orientation.signs 4 0x40a880738742a042))).map Grid.toRows)
private def box36647_15_gram1098_run40 : Option (Grid 11) := box36647_15_gram1098_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1098_run40_eq : (box36647_15_gram1098_run32.bind (run row36647Orientation.signs 4 0x40a880738742a042)) = box36647_15_gram1098_run40 := by decide +kernel

private theorem box36647_15_gram1098_run : box36647_15_gram1097_left.bind (run row36647Orientation.signs 44 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a964765471547492a0626052504290a140515021a4967495a46521659864956486546154) = box36647_15_gram1098_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a964765471547492a0626052504290a140515021a4967495a46521659864956486546154 box36647_15_gram1098_run0_eq (run_from_eq row36647Orientation.signs 8 28 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a964765471547492a0626052504290a140515021 box36647_15_gram1098_run8_eq (run_from_eq row36647Orientation.signs 8 20 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a9647654 box36647_15_gram1098_run16_eq (run_from_eq row36647Orientation.signs 8 12 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691 box36647_15_gram1098_run24_eq (run_from_eq row36647Orientation.signs 8 4 0x40a880738742a0427042824040a880737492874280427042 box36647_15_gram1098_run32_eq (box36647_15_gram1098_run40_eq)))))

def box36647_15_gram1098 : Tree 11 := .close 44 0x40a880738742a0427042824040a88073749287428042704282a992a672a5a7657492a042a7917691a961405180a992a692a491a4a964765471547492a0626052504290a140515021a4967495a46521659864956486546154
private theorem box36647_15_gram1098_checked : box36647_15_gram1098.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1097_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1098_run (by decide +kernel)

private def box36647_15_gram1099_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1097_right.bind (run row36647Orientation.signs 8 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4765491547154749260525042a96140515021a4654265a1652165986495646154))).map Grid.toRows)
private def box36647_15_gram1099_run0 : Option (Grid 11) := box36647_15_gram1099_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1099_run0_eq : (box36647_15_gram1097_right.bind (run row36647Orientation.signs 8 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4765491547154749260525042a96140515021a4654265a1652165986495646154)) = box36647_15_gram1099_run0 := by decide +kernel

private def box36647_15_gram1099_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1099_run0.bind (run row36647Orientation.signs 8 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4765491547154749260525042a9614051))).map Grid.toRows)
private def box36647_15_gram1099_run8 : Option (Grid 11) := box36647_15_gram1099_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1099_run8_eq : (box36647_15_gram1099_run0.bind (run row36647Orientation.signs 8 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4765491547154749260525042a9614051)) = box36647_15_gram1099_run8 := by decide +kernel

private def box36647_15_gram1099_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1099_run8.bind (run row36647Orientation.signs 8 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4))).map Grid.toRows)
private def box36647_15_gram1099_run16 : Option (Grid 11) := box36647_15_gram1099_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1099_run16_eq : (box36647_15_gram1099_run8.bind (run row36647Orientation.signs 8 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4)) = box36647_15_gram1099_run16 := by decide +kernel

private def box36647_15_gram1099_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1099_run16.bind (run row36647Orientation.signs 8 0x7120721072a570a5a7657165a08470838073a06287428042))).map Grid.toRows)
private def box36647_15_gram1099_run24 : Option (Grid 11) := box36647_15_gram1099_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1099_run24_eq : (box36647_15_gram1099_run16.bind (run row36647Orientation.signs 8 0x7120721072a570a5a7657165a08470838073a06287428042)) = box36647_15_gram1099_run24 := by decide +kernel

private def box36647_15_gram1099_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1099_run24.bind (run row36647Orientation.signs 4 0x7120721072a570a5))).map Grid.toRows)
private def box36647_15_gram1099_run32 : Option (Grid 11) := box36647_15_gram1099_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1099_run32_eq : (box36647_15_gram1099_run24.bind (run row36647Orientation.signs 4 0x7120721072a570a5)) = box36647_15_gram1099_run32 := by decide +kernel

private theorem box36647_15_gram1099_run : box36647_15_gram1097_right.bind (run row36647Orientation.signs 36 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4765491547154749260525042a96140515021a4654265a1652165986495646154) = box36647_15_gram1099_run32 :=
  run_from_eq row36647Orientation.signs 8 28 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4765491547154749260525042a96140515021a4654265a1652165986495646154 box36647_15_gram1099_run0_eq (run_from_eq row36647Orientation.signs 8 20 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4765491547154749260525042a9614051 box36647_15_gram1099_run8_eq (run_from_eq row36647Orientation.signs 8 12 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4 box36647_15_gram1099_run16_eq (run_from_eq row36647Orientation.signs 8 4 0x7120721072a570a5a7657165a08470838073a06287428042 box36647_15_gram1099_run24_eq (box36647_15_gram1099_run32_eq))))

def box36647_15_gram1099 : Tree 11 := .close 36 0x7120721072a570a5a7657165a08470838073a062874280427042a7917691405182a992a692a491a4765491547154749260525042a96140515021a4654265a1652165986495646154
private theorem box36647_15_gram1099_checked : box36647_15_gram1099.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1097_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1099_run (by decide +kernel)

def box36647_15_gram1097 : Tree 11 := .split 16 0x92a6a96186a491a442519051502121a6a4654265a16591546154a06260525041 4 6 (-188816934543098) box36647_15_gram1098 box36647_15_gram1099
private theorem box36647_15_gram1097_checked : box36647_15_gram1097.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1091_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1097_run box36647_15_gram1097_left_eq box36647_15_gram1097_right_eq box36647_15_gram1098_checked box36647_15_gram1099_checked

def box36647_15_gram1091 : Tree 11 := .split 9 0x619491a4a964a465915442a6a496a4659564 4 5 (115145091884018) box36647_15_gram1092 box36647_15_gram1097
private theorem box36647_15_gram1091_checked : box36647_15_gram1091.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1090_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1091_run box36647_15_gram1091_left_eq box36647_15_gram1091_right_eq box36647_15_gram1092_checked box36647_15_gram1097_checked

private def box36647_15_gram1100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1090_right.bind (run row36647Orientation.signs 5 0x65416154619491549564))).map Grid.toRows)
private def box36647_15_gram1100_run0 : Option (Grid 11) := box36647_15_gram1100_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1100_run0_eq : (box36647_15_gram1090_right.bind (run row36647Orientation.signs 5 0x65416154619491549564)) = box36647_15_gram1100_run0 := by decide +kernel

private theorem box36647_15_gram1100_run : box36647_15_gram1090_right.bind (run row36647Orientation.signs 5 0x65416154619491549564) = box36647_15_gram1100_run0 :=
  box36647_15_gram1100_run0_eq

def box36647_15_gram1100 : Tree 11 := .close 5 0x65416154619491549564
private theorem box36647_15_gram1100_checked : box36647_15_gram1100.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1090_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1100_run (by decide +kernel)

def box36647_15_gram1090 : Tree 11 := .split 5 0x65a2a26565a2a26565a2 4 6 (-176538294099918) box36647_15_gram1091 box36647_15_gram1100
private theorem box36647_15_gram1090_checked : box36647_15_gram1090.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1089_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1090_run box36647_15_gram1090_left_eq box36647_15_gram1090_right_eq box36647_15_gram1091_checked box36647_15_gram1100_checked

private def box36647_15_gram1101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1089_right.bind (run row36647Orientation.signs 1 0x9154))).map Grid.toRows)
private def box36647_15_gram1101_run0 : Option (Grid 11) := box36647_15_gram1101_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1101_run0_eq : (box36647_15_gram1089_right.bind (run row36647Orientation.signs 1 0x9154)) = box36647_15_gram1101_run0 := by decide +kernel

private theorem box36647_15_gram1101_run : box36647_15_gram1089_right.bind (run row36647Orientation.signs 1 0x9154) = box36647_15_gram1101_run0 :=
  box36647_15_gram1101_run0_eq

private def box36647_15_gram1101_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1101_run0 0 0 4 6 (-176538294099918) false).map Grid.toRows)
private def box36647_15_gram1101_left : Option (Grid 11) := box36647_15_gram1101_leftRows.map Grid.ofRows
private theorem box36647_15_gram1101_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1101_run0 0 0 4 6 (-176538294099918) false = box36647_15_gram1101_left := by decide +kernel

private def box36647_15_gram1101_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1101_run0 0 0 4 6 (-176538294099918) true).map Grid.toRows)
private def box36647_15_gram1101_right : Option (Grid 11) := box36647_15_gram1101_rightRows.map Grid.ofRows
private theorem box36647_15_gram1101_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1101_run0 0 0 4 6 (-176538294099918) true = box36647_15_gram1101_right := by decide +kernel

private def box36647_15_gram1102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1101_left.bind (run row36647Orientation.signs 8 0x21a6618481a986a491a4a964a496a46598648654))).map Grid.toRows)
private def box36647_15_gram1102_run0 : Option (Grid 11) := box36647_15_gram1102_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1102_run0_eq : (box36647_15_gram1101_left.bind (run row36647Orientation.signs 8 0x21a6618481a986a491a4a964a496a46598648654)) = box36647_15_gram1102_run0 := by decide +kernel

private def box36647_15_gram1102_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1102_run0.bind (run row36647Orientation.signs 2 0x21a66184))).map Grid.toRows)
private def box36647_15_gram1102_run8 : Option (Grid 11) := box36647_15_gram1102_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1102_run8_eq : (box36647_15_gram1102_run0.bind (run row36647Orientation.signs 2 0x21a66184)) = box36647_15_gram1102_run8 := by decide +kernel

private theorem box36647_15_gram1102_run : box36647_15_gram1101_left.bind (run row36647Orientation.signs 10 0x21a6618481a986a491a4a964a496a46598648654) = box36647_15_gram1102_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x21a6618481a986a491a4a964a496a46598648654 box36647_15_gram1102_run0_eq (box36647_15_gram1102_run8_eq)

private def box36647_15_gram1102_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1102_run8 0 0 4 5 (139702372770378) false).map Grid.toRows)
private def box36647_15_gram1102_left : Option (Grid 11) := box36647_15_gram1102_leftRows.map Grid.ofRows
private theorem box36647_15_gram1102_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1102_run8 0 0 4 5 (139702372770378) false = box36647_15_gram1102_left := by decide +kernel

private def box36647_15_gram1102_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1102_run8 0 0 4 5 (139702372770378) true).map Grid.toRows)
private def box36647_15_gram1102_right : Option (Grid 11) := box36647_15_gram1102_rightRows.map Grid.ofRows
private theorem box36647_15_gram1102_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1102_run8 0 0 4 5 (139702372770378) true = box36647_15_gram1102_right := by decide +kernel

private def box36647_15_gram1103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1102_left.bind (run row36647Orientation.signs 8 0x92a6a961426591a44251a46521656154))).map Grid.toRows)
private def box36647_15_gram1103_run0 : Option (Grid 11) := box36647_15_gram1103_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1103_run0_eq : (box36647_15_gram1102_left.bind (run row36647Orientation.signs 8 0x92a6a961426591a44251a46521656154)) = box36647_15_gram1103_run0 := by decide +kernel

private theorem box36647_15_gram1103_run : box36647_15_gram1102_left.bind (run row36647Orientation.signs 8 0x92a6a961426591a44251a46521656154) = box36647_15_gram1103_run0 :=
  box36647_15_gram1103_run0_eq

private def box36647_15_gram1103_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1103_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1103_left : Option (Grid 11) := box36647_15_gram1103_leftRows.map Grid.ofRows
private theorem box36647_15_gram1103_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1103_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram1103_left := by decide +kernel

private def box36647_15_gram1103_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1103_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1103_right : Option (Grid 11) := box36647_15_gram1103_rightRows.map Grid.ofRows
private theorem box36647_15_gram1103_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1103_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram1103_right := by decide +kernel

private def box36647_15_gram1104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1103_left.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a491a4a96471547492a0625042405150213120a4967495a4652165986495646154))).map Grid.toRows)
private def box36647_15_gram1104_run0 : Option (Grid 11) := box36647_15_gram1104_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1104_run0_eq : (box36647_15_gram1103_left.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a491a4a96471547492a0625042405150213120a4967495a4652165986495646154)) = box36647_15_gram1104_run0 := by decide +kernel

private def box36647_15_gram1104_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1104_run0.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a491a4a96471547492a062504240515021))).map Grid.toRows)
private def box36647_15_gram1104_run8 : Option (Grid 11) := box36647_15_gram1104_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1104_run8_eq : (box36647_15_gram1104_run0.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a491a4a96471547492a062504240515021)) = box36647_15_gram1104_run8 := by decide +kernel

private def box36647_15_gram1104_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1104_run8.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a4))).map Grid.toRows)
private def box36647_15_gram1104_run16 : Option (Grid 11) := box36647_15_gram1104_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1104_run16_eq : (box36647_15_gram1104_run8.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a4)) = box36647_15_gram1104_run16 := by decide +kernel

private def box36647_15_gram1104_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1104_run16.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a042))).map Grid.toRows)
private def box36647_15_gram1104_run24 : Option (Grid 11) := box36647_15_gram1104_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1104_run24_eq : (box36647_15_gram1104_run16.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a042)) = box36647_15_gram1104_run24 := by decide +kernel

private def box36647_15_gram1104_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1104_run24.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a8))).map Grid.toRows)
private def box36647_15_gram1104_run32 : Option (Grid 11) := box36647_15_gram1104_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1104_run32_eq : (box36647_15_gram1104_run24.bind (run row36647Orientation.signs 8 0x80738072874270428732824072403240431082a940a8)) = box36647_15_gram1104_run32 := by decide +kernel

private def box36647_15_gram1104_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1104_run32.bind (run row36647Orientation.signs 3 0x807380728742))).map Grid.toRows)
private def box36647_15_gram1104_run40 : Option (Grid 11) := box36647_15_gram1104_run40Rows.map Grid.ofRows
private theorem box36647_15_gram1104_run40_eq : (box36647_15_gram1104_run32.bind (run row36647Orientation.signs 3 0x807380728742)) = box36647_15_gram1104_run40 := by decide +kernel

private theorem box36647_15_gram1104_run : box36647_15_gram1103_left.bind (run row36647Orientation.signs 43 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a491a4a96471547492a0625042405150213120a4967495a4652165986495646154) = box36647_15_gram1104_run40 :=
  run_from_eq row36647Orientation.signs 8 35 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a491a4a96471547492a0625042405150213120a4967495a4652165986495646154 box36647_15_gram1104_run0_eq (run_from_eq row36647Orientation.signs 8 27 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a491a4a96471547492a062504240515021 box36647_15_gram1104_run8_eq (run_from_eq row36647Orientation.signs 8 19 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a4 box36647_15_gram1104_run16_eq (run_from_eq row36647Orientation.signs 8 11 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a042 box36647_15_gram1104_run24_eq (run_from_eq row36647Orientation.signs 8 3 0x80738072874270428732824072403240431082a940a8 box36647_15_gram1104_run32_eq (box36647_15_gram1104_run40_eq)))))

def box36647_15_gram1104 : Tree 11 := .close 43 0x80738072874270428732824072403240431082a940a872a5a76598647083807374928742a04280427042a791405182a992a686a492a491a4a96471547492a0625042405150213120a4967495a4652165986495646154
private theorem box36647_15_gram1104_checked : box36647_15_gram1104.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1103_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1104_run (by decide +kernel)

private def box36647_15_gram1105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1103_right.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a992a692a474925042a96140515021a4654265216598646154))).map Grid.toRows)
private def box36647_15_gram1105_run0 : Option (Grid 11) := box36647_15_gram1105_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1105_run0_eq : (box36647_15_gram1103_right.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a992a692a474925042a96140515021a4654265216598646154)) = box36647_15_gram1105_run0 := by decide +kernel

private def box36647_15_gram1105_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1105_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a992a692a474925042))).map Grid.toRows)
private def box36647_15_gram1105_run8 : Option (Grid 11) := box36647_15_gram1105_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1105_run8_eq : (box36647_15_gram1105_run0.bind (run row36647Orientation.signs 8 0x40a880738742a0427042405182a992a692a474925042)) = box36647_15_gram1105_run8 := by decide +kernel

private def box36647_15_gram1105_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1105_run8.bind (run row36647Orientation.signs 3 0x40a880738742))).map Grid.toRows)
private def box36647_15_gram1105_run16 : Option (Grid 11) := box36647_15_gram1105_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1105_run16_eq : (box36647_15_gram1105_run8.bind (run row36647Orientation.signs 3 0x40a880738742)) = box36647_15_gram1105_run16 := by decide +kernel

private theorem box36647_15_gram1105_run : box36647_15_gram1103_right.bind (run row36647Orientation.signs 19 0x40a880738742a0427042405182a992a692a474925042a96140515021a4654265216598646154) = box36647_15_gram1105_run16 :=
  run_from_eq row36647Orientation.signs 8 11 0x40a880738742a0427042405182a992a692a474925042a96140515021a4654265216598646154 box36647_15_gram1105_run0_eq (run_from_eq row36647Orientation.signs 8 3 0x40a880738742a0427042405182a992a692a474925042 box36647_15_gram1105_run8_eq (box36647_15_gram1105_run16_eq))

def box36647_15_gram1105 : Tree 11 := .close 19 0x40a880738742a0427042405182a992a692a474925042a96140515021a4654265216598646154
private theorem box36647_15_gram1105_checked : box36647_15_gram1105.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1103_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1105_run (by decide +kernel)

def box36647_15_gram1103 : Tree 11 := .split 8 0x92a6a961426591a44251a46521656154 4 6 (-188816934543098) box36647_15_gram1104 box36647_15_gram1105
private theorem box36647_15_gram1103_checked : box36647_15_gram1103.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1102_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1103_run box36647_15_gram1103_left_eq box36647_15_gram1103_right_eq box36647_15_gram1104_checked box36647_15_gram1105_checked

private def box36647_15_gram1106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1102_right.bind (run row36647Orientation.signs 8 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541216581a4618481a991a45042a96142a6a4657694618486548154715474514251))).map Grid.toRows)
private def box36647_15_gram1106_run0 : Option (Grid 11) := box36647_15_gram1106_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1106_run0_eq : (box36647_15_gram1102_right.bind (run row36647Orientation.signs 8 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541216581a4618481a991a45042a96142a6a4657694618486548154715474514251)) = box36647_15_gram1106_run0 := by decide +kernel

private def box36647_15_gram1106_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1106_run0.bind (run row36647Orientation.signs 8 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541216581a4618481a991a45042a96142a6))).map Grid.toRows)
private def box36647_15_gram1106_run8 : Option (Grid 11) := box36647_15_gram1106_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1106_run8_eq : (box36647_15_gram1106_run0.bind (run row36647Orientation.signs 8 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541216581a4618481a991a45042a96142a6)) = box36647_15_gram1106_run8 := by decide +kernel

private def box36647_15_gram1106_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1106_run8.bind (run row36647Orientation.signs 8 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541))).map Grid.toRows)
private def box36647_15_gram1106_run16 : Option (Grid 11) := box36647_15_gram1106_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1106_run16_eq : (box36647_15_gram1106_run8.bind (run row36647Orientation.signs 8 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541)) = box36647_15_gram1106_run16 := by decide +kernel

private def box36647_15_gram1106_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1106_run16.bind (run row36647Orientation.signs 8 0x7042769172a5a76571547492a7627691749671657691))).map Grid.toRows)
private def box36647_15_gram1106_run24 : Option (Grid 11) := box36647_15_gram1106_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1106_run24_eq : (box36647_15_gram1106_run16.bind (run row36647Orientation.signs 8 0x7042769172a5a76571547492a7627691749671657691)) = box36647_15_gram1106_run24 := by decide +kernel

private def box36647_15_gram1106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1106_run24.bind (run row36647Orientation.signs 3 0x7042769172a5))).map Grid.toRows)
private def box36647_15_gram1106_run32 : Option (Grid 11) := box36647_15_gram1106_run32Rows.map Grid.ofRows
private theorem box36647_15_gram1106_run32_eq : (box36647_15_gram1106_run24.bind (run row36647Orientation.signs 3 0x7042769172a5)) = box36647_15_gram1106_run32 := by decide +kernel

private theorem box36647_15_gram1106_run : box36647_15_gram1102_right.bind (run row36647Orientation.signs 35 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541216581a4618481a991a45042a96142a6a4657694618486548154715474514251) = box36647_15_gram1106_run32 :=
  run_from_eq row36647Orientation.signs 8 27 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541216581a4618481a991a45042a96142a6a4657694618486548154715474514251 box36647_15_gram1106_run0_eq (run_from_eq row36647Orientation.signs 8 19 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541216581a4618481a991a45042a96142a6 box36647_15_gram1106_run8_eq (run_from_eq row36647Orientation.signs 8 11 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541 box36647_15_gram1106_run16_eq (run_from_eq row36647Orientation.signs 8 3 0x7042769172a5a76571547492a7627691749671657691 box36647_15_gram1106_run24_eq (box36647_15_gram1106_run32_eq))))

private def box36647_15_gram1106_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1106_run32 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram1106_left : Option (Grid 11) := box36647_15_gram1106_leftRows.map Grid.ofRows
private theorem box36647_15_gram1106_left_eq : splitChild? row36647Orientation.signs box36647_15_gram1106_run32 0 0 4 6 (-188816934543098) false = box36647_15_gram1106_left := by decide +kernel

private def box36647_15_gram1106_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram1106_run32 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram1106_right : Option (Grid 11) := box36647_15_gram1106_rightRows.map Grid.ofRows
private theorem box36647_15_gram1106_right_eq : splitChild? row36647Orientation.signs box36647_15_gram1106_run32 0 0 4 6 (-188816934543098) true = box36647_15_gram1106_right := by decide +kernel

private def box36647_15_gram1107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1106_left.bind (run row36647Orientation.signs 8 0x724374924382321082a992a6317642a56385716598a486a4a96476913120a49653766385a465716521656184865453423270))).map Grid.toRows)
private def box36647_15_gram1107_run0 : Option (Grid 11) := box36647_15_gram1107_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1107_run0_eq : (box36647_15_gram1106_left.bind (run row36647Orientation.signs 8 0x724374924382321082a992a6317642a56385716598a486a4a96476913120a49653766385a465716521656184865453423270)) = box36647_15_gram1107_run0 := by decide +kernel

private def box36647_15_gram1107_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1107_run0.bind (run row36647Orientation.signs 8 0x724374924382321082a992a6317642a56385716598a486a4a96476913120a4965376))).map Grid.toRows)
private def box36647_15_gram1107_run8 : Option (Grid 11) := box36647_15_gram1107_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1107_run8_eq : (box36647_15_gram1107_run0.bind (run row36647Orientation.signs 8 0x724374924382321082a992a6317642a56385716598a486a4a96476913120a4965376)) = box36647_15_gram1107_run8 := by decide +kernel

private def box36647_15_gram1107_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1107_run8.bind (run row36647Orientation.signs 8 0x724374924382321082a992a6317642a56385))).map Grid.toRows)
private def box36647_15_gram1107_run16 : Option (Grid 11) := box36647_15_gram1107_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1107_run16_eq : (box36647_15_gram1107_run8.bind (run row36647Orientation.signs 8 0x724374924382321082a992a6317642a56385)) = box36647_15_gram1107_run16 := by decide +kernel

private def box36647_15_gram1107_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1107_run16.bind (run row36647Orientation.signs 1 0x7243))).map Grid.toRows)
private def box36647_15_gram1107_run24 : Option (Grid 11) := box36647_15_gram1107_run24Rows.map Grid.ofRows
private theorem box36647_15_gram1107_run24_eq : (box36647_15_gram1107_run16.bind (run row36647Orientation.signs 1 0x7243)) = box36647_15_gram1107_run24 := by decide +kernel

private theorem box36647_15_gram1107_run : box36647_15_gram1106_left.bind (run row36647Orientation.signs 25 0x724374924382321082a992a6317642a56385716598a486a4a96476913120a49653766385a465716521656184865453423270) = box36647_15_gram1107_run24 :=
  run_from_eq row36647Orientation.signs 8 17 0x724374924382321082a992a6317642a56385716598a486a4a96476913120a49653766385a465716521656184865453423270 box36647_15_gram1107_run0_eq (run_from_eq row36647Orientation.signs 8 9 0x724374924382321082a992a6317642a56385716598a486a4a96476913120a4965376 box36647_15_gram1107_run8_eq (run_from_eq row36647Orientation.signs 8 1 0x724374924382321082a992a6317642a56385 box36647_15_gram1107_run16_eq (box36647_15_gram1107_run24_eq)))

def box36647_15_gram1107 : Tree 11 := .close 25 0x724374924382321082a992a6317642a56385716598a486a4a96476913120a49653766385a465716521656184865453423270
private theorem box36647_15_gram1107_checked : box36647_15_gram1107.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1106_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1107_run (by decide +kernel)

private def box36647_15_gram1108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1106_right.bind (run row36647Orientation.signs 8 0x873272313120321082a992a6317663858765716586a453427691a961425132703120a46571652165986461546372))).map Grid.toRows)
private def box36647_15_gram1108_run0 : Option (Grid 11) := box36647_15_gram1108_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1108_run0_eq : (box36647_15_gram1106_right.bind (run row36647Orientation.signs 8 0x873272313120321082a992a6317663858765716586a453427691a961425132703120a46571652165986461546372)) = box36647_15_gram1108_run0 := by decide +kernel

private def box36647_15_gram1108_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1108_run0.bind (run row36647Orientation.signs 8 0x873272313120321082a992a6317663858765716586a453427691a9614251))).map Grid.toRows)
private def box36647_15_gram1108_run8 : Option (Grid 11) := box36647_15_gram1108_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1108_run8_eq : (box36647_15_gram1108_run0.bind (run row36647Orientation.signs 8 0x873272313120321082a992a6317663858765716586a453427691a9614251)) = box36647_15_gram1108_run8 := by decide +kernel

private def box36647_15_gram1108_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1108_run8.bind (run row36647Orientation.signs 7 0x873272313120321082a992a63176))).map Grid.toRows)
private def box36647_15_gram1108_run16 : Option (Grid 11) := box36647_15_gram1108_run16Rows.map Grid.ofRows
private theorem box36647_15_gram1108_run16_eq : (box36647_15_gram1108_run8.bind (run row36647Orientation.signs 7 0x873272313120321082a992a63176)) = box36647_15_gram1108_run16 := by decide +kernel

private theorem box36647_15_gram1108_run : box36647_15_gram1106_right.bind (run row36647Orientation.signs 23 0x873272313120321082a992a6317663858765716586a453427691a961425132703120a46571652165986461546372) = box36647_15_gram1108_run16 :=
  run_from_eq row36647Orientation.signs 8 15 0x873272313120321082a992a6317663858765716586a453427691a961425132703120a46571652165986461546372 box36647_15_gram1108_run0_eq (run_from_eq row36647Orientation.signs 8 7 0x873272313120321082a992a6317663858765716586a453427691a9614251 box36647_15_gram1108_run8_eq (box36647_15_gram1108_run16_eq))

def box36647_15_gram1108 : Tree 11 := .close 23 0x873272313120321082a992a6317663858765716586a453427691a961425132703120a46571652165986461546372
private theorem box36647_15_gram1108_checked : box36647_15_gram1108.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1106_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1108_run (by decide +kernel)

def box36647_15_gram1106 : Tree 11 := .split 35 0x7042769172a5a76571547492a7627691749671657691405192a671657691a961425161848541216581a4618481a991a45042a96142a6a4657694618486548154715474514251 4 6 (-188816934543098) box36647_15_gram1107 box36647_15_gram1108
private theorem box36647_15_gram1106_checked : box36647_15_gram1106.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1102_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1106_run box36647_15_gram1106_left_eq box36647_15_gram1106_right_eq box36647_15_gram1107_checked box36647_15_gram1108_checked

def box36647_15_gram1102 : Tree 11 := .split 10 0x21a6618481a986a491a4a964a496a46598648654 4 5 (139702372770378) box36647_15_gram1103 box36647_15_gram1106
private theorem box36647_15_gram1102_checked : box36647_15_gram1102.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1101_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1102_run box36647_15_gram1102_left_eq box36647_15_gram1102_right_eq box36647_15_gram1103_checked box36647_15_gram1106_checked

private def box36647_15_gram1109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1101_right.bind (run row36647Orientation.signs 8 0x5164546164516154618481a986a491a4a9649864a465))).map Grid.toRows)
private def box36647_15_gram1109_run0 : Option (Grid 11) := box36647_15_gram1109_run0Rows.map Grid.ofRows
private theorem box36647_15_gram1109_run0_eq : (box36647_15_gram1101_right.bind (run row36647Orientation.signs 8 0x5164546164516154618481a986a491a4a9649864a465)) = box36647_15_gram1109_run0 := by decide +kernel

private def box36647_15_gram1109_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram1109_run0.bind (run row36647Orientation.signs 3 0x516454616451))).map Grid.toRows)
private def box36647_15_gram1109_run8 : Option (Grid 11) := box36647_15_gram1109_run8Rows.map Grid.ofRows
private theorem box36647_15_gram1109_run8_eq : (box36647_15_gram1109_run0.bind (run row36647Orientation.signs 3 0x516454616451)) = box36647_15_gram1109_run8 := by decide +kernel

private theorem box36647_15_gram1109_run : box36647_15_gram1101_right.bind (run row36647Orientation.signs 11 0x5164546164516154618481a986a491a4a9649864a465) = box36647_15_gram1109_run8 :=
  run_from_eq row36647Orientation.signs 8 3 0x5164546164516154618481a986a491a4a9649864a465 box36647_15_gram1109_run0_eq (box36647_15_gram1109_run8_eq)

def box36647_15_gram1109 : Tree 11 := .close 11 0x5164546164516154618481a986a491a4a9649864a465
private theorem box36647_15_gram1109_checked : box36647_15_gram1109.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1101_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram1109_run (by decide +kernel)

def box36647_15_gram1101 : Tree 11 := .split 1 0x9154 4 6 (-176538294099918) box36647_15_gram1102 box36647_15_gram1109
private theorem box36647_15_gram1101_checked : box36647_15_gram1101.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1089_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1101_run box36647_15_gram1101_left_eq box36647_15_gram1101_right_eq box36647_15_gram1102_checked box36647_15_gram1109_checked

def box36647_15_gram1089 : Tree 11 := .split 12 0xa26565a2a26565a2a26565a2a26565a2a26565a261a5a265 4 5 (127423732327198) box36647_15_gram1090 box36647_15_gram1101
theorem box36647_15_gram1089_checked : box36647_15_gram1089.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram1088_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram1089_run box36647_15_gram1089_left_eq box36647_15_gram1089_right_eq box36647_15_gram1090_checked box36647_15_gram1101_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
