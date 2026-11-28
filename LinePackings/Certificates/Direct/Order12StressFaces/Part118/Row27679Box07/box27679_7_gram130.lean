module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27679Box07.Bounds

/-! # Gram checks for row 27679 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27679_7_gram130_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram114_right.bind (run row27679Orientation.signs 2 0x70317341))).map Grid.toRows)
private def box27679_7_gram130_run0 : Option (Grid 12) := box27679_7_gram130_run0Rows.map Grid.ofRows
private theorem box27679_7_gram130_run0_eq : (box27679_7_gram114_right.bind (run row27679Orientation.signs 2 0x70317341)) = box27679_7_gram130_run0 := by decide +kernel

private theorem box27679_7_gram130_run : box27679_7_gram114_right.bind (run row27679Orientation.signs 2 0x70317341) = box27679_7_gram130_run0 :=
  box27679_7_gram130_run0_eq

private def box27679_7_gram130_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram130_run0 0 0 3 4 (156515704521614) false).map Grid.toRows)
private def box27679_7_gram130_left : Option (Grid 12) := box27679_7_gram130_leftRows.map Grid.ofRows
private theorem box27679_7_gram130_left_eq : splitChild? row27679Orientation.signs box27679_7_gram130_run0 0 0 3 4 (156515704521614) false = box27679_7_gram130_left := by decide +kernel

private def box27679_7_gram130_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram130_run0 0 0 3 4 (156515704521614) true).map Grid.toRows)
private def box27679_7_gram130_right : Option (Grid 12) := box27679_7_gram130_rightRows.map Grid.ofRows
private theorem box27679_7_gram130_right_eq : splitChild? row27679Orientation.signs box27679_7_gram130_run0 0 0 3 4 (156515704521614) true = box27679_7_gram130_right := by decide +kernel

private def box27679_7_gram131_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram130_left.bind (run row27679Orientation.signs 8 0xb7419140b19376539843914390434031))).map Grid.toRows)
private def box27679_7_gram131_run0 : Option (Grid 12) := box27679_7_gram131_run0Rows.map Grid.ofRows
private theorem box27679_7_gram131_run0_eq : (box27679_7_gram130_left.bind (run row27679Orientation.signs 8 0xb7419140b19376539843914390434031)) = box27679_7_gram131_run0 := by decide +kernel

private theorem box27679_7_gram131_run : box27679_7_gram130_left.bind (run row27679Orientation.signs 8 0xb7419140b19376539843914390434031) = box27679_7_gram131_run0 :=
  box27679_7_gram131_run0_eq

private def box27679_7_gram131_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram131_run0 0 0 1 7 (-70400456195905) false).map Grid.toRows)
private def box27679_7_gram131_left : Option (Grid 12) := box27679_7_gram131_leftRows.map Grid.ofRows
private theorem box27679_7_gram131_left_eq : splitChild? row27679Orientation.signs box27679_7_gram131_run0 0 0 1 7 (-70400456195905) false = box27679_7_gram131_left := by decide +kernel

private def box27679_7_gram131_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram131_run0 0 0 1 7 (-70400456195905) true).map Grid.toRows)
private def box27679_7_gram131_right : Option (Grid 12) := box27679_7_gram131_rightRows.map Grid.ofRows
private theorem box27679_7_gram131_right_eq : splitChild? row27679Orientation.signs box27679_7_gram131_run0 0 0 1 7 (-70400456195905) true = box27679_7_gram131_right := by decide +kernel

private def box27679_7_gram132_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram131_left.bind (run row27679Orientation.signs 6 0xa387a897a397987197417341))).map Grid.toRows)
private def box27679_7_gram132_run0 : Option (Grid 12) := box27679_7_gram132_run0Rows.map Grid.ofRows
private theorem box27679_7_gram132_run0_eq : (box27679_7_gram131_left.bind (run row27679Orientation.signs 6 0xa387a897a397987197417341)) = box27679_7_gram132_run0 := by decide +kernel

private theorem box27679_7_gram132_run : box27679_7_gram131_left.bind (run row27679Orientation.signs 6 0xa387a897a397987197417341) = box27679_7_gram132_run0 :=
  box27679_7_gram132_run0_eq

private def box27679_7_gram132_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram132_run0 0 0 3 4 (151492937934378) false).map Grid.toRows)
private def box27679_7_gram132_left : Option (Grid 12) := box27679_7_gram132_leftRows.map Grid.ofRows
private theorem box27679_7_gram132_left_eq : splitChild? row27679Orientation.signs box27679_7_gram132_run0 0 0 3 4 (151492937934378) false = box27679_7_gram132_left := by decide +kernel

private def box27679_7_gram132_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram132_run0 0 0 3 4 (151492937934378) true).map Grid.toRows)
private def box27679_7_gram132_right : Option (Grid 12) := box27679_7_gram132_rightRows.map Grid.ofRows
private theorem box27679_7_gram132_right_eq : splitChild? row27679Orientation.signs box27679_7_gram132_run0 0 0 3 4 (151492937934378) true = box27679_7_gram132_right := by decide +kernel

private def box27679_7_gram133_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram132_left.bind (run row27679Orientation.signs 32 0x917676a561a5a675976575a3a673a6539571a371537153a7a387a1877596a895a365a16575a3a973a67385739571857185a7a8976197a36575a3a67375637632987197413270a397a38781739143734170414031))).map Grid.toRows)
private def box27679_7_gram133_run0 : Option (Grid 12) := box27679_7_gram133_run0Rows.map Grid.ofRows
private theorem box27679_7_gram133_run0_eq : (box27679_7_gram132_left.bind (run row27679Orientation.signs 32 0x917676a561a5a675976575a3a673a6539571a371537153a7a387a1877596a895a365a16575a3a973a67385739571857185a7a8976197a36575a3a67375637632987197413270a397a38781739143734170414031)) = box27679_7_gram133_run0 := by decide +kernel

private def box27679_7_gram133_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram133_run0.bind (run row27679Orientation.signs 10 0x917676a561a5a675976575a3a673a6539571a371))).map Grid.toRows)
private def box27679_7_gram133_run32 : Option (Grid 12) := box27679_7_gram133_run32Rows.map Grid.ofRows
private theorem box27679_7_gram133_run32_eq : (box27679_7_gram133_run0.bind (run row27679Orientation.signs 10 0x917676a561a5a675976575a3a673a6539571a371)) = box27679_7_gram133_run32 := by decide +kernel

private theorem box27679_7_gram133_run : box27679_7_gram132_left.bind (run row27679Orientation.signs 42 0x917676a561a5a675976575a3a673a6539571a371537153a7a387a1877596a895a365a16575a3a973a67385739571857185a7a8976197a36575a3a67375637632987197413270a397a38781739143734170414031) = box27679_7_gram133_run32 :=
  run_from_eq row27679Orientation.signs 32 10 0x917676a561a5a675976575a3a673a6539571a371537153a7a387a1877596a895a365a16575a3a973a67385739571857185a7a8976197a36575a3a67375637632987197413270a397a38781739143734170414031 box27679_7_gram133_run0_eq (box27679_7_gram133_run32_eq)

def box27679_7_gram133 : Tree 12 := .close 42 0x917676a561a5a675976575a3a673a6539571a371537153a7a387a1877596a895a365a16575a3a973a67385739571857185a7a8976197a36575a3a67375637632987197413270a397a38781739143734170414031
private theorem box27679_7_gram133_checked : box27679_7_gram133.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram132_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram133_run (by decide +kernel)

private def box27679_7_gram134_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram132_right.bind (run row27679Orientation.signs 31 0x716575a3a3715341a387a187a895a165a67395718571547185a7a89761977596a36575a3a973a6737632957197413270a38775a398439143734170414031))).map Grid.toRows)
private def box27679_7_gram134_run0 : Option (Grid 12) := box27679_7_gram134_run0Rows.map Grid.ofRows
private theorem box27679_7_gram134_run0_eq : (box27679_7_gram132_right.bind (run row27679Orientation.signs 31 0x716575a3a3715341a387a187a895a165a67395718571547185a7a89761977596a36575a3a973a6737632957197413270a38775a398439143734170414031)) = box27679_7_gram134_run0 := by decide +kernel

private theorem box27679_7_gram134_run : box27679_7_gram132_right.bind (run row27679Orientation.signs 31 0x716575a3a3715341a387a187a895a165a67395718571547185a7a89761977596a36575a3a973a6737632957197413270a38775a398439143734170414031) = box27679_7_gram134_run0 :=
  box27679_7_gram134_run0_eq

def box27679_7_gram134 : Tree 12 := .close 31 0x716575a3a3715341a387a187a895a165a67395718571547185a7a89761977596a36575a3a973a6737632957197413270a38775a398439143734170414031
private theorem box27679_7_gram134_checked : box27679_7_gram134.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram132_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram134_run (by decide +kernel)

def box27679_7_gram132 : Tree 12 := .split 6 0xa387a897a397987197417341 3 4 (151492937934378) box27679_7_gram133 box27679_7_gram134
private theorem box27679_7_gram132_checked : box27679_7_gram132.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram131_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram132_run box27679_7_gram132_left_eq box27679_7_gram132_right_eq box27679_7_gram133_checked box27679_7_gram134_checked

private def box27679_7_gram135_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram131_right.bind (run row27679Orientation.signs 32 0x6431649061a5a175a67360726371643160316197a387a18761a5a36576a375a3a673a653a871a387a187a365a673a8637563a6538671534186b9a38761a5a895a175a365a673a971b67195718571547185a761a5a36575a3a6737563a3715341a187a17575a3a1325471a387217375638672763253413270a8b7a397b78198715471974173417041))).map Grid.toRows)
private def box27679_7_gram135_run0 : Option (Grid 12) := box27679_7_gram135_run0Rows.map Grid.ofRows
private theorem box27679_7_gram135_run0_eq : (box27679_7_gram131_right.bind (run row27679Orientation.signs 32 0x6431649061a5a175a67360726371643160316197a387a18761a5a36576a375a3a673a653a871a387a187a365a673a8637563a6538671534186b9a38761a5a895a175a365a673a971b67195718571547185a761a5a36575a3a6737563a3715341a187a17575a3a1325471a387217375638672763253413270a8b7a397b78198715471974173417041)) = box27679_7_gram135_run0 := by decide +kernel

private def box27679_7_gram135_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram135_run0.bind (run row27679Orientation.signs 32 0x6431649061a5a175a67360726371643160316197a387a18761a5a36576a375a3a673a653a871a387a187a365a673a8637563a6538671534186b9a38761a5a895a175a365a673a971))).map Grid.toRows)
private def box27679_7_gram135_run32 : Option (Grid 12) := box27679_7_gram135_run32Rows.map Grid.ofRows
private theorem box27679_7_gram135_run32_eq : (box27679_7_gram135_run0.bind (run row27679Orientation.signs 32 0x6431649061a5a175a67360726371643160316197a387a18761a5a36576a375a3a673a653a871a387a187a365a673a8637563a6538671534186b9a38761a5a895a175a365a673a971)) = box27679_7_gram135_run32 := by decide +kernel

private def box27679_7_gram135_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram135_run32.bind (run row27679Orientation.signs 4 0x6431649061a5a175))).map Grid.toRows)
private def box27679_7_gram135_run64 : Option (Grid 12) := box27679_7_gram135_run64Rows.map Grid.ofRows
private theorem box27679_7_gram135_run64_eq : (box27679_7_gram135_run32.bind (run row27679Orientation.signs 4 0x6431649061a5a175)) = box27679_7_gram135_run64 := by decide +kernel

private theorem box27679_7_gram135_run : box27679_7_gram131_right.bind (run row27679Orientation.signs 68 0x6431649061a5a175a67360726371643160316197a387a18761a5a36576a375a3a673a653a871a387a187a365a673a8637563a6538671534186b9a38761a5a895a175a365a673a971b67195718571547185a761a5a36575a3a6737563a3715341a187a17575a3a1325471a387217375638672763253413270a8b7a397b78198715471974173417041) = box27679_7_gram135_run64 :=
  run_from_eq row27679Orientation.signs 32 36 0x6431649061a5a175a67360726371643160316197a387a18761a5a36576a375a3a673a653a871a387a187a365a673a8637563a6538671534186b9a38761a5a895a175a365a673a971b67195718571547185a761a5a36575a3a6737563a3715341a187a17575a3a1325471a387217375638672763253413270a8b7a397b78198715471974173417041 box27679_7_gram135_run0_eq (run_from_eq row27679Orientation.signs 32 4 0x6431649061a5a175a67360726371643160316197a387a18761a5a36576a375a3a673a653a871a387a187a365a673a8637563a6538671534186b9a38761a5a895a175a365a673a971 box27679_7_gram135_run32_eq (box27679_7_gram135_run64_eq))

def box27679_7_gram135 : Tree 12 := .close 68 0x6431649061a5a175a67360726371643160316197a387a18761a5a36576a375a3a673a653a871a387a187a365a673a8637563a6538671534186b9a38761a5a895a175a365a673a971b67195718571547185a761a5a36575a3a6737563a3715341a187a17575a3a1325471a387217375638672763253413270a8b7a397b78198715471974173417041
private theorem box27679_7_gram135_checked : box27679_7_gram135.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram131_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram135_run (by decide +kernel)

def box27679_7_gram131 : Tree 12 := .split 8 0xb7419140b19376539843914390434031 1 7 (-70400456195905) box27679_7_gram132 box27679_7_gram135
private theorem box27679_7_gram131_checked : box27679_7_gram131.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram130_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram131_run box27679_7_gram131_left_eq box27679_7_gram131_right_eq box27679_7_gram132_checked box27679_7_gram135_checked

private def box27679_7_gram136_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram130_right.bind (run row27679Orientation.signs 15 0x9831b7409140b384b184b084b1938193b083984391439043804370414031))).map Grid.toRows)
private def box27679_7_gram136_run0 : Option (Grid 12) := box27679_7_gram136_run0Rows.map Grid.ofRows
private theorem box27679_7_gram136_run0_eq : (box27679_7_gram130_right.bind (run row27679Orientation.signs 15 0x9831b7409140b384b184b084b1938193b083984391439043804370414031)) = box27679_7_gram136_run0 := by decide +kernel

private theorem box27679_7_gram136_run : box27679_7_gram130_right.bind (run row27679Orientation.signs 15 0x9831b7409140b384b184b084b1938193b083984391439043804370414031) = box27679_7_gram136_run0 :=
  box27679_7_gram136_run0_eq

private def box27679_7_gram136_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram136_run0 0 0 1 7 (-70400456195905) false).map Grid.toRows)
private def box27679_7_gram136_left : Option (Grid 12) := box27679_7_gram136_leftRows.map Grid.ofRows
private theorem box27679_7_gram136_left_eq : splitChild? row27679Orientation.signs box27679_7_gram136_run0 0 0 1 7 (-70400456195905) false = box27679_7_gram136_left := by decide +kernel

private def box27679_7_gram136_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram136_run0 0 0 1 7 (-70400456195905) true).map Grid.toRows)
private def box27679_7_gram136_right : Option (Grid 12) := box27679_7_gram136_rightRows.map Grid.ofRows
private theorem box27679_7_gram136_right_eq : splitChild? row27679Orientation.signs box27679_7_gram136_run0 0 0 1 7 (-70400456195905) true = box27679_7_gram136_right := by decide +kernel

private def box27679_7_gram137_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram136_left.bind (run row27679Orientation.signs 3 0xa897a3979741))).map Grid.toRows)
private def box27679_7_gram137_run0 : Option (Grid 12) := box27679_7_gram137_run0Rows.map Grid.ofRows
private theorem box27679_7_gram137_run0_eq : (box27679_7_gram136_left.bind (run row27679Orientation.signs 3 0xa897a3979741)) = box27679_7_gram137_run0 := by decide +kernel

private theorem box27679_7_gram137_run : box27679_7_gram136_left.bind (run row27679Orientation.signs 3 0xa897a3979741) = box27679_7_gram137_run0 :=
  box27679_7_gram137_run0_eq

private def box27679_7_gram137_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram137_run0 0 0 3 4 (161538471108850) false).map Grid.toRows)
private def box27679_7_gram137_left : Option (Grid 12) := box27679_7_gram137_leftRows.map Grid.ofRows
private theorem box27679_7_gram137_left_eq : splitChild? row27679Orientation.signs box27679_7_gram137_run0 0 0 3 4 (161538471108850) false = box27679_7_gram137_left := by decide +kernel

private def box27679_7_gram137_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27679Orientation.signs box27679_7_gram137_run0 0 0 3 4 (161538471108850) true).map Grid.toRows)
private def box27679_7_gram137_right : Option (Grid 12) := box27679_7_gram137_rightRows.map Grid.ofRows
private theorem box27679_7_gram137_right_eq : splitChild? row27679Orientation.signs box27679_7_gram137_run0 0 0 3 4 (161538471108850) true = box27679_7_gram137_right := by decide +kernel

private def box27679_7_gram138_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram137_left.bind (run row27679Orientation.signs 32 0x917661a59765a673765375a19571a371a387a187a895a16575a3a6739571857185a7a8976197a36575a3a973a67375637632974198313270a397a38798439143734170414031))).map Grid.toRows)
private def box27679_7_gram138_run0 : Option (Grid 12) := box27679_7_gram138_run0Rows.map Grid.ofRows
private theorem box27679_7_gram138_run0_eq : (box27679_7_gram137_left.bind (run row27679Orientation.signs 32 0x917661a59765a673765375a19571a371a387a187a895a16575a3a6739571857185a7a8976197a36575a3a973a67375637632974198313270a397a38798439143734170414031)) = box27679_7_gram138_run0 := by decide +kernel

private def box27679_7_gram138_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram138_run0.bind (run row27679Orientation.signs 3 0x917661a59765))).map Grid.toRows)
private def box27679_7_gram138_run32 : Option (Grid 12) := box27679_7_gram138_run32Rows.map Grid.ofRows
private theorem box27679_7_gram138_run32_eq : (box27679_7_gram138_run0.bind (run row27679Orientation.signs 3 0x917661a59765)) = box27679_7_gram138_run32 := by decide +kernel

private theorem box27679_7_gram138_run : box27679_7_gram137_left.bind (run row27679Orientation.signs 35 0x917661a59765a673765375a19571a371a387a187a895a16575a3a6739571857185a7a8976197a36575a3a973a67375637632974198313270a397a38798439143734170414031) = box27679_7_gram138_run32 :=
  run_from_eq row27679Orientation.signs 32 3 0x917661a59765a673765375a19571a371a387a187a895a16575a3a6739571857185a7a8976197a36575a3a973a67375637632974198313270a397a38798439143734170414031 box27679_7_gram138_run0_eq (box27679_7_gram138_run32_eq)

def box27679_7_gram138 : Tree 12 := .close 35 0x917661a59765a673765375a19571a371a387a187a895a16575a3a6739571857185a7a8976197a36575a3a973a67375637632974198313270a397a38798439143734170414031
private theorem box27679_7_gram138_checked : box27679_7_gram138.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram137_left = true :=
  Tree.checkToFrom_close_eq box27679_7_gram138_run (by decide +kernel)

private def box27679_7_gram139_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram137_right.bind (run row27679Orientation.signs 22 0x719661a5a673a371a187a173a132a897a365a165a673617321737632974198313270a3879143734170414031))).map Grid.toRows)
private def box27679_7_gram139_run0 : Option (Grid 12) := box27679_7_gram139_run0Rows.map Grid.ofRows
private theorem box27679_7_gram139_run0_eq : (box27679_7_gram137_right.bind (run row27679Orientation.signs 22 0x719661a5a673a371a187a173a132a897a365a165a673617321737632974198313270a3879143734170414031)) = box27679_7_gram139_run0 := by decide +kernel

private theorem box27679_7_gram139_run : box27679_7_gram137_right.bind (run row27679Orientation.signs 22 0x719661a5a673a371a187a173a132a897a365a165a673617321737632974198313270a3879143734170414031) = box27679_7_gram139_run0 :=
  box27679_7_gram139_run0_eq

def box27679_7_gram139 : Tree 12 := .close 22 0x719661a5a673a371a187a173a132a897a365a165a673617321737632974198313270a3879143734170414031
private theorem box27679_7_gram139_checked : box27679_7_gram139.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram137_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram139_run (by decide +kernel)

def box27679_7_gram137 : Tree 12 := .split 3 0xa897a3979741 3 4 (161538471108850) box27679_7_gram138 box27679_7_gram139
private theorem box27679_7_gram137_checked : box27679_7_gram137.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram136_left = true :=
  Tree.checkToFrom_split_eq box27679_7_gram137_run box27679_7_gram137_left_eq box27679_7_gram137_right_eq box27679_7_gram138_checked box27679_7_gram139_checked

private def box27679_7_gram140_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram136_right.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a3b8a187a365a871a8615341a18761a5a165a673a863a65386715471a371a341534186b961a5a16575a3b683a6738671a4715471a371a651a34186b961a5a165a6737563b671a371a341534161a5a165a673a4715471a371a341a470a187a087a165a673617375638672763253413270a8b7a397a387b7815471974173417041))).map Grid.toRows)
private def box27679_7_gram140_run0 : Option (Grid 12) := box27679_7_gram140_run0Rows.map Grid.ofRows
private theorem box27679_7_gram140_run0_eq : (box27679_7_gram136_right.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a3b8a187a365a871a8615341a18761a5a165a673a863a65386715471a371a341534186b961a5a16575a3b683a6738671a4715471a371a651a34186b961a5a165a6737563b671a371a341534161a5a165a673a4715471a371a341a470a187a087a165a673617375638672763253413270a8b7a397a387b7815471974173417041)) = box27679_7_gram140_run0 := by decide +kernel

private def box27679_7_gram140_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram140_run0.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a3b8a187a365a871a8615341a18761a5a165a673a863a65386715471a371a341534186b961a5a16575a3b683a6738671a4715471a371a651a34186b961a5a165))).map Grid.toRows)
private def box27679_7_gram140_run32 : Option (Grid 12) := box27679_7_gram140_run32Rows.map Grid.ofRows
private theorem box27679_7_gram140_run32_eq : (box27679_7_gram140_run0.bind (run row27679Orientation.signs 32 0x719661a576a3a673a653a3b8a187a365a871a8615341a18761a5a165a673a863a65386715471a371a341534186b961a5a16575a3b683a6738671a4715471a371a651a34186b961a5a165)) = box27679_7_gram140_run32 := by decide +kernel

private def box27679_7_gram140_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27679_7_gram140_run32.bind (run row27679Orientation.signs 5 0x719661a576a3a673a653))).map Grid.toRows)
private def box27679_7_gram140_run64 : Option (Grid 12) := box27679_7_gram140_run64Rows.map Grid.ofRows
private theorem box27679_7_gram140_run64_eq : (box27679_7_gram140_run32.bind (run row27679Orientation.signs 5 0x719661a576a3a673a653)) = box27679_7_gram140_run64 := by decide +kernel

private theorem box27679_7_gram140_run : box27679_7_gram136_right.bind (run row27679Orientation.signs 69 0x719661a576a3a673a653a3b8a187a365a871a8615341a18761a5a165a673a863a65386715471a371a341534186b961a5a16575a3b683a6738671a4715471a371a651a34186b961a5a165a6737563b671a371a341534161a5a165a673a4715471a371a341a470a187a087a165a673617375638672763253413270a8b7a397a387b7815471974173417041) = box27679_7_gram140_run64 :=
  run_from_eq row27679Orientation.signs 32 37 0x719661a576a3a673a653a3b8a187a365a871a8615341a18761a5a165a673a863a65386715471a371a341534186b961a5a16575a3b683a6738671a4715471a371a651a34186b961a5a165a6737563b671a371a341534161a5a165a673a4715471a371a341a470a187a087a165a673617375638672763253413270a8b7a397a387b7815471974173417041 box27679_7_gram140_run0_eq (run_from_eq row27679Orientation.signs 32 5 0x719661a576a3a673a653a3b8a187a365a871a8615341a18761a5a165a673a863a65386715471a371a341534186b961a5a16575a3b683a6738671a4715471a371a651a34186b961a5a165 box27679_7_gram140_run32_eq (box27679_7_gram140_run64_eq))

def box27679_7_gram140 : Tree 12 := .close 69 0x719661a576a3a673a653a3b8a187a365a871a8615341a18761a5a165a673a863a65386715471a371a341534186b961a5a16575a3b683a6738671a4715471a371a651a34186b961a5a165a6737563b671a371a341534161a5a165a673a4715471a371a341a470a187a087a165a673617375638672763253413270a8b7a397a387b7815471974173417041
private theorem box27679_7_gram140_checked : box27679_7_gram140.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram136_right = true :=
  Tree.checkToFrom_close_eq box27679_7_gram140_run (by decide +kernel)

def box27679_7_gram136 : Tree 12 := .split 15 0x9831b7409140b384b184b084b1938193b083984391439043804370414031 1 7 (-70400456195905) box27679_7_gram137 box27679_7_gram140
private theorem box27679_7_gram136_checked : box27679_7_gram136.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram130_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram136_run box27679_7_gram136_left_eq box27679_7_gram136_right_eq box27679_7_gram137_checked box27679_7_gram140_checked

def box27679_7_gram130 : Tree 12 := .split 2 0x70317341 3 4 (156515704521614) box27679_7_gram131 box27679_7_gram136
theorem box27679_7_gram130_checked : box27679_7_gram130.checkToFrom row27679Orientation.signs (fun _ => false) box27679_7_gram114_right = true :=
  Tree.checkToFrom_split_eq box27679_7_gram130_run box27679_7_gram130_left_eq box27679_7_gram130_right_eq box27679_7_gram131_checked box27679_7_gram136_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
