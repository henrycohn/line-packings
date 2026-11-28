module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box01.Bounds

/-! # Gram checks for row 27686 on coherence interval 1

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_1_gram69_run : box27686_1_gram68_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram68_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram68_left

private def box27686_1_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram68_left 0 0 1 7 (-156654255211450) false).map Grid.toRows)
private def box27686_1_gram69_left : Option (Grid 12) := box27686_1_gram69_leftRows.map Grid.ofRows
private theorem box27686_1_gram69_left_eq : splitChild? row27686Orientation.signs box27686_1_gram68_left 0 0 1 7 (-156654255211450) false = box27686_1_gram69_left := by decide +kernel

private def box27686_1_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram68_left 0 0 1 7 (-156654255211450) true).map Grid.toRows)
private def box27686_1_gram69_right : Option (Grid 12) := box27686_1_gram69_rightRows.map Grid.ofRows
private theorem box27686_1_gram69_right_eq : splitChild? row27686Orientation.signs box27686_1_gram68_left 0 0 1 7 (-156654255211450) true = box27686_1_gram69_right := by decide +kernel

private def box27686_1_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram69_left.bind (run row27686Orientation.signs 23 0x439191737341974043917031917373419740439170319173734143919173917497409574a4715471974175417031))).map Grid.toRows)
private def box27686_1_gram70_run0 : Option (Grid 12) := box27686_1_gram70_run0Rows.map Grid.ofRows
private theorem box27686_1_gram70_run0_eq : (box27686_1_gram69_left.bind (run row27686Orientation.signs 23 0x439191737341974043917031917373419740439170319173734143919173917497409574a4715471974175417031)) = box27686_1_gram70_run0 := by decide +kernel

private theorem box27686_1_gram70_run : box27686_1_gram69_left.bind (run row27686Orientation.signs 23 0x439191737341974043917031917373419740439170319173734143919173917497409574a4715471974175417031) = box27686_1_gram70_run0 :=
  box27686_1_gram70_run0_eq

private def box27686_1_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram70_run0 0 0 1 10 (156654255211450) false).map Grid.toRows)
private def box27686_1_gram70_left : Option (Grid 12) := box27686_1_gram70_leftRows.map Grid.ofRows
private theorem box27686_1_gram70_left_eq : splitChild? row27686Orientation.signs box27686_1_gram70_run0 0 0 1 10 (156654255211450) false = box27686_1_gram70_left := by decide +kernel

private def box27686_1_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram70_run0 0 0 1 10 (156654255211450) true).map Grid.toRows)
private def box27686_1_gram70_right : Option (Grid 12) := box27686_1_gram70_rightRows.map Grid.ofRows
private theorem box27686_1_gram70_right_eq : splitChild? row27686Orientation.signs box27686_1_gram70_run0 0 0 1 10 (156654255211450) true = box27686_1_gram70_right := by decide +kernel

private theorem box27686_1_gram71_run : box27686_1_gram70_left.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram70_left :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram70_left

private def box27686_1_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram70_left 0 0 1 7 (-180405787128448) false).map Grid.toRows)
private def box27686_1_gram71_left : Option (Grid 12) := box27686_1_gram71_leftRows.map Grid.ofRows
private theorem box27686_1_gram71_left_eq : splitChild? row27686Orientation.signs box27686_1_gram70_left 0 0 1 7 (-180405787128448) false = box27686_1_gram71_left := by decide +kernel

private def box27686_1_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram70_left 0 0 1 7 (-180405787128448) true).map Grid.toRows)
private def box27686_1_gram71_right : Option (Grid 12) := box27686_1_gram71_rightRows.map Grid.ofRows
private theorem box27686_1_gram71_right_eq : splitChild? row27686Orientation.signs box27686_1_gram70_left 0 0 1 7 (-180405787128448) true = box27686_1_gram71_right := by decide +kernel

private def box27686_1_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram71_left.bind (run row27686Orientation.signs 32 0x73a8a3548793547143717541734198217521a47091709740713092733271a0517341a041704140315021437097409230321021a79073a471a2718271734170412170))).map Grid.toRows)
private def box27686_1_gram72_run0 : Option (Grid 12) := box27686_1_gram72_run0Rows.map Grid.ofRows
private theorem box27686_1_gram72_run0_eq : (box27686_1_gram71_left.bind (run row27686Orientation.signs 32 0x73a8a3548793547143717541734198217521a47091709740713092733271a0517341a041704140315021437097409230321021a79073a471a2718271734170412170)) = box27686_1_gram72_run0 := by decide +kernel

private def box27686_1_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram72_run0.bind (run row27686Orientation.signs 1 0x73a8))).map Grid.toRows)
private def box27686_1_gram72_run32 : Option (Grid 12) := box27686_1_gram72_run32Rows.map Grid.ofRows
private theorem box27686_1_gram72_run32_eq : (box27686_1_gram72_run0.bind (run row27686Orientation.signs 1 0x73a8)) = box27686_1_gram72_run32 := by decide +kernel

private theorem box27686_1_gram72_run : box27686_1_gram71_left.bind (run row27686Orientation.signs 33 0x73a8a3548793547143717541734198217521a47091709740713092733271a0517341a041704140315021437097409230321021a79073a471a2718271734170412170) = box27686_1_gram72_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x73a8a3548793547143717541734198217521a47091709740713092733271a0517341a041704140315021437097409230321021a79073a471a2718271734170412170 box27686_1_gram72_run0_eq (box27686_1_gram72_run32_eq)

def box27686_1_gram72 : Tree 12 := .close 33 0x73a8a3548793547143717541734198217521a47091709740713092733271a0517341a041704140315021437097409230321021a79073a471a2718271734170412170
private theorem box27686_1_gram72_checked : box27686_1_gram72.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram71_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram72_run (by decide +kernel)

private def box27686_1_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram71_right.bind (run row27686Orientation.signs 17 0x73a887939831914073a8879391739073983197409173734170414031974043717031))).map Grid.toRows)
private def box27686_1_gram73_run0 : Option (Grid 12) := box27686_1_gram73_run0Rows.map Grid.ofRows
private theorem box27686_1_gram73_run0_eq : (box27686_1_gram71_right.bind (run row27686Orientation.signs 17 0x73a887939831914073a8879391739073983197409173734170414031974043717031)) = box27686_1_gram73_run0 := by decide +kernel

private theorem box27686_1_gram73_run : box27686_1_gram71_right.bind (run row27686Orientation.signs 17 0x73a887939831914073a8879391739073983197409173734170414031974043717031) = box27686_1_gram73_run0 :=
  box27686_1_gram73_run0_eq

def box27686_1_gram73 : Tree 12 := .close 17 0x73a887939831914073a8879391739073983197409173734170414031974043717031
private theorem box27686_1_gram73_checked : box27686_1_gram73.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram71_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram73_run (by decide +kernel)

def box27686_1_gram71 : Tree 12 := .split 0 0x0 1 7 (-180405787128448) box27686_1_gram72 box27686_1_gram73
private theorem box27686_1_gram71_checked : box27686_1_gram71.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram70_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram71_run box27686_1_gram71_left_eq box27686_1_gram71_right_eq box27686_1_gram72_checked box27686_1_gram73_checked

private def box27686_1_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram70_right.bind (run row27686Orientation.signs 32 0x9873985385b995b873a885a787a375a387939873957385739870974073a887a375a380a38793807370314031974073a84375a07475a387937031974073a88793703140319870974080a354714371734170314375a07487a375a3a451a3517341a041))).map Grid.toRows)
private def box27686_1_gram74_run0 : Option (Grid 12) := box27686_1_gram74_run0Rows.map Grid.ofRows
private theorem box27686_1_gram74_run0_eq : (box27686_1_gram70_right.bind (run row27686Orientation.signs 32 0x9873985385b995b873a885a787a375a387939873957385739870974073a887a375a380a38793807370314031974073a84375a07475a387937031974073a88793703140319870974080a354714371734170314375a07487a375a3a451a3517341a041)) = box27686_1_gram74_run0 := by decide +kernel

private def box27686_1_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram74_run0.bind (run row27686Orientation.signs 17 0x9873985385b995b873a885a787a375a387939873957385739870974073a887a375a3))).map Grid.toRows)
private def box27686_1_gram74_run32 : Option (Grid 12) := box27686_1_gram74_run32Rows.map Grid.ofRows
private theorem box27686_1_gram74_run32_eq : (box27686_1_gram74_run0.bind (run row27686Orientation.signs 17 0x9873985385b995b873a885a787a375a387939873957385739870974073a887a375a3)) = box27686_1_gram74_run32 := by decide +kernel

private theorem box27686_1_gram74_run : box27686_1_gram70_right.bind (run row27686Orientation.signs 49 0x9873985385b995b873a885a787a375a387939873957385739870974073a887a375a380a38793807370314031974073a84375a07475a387937031974073a88793703140319870974080a354714371734170314375a07487a375a3a451a3517341a041) = box27686_1_gram74_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x9873985385b995b873a885a787a375a387939873957385739870974073a887a375a380a38793807370314031974073a84375a07475a387937031974073a88793703140319870974080a354714371734170314375a07487a375a3a451a3517341a041 box27686_1_gram74_run0_eq (box27686_1_gram74_run32_eq)

def box27686_1_gram74 : Tree 12 := .close 49 0x9873985385b995b873a885a787a375a387939873957385739870974073a887a375a380a38793807370314031974073a84375a07475a387937031974073a88793703140319870974080a354714371734170314375a07487a375a3a451a3517341a041
private theorem box27686_1_gram74_checked : box27686_1_gram74.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram70_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram74_run (by decide +kernel)

def box27686_1_gram70 : Tree 12 := .split 23 0x439191737341974043917031917373419740439170319173734143919173917497409574a4715471974175417031 1 10 (156654255211450) box27686_1_gram71 box27686_1_gram74
private theorem box27686_1_gram70_checked : box27686_1_gram70.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram69_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram70_run box27686_1_gram70_left_eq box27686_1_gram70_right_eq box27686_1_gram71_checked box27686_1_gram74_checked

private theorem box27686_1_gram75_run : box27686_1_gram69_right.bind (run row27686Orientation.signs 0 0x0) = box27686_1_gram69_right :=
  run_from_zero row27686Orientation.signs 0 box27686_1_gram69_right

private def box27686_1_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram69_right 0 0 1 10 (156654255211450) false).map Grid.toRows)
private def box27686_1_gram75_left : Option (Grid 12) := box27686_1_gram75_leftRows.map Grid.ofRows
private theorem box27686_1_gram75_left_eq : splitChild? row27686Orientation.signs box27686_1_gram69_right 0 0 1 10 (156654255211450) false = box27686_1_gram75_left := by decide +kernel

private def box27686_1_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_1_gram69_right 0 0 1 10 (156654255211450) true).map Grid.toRows)
private def box27686_1_gram75_right : Option (Grid 12) := box27686_1_gram75_rightRows.map Grid.ofRows
private theorem box27686_1_gram75_right_eq : splitChild? row27686Orientation.signs box27686_1_gram69_right 0 0 1 10 (156654255211450) true = box27686_1_gram75_right := by decide +kernel

private def box27686_1_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram75_left.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471))).map Grid.toRows)
private def box27686_1_gram76_run0 : Option (Grid 12) := box27686_1_gram76_run0Rows.map Grid.ofRows
private theorem box27686_1_gram76_run0_eq : (box27686_1_gram75_left.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471)) = box27686_1_gram76_run0 := by decide +kernel

private theorem box27686_1_gram76_run : box27686_1_gram75_left.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a471) = box27686_1_gram76_run0 :=
  box27686_1_gram76_run0_eq

def box27686_1_gram76 : Tree 12 := .close 8 0x4173714343717341437575a154a1a471
private theorem box27686_1_gram76_checked : box27686_1_gram76.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram75_left = true :=
  Tree.checkToFrom_close_eq box27686_1_gram76_run (by decide +kernel)

private def box27686_1_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_1_gram75_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a451))).map Grid.toRows)
private def box27686_1_gram77_run0 : Option (Grid 12) := box27686_1_gram77_run0Rows.map Grid.ofRows
private theorem box27686_1_gram77_run0_eq : (box27686_1_gram75_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a451)) = box27686_1_gram77_run0 := by decide +kernel

private theorem box27686_1_gram77_run : box27686_1_gram75_right.bind (run row27686Orientation.signs 8 0x4173714343717341437575a154a1a451) = box27686_1_gram77_run0 :=
  box27686_1_gram77_run0_eq

def box27686_1_gram77 : Tree 12 := .close 8 0x4173714343717341437575a154a1a451
private theorem box27686_1_gram77_checked : box27686_1_gram77.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram75_right = true :=
  Tree.checkToFrom_close_eq box27686_1_gram77_run (by decide +kernel)

def box27686_1_gram75 : Tree 12 := .split 0 0x0 1 10 (156654255211450) box27686_1_gram76 box27686_1_gram77
private theorem box27686_1_gram75_checked : box27686_1_gram75.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram69_right = true :=
  Tree.checkToFrom_split_eq box27686_1_gram75_run box27686_1_gram75_left_eq box27686_1_gram75_right_eq box27686_1_gram76_checked box27686_1_gram77_checked

def box27686_1_gram69 : Tree 12 := .split 0 0x0 1 7 (-156654255211450) box27686_1_gram70 box27686_1_gram75
theorem box27686_1_gram69_checked : box27686_1_gram69.checkToFrom row27686Orientation.signs (fun _ => false) box27686_1_gram68_left = true :=
  Tree.checkToFrom_split_eq box27686_1_gram69_run box27686_1_gram69_left_eq box27686_1_gram69_right_eq box27686_1_gram70_checked box27686_1_gram75_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
