module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part72.Row19921Box09.Bounds

/-! # Gram checks for row 19921 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box19921_9_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram0_right.bind (run row19921Orientation.signs 10 0x5021213032102153213032102153213032102153))).map Grid.toRows)
private def box19921_9_gram16_run0 : Option (Grid 12) := box19921_9_gram16_run0Rows.map Grid.ofRows
private theorem box19921_9_gram16_run0_eq : (box19921_9_gram0_right.bind (run row19921Orientation.signs 10 0x5021213032102153213032102153213032102153)) = box19921_9_gram16_run0 := by decide +kernel

private theorem box19921_9_gram16_run : box19921_9_gram0_right.bind (run row19921Orientation.signs 10 0x5021213032102153213032102153213032102153) = box19921_9_gram16_run0 :=
  box19921_9_gram16_run0_eq

private def box19921_9_gram16_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram16_run0 0 0 1 11 (160177024398403) false).map Grid.toRows)
private def box19921_9_gram16_left : Option (Grid 12) := box19921_9_gram16_leftRows.map Grid.ofRows
private theorem box19921_9_gram16_left_eq : splitChild? row19921Orientation.signs box19921_9_gram16_run0 0 0 1 11 (160177024398403) false = box19921_9_gram16_left := by decide +kernel

private def box19921_9_gram16_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram16_run0 0 0 1 11 (160177024398403) true).map Grid.toRows)
private def box19921_9_gram16_right : Option (Grid 12) := box19921_9_gram16_rightRows.map Grid.ofRows
private theorem box19921_9_gram16_right_eq : splitChild? row19921Orientation.signs box19921_9_gram16_run0 0 0 1 11 (160177024398403) true = box19921_9_gram16_right := by decide +kernel

private theorem box19921_9_gram17_run : box19921_9_gram16_left.bind (run row19921Orientation.signs 0 0x0) = box19921_9_gram16_left :=
  run_from_zero row19921Orientation.signs 0 box19921_9_gram16_left

private def box19921_9_gram17_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram16_left 0 0 3 11 (-84542385757396) false).map Grid.toRows)
private def box19921_9_gram17_left : Option (Grid 12) := box19921_9_gram17_leftRows.map Grid.ofRows
private theorem box19921_9_gram17_left_eq : splitChild? row19921Orientation.signs box19921_9_gram16_left 0 0 3 11 (-84542385757396) false = box19921_9_gram17_left := by decide +kernel

private def box19921_9_gram17_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram16_left 0 0 3 11 (-84542385757396) true).map Grid.toRows)
private def box19921_9_gram17_right : Option (Grid 12) := box19921_9_gram17_rightRows.map Grid.ofRows
private theorem box19921_9_gram17_right_eq : splitChild? row19921Orientation.signs box19921_9_gram16_left 0 0 3 11 (-84542385757396) true = box19921_9_gram17_right := by decide +kernel

private def box19921_9_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram17_left.bind (run row19921Orientation.signs 7 0x6152b3a765b27081a3b787b381b3))).map Grid.toRows)
private def box19921_9_gram18_run0 : Option (Grid 12) := box19921_9_gram18_run0Rows.map Grid.ofRows
private theorem box19921_9_gram18_run0_eq : (box19921_9_gram17_left.bind (run row19921Orientation.signs 7 0x6152b3a765b27081a3b787b381b3)) = box19921_9_gram18_run0 := by decide +kernel

private theorem box19921_9_gram18_run : box19921_9_gram17_left.bind (run row19921Orientation.signs 7 0x6152b3a765b27081a3b787b381b3) = box19921_9_gram18_run0 :=
  box19921_9_gram18_run0_eq

private def box19921_9_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram18_run0 0 0 1 11 (137367088142321) false).map Grid.toRows)
private def box19921_9_gram18_left : Option (Grid 12) := box19921_9_gram18_leftRows.map Grid.ofRows
private theorem box19921_9_gram18_left_eq : splitChild? row19921Orientation.signs box19921_9_gram18_run0 0 0 1 11 (137367088142321) false = box19921_9_gram18_left := by decide +kernel

private def box19921_9_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram18_run0 0 0 1 11 (137367088142321) true).map Grid.toRows)
private def box19921_9_gram18_right : Option (Grid 12) := box19921_9_gram18_rightRows.map Grid.ofRows
private theorem box19921_9_gram18_right_eq : splitChild? row19921Orientation.signs box19921_9_gram18_run0 0 0 1 11 (137367088142321) true = box19921_9_gram18_right := by decide +kernel

private theorem box19921_9_gram19_run : box19921_9_gram18_left.bind (run row19921Orientation.signs 0 0x0) = box19921_9_gram18_left :=
  run_from_zero row19921Orientation.signs 0 box19921_9_gram18_left

private def box19921_9_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram18_left 0 0 1 11 (125962120014280) false).map Grid.toRows)
private def box19921_9_gram19_left : Option (Grid 12) := box19921_9_gram19_leftRows.map Grid.ofRows
private theorem box19921_9_gram19_left_eq : splitChild? row19921Orientation.signs box19921_9_gram18_left 0 0 1 11 (125962120014280) false = box19921_9_gram19_left := by decide +kernel

private def box19921_9_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram18_left 0 0 1 11 (125962120014280) true).map Grid.toRows)
private def box19921_9_gram19_right : Option (Grid 12) := box19921_9_gram19_rightRows.map Grid.ofRows
private theorem box19921_9_gram19_right_eq : splitChild? row19921Orientation.signs box19921_9_gram18_left 0 0 1 11 (125962120014280) true = box19921_9_gram19_right := by decide +kernel

private def box19921_9_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram19_left.bind (run row19921Orientation.signs 7 0x64b0b48070b3605250b1b051b031))).map Grid.toRows)
private def box19921_9_gram20_run0 : Option (Grid 12) := box19921_9_gram20_run0Rows.map Grid.ofRows
private theorem box19921_9_gram20_run0_eq : (box19921_9_gram19_left.bind (run row19921Orientation.signs 7 0x64b0b48070b3605250b1b051b031)) = box19921_9_gram20_run0 := by decide +kernel

private theorem box19921_9_gram20_run : box19921_9_gram19_left.bind (run row19921Orientation.signs 7 0x64b0b48070b3605250b1b051b031) = box19921_9_gram20_run0 :=
  box19921_9_gram20_run0_eq

private def box19921_9_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram20_run0 0 0 3 11 (-93999993730629) false).map Grid.toRows)
private def box19921_9_gram20_left : Option (Grid 12) := box19921_9_gram20_leftRows.map Grid.ofRows
private theorem box19921_9_gram20_left_eq : splitChild? row19921Orientation.signs box19921_9_gram20_run0 0 0 3 11 (-93999993730629) false = box19921_9_gram20_left := by decide +kernel

private def box19921_9_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram20_run0 0 0 3 11 (-93999993730629) true).map Grid.toRows)
private def box19921_9_gram20_right : Option (Grid 12) := box19921_9_gram20_rightRows.map Grid.ofRows
private theorem box19921_9_gram20_right_eq : splitChild? row19921Orientation.signs box19921_9_gram20_run0 0 0 3 11 (-93999993730629) true = box19921_9_gram20_right := by decide +kernel

private def box19921_9_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram20_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_9_gram21_run0 : Option (Grid 12) := box19921_9_gram21_run0Rows.map Grid.ofRows
private theorem box19921_9_gram21_run0_eq : (box19921_9_gram20_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_9_gram21_run0 := by decide +kernel

private theorem box19921_9_gram21_run : box19921_9_gram20_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_9_gram21_run0 :=
  box19921_9_gram21_run0_eq

def box19921_9_gram21 : Tree 12 := .close 1 0xb031
private theorem box19921_9_gram21_checked : box19921_9_gram21.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram20_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram21_run (by decide +kernel)

private def box19921_9_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram20_right.bind (run row19921Orientation.signs 32 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263b253a253605265b164b163b16081b96186b072402130321086b921b642a661a472b3b253a25361b2605265b164b1b9612130321021b661a4b25361b264b0b480618021306120321021b5a5b3a1b38073b25360b250b16081847142312130321086b9b9a8a8b7a3b7a1b521b543a561a487b3a5b3a1b381b370b3b073b25353b1))).map Grid.toRows)
private def box19921_9_gram22_run0 : Option (Grid 12) := box19921_9_gram22_run0Rows.map Grid.ofRows
private theorem box19921_9_gram22_run0_eq : (box19921_9_gram20_right.bind (run row19921Orientation.signs 32 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263b253a253605265b164b163b16081b96186b072402130321086b921b642a661a472b3b253a25361b2605265b164b1b9612130321021b661a4b25361b264b0b480618021306120321021b5a5b3a1b38073b25360b250b16081847142312130321086b9b9a8a8b7a3b7a1b521b543a561a487b3a5b3a1b381b370b3b073b25353b1)) = box19921_9_gram22_run0 := by decide +kernel

private def box19921_9_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram22_run0.bind (run row19921Orientation.signs 32 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263b253a253605265b164b163b16081b96186b072402130321086b921b642a661a472b3b253a25361b2605265b164b1b9612130321021b661a4b25361b264b0b480))).map Grid.toRows)
private def box19921_9_gram22_run32 : Option (Grid 12) := box19921_9_gram22_run32Rows.map Grid.ofRows
private theorem box19921_9_gram22_run32_eq : (box19921_9_gram22_run0.bind (run row19921Orientation.signs 32 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263b253a253605265b164b163b16081b96186b072402130321086b921b642a661a472b3b253a25361b2605265b164b1b9612130321021b661a4b25361b264b0b480)) = box19921_9_gram22_run32 := by decide +kernel

private def box19921_9_gram22_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram22_run32.bind (run row19921Orientation.signs 32 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263))).map Grid.toRows)
private def box19921_9_gram22_run64 : Option (Grid 12) := box19921_9_gram22_run64Rows.map Grid.ofRows
private theorem box19921_9_gram22_run64_eq : (box19921_9_gram22_run32.bind (run row19921Orientation.signs 32 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263)) = box19921_9_gram22_run64 := by decide +kernel

private def box19921_9_gram22_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram22_run64.bind (run row19921Orientation.signs 16 0x7432427172417421432172402130321042a6217472b3a263b253a25371424231))).map Grid.toRows)
private def box19921_9_gram22_run96 : Option (Grid 12) := box19921_9_gram22_run96Rows.map Grid.ofRows
private theorem box19921_9_gram22_run96_eq : (box19921_9_gram22_run64.bind (run row19921Orientation.signs 16 0x7432427172417421432172402130321042a6217472b3a263b253a25371424231)) = box19921_9_gram22_run96 := by decide +kernel

private theorem box19921_9_gram22_run : box19921_9_gram20_right.bind (run row19921Orientation.signs 112 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263b253a253605265b164b163b16081b96186b072402130321086b921b642a661a472b3b253a25361b2605265b164b1b9612130321021b661a4b25361b264b0b480618021306120321021b5a5b3a1b38073b25360b250b16081847142312130321086b9b9a8a8b7a3b7a1b521b543a561a487b3a5b3a1b381b370b3b073b25353b1) = box19921_9_gram22_run96 :=
  run_from_eq row19921Orientation.signs 32 80 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263b253a253605265b164b163b16081b96186b072402130321086b921b642a661a472b3b253a25361b2605265b164b1b9612130321021b661a4b25361b264b0b480618021306120321021b5a5b3a1b38073b25360b250b16081847142312130321086b9b9a8a8b7a3b7a1b521b543a561a487b3a5b3a1b381b370b3b073b25353b1 box19921_9_gram22_run0_eq (run_from_eq row19921Orientation.signs 32 48 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263b253a253605265b164b163b16081b96186b072402130321086b921b642a661a472b3b253a25361b2605265b164b1b9612130321021b661a4b25361b264b0b480 box19921_9_gram22_run32_eq (run_from_eq row19921Orientation.signs 32 16 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263 box19921_9_gram22_run64_eq (box19921_9_gram22_run96_eq)))

def box19921_9_gram22 : Tree 12 := .close 112 0x7432427172417421432172402130321042a6217472b3a263b253a2537142423172402130321042a643a5217472b3a263b253a253724021306320321042a6217472b3a263b253a253608186b0724021306320321086b942a661a4217472b3a263b253a253605265b164b163b16081b96186b072402130321086b921b642a661a472b3b253a25361b2605265b164b1b9612130321021b661a4b25361b264b0b480618021306120321021b5a5b3a1b38073b25360b250b16081847142312130321086b9b9a8a8b7a3b7a1b521b543a561a487b3a5b3a1b381b370b3b073b25353b1
private theorem box19921_9_gram22_checked : box19921_9_gram22.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram20_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram22_run (by decide +kernel)

def box19921_9_gram20 : Tree 12 := .split 7 0x64b0b48070b3605250b1b051b031 3 11 (-93999993730629) box19921_9_gram21 box19921_9_gram22
private theorem box19921_9_gram20_checked : box19921_9_gram20.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram19_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram20_run box19921_9_gram20_left_eq box19921_9_gram20_right_eq box19921_9_gram21_checked box19921_9_gram22_checked

private def box19921_9_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram19_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_9_gram23_run0 : Option (Grid 12) := box19921_9_gram23_run0Rows.map Grid.ofRows
private theorem box19921_9_gram23_run0_eq : (box19921_9_gram19_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_9_gram23_run0 := by decide +kernel

private theorem box19921_9_gram23_run : box19921_9_gram19_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_9_gram23_run0 :=
  box19921_9_gram23_run0_eq

def box19921_9_gram23 : Tree 12 := .close 1 0xb031
private theorem box19921_9_gram23_checked : box19921_9_gram23.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram19_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram23_run (by decide +kernel)

def box19921_9_gram19 : Tree 12 := .split 0 0x0 1 11 (125962120014280) box19921_9_gram20 box19921_9_gram23
private theorem box19921_9_gram19_checked : box19921_9_gram19.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram18_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram19_run box19921_9_gram19_left_eq box19921_9_gram19_right_eq box19921_9_gram20_checked box19921_9_gram23_checked

private def box19921_9_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram18_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_9_gram24_run0 : Option (Grid 12) := box19921_9_gram24_run0Rows.map Grid.ofRows
private theorem box19921_9_gram24_run0_eq : (box19921_9_gram18_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_9_gram24_run0 := by decide +kernel

private theorem box19921_9_gram24_run : box19921_9_gram18_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_9_gram24_run0 :=
  box19921_9_gram24_run0_eq

def box19921_9_gram24 : Tree 12 := .close 1 0xb031
private theorem box19921_9_gram24_checked : box19921_9_gram24.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram18_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram24_run (by decide +kernel)

def box19921_9_gram18 : Tree 12 := .split 7 0x6152b3a765b27081a3b787b381b3 1 11 (137367088142321) box19921_9_gram19 box19921_9_gram24
private theorem box19921_9_gram18_checked : box19921_9_gram18.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram17_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram18_run box19921_9_gram18_left_eq box19921_9_gram18_right_eq box19921_9_gram19_checked box19921_9_gram24_checked

private def box19921_9_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram17_right.bind (run row19921Orientation.signs 11 0x603285a365b263b286b963b8b3a8a8b387b3a5b3b253))).map Grid.toRows)
private def box19921_9_gram25_run0 : Option (Grid 12) := box19921_9_gram25_run0Rows.map Grid.ofRows
private theorem box19921_9_gram25_run0_eq : (box19921_9_gram17_right.bind (run row19921Orientation.signs 11 0x603285a365b263b286b963b8b3a8a8b387b3a5b3b253)) = box19921_9_gram25_run0 := by decide +kernel

private theorem box19921_9_gram25_run : box19921_9_gram17_right.bind (run row19921Orientation.signs 11 0x603285a365b263b286b963b8b3a8a8b387b3a5b3b253) = box19921_9_gram25_run0 :=
  box19921_9_gram25_run0_eq

private def box19921_9_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram25_run0 0 0 1 11 (137367088142321) false).map Grid.toRows)
private def box19921_9_gram25_left : Option (Grid 12) := box19921_9_gram25_leftRows.map Grid.ofRows
private theorem box19921_9_gram25_left_eq : splitChild? row19921Orientation.signs box19921_9_gram25_run0 0 0 1 11 (137367088142321) false = box19921_9_gram25_left := by decide +kernel

private def box19921_9_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram25_run0 0 0 1 11 (137367088142321) true).map Grid.toRows)
private def box19921_9_gram25_right : Option (Grid 12) := box19921_9_gram25_rightRows.map Grid.ofRows
private theorem box19921_9_gram25_right_eq : splitChild? row19921Orientation.signs box19921_9_gram25_run0 0 0 1 11 (137367088142321) true = box19921_9_gram25_right := by decide +kernel

private def box19921_9_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram25_left.bind (run row19921Orientation.signs 2 0x70b8b051))).map Grid.toRows)
private def box19921_9_gram26_run0 : Option (Grid 12) := box19921_9_gram26_run0Rows.map Grid.ofRows
private theorem box19921_9_gram26_run0_eq : (box19921_9_gram25_left.bind (run row19921Orientation.signs 2 0x70b8b051)) = box19921_9_gram26_run0 := by decide +kernel

private theorem box19921_9_gram26_run : box19921_9_gram25_left.bind (run row19921Orientation.signs 2 0x70b8b051) = box19921_9_gram26_run0 :=
  box19921_9_gram26_run0_eq

private def box19921_9_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram26_run0 0 0 3 11 (-70112712640236) false).map Grid.toRows)
private def box19921_9_gram26_left : Option (Grid 12) := box19921_9_gram26_leftRows.map Grid.ofRows
private theorem box19921_9_gram26_left_eq : splitChild? row19921Orientation.signs box19921_9_gram26_run0 0 0 3 11 (-70112712640236) false = box19921_9_gram26_left := by decide +kernel

private def box19921_9_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram26_run0 0 0 3 11 (-70112712640236) true).map Grid.toRows)
private def box19921_9_gram26_right : Option (Grid 12) := box19921_9_gram26_rightRows.map Grid.ofRows
private theorem box19921_9_gram26_right_eq : splitChild? row19921Orientation.signs box19921_9_gram26_run0 0 0 3 11 (-70112712640236) true = box19921_9_gram26_right := by decide +kernel

private def box19921_9_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram26_left.bind (run row19921Orientation.signs 4 0xa3b7a1b543a5a5b3))).map Grid.toRows)
private def box19921_9_gram27_run0 : Option (Grid 12) := box19921_9_gram27_run0Rows.map Grid.ofRows
private theorem box19921_9_gram27_run0_eq : (box19921_9_gram26_left.bind (run row19921Orientation.signs 4 0xa3b7a1b543a5a5b3)) = box19921_9_gram27_run0 := by decide +kernel

private theorem box19921_9_gram27_run : box19921_9_gram26_left.bind (run row19921Orientation.signs 4 0xa3b7a1b543a5a5b3) = box19921_9_gram27_run0 :=
  box19921_9_gram27_run0_eq

private def box19921_9_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram27_run0 0 0 1 11 (125962120014280) false).map Grid.toRows)
private def box19921_9_gram27_left : Option (Grid 12) := box19921_9_gram27_leftRows.map Grid.ofRows
private theorem box19921_9_gram27_left_eq : splitChild? row19921Orientation.signs box19921_9_gram27_run0 0 0 1 11 (125962120014280) false = box19921_9_gram27_left := by decide +kernel

private def box19921_9_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram27_run0 0 0 1 11 (125962120014280) true).map Grid.toRows)
private def box19921_9_gram27_right : Option (Grid 12) := box19921_9_gram27_rightRows.map Grid.ofRows
private theorem box19921_9_gram27_right_eq : splitChild? row19921Orientation.signs box19921_9_gram27_run0 0 0 1 11 (125962120014280) true = box19921_9_gram27_right := by decide +kernel

private def box19921_9_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram27_left.bind (run row19921Orientation.signs 13 0x2130321021b561a461b2b253615264b021303210a1b7a1b521b5))).map Grid.toRows)
private def box19921_9_gram28_run0 : Option (Grid 12) := box19921_9_gram28_run0Rows.map Grid.ofRows
private theorem box19921_9_gram28_run0_eq : (box19921_9_gram27_left.bind (run row19921Orientation.signs 13 0x2130321021b561a461b2b253615264b021303210a1b7a1b521b5)) = box19921_9_gram28_run0 := by decide +kernel

private theorem box19921_9_gram28_run : box19921_9_gram27_left.bind (run row19921Orientation.signs 13 0x2130321021b561a461b2b253615264b021303210a1b7a1b521b5) = box19921_9_gram28_run0 :=
  box19921_9_gram28_run0_eq

private def box19921_9_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram28_run0 0 0 3 11 (-77327549198816) false).map Grid.toRows)
private def box19921_9_gram28_left : Option (Grid 12) := box19921_9_gram28_leftRows.map Grid.ofRows
private theorem box19921_9_gram28_left_eq : splitChild? row19921Orientation.signs box19921_9_gram28_run0 0 0 3 11 (-77327549198816) false = box19921_9_gram28_left := by decide +kernel

private def box19921_9_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram28_run0 0 0 3 11 (-77327549198816) true).map Grid.toRows)
private def box19921_9_gram28_right : Option (Grid 12) := box19921_9_gram28_rightRows.map Grid.ofRows
private theorem box19921_9_gram28_right_eq : splitChild? row19921Orientation.signs box19921_9_gram28_run0 0 0 3 11 (-77327549198816) true = box19921_9_gram28_right := by decide +kernel

private def box19921_9_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram28_left.bind (run row19921Orientation.signs 32 0x43212130321043ba42a621a6a1b4a2b3a25361b264b1b261b621b421b4802130b420321021b642a661a4a2b3a1b38073b253a25361b264b1b26121303210a3b721b6a1b561a487b3a5b3a1b370b3b073b25361b264b1))).map Grid.toRows)
private def box19921_9_gram29_run0 : Option (Grid 12) := box19921_9_gram29_run0Rows.map Grid.ofRows
private theorem box19921_9_gram29_run0_eq : (box19921_9_gram28_left.bind (run row19921Orientation.signs 32 0x43212130321043ba42a621a6a1b4a2b3a25361b264b1b261b621b421b4802130b420321021b642a661a4a2b3a1b38073b253a25361b264b1b26121303210a3b721b6a1b561a487b3a5b3a1b370b3b073b25361b264b1)) = box19921_9_gram29_run0 := by decide +kernel

private def box19921_9_gram29_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram29_run0.bind (run row19921Orientation.signs 11 0x43212130321043ba42a621a6a1b4a2b3a25361b264b1))).map Grid.toRows)
private def box19921_9_gram29_run32 : Option (Grid 12) := box19921_9_gram29_run32Rows.map Grid.ofRows
private theorem box19921_9_gram29_run32_eq : (box19921_9_gram29_run0.bind (run row19921Orientation.signs 11 0x43212130321043ba42a621a6a1b4a2b3a25361b264b1)) = box19921_9_gram29_run32 := by decide +kernel

private theorem box19921_9_gram29_run : box19921_9_gram28_left.bind (run row19921Orientation.signs 43 0x43212130321043ba42a621a6a1b4a2b3a25361b264b1b261b621b421b4802130b420321021b642a661a4a2b3a1b38073b253a25361b264b1b26121303210a3b721b6a1b561a487b3a5b3a1b370b3b073b25361b264b1) = box19921_9_gram29_run32 :=
  run_from_eq row19921Orientation.signs 32 11 0x43212130321043ba42a621a6a1b4a2b3a25361b264b1b261b621b421b4802130b420321021b642a661a4a2b3a1b38073b253a25361b264b1b26121303210a3b721b6a1b561a487b3a5b3a1b370b3b073b25361b264b1 box19921_9_gram29_run0_eq (box19921_9_gram29_run32_eq)

def box19921_9_gram29 : Tree 12 := .close 43 0x43212130321043ba42a621a6a1b4a2b3a25361b264b1b261b621b421b4802130b420321021b642a661a4a2b3a1b38073b253a25361b264b1b26121303210a3b721b6a1b561a487b3a5b3a1b370b3b073b25361b264b1
private theorem box19921_9_gram29_checked : box19921_9_gram29.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram28_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram29_run (by decide +kernel)

private def box19921_9_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram28_right.bind (run row19921Orientation.signs 28 0x43212130321043bab4a884b742a621a6a2b3b261b4212130b420321021b642a661a4a8b3a2b3a173a25361b264b1a3b7a1b5a5b3b073b253))).map Grid.toRows)
private def box19921_9_gram30_run0 : Option (Grid 12) := box19921_9_gram30_run0Rows.map Grid.ofRows
private theorem box19921_9_gram30_run0_eq : (box19921_9_gram28_right.bind (run row19921Orientation.signs 28 0x43212130321043bab4a884b742a621a6a2b3b261b4212130b420321021b642a661a4a8b3a2b3a173a25361b264b1a3b7a1b5a5b3b073b253)) = box19921_9_gram30_run0 := by decide +kernel

private theorem box19921_9_gram30_run : box19921_9_gram28_right.bind (run row19921Orientation.signs 28 0x43212130321043bab4a884b742a621a6a2b3b261b4212130b420321021b642a661a4a8b3a2b3a173a25361b264b1a3b7a1b5a5b3b073b253) = box19921_9_gram30_run0 :=
  box19921_9_gram30_run0_eq

def box19921_9_gram30 : Tree 12 := .close 28 0x43212130321043bab4a884b742a621a6a2b3b261b4212130b420321021b642a661a4a8b3a2b3a173a25361b264b1a3b7a1b5a5b3b073b253
private theorem box19921_9_gram30_checked : box19921_9_gram30.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram28_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram30_run (by decide +kernel)

def box19921_9_gram28 : Tree 12 := .split 13 0x2130321021b561a461b2b253615264b021303210a1b7a1b521b5 3 11 (-77327549198816) box19921_9_gram29 box19921_9_gram30
private theorem box19921_9_gram28_checked : box19921_9_gram28.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram27_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram28_run box19921_9_gram28_left_eq box19921_9_gram28_right_eq box19921_9_gram29_checked box19921_9_gram30_checked

private def box19921_9_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram27_right.bind (run row19921Orientation.signs 32 0x21b661a4b25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b14271724042a642312130321021b661a4a2b372b3b253a25361b264b12130321021b661a4b25361b264b0b480618081b5a1b361b370b360b2b471b051b031))).map Grid.toRows)
private def box19921_9_gram31_run0 : Option (Grid 12) := box19921_9_gram31_run0Rows.map Grid.ofRows
private theorem box19921_9_gram31_run0_eq : (box19921_9_gram27_right.bind (run row19921Orientation.signs 32 0x21b661a4b25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b14271724042a642312130321021b661a4a2b372b3b253a25361b264b12130321021b661a4b25361b264b0b480618081b5a1b361b370b360b2b471b051b031)) = box19921_9_gram31_run0 := by decide +kernel

private def box19921_9_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram31_run0.bind (run row19921Orientation.signs 28 0x21b661a4b25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b1427172402130321021b642a661a4a2b3b253a25361b2))).map Grid.toRows)
private def box19921_9_gram31_run32 : Option (Grid 12) := box19921_9_gram31_run32Rows.map Grid.ofRows
private theorem box19921_9_gram31_run32_eq : (box19921_9_gram31_run0.bind (run row19921Orientation.signs 28 0x21b661a4b25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b1427172402130321021b642a661a4a2b3b253a25361b2)) = box19921_9_gram31_run32 := by decide +kernel

private theorem box19921_9_gram31_run : box19921_9_gram27_right.bind (run row19921Orientation.signs 60 0x21b661a4b25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b14271724042a642312130321021b661a4a2b372b3b253a25361b264b12130321021b661a4b25361b264b0b480618081b5a1b361b370b360b2b471b051b031) = box19921_9_gram31_run32 :=
  run_from_eq row19921Orientation.signs 32 28 0x21b661a4b25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b14271724042a642312130321021b661a4a2b372b3b253a25361b264b12130321021b661a4b25361b264b0b480618081b5a1b361b370b360b2b471b051b031 box19921_9_gram31_run0_eq (box19921_9_gram31_run32_eq)

private def box19921_9_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram31_run32 0 0 3 11 (-77327549198816) false).map Grid.toRows)
private def box19921_9_gram31_left : Option (Grid 12) := box19921_9_gram31_leftRows.map Grid.ofRows
private theorem box19921_9_gram31_left_eq : splitChild? row19921Orientation.signs box19921_9_gram31_run32 0 0 3 11 (-77327549198816) false = box19921_9_gram31_left := by decide +kernel

private def box19921_9_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram31_run32 0 0 3 11 (-77327549198816) true).map Grid.toRows)
private def box19921_9_gram31_right : Option (Grid 12) := box19921_9_gram31_rightRows.map Grid.ofRows
private theorem box19921_9_gram31_right_eq : splitChild? row19921Orientation.signs box19921_9_gram31_run32 0 0 3 11 (-77327549198816) true = box19921_9_gram31_right := by decide +kernel

private def box19921_9_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram31_left.bind (run row19921Orientation.signs 6 0xb16561a4a1b3653263b153b1))).map Grid.toRows)
private def box19921_9_gram32_run0 : Option (Grid 12) := box19921_9_gram32_run0Rows.map Grid.ofRows
private theorem box19921_9_gram32_run0_eq : (box19921_9_gram31_left.bind (run row19921Orientation.signs 6 0xb16561a4a1b3653263b153b1)) = box19921_9_gram32_run0 := by decide +kernel

private theorem box19921_9_gram32_run : box19921_9_gram31_left.bind (run row19921Orientation.signs 6 0xb16561a4a1b3653263b153b1) = box19921_9_gram32_run0 :=
  box19921_9_gram32_run0_eq

def box19921_9_gram32 : Tree 12 := .close 6 0xb16561a4a1b3653263b153b1
private theorem box19921_9_gram32_checked : box19921_9_gram32.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram31_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram32_run (by decide +kernel)

private def box19921_9_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram31_right.bind (run row19921Orientation.signs 31 0x74327241423143212130321021b642a643a561a4a2b372b3a1b3b253a253b26121303210a3b721b6a1b561a4a5b3a1b3b25361b264b153b1724021303210))).map Grid.toRows)
private def box19921_9_gram33_run0 : Option (Grid 12) := box19921_9_gram33_run0Rows.map Grid.ofRows
private theorem box19921_9_gram33_run0_eq : (box19921_9_gram31_right.bind (run row19921Orientation.signs 31 0x74327241423143212130321021b642a643a561a4a2b372b3a1b3b253a253b26121303210a3b721b6a1b561a4a5b3a1b3b25361b264b153b1724021303210)) = box19921_9_gram33_run0 := by decide +kernel

private theorem box19921_9_gram33_run : box19921_9_gram31_right.bind (run row19921Orientation.signs 31 0x74327241423143212130321021b642a643a561a4a2b372b3a1b3b253a253b26121303210a3b721b6a1b561a4a5b3a1b3b25361b264b153b1724021303210) = box19921_9_gram33_run0 :=
  box19921_9_gram33_run0_eq

def box19921_9_gram33 : Tree 12 := .close 31 0x74327241423143212130321021b642a643a561a4a2b372b3a1b3b253a253b26121303210a3b721b6a1b561a4a5b3a1b3b25361b264b153b1724021303210
private theorem box19921_9_gram33_checked : box19921_9_gram33.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram31_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram33_run (by decide +kernel)

def box19921_9_gram31 : Tree 12 := .split 60 0x21b661a4b25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b1427172402130321021b642a661a4a2b3b253a25361b264b14271724042a642312130321021b661a4a2b372b3b253a25361b264b12130321021b661a4b25361b264b0b480618081b5a1b361b370b360b2b471b051b031 3 11 (-77327549198816) box19921_9_gram32 box19921_9_gram33
private theorem box19921_9_gram31_checked : box19921_9_gram31.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram27_right = true :=
  Tree.checkToFrom_split_eq box19921_9_gram31_run box19921_9_gram31_left_eq box19921_9_gram31_right_eq box19921_9_gram32_checked box19921_9_gram33_checked

def box19921_9_gram27 : Tree 12 := .split 4 0xa3b7a1b543a5a5b3 1 11 (125962120014280) box19921_9_gram28 box19921_9_gram31
private theorem box19921_9_gram27_checked : box19921_9_gram27.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram26_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram27_run box19921_9_gram27_left_eq box19921_9_gram27_right_eq box19921_9_gram28_checked box19921_9_gram31_checked

private def box19921_9_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram26_right.bind (run row19921Orientation.signs 20 0xb162b261b6212130321021b661a4a173b25361b2615264b021303210a3b8a1b521b5a5b3b083b253))).map Grid.toRows)
private def box19921_9_gram34_run0 : Option (Grid 12) := box19921_9_gram34_run0Rows.map Grid.ofRows
private theorem box19921_9_gram34_run0_eq : (box19921_9_gram26_right.bind (run row19921Orientation.signs 20 0xb162b261b6212130321021b661a4a173b25361b2615264b021303210a3b8a1b521b5a5b3b083b253)) = box19921_9_gram34_run0 := by decide +kernel

private theorem box19921_9_gram34_run : box19921_9_gram26_right.bind (run row19921Orientation.signs 20 0xb162b261b6212130321021b661a4a173b25361b2615264b021303210a3b8a1b521b5a5b3b083b253) = box19921_9_gram34_run0 :=
  box19921_9_gram34_run0_eq

def box19921_9_gram34 : Tree 12 := .close 20 0xb162b261b6212130321021b661a4a173b25361b2615264b021303210a3b8a1b521b5a5b3b083b253
private theorem box19921_9_gram34_checked : box19921_9_gram34.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram26_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram34_run (by decide +kernel)

def box19921_9_gram26 : Tree 12 := .split 2 0x70b8b051 3 11 (-70112712640236) box19921_9_gram27 box19921_9_gram34
private theorem box19921_9_gram26_checked : box19921_9_gram26.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram25_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram26_run box19921_9_gram26_left_eq box19921_9_gram26_right_eq box19921_9_gram27_checked box19921_9_gram34_checked

private def box19921_9_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram25_right.bind (run row19921Orientation.signs 18 0x21b661a461b264b021303210b25360b2b0816180a1b8a1b781b561b360b2b471b051b031))).map Grid.toRows)
private def box19921_9_gram35_run0 : Option (Grid 12) := box19921_9_gram35_run0Rows.map Grid.ofRows
private theorem box19921_9_gram35_run0_eq : (box19921_9_gram25_right.bind (run row19921Orientation.signs 18 0x21b661a461b264b021303210b25360b2b0816180a1b8a1b781b561b360b2b471b051b031)) = box19921_9_gram35_run0 := by decide +kernel

private theorem box19921_9_gram35_run : box19921_9_gram25_right.bind (run row19921Orientation.signs 18 0x21b661a461b264b021303210b25360b2b0816180a1b8a1b781b561b360b2b471b051b031) = box19921_9_gram35_run0 :=
  box19921_9_gram35_run0_eq

private def box19921_9_gram35_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram35_run0 0 0 3 11 (-70112712640236) false).map Grid.toRows)
private def box19921_9_gram35_left : Option (Grid 12) := box19921_9_gram35_leftRows.map Grid.ofRows
private theorem box19921_9_gram35_left_eq : splitChild? row19921Orientation.signs box19921_9_gram35_run0 0 0 3 11 (-70112712640236) false = box19921_9_gram35_left := by decide +kernel

private def box19921_9_gram35_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row19921Orientation.signs box19921_9_gram35_run0 0 0 3 11 (-70112712640236) true).map Grid.toRows)
private def box19921_9_gram35_right : Option (Grid 12) := box19921_9_gram35_rightRows.map Grid.ofRows
private theorem box19921_9_gram35_right_eq : splitChild? row19921Orientation.signs box19921_9_gram35_run0 0 0 3 11 (-70112712640236) true = box19921_9_gram35_right := by decide +kernel

private def box19921_9_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram35_left.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_9_gram36_run0 : Option (Grid 12) := box19921_9_gram36_run0Rows.map Grid.ofRows
private theorem box19921_9_gram36_run0_eq : (box19921_9_gram35_left.bind (run row19921Orientation.signs 1 0xb031)) = box19921_9_gram36_run0 := by decide +kernel

private theorem box19921_9_gram36_run : box19921_9_gram35_left.bind (run row19921Orientation.signs 1 0xb031) = box19921_9_gram36_run0 :=
  box19921_9_gram36_run0_eq

def box19921_9_gram36 : Tree 12 := .close 1 0xb031
private theorem box19921_9_gram36_checked : box19921_9_gram36.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram35_left = true :=
  Tree.checkToFrom_close_eq box19921_9_gram36_run (by decide +kernel)

private def box19921_9_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram35_right.bind (run row19921Orientation.signs 32 0x60212160612021b661a4a1b3b6a3b253a15363b260b264b163b153b1b4a16081b0312130321086b9a3b8a1b8b9a8b3a8a8b7a3b7b38721b681b5a17587b3a5b385b3b25361b221303210))).map Grid.toRows)
private def box19921_9_gram37_run0 : Option (Grid 12) := box19921_9_gram37_run0Rows.map Grid.ofRows
private theorem box19921_9_gram37_run0_eq : (box19921_9_gram35_right.bind (run row19921Orientation.signs 32 0x60212160612021b661a4a1b3b6a3b253a15363b260b264b163b153b1b4a16081b0312130321086b9a3b8a1b8b9a8b3a8a8b7a3b7b38721b681b5a17587b3a5b385b3b25361b221303210)) = box19921_9_gram37_run0 := by decide +kernel

private def box19921_9_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram37_run0.bind (run row19921Orientation.signs 5 0x60212160612021b661a4))).map Grid.toRows)
private def box19921_9_gram37_run32 : Option (Grid 12) := box19921_9_gram37_run32Rows.map Grid.ofRows
private theorem box19921_9_gram37_run32_eq : (box19921_9_gram37_run0.bind (run row19921Orientation.signs 5 0x60212160612021b661a4)) = box19921_9_gram37_run32 := by decide +kernel

private theorem box19921_9_gram37_run : box19921_9_gram35_right.bind (run row19921Orientation.signs 37 0x60212160612021b661a4a1b3b6a3b253a15363b260b264b163b153b1b4a16081b0312130321086b9a3b8a1b8b9a8b3a8a8b7a3b7b38721b681b5a17587b3a5b385b3b25361b221303210) = box19921_9_gram37_run32 :=
  run_from_eq row19921Orientation.signs 32 5 0x60212160612021b661a4a1b3b6a3b253a15363b260b264b163b153b1b4a16081b0312130321086b9a3b8a1b8b9a8b3a8a8b7a3b7b38721b681b5a17587b3a5b385b3b25361b221303210 box19921_9_gram37_run0_eq (box19921_9_gram37_run32_eq)

def box19921_9_gram37 : Tree 12 := .close 37 0x60212160612021b661a4a1b3b6a3b253a15363b260b264b163b153b1b4a16081b0312130321086b9a3b8a1b8b9a8b3a8a8b7a3b7b38721b681b5a17587b3a5b385b3b25361b221303210
private theorem box19921_9_gram37_checked : box19921_9_gram37.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram35_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram37_run (by decide +kernel)

def box19921_9_gram35 : Tree 12 := .split 18 0x21b661a461b264b021303210b25360b2b0816180a1b8a1b781b561b360b2b471b051b031 3 11 (-70112712640236) box19921_9_gram36 box19921_9_gram37
private theorem box19921_9_gram35_checked : box19921_9_gram35.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram25_right = true :=
  Tree.checkToFrom_split_eq box19921_9_gram35_run box19921_9_gram35_left_eq box19921_9_gram35_right_eq box19921_9_gram36_checked box19921_9_gram37_checked

def box19921_9_gram25 : Tree 12 := .split 11 0x603285a365b263b286b963b8b3a8a8b387b3a5b3b253 1 11 (137367088142321) box19921_9_gram26 box19921_9_gram35
private theorem box19921_9_gram25_checked : box19921_9_gram25.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram17_right = true :=
  Tree.checkToFrom_split_eq box19921_9_gram25_run box19921_9_gram25_left_eq box19921_9_gram25_right_eq box19921_9_gram26_checked box19921_9_gram35_checked

def box19921_9_gram17 : Tree 12 := .split 0 0x0 3 11 (-84542385757396) box19921_9_gram18 box19921_9_gram25
private theorem box19921_9_gram17_checked : box19921_9_gram17.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram16_left = true :=
  Tree.checkToFrom_split_eq box19921_9_gram17_run box19921_9_gram17_left_eq box19921_9_gram17_right_eq box19921_9_gram18_checked box19921_9_gram25_checked

private def box19921_9_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box19921_9_gram16_right.bind (run row19921Orientation.signs 1 0xb031))).map Grid.toRows)
private def box19921_9_gram38_run0 : Option (Grid 12) := box19921_9_gram38_run0Rows.map Grid.ofRows
private theorem box19921_9_gram38_run0_eq : (box19921_9_gram16_right.bind (run row19921Orientation.signs 1 0xb031)) = box19921_9_gram38_run0 := by decide +kernel

private theorem box19921_9_gram38_run : box19921_9_gram16_right.bind (run row19921Orientation.signs 1 0xb031) = box19921_9_gram38_run0 :=
  box19921_9_gram38_run0_eq

def box19921_9_gram38 : Tree 12 := .close 1 0xb031
private theorem box19921_9_gram38_checked : box19921_9_gram38.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram16_right = true :=
  Tree.checkToFrom_close_eq box19921_9_gram38_run (by decide +kernel)

def box19921_9_gram16 : Tree 12 := .split 10 0x5021213032102153213032102153213032102153 1 11 (160177024398403) box19921_9_gram17 box19921_9_gram38
theorem box19921_9_gram16_checked : box19921_9_gram16.checkToFrom row19921Orientation.signs (fun _ => false) box19921_9_gram0_right = true :=
  Tree.checkToFrom_split_eq box19921_9_gram16_run box19921_9_gram16_left_eq box19921_9_gram16_right_eq box19921_9_gram17_checked box19921_9_gram38_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
