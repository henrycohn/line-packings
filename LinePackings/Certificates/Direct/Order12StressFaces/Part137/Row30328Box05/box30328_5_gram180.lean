module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box05.Bounds

/-! # Gram checks for row 30328 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_5_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram168_right.bind (run row30328Orientation.signs 3 0xa152b2512150))).map Grid.toRows)
private def box30328_5_gram180_run0 : Option (Grid 12) := box30328_5_gram180_run0Rows.map Grid.ofRows
private theorem box30328_5_gram180_run0_eq : (box30328_5_gram168_right.bind (run row30328Orientation.signs 3 0xa152b2512150)) = box30328_5_gram180_run0 := by decide +kernel

private theorem box30328_5_gram180_run : box30328_5_gram168_right.bind (run row30328Orientation.signs 3 0xa152b2512150) = box30328_5_gram180_run0 :=
  box30328_5_gram180_run0_eq

private def box30328_5_gram180_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram180_run0 0 0 0 7 (87017731008459) false).map Grid.toRows)
private def box30328_5_gram180_left : Option (Grid 12) := box30328_5_gram180_leftRows.map Grid.ofRows
private theorem box30328_5_gram180_left_eq : splitChild? row30328Orientation.signs box30328_5_gram180_run0 0 0 0 7 (87017731008459) false = box30328_5_gram180_left := by decide +kernel

private def box30328_5_gram180_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram180_run0 0 0 0 7 (87017731008459) true).map Grid.toRows)
private def box30328_5_gram180_right : Option (Grid 12) := box30328_5_gram180_rightRows.map Grid.ofRows
private theorem box30328_5_gram180_right_eq : splitChild? row30328Orientation.signs box30328_5_gram180_run0 0 0 0 7 (87017731008459) true = box30328_5_gram180_right := by decide +kernel

private theorem box30328_5_gram181_run : box30328_5_gram180_left.bind (run row30328Orientation.signs 0 0x0) = box30328_5_gram180_left :=
  run_from_zero row30328Orientation.signs 0 box30328_5_gram180_left

private def box30328_5_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram180_left 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram181_left : Option (Grid 12) := box30328_5_gram181_leftRows.map Grid.ofRows
private theorem box30328_5_gram181_left_eq : splitChild? row30328Orientation.signs box30328_5_gram180_left 0 0 5 7 (-136654405605973) false = box30328_5_gram181_left := by decide +kernel

private def box30328_5_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram180_left 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram181_right : Option (Grid 12) := box30328_5_gram181_rightRows.map Grid.ofRows
private theorem box30328_5_gram181_right_eq : splitChild? row30328Orientation.signs box30328_5_gram180_left 0 0 5 7 (-136654405605973) true = box30328_5_gram181_right := by decide +kernel

private def box30328_5_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram181_left.bind (run row30328Orientation.signs 1 0xba75))).map Grid.toRows)
private def box30328_5_gram182_run0 : Option (Grid 12) := box30328_5_gram182_run0Rows.map Grid.ofRows
private theorem box30328_5_gram182_run0_eq : (box30328_5_gram181_left.bind (run row30328Orientation.signs 1 0xba75)) = box30328_5_gram182_run0 := by decide +kernel

private theorem box30328_5_gram182_run : box30328_5_gram181_left.bind (run row30328Orientation.signs 1 0xba75) = box30328_5_gram182_run0 :=
  box30328_5_gram182_run0_eq

private def box30328_5_gram182_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram182_run0 0 0 0 5 (193108344874226) false).map Grid.toRows)
private def box30328_5_gram182_left : Option (Grid 12) := box30328_5_gram182_leftRows.map Grid.ofRows
private theorem box30328_5_gram182_left_eq : splitChild? row30328Orientation.signs box30328_5_gram182_run0 0 0 0 5 (193108344874226) false = box30328_5_gram182_left := by decide +kernel

private def box30328_5_gram182_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram182_run0 0 0 0 5 (193108344874226) true).map Grid.toRows)
private def box30328_5_gram182_right : Option (Grid 12) := box30328_5_gram182_rightRows.map Grid.ofRows
private theorem box30328_5_gram182_right_eq : splitChild? row30328Orientation.signs box30328_5_gram182_run0 0 0 0 5 (193108344874226) true = box30328_5_gram182_right := by decide +kernel

private def box30328_5_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram182_left.bind (run row30328Orientation.signs 32 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b071b072a08670b3706370b3105310321063b8a2b5b1a5876586738073875397a2a672a0726072b052b271b071a051a1b071b072a0b370637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b03270721092a672b571a56372a172a072b052b271b07132707120721072b571a5b0a5a1b2b2a12150))).map Grid.toRows)
private def box30328_5_gram183_run0 : Option (Grid 12) := box30328_5_gram183_run0Rows.map Grid.ofRows
private theorem box30328_5_gram183_run0_eq : (box30328_5_gram182_left.bind (run row30328Orientation.signs 32 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b071b072a08670b3706370b3105310321063b8a2b5b1a5876586738073875397a2a672a0726072b052b271b071a051a1b071b072a0b370637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b03270721092a672b571a56372a172a072b052b271b07132707120721072b571a5b0a5a1b2b2a12150)) = box30328_5_gram183_run0 := by decide +kernel

private def box30328_5_gram183_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram183_run0.bind (run row30328Orientation.signs 32 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b071b072a08670b3706370b3105310321063b8a2b5b1a5876586738073875397a2a672a0726072b052b271b071a051a1b071b072a0b370637031706520b3105310))).map Grid.toRows)
private def box30328_5_gram183_run32 : Option (Grid 12) := box30328_5_gram183_run32Rows.map Grid.ofRows
private theorem box30328_5_gram183_run32_eq : (box30328_5_gram183_run0.bind (run row30328Orientation.signs 32 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b071b072a08670b3706370b3105310321063b8a2b5b1a5876586738073875397a2a672a0726072b052b271b071a051a1b071b072a0b370637031706520b3105310)) = box30328_5_gram183_run32 := by decide +kernel

private def box30328_5_gram183_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram183_run32.bind (run row30328Orientation.signs 17 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b0))).map Grid.toRows)
private def box30328_5_gram183_run64 : Option (Grid 12) := box30328_5_gram183_run64Rows.map Grid.ofRows
private theorem box30328_5_gram183_run64_eq : (box30328_5_gram183_run32.bind (run row30328Orientation.signs 17 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b0)) = box30328_5_gram183_run64 := by decide +kernel

private theorem box30328_5_gram183_run : box30328_5_gram182_left.bind (run row30328Orientation.signs 81 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b071b072a08670b3706370b3105310321063b8a2b5b1a5876586738073875397a2a672a0726072b052b271b071a051a1b071b072a0b370637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b03270721092a672b571a56372a172a072b052b271b07132707120721072b571a5b0a5a1b2b2a12150) = box30328_5_gram183_run64 :=
  run_from_eq row30328Orientation.signs 32 49 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b071b072a08670b3706370b3105310321063b8a2b5b1a5876586738073875397a2a672a0726072b052b271b071a051a1b071b072a0b370637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b03270721092a672b571a56372a172a072b052b271b07132707120721072b571a5b0a5a1b2b2a12150 box30328_5_gram183_run0_eq (run_from_eq row30328Orientation.signs 32 17 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b071b072a08670b3706370b3105310321063b8a2b5b1a5876586738073875397a2a672a0726072b052b271b071a051a1b071b072a0b370637031706520b3105310 box30328_5_gram183_run32_eq (box30328_5_gram183_run64_eq))

def box30328_5_gram183 : Tree 12 := .close 81 0x632132a031606130312061a963b83276638586536572a372a1729172a051a6b0a1b071b072a08670b3706370b3105310321063b8a2b5b1a5876586738073875397a2a672a0726072b052b271b071a051a1b071b072a0b370637031706520b3105310a2b5b1a5a1723172a0726072b052b271b071a051a1b071b03270721092a672b571a56372a172a072b052b271b07132707120721072b571a5b0a5a1b2b2a12150
private theorem box30328_5_gram183_checked : box30328_5_gram183.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram182_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram183_run (by decide +kernel)

private def box30328_5_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram182_right.bind (run row30328Orientation.signs 32 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520b310531063b8a8b782b686738073a853317260723270b310531063b8b1a5b0a5876586738273b0527251a051a1b0b2a0637071306520b31072b5a0b58765317260727152b0527251b2a032706520721072b5a0b571a5b0a5637260727152b0527251a051ba21a1b0b2a0327072b5a0b571a5b0a5a152b052b251725071502150))).map Grid.toRows)
private def box30328_5_gram184_run0 : Option (Grid 12) := box30328_5_gram184_run0Rows.map Grid.ofRows
private theorem box30328_5_gram184_run0_eq : (box30328_5_gram182_right.bind (run row30328Orientation.signs 32 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520b310531063b8a8b782b686738073a853317260723270b310531063b8b1a5b0a5876586738273b0527251a051a1b0b2a0637071306520b31072b5a0b58765317260727152b0527251b2a032706520721072b5a0b571a5b0a5637260727152b0527251a051ba21a1b0b2a0327072b5a0b571a5b0a5a152b052b251725071502150)) = box30328_5_gram184_run0 := by decide +kernel

private def box30328_5_gram184_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram184_run0.bind (run row30328Orientation.signs 32 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520b310531063b8a8b782b686738073a853317260723270b310531063b8b1a5b0a5876586738273b0527251a051a1b0b2a0637071306520b31072b5a0b587653172))).map Grid.toRows)
private def box30328_5_gram184_run32 : Option (Grid 12) := box30328_5_gram184_run32Rows.map Grid.ofRows
private theorem box30328_5_gram184_run32_eq : (box30328_5_gram184_run0.bind (run row30328Orientation.signs 32 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520b310531063b8a8b782b686738073a853317260723270b310531063b8b1a5b0a5876586738273b0527251a051a1b0b2a0637071306520b31072b5a0b587653172)) = box30328_5_gram184_run32 := by decide +kernel

private def box30328_5_gram184_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram184_run32.bind (run row30328Orientation.signs 28 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520))).map Grid.toRows)
private def box30328_5_gram184_run64 : Option (Grid 12) := box30328_5_gram184_run64Rows.map Grid.ofRows
private theorem box30328_5_gram184_run64_eq : (box30328_5_gram184_run32.bind (run row30328Orientation.signs 28 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520)) = box30328_5_gram184_run64 := by decide +kernel

private theorem box30328_5_gram184_run : box30328_5_gram182_right.bind (run row30328Orientation.signs 92 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520b310531063b8a8b782b686738073a853317260723270b310531063b8b1a5b0a5876586738273b0527251a051a1b0b2a0637071306520b31072b5a0b58765317260727152b0527251b2a032706520721072b5a0b571a5b0a5637260727152b0527251a051ba21a1b0b2a0327072b5a0b571a5b0a5a152b052b251725071502150) = box30328_5_gram184_run64 :=
  run_from_eq row30328Orientation.signs 32 60 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520b310531063b8a8b782b686738073a853317260723270b310531063b8b1a5b0a5876586738273b0527251a051a1b0b2a0637071306520b31072b5a0b58765317260727152b0527251b2a032706520721072b5a0b571a5b0a5637260727152b0527251a051ba21a1b0b2a0327072b5a0b571a5b0a5a152b052b251725071502150 box30328_5_gram184_run0_eq (run_from_eq row30328Orientation.signs 32 28 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520b310531063b8a8b782b686738073a853317260723270b310531063b8b1a5b0a5876586738273b0527251a051a1b0b2a0637071306520b31072b5a0b587653172 box30328_5_gram184_run32_eq (box30328_5_gram184_run64_eq))

def box30328_5_gram184 : Tree 12 := .close 92 0x70868076768586758765807360738763875360728732653287305310321063b882b6b3a58653825365728052725182a06370317071306520b310531063b8a8b782b686738073a853317260723270b310531063b8b1a5b0a5876586738273b0527251a051a1b0b2a0637071306520b31072b5a0b58765317260727152b0527251b2a032706520721072b5a0b571a5b0a5637260727152b0527251a051ba21a1b0b2a0327072b5a0b571a5b0a5a152b052b251725071502150
private theorem box30328_5_gram184_checked : box30328_5_gram184.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram182_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram184_run (by decide +kernel)

def box30328_5_gram182 : Tree 12 := .split 1 0xba75 0 5 (193108344874226) box30328_5_gram183 box30328_5_gram184
private theorem box30328_5_gram182_checked : box30328_5_gram182.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram181_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram182_run box30328_5_gram182_left_eq box30328_5_gram182_right_eq box30328_5_gram183_checked box30328_5_gram184_checked

private def box30328_5_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram181_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b7b3a772b5ba75))).map Grid.toRows)
private def box30328_5_gram185_run0 : Option (Grid 12) := box30328_5_gram185_run0Rows.map Grid.ofRows
private theorem box30328_5_gram185_run0_eq : (box30328_5_gram181_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b7b3a772b5ba75)) = box30328_5_gram185_run0 := by decide +kernel

private theorem box30328_5_gram185_run : box30328_5_gram181_right.bind (run row30328Orientation.signs 8 0x71303120327072a065b7b3a772b5ba75) = box30328_5_gram185_run0 :=
  box30328_5_gram185_run0_eq

private def box30328_5_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram185_run0 0 0 0 5 (193108344874226) false).map Grid.toRows)
private def box30328_5_gram185_left : Option (Grid 12) := box30328_5_gram185_leftRows.map Grid.ofRows
private theorem box30328_5_gram185_left_eq : splitChild? row30328Orientation.signs box30328_5_gram185_run0 0 0 0 5 (193108344874226) false = box30328_5_gram185_left := by decide +kernel

private def box30328_5_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram185_run0 0 0 0 5 (193108344874226) true).map Grid.toRows)
private def box30328_5_gram185_right : Option (Grid 12) := box30328_5_gram185_rightRows.map Grid.ofRows
private theorem box30328_5_gram185_right_eq : splitChild? row30328Orientation.signs box30328_5_gram185_run0 0 0 0 5 (193108344874226) true = box30328_5_gram185_right := by decide +kernel

private def box30328_5_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram185_left.bind (run row30328Orientation.signs 32 0x8760873060b880b68073865365726072b052b271b071637071205310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b271327065207120721072b571a5a152b0526052b2512150))).map Grid.toRows)
private def box30328_5_gram186_run0 : Option (Grid 12) := box30328_5_gram186_run0Rows.map Grid.ofRows
private theorem box30328_5_gram186_run0_eq : (box30328_5_gram185_left.bind (run row30328Orientation.signs 32 0x8760873060b880b68073865365726072b052b271b071637071205310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b271327065207120721072b571a5a152b0526052b2512150)) = box30328_5_gram186_run0 := by decide +kernel

private def box30328_5_gram186_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram186_run0.bind (run row30328Orientation.signs 8 0x8760873060b880b68073865365726072))).map Grid.toRows)
private def box30328_5_gram186_run32 : Option (Grid 12) := box30328_5_gram186_run32Rows.map Grid.ofRows
private theorem box30328_5_gram186_run32_eq : (box30328_5_gram186_run0.bind (run row30328Orientation.signs 8 0x8760873060b880b68073865365726072)) = box30328_5_gram186_run32 := by decide +kernel

private theorem box30328_5_gram186_run : box30328_5_gram185_left.bind (run row30328Orientation.signs 40 0x8760873060b880b68073865365726072b052b271b071637071205310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b271327065207120721072b571a5a152b0526052b2512150) = box30328_5_gram186_run32 :=
  run_from_eq row30328Orientation.signs 32 8 0x8760873060b880b68073865365726072b052b271b071637071205310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b271327065207120721072b571a5a152b0526052b2512150 box30328_5_gram186_run0_eq (box30328_5_gram186_run32_eq)

def box30328_5_gram186 : Tree 12 := .close 40 0x8760873060b880b68073865365726072b052b271b071637071205310721063b872b5b1a571a586758765b3a26572a3726372a17231726072b271327065207120721072b571a5a152b0526052b2512150
private theorem box30328_5_gram186_checked : box30328_5_gram186.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram185_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram186_run (by decide +kernel)

private def box30328_5_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram185_right.bind (run row30328Orientation.signs 32 0x60838673807380526370827087608730763063b882b680b686738073b31063b88675876531726072b052b271b0716370327065207120b310721072b5b1a571a56372a17231726072b052b27132707120721072b571a5a152b2512150))).map Grid.toRows)
private def box30328_5_gram187_run0 : Option (Grid 12) := box30328_5_gram187_run0Rows.map Grid.ofRows
private theorem box30328_5_gram187_run0_eq : (box30328_5_gram185_right.bind (run row30328Orientation.signs 32 0x60838673807380526370827087608730763063b882b680b686738073b31063b88675876531726072b052b271b0716370327065207120b310721072b5b1a571a56372a17231726072b052b27132707120721072b571a5a152b2512150)) = box30328_5_gram187_run0 := by decide +kernel

private def box30328_5_gram187_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram187_run0.bind (run row30328Orientation.signs 14 0x60838673807380526370827087608730763063b882b680b686738073))).map Grid.toRows)
private def box30328_5_gram187_run32 : Option (Grid 12) := box30328_5_gram187_run32Rows.map Grid.ofRows
private theorem box30328_5_gram187_run32_eq : (box30328_5_gram187_run0.bind (run row30328Orientation.signs 14 0x60838673807380526370827087608730763063b882b680b686738073)) = box30328_5_gram187_run32 := by decide +kernel

private theorem box30328_5_gram187_run : box30328_5_gram185_right.bind (run row30328Orientation.signs 46 0x60838673807380526370827087608730763063b882b680b686738073b31063b88675876531726072b052b271b0716370327065207120b310721072b5b1a571a56372a17231726072b052b27132707120721072b571a5a152b2512150) = box30328_5_gram187_run32 :=
  run_from_eq row30328Orientation.signs 32 14 0x60838673807380526370827087608730763063b882b680b686738073b31063b88675876531726072b052b271b0716370327065207120b310721072b5b1a571a56372a17231726072b052b27132707120721072b571a5a152b2512150 box30328_5_gram187_run0_eq (box30328_5_gram187_run32_eq)

def box30328_5_gram187 : Tree 12 := .close 46 0x60838673807380526370827087608730763063b882b680b686738073b31063b88675876531726072b052b271b0716370327065207120b310721072b5b1a571a56372a17231726072b052b27132707120721072b571a5a152b2512150
private theorem box30328_5_gram187_checked : box30328_5_gram187.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram185_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram187_run (by decide +kernel)

def box30328_5_gram185 : Tree 12 := .split 8 0x71303120327072a065b7b3a772b5ba75 0 5 (193108344874226) box30328_5_gram186 box30328_5_gram187
private theorem box30328_5_gram185_checked : box30328_5_gram185.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram181_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram185_run box30328_5_gram185_left_eq box30328_5_gram185_right_eq box30328_5_gram186_checked box30328_5_gram187_checked

def box30328_5_gram181 : Tree 12 := .split 0 0x0 5 7 (-136654405605973) box30328_5_gram182 box30328_5_gram185
private theorem box30328_5_gram181_checked : box30328_5_gram181.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram180_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram181_run box30328_5_gram181_left_eq box30328_5_gram181_right_eq box30328_5_gram182_checked box30328_5_gram185_checked

private def box30328_5_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram180_right.bind (run row30328Orientation.signs 1 0xa073))).map Grid.toRows)
private def box30328_5_gram188_run0 : Option (Grid 12) := box30328_5_gram188_run0Rows.map Grid.ofRows
private theorem box30328_5_gram188_run0_eq : (box30328_5_gram180_right.bind (run row30328Orientation.signs 1 0xa073)) = box30328_5_gram188_run0 := by decide +kernel

private theorem box30328_5_gram188_run : box30328_5_gram180_right.bind (run row30328Orientation.signs 1 0xa073) = box30328_5_gram188_run0 :=
  box30328_5_gram188_run0_eq

private def box30328_5_gram188_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram188_run0 0 0 5 7 (-136654405605973) false).map Grid.toRows)
private def box30328_5_gram188_left : Option (Grid 12) := box30328_5_gram188_leftRows.map Grid.ofRows
private theorem box30328_5_gram188_left_eq : splitChild? row30328Orientation.signs box30328_5_gram188_run0 0 0 5 7 (-136654405605973) false = box30328_5_gram188_left := by decide +kernel

private def box30328_5_gram188_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram188_run0 0 0 5 7 (-136654405605973) true).map Grid.toRows)
private def box30328_5_gram188_right : Option (Grid 12) := box30328_5_gram188_rightRows.map Grid.ofRows
private theorem box30328_5_gram188_right_eq : splitChild? row30328Orientation.signs box30328_5_gram188_run0 0 0 5 7 (-136654405605973) true = box30328_5_gram188_right := by decide +kernel

private def box30328_5_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram188_left.bind (run row30328Orientation.signs 32 0x71303172b2a03270713072b5a0b521753172b052b2a03270a8b772b5a0b571a580736372b05287b0a1b0b2a0327082308073b0a287b0b2a072a03270b0a772b5a0b5b2a5b0a5ba75b075))).map Grid.toRows)
private def box30328_5_gram189_run0 : Option (Grid 12) := box30328_5_gram189_run0Rows.map Grid.ofRows
private theorem box30328_5_gram189_run0_eq : (box30328_5_gram188_left.bind (run row30328Orientation.signs 32 0x71303172b2a03270713072b5a0b521753172b052b2a03270a8b772b5a0b571a580736372b05287b0a1b0b2a0327082308073b0a287b0b2a072a03270b0a772b5a0b5b2a5b0a5ba75b075)) = box30328_5_gram189_run0 := by decide +kernel

private def box30328_5_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram189_run0.bind (run row30328Orientation.signs 5 0x71303172b2a032707130))).map Grid.toRows)
private def box30328_5_gram189_run32 : Option (Grid 12) := box30328_5_gram189_run32Rows.map Grid.ofRows
private theorem box30328_5_gram189_run32_eq : (box30328_5_gram189_run0.bind (run row30328Orientation.signs 5 0x71303172b2a032707130)) = box30328_5_gram189_run32 := by decide +kernel

private theorem box30328_5_gram189_run : box30328_5_gram188_left.bind (run row30328Orientation.signs 37 0x71303172b2a03270713072b5a0b521753172b052b2a03270a8b772b5a0b571a580736372b05287b0a1b0b2a0327082308073b0a287b0b2a072a03270b0a772b5a0b5b2a5b0a5ba75b075) = box30328_5_gram189_run32 :=
  run_from_eq row30328Orientation.signs 32 5 0x71303172b2a03270713072b5a0b521753172b052b2a03270a8b772b5a0b571a580736372b05287b0a1b0b2a0327082308073b0a287b0b2a072a03270b0a772b5a0b5b2a5b0a5ba75b075 box30328_5_gram189_run0_eq (box30328_5_gram189_run32_eq)

private def box30328_5_gram189_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram189_run32 0 0 0 5 (193108344874226) false).map Grid.toRows)
private def box30328_5_gram189_left : Option (Grid 12) := box30328_5_gram189_leftRows.map Grid.ofRows
private theorem box30328_5_gram189_left_eq : splitChild? row30328Orientation.signs box30328_5_gram189_run32 0 0 0 5 (193108344874226) false = box30328_5_gram189_left := by decide +kernel

private def box30328_5_gram189_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram189_run32 0 0 0 5 (193108344874226) true).map Grid.toRows)
private def box30328_5_gram189_right : Option (Grid 12) := box30328_5_gram189_rightRows.map Grid.ofRows
private theorem box30328_5_gram189_right_eq : splitChild? row30328Orientation.signs box30328_5_gram189_run32 0 0 0 5 (193108344874226) true = box30328_5_gram189_right := by decide +kernel

private def box30328_5_gram190_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram189_left.bind (run row30328Orientation.signs 30 0x807387628052853282b68673875382537251637071305310321063b86072725182a0867031707130b310a85331726072b05272513270725021505310))).map Grid.toRows)
private def box30328_5_gram190_run0 : Option (Grid 12) := box30328_5_gram190_run0Rows.map Grid.ofRows
private theorem box30328_5_gram190_run0_eq : (box30328_5_gram189_left.bind (run row30328Orientation.signs 30 0x807387628052853282b68673875382537251637071305310321063b86072725182a0867031707130b310a85331726072b05272513270725021505310)) = box30328_5_gram190_run0 := by decide +kernel

private theorem box30328_5_gram190_run : box30328_5_gram189_left.bind (run row30328Orientation.signs 30 0x807387628052853282b68673875382537251637071305310321063b86072725182a0867031707130b310a85331726072b05272513270725021505310) = box30328_5_gram190_run0 :=
  box30328_5_gram190_run0_eq

def box30328_5_gram190 : Tree 12 := .close 30 0x807387628052853282b68673875382537251637071305310321063b86072725182a0867031707130b310a85331726072b05272513270725021505310
private theorem box30328_5_gram190_checked : box30328_5_gram190.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram189_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram190_run (by decide +kernel)

private def box30328_5_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram189_right.bind (run row30328Orientation.signs 1 0x7150))).map Grid.toRows)
private def box30328_5_gram191_run0 : Option (Grid 12) := box30328_5_gram191_run0Rows.map Grid.ofRows
private theorem box30328_5_gram191_run0_eq : (box30328_5_gram189_right.bind (run row30328Orientation.signs 1 0x7150)) = box30328_5_gram191_run0 := by decide +kernel

private theorem box30328_5_gram191_run : box30328_5_gram189_right.bind (run row30328Orientation.signs 1 0x7150) = box30328_5_gram191_run0 :=
  box30328_5_gram191_run0_eq

def box30328_5_gram191 : Tree 12 := .close 1 0x7150
private theorem box30328_5_gram191_checked : box30328_5_gram191.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram189_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram191_run (by decide +kernel)

def box30328_5_gram189 : Tree 12 := .split 37 0x71303172b2a03270713072b5a0b521753172b052b2a03270a8b772b5a0b571a580736372b05287b0a1b0b2a0327082308073b0a287b0b2a072a03270b0a772b5a0b5b2a5b0a5ba75b075 0 5 (193108344874226) box30328_5_gram190 box30328_5_gram191
private theorem box30328_5_gram189_checked : box30328_5_gram189.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram188_left = true :=
  Tree.checkToFrom_split_eq box30328_5_gram189_run box30328_5_gram189_left_eq box30328_5_gram189_right_eq box30328_5_gram190_checked box30328_5_gram191_checked

private def box30328_5_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram188_right.bind (run row30328Orientation.signs 32 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a0713072b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5b0a5a172b052b2a072a07130312072b5a0b571a5b052b2a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75))).map Grid.toRows)
private def box30328_5_gram192_run0 : Option (Grid 12) := box30328_5_gram192_run0Rows.map Grid.ofRows
private theorem box30328_5_gram192_run0_eq : (box30328_5_gram188_right.bind (run row30328Orientation.signs 32 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a0713072b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5b0a5a172b052b2a072a07130312072b5a0b571a5b052b2a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75)) = box30328_5_gram192_run0 := by decide +kernel

private def box30328_5_gram192_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram192_run0.bind (run row30328Orientation.signs 32 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a0713072b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b5))).map Grid.toRows)
private def box30328_5_gram192_run32 : Option (Grid 12) := box30328_5_gram192_run32Rows.map Grid.ofRows
private theorem box30328_5_gram192_run32_eq : (box30328_5_gram192_run0.bind (run row30328Orientation.signs 32 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a0713072b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b5)) = box30328_5_gram192_run32 := by decide +kernel

private def box30328_5_gram192_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram192_run32.bind (run row30328Orientation.signs 32 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a032707130))).map Grid.toRows)
private def box30328_5_gram192_run64 : Option (Grid 12) := box30328_5_gram192_run64Rows.map Grid.ofRows
private theorem box30328_5_gram192_run64_eq : (box30328_5_gram192_run32.bind (run row30328Orientation.signs 32 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a032707130)) = box30328_5_gram192_run64 := by decide +kernel

private def box30328_5_gram192_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram192_run64.bind (run row30328Orientation.signs 5 0x63b872b5a0b571a5b0a5))).map Grid.toRows)
private def box30328_5_gram192_run96 : Option (Grid 12) := box30328_5_gram192_run96Rows.map Grid.ofRows
private theorem box30328_5_gram192_run96_eq : (box30328_5_gram192_run64.bind (run row30328Orientation.signs 5 0x63b872b5a0b571a5b0a5)) = box30328_5_gram192_run96 := by decide +kernel

private theorem box30328_5_gram192_run : box30328_5_gram188_right.bind (run row30328Orientation.signs 101 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a0713072b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5b0a5a172b052b2a072a07130312072b5a0b571a5b052b2a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75) = box30328_5_gram192_run96 :=
  run_from_eq row30328Orientation.signs 32 69 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a0713072b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5b0a5a172b052b2a072a07130312072b5a0b571a5b052b2a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75 box30328_5_gram192_run0_eq (run_from_eq row30328Orientation.signs 32 37 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a0713072b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b5 box30328_5_gram192_run32_eq (run_from_eq row30328Orientation.signs 32 5 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a032707130 box30328_5_gram192_run64_eq (box30328_5_gram192_run96_eq)))

private def box30328_5_gram192_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram192_run96 0 0 0 5 (193108344874226) false).map Grid.toRows)
private def box30328_5_gram192_left : Option (Grid 12) := box30328_5_gram192_leftRows.map Grid.ofRows
private theorem box30328_5_gram192_left_eq : splitChild? row30328Orientation.signs box30328_5_gram192_run96 0 0 0 5 (193108344874226) false = box30328_5_gram192_left := by decide +kernel

private def box30328_5_gram192_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_5_gram192_run96 0 0 0 5 (193108344874226) true).map Grid.toRows)
private def box30328_5_gram192_right : Option (Grid 12) := box30328_5_gram192_rightRows.map Grid.ofRows
private theorem box30328_5_gram192_right_eq : splitChild? row30328Orientation.signs box30328_5_gram192_run96 0 0 0 5 (193108344874226) true = box30328_5_gram192_right := by decide +kernel

private def box30328_5_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram192_left.bind (run row30328Orientation.signs 32 0x763063203276638560737263865365325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327021507130))).map Grid.toRows)
private def box30328_5_gram193_run0 : Option (Grid 12) := box30328_5_gram193_run0Rows.map Grid.ofRows
private theorem box30328_5_gram193_run0_eq : (box30328_5_gram192_left.bind (run row30328Orientation.signs 32 0x763063203276638560737263865365325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327021507130)) = box30328_5_gram193_run0 := by decide +kernel

private def box30328_5_gram193_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram193_run0.bind (run row30328Orientation.signs 32 0x763063203276638560737263865365325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175))).map Grid.toRows)
private def box30328_5_gram193_run32 : Option (Grid 12) := box30328_5_gram193_run32Rows.map Grid.ofRows
private theorem box30328_5_gram193_run32_eq : (box30328_5_gram193_run0.bind (run row30328Orientation.signs 32 0x763063203276638560737263865365325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175)) = box30328_5_gram193_run32 := by decide +kernel

private def box30328_5_gram193_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram193_run32.bind (run row30328Orientation.signs 3 0x763063203276))).map Grid.toRows)
private def box30328_5_gram193_run64 : Option (Grid 12) := box30328_5_gram193_run64Rows.map Grid.ofRows
private theorem box30328_5_gram193_run64_eq : (box30328_5_gram193_run32.bind (run row30328Orientation.signs 3 0x763063203276)) = box30328_5_gram193_run64 := by decide +kernel

private theorem box30328_5_gram193_run : box30328_5_gram192_left.bind (run row30328Orientation.signs 67 0x763063203276638560737263865365325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327021507130) = box30328_5_gram193_run64 :=
  run_from_eq row30328Orientation.signs 32 35 0x763063203276638560737263865365325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327021507130 box30328_5_gram193_run0_eq (run_from_eq row30328Orientation.signs 32 3 0x763063203276638560737263865365325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175 box30328_5_gram193_run32_eq (box30328_5_gram193_run64_eq))

def box30328_5_gram193 : Tree 12 := .close 67 0x763063203276638560737263865365325310321063b8867363703170b31063b872b5b1a58675a175876531726072b052b271b071327071306520b310721072b5b1a571a5a175a17231726072b052b2a072a032707130a2b572b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327021507130
private theorem box30328_5_gram193_checked : box30328_5_gram193.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram192_left = true :=
  Tree.checkToFrom_close_eq box30328_5_gram193_run (by decide +kernel)

private def box30328_5_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram192_right.bind (run row30328Orientation.signs 32 0x50626587876560738730652063b8b376867360736072805282a0637063b882b6b376a2b572b5a0b586738073a8536072b052b2a072a08230531063b8a8b7b376a0b5b0a586758765317221506520))).map Grid.toRows)
private def box30328_5_gram194_run0 : Option (Grid 12) := box30328_5_gram194_run0Rows.map Grid.ofRows
private theorem box30328_5_gram194_run0_eq : (box30328_5_gram192_right.bind (run row30328Orientation.signs 32 0x50626587876560738730652063b8b376867360736072805282a0637063b882b6b376a2b572b5a0b586738073a8536072b052b2a072a08230531063b8a8b7b376a0b5b0a586758765317221506520)) = box30328_5_gram194_run0 := by decide +kernel

private def box30328_5_gram194_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_5_gram194_run0.bind (run row30328Orientation.signs 7 0x50626587876560738730652063b8))).map Grid.toRows)
private def box30328_5_gram194_run32 : Option (Grid 12) := box30328_5_gram194_run32Rows.map Grid.ofRows
private theorem box30328_5_gram194_run32_eq : (box30328_5_gram194_run0.bind (run row30328Orientation.signs 7 0x50626587876560738730652063b8)) = box30328_5_gram194_run32 := by decide +kernel

private theorem box30328_5_gram194_run : box30328_5_gram192_right.bind (run row30328Orientation.signs 39 0x50626587876560738730652063b8b376867360736072805282a0637063b882b6b376a2b572b5a0b586738073a8536072b052b2a072a08230531063b8a8b7b376a0b5b0a586758765317221506520) = box30328_5_gram194_run32 :=
  run_from_eq row30328Orientation.signs 32 7 0x50626587876560738730652063b8b376867360736072805282a0637063b882b6b376a2b572b5a0b586738073a8536072b052b2a072a08230531063b8a8b7b376a0b5b0a586758765317221506520 box30328_5_gram194_run0_eq (box30328_5_gram194_run32_eq)

def box30328_5_gram194 : Tree 12 := .close 39 0x50626587876560738730652063b8b376867360736072805282a0637063b882b6b376a2b572b5a0b586738073a8536072b052b2a072a08230531063b8a8b7b376a0b5b0a586758765317221506520
private theorem box30328_5_gram194_checked : box30328_5_gram194.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram192_right = true :=
  Tree.checkToFrom_close_eq box30328_5_gram194_run (by decide +kernel)

def box30328_5_gram192 : Tree 12 := .split 101 0x63b872b5a0b571a5b0a586753172b052b2a03270a1b7b37672b5a0b571a571306520a1723172b052b2a072a063703270713072b5a0b571a5b0a5a17231726072b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a0713072b5a0b571a5b0a5a1723172b052b2a072a03270713072b5a0b571a5b0a5a1723172b052b2a072a0327072b5a0b571a5b0a5a172b052b2a072a07130312072b5a0b571a5b052b2a0327072b5a0b5b0a56372b052b2a072a0327072b5a0b5b0a5807372a065b7b3a7b0a7a0b5ba75 0 5 (193108344874226) box30328_5_gram193 box30328_5_gram194
private theorem box30328_5_gram192_checked : box30328_5_gram192.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram188_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram192_run box30328_5_gram192_left_eq box30328_5_gram192_right_eq box30328_5_gram193_checked box30328_5_gram194_checked

def box30328_5_gram188 : Tree 12 := .split 1 0xa073 5 7 (-136654405605973) box30328_5_gram189 box30328_5_gram192
private theorem box30328_5_gram188_checked : box30328_5_gram188.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram180_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram188_run box30328_5_gram188_left_eq box30328_5_gram188_right_eq box30328_5_gram189_checked box30328_5_gram192_checked

def box30328_5_gram180 : Tree 12 := .split 3 0xa152b2512150 0 7 (87017731008459) box30328_5_gram181 box30328_5_gram188
theorem box30328_5_gram180_checked : box30328_5_gram180.checkToFrom row30328Orientation.signs (fun _ => false) box30328_5_gram168_right = true :=
  Tree.checkToFrom_split_eq box30328_5_gram180_run box30328_5_gram180_left_eq box30328_5_gram180_right_eq box30328_5_gram181_checked box30328_5_gram188_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
