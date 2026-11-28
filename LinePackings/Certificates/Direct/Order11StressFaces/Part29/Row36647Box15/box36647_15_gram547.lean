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
private def box36647_15_gram547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram529_right.bind (run row36647Orientation.signs 2 0x91549564))).map Grid.toRows)
private def box36647_15_gram547_run0 : Option (Grid 11) := box36647_15_gram547_run0Rows.map Grid.ofRows
private theorem box36647_15_gram547_run0_eq : (box36647_15_gram529_right.bind (run row36647Orientation.signs 2 0x91549564)) = box36647_15_gram547_run0 := by decide +kernel

private theorem box36647_15_gram547_run : box36647_15_gram529_right.bind (run row36647Orientation.signs 2 0x91549564) = box36647_15_gram547_run0 :=
  box36647_15_gram547_run0_eq

private def box36647_15_gram547_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram547_run0 0 0 4 6 (-188816934543098) false).map Grid.toRows)
private def box36647_15_gram547_left : Option (Grid 11) := box36647_15_gram547_leftRows.map Grid.ofRows
private theorem box36647_15_gram547_left_eq : splitChild? row36647Orientation.signs box36647_15_gram547_run0 0 0 4 6 (-188816934543098) false = box36647_15_gram547_left := by decide +kernel

private def box36647_15_gram547_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram547_run0 0 0 4 6 (-188816934543098) true).map Grid.toRows)
private def box36647_15_gram547_right : Option (Grid 11) := box36647_15_gram547_rightRows.map Grid.ofRows
private theorem box36647_15_gram547_right_eq : splitChild? row36647Orientation.signs box36647_15_gram547_run0 0 0 4 6 (-188816934543098) true = box36647_15_gram547_right := by decide +kernel

private def box36647_15_gram548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram547_left.bind (run row36647Orientation.signs 8 0xa0525061615221a661949154869498649564))).map Grid.toRows)
private def box36647_15_gram548_run0 : Option (Grid 11) := box36647_15_gram548_run0Rows.map Grid.ofRows
private theorem box36647_15_gram548_run0_eq : (box36647_15_gram547_left.bind (run row36647Orientation.signs 8 0xa0525061615221a661949154869498649564)) = box36647_15_gram548_run0 := by decide +kernel

private def box36647_15_gram548_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram548_run0.bind (run row36647Orientation.signs 1 0xa052))).map Grid.toRows)
private def box36647_15_gram548_run8 : Option (Grid 11) := box36647_15_gram548_run8Rows.map Grid.ofRows
private theorem box36647_15_gram548_run8_eq : (box36647_15_gram548_run0.bind (run row36647Orientation.signs 1 0xa052)) = box36647_15_gram548_run8 := by decide +kernel

private theorem box36647_15_gram548_run : box36647_15_gram547_left.bind (run row36647Orientation.signs 9 0xa0525061615221a661949154869498649564) = box36647_15_gram548_run8 :=
  run_from_eq row36647Orientation.signs 8 1 0xa0525061615221a661949154869498649564 box36647_15_gram548_run0_eq (box36647_15_gram548_run8_eq)

private def box36647_15_gram548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram548_run8 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram548_left : Option (Grid 11) := box36647_15_gram548_leftRows.map Grid.ofRows
private theorem box36647_15_gram548_left_eq : splitChild? row36647Orientation.signs box36647_15_gram548_run8 0 0 5 6 (115145091884018) false = box36647_15_gram548_left := by decide +kernel

private def box36647_15_gram548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram548_run8 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram548_right : Option (Grid 11) := box36647_15_gram548_rightRows.map Grid.ofRows
private theorem box36647_15_gram548_right_eq : splitChild? row36647Orientation.signs box36647_15_gram548_run8 0 0 5 6 (115145091884018) true = box36647_15_gram548_right := by decide +kernel

private def box36647_15_gram549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram548_left.bind (run row36647Orientation.signs 5 0x81a6a265a16561546152))).map Grid.toRows)
private def box36647_15_gram549_run0 : Option (Grid 11) := box36647_15_gram549_run0Rows.map Grid.ofRows
private theorem box36647_15_gram549_run0_eq : (box36647_15_gram548_left.bind (run row36647Orientation.signs 5 0x81a6a265a16561546152)) = box36647_15_gram549_run0 := by decide +kernel

private theorem box36647_15_gram549_run : box36647_15_gram548_left.bind (run row36647Orientation.signs 5 0x81a6a265a16561546152) = box36647_15_gram549_run0 :=
  box36647_15_gram549_run0_eq

private def box36647_15_gram549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram549_run0 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram549_left : Option (Grid 11) := box36647_15_gram549_leftRows.map Grid.ofRows
private theorem box36647_15_gram549_left_eq : splitChild? row36647Orientation.signs box36647_15_gram549_run0 0 0 4 5 (47612569446528) false = box36647_15_gram549_left := by decide +kernel

private def box36647_15_gram549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram549_run0 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram549_right : Option (Grid 11) := box36647_15_gram549_rightRows.map Grid.ofRows
private theorem box36647_15_gram549_right_eq : splitChild? row36647Orientation.signs box36647_15_gram549_run0 0 0 4 5 (47612569446528) true = box36647_15_gram549_right := by decide +kernel

private def box36647_15_gram550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram549_left.bind (run row36647Orientation.signs 8 0x8754815485a682a6865485a6865485a6865485a686544051502185a68654215485a642a67495a4659564))).map Grid.toRows)
private def box36647_15_gram550_run0 : Option (Grid 11) := box36647_15_gram550_run0Rows.map Grid.ofRows
private theorem box36647_15_gram550_run0_eq : (box36647_15_gram549_left.bind (run row36647Orientation.signs 8 0x8754815485a682a6865485a6865485a6865485a686544051502185a68654215485a642a67495a4659564)) = box36647_15_gram550_run0 := by decide +kernel

private def box36647_15_gram550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram550_run0.bind (run row36647Orientation.signs 8 0x8754815485a682a6865485a6865485a6865485a6865440515021))).map Grid.toRows)
private def box36647_15_gram550_run8 : Option (Grid 11) := box36647_15_gram550_run8Rows.map Grid.ofRows
private theorem box36647_15_gram550_run8_eq : (box36647_15_gram550_run0.bind (run row36647Orientation.signs 8 0x8754815485a682a6865485a6865485a6865485a6865440515021)) = box36647_15_gram550_run8 := by decide +kernel

private def box36647_15_gram550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram550_run8.bind (run row36647Orientation.signs 5 0x8754815485a682a68654))).map Grid.toRows)
private def box36647_15_gram550_run16 : Option (Grid 11) := box36647_15_gram550_run16Rows.map Grid.ofRows
private theorem box36647_15_gram550_run16_eq : (box36647_15_gram550_run8.bind (run row36647Orientation.signs 5 0x8754815485a682a68654)) = box36647_15_gram550_run16 := by decide +kernel

private theorem box36647_15_gram550_run : box36647_15_gram549_left.bind (run row36647Orientation.signs 21 0x8754815485a682a6865485a6865485a6865485a686544051502185a68654215485a642a67495a4659564) = box36647_15_gram550_run16 :=
  run_from_eq row36647Orientation.signs 8 13 0x8754815485a682a6865485a6865485a6865485a686544051502185a68654215485a642a67495a4659564 box36647_15_gram550_run0_eq (run_from_eq row36647Orientation.signs 8 5 0x8754815485a682a6865485a6865485a6865485a6865440515021 box36647_15_gram550_run8_eq (box36647_15_gram550_run16_eq))

private def box36647_15_gram550_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram550_run16 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram550_left : Option (Grid 11) := box36647_15_gram550_leftRows.map Grid.ofRows
private theorem box36647_15_gram550_left_eq : splitChild? row36647Orientation.signs box36647_15_gram550_run16 0 0 4 6 (-194956254764688) false = box36647_15_gram550_left := by decide +kernel

private def box36647_15_gram550_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram550_run16 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram550_right : Option (Grid 11) := box36647_15_gram550_rightRows.map Grid.ofRows
private theorem box36647_15_gram550_right_eq : splitChild? row36647Orientation.signs box36647_15_gram550_run16 0 0 4 6 (-194956254764688) true = box36647_15_gram550_right := by decide +kernel

private def box36647_15_gram551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram550_left.bind (run row36647Orientation.signs 8 0x207170212170712072547154708387427451712082a642a67495a465869495647254708387428041))).map Grid.toRows)
private def box36647_15_gram551_run0 : Option (Grid 11) := box36647_15_gram551_run0Rows.map Grid.ofRows
private theorem box36647_15_gram551_run0_eq : (box36647_15_gram550_left.bind (run row36647Orientation.signs 8 0x207170212170712072547154708387427451712082a642a67495a465869495647254708387428041)) = box36647_15_gram551_run0 := by decide +kernel

private def box36647_15_gram551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram551_run0.bind (run row36647Orientation.signs 8 0x207170212170712072547154708387427451712082a642a6))).map Grid.toRows)
private def box36647_15_gram551_run8 : Option (Grid 11) := box36647_15_gram551_run8Rows.map Grid.ofRows
private theorem box36647_15_gram551_run8_eq : (box36647_15_gram551_run0.bind (run row36647Orientation.signs 8 0x207170212170712072547154708387427451712082a642a6)) = box36647_15_gram551_run8 := by decide +kernel

private def box36647_15_gram551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram551_run8.bind (run row36647Orientation.signs 4 0x2071702121707120))).map Grid.toRows)
private def box36647_15_gram551_run16 : Option (Grid 11) := box36647_15_gram551_run16Rows.map Grid.ofRows
private theorem box36647_15_gram551_run16_eq : (box36647_15_gram551_run8.bind (run row36647Orientation.signs 4 0x2071702121707120)) = box36647_15_gram551_run16 := by decide +kernel

private theorem box36647_15_gram551_run : box36647_15_gram550_left.bind (run row36647Orientation.signs 20 0x207170212170712072547154708387427451712082a642a67495a465869495647254708387428041) = box36647_15_gram551_run16 :=
  run_from_eq row36647Orientation.signs 8 12 0x207170212170712072547154708387427451712082a642a67495a465869495647254708387428041 box36647_15_gram551_run0_eq (run_from_eq row36647Orientation.signs 8 4 0x207170212170712072547154708387427451712082a642a6 box36647_15_gram551_run8_eq (box36647_15_gram551_run16_eq))

def box36647_15_gram551 : Tree 11 := .close 20 0x207170212170712072547154708387427451712082a642a67495a465869495647254708387428041
private theorem box36647_15_gram551_checked : box36647_15_gram551.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram550_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram551_run (by decide +kernel)

private def box36647_15_gram552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram550_right.bind (run row36647Orientation.signs 8 0x721072547154215470838742804182a642a67495a46595648654))).map Grid.toRows)
private def box36647_15_gram552_run0 : Option (Grid 11) := box36647_15_gram552_run0Rows.map Grid.ofRows
private theorem box36647_15_gram552_run0_eq : (box36647_15_gram550_right.bind (run row36647Orientation.signs 8 0x721072547154215470838742804182a642a67495a46595648654)) = box36647_15_gram552_run0 := by decide +kernel

private def box36647_15_gram552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram552_run0.bind (run row36647Orientation.signs 5 0x72107254715421547083))).map Grid.toRows)
private def box36647_15_gram552_run8 : Option (Grid 11) := box36647_15_gram552_run8Rows.map Grid.ofRows
private theorem box36647_15_gram552_run8_eq : (box36647_15_gram552_run0.bind (run row36647Orientation.signs 5 0x72107254715421547083)) = box36647_15_gram552_run8 := by decide +kernel

private theorem box36647_15_gram552_run : box36647_15_gram550_right.bind (run row36647Orientation.signs 13 0x721072547154215470838742804182a642a67495a46595648654) = box36647_15_gram552_run8 :=
  run_from_eq row36647Orientation.signs 8 5 0x721072547154215470838742804182a642a67495a46595648654 box36647_15_gram552_run0_eq (box36647_15_gram552_run8_eq)

def box36647_15_gram552 : Tree 11 := .close 13 0x721072547154215470838742804182a642a67495a46595648654
private theorem box36647_15_gram552_checked : box36647_15_gram552.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram550_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram552_run (by decide +kernel)

def box36647_15_gram550 : Tree 11 := .split 21 0x8754815485a682a6865485a6865485a6865485a686544051502185a68654215485a642a67495a4659564 4 6 (-194956254764688) box36647_15_gram551 box36647_15_gram552
private theorem box36647_15_gram550_checked : box36647_15_gram550.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram549_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram550_run box36647_15_gram550_left_eq box36647_15_gram550_right_eq box36647_15_gram551_checked box36647_15_gram552_checked

private def box36647_15_gram553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram549_right.bind (run row36647Orientation.signs 8 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052502185a6865485a68654215485a642a68654915485a67495a465956461544251))).map Grid.toRows)
private def box36647_15_gram553_run0 : Option (Grid 11) := box36647_15_gram553_run0Rows.map Grid.ofRows
private theorem box36647_15_gram553_run0_eq : (box36647_15_gram549_right.bind (run row36647Orientation.signs 8 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052502185a6865485a68654215485a642a68654915485a67495a465956461544251)) = box36647_15_gram553_run0 := by decide +kernel

private def box36647_15_gram553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram553_run0.bind (run row36647Orientation.signs 8 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052502185a6865485a68654215485a642a6))).map Grid.toRows)
private def box36647_15_gram553_run8 : Option (Grid 11) := box36647_15_gram553_run8Rows.map Grid.ofRows
private theorem box36647_15_gram553_run8_eq : (box36647_15_gram553_run0.bind (run row36647Orientation.signs 8 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052502185a6865485a68654215485a642a6)) = box36647_15_gram553_run8 := by decide +kernel

private def box36647_15_gram553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram553_run8.bind (run row36647Orientation.signs 8 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052))).map Grid.toRows)
private def box36647_15_gram553_run16 : Option (Grid 11) := box36647_15_gram553_run16Rows.map Grid.ofRows
private theorem box36647_15_gram553_run16_eq : (box36647_15_gram553_run8.bind (run row36647Orientation.signs 8 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052)) = box36647_15_gram553_run16 := by decide +kernel

private def box36647_15_gram553_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram553_run16.bind (run row36647Orientation.signs 8 0x804160525061405172548154502185a68654))).map Grid.toRows)
private def box36647_15_gram553_run24 : Option (Grid 11) := box36647_15_gram553_run24Rows.map Grid.ofRows
private theorem box36647_15_gram553_run24_eq : (box36647_15_gram553_run16.bind (run row36647Orientation.signs 8 0x804160525061405172548154502185a68654)) = box36647_15_gram553_run24 := by decide +kernel

private def box36647_15_gram553_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram553_run24.bind (run row36647Orientation.signs 1 0x8041))).map Grid.toRows)
private def box36647_15_gram553_run32 : Option (Grid 11) := box36647_15_gram553_run32Rows.map Grid.ofRows
private theorem box36647_15_gram553_run32_eq : (box36647_15_gram553_run24.bind (run row36647Orientation.signs 1 0x8041)) = box36647_15_gram553_run32 := by decide +kernel

private theorem box36647_15_gram553_run : box36647_15_gram549_right.bind (run row36647Orientation.signs 33 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052502185a6865485a68654215485a642a68654915485a67495a465956461544251) = box36647_15_gram553_run32 :=
  run_from_eq row36647Orientation.signs 8 25 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052502185a6865485a68654215485a642a68654915485a67495a465956461544251 box36647_15_gram553_run0_eq (run_from_eq row36647Orientation.signs 8 17 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052502185a6865485a68654215485a642a6 box36647_15_gram553_run8_eq (run_from_eq row36647Orientation.signs 8 9 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052 box36647_15_gram553_run16_eq (run_from_eq row36647Orientation.signs 8 1 0x804160525061405172548154502185a68654 box36647_15_gram553_run24_eq (box36647_15_gram553_run32_eq))))

private def box36647_15_gram553_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram553_run32 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram553_left : Option (Grid 11) := box36647_15_gram553_leftRows.map Grid.ofRows
private theorem box36647_15_gram553_left_eq : splitChild? row36647Orientation.signs box36647_15_gram553_run32 0 0 4 6 (-194956254764688) false = box36647_15_gram553_left := by decide +kernel

private def box36647_15_gram553_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram553_run32 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram553_right : Option (Grid 11) := box36647_15_gram553_rightRows.map Grid.ofRows
private theorem box36647_15_gram553_right_eq : splitChild? row36647Orientation.signs box36647_15_gram553_run32 0 0 4 6 (-194956254764688) true = box36647_15_gram553_right := by decide +kernel

private def box36647_15_gram554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram553_left.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021712085a6865476547254715421547083874285a682a642a67495a465869495646154))).map Grid.toRows)
private def box36647_15_gram554_run0 : Option (Grid 11) := box36647_15_gram554_run0Rows.map Grid.ofRows
private theorem box36647_15_gram554_run0_eq : (box36647_15_gram553_left.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021712085a6865476547254715421547083874285a682a642a67495a465869495646154)) = box36647_15_gram554_run0 := by decide +kernel

private def box36647_15_gram554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram554_run0.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021712085a68654765472547154215470838742))).map Grid.toRows)
private def box36647_15_gram554_run8 : Option (Grid 11) := box36647_15_gram554_run8Rows.map Grid.ofRows
private theorem box36647_15_gram554_run8_eq : (box36647_15_gram554_run0.bind (run row36647Orientation.signs 8 0x508480548073407287427061765140515021712085a68654765472547154215470838742)) = box36647_15_gram554_run8 := by decide +kernel

private def box36647_15_gram554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram554_run8.bind (run row36647Orientation.signs 8 0x5084805480734072874270617651405150217120))).map Grid.toRows)
private def box36647_15_gram554_run16 : Option (Grid 11) := box36647_15_gram554_run16Rows.map Grid.ofRows
private theorem box36647_15_gram554_run16_eq : (box36647_15_gram554_run8.bind (run row36647Orientation.signs 8 0x5084805480734072874270617651405150217120)) = box36647_15_gram554_run16 := by decide +kernel

private def box36647_15_gram554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram554_run16.bind (run row36647Orientation.signs 2 0x50848054))).map Grid.toRows)
private def box36647_15_gram554_run24 : Option (Grid 11) := box36647_15_gram554_run24Rows.map Grid.ofRows
private theorem box36647_15_gram554_run24_eq : (box36647_15_gram554_run16.bind (run row36647Orientation.signs 2 0x50848054)) = box36647_15_gram554_run24 := by decide +kernel

private theorem box36647_15_gram554_run : box36647_15_gram553_left.bind (run row36647Orientation.signs 26 0x508480548073407287427061765140515021712085a6865476547254715421547083874285a682a642a67495a465869495646154) = box36647_15_gram554_run24 :=
  run_from_eq row36647Orientation.signs 8 18 0x508480548073407287427061765140515021712085a6865476547254715421547083874285a682a642a67495a465869495646154 box36647_15_gram554_run0_eq (run_from_eq row36647Orientation.signs 8 10 0x508480548073407287427061765140515021712085a68654765472547154215470838742 box36647_15_gram554_run8_eq (run_from_eq row36647Orientation.signs 8 2 0x5084805480734072874270617651405150217120 box36647_15_gram554_run16_eq (box36647_15_gram554_run24_eq)))

def box36647_15_gram554 : Tree 11 := .close 26 0x508480548073407287427061765140515021712085a6865476547254715421547083874285a682a642a67495a465869495646154
private theorem box36647_15_gram554_checked : box36647_15_gram554.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram553_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram554_run (by decide +kernel)

private def box36647_15_gram555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram553_right.bind (run row36647Orientation.signs 8 0x721072547154215470838742706182a642a674957195a465956476546154))).map Grid.toRows)
private def box36647_15_gram555_run0 : Option (Grid 11) := box36647_15_gram555_run0Rows.map Grid.ofRows
private theorem box36647_15_gram555_run0_eq : (box36647_15_gram553_right.bind (run row36647Orientation.signs 8 0x721072547154215470838742706182a642a674957195a465956476546154)) = box36647_15_gram555_run0 := by decide +kernel

private def box36647_15_gram555_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram555_run0.bind (run row36647Orientation.signs 7 0x7210725471542154708387427061))).map Grid.toRows)
private def box36647_15_gram555_run8 : Option (Grid 11) := box36647_15_gram555_run8Rows.map Grid.ofRows
private theorem box36647_15_gram555_run8_eq : (box36647_15_gram555_run0.bind (run row36647Orientation.signs 7 0x7210725471542154708387427061)) = box36647_15_gram555_run8 := by decide +kernel

private theorem box36647_15_gram555_run : box36647_15_gram553_right.bind (run row36647Orientation.signs 15 0x721072547154215470838742706182a642a674957195a465956476546154) = box36647_15_gram555_run8 :=
  run_from_eq row36647Orientation.signs 8 7 0x721072547154215470838742706182a642a674957195a465956476546154 box36647_15_gram555_run0_eq (box36647_15_gram555_run8_eq)

def box36647_15_gram555 : Tree 11 := .close 15 0x721072547154215470838742706182a642a674957195a465956476546154
private theorem box36647_15_gram555_checked : box36647_15_gram555.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram553_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram555_run (by decide +kernel)

def box36647_15_gram553 : Tree 11 := .split 33 0x804160525061405172548154502185a6865485a68654215485a642a68654a4526052502185a6865485a68654215485a642a68654915485a67495a465956461544251 4 6 (-194956254764688) box36647_15_gram554 box36647_15_gram555
private theorem box36647_15_gram553_checked : box36647_15_gram553.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram549_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram553_run box36647_15_gram553_left_eq box36647_15_gram553_right_eq box36647_15_gram554_checked box36647_15_gram555_checked

def box36647_15_gram549 : Tree 11 := .split 5 0x81a6a265a16561546152 4 5 (47612569446528) box36647_15_gram550 box36647_15_gram553
private theorem box36647_15_gram549_checked : box36647_15_gram549.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram548_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram549_run box36647_15_gram549_left_eq box36647_15_gram549_right_eq box36647_15_gram550_checked box36647_15_gram553_checked

private def box36647_15_gram556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram548_right.bind (run row36647Orientation.signs 5 0x81a6a265a16561546152))).map Grid.toRows)
private def box36647_15_gram556_run0 : Option (Grid 11) := box36647_15_gram556_run0Rows.map Grid.ofRows
private theorem box36647_15_gram556_run0_eq : (box36647_15_gram548_right.bind (run row36647Orientation.signs 5 0x81a6a265a16561546152)) = box36647_15_gram556_run0 := by decide +kernel

private theorem box36647_15_gram556_run : box36647_15_gram548_right.bind (run row36647Orientation.signs 5 0x81a6a265a16561546152) = box36647_15_gram556_run0 :=
  box36647_15_gram556_run0_eq

private def box36647_15_gram556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram556_run0 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram556_left : Option (Grid 11) := box36647_15_gram556_leftRows.map Grid.ofRows
private theorem box36647_15_gram556_left_eq : splitChild? row36647Orientation.signs box36647_15_gram556_run0 0 0 4 5 (47612569446528) false = box36647_15_gram556_left := by decide +kernel

private def box36647_15_gram556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram556_run0 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram556_right : Option (Grid 11) := box36647_15_gram556_rightRows.map Grid.ofRows
private theorem box36647_15_gram556_right_eq : splitChild? row36647Orientation.signs box36647_15_gram556_run0 0 0 4 5 (47612569446528) true = box36647_15_gram556_right := by decide +kernel

private def box36647_15_gram557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram556_left.bind (run row36647Orientation.signs 8 0x85a686546052405185a68654502185a6865485a621656154))).map Grid.toRows)
private def box36647_15_gram557_run0 : Option (Grid 11) := box36647_15_gram557_run0Rows.map Grid.ofRows
private theorem box36647_15_gram557_run0_eq : (box36647_15_gram556_left.bind (run row36647Orientation.signs 8 0x85a686546052405185a68654502185a6865485a621656154)) = box36647_15_gram557_run0 := by decide +kernel

private def box36647_15_gram557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram557_run0.bind (run row36647Orientation.signs 4 0x85a6865460524051))).map Grid.toRows)
private def box36647_15_gram557_run8 : Option (Grid 11) := box36647_15_gram557_run8Rows.map Grid.ofRows
private theorem box36647_15_gram557_run8_eq : (box36647_15_gram557_run0.bind (run row36647Orientation.signs 4 0x85a6865460524051)) = box36647_15_gram557_run8 := by decide +kernel

private theorem box36647_15_gram557_run : box36647_15_gram556_left.bind (run row36647Orientation.signs 12 0x85a686546052405185a68654502185a6865485a621656154) = box36647_15_gram557_run8 :=
  run_from_eq row36647Orientation.signs 8 4 0x85a686546052405185a68654502185a6865485a621656154 box36647_15_gram557_run0_eq (box36647_15_gram557_run8_eq)

private def box36647_15_gram557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram557_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram557_left : Option (Grid 11) := box36647_15_gram557_leftRows.map Grid.ofRows
private theorem box36647_15_gram557_left_eq : splitChild? row36647Orientation.signs box36647_15_gram557_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram557_left := by decide +kernel

private def box36647_15_gram557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram557_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram557_right : Option (Grid 11) := box36647_15_gram557_rightRows.map Grid.ofRows
private theorem box36647_15_gram557_right_eq : splitChild? row36647Orientation.signs box36647_15_gram557_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram557_right := by decide +kernel

private def box36647_15_gram558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram557_left.bind (run row36647Orientation.signs 8 0xa120a098a0849854807390a14081a9617061405190418041a021502185a687548654765491548154715421546052506185a642a67495a465746586949564))).map Grid.toRows)
private def box36647_15_gram558_run0 : Option (Grid 11) := box36647_15_gram558_run0Rows.map Grid.ofRows
private theorem box36647_15_gram558_run0_eq : (box36647_15_gram557_left.bind (run row36647Orientation.signs 8 0xa120a098a0849854807390a14081a9617061405190418041a021502185a687548654765491548154715421546052506185a642a67495a465746586949564)) = box36647_15_gram558_run0 := by decide +kernel

private def box36647_15_gram558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram558_run0.bind (run row36647Orientation.signs 8 0xa120a098a0849854807390a14081a9617061405190418041a021502185a687548654765491548154715421546052))).map Grid.toRows)
private def box36647_15_gram558_run8 : Option (Grid 11) := box36647_15_gram558_run8Rows.map Grid.ofRows
private theorem box36647_15_gram558_run8_eq : (box36647_15_gram558_run0.bind (run row36647Orientation.signs 8 0xa120a098a0849854807390a14081a9617061405190418041a021502185a687548654765491548154715421546052)) = box36647_15_gram558_run8 := by decide +kernel

private def box36647_15_gram558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram558_run8.bind (run row36647Orientation.signs 8 0xa120a098a0849854807390a14081a9617061405190418041a021502185a6))).map Grid.toRows)
private def box36647_15_gram558_run16 : Option (Grid 11) := box36647_15_gram558_run16Rows.map Grid.ofRows
private theorem box36647_15_gram558_run16_eq : (box36647_15_gram558_run8.bind (run row36647Orientation.signs 8 0xa120a098a0849854807390a14081a9617061405190418041a021502185a6)) = box36647_15_gram558_run16 := by decide +kernel

private def box36647_15_gram558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram558_run16.bind (run row36647Orientation.signs 7 0xa120a098a0849854807390a14081))).map Grid.toRows)
private def box36647_15_gram558_run24 : Option (Grid 11) := box36647_15_gram558_run24Rows.map Grid.ofRows
private theorem box36647_15_gram558_run24_eq : (box36647_15_gram558_run16.bind (run row36647Orientation.signs 7 0xa120a098a0849854807390a14081)) = box36647_15_gram558_run24 := by decide +kernel

private theorem box36647_15_gram558_run : box36647_15_gram557_left.bind (run row36647Orientation.signs 31 0xa120a098a0849854807390a14081a9617061405190418041a021502185a687548654765491548154715421546052506185a642a67495a465746586949564) = box36647_15_gram558_run24 :=
  run_from_eq row36647Orientation.signs 8 23 0xa120a098a0849854807390a14081a9617061405190418041a021502185a687548654765491548154715421546052506185a642a67495a465746586949564 box36647_15_gram558_run0_eq (run_from_eq row36647Orientation.signs 8 15 0xa120a098a0849854807390a14081a9617061405190418041a021502185a687548654765491548154715421546052 box36647_15_gram558_run8_eq (run_from_eq row36647Orientation.signs 8 7 0xa120a098a0849854807390a14081a9617061405190418041a021502185a6 box36647_15_gram558_run16_eq (box36647_15_gram558_run24_eq)))

def box36647_15_gram558 : Tree 11 := .close 31 0xa120a098a0849854807390a14081a9617061405190418041a021502185a687548654765491548154715421546052506185a642a67495a465746586949564
private theorem box36647_15_gram558_checked : box36647_15_gram558.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram557_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram558_run (by decide +kernel)

private def box36647_15_gram559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram557_right.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a6875486547654815471542154605250614051502185a642a67495a4652165956486546154))).map Grid.toRows)
private def box36647_15_gram559_run0 : Option (Grid 11) := box36647_15_gram559_run0Rows.map Grid.ofRows
private theorem box36647_15_gram559_run0_eq : (box36647_15_gram557_right.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a6875486547654815471542154605250614051502185a642a67495a4652165956486546154)) = box36647_15_gram559_run0 := by decide +kernel

private def box36647_15_gram559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram559_run0.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a68754865476548154715421546052506140515021))).map Grid.toRows)
private def box36647_15_gram559_run8 : Option (Grid 11) := box36647_15_gram559_run8Rows.map Grid.ofRows
private theorem box36647_15_gram559_run8_eq : (box36647_15_gram559_run0.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a68754865476548154715421546052506140515021)) = box36647_15_gram559_run8 := by decide +kernel

private def box36647_15_gram559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram559_run8.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a687548654))).map Grid.toRows)
private def box36647_15_gram559_run16 : Option (Grid 11) := box36647_15_gram559_run16Rows.map Grid.ofRows
private theorem box36647_15_gram559_run16_eq : (box36647_15_gram559_run8.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a687548654)) = box36647_15_gram559_run16 := by decide +kernel

private def box36647_15_gram559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram559_run16.bind (run row36647Orientation.signs 4 0x4085407550847083))).map Grid.toRows)
private def box36647_15_gram559_run24 : Option (Grid 11) := box36647_15_gram559_run24Rows.map Grid.ofRows
private theorem box36647_15_gram559_run24_eq : (box36647_15_gram559_run16.bind (run row36647Orientation.signs 4 0x4085407550847083)) = box36647_15_gram559_run24 := by decide +kernel

private theorem box36647_15_gram559_run : box36647_15_gram557_right.bind (run row36647Orientation.signs 28 0x40854075508470838073706140518041502185a6875486547654815471542154605250614051502185a642a67495a4652165956486546154) = box36647_15_gram559_run24 :=
  run_from_eq row36647Orientation.signs 8 20 0x40854075508470838073706140518041502185a6875486547654815471542154605250614051502185a642a67495a4652165956486546154 box36647_15_gram559_run0_eq (run_from_eq row36647Orientation.signs 8 12 0x40854075508470838073706140518041502185a68754865476548154715421546052506140515021 box36647_15_gram559_run8_eq (run_from_eq row36647Orientation.signs 8 4 0x40854075508470838073706140518041502185a687548654 box36647_15_gram559_run16_eq (box36647_15_gram559_run24_eq)))

def box36647_15_gram559 : Tree 11 := .close 28 0x40854075508470838073706140518041502185a6875486547654815471542154605250614051502185a642a67495a4652165956486546154
private theorem box36647_15_gram559_checked : box36647_15_gram559.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram557_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram559_run (by decide +kernel)

def box36647_15_gram557 : Tree 11 := .split 12 0x85a686546052405185a68654502185a6865485a621656154 4 6 (-194956254764688) box36647_15_gram558 box36647_15_gram559
private theorem box36647_15_gram557_checked : box36647_15_gram557.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram556_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram557_run box36647_15_gram557_left_eq box36647_15_gram557_right_eq box36647_15_gram558_checked box36647_15_gram559_checked

private def box36647_15_gram560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram556_right.bind (run row36647Orientation.signs 8 0x312098546052a9614051502185a686a49154215442a6a465a165956461544251))).map Grid.toRows)
private def box36647_15_gram560_run0 : Option (Grid 11) := box36647_15_gram560_run0Rows.map Grid.ofRows
private theorem box36647_15_gram560_run0_eq : (box36647_15_gram556_right.bind (run row36647Orientation.signs 8 0x312098546052a9614051502185a686a49154215442a6a465a165956461544251)) = box36647_15_gram560_run0 := by decide +kernel

private def box36647_15_gram560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram560_run0.bind (run row36647Orientation.signs 8 0x312098546052a9614051502185a686a4))).map Grid.toRows)
private def box36647_15_gram560_run8 : Option (Grid 11) := box36647_15_gram560_run8Rows.map Grid.ofRows
private theorem box36647_15_gram560_run8_eq : (box36647_15_gram560_run0.bind (run row36647Orientation.signs 8 0x312098546052a9614051502185a686a4)) = box36647_15_gram560_run8 := by decide +kernel

private theorem box36647_15_gram560_run : box36647_15_gram556_right.bind (run row36647Orientation.signs 16 0x312098546052a9614051502185a686a49154215442a6a465a165956461544251) = box36647_15_gram560_run8 :=
  run_from_eq row36647Orientation.signs 8 8 0x312098546052a9614051502185a686a49154215442a6a465a165956461544251 box36647_15_gram560_run0_eq (box36647_15_gram560_run8_eq)

private def box36647_15_gram560_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram560_run8 0 0 4 6 (-194956254764688) false).map Grid.toRows)
private def box36647_15_gram560_left : Option (Grid 11) := box36647_15_gram560_leftRows.map Grid.ofRows
private theorem box36647_15_gram560_left_eq : splitChild? row36647Orientation.signs box36647_15_gram560_run8 0 0 4 6 (-194956254764688) false = box36647_15_gram560_left := by decide +kernel

private def box36647_15_gram560_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram560_run8 0 0 4 6 (-194956254764688) true).map Grid.toRows)
private def box36647_15_gram560_right : Option (Grid 11) := box36647_15_gram560_rightRows.map Grid.ofRows
private theorem box36647_15_gram560_right_eq : splitChild? row36647Orientation.signs box36647_15_gram560_run8 0 0 4 6 (-194956254764688) true = box36647_15_gram560_right := by decide +kernel

private def box36647_15_gram561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram560_left.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754765472549154815471546052a361506185a942a67495a4657465956463546154))).map Grid.toRows)
private def box36647_15_gram561_run0 : Option (Grid 11) := box36647_15_gram561_run0Rows.map Grid.ofRows
private theorem box36647_15_gram561_run0_eq : (box36647_15_gram560_left.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754765472549154815471546052a361506185a942a67495a4657465956463546154)) = box36647_15_gram561_run0 := by decide +kernel

private def box36647_15_gram561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram561_run0.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754765472549154815471546052a3615061))).map Grid.toRows)
private def box36647_15_gram561_run8 : Option (Grid 11) := box36647_15_gram561_run8Rows.map Grid.ofRows
private theorem box36647_15_gram561_run8_eq : (box36647_15_gram561_run0.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754765472549154815471546052a3615061)) = box36647_15_gram561_run8 := by decide +kernel

private def box36647_15_gram561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram561_run8.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754))).map Grid.toRows)
private def box36647_15_gram561_run16 : Option (Grid 11) := box36647_15_gram561_run16Rows.map Grid.ofRows
private theorem box36647_15_gram561_run16_eq : (box36647_15_gram561_run8.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754)) = box36647_15_gram561_run16 := by decide +kernel

private def box36647_15_gram561_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram561_run16.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073))).map Grid.toRows)
private def box36647_15_gram561_run24 : Option (Grid 11) := box36647_15_gram561_run24Rows.map Grid.ofRows
private theorem box36647_15_gram561_run24_eq : (box36647_15_gram561_run16.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073)) = box36647_15_gram561_run24 := by decide +kernel

private def box36647_15_gram561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram561_run24.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372))).map Grid.toRows)
private def box36647_15_gram561_run32 : Option (Grid 11) := box36647_15_gram561_run32Rows.map Grid.ofRows
private theorem box36647_15_gram561_run32_eq : (box36647_15_gram561_run24.bind (run row36647Orientation.signs 8 0x8230321082a93184327498547254815431544372)) = box36647_15_gram561_run32 := by decide +kernel

private def box36647_15_gram561_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram561_run32.bind (run row36647Orientation.signs 2 0x82303210))).map Grid.toRows)
private def box36647_15_gram561_run40 : Option (Grid 11) := box36647_15_gram561_run40Rows.map Grid.ofRows
private theorem box36647_15_gram561_run40_eq : (box36647_15_gram561_run32.bind (run row36647Orientation.signs 2 0x82303210)) = box36647_15_gram561_run40 := by decide +kernel

private theorem box36647_15_gram561_run : box36647_15_gram560_left.bind (run row36647Orientation.signs 42 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754765472549154815471546052a361506185a942a67495a4657465956463546154) = box36647_15_gram561_run40 :=
  run_from_eq row36647Orientation.signs 8 34 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754765472549154815471546052a361506185a942a67495a4657465956463546154 box36647_15_gram561_run0_eq (run_from_eq row36647Orientation.signs 8 26 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754765472549154815471546052a3615061 box36647_15_gram561_run8_eq (run_from_eq row36647Orientation.signs 8 18 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754 box36647_15_gram561_run16_eq (run_from_eq row36647Orientation.signs 8 10 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073 box36647_15_gram561_run24_eq (run_from_eq row36647Orientation.signs 8 2 0x8230321082a93184327498547254815431544372 box36647_15_gram561_run32_eq (box36647_15_gram561_run40_eq)))))

def box36647_15_gram561 : Tree 11 := .close 42 0x8230321082a93184327498547254815431544372534274323270821085a943a870838073a342a9617061804143a8927698548754765472549154815471546052a361506185a942a67495a4657465956463546154
private theorem box36647_15_gram561_checked : box36647_15_gram561.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram560_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram561_run (by decide +kernel)

private def box36647_15_gram562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram560_right.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a99854875476548154715421546052a96150614051502185a942a67495216595646154))).map Grid.toRows)
private def box36647_15_gram562_run0 : Option (Grid 11) := box36647_15_gram562_run0Rows.map Grid.ofRows
private theorem box36647_15_gram562_run0_eq : (box36647_15_gram560_right.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a99854875476548154715421546052a96150614051502185a942a67495216595646154)) = box36647_15_gram562_run0 := by decide +kernel

private def box36647_15_gram562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram562_run0.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a99854875476548154715421546052a9615061))).map Grid.toRows)
private def box36647_15_gram562_run8 : Option (Grid 11) := box36647_15_gram562_run8Rows.map Grid.ofRows
private theorem box36647_15_gram562_run8_eq : (box36647_15_gram562_run0.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a99854875476548154715421546052a9615061)) = box36647_15_gram562_run8 := by decide +kernel

private def box36647_15_gram562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram562_run8.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a99854))).map Grid.toRows)
private def box36647_15_gram562_run16 : Option (Grid 11) := box36647_15_gram562_run16Rows.map Grid.ofRows
private theorem box36647_15_gram562_run16_eq : (box36647_15_gram562_run8.bind (run row36647Orientation.signs 8 0x40854075508470838073706140518041502185a99854)) = box36647_15_gram562_run16 := by decide +kernel

private def box36647_15_gram562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram562_run16.bind (run row36647Orientation.signs 3 0x408540755084))).map Grid.toRows)
private def box36647_15_gram562_run24 : Option (Grid 11) := box36647_15_gram562_run24Rows.map Grid.ofRows
private theorem box36647_15_gram562_run24_eq : (box36647_15_gram562_run16.bind (run row36647Orientation.signs 3 0x408540755084)) = box36647_15_gram562_run24 := by decide +kernel

private theorem box36647_15_gram562_run : box36647_15_gram560_right.bind (run row36647Orientation.signs 27 0x40854075508470838073706140518041502185a99854875476548154715421546052a96150614051502185a942a67495216595646154) = box36647_15_gram562_run24 :=
  run_from_eq row36647Orientation.signs 8 19 0x40854075508470838073706140518041502185a99854875476548154715421546052a96150614051502185a942a67495216595646154 box36647_15_gram562_run0_eq (run_from_eq row36647Orientation.signs 8 11 0x40854075508470838073706140518041502185a99854875476548154715421546052a9615061 box36647_15_gram562_run8_eq (run_from_eq row36647Orientation.signs 8 3 0x40854075508470838073706140518041502185a99854 box36647_15_gram562_run16_eq (box36647_15_gram562_run24_eq)))

def box36647_15_gram562 : Tree 11 := .close 27 0x40854075508470838073706140518041502185a99854875476548154715421546052a96150614051502185a942a67495216595646154
private theorem box36647_15_gram562_checked : box36647_15_gram562.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram560_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram562_run (by decide +kernel)

def box36647_15_gram560 : Tree 11 := .split 16 0x312098546052a9614051502185a686a49154215442a6a465a165956461544251 4 6 (-194956254764688) box36647_15_gram561 box36647_15_gram562
private theorem box36647_15_gram560_checked : box36647_15_gram560.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram556_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram560_run box36647_15_gram560_left_eq box36647_15_gram560_right_eq box36647_15_gram561_checked box36647_15_gram562_checked

def box36647_15_gram556 : Tree 11 := .split 5 0x81a6a265a16561546152 4 5 (47612569446528) box36647_15_gram557 box36647_15_gram560
private theorem box36647_15_gram556_checked : box36647_15_gram556.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram548_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram556_run box36647_15_gram556_left_eq box36647_15_gram556_right_eq box36647_15_gram557_checked box36647_15_gram560_checked

def box36647_15_gram548 : Tree 11 := .split 9 0xa0525061615221a661949154869498649564 5 6 (115145091884018) box36647_15_gram549 box36647_15_gram556
private theorem box36647_15_gram548_checked : box36647_15_gram548.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram547_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram548_run box36647_15_gram548_left_eq box36647_15_gram548_right_eq box36647_15_gram549_checked box36647_15_gram556_checked

private def box36647_15_gram563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram547_right.bind (run row36647Orientation.signs 7 0x9072a05250614251615221a66194))).map Grid.toRows)
private def box36647_15_gram563_run0 : Option (Grid 11) := box36647_15_gram563_run0Rows.map Grid.ofRows
private theorem box36647_15_gram563_run0_eq : (box36647_15_gram547_right.bind (run row36647Orientation.signs 7 0x9072a05250614251615221a66194)) = box36647_15_gram563_run0 := by decide +kernel

private theorem box36647_15_gram563_run : box36647_15_gram547_right.bind (run row36647Orientation.signs 7 0x9072a05250614251615221a66194) = box36647_15_gram563_run0 :=
  box36647_15_gram563_run0_eq

private def box36647_15_gram563_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram563_run0 0 0 5 6 (115145091884018) false).map Grid.toRows)
private def box36647_15_gram563_left : Option (Grid 11) := box36647_15_gram563_leftRows.map Grid.ofRows
private theorem box36647_15_gram563_left_eq : splitChild? row36647Orientation.signs box36647_15_gram563_run0 0 0 5 6 (115145091884018) false = box36647_15_gram563_left := by decide +kernel

private def box36647_15_gram563_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram563_run0 0 0 5 6 (115145091884018) true).map Grid.toRows)
private def box36647_15_gram563_right : Option (Grid 11) := box36647_15_gram563_rightRows.map Grid.ofRows
private theorem box36647_15_gram563_right_eq : splitChild? row36647Orientation.signs box36647_15_gram563_run0 0 0 5 6 (115145091884018) true = box36647_15_gram563_right := by decide +kernel

private def box36647_15_gram564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram563_left.bind (run row36647Orientation.signs 8 0x5021215442a6a45242a67495a465a26595646152))).map Grid.toRows)
private def box36647_15_gram564_run0 : Option (Grid 11) := box36647_15_gram564_run0Rows.map Grid.ofRows
private theorem box36647_15_gram564_run0_eq : (box36647_15_gram563_left.bind (run row36647Orientation.signs 8 0x5021215442a6a45242a67495a465a26595646152)) = box36647_15_gram564_run0 := by decide +kernel

private def box36647_15_gram564_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram564_run0.bind (run row36647Orientation.signs 2 0x50212154))).map Grid.toRows)
private def box36647_15_gram564_run8 : Option (Grid 11) := box36647_15_gram564_run8Rows.map Grid.ofRows
private theorem box36647_15_gram564_run8_eq : (box36647_15_gram564_run0.bind (run row36647Orientation.signs 2 0x50212154)) = box36647_15_gram564_run8 := by decide +kernel

private theorem box36647_15_gram564_run : box36647_15_gram563_left.bind (run row36647Orientation.signs 10 0x5021215442a6a45242a67495a465a26595646152) = box36647_15_gram564_run8 :=
  run_from_eq row36647Orientation.signs 8 2 0x5021215442a6a45242a67495a465a26595646152 box36647_15_gram564_run0_eq (box36647_15_gram564_run8_eq)

private def box36647_15_gram564_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram564_run8 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram564_left : Option (Grid 11) := box36647_15_gram564_leftRows.map Grid.ofRows
private theorem box36647_15_gram564_left_eq : splitChild? row36647Orientation.signs box36647_15_gram564_run8 0 0 4 5 (47612569446528) false = box36647_15_gram564_left := by decide +kernel

private def box36647_15_gram564_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram564_run8 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram564_right : Option (Grid 11) := box36647_15_gram564_rightRows.map Grid.ofRows
private theorem box36647_15_gram564_right_eq : splitChild? row36647Orientation.signs box36647_15_gram564_run8 0 0 4 5 (47612569446528) true = box36647_15_gram564_right := by decide +kernel

private def box36647_15_gram565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram564_left.bind (run row36647Orientation.signs 8 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a682a642a681a67495a16586a4a96495648254725461542154a452605242514051))).map Grid.toRows)
private def box36647_15_gram565_run0 : Option (Grid 11) := box36647_15_gram565_run0Rows.map Grid.ofRows
private theorem box36647_15_gram565_run0_eq : (box36647_15_gram564_left.bind (run row36647Orientation.signs 8 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a682a642a681a67495a16586a4a96495648254725461542154a452605242514051)) = box36647_15_gram565_run0 := by decide +kernel

private def box36647_15_gram565_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram565_run0.bind (run row36647Orientation.signs 8 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a682a642a681a67495a16586a4a9649564))).map Grid.toRows)
private def box36647_15_gram565_run8 : Option (Grid 11) := box36647_15_gram565_run8Rows.map Grid.ofRows
private theorem box36647_15_gram565_run8_eq : (box36647_15_gram565_run0.bind (run row36647Orientation.signs 8 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a682a642a681a67495a16586a4a9649564)) = box36647_15_gram565_run8 := by decide +kernel

private def box36647_15_gram565_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram565_run8.bind (run row36647Orientation.signs 8 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a6))).map Grid.toRows)
private def box36647_15_gram565_run16 : Option (Grid 11) := box36647_15_gram565_run16Rows.map Grid.ofRows
private theorem box36647_15_gram565_run16_eq : (box36647_15_gram565_run8.bind (run row36647Orientation.signs 8 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a6)) = box36647_15_gram565_run16 := by decide +kernel

private def box36647_15_gram565_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram565_run16.bind (run row36647Orientation.signs 8 0xa210a09890759864708380739072874270617451904180415021712076549254725491548154715421547083))).map Grid.toRows)
private def box36647_15_gram565_run24 : Option (Grid 11) := box36647_15_gram565_run24Rows.map Grid.ofRows
private theorem box36647_15_gram565_run24_eq : (box36647_15_gram565_run16.bind (run row36647Orientation.signs 8 0xa210a09890759864708380739072874270617451904180415021712076549254725491548154715421547083)) = box36647_15_gram565_run24 := by decide +kernel

private def box36647_15_gram565_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram565_run24.bind (run row36647Orientation.signs 8 0xa210a098907598647083807390728742706174519041804150217120))).map Grid.toRows)
private def box36647_15_gram565_run32 : Option (Grid 11) := box36647_15_gram565_run32Rows.map Grid.ofRows
private theorem box36647_15_gram565_run32_eq : (box36647_15_gram565_run24.bind (run row36647Orientation.signs 8 0xa210a098907598647083807390728742706174519041804150217120)) = box36647_15_gram565_run32 := by decide +kernel

private def box36647_15_gram565_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram565_run32.bind (run row36647Orientation.signs 6 0xa210a0989075986470838073))).map Grid.toRows)
private def box36647_15_gram565_run40 : Option (Grid 11) := box36647_15_gram565_run40Rows.map Grid.ofRows
private theorem box36647_15_gram565_run40_eq : (box36647_15_gram565_run32.bind (run row36647Orientation.signs 6 0xa210a0989075986470838073)) = box36647_15_gram565_run40 := by decide +kernel

private theorem box36647_15_gram565_run : box36647_15_gram564_left.bind (run row36647Orientation.signs 46 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a682a642a681a67495a16586a4a96495648254725461542154a452605242514051) = box36647_15_gram565_run40 :=
  run_from_eq row36647Orientation.signs 8 38 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a682a642a681a67495a16586a4a96495648254725461542154a452605242514051 box36647_15_gram565_run0_eq (run_from_eq row36647Orientation.signs 8 30 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a682a642a681a67495a16586a4a9649564 box36647_15_gram565_run8_eq (run_from_eq row36647Orientation.signs 8 22 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a6 box36647_15_gram565_run16_eq (run_from_eq row36647Orientation.signs 8 14 0xa210a09890759864708380739072874270617451904180415021712076549254725491548154715421547083 box36647_15_gram565_run24_eq (run_from_eq row36647Orientation.signs 8 6 0xa210a098907598647083807390728742706174519041804150217120 box36647_15_gram565_run32_eq (box36647_15_gram565_run40_eq)))))

def box36647_15_gram565 : Tree 11 := .close 46 0xa210a0989075986470838073907287427061745190418041502171207654925472549154815471542154708360528742506140518041a021502185a682a642a681a67495a16586a4a96495648254725461542154a452605242514051
private theorem box36647_15_gram565_checked : box36647_15_gram565.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram564_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram565_run (by decide +kernel)

private def box36647_15_gram566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram564_right.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a681a67495a16586a4a96495649254825472548154715461542154a45242514051))).map Grid.toRows)
private def box36647_15_gram566_run0 : Option (Grid 11) := box36647_15_gram566_run0Rows.map Grid.ofRows
private theorem box36647_15_gram566_run0_eq : (box36647_15_gram564_right.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a681a67495a16586a4a96495649254825472548154715461542154a45242514051)) = box36647_15_gram566_run0 := by decide +kernel

private def box36647_15_gram566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram566_run0.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a681a67495a16586a4a964956492548254))).map Grid.toRows)
private def box36647_15_gram566_run8 : Option (Grid 11) := box36647_15_gram566_run8Rows.map Grid.ofRows
private theorem box36647_15_gram566_run8_eq : (box36647_15_gram566_run0.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a681a67495a16586a4a964956492548254)) = box36647_15_gram566_run8 := by decide +kernel

private def box36647_15_gram566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram566_run8.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a6))).map Grid.toRows)
private def box36647_15_gram566_run16 : Option (Grid 11) := box36647_15_gram566_run16Rows.map Grid.ofRows
private theorem box36647_15_gram566_run16_eq : (box36647_15_gram566_run8.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a6)) = box36647_15_gram566_run16 := by decide +kernel

private def box36647_15_gram566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram566_run16.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a021502172549154815471542154708374926052))).map Grid.toRows)
private def box36647_15_gram566_run24 : Option (Grid 11) := box36647_15_gram566_run24Rows.map Grid.ofRows
private theorem box36647_15_gram566_run24_eq : (box36647_15_gram566_run16.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a021502172549154815471542154708374926052)) = box36647_15_gram566_run24 := by decide +kernel

private def box36647_15_gram566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram566_run24.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a0215021))).map Grid.toRows)
private def box36647_15_gram566_run32 : Option (Grid 11) := box36647_15_gram566_run32Rows.map Grid.ofRows
private theorem box36647_15_gram566_run32_eq : (box36647_15_gram566_run24.bind (run row36647Orientation.signs 8 0xa098907598647083807390728742706190418041a0215021)) = box36647_15_gram566_run32 := by decide +kernel

private def box36647_15_gram566_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram566_run32.bind (run row36647Orientation.signs 4 0xa098907598647083))).map Grid.toRows)
private def box36647_15_gram566_run40 : Option (Grid 11) := box36647_15_gram566_run40Rows.map Grid.ofRows
private theorem box36647_15_gram566_run40_eq : (box36647_15_gram566_run32.bind (run row36647Orientation.signs 4 0xa098907598647083)) = box36647_15_gram566_run40 := by decide +kernel

private theorem box36647_15_gram566_run : box36647_15_gram564_right.bind (run row36647Orientation.signs 44 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a681a67495a16586a4a96495649254825472548154715461542154a45242514051) = box36647_15_gram566_run40 :=
  run_from_eq row36647Orientation.signs 8 36 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a681a67495a16586a4a96495649254825472548154715461542154a45242514051 box36647_15_gram566_run0_eq (run_from_eq row36647Orientation.signs 8 28 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a681a67495a16586a4a964956492548254 box36647_15_gram566_run8_eq (run_from_eq row36647Orientation.signs 8 20 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a6 box36647_15_gram566_run16_eq (run_from_eq row36647Orientation.signs 8 12 0xa098907598647083807390728742706190418041a021502172549154815471542154708374926052 box36647_15_gram566_run24_eq (run_from_eq row36647Orientation.signs 8 4 0xa098907598647083807390728742706190418041a0215021 box36647_15_gram566_run32_eq (box36647_15_gram566_run40_eq)))))

def box36647_15_gram566 : Tree 11 := .close 44 0xa098907598647083807390728742706190418041a0215021725491548154715421547083749260528742765140518041502185a682a642a681a67495a16586a4a96495649254825472548154715461542154a45242514051
private theorem box36647_15_gram566_checked : box36647_15_gram566.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram564_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram566_run (by decide +kernel)

def box36647_15_gram564 : Tree 11 := .split 10 0x5021215442a6a45242a67495a465a26595646152 4 5 (47612569446528) box36647_15_gram565 box36647_15_gram566
private theorem box36647_15_gram564_checked : box36647_15_gram564.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram563_left = true :=
  Tree.checkToFrom_split_eq box36647_15_gram564_run box36647_15_gram564_left_eq box36647_15_gram564_right_eq box36647_15_gram565_checked box36647_15_gram566_checked

private def box36647_15_gram567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram563_right.bind (run row36647Orientation.signs 8 0x82a642a6a452506142a66052502181a67495a465a265a16521659864956461546152))).map Grid.toRows)
private def box36647_15_gram567_run0 : Option (Grid 11) := box36647_15_gram567_run0Rows.map Grid.ofRows
private theorem box36647_15_gram567_run0_eq : (box36647_15_gram563_right.bind (run row36647Orientation.signs 8 0x82a642a6a452506142a66052502181a67495a465a265a16521659864956461546152)) = box36647_15_gram567_run0 := by decide +kernel

private def box36647_15_gram567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram567_run0.bind (run row36647Orientation.signs 8 0x82a642a6a452506142a66052502181a67495))).map Grid.toRows)
private def box36647_15_gram567_run8 : Option (Grid 11) := box36647_15_gram567_run8Rows.map Grid.ofRows
private theorem box36647_15_gram567_run8_eq : (box36647_15_gram567_run0.bind (run row36647Orientation.signs 8 0x82a642a6a452506142a66052502181a67495)) = box36647_15_gram567_run8 := by decide +kernel

private def box36647_15_gram567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram567_run8.bind (run row36647Orientation.signs 1 0x82a6))).map Grid.toRows)
private def box36647_15_gram567_run16 : Option (Grid 11) := box36647_15_gram567_run16Rows.map Grid.ofRows
private theorem box36647_15_gram567_run16_eq : (box36647_15_gram567_run8.bind (run row36647Orientation.signs 1 0x82a6)) = box36647_15_gram567_run16 := by decide +kernel

private theorem box36647_15_gram567_run : box36647_15_gram563_right.bind (run row36647Orientation.signs 17 0x82a642a6a452506142a66052502181a67495a465a265a16521659864956461546152) = box36647_15_gram567_run16 :=
  run_from_eq row36647Orientation.signs 8 9 0x82a642a6a452506142a66052502181a67495a465a265a16521659864956461546152 box36647_15_gram567_run0_eq (run_from_eq row36647Orientation.signs 8 1 0x82a642a6a452506142a66052502181a67495 box36647_15_gram567_run8_eq (box36647_15_gram567_run16_eq))

private def box36647_15_gram567_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram567_run16 0 0 4 5 (47612569446528) false).map Grid.toRows)
private def box36647_15_gram567_left : Option (Grid 11) := box36647_15_gram567_leftRows.map Grid.ofRows
private theorem box36647_15_gram567_left_eq : splitChild? row36647Orientation.signs box36647_15_gram567_run16 0 0 4 5 (47612569446528) false = box36647_15_gram567_left := by decide +kernel

private def box36647_15_gram567_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36647Orientation.signs box36647_15_gram567_run16 0 0 4 5 (47612569446528) true).map Grid.toRows)
private def box36647_15_gram567_right : Option (Grid 11) := box36647_15_gram567_rightRows.map Grid.ofRows
private theorem box36647_15_gram567_right_eq : splitChild? row36647Orientation.signs box36647_15_gram567_run16 0 0 4 5 (47612569446528) true = box36647_15_gram567_right := by decide +kernel

private def box36647_15_gram568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram567_left.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a96140518041502143a885a642a67495a465a16586a4956482547254915461542154a45242514051))).map Grid.toRows)
private def box36647_15_gram568_run0 : Option (Grid 11) := box36647_15_gram568_run0Rows.map Grid.ofRows
private theorem box36647_15_gram568_run0_eq : (box36647_15_gram567_left.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a96140518041502143a885a642a67495a465a16586a4956482547254915461542154a45242514051)) = box36647_15_gram568_run0 := by decide +kernel

private def box36647_15_gram568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram568_run0.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a96140518041502143a885a642a67495a465a16586a49564))).map Grid.toRows)
private def box36647_15_gram568_run8 : Option (Grid 11) := box36647_15_gram568_run8Rows.map Grid.ofRows
private theorem box36647_15_gram568_run8_eq : (box36647_15_gram568_run0.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a96140518041502143a885a642a67495a465a16586a49564)) = box36647_15_gram568_run8 := by decide +kernel

private def box36647_15_gram568_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram568_run8.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a961405180415021))).map Grid.toRows)
private def box36647_15_gram568_run16 : Option (Grid 11) := box36647_15_gram568_run16Rows.map Grid.ofRows
private theorem box36647_15_gram568_run16_eq : (box36647_15_gram568_run8.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a961405180415021)) = box36647_15_gram568_run16 := by decide +kernel

private def box36647_15_gram568_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram568_run16.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a69854765492547254915481547154))).map Grid.toRows)
private def box36647_15_gram568_run24 : Option (Grid 11) := box36647_15_gram568_run24Rows.map Grid.ofRows
private theorem box36647_15_gram568_run24_eq : (box36647_15_gram568_run16.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a69854765492547254915481547154)) = box36647_15_gram568_run24 := by decide +kernel

private def box36647_15_gram568_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram568_run24.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a9))).map Grid.toRows)
private def box36647_15_gram568_run32 : Option (Grid 11) := box36647_15_gram568_run32Rows.map Grid.ofRows
private theorem box36647_15_gram568_run32_eq : (box36647_15_gram568_run24.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a9)) = box36647_15_gram568_run32 := by decide +kernel

private def box36647_15_gram568_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram568_run32.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492))).map Grid.toRows)
private def box36647_15_gram568_run40 : Option (Grid 11) := box36647_15_gram568_run40Rows.map Grid.ofRows
private theorem box36647_15_gram568_run40_eq : (box36647_15_gram568_run32.bind (run row36647Orientation.signs 8 0xa4828230327472547432327043a842a6725470837492)) = box36647_15_gram568_run40 := by decide +kernel

private def box36647_15_gram568_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram568_run40.bind (run row36647Orientation.signs 3 0xa48282303274))).map Grid.toRows)
private def box36647_15_gram568_run48 : Option (Grid 11) := box36647_15_gram568_run48Rows.map Grid.ofRows
private theorem box36647_15_gram568_run48_eq : (box36647_15_gram568_run40.bind (run row36647Orientation.signs 3 0xa48282303274)) = box36647_15_gram568_run48 := by decide +kernel

private theorem box36647_15_gram568_run : box36647_15_gram567_left.bind (run row36647Orientation.signs 51 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a96140518041502143a885a642a67495a465a16586a4956482547254915461542154a45242514051) = box36647_15_gram568_run48 :=
  run_from_eq row36647Orientation.signs 8 43 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a96140518041502143a885a642a67495a465a16586a4956482547254915461542154a45242514051 box36647_15_gram568_run0_eq (run_from_eq row36647Orientation.signs 8 35 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a96140518041502143a885a642a67495a465a16586a49564 box36647_15_gram568_run8_eq (run_from_eq row36647Orientation.signs 8 27 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a961405180415021 box36647_15_gram568_run16_eq (run_from_eq row36647Orientation.signs 8 19 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a69854765492547254915481547154 box36647_15_gram568_run24_eq (run_from_eq row36647Orientation.signs 8 11 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a9 box36647_15_gram568_run32_eq (run_from_eq row36647Orientation.signs 8 3 0xa4828230327472547432327043a842a6725470837492 box36647_15_gram568_run40_eq (box36647_15_gram568_run48_eq))))))

def box36647_15_gram568 : Tree 11 := .close 51 0xa4828230327472547432327043a842a6725470837492a4528742a34270618041327082a981a942a698547654925472549154815471547083a45260528742a96140518041502143a885a642a67495a465a16586a4956482547254915461542154a45242514051
private theorem box36647_15_gram568_checked : box36647_15_gram568.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram567_left = true :=
  Tree.checkToFrom_close_eq box36647_15_gram568_run (by decide +kernel)

private def box36647_15_gram569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram567_right.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a681a67495a465a16586a495649254825472549154815461542154a45242514051))).map Grid.toRows)
private def box36647_15_gram569_run0 : Option (Grid 11) := box36647_15_gram569_run0Rows.map Grid.ofRows
private theorem box36647_15_gram569_run0_eq : (box36647_15_gram567_right.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a681a67495a465a16586a495649254825472549154815461542154a45242514051)) = box36647_15_gram569_run0 := by decide +kernel

private def box36647_15_gram569_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run0.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a681a67495a465a16586a4956492548254))).map Grid.toRows)
private def box36647_15_gram569_run8 : Option (Grid 11) := box36647_15_gram569_run8Rows.map Grid.ofRows
private theorem box36647_15_gram569_run8_eq : (box36647_15_gram569_run0.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a681a67495a465a16586a4956492548254)) = box36647_15_gram569_run8 := by decide +kernel

private def box36647_15_gram569_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run8.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a6))).map Grid.toRows)
private def box36647_15_gram569_run16 : Option (Grid 11) := box36647_15_gram569_run16Rows.map Grid.ofRows
private theorem box36647_15_gram569_run16_eq : (box36647_15_gram569_run8.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a6)) = box36647_15_gram569_run16 := by decide +kernel

private def box36647_15_gram569_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run16.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742))).map Grid.toRows)
private def box36647_15_gram569_run24 : Option (Grid 11) := box36647_15_gram569_run24Rows.map Grid.ofRows
private theorem box36647_15_gram569_run24_eq : (box36647_15_gram569_run16.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742)) = box36647_15_gram569_run24 := by decide +kernel

private def box36647_15_gram569_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run24.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a698547254))).map Grid.toRows)
private def box36647_15_gram569_run32 : Option (Grid 11) := box36647_15_gram569_run32Rows.map Grid.ofRows
private theorem box36647_15_gram569_run32_eq : (box36647_15_gram569_run24.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a698547254)) = box36647_15_gram569_run32 := by decide +kernel

private def box36647_15_gram569_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run32.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021))).map Grid.toRows)
private def box36647_15_gram569_run40 : Option (Grid 11) := box36647_15_gram569_run40Rows.map Grid.ofRows
private theorem box36647_15_gram569_run40_eq : (box36647_15_gram569_run32.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021)) = box36647_15_gram569_run40 := by decide +kernel

private def box36647_15_gram569_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run40.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961))).map Grid.toRows)
private def box36647_15_gram569_run48 : Option (Grid 11) := box36647_15_gram569_run48Rows.map Grid.ofRows
private theorem box36647_15_gram569_run48_eq : (box36647_15_gram569_run40.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961)) = box36647_15_gram569_run48 := by decide +kernel

private def box36647_15_gram569_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run48.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083))).map Grid.toRows)
private def box36647_15_gram569_run56 : Option (Grid 11) := box36647_15_gram569_run56Rows.map Grid.ofRows
private theorem box36647_15_gram569_run56_eq : (box36647_15_gram569_run48.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083)) = box36647_15_gram569_run56 := by decide +kernel

private def box36647_15_gram569_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run56.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a6))).map Grid.toRows)
private def box36647_15_gram569_run64 : Option (Grid 11) := box36647_15_gram569_run64Rows.map Grid.ofRows
private theorem box36647_15_gram569_run64_eq : (box36647_15_gram569_run56.bind (run row36647Orientation.signs 8 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a6)) = box36647_15_gram569_run64 := by decide +kernel

private def box36647_15_gram569_run72Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run64.bind (run row36647Orientation.signs 8 0x9075957470835083857380739072874253427432706180415021))).map Grid.toRows)
private def box36647_15_gram569_run72 : Option (Grid 11) := box36647_15_gram569_run72Rows.map Grid.ofRows
private theorem box36647_15_gram569_run72_eq : (box36647_15_gram569_run64.bind (run row36647Orientation.signs 8 0x9075957470835083857380739072874253427432706180415021)) = box36647_15_gram569_run72 := by decide +kernel

private def box36647_15_gram569_run80Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36647_15_gram569_run72.bind (run row36647Orientation.signs 5 0x90759574708350838573))).map Grid.toRows)
private def box36647_15_gram569_run80 : Option (Grid 11) := box36647_15_gram569_run80Rows.map Grid.ofRows
private theorem box36647_15_gram569_run80_eq : (box36647_15_gram569_run72.bind (run row36647Orientation.signs 5 0x90759574708350838573)) = box36647_15_gram569_run80 := by decide +kernel

private theorem box36647_15_gram569_run : box36647_15_gram567_right.bind (run row36647Orientation.signs 85 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a681a67495a465a16586a495649254825472549154815461542154a45242514051) = box36647_15_gram569_run80 :=
  run_from_eq row36647Orientation.signs 8 77 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a681a67495a465a16586a495649254825472549154815461542154a45242514051 box36647_15_gram569_run0_eq (run_from_eq row36647Orientation.signs 8 69 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a681a67495a465a16586a4956492548254 box36647_15_gram569_run8_eq (run_from_eq row36647Orientation.signs 8 61 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a6 box36647_15_gram569_run16_eq (run_from_eq row36647Orientation.signs 8 53 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742 box36647_15_gram569_run24_eq (run_from_eq row36647Orientation.signs 8 45 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a698547254 box36647_15_gram569_run32_eq (run_from_eq row36647Orientation.signs 8 37 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021 box36647_15_gram569_run40_eq (run_from_eq row36647Orientation.signs 8 29 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961 box36647_15_gram569_run48_eq (run_from_eq row36647Orientation.signs 8 21 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083 box36647_15_gram569_run56_eq (run_from_eq row36647Orientation.signs 8 13 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a6 box36647_15_gram569_run64_eq (run_from_eq row36647Orientation.signs 8 5 0x9075957470835083857380739072874253427432706180415021 box36647_15_gram569_run72_eq (box36647_15_gram569_run80_eq))))))))))

def box36647_15_gram569 : Tree 11 := .close 85 0x90759574708350838573807390728742534274327061804150213270823085a981a943a890a8539742a632749854935492547254715421547083a45260528742a3425342743290a1a961a06170615061765140518041a0215021327085a982a981a943a842a69854725491547154215470837492a45260528742a342a96140518041502143a885a642a681a67495a465a16586a495649254825472549154815461542154a45242514051
private theorem box36647_15_gram569_checked : box36647_15_gram569.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram567_right = true :=
  Tree.checkToFrom_close_eq box36647_15_gram569_run (by decide +kernel)

def box36647_15_gram567 : Tree 11 := .split 17 0x82a642a6a452506142a66052502181a67495a465a265a16521659864956461546152 4 5 (47612569446528) box36647_15_gram568 box36647_15_gram569
private theorem box36647_15_gram567_checked : box36647_15_gram567.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram563_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram567_run box36647_15_gram567_left_eq box36647_15_gram567_right_eq box36647_15_gram568_checked box36647_15_gram569_checked

def box36647_15_gram563 : Tree 11 := .split 7 0x9072a05250614251615221a66194 5 6 (115145091884018) box36647_15_gram564 box36647_15_gram567
private theorem box36647_15_gram563_checked : box36647_15_gram563.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram547_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram563_run box36647_15_gram563_left_eq box36647_15_gram563_right_eq box36647_15_gram564_checked box36647_15_gram567_checked

def box36647_15_gram547 : Tree 11 := .split 2 0x91549564 4 6 (-188816934543098) box36647_15_gram548 box36647_15_gram563
theorem box36647_15_gram547_checked : box36647_15_gram547.checkToFrom row36647Orientation.signs (fun _ => false) box36647_15_gram529_right = true :=
  Tree.checkToFrom_split_eq box36647_15_gram547_run box36647_15_gram547_left_eq box36647_15_gram547_right_eq box36647_15_gram548_checked box36647_15_gram563_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
