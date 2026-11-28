module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36653Box07.Bounds

/-! # Gram checks for row 36653 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box36653_7_gram464_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram412_right.bind (run row36653Orientation.signs 8 0x4083405143805410408340514380541060834083))).map Grid.toRows)
private def box36653_7_gram464_run0 : Option (Grid 11) := box36653_7_gram464_run0Rows.map Grid.ofRows
private theorem box36653_7_gram464_run0_eq : (box36653_7_gram412_right.bind (run row36653Orientation.signs 8 0x4083405143805410408340514380541060834083)) = box36653_7_gram464_run0 := by decide +kernel

private def box36653_7_gram464_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram464_run0.bind (run row36653Orientation.signs 2 0x40834051))).map Grid.toRows)
private def box36653_7_gram464_run8 : Option (Grid 11) := box36653_7_gram464_run8Rows.map Grid.ofRows
private theorem box36653_7_gram464_run8_eq : (box36653_7_gram464_run0.bind (run row36653Orientation.signs 2 0x40834051)) = box36653_7_gram464_run8 := by decide +kernel

private theorem box36653_7_gram464_run : box36653_7_gram412_right.bind (run row36653Orientation.signs 10 0x4083405143805410408340514380541060834083) = box36653_7_gram464_run8 :=
  run_from_eq row36653Orientation.signs 8 2 0x4083405143805410408340514380541060834083 box36653_7_gram464_run0_eq (box36653_7_gram464_run8_eq)

private def box36653_7_gram464_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram464_run8 0 0 5 8 (-45600282120600) false).map Grid.toRows)
private def box36653_7_gram464_left : Option (Grid 11) := box36653_7_gram464_leftRows.map Grid.ofRows
private theorem box36653_7_gram464_left_eq : splitChild? row36653Orientation.signs box36653_7_gram464_run8 0 0 5 8 (-45600282120600) false = box36653_7_gram464_left := by decide +kernel

private def box36653_7_gram464_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram464_run8 0 0 5 8 (-45600282120600) true).map Grid.toRows)
private def box36653_7_gram464_right : Option (Grid 11) := box36653_7_gram464_rightRows.map Grid.ofRows
private theorem box36653_7_gram464_right_eq : splitChild? row36653Orientation.signs box36653_7_gram464_run8 0 0 5 8 (-45600282120600) true = box36653_7_gram464_right := by decide +kernel

private theorem box36653_7_gram465_run : box36653_7_gram464_left.bind (run row36653Orientation.signs 0 0x0) = box36653_7_gram464_left :=
  run_from_zero row36653Orientation.signs 0 box36653_7_gram464_left

private def box36653_7_gram465_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram464_left 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram465_left : Option (Grid 11) := box36653_7_gram465_leftRows.map Grid.ofRows
private theorem box36653_7_gram465_left_eq : splitChild? row36653Orientation.signs box36653_7_gram464_left 0 0 0 5 (172313925735362) false = box36653_7_gram465_left := by decide +kernel

private def box36653_7_gram465_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram464_left 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram465_right : Option (Grid 11) := box36653_7_gram465_rightRows.map Grid.ofRows
private theorem box36653_7_gram465_right_eq : splitChild? row36653Orientation.signs box36653_7_gram464_left 0 0 0 5 (172313925735362) true = box36653_7_gram465_right := by decide +kernel

private def box36653_7_gram466_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram465_left.bind (run row36653Orientation.signs 5 0x53a8a384534053205410))).map Grid.toRows)
private def box36653_7_gram466_run0 : Option (Grid 11) := box36653_7_gram466_run0Rows.map Grid.ofRows
private theorem box36653_7_gram466_run0_eq : (box36653_7_gram465_left.bind (run row36653Orientation.signs 5 0x53a8a384534053205410)) = box36653_7_gram466_run0 := by decide +kernel

private theorem box36653_7_gram466_run : box36653_7_gram465_left.bind (run row36653Orientation.signs 5 0x53a8a384534053205410) = box36653_7_gram466_run0 :=
  box36653_7_gram466_run0_eq

private def box36653_7_gram466_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram466_run0 0 0 0 8 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram466_left : Option (Grid 11) := box36653_7_gram466_leftRows.map Grid.ofRows
private theorem box36653_7_gram466_left_eq : splitChild? row36653Orientation.signs box36653_7_gram466_run0 0 0 0 8 (172313925735362) false = box36653_7_gram466_left := by decide +kernel

private def box36653_7_gram466_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram466_run0 0 0 0 8 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram466_right : Option (Grid 11) := box36653_7_gram466_rightRows.map Grid.ofRows
private theorem box36653_7_gram466_right_eq : splitChild? row36653Orientation.signs box36653_7_gram466_run0 0 0 0 8 (172313925735362) true = box36653_7_gram466_right := by decide +kernel

private def box36653_7_gram467_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram466_left.bind (run row36653Orientation.signs 8 0x105454634063605240515360436065205410406360524051652053a8a3546543605243805340541053a8a354408365434380))).map Grid.toRows)
private def box36653_7_gram467_run0 : Option (Grid 11) := box36653_7_gram467_run0Rows.map Grid.ofRows
private theorem box36653_7_gram467_run0_eq : (box36653_7_gram466_left.bind (run row36653Orientation.signs 8 0x105454634063605240515360436065205410406360524051652053a8a3546543605243805340541053a8a354408365434380)) = box36653_7_gram467_run0 := by decide +kernel

private def box36653_7_gram467_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram467_run0.bind (run row36653Orientation.signs 8 0x105454634063605240515360436065205410406360524051652053a8a35465436052))).map Grid.toRows)
private def box36653_7_gram467_run8 : Option (Grid 11) := box36653_7_gram467_run8Rows.map Grid.ofRows
private theorem box36653_7_gram467_run8_eq : (box36653_7_gram467_run0.bind (run row36653Orientation.signs 8 0x105454634063605240515360436065205410406360524051652053a8a35465436052)) = box36653_7_gram467_run8 := by decide +kernel

private def box36653_7_gram467_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram467_run8.bind (run row36653Orientation.signs 8 0x105454634063605240515360436065205410))).map Grid.toRows)
private def box36653_7_gram467_run16 : Option (Grid 11) := box36653_7_gram467_run16Rows.map Grid.ofRows
private theorem box36653_7_gram467_run16_eq : (box36653_7_gram467_run8.bind (run row36653Orientation.signs 8 0x105454634063605240515360436065205410)) = box36653_7_gram467_run16 := by decide +kernel

private def box36653_7_gram467_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram467_run16.bind (run row36653Orientation.signs 1 0x1054))).map Grid.toRows)
private def box36653_7_gram467_run24 : Option (Grid 11) := box36653_7_gram467_run24Rows.map Grid.ofRows
private theorem box36653_7_gram467_run24_eq : (box36653_7_gram467_run16.bind (run row36653Orientation.signs 1 0x1054)) = box36653_7_gram467_run24 := by decide +kernel

private theorem box36653_7_gram467_run : box36653_7_gram466_left.bind (run row36653Orientation.signs 25 0x105454634063605240515360436065205410406360524051652053a8a3546543605243805340541053a8a354408365434380) = box36653_7_gram467_run24 :=
  run_from_eq row36653Orientation.signs 8 17 0x105454634063605240515360436065205410406360524051652053a8a3546543605243805340541053a8a354408365434380 box36653_7_gram467_run0_eq (run_from_eq row36653Orientation.signs 8 9 0x105454634063605240515360436065205410406360524051652053a8a35465436052 box36653_7_gram467_run8_eq (run_from_eq row36653Orientation.signs 8 1 0x105454634063605240515360436065205410 box36653_7_gram467_run16_eq (box36653_7_gram467_run24_eq)))

def box36653_7_gram467 : Tree 11 := .close 25 0x105454634063605240515360436065205410406360524051652053a8a3546543605243805340541053a8a354408365434380
private theorem box36653_7_gram467_checked : box36653_7_gram467.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram466_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram467_run (by decide +kernel)

private def box36653_7_gram468_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram466_right.bind (run row36653Orientation.signs 8 0x5431436031606130546361436052536043606430652053a86184a3546483406360526580438031808130))).map Grid.toRows)
private def box36653_7_gram468_run0 : Option (Grid 11) := box36653_7_gram468_run0Rows.map Grid.ofRows
private theorem box36653_7_gram468_run0_eq : (box36653_7_gram466_right.bind (run row36653Orientation.signs 8 0x5431436031606130546361436052536043606430652053a86184a3546483406360526580438031808130)) = box36653_7_gram468_run0 := by decide +kernel

private def box36653_7_gram468_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram468_run0.bind (run row36653Orientation.signs 8 0x5431436031606130546361436052536043606430652053a86184))).map Grid.toRows)
private def box36653_7_gram468_run8 : Option (Grid 11) := box36653_7_gram468_run8Rows.map Grid.ofRows
private theorem box36653_7_gram468_run8_eq : (box36653_7_gram468_run0.bind (run row36653Orientation.signs 8 0x5431436031606130546361436052536043606430652053a86184)) = box36653_7_gram468_run8 := by decide +kernel

private def box36653_7_gram468_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram468_run8.bind (run row36653Orientation.signs 5 0x54314360316061305463))).map Grid.toRows)
private def box36653_7_gram468_run16 : Option (Grid 11) := box36653_7_gram468_run16Rows.map Grid.ofRows
private theorem box36653_7_gram468_run16_eq : (box36653_7_gram468_run8.bind (run row36653Orientation.signs 5 0x54314360316061305463)) = box36653_7_gram468_run16 := by decide +kernel

private theorem box36653_7_gram468_run : box36653_7_gram466_right.bind (run row36653Orientation.signs 21 0x5431436031606130546361436052536043606430652053a86184a3546483406360526580438031808130) = box36653_7_gram468_run16 :=
  run_from_eq row36653Orientation.signs 8 13 0x5431436031606130546361436052536043606430652053a86184a3546483406360526580438031808130 box36653_7_gram468_run0_eq (run_from_eq row36653Orientation.signs 8 5 0x5431436031606130546361436052536043606430652053a86184 box36653_7_gram468_run8_eq (box36653_7_gram468_run16_eq))

def box36653_7_gram468 : Tree 11 := .close 21 0x5431436031606130546361436052536043606430652053a86184a3546483406360526580438031808130
private theorem box36653_7_gram468_checked : box36653_7_gram468.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram466_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram468_run (by decide +kernel)

def box36653_7_gram466 : Tree 11 := .split 5 0x53a8a384534053205410 0 8 (172313925735362) box36653_7_gram467 box36653_7_gram468
private theorem box36653_7_gram466_checked : box36653_7_gram466.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram465_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram466_run box36653_7_gram466_left_eq box36653_7_gram466_right_eq box36653_7_gram467_checked box36653_7_gram468_checked

private def box36653_7_gram469_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram465_right.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380a340a054408340514380652061205410a0846052405165802150652053205410))).map Grid.toRows)
private def box36653_7_gram469_run0 : Option (Grid 11) := box36653_7_gram469_run0Rows.map Grid.ofRows
private theorem box36653_7_gram469_run0_eq : (box36653_7_gram465_right.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380a340a054408340514380652061205410a0846052405165802150652053205410)) = box36653_7_gram469_run0 := by decide +kernel

private def box36653_7_gram469_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram469_run0.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380a340a054408340514380652061205410))).map Grid.toRows)
private def box36653_7_gram469_run8 : Option (Grid 11) := box36653_7_gram469_run8Rows.map Grid.ofRows
private theorem box36653_7_gram469_run8_eq : (box36653_7_gram469_run0.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380a340a054408340514380652061205410)) = box36653_7_gram469_run8 := by decide +kernel

private def box36653_7_gram469_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram469_run8.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380))).map Grid.toRows)
private def box36653_7_gram469_run16 : Option (Grid 11) := box36653_7_gram469_run16Rows.map Grid.ofRows
private theorem box36653_7_gram469_run16_eq : (box36653_7_gram469_run8.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380)) = box36653_7_gram469_run16 := by decide +kernel

private def box36653_7_gram469_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram469_run16.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052))).map Grid.toRows)
private def box36653_7_gram469_run24 : Option (Grid 11) := box36653_7_gram469_run24Rows.map Grid.ofRows
private theorem box36653_7_gram469_run24_eq : (box36653_7_gram469_run16.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052)) = box36653_7_gram469_run24 := by decide +kernel

private def box36653_7_gram469_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram469_run24.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a3545463406364536143605240514380316065205410406360526584618464536543))).map Grid.toRows)
private def box36653_7_gram469_run32 : Option (Grid 11) := box36653_7_gram469_run32Rows.map Grid.ofRows
private theorem box36653_7_gram469_run32_eq : (box36653_7_gram469_run24.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a3545463406364536143605240514380316065205410406360526584618464536543)) = box36653_7_gram469_run32 := by decide +kernel

private def box36653_7_gram469_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram469_run32.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160))).map Grid.toRows)
private def box36653_7_gram469_run40 : Option (Grid 11) := box36653_7_gram469_run40Rows.map Grid.ofRows
private theorem box36653_7_gram469_run40_eq : (box36653_7_gram469_run32.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a35454634063645361436052405143803160)) = box36653_7_gram469_run40 := by decide +kernel

private def box36653_7_gram469_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram469_run40.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a354))).map Grid.toRows)
private def box36653_7_gram469_run48 : Option (Grid 11) := box36653_7_gram469_run48Rows.map Grid.ofRows
private theorem box36653_7_gram469_run48_eq : (box36653_7_gram469_run40.bind (run row36653Orientation.signs 8 0x543143603160534053a854866584a354)) = box36653_7_gram469_run48 := by decide +kernel

private theorem box36653_7_gram469_run : box36653_7_gram465_right.bind (run row36653Orientation.signs 56 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380a340a054408340514380652061205410a0846052405165802150652053205410) = box36653_7_gram469_run48 :=
  run_from_eq row36653Orientation.signs 8 48 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380a340a054408340514380652061205410a0846052405165802150652053205410 box36653_7_gram469_run0_eq (run_from_eq row36653Orientation.signs 8 40 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380a340a054408340514380652061205410 box36653_7_gram469_run8_eq (run_from_eq row36653Orientation.signs 8 32 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380 box36653_7_gram469_run16_eq (run_from_eq row36653Orientation.signs 8 24 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052 box36653_7_gram469_run24_eq (run_from_eq row36653Orientation.signs 8 16 0x543143603160534053a854866584a3545463406364536143605240514380316065205410406360526584618464536543 box36653_7_gram469_run32_eq (run_from_eq row36653Orientation.signs 8 8 0x543143603160534053a854866584a35454634063645361436052405143803160 box36653_7_gram469_run40_eq (box36653_7_gram469_run48_eq))))))

def box36653_7_gram469 : Tree 11 := .close 56 0x543143603160534053a854866584a35454634063645361436052405143803160652054104063605265846184645365434380536081406520541053a8a3546052405153606520541053a8408360524380a340a054408340514380652061205410a0846052405165802150652053205410
private theorem box36653_7_gram469_checked : box36653_7_gram469.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram465_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram469_run (by decide +kernel)

def box36653_7_gram465 : Tree 11 := .split 0 0x0 0 5 (172313925735362) box36653_7_gram466 box36653_7_gram469
private theorem box36653_7_gram465_checked : box36653_7_gram465.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram464_left = true :=
  Tree.checkToFrom_split_eq box36653_7_gram465_run box36653_7_gram465_left_eq box36653_7_gram465_right_eq box36653_7_gram466_checked box36653_7_gram469_checked

private def box36653_7_gram470_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram464_right.bind (run row36653Orientation.signs 1 0x53a8))).map Grid.toRows)
private def box36653_7_gram470_run0 : Option (Grid 11) := box36653_7_gram470_run0Rows.map Grid.ofRows
private theorem box36653_7_gram470_run0_eq : (box36653_7_gram464_right.bind (run row36653Orientation.signs 1 0x53a8)) = box36653_7_gram470_run0 := by decide +kernel

private theorem box36653_7_gram470_run : box36653_7_gram464_right.bind (run row36653Orientation.signs 1 0x53a8) = box36653_7_gram470_run0 :=
  box36653_7_gram470_run0_eq

private def box36653_7_gram470_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram470_run0 0 0 0 5 (172313925735362) false).map Grid.toRows)
private def box36653_7_gram470_left : Option (Grid 11) := box36653_7_gram470_leftRows.map Grid.ofRows
private theorem box36653_7_gram470_left_eq : splitChild? row36653Orientation.signs box36653_7_gram470_run0 0 0 0 5 (172313925735362) false = box36653_7_gram470_left := by decide +kernel

private def box36653_7_gram470_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36653Orientation.signs box36653_7_gram470_run0 0 0 0 5 (172313925735362) true).map Grid.toRows)
private def box36653_7_gram470_right : Option (Grid 11) := box36653_7_gram470_rightRows.map Grid.ofRows
private theorem box36653_7_gram470_right_eq : splitChild? row36653Orientation.signs box36653_7_gram470_run0 0 0 0 5 (172313925735362) true = box36653_7_gram470_right := by decide +kernel

private def box36653_7_gram471_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram470_left.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a46584a354406360524051536064306520541065844063605264306520438565846483605254104385408365436582534054108210438540512150534053205410))).map Grid.toRows)
private def box36653_7_gram471_run0 : Option (Grid 11) := box36653_7_gram471_run0Rows.map Grid.ofRows
private theorem box36653_7_gram471_run0_eq : (box36653_7_gram470_left.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a46584a354406360524051536064306520541065844063605264306520438565846483605254104385408365436582534054108210438540512150534053205410)) = box36653_7_gram471_run0 := by decide +kernel

private def box36653_7_gram471_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram471_run0.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a46584a3544063605240515360643065205410658440636052643065204385658464836052541043854083654365825340))).map Grid.toRows)
private def box36653_7_gram471_run8 : Option (Grid 11) := box36653_7_gram471_run8Rows.map Grid.ofRows
private theorem box36653_7_gram471_run8_eq : (box36653_7_gram471_run0.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a46584a3544063605240515360643065205410658440636052643065204385658464836052541043854083654365825340)) = box36653_7_gram471_run8 := by decide +kernel

private def box36653_7_gram471_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram471_run8.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a46584a35440636052405153606430652054106584406360526430652043856584))).map Grid.toRows)
private def box36653_7_gram471_run16 : Option (Grid 11) := box36653_7_gram471_run16Rows.map Grid.ofRows
private theorem box36653_7_gram471_run16_eq : (box36653_7_gram471_run8.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a46584a35440636052405153606430652054106584406360526430652043856584)) = box36653_7_gram471_run16 := by decide +kernel

private def box36653_7_gram471_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram471_run16.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a46584a354406360524051536064306520))).map Grid.toRows)
private def box36653_7_gram471_run24 : Option (Grid 11) := box36653_7_gram471_run24Rows.map Grid.ofRows
private theorem box36653_7_gram471_run24_eq : (box36653_7_gram471_run16.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a46584a354406360524051536064306520)) = box36653_7_gram471_run24 := by decide +kernel

private def box36653_7_gram471_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram471_run24.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a4))).map Grid.toRows)
private def box36653_7_gram471_run32 : Option (Grid 11) := box36653_7_gram471_run32Rows.map Grid.ofRows
private theorem box36653_7_gram471_run32_eq : (box36653_7_gram471_run24.bind (run row36653Orientation.signs 8 0x10545463406360524051536065205410438553a4)) = box36653_7_gram471_run32 := by decide +kernel

private def box36653_7_gram471_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram471_run32.bind (run row36653Orientation.signs 2 0x10545463))).map Grid.toRows)
private def box36653_7_gram471_run40 : Option (Grid 11) := box36653_7_gram471_run40Rows.map Grid.ofRows
private theorem box36653_7_gram471_run40_eq : (box36653_7_gram471_run32.bind (run row36653Orientation.signs 2 0x10545463)) = box36653_7_gram471_run40 := by decide +kernel

private theorem box36653_7_gram471_run : box36653_7_gram470_left.bind (run row36653Orientation.signs 42 0x10545463406360524051536065205410438553a46584a354406360524051536064306520541065844063605264306520438565846483605254104385408365436582534054108210438540512150534053205410) = box36653_7_gram471_run40 :=
  run_from_eq row36653Orientation.signs 8 34 0x10545463406360524051536065205410438553a46584a354406360524051536064306520541065844063605264306520438565846483605254104385408365436582534054108210438540512150534053205410 box36653_7_gram471_run0_eq (run_from_eq row36653Orientation.signs 8 26 0x10545463406360524051536065205410438553a46584a3544063605240515360643065205410658440636052643065204385658464836052541043854083654365825340 box36653_7_gram471_run8_eq (run_from_eq row36653Orientation.signs 8 18 0x10545463406360524051536065205410438553a46584a35440636052405153606430652054106584406360526430652043856584 box36653_7_gram471_run16_eq (run_from_eq row36653Orientation.signs 8 10 0x10545463406360524051536065205410438553a46584a354406360524051536064306520 box36653_7_gram471_run24_eq (run_from_eq row36653Orientation.signs 8 2 0x10545463406360524051536065205410438553a4 box36653_7_gram471_run32_eq (box36653_7_gram471_run40_eq)))))

def box36653_7_gram471 : Tree 11 := .close 42 0x10545463406360524051536065205410438553a46584a354406360524051536064306520541065844063605264306520438565846483605254104385408365436582534054108210438540512150534053205410
private theorem box36653_7_gram471_checked : box36653_7_gram471.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram470_left = true :=
  Tree.checkToFrom_close_eq box36653_7_gram471_run (by decide +kernel)

private def box36653_7_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram470_right.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a354406364536052405153408140541043856584408364536543541043854051534054104385405121505340652053205410))).map Grid.toRows)
private def box36653_7_gram472_run0 : Option (Grid 11) := box36653_7_gram472_run0Rows.map Grid.ofRows
private theorem box36653_7_gram472_run0_eq : (box36653_7_gram470_right.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a354406364536052405153408140541043856584408364536543541043854051534054104385405121505340652053205410)) = box36653_7_gram472_run0 := by decide +kernel

private def box36653_7_gram472_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram472_run0.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a3544063645360524051534081405410438565844083645365435410438540515340))).map Grid.toRows)
private def box36653_7_gram472_run8 : Option (Grid 11) := box36653_7_gram472_run8Rows.map Grid.ofRows
private theorem box36653_7_gram472_run8_eq : (box36653_7_gram472_run0.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a3544063645360524051534081405410438565844083645365435410438540515340)) = box36653_7_gram472_run8 := by decide +kernel

private def box36653_7_gram472_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram472_run8.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a35440636453605240515340814054104385))).map Grid.toRows)
private def box36653_7_gram472_run16 : Option (Grid 11) := box36653_7_gram472_run16Rows.map Grid.ofRows
private theorem box36653_7_gram472_run16_eq : (box36653_7_gram472_run8.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a35440636453605240515340814054104385)) = box36653_7_gram472_run16 := by decide +kernel

private def box36653_7_gram472_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram472_run16.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a354))).map Grid.toRows)
private def box36653_7_gram472_run24 : Option (Grid 11) := box36653_7_gram472_run24Rows.map Grid.ofRows
private theorem box36653_7_gram472_run24_eq : (box36653_7_gram472_run16.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a354)) = box36653_7_gram472_run24 := by decide +kernel

private def box36653_7_gram472_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram472_run24.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430))).map Grid.toRows)
private def box36653_7_gram472_run32 : Option (Grid 11) := box36653_7_gram472_run32Rows.map Grid.ofRows
private theorem box36653_7_gram472_run32_eq : (box36653_7_gram472_run24.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a4658464536143605240515360436031406430)) = box36653_7_gram472_run32 := by decide +kernel

private def box36653_7_gram472_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36653_7_gram472_run32.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a46584))).map Grid.toRows)
private def box36653_7_gram472_run40 : Option (Grid 11) := box36653_7_gram472_run40Rows.map Grid.ofRows
private theorem box36653_7_gram472_run40_eq : (box36653_7_gram472_run32.bind (run row36653Orientation.signs 8 0x54315360436031606520548653a46584)) = box36653_7_gram472_run40 := by decide +kernel

private theorem box36653_7_gram472_run : box36653_7_gram470_right.bind (run row36653Orientation.signs 48 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a354406364536052405153408140541043856584408364536543541043854051534054104385405121505340652053205410) = box36653_7_gram472_run40 :=
  run_from_eq row36653Orientation.signs 8 40 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a354406364536052405153408140541043856584408364536543541043854051534054104385405121505340652053205410 box36653_7_gram472_run0_eq (run_from_eq row36653Orientation.signs 8 32 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a3544063645360524051534081405410438565844083645365435410438540515340 box36653_7_gram472_run8_eq (run_from_eq row36653Orientation.signs 8 24 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a35440636453605240515340814054104385 box36653_7_gram472_run16_eq (run_from_eq row36653Orientation.signs 8 16 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a354 box36653_7_gram472_run24_eq (run_from_eq row36653Orientation.signs 8 8 0x54315360436031606520548653a4658464536143605240515360436031406430 box36653_7_gram472_run32_eq (box36653_7_gram472_run40_eq)))))

def box36653_7_gram472 : Tree 11 := .close 48 0x54315360436031606520548653a4658464536143605240515360436031406430652061205410438553a465846184a354406364536052405153408140541043856584408364536543541043854051534054104385405121505340652053205410
private theorem box36653_7_gram472_checked : box36653_7_gram472.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram470_right = true :=
  Tree.checkToFrom_close_eq box36653_7_gram472_run (by decide +kernel)

def box36653_7_gram470 : Tree 11 := .split 1 0x53a8 0 5 (172313925735362) box36653_7_gram471 box36653_7_gram472
private theorem box36653_7_gram470_checked : box36653_7_gram470.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram464_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram470_run box36653_7_gram470_left_eq box36653_7_gram470_right_eq box36653_7_gram471_checked box36653_7_gram472_checked

def box36653_7_gram464 : Tree 11 := .split 10 0x4083405143805410408340514380541060834083 5 8 (-45600282120600) box36653_7_gram465 box36653_7_gram470
theorem box36653_7_gram464_checked : box36653_7_gram464.checkToFrom row36653Orientation.signs (fun _ => false) box36653_7_gram412_right = true :=
  Tree.checkToFrom_split_eq box36653_7_gram464_run box36653_7_gram464_left_eq box36653_7_gram464_right_eq box36653_7_gram465_checked box36653_7_gram470_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
