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
private theorem box17503_4_gram177_run : box17503_4_gram176_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram176_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram176_left

private def box17503_4_gram177_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram176_left 0 0 8 10 (-119471492268052) false).map Grid.toRows)
private def box17503_4_gram177_left : Option (Grid 11) := box17503_4_gram177_leftRows.map Grid.ofRows
private theorem box17503_4_gram177_left_eq : splitChild? row17503Orientation.signs box17503_4_gram176_left 0 0 8 10 (-119471492268052) false = box17503_4_gram177_left := by decide +kernel

private def box17503_4_gram177_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram176_left 0 0 8 10 (-119471492268052) true).map Grid.toRows)
private def box17503_4_gram177_right : Option (Grid 11) := box17503_4_gram177_rightRows.map Grid.ofRows
private theorem box17503_4_gram177_right_eq : splitChild? row17503Orientation.signs box17503_4_gram176_left 0 0 8 10 (-119471492268052) true = box17503_4_gram177_right := by decide +kernel

private def box17503_4_gram178_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram177_left.bind (run row17503Orientation.signs 3 0x75a882a5a285))).map Grid.toRows)
private def box17503_4_gram178_run0 : Option (Grid 11) := box17503_4_gram178_run0Rows.map Grid.ofRows
private theorem box17503_4_gram178_run0_eq : (box17503_4_gram177_left.bind (run row17503Orientation.signs 3 0x75a882a5a285)) = box17503_4_gram178_run0 := by decide +kernel

private theorem box17503_4_gram178_run : box17503_4_gram177_left.bind (run row17503Orientation.signs 3 0x75a882a5a285) = box17503_4_gram178_run0 :=
  box17503_4_gram178_run0_eq

private def box17503_4_gram178_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram178_run0 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram178_left : Option (Grid 11) := box17503_4_gram178_leftRows.map Grid.ofRows
private theorem box17503_4_gram178_left_eq : splitChild? row17503Orientation.signs box17503_4_gram178_run0 0 0 1 8 (171556306646228) false = box17503_4_gram178_left := by decide +kernel

private def box17503_4_gram178_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram178_run0 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram178_right : Option (Grid 11) := box17503_4_gram178_rightRows.map Grid.ofRows
private theorem box17503_4_gram178_right_eq : splitChild? row17503Orientation.signs box17503_4_gram178_run0 0 0 1 8 (171556306646228) true = box17503_4_gram178_right := by decide +kernel

private def box17503_4_gram179_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram178_left.bind (run row17503Orientation.signs 4 0x4031438184a18031))).map Grid.toRows)
private def box17503_4_gram179_run0 : Option (Grid 11) := box17503_4_gram179_run0Rows.map Grid.ofRows
private theorem box17503_4_gram179_run0_eq : (box17503_4_gram178_left.bind (run row17503Orientation.signs 4 0x4031438184a18031)) = box17503_4_gram179_run0 := by decide +kernel

private theorem box17503_4_gram179_run : box17503_4_gram178_left.bind (run row17503Orientation.signs 4 0x4031438184a18031) = box17503_4_gram179_run0 :=
  box17503_4_gram179_run0_eq

private def box17503_4_gram179_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram179_run0 0 0 1 10 (55391853107820) false).map Grid.toRows)
private def box17503_4_gram179_left : Option (Grid 11) := box17503_4_gram179_leftRows.map Grid.ofRows
private theorem box17503_4_gram179_left_eq : splitChild? row17503Orientation.signs box17503_4_gram179_run0 0 0 1 10 (55391853107820) false = box17503_4_gram179_left := by decide +kernel

private def box17503_4_gram179_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram179_run0 0 0 1 10 (55391853107820) true).map Grid.toRows)
private def box17503_4_gram179_right : Option (Grid 11) := box17503_4_gram179_rightRows.map Grid.ofRows
private theorem box17503_4_gram179_right_eq : splitChild? row17503Orientation.signs box17503_4_gram179_run0 0 0 1 10 (55391853107820) true = box17503_4_gram179_right := by decide +kernel

private def box17503_4_gram180_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram179_left.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a197817481a25151a8518787a175a1512051a850a89384918487a384a1a381a081a041))).map Grid.toRows)
private def box17503_4_gram180_run0 : Option (Grid 11) := box17503_4_gram180_run0Rows.map Grid.ofRows
private theorem box17503_4_gram180_run0_eq : (box17503_4_gram179_left.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a197817481a25151a8518787a175a1512051a850a89384918487a384a1a381a081a041)) = box17503_4_gram180_run0 := by decide +kernel

private def box17503_4_gram180_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram180_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a197817481a25151a8518787a175a1512051a8))).map Grid.toRows)
private def box17503_4_gram180_run8 : Option (Grid 11) := box17503_4_gram180_run8Rows.map Grid.ofRows
private theorem box17503_4_gram180_run8_eq : (box17503_4_gram180_run0.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a197817481a25151a8518787a175a1512051a8)) = box17503_4_gram180_run8 := by decide +kernel

private def box17503_4_gram180_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram180_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a19781))).map Grid.toRows)
private def box17503_4_gram180_run16 : Option (Grid 11) := box17503_4_gram180_run16Rows.map Grid.ofRows
private theorem box17503_4_gram180_run16_eq : (box17503_4_gram180_run8.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a19781)) = box17503_4_gram180_run16 := by decide +kernel

private def box17503_4_gram180_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram180_run16.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a94298))).map Grid.toRows)
private def box17503_4_gram180_run24 : Option (Grid 11) := box17503_4_gram180_run24Rows.map Grid.ofRows
private theorem box17503_4_gram180_run24_eq : (box17503_4_gram180_run16.bind (run row17503Orientation.signs 8 0x9183934242a1a25142512130321021a94298)) = box17503_4_gram180_run24 := by decide +kernel

private def box17503_4_gram180_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram180_run24.bind (run row17503Orientation.signs 1 0x9183))).map Grid.toRows)
private def box17503_4_gram180_run32 : Option (Grid 11) := box17503_4_gram180_run32Rows.map Grid.ofRows
private theorem box17503_4_gram180_run32_eq : (box17503_4_gram180_run24.bind (run row17503Orientation.signs 1 0x9183)) = box17503_4_gram180_run32 := by decide +kernel

private theorem box17503_4_gram180_run : box17503_4_gram179_left.bind (run row17503Orientation.signs 33 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a197817481a25151a8518787a175a1512051a850a89384918487a384a1a381a081a041) = box17503_4_gram180_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a197817481a25151a8518787a175a1512051a850a89384918487a384a1a381a081a041 box17503_4_gram180_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a197817481a25151a8518787a175a1512051a8 box17503_4_gram180_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a19781 box17503_4_gram180_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x9183934242a1a25142512130321021a94298 box17503_4_gram180_run24_eq (box17503_4_gram180_run32_eq))))

def box17503_4_gram180 : Tree 11 := .close 33 0x9183934242a1a25142512130321021a9429851879276a97475a174a154a172a197817481a25151a8518787a175a1512051a850a89384918487a384a1a381a081a041
private theorem box17503_4_gram180_checked : box17503_4_gram180.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram179_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram180_run (by decide +kernel)

private def box17503_4_gram181_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram179_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a081a0414031438151a884a1))).map Grid.toRows)
private def box17503_4_gram181_run0 : Option (Grid 11) := box17503_4_gram181_run0Rows.map Grid.ofRows
private theorem box17503_4_gram181_run0_eq : (box17503_4_gram179_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a081a0414031438151a884a1)) = box17503_4_gram181_run0 := by decide +kernel

private def box17503_4_gram181_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram181_run0.bind (run row17503Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box17503_4_gram181_run8 : Option (Grid 11) := box17503_4_gram181_run8Rows.map Grid.ofRows
private theorem box17503_4_gram181_run8_eq : (box17503_4_gram181_run0.bind (run row17503Orientation.signs 1 0x75a1)) = box17503_4_gram181_run8 := by decide +kernel

private theorem box17503_4_gram181_run : box17503_4_gram179_right.bind (run row17503Orientation.signs 9 0x75a1512050a8a081a0414031438151a884a1) = box17503_4_gram181_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x75a1512050a8a081a0414031438151a884a1 box17503_4_gram181_run0_eq (box17503_4_gram181_run8_eq)

private def box17503_4_gram181_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram181_run8 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram181_left : Option (Grid 11) := box17503_4_gram181_leftRows.map Grid.ofRows
private theorem box17503_4_gram181_left_eq : splitChild? row17503Orientation.signs box17503_4_gram181_run8 0 0 8 10 (-132287420100098) false = box17503_4_gram181_left := by decide +kernel

private def box17503_4_gram181_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram181_run8 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram181_right : Option (Grid 11) := box17503_4_gram181_rightRows.map Grid.ofRows
private theorem box17503_4_gram181_right_eq : splitChild? row17503Orientation.signs box17503_4_gram181_run8 0 0 8 10 (-132287420100098) true = box17503_4_gram181_right := by decide +kernel

private def box17503_4_gram182_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram181_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974725182a021a097a475a174a17451a25151a875a154a1512051a850a882a5a381a081))).map Grid.toRows)
private def box17503_4_gram182_run0 : Option (Grid 11) := box17503_4_gram182_run0Rows.map Grid.ofRows
private theorem box17503_4_gram182_run0_eq : (box17503_4_gram181_left.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974725182a021a097a475a174a17451a25151a875a154a1512051a850a882a5a381a081)) = box17503_4_gram182_run0 := by decide +kernel

private def box17503_4_gram182_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram182_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974725182a021a097a475a174a17451a25151a8))).map Grid.toRows)
private def box17503_4_gram182_run8 : Option (Grid 11) := box17503_4_gram182_run8Rows.map Grid.ofRows
private theorem box17503_4_gram182_run8_eq : (box17503_4_gram182_run0.bind (run row17503Orientation.signs 8 0x312021a932a89276a285a974725182a021a097a475a174a17451a25151a8)) = box17503_4_gram182_run8 := by decide +kernel

private def box17503_4_gram182_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram182_run8.bind (run row17503Orientation.signs 7 0x312021a932a89276a285a9747251))).map Grid.toRows)
private def box17503_4_gram182_run16 : Option (Grid 11) := box17503_4_gram182_run16Rows.map Grid.ofRows
private theorem box17503_4_gram182_run16_eq : (box17503_4_gram182_run8.bind (run row17503Orientation.signs 7 0x312021a932a89276a285a9747251)) = box17503_4_gram182_run16 := by decide +kernel

private theorem box17503_4_gram182_run : box17503_4_gram181_left.bind (run row17503Orientation.signs 23 0x312021a932a89276a285a974725182a021a097a475a174a17451a25151a875a154a1512051a850a882a5a381a081) = box17503_4_gram182_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x312021a932a89276a285a974725182a021a097a475a174a17451a25151a875a154a1512051a850a882a5a381a081 box17503_4_gram182_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x312021a932a89276a285a974725182a021a097a475a174a17451a25151a8 box17503_4_gram182_run8_eq (box17503_4_gram182_run16_eq))

def box17503_4_gram182 : Tree 11 := .close 23 0x312021a932a89276a285a974725182a021a097a475a174a17451a25151a875a154a1512051a850a882a5a381a081
private theorem box17503_4_gram182_checked : box17503_4_gram182.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram181_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram182_run (by decide +kernel)

private def box17503_4_gram183_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram181_right.bind (run row17503Orientation.signs 8 0x42989276976292a142a19781a2517251425182a021a05187a087927697a471a487a175a174a154a172a17481a25151a85187a984918487a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram183_run0 : Option (Grid 11) := box17503_4_gram183_run0Rows.map Grid.ofRows
private theorem box17503_4_gram183_run0_eq : (box17503_4_gram181_right.bind (run row17503Orientation.signs 8 0x42989276976292a142a19781a2517251425182a021a05187a087927697a471a487a175a174a154a172a17481a25151a85187a984918487a384a1a381a081)) = box17503_4_gram183_run0 := by decide +kernel

private def box17503_4_gram183_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram183_run0.bind (run row17503Orientation.signs 8 0x42989276976292a142a19781a2517251425182a021a05187a087927697a471a487a175a174a154a172a17481a251))).map Grid.toRows)
private def box17503_4_gram183_run8 : Option (Grid 11) := box17503_4_gram183_run8Rows.map Grid.ofRows
private theorem box17503_4_gram183_run8_eq : (box17503_4_gram183_run0.bind (run row17503Orientation.signs 8 0x42989276976292a142a19781a2517251425182a021a05187a087927697a471a487a175a174a154a172a17481a251)) = box17503_4_gram183_run8 := by decide +kernel

private def box17503_4_gram183_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram183_run8.bind (run row17503Orientation.signs 8 0x42989276976292a142a19781a2517251425182a021a05187a087927697a4))).map Grid.toRows)
private def box17503_4_gram183_run16 : Option (Grid 11) := box17503_4_gram183_run16Rows.map Grid.ofRows
private theorem box17503_4_gram183_run16_eq : (box17503_4_gram183_run8.bind (run row17503Orientation.signs 8 0x42989276976292a142a19781a2517251425182a021a05187a087927697a4)) = box17503_4_gram183_run16 := by decide +kernel

private def box17503_4_gram183_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram183_run16.bind (run row17503Orientation.signs 7 0x42989276976292a142a19781a251))).map Grid.toRows)
private def box17503_4_gram183_run24 : Option (Grid 11) := box17503_4_gram183_run24Rows.map Grid.ofRows
private theorem box17503_4_gram183_run24_eq : (box17503_4_gram183_run16.bind (run row17503Orientation.signs 7 0x42989276976292a142a19781a251)) = box17503_4_gram183_run24 := by decide +kernel

private theorem box17503_4_gram183_run : box17503_4_gram181_right.bind (run row17503Orientation.signs 31 0x42989276976292a142a19781a2517251425182a021a05187a087927697a471a487a175a174a154a172a17481a25151a85187a984918487a384a1a381a081) = box17503_4_gram183_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x42989276976292a142a19781a2517251425182a021a05187a087927697a471a487a175a174a154a172a17481a25151a85187a984918487a384a1a381a081 box17503_4_gram183_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x42989276976292a142a19781a2517251425182a021a05187a087927697a471a487a175a174a154a172a17481a251 box17503_4_gram183_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x42989276976292a142a19781a2517251425182a021a05187a087927697a4 box17503_4_gram183_run16_eq (box17503_4_gram183_run24_eq)))

def box17503_4_gram183 : Tree 11 := .close 31 0x42989276976292a142a19781a2517251425182a021a05187a087927697a471a487a175a174a154a172a17481a25151a85187a984918487a384a1a381a081
private theorem box17503_4_gram183_checked : box17503_4_gram183.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram181_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram183_run (by decide +kernel)

def box17503_4_gram181 : Tree 11 := .split 9 0x75a1512050a8a081a0414031438151a884a1 8 10 (-132287420100098) box17503_4_gram182 box17503_4_gram183
private theorem box17503_4_gram181_checked : box17503_4_gram181.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram179_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram181_run box17503_4_gram181_left_eq box17503_4_gram181_right_eq box17503_4_gram182_checked box17503_4_gram183_checked

def box17503_4_gram179 : Tree 11 := .split 4 0x4031438184a18031 1 10 (55391853107820) box17503_4_gram180 box17503_4_gram181
private theorem box17503_4_gram179_checked : box17503_4_gram179.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram178_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram179_run box17503_4_gram179_left_eq box17503_4_gram179_right_eq box17503_4_gram180_checked box17503_4_gram181_checked

private def box17503_4_gram184_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram178_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_4_gram184_run0 : Option (Grid 11) := box17503_4_gram184_run0Rows.map Grid.ofRows
private theorem box17503_4_gram184_run0_eq : (box17503_4_gram178_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_4_gram184_run0 := by decide +kernel

private theorem box17503_4_gram184_run : box17503_4_gram178_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_4_gram184_run0 :=
  box17503_4_gram184_run0_eq

private def box17503_4_gram184_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram184_run0 0 0 1 10 (55391853107820) false).map Grid.toRows)
private def box17503_4_gram184_left : Option (Grid 11) := box17503_4_gram184_leftRows.map Grid.ofRows
private theorem box17503_4_gram184_left_eq : splitChild? row17503Orientation.signs box17503_4_gram184_run0 0 0 1 10 (55391853107820) false = box17503_4_gram184_left := by decide +kernel

private def box17503_4_gram184_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram184_run0 0 0 1 10 (55391853107820) true).map Grid.toRows)
private def box17503_4_gram184_right : Option (Grid 11) := box17503_4_gram184_rightRows.map Grid.ofRows
private theorem box17503_4_gram184_right_eq : splitChild? row17503Orientation.signs box17503_4_gram184_run0 0 0 1 10 (55391853107820) true = box17503_4_gram184_right := by decide +kernel

private def box17503_4_gram185_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram184_left.bind (run row17503Orientation.signs 2 0x40314381))).map Grid.toRows)
private def box17503_4_gram185_run0 : Option (Grid 11) := box17503_4_gram185_run0Rows.map Grid.ofRows
private theorem box17503_4_gram185_run0_eq : (box17503_4_gram184_left.bind (run row17503Orientation.signs 2 0x40314381)) = box17503_4_gram185_run0 := by decide +kernel

private theorem box17503_4_gram185_run : box17503_4_gram184_left.bind (run row17503Orientation.signs 2 0x40314381) = box17503_4_gram185_run0 :=
  box17503_4_gram185_run0_eq

private def box17503_4_gram185_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram185_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram185_left : Option (Grid 11) := box17503_4_gram185_leftRows.map Grid.ofRows
private theorem box17503_4_gram185_left_eq : splitChild? row17503Orientation.signs box17503_4_gram185_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram185_left := by decide +kernel

private def box17503_4_gram185_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram185_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram185_right : Option (Grid 11) := box17503_4_gram185_rightRows.map Grid.ofRows
private theorem box17503_4_gram185_right_eq : splitChild? row17503Orientation.signs box17503_4_gram185_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram185_right := by decide +kernel

private def box17503_4_gram186_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram185_left.bind (run row17503Orientation.signs 8 0x512050a8a041403172a143819041a285918484a140a1a081))).map Grid.toRows)
private def box17503_4_gram186_run0 : Option (Grid 11) := box17503_4_gram186_run0Rows.map Grid.ofRows
private theorem box17503_4_gram186_run0_eq : (box17503_4_gram185_left.bind (run row17503Orientation.signs 8 0x512050a8a041403172a143819041a285918484a140a1a081)) = box17503_4_gram186_run0 := by decide +kernel

private def box17503_4_gram186_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram186_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031))).map Grid.toRows)
private def box17503_4_gram186_run8 : Option (Grid 11) := box17503_4_gram186_run8Rows.map Grid.ofRows
private theorem box17503_4_gram186_run8_eq : (box17503_4_gram186_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031)) = box17503_4_gram186_run8 := by decide +kernel

private theorem box17503_4_gram186_run : box17503_4_gram185_left.bind (run row17503Orientation.signs 12 0x512050a8a041403172a143819041a285918484a140a1a081) = box17503_4_gram186_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512050a8a041403172a143819041a285918484a140a1a081 box17503_4_gram186_run0_eq (box17503_4_gram186_run8_eq)

private def box17503_4_gram186_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram186_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram186_left : Option (Grid 11) := box17503_4_gram186_leftRows.map Grid.ofRows
private theorem box17503_4_gram186_left_eq : splitChild? row17503Orientation.signs box17503_4_gram186_run8 0 0 1 8 (183961682953278) false = box17503_4_gram186_left := by decide +kernel

private def box17503_4_gram186_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram186_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram186_right : Option (Grid 11) := box17503_4_gram186_rightRows.map Grid.ofRows
private theorem box17503_4_gram186_right_eq : splitChild? row17503Orientation.signs box17503_4_gram186_run8 0 0 1 8 (183961682953278) true = box17503_4_gram186_right := by decide +kernel

private def box17503_4_gram187_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram186_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031))).map Grid.toRows)
private def box17503_4_gram187_run0 : Option (Grid 11) := box17503_4_gram187_run0Rows.map Grid.ofRows
private theorem box17503_4_gram187_run0_eq : (box17503_4_gram186_left.bind (run row17503Orientation.signs 8 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031)) = box17503_4_gram187_run0 := by decide +kernel

private def box17503_4_gram187_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram187_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1))).map Grid.toRows)
private def box17503_4_gram187_run8 : Option (Grid 11) := box17503_4_gram187_run8Rows.map Grid.ofRows
private theorem box17503_4_gram187_run8_eq : (box17503_4_gram187_run0.bind (run row17503Orientation.signs 5 0x9276976297a192a172a1)) = box17503_4_gram187_run8 := by decide +kernel

private theorem box17503_4_gram187_run : box17503_4_gram186_left.bind (run row17503Orientation.signs 13 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031) = box17503_4_gram187_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031 box17503_4_gram187_run0_eq (box17503_4_gram187_run8_eq)

def box17503_4_gram187 : Tree 11 := .close 13 0x9276976297a192a172a1a25121a0a98051a890a1a981a0818031
private theorem box17503_4_gram187_checked : box17503_4_gram187.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram186_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram187_run (by decide +kernel)

private def box17503_4_gram188_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram186_right.bind (run row17503Orientation.signs 8 0x908490a2a092905292a1a251a041403121a0a98051a89276908497a184a140a1a9814381a0818431))).map Grid.toRows)
private def box17503_4_gram188_run0 : Option (Grid 11) := box17503_4_gram188_run0Rows.map Grid.ofRows
private theorem box17503_4_gram188_run0_eq : (box17503_4_gram186_right.bind (run row17503Orientation.signs 8 0x908490a2a092905292a1a251a041403121a0a98051a89276908497a184a140a1a9814381a0818431)) = box17503_4_gram188_run0 := by decide +kernel

private def box17503_4_gram188_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram188_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a1a251a041403121a0a98051a89276))).map Grid.toRows)
private def box17503_4_gram188_run8 : Option (Grid 11) := box17503_4_gram188_run8Rows.map Grid.ofRows
private theorem box17503_4_gram188_run8_eq : (box17503_4_gram188_run0.bind (run row17503Orientation.signs 8 0x908490a2a092905292a1a251a041403121a0a98051a89276)) = box17503_4_gram188_run8 := by decide +kernel

private def box17503_4_gram188_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram188_run8.bind (run row17503Orientation.signs 4 0x908490a2a0929052))).map Grid.toRows)
private def box17503_4_gram188_run16 : Option (Grid 11) := box17503_4_gram188_run16Rows.map Grid.ofRows
private theorem box17503_4_gram188_run16_eq : (box17503_4_gram188_run8.bind (run row17503Orientation.signs 4 0x908490a2a0929052)) = box17503_4_gram188_run16 := by decide +kernel

private theorem box17503_4_gram188_run : box17503_4_gram186_right.bind (run row17503Orientation.signs 20 0x908490a2a092905292a1a251a041403121a0a98051a89276908497a184a140a1a9814381a0818431) = box17503_4_gram188_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x908490a2a092905292a1a251a041403121a0a98051a89276908497a184a140a1a9814381a0818431 box17503_4_gram188_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x908490a2a092905292a1a251a041403121a0a98051a89276 box17503_4_gram188_run8_eq (box17503_4_gram188_run16_eq))

def box17503_4_gram188 : Tree 11 := .close 20 0x908490a2a092905292a1a251a041403121a0a98051a89276908497a184a140a1a9814381a0818431
private theorem box17503_4_gram188_checked : box17503_4_gram188.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram186_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram188_run (by decide +kernel)

def box17503_4_gram186 : Tree 11 := .split 12 0x512050a8a041403172a143819041a285918484a140a1a081 1 8 (183961682953278) box17503_4_gram187 box17503_4_gram188
private theorem box17503_4_gram186_checked : box17503_4_gram186.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram185_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram186_run box17503_4_gram186_left_eq box17503_4_gram186_right_eq box17503_4_gram187_checked box17503_4_gram188_checked

private def box17503_4_gram189_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram185_right.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a475a174a154a17451a25151a875a154a1512050a8a04140319384438151a884a1))).map Grid.toRows)
private def box17503_4_gram189_run0 : Option (Grid 11) := box17503_4_gram189_run0Rows.map Grid.ofRows
private theorem box17503_4_gram189_run0_eq : (box17503_4_gram185_right.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a475a174a154a17451a25151a875a154a1512050a8a04140319384438151a884a1)) = box17503_4_gram189_run0 := by decide +kernel

private def box17503_4_gram189_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram189_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a475a174a154a17451a25151a875a154a1))).map Grid.toRows)
private def box17503_4_gram189_run8 : Option (Grid 11) := box17503_4_gram189_run8Rows.map Grid.ofRows
private theorem box17503_4_gram189_run8_eq : (box17503_4_gram189_run0.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a475a174a154a17451a25151a875a154a1)) = box17503_4_gram189_run8 := by decide +kernel

private def box17503_4_gram189_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram189_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a4))).map Grid.toRows)
private def box17503_4_gram189_run16 : Option (Grid 11) := box17503_4_gram189_run16Rows.map Grid.ofRows
private theorem box17503_4_gram189_run16_eq : (box17503_4_gram189_run8.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a4)) = box17503_4_gram189_run16 := by decide +kernel

private def box17503_4_gram189_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram189_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a9))).map Grid.toRows)
private def box17503_4_gram189_run24 : Option (Grid 11) := box17503_4_gram189_run24Rows.map Grid.ofRows
private theorem box17503_4_gram189_run24_eq : (box17503_4_gram189_run16.bind (run row17503Orientation.signs 8 0x439292a142a1a251425121a05120321021a9)) = box17503_4_gram189_run24 := by decide +kernel

private def box17503_4_gram189_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram189_run24.bind (run row17503Orientation.signs 1 0x4392))).map Grid.toRows)
private def box17503_4_gram189_run32 : Option (Grid 11) := box17503_4_gram189_run32Rows.map Grid.ofRows
private theorem box17503_4_gram189_run32_eq : (box17503_4_gram189_run24.bind (run row17503Orientation.signs 1 0x4392)) = box17503_4_gram189_run32 := by decide +kernel

private theorem box17503_4_gram189_run : box17503_4_gram185_right.bind (run row17503Orientation.signs 33 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a475a174a154a17451a25151a875a154a1512050a8a04140319384438151a884a1) = box17503_4_gram189_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a475a174a154a17451a25151a875a154a1512050a8a04140319384438151a884a1 box17503_4_gram189_run0_eq (run_from_eq row17503Orientation.signs 8 17 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a475a174a154a17451a25151a875a154a1 box17503_4_gram189_run8_eq (run_from_eq row17503Orientation.signs 8 9 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a4 box17503_4_gram189_run16_eq (run_from_eq row17503Orientation.signs 8 1 0x439292a142a1a251425121a05120321021a9 box17503_4_gram189_run24_eq (box17503_4_gram189_run32_eq))))

def box17503_4_gram189 : Tree 11 := .close 33 0x439292a142a1a251425121a05120321021a942989276a974a251725121a097a471a475a174a154a17451a25151a875a154a1512050a8a04140319384438151a884a1
private theorem box17503_4_gram189_checked : box17503_4_gram189.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram185_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram189_run (by decide +kernel)

def box17503_4_gram185 : Tree 11 := .split 2 0x40314381 8 10 (-132287420100098) box17503_4_gram186 box17503_4_gram189
private theorem box17503_4_gram185_checked : box17503_4_gram185.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram184_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram185_run box17503_4_gram185_left_eq box17503_4_gram185_right_eq box17503_4_gram186_checked box17503_4_gram189_checked

private theorem box17503_4_gram190_run : box17503_4_gram184_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram184_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram184_right

private def box17503_4_gram190_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram184_right 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram190_left : Option (Grid 11) := box17503_4_gram190_leftRows.map Grid.ofRows
private theorem box17503_4_gram190_left_eq : splitChild? row17503Orientation.signs box17503_4_gram184_right 0 0 8 10 (-132287420100098) false = box17503_4_gram190_left := by decide +kernel

private def box17503_4_gram190_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram184_right 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram190_right : Option (Grid 11) := box17503_4_gram190_rightRows.map Grid.ofRows
private theorem box17503_4_gram190_right_eq : splitChild? row17503Orientation.signs box17503_4_gram184_right 0 0 8 10 (-132287420100098) true = box17503_4_gram190_right := by decide +kernel

private def box17503_4_gram191_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram190_left.bind (run row17503Orientation.signs 8 0x512050a8a04140314381a9419041a285918484a140a1a081))).map Grid.toRows)
private def box17503_4_gram191_run0 : Option (Grid 11) := box17503_4_gram191_run0Rows.map Grid.ofRows
private theorem box17503_4_gram191_run0_eq : (box17503_4_gram190_left.bind (run row17503Orientation.signs 8 0x512050a8a04140314381a9419041a285918484a140a1a081)) = box17503_4_gram191_run0 := by decide +kernel

private def box17503_4_gram191_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram191_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031))).map Grid.toRows)
private def box17503_4_gram191_run8 : Option (Grid 11) := box17503_4_gram191_run8Rows.map Grid.ofRows
private theorem box17503_4_gram191_run8_eq : (box17503_4_gram191_run0.bind (run row17503Orientation.signs 4 0x512050a8a0414031)) = box17503_4_gram191_run8 := by decide +kernel

private theorem box17503_4_gram191_run : box17503_4_gram190_left.bind (run row17503Orientation.signs 12 0x512050a8a04140314381a9419041a285918484a140a1a081) = box17503_4_gram191_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x512050a8a04140314381a9419041a285918484a140a1a081 box17503_4_gram191_run0_eq (box17503_4_gram191_run8_eq)

private def box17503_4_gram191_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram191_run8 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram191_left : Option (Grid 11) := box17503_4_gram191_leftRows.map Grid.ofRows
private theorem box17503_4_gram191_left_eq : splitChild? row17503Orientation.signs box17503_4_gram191_run8 0 0 1 8 (183961682953278) false = box17503_4_gram191_left := by decide +kernel

private def box17503_4_gram191_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram191_run8 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram191_right : Option (Grid 11) := box17503_4_gram191_rightRows.map Grid.ofRows
private theorem box17503_4_gram191_right_eq : splitChild? row17503Orientation.signs box17503_4_gram191_run8 0 0 1 8 (183961682953278) true = box17503_4_gram191_right := by decide +kernel

private def box17503_4_gram192_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram191_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031))).map Grid.toRows)
private def box17503_4_gram192_run0 : Option (Grid 11) := box17503_4_gram192_run0Rows.map Grid.ofRows
private theorem box17503_4_gram192_run0_eq : (box17503_4_gram191_left.bind (run row17503Orientation.signs 8 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031)) = box17503_4_gram192_run0 := by decide +kernel

private def box17503_4_gram192_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram192_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0))).map Grid.toRows)
private def box17503_4_gram192_run8 : Option (Grid 11) := box17503_4_gram192_run8Rows.map Grid.ofRows
private theorem box17503_4_gram192_run8_eq : (box17503_4_gram192_run0.bind (run row17503Orientation.signs 6 0x927697a192a172a1a25121a0)) = box17503_4_gram192_run8 := by decide +kernel

private theorem box17503_4_gram192_run : box17503_4_gram191_left.bind (run row17503Orientation.signs 14 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031) = box17503_4_gram192_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031 box17503_4_gram192_run0_eq (box17503_4_gram192_run8_eq)

def box17503_4_gram192 : Tree 11 := .close 14 0x927697a192a172a1a25121a0a98051a8908484a190a140a1a0818031
private theorem box17503_4_gram192_checked : box17503_4_gram192.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram191_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram192_run (by decide +kernel)

private def box17503_4_gram193_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram191_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8a081))).map Grid.toRows)
private def box17503_4_gram193_run0 : Option (Grid 11) := box17503_4_gram193_run0Rows.map Grid.ofRows
private theorem box17503_4_gram193_run0_eq : (box17503_4_gram191_right.bind (run row17503Orientation.signs 8 0x927697a192a172a1a251a94121a0512091a851a850a8a081)) = box17503_4_gram193_run0 := by decide +kernel

private def box17503_4_gram193_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram193_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1))).map Grid.toRows)
private def box17503_4_gram193_run8 : Option (Grid 11) := box17503_4_gram193_run8Rows.map Grid.ofRows
private theorem box17503_4_gram193_run8_eq : (box17503_4_gram193_run0.bind (run row17503Orientation.signs 4 0x927697a192a172a1)) = box17503_4_gram193_run8 := by decide +kernel

private theorem box17503_4_gram193_run : box17503_4_gram191_right.bind (run row17503Orientation.signs 12 0x927697a192a172a1a251a94121a0512091a851a850a8a081) = box17503_4_gram193_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x927697a192a172a1a251a94121a0512091a851a850a8a081 box17503_4_gram193_run0_eq (box17503_4_gram193_run8_eq)

def box17503_4_gram193 : Tree 11 := .close 12 0x927697a192a172a1a251a94121a0512091a851a850a8a081
private theorem box17503_4_gram193_checked : box17503_4_gram193.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram191_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram193_run (by decide +kernel)

def box17503_4_gram191 : Tree 11 := .split 12 0x512050a8a04140314381a9419041a285918484a140a1a081 1 8 (183961682953278) box17503_4_gram192 box17503_4_gram193
private theorem box17503_4_gram191_checked : box17503_4_gram191.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram190_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram191_run box17503_4_gram191_left_eq box17503_4_gram191_right_eq box17503_4_gram192_checked box17503_4_gram193_checked

private def box17503_4_gram194_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram190_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1))).map Grid.toRows)
private def box17503_4_gram194_run0 : Option (Grid 11) := box17503_4_gram194_run0Rows.map Grid.ofRows
private theorem box17503_4_gram194_run0_eq : (box17503_4_gram190_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1)) = box17503_4_gram194_run0 := by decide +kernel

private theorem box17503_4_gram194_run : box17503_4_gram190_right.bind (run row17503Orientation.signs 8 0x75a1512050a8a0414031438151a884a1) = box17503_4_gram194_run0 :=
  box17503_4_gram194_run0_eq

private def box17503_4_gram194_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram194_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram194_left : Option (Grid 11) := box17503_4_gram194_leftRows.map Grid.ofRows
private theorem box17503_4_gram194_left_eq : splitChild? row17503Orientation.signs box17503_4_gram194_run0 0 0 1 8 (183961682953278) false = box17503_4_gram194_left := by decide +kernel

private def box17503_4_gram194_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram194_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram194_right : Option (Grid 11) := box17503_4_gram194_rightRows.map Grid.ofRows
private theorem box17503_4_gram194_right_eq : splitChild? row17503Orientation.signs box17503_4_gram194_run0 0 0 1 8 (183961682953278) true = box17503_4_gram194_right := by decide +kernel

private def box17503_4_gram195_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram194_left.bind (run row17503Orientation.signs 8 0xa21021a99276a985954397a154a1a2517251a94121a075a853a851a851879384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram195_run0 : Option (Grid 11) := box17503_4_gram195_run0Rows.map Grid.ofRows
private theorem box17503_4_gram195_run0_eq : (box17503_4_gram194_left.bind (run row17503Orientation.signs 8 0xa21021a99276a985954397a154a1a2517251a94121a075a853a851a851879384918487a384a1a3814381a0818031)) = box17503_4_gram195_run0 := by decide +kernel

private def box17503_4_gram195_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram195_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a985954397a154a1a2517251a94121a075a853a851a85187))).map Grid.toRows)
private def box17503_4_gram195_run8 : Option (Grid 11) := box17503_4_gram195_run8Rows.map Grid.ofRows
private theorem box17503_4_gram195_run8_eq : (box17503_4_gram195_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a985954397a154a1a2517251a94121a075a853a851a85187)) = box17503_4_gram195_run8 := by decide +kernel

private def box17503_4_gram195_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram195_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a985954397a154a1))).map Grid.toRows)
private def box17503_4_gram195_run16 : Option (Grid 11) := box17503_4_gram195_run16Rows.map Grid.ofRows
private theorem box17503_4_gram195_run16_eq : (box17503_4_gram195_run8.bind (run row17503Orientation.signs 7 0xa21021a99276a985954397a154a1)) = box17503_4_gram195_run16 := by decide +kernel

private theorem box17503_4_gram195_run : box17503_4_gram194_left.bind (run row17503Orientation.signs 23 0xa21021a99276a985954397a154a1a2517251a94121a075a853a851a851879384918487a384a1a3814381a0818031) = box17503_4_gram195_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa21021a99276a985954397a154a1a2517251a94121a075a853a851a851879384918487a384a1a3814381a0818031 box17503_4_gram195_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa21021a99276a985954397a154a1a2517251a94121a075a853a851a85187 box17503_4_gram195_run8_eq (box17503_4_gram195_run16_eq))

def box17503_4_gram195 : Tree 11 := .close 23 0xa21021a99276a985954397a154a1a2517251a94121a075a853a851a851879384918487a384a1a3814381a0818031
private theorem box17503_4_gram195_checked : box17503_4_gram195.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram194_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram195_run (by decide +kernel)

private def box17503_4_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram194_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381a251a941a0419041403121a0512091a851a850a884a14381a081408184318031))).map Grid.toRows)
private def box17503_4_gram196_run0 : Option (Grid 11) := box17503_4_gram196_run0Rows.map Grid.ofRows
private theorem box17503_4_gram196_run0_eq : (box17503_4_gram194_right.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381a251a941a0419041403121a0512091a851a850a884a14381a081408184318031)) = box17503_4_gram196_run0 := by decide +kernel

private def box17503_4_gram196_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram196_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381a251a941a0419041403121a0512091a8))).map Grid.toRows)
private def box17503_4_gram196_run8 : Option (Grid 11) := box17503_4_gram196_run8Rows.map Grid.ofRows
private theorem box17503_4_gram196_run8_eq : (box17503_4_gram196_run0.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381a251a941a0419041403121a0512091a8)) = box17503_4_gram196_run8 := by decide +kernel

private def box17503_4_gram196_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram196_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381))).map Grid.toRows)
private def box17503_4_gram196_run16 : Option (Grid 11) := box17503_4_gram196_run16Rows.map Grid.ofRows
private theorem box17503_4_gram196_run16_eq : (box17503_4_gram196_run8.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381)) = box17503_4_gram196_run16 := by decide +kernel

private def box17503_4_gram196_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram196_run16.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a0414031))).map Grid.toRows)
private def box17503_4_gram196_run24 : Option (Grid 11) := box17503_4_gram196_run24Rows.map Grid.ofRows
private theorem box17503_4_gram196_run24_eq : (box17503_4_gram196_run16.bind (run row17503Orientation.signs 8 0x809490a2a092905292a1a251a0414031)) = box17503_4_gram196_run24 := by decide +kernel

private theorem box17503_4_gram196_run : box17503_4_gram194_right.bind (run row17503Orientation.signs 32 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381a251a941a0419041403121a0512091a851a850a884a14381a081408184318031) = box17503_4_gram196_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381a251a941a0419041403121a0512091a851a850a884a14381a081408184318031 box17503_4_gram196_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381a251a941a0419041403121a0512091a8 box17503_4_gram196_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381 box17503_4_gram196_run16_eq (box17503_4_gram196_run24_eq)))

def box17503_4_gram196 : Tree 11 := .close 32 0x809490a2a092905292a1a251a041403121a0a98051a89276908497a172a14381a251a941a0419041403121a0512091a851a850a884a14381a081408184318031
private theorem box17503_4_gram196_checked : box17503_4_gram196.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram194_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram196_run (by decide +kernel)

def box17503_4_gram194 : Tree 11 := .split 8 0x75a1512050a8a0414031438151a884a1 1 8 (183961682953278) box17503_4_gram195 box17503_4_gram196
private theorem box17503_4_gram194_checked : box17503_4_gram194.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram190_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram194_run box17503_4_gram194_left_eq box17503_4_gram194_right_eq box17503_4_gram195_checked box17503_4_gram196_checked

def box17503_4_gram190 : Tree 11 := .split 0 0x0 8 10 (-132287420100098) box17503_4_gram191 box17503_4_gram194
private theorem box17503_4_gram190_checked : box17503_4_gram190.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram184_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram190_run box17503_4_gram190_left_eq box17503_4_gram190_right_eq box17503_4_gram191_checked box17503_4_gram194_checked

def box17503_4_gram184 : Tree 11 := .split 3 0xa08184318031 1 10 (55391853107820) box17503_4_gram185 box17503_4_gram190
private theorem box17503_4_gram184_checked : box17503_4_gram184.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram178_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram184_run box17503_4_gram184_left_eq box17503_4_gram184_right_eq box17503_4_gram185_checked box17503_4_gram190_checked

def box17503_4_gram178 : Tree 11 := .split 3 0x75a882a5a285 1 8 (171556306646228) box17503_4_gram179 box17503_4_gram184
private theorem box17503_4_gram178_checked : box17503_4_gram178.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram177_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram178_run box17503_4_gram178_left_eq box17503_4_gram178_right_eq box17503_4_gram179_checked box17503_4_gram184_checked

private theorem box17503_4_gram197_run : box17503_4_gram177_right.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram177_right :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram177_right

private def box17503_4_gram197_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram177_right 0 0 1 8 (171556306646228) false).map Grid.toRows)
private def box17503_4_gram197_left : Option (Grid 11) := box17503_4_gram197_leftRows.map Grid.ofRows
private theorem box17503_4_gram197_left_eq : splitChild? row17503Orientation.signs box17503_4_gram177_right 0 0 1 8 (171556306646228) false = box17503_4_gram197_left := by decide +kernel

private def box17503_4_gram197_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram177_right 0 0 1 8 (171556306646228) true).map Grid.toRows)
private def box17503_4_gram197_right : Option (Grid 11) := box17503_4_gram197_rightRows.map Grid.ofRows
private theorem box17503_4_gram197_right_eq : splitChild? row17503Orientation.signs box17503_4_gram177_right 0 0 1 8 (171556306646228) true = box17503_4_gram197_right := by decide +kernel

private def box17503_4_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram197_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a197817481a25151a85187a08791835183708387a1a08175a887a3a08384a1a3818031))).map Grid.toRows)
private def box17503_4_gram198_run0 : Option (Grid 11) := box17503_4_gram198_run0Rows.map Grid.ofRows
private theorem box17503_4_gram198_run0_eq : (box17503_4_gram197_left.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a197817481a25151a85187a08791835183708387a1a08175a887a3a08384a1a3818031)) = box17503_4_gram198_run0 := by decide +kernel

private def box17503_4_gram198_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram198_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a197817481a25151a85187a087918351837083))).map Grid.toRows)
private def box17503_4_gram198_run8 : Option (Grid 11) := box17503_4_gram198_run8Rows.map Grid.ofRows
private theorem box17503_4_gram198_run8_eq : (box17503_4_gram198_run0.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a197817481a25151a85187a087918351837083)) = box17503_4_gram198_run8 := by decide +kernel

private def box17503_4_gram198_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram198_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a19781))).map Grid.toRows)
private def box17503_4_gram198_run16 : Option (Grid 11) := box17503_4_gram198_run16Rows.map Grid.ofRows
private theorem box17503_4_gram198_run16_eq : (box17503_4_gram198_run8.bind (run row17503Orientation.signs 8 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a19781)) = box17503_4_gram198_run16 := by decide +kernel

private def box17503_4_gram198_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram198_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a19781a251))).map Grid.toRows)
private def box17503_4_gram198_run24 : Option (Grid 11) := box17503_4_gram198_run24Rows.map Grid.ofRows
private theorem box17503_4_gram198_run24_eq : (box17503_4_gram198_run16.bind (run row17503Orientation.signs 6 0x21a77296a28592a19781a251)) = box17503_4_gram198_run24 := by decide +kernel

private theorem box17503_4_gram198_run : box17503_4_gram197_left.bind (run row17503Orientation.signs 30 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a197817481a25151a85187a08791835183708387a1a08175a887a3a08384a1a3818031) = box17503_4_gram198_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a197817481a25151a85187a08791835183708387a1a08175a887a3a08384a1a3818031 box17503_4_gram198_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a197817481a25151a85187a087918351837083 box17503_4_gram198_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a19781 box17503_4_gram198_run16_eq (box17503_4_gram198_run24_eq)))

def box17503_4_gram198 : Tree 11 := .close 30 0x21a77296a28592a19781a25182a021a0518791a4a97475a174a197817481a25151a85187a08791835183708387a1a08175a887a3a08384a1a3818031
private theorem box17503_4_gram198_checked : box17503_4_gram198.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram197_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram198_run (by decide +kernel)

private def box17503_4_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram197_right.bind (run row17503Orientation.signs 3 0xa08184318031))).map Grid.toRows)
private def box17503_4_gram199_run0 : Option (Grid 11) := box17503_4_gram199_run0Rows.map Grid.ofRows
private theorem box17503_4_gram199_run0_eq : (box17503_4_gram197_right.bind (run row17503Orientation.signs 3 0xa08184318031)) = box17503_4_gram199_run0 := by decide +kernel

private theorem box17503_4_gram199_run : box17503_4_gram197_right.bind (run row17503Orientation.signs 3 0xa08184318031) = box17503_4_gram199_run0 :=
  box17503_4_gram199_run0_eq

private def box17503_4_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram199_run0 0 0 8 10 (-106655564436006) false).map Grid.toRows)
private def box17503_4_gram199_left : Option (Grid 11) := box17503_4_gram199_leftRows.map Grid.ofRows
private theorem box17503_4_gram199_left_eq : splitChild? row17503Orientation.signs box17503_4_gram199_run0 0 0 8 10 (-106655564436006) false = box17503_4_gram199_left := by decide +kernel

private def box17503_4_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram199_run0 0 0 8 10 (-106655564436006) true).map Grid.toRows)
private def box17503_4_gram199_right : Option (Grid 11) := box17503_4_gram199_rightRows.map Grid.ofRows
private theorem box17503_4_gram199_right_eq : splitChild? row17503Orientation.signs box17503_4_gram199_run0 0 0 8 10 (-106655564436006) true = box17503_4_gram199_right := by decide +kernel

private def box17503_4_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram199_left.bind (run row17503Orientation.signs 6 0x40315183438153a851a8a381))).map Grid.toRows)
private def box17503_4_gram200_run0 : Option (Grid 11) := box17503_4_gram200_run0Rows.map Grid.ofRows
private theorem box17503_4_gram200_run0_eq : (box17503_4_gram199_left.bind (run row17503Orientation.signs 6 0x40315183438153a851a8a381)) = box17503_4_gram200_run0 := by decide +kernel

private theorem box17503_4_gram200_run : box17503_4_gram199_left.bind (run row17503Orientation.signs 6 0x40315183438153a851a8a381) = box17503_4_gram200_run0 :=
  box17503_4_gram200_run0_eq

private def box17503_4_gram200_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram200_run0 0 0 1 10 (55391853107820) false).map Grid.toRows)
private def box17503_4_gram200_left : Option (Grid 11) := box17503_4_gram200_leftRows.map Grid.ofRows
private theorem box17503_4_gram200_left_eq : splitChild? row17503Orientation.signs box17503_4_gram200_run0 0 0 1 10 (55391853107820) false = box17503_4_gram200_left := by decide +kernel

private def box17503_4_gram200_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram200_run0 0 0 1 10 (55391853107820) true).map Grid.toRows)
private def box17503_4_gram200_right : Option (Grid 11) := box17503_4_gram200_rightRows.map Grid.ofRows
private theorem box17503_4_gram200_right_eq : splitChild? row17503Orientation.signs box17503_4_gram200_run0 0 0 1 10 (55391853107820) true = box17503_4_gram200_right := by decide +kernel

private def box17503_4_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram200_left.bind (run row17503Orientation.signs 8 0x512021a9508792769785a974954354a1a251725121a05187a08797a4938487a175a174a143817451a25151a887a375a184a154a1a381a041))).map Grid.toRows)
private def box17503_4_gram201_run0 : Option (Grid 11) := box17503_4_gram201_run0Rows.map Grid.ofRows
private theorem box17503_4_gram201_run0_eq : (box17503_4_gram200_left.bind (run row17503Orientation.signs 8 0x512021a9508792769785a974954354a1a251725121a05187a08797a4938487a175a174a143817451a25151a887a375a184a154a1a381a041)) = box17503_4_gram201_run0 := by decide +kernel

private def box17503_4_gram201_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram201_run0.bind (run row17503Orientation.signs 8 0x512021a9508792769785a974954354a1a251725121a05187a08797a4938487a175a174a143817451))).map Grid.toRows)
private def box17503_4_gram201_run8 : Option (Grid 11) := box17503_4_gram201_run8Rows.map Grid.ofRows
private theorem box17503_4_gram201_run8_eq : (box17503_4_gram201_run0.bind (run row17503Orientation.signs 8 0x512021a9508792769785a974954354a1a251725121a05187a08797a4938487a175a174a143817451)) = box17503_4_gram201_run8 := by decide +kernel

private def box17503_4_gram201_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram201_run8.bind (run row17503Orientation.signs 8 0x512021a9508792769785a974954354a1a251725121a05187))).map Grid.toRows)
private def box17503_4_gram201_run16 : Option (Grid 11) := box17503_4_gram201_run16Rows.map Grid.ofRows
private theorem box17503_4_gram201_run16_eq : (box17503_4_gram201_run8.bind (run row17503Orientation.signs 8 0x512021a9508792769785a974954354a1a251725121a05187)) = box17503_4_gram201_run16 := by decide +kernel

private def box17503_4_gram201_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram201_run16.bind (run row17503Orientation.signs 4 0x512021a950879276))).map Grid.toRows)
private def box17503_4_gram201_run24 : Option (Grid 11) := box17503_4_gram201_run24Rows.map Grid.ofRows
private theorem box17503_4_gram201_run24_eq : (box17503_4_gram201_run16.bind (run row17503Orientation.signs 4 0x512021a950879276)) = box17503_4_gram201_run24 := by decide +kernel

private theorem box17503_4_gram201_run : box17503_4_gram200_left.bind (run row17503Orientation.signs 28 0x512021a9508792769785a974954354a1a251725121a05187a08797a4938487a175a174a143817451a25151a887a375a184a154a1a381a041) = box17503_4_gram201_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x512021a9508792769785a974954354a1a251725121a05187a08797a4938487a175a174a143817451a25151a887a375a184a154a1a381a041 box17503_4_gram201_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x512021a9508792769785a974954354a1a251725121a05187a08797a4938487a175a174a143817451 box17503_4_gram201_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x512021a9508792769785a974954354a1a251725121a05187 box17503_4_gram201_run16_eq (box17503_4_gram201_run24_eq)))

def box17503_4_gram201 : Tree 11 := .close 28 0x512021a9508792769785a974954354a1a251725121a05187a08797a4938487a175a174a143817451a25151a887a375a184a154a1a381a041
private theorem box17503_4_gram201_checked : box17503_4_gram201.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram200_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram201_run (by decide +kernel)

private def box17503_4_gram202_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram200_right.bind (run row17503Orientation.signs 5 0xa041518353a884a1a381))).map Grid.toRows)
private def box17503_4_gram202_run0 : Option (Grid 11) := box17503_4_gram202_run0Rows.map Grid.ofRows
private theorem box17503_4_gram202_run0_eq : (box17503_4_gram200_right.bind (run row17503Orientation.signs 5 0xa041518353a884a1a381)) = box17503_4_gram202_run0 := by decide +kernel

private theorem box17503_4_gram202_run : box17503_4_gram200_right.bind (run row17503Orientation.signs 5 0xa041518353a884a1a381) = box17503_4_gram202_run0 :=
  box17503_4_gram202_run0_eq

private def box17503_4_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram202_run0 0 0 1 8 (183961682953278) false).map Grid.toRows)
private def box17503_4_gram202_left : Option (Grid 11) := box17503_4_gram202_leftRows.map Grid.ofRows
private theorem box17503_4_gram202_left_eq : splitChild? row17503Orientation.signs box17503_4_gram202_run0 0 0 1 8 (183961682953278) false = box17503_4_gram202_left := by decide +kernel

private def box17503_4_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram202_run0 0 0 1 8 (183961682953278) true).map Grid.toRows)
private def box17503_4_gram202_right : Option (Grid 11) := box17503_4_gram202_rightRows.map Grid.ofRows
private theorem box17503_4_gram202_right_eq : splitChild? row17503Orientation.signs box17503_4_gram202_run0 0 0 1 8 (183961682953278) true = box17503_4_gram202_right := by decide +kernel

private def box17503_4_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram202_left.bind (run row17503Orientation.signs 8 0x92769785954387a175a154a192a172a1a9814381a251215051a850a89384918487a384a1a3814381a0818031))).map Grid.toRows)
private def box17503_4_gram203_run0 : Option (Grid 11) := box17503_4_gram203_run0Rows.map Grid.ofRows
private theorem box17503_4_gram203_run0_eq : (box17503_4_gram202_left.bind (run row17503Orientation.signs 8 0x92769785954387a175a154a192a172a1a9814381a251215051a850a89384918487a384a1a3814381a0818031)) = box17503_4_gram203_run0 := by decide +kernel

private def box17503_4_gram203_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram203_run0.bind (run row17503Orientation.signs 8 0x92769785954387a175a154a192a172a1a9814381a251215051a850a8))).map Grid.toRows)
private def box17503_4_gram203_run8 : Option (Grid 11) := box17503_4_gram203_run8Rows.map Grid.ofRows
private theorem box17503_4_gram203_run8_eq : (box17503_4_gram203_run0.bind (run row17503Orientation.signs 8 0x92769785954387a175a154a192a172a1a9814381a251215051a850a8)) = box17503_4_gram203_run8 := by decide +kernel

private def box17503_4_gram203_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram203_run8.bind (run row17503Orientation.signs 6 0x92769785954387a175a154a1))).map Grid.toRows)
private def box17503_4_gram203_run16 : Option (Grid 11) := box17503_4_gram203_run16Rows.map Grid.ofRows
private theorem box17503_4_gram203_run16_eq : (box17503_4_gram203_run8.bind (run row17503Orientation.signs 6 0x92769785954387a175a154a1)) = box17503_4_gram203_run16 := by decide +kernel

private theorem box17503_4_gram203_run : box17503_4_gram202_left.bind (run row17503Orientation.signs 22 0x92769785954387a175a154a192a172a1a9814381a251215051a850a89384918487a384a1a3814381a0818031) = box17503_4_gram203_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x92769785954387a175a154a192a172a1a9814381a251215051a850a89384918487a384a1a3814381a0818031 box17503_4_gram203_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x92769785954387a175a154a192a172a1a9814381a251215051a850a8 box17503_4_gram203_run8_eq (box17503_4_gram203_run16_eq))

def box17503_4_gram203 : Tree 11 := .close 22 0x92769785954387a175a154a192a172a1a9814381a251215051a850a89384918487a384a1a3814381a0818031
private theorem box17503_4_gram203_checked : box17503_4_gram203.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram202_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram203_run (by decide +kernel)

private def box17503_4_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram202_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a941215051a850a8918484a1a0818031))).map Grid.toRows)
private def box17503_4_gram204_run0 : Option (Grid 11) := box17503_4_gram204_run0Rows.map Grid.ofRows
private theorem box17503_4_gram204_run0_eq : (box17503_4_gram202_right.bind (run row17503Orientation.signs 8 0x512021a9927697a172a1a251a941215051a850a8918484a1a0818031)) = box17503_4_gram204_run0 := by decide +kernel

private def box17503_4_gram204_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram204_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251))).map Grid.toRows)
private def box17503_4_gram204_run8 : Option (Grid 11) := box17503_4_gram204_run8Rows.map Grid.ofRows
private theorem box17503_4_gram204_run8_eq : (box17503_4_gram204_run0.bind (run row17503Orientation.signs 6 0x512021a9927697a172a1a251)) = box17503_4_gram204_run8 := by decide +kernel

private theorem box17503_4_gram204_run : box17503_4_gram202_right.bind (run row17503Orientation.signs 14 0x512021a9927697a172a1a251a941215051a850a8918484a1a0818031) = box17503_4_gram204_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x512021a9927697a172a1a251a941215051a850a8918484a1a0818031 box17503_4_gram204_run0_eq (box17503_4_gram204_run8_eq)

def box17503_4_gram204 : Tree 11 := .close 14 0x512021a9927697a172a1a251a941215051a850a8918484a1a0818031
private theorem box17503_4_gram204_checked : box17503_4_gram204.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram202_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram204_run (by decide +kernel)

def box17503_4_gram202 : Tree 11 := .split 5 0xa041518353a884a1a381 1 8 (183961682953278) box17503_4_gram203 box17503_4_gram204
private theorem box17503_4_gram202_checked : box17503_4_gram202.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram200_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram202_run box17503_4_gram202_left_eq box17503_4_gram202_right_eq box17503_4_gram203_checked box17503_4_gram204_checked

def box17503_4_gram200 : Tree 11 := .split 6 0x40315183438153a851a8a381 1 10 (55391853107820) box17503_4_gram201 box17503_4_gram202
private theorem box17503_4_gram200_checked : box17503_4_gram200.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram199_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram200_run box17503_4_gram200_left_eq box17503_4_gram200_right_eq box17503_4_gram201_checked box17503_4_gram202_checked

private def box17503_4_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram199_right.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a08797a487a174a17451a251518787a575a154a151a85183438153a8a08384a1a381))).map Grid.toRows)
private def box17503_4_gram205_run0 : Option (Grid 11) := box17503_4_gram205_run0Rows.map Grid.ofRows
private theorem box17503_4_gram205_run0_eq : (box17503_4_gram199_right.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a08797a487a174a17451a251518787a575a154a151a85183438153a8a08384a1a381)) = box17503_4_gram205_run0 := by decide +kernel

private def box17503_4_gram205_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram205_run0.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a08797a487a174a17451a251518787a575a1))).map Grid.toRows)
private def box17503_4_gram205_run8 : Option (Grid 11) := box17503_4_gram205_run8Rows.map Grid.ofRows
private theorem box17503_4_gram205_run8_eq : (box17503_4_gram205_run0.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a08797a487a174a17451a251518787a575a1)) = box17503_4_gram205_run8 := by decide +kernel

private def box17503_4_gram205_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram205_run8.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a087))).map Grid.toRows)
private def box17503_4_gram205_run16 : Option (Grid 11) := box17503_4_gram205_run16Rows.map Grid.ofRows
private theorem box17503_4_gram205_run16_eq : (box17503_4_gram205_run8.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a087)) = box17503_4_gram205_run16 := by decide +kernel

private def box17503_4_gram205_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram205_run16.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a251))).map Grid.toRows)
private def box17503_4_gram205_run24 : Option (Grid 11) := box17503_4_gram205_run24Rows.map Grid.ofRows
private theorem box17503_4_gram205_run24_eq : (box17503_4_gram205_run16.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a251)) = box17503_4_gram205_run24 := by decide +kernel

private def box17503_4_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram205_run24.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251))).map Grid.toRows)
private def box17503_4_gram205_run32 : Option (Grid 11) := box17503_4_gram205_run32Rows.map Grid.ofRows
private theorem box17503_4_gram205_run32_eq : (box17503_4_gram205_run24.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251)) = box17503_4_gram205_run32 := by decide +kernel

private def box17503_4_gram205_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram205_run32.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a1))).map Grid.toRows)
private def box17503_4_gram205_run40 : Option (Grid 11) := box17503_4_gram205_run40Rows.map Grid.ofRows
private theorem box17503_4_gram205_run40_eq : (box17503_4_gram205_run32.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a1)) = box17503_4_gram205_run40 := by decide +kernel

private def box17503_4_gram205_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram205_run40.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a251))).map Grid.toRows)
private def box17503_4_gram205_run48 : Option (Grid 11) := box17503_4_gram205_run48Rows.map Grid.ofRows
private theorem box17503_4_gram205_run48_eq : (box17503_4_gram205_run40.bind (run row17503Orientation.signs 8 0x321021a992763294a974976292a142a197819381a251)) = box17503_4_gram205_run48 := by decide +kernel

private def box17503_4_gram205_run56Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram205_run48.bind (run row17503Orientation.signs 3 0x321021a99276))).map Grid.toRows)
private def box17503_4_gram205_run56 : Option (Grid 11) := box17503_4_gram205_run56Rows.map Grid.ofRows
private theorem box17503_4_gram205_run56_eq : (box17503_4_gram205_run48.bind (run row17503Orientation.signs 3 0x321021a99276)) = box17503_4_gram205_run56 := by decide +kernel

private theorem box17503_4_gram205_run : box17503_4_gram199_right.bind (run row17503Orientation.signs 59 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a08797a487a174a17451a251518787a575a154a151a85183438153a8a08384a1a381) = box17503_4_gram205_run56 :=
  run_from_eq row17503Orientation.signs 8 51 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a08797a487a174a17451a251518787a575a154a151a85183438153a8a08384a1a381 box17503_4_gram205_run0_eq (run_from_eq row17503Orientation.signs 8 43 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a08797a487a174a17451a251518787a575a1 box17503_4_gram205_run8_eq (run_from_eq row17503Orientation.signs 8 35 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a087 box17503_4_gram205_run16_eq (run_from_eq row17503Orientation.signs 8 27 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a251 box17503_4_gram205_run24_eq (run_from_eq row17503Orientation.signs 8 19 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251 box17503_4_gram205_run32_eq (run_from_eq row17503Orientation.signs 8 11 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a1 box17503_4_gram205_run40_eq (run_from_eq row17503Orientation.signs 8 3 0x321021a992763294a974976292a142a197819381a251 box17503_4_gram205_run48_eq (box17503_4_gram205_run56_eq)))))))

def box17503_4_gram205 : Tree 11 := .close 59 0x321021a992763294a974976292a142a197819381a25172514251a94121a04296927691a254a19781a2517251a94121a0927691a2a251725121a09276a251725121a075a1a25121a05187a97475a1a25121a05187a08797a487a174a17451a251518787a575a154a151a85183438153a8a08384a1a381
private theorem box17503_4_gram205_checked : box17503_4_gram205.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram199_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram205_run (by decide +kernel)

def box17503_4_gram199 : Tree 11 := .split 3 0xa08184318031 8 10 (-106655564436006) box17503_4_gram200 box17503_4_gram205
private theorem box17503_4_gram199_checked : box17503_4_gram199.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram197_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram199_run box17503_4_gram199_left_eq box17503_4_gram199_right_eq box17503_4_gram200_checked box17503_4_gram205_checked

def box17503_4_gram197 : Tree 11 := .split 0 0x0 1 8 (171556306646228) box17503_4_gram198 box17503_4_gram199
private theorem box17503_4_gram197_checked : box17503_4_gram197.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram177_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram197_run box17503_4_gram197_left_eq box17503_4_gram197_right_eq box17503_4_gram198_checked box17503_4_gram199_checked

def box17503_4_gram177 : Tree 11 := .split 0 0x0 8 10 (-119471492268052) box17503_4_gram178 box17503_4_gram197
theorem box17503_4_gram177_checked : box17503_4_gram177.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram176_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram177_run box17503_4_gram177_left_eq box17503_4_gram177_right_eq box17503_4_gram178_checked box17503_4_gram197_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
