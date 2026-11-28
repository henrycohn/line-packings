module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part138.Row30336Box08.Bounds

/-! # Gram checks for row 30336 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30336_8_gram1_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374))).map Grid.toRows)
private def box30336_8_gram1_run0 : Option (Grid 12) := box30336_8_gram1_run0Rows.map Grid.ofRows
private theorem box30336_8_gram1_run0_eq : (box30336_8_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374)) = box30336_8_gram1_run0 := by decide +kernel

private theorem box30336_8_gram1_run : box30336_8_gram0_left.bind (run row30336Orientation.signs 4 0x75b471b487a4b374) = box30336_8_gram1_run0 :=
  box30336_8_gram1_run0_eq

private def box30336_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram1_run0 0 0 7 8 (81307731283696) false).map Grid.toRows)
private def box30336_8_gram1_left : Option (Grid 12) := box30336_8_gram1_leftRows.map Grid.ofRows
private theorem box30336_8_gram1_left_eq : splitChild? row30336Orientation.signs box30336_8_gram1_run0 0 0 7 8 (81307731283696) false = box30336_8_gram1_left := by decide +kernel

private def box30336_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram1_run0 0 0 7 8 (81307731283696) true).map Grid.toRows)
private def box30336_8_gram1_right : Option (Grid 12) := box30336_8_gram1_rightRows.map Grid.ofRows
private theorem box30336_8_gram1_right_eq : splitChild? row30336Orientation.signs box30336_8_gram1_run0 0 0 7 8 (81307731283696) true = box30336_8_gram1_right := by decide +kernel

private def box30336_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387))).map Grid.toRows)
private def box30336_8_gram2_run0 : Option (Grid 12) := box30336_8_gram2_run0Rows.map Grid.ofRows
private theorem box30336_8_gram2_run0_eq : (box30336_8_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387)) = box30336_8_gram2_run0 := by decide +kernel

private theorem box30336_8_gram2_run : box30336_8_gram1_left.bind (run row30336Orientation.signs 3 0xa1b4ba83b387) = box30336_8_gram2_run0 :=
  box30336_8_gram2_run0_eq

private def box30336_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram2_run0 0 0 4 7 (-160892363325204) false).map Grid.toRows)
private def box30336_8_gram2_left : Option (Grid 12) := box30336_8_gram2_leftRows.map Grid.ofRows
private theorem box30336_8_gram2_left_eq : splitChild? row30336Orientation.signs box30336_8_gram2_run0 0 0 4 7 (-160892363325204) false = box30336_8_gram2_left := by decide +kernel

private def box30336_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30336Orientation.signs box30336_8_gram2_run0 0 0 4 7 (-160892363325204) true).map Grid.toRows)
private def box30336_8_gram2_right : Option (Grid 12) := box30336_8_gram2_rightRows.map Grid.ofRows
private theorem box30336_8_gram2_right_eq : splitChild? row30336Orientation.signs box30336_8_gram2_run0 0 0 4 7 (-160892363325204) true = box30336_8_gram2_right := by decide +kernel

private def box30336_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram2_left.bind (run row30336Orientation.signs 1 0xb374))).map Grid.toRows)
private def box30336_8_gram3_run0 : Option (Grid 12) := box30336_8_gram3_run0Rows.map Grid.ofRows
private theorem box30336_8_gram3_run0_eq : (box30336_8_gram2_left.bind (run row30336Orientation.signs 1 0xb374)) = box30336_8_gram3_run0 := by decide +kernel

private theorem box30336_8_gram3_run : box30336_8_gram2_left.bind (run row30336Orientation.signs 1 0xb374) = box30336_8_gram3_run0 :=
  box30336_8_gram3_run0_eq

def box30336_8_gram3 : Tree 12 := .close 1 0xb374
private theorem box30336_8_gram3_checked : box30336_8_gram3.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram2_left = true :=
  Tree.checkToFrom_close_eq box30336_8_gram3_run (by decide +kernel)

private def box30336_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram2_right.bind (run row30336Orientation.signs 32 0x54a774a575b475a474b1547154a7b1a575b471b475a471a4ba9474b1ba91b971b471547154a7b1a575b471a4ba9474b1ba91b971b471547175b491b491a471a4a974a17474b1b471547171a4a19771a4a974))).map Grid.toRows)
private def box30336_8_gram4_run0 : Option (Grid 12) := box30336_8_gram4_run0Rows.map Grid.ofRows
private theorem box30336_8_gram4_run0_eq : (box30336_8_gram2_right.bind (run row30336Orientation.signs 32 0x54a774a575b475a474b1547154a7b1a575b471b475a471a4ba9474b1ba91b971b471547154a7b1a575b471a4ba9474b1ba91b971b471547175b491b491a471a4a974a17474b1b471547171a4a19771a4a974)) = box30336_8_gram4_run0 := by decide +kernel

private def box30336_8_gram4_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram4_run0.bind (run row30336Orientation.signs 9 0x54a774a575b475a474b1547154a7b1a575b4))).map Grid.toRows)
private def box30336_8_gram4_run32 : Option (Grid 12) := box30336_8_gram4_run32Rows.map Grid.ofRows
private theorem box30336_8_gram4_run32_eq : (box30336_8_gram4_run0.bind (run row30336Orientation.signs 9 0x54a774a575b475a474b1547154a7b1a575b4)) = box30336_8_gram4_run32 := by decide +kernel

private theorem box30336_8_gram4_run : box30336_8_gram2_right.bind (run row30336Orientation.signs 41 0x54a774a575b475a474b1547154a7b1a575b471b475a471a4ba9474b1ba91b971b471547154a7b1a575b471a4ba9474b1ba91b971b471547175b491b491a471a4a974a17474b1b471547171a4a19771a4a974) = box30336_8_gram4_run32 :=
  run_from_eq row30336Orientation.signs 32 9 0x54a774a575b475a474b1547154a7b1a575b471b475a471a4ba9474b1ba91b971b471547154a7b1a575b471a4ba9474b1ba91b971b471547175b491b491a471a4a974a17474b1b471547171a4a19771a4a974 box30336_8_gram4_run0_eq (box30336_8_gram4_run32_eq)

def box30336_8_gram4 : Tree 12 := .close 41 0x54a774a575b475a474b1547154a7b1a575b471b475a471a4ba9474b1ba91b971b471547154a7b1a575b471a4ba9474b1ba91b971b471547175b491b491a471a4a974a17474b1b471547171a4a19771a4a974
private theorem box30336_8_gram4_checked : box30336_8_gram4.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram2_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram4_run (by decide +kernel)

def box30336_8_gram2 : Tree 12 := .split 3 0xa1b4ba83b387 4 7 (-160892363325204) box30336_8_gram3 box30336_8_gram4
private theorem box30336_8_gram2_checked : box30336_8_gram2.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram2_run box30336_8_gram2_left_eq box30336_8_gram2_right_eq box30336_8_gram3_checked box30336_8_gram4_checked

private def box30336_8_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram1_right.bind (run row30336Orientation.signs 32 0xa873a863876363a2a362a63276918741321063b8a3b731b7b6a72196b1a581b471b491a471a4ba94a6946184a974817474b1ba91b6917691b971b47192a882a681b491a471a4a6946184a974a174817474b1b47171a474b1a19771a4a19771a4a1988194a984986474a86487))).map Grid.toRows)
private def box30336_8_gram5_run0 : Option (Grid 12) := box30336_8_gram5_run0Rows.map Grid.ofRows
private theorem box30336_8_gram5_run0_eq : (box30336_8_gram1_right.bind (run row30336Orientation.signs 32 0xa873a863876363a2a362a63276918741321063b8a3b731b7b6a72196b1a581b471b491a471a4ba94a6946184a974817474b1ba91b6917691b971b47192a882a681b491a471a4a6946184a974a174817474b1b47171a474b1a19771a4a19771a4a1988194a984986474a86487)) = box30336_8_gram5_run0 := by decide +kernel

private def box30336_8_gram5_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30336_8_gram5_run0.bind (run row30336Orientation.signs 22 0xa873a863876363a2a362a63276918741321063b8a3b731b7b6a72196b1a581b471b491a471a4ba94a6946184))).map Grid.toRows)
private def box30336_8_gram5_run32 : Option (Grid 12) := box30336_8_gram5_run32Rows.map Grid.ofRows
private theorem box30336_8_gram5_run32_eq : (box30336_8_gram5_run0.bind (run row30336Orientation.signs 22 0xa873a863876363a2a362a63276918741321063b8a3b731b7b6a72196b1a581b471b491a471a4ba94a6946184)) = box30336_8_gram5_run32 := by decide +kernel

private theorem box30336_8_gram5_run : box30336_8_gram1_right.bind (run row30336Orientation.signs 54 0xa873a863876363a2a362a63276918741321063b8a3b731b7b6a72196b1a581b471b491a471a4ba94a6946184a974817474b1ba91b6917691b971b47192a882a681b491a471a4a6946184a974a174817474b1b47171a474b1a19771a4a19771a4a1988194a984986474a86487) = box30336_8_gram5_run32 :=
  run_from_eq row30336Orientation.signs 32 22 0xa873a863876363a2a362a63276918741321063b8a3b731b7b6a72196b1a581b471b491a471a4ba94a6946184a974817474b1ba91b6917691b971b47192a882a681b491a471a4a6946184a974a174817474b1b47171a474b1a19771a4a19771a4a1988194a984986474a86487 box30336_8_gram5_run0_eq (box30336_8_gram5_run32_eq)

def box30336_8_gram5 : Tree 12 := .close 54 0xa873a863876363a2a362a63276918741321063b8a3b731b7b6a72196b1a581b471b491a471a4ba94a6946184a974817474b1ba91b6917691b971b47192a882a681b491a471a4a6946184a974a174817474b1b47171a474b1a19771a4a19771a4a1988194a984986474a86487
private theorem box30336_8_gram5_checked : box30336_8_gram5.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram1_right = true :=
  Tree.checkToFrom_close_eq box30336_8_gram5_run (by decide +kernel)

def box30336_8_gram1 : Tree 12 := .split 4 0x75b471b487a4b374 7 8 (81307731283696) box30336_8_gram2 box30336_8_gram5
theorem box30336_8_gram1_checked : box30336_8_gram1.checkToFrom row30336Orientation.signs (fun _ => false) box30336_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box30336_8_gram1_run box30336_8_gram1_left_eq box30336_8_gram1_right_eq box30336_8_gram2_checked box30336_8_gram5_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
