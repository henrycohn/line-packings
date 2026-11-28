module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27688Box13.Bounds

/-! # Gram checks for row 27688 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27688_13_gram18_run : box27688_13_gram17_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram17_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram17_left

private def box27688_13_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram17_left 0 0 3 7 (46538611935024) false).map Grid.toRows)
private def box27688_13_gram18_left : Option (Grid 12) := box27688_13_gram18_leftRows.map Grid.ofRows
private theorem box27688_13_gram18_left_eq : splitChild? row27688Orientation.signs box27688_13_gram17_left 0 0 3 7 (46538611935024) false = box27688_13_gram18_left := by decide +kernel

private def box27688_13_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram17_left 0 0 3 7 (46538611935024) true).map Grid.toRows)
private def box27688_13_gram18_right : Option (Grid 12) := box27688_13_gram18_rightRows.map Grid.ofRows
private theorem box27688_13_gram18_right_eq : splitChild? row27688Orientation.signs box27688_13_gram17_left 0 0 3 7 (46538611935024) true = box27688_13_gram18_right := by decide +kernel

private theorem box27688_13_gram19_run : box27688_13_gram18_left.bind (run row27688Orientation.signs 0 0x0) = box27688_13_gram18_left :=
  run_from_zero row27688Orientation.signs 0 box27688_13_gram18_left

private def box27688_13_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram18_left 0 0 1 7 (-104269197212973) false).map Grid.toRows)
private def box27688_13_gram19_left : Option (Grid 12) := box27688_13_gram19_leftRows.map Grid.ofRows
private theorem box27688_13_gram19_left_eq : splitChild? row27688Orientation.signs box27688_13_gram18_left 0 0 1 7 (-104269197212973) false = box27688_13_gram19_left := by decide +kernel

private def box27688_13_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram18_left 0 0 1 7 (-104269197212973) true).map Grid.toRows)
private def box27688_13_gram19_right : Option (Grid 12) := box27688_13_gram19_rightRows.map Grid.ofRows
private theorem box27688_13_gram19_right_eq : splitChild? row27688Orientation.signs box27688_13_gram18_left 0 0 1 7 (-104269197212973) true = box27688_13_gram19_right := by decide +kernel

private def box27688_13_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram19_left.bind (run row27688Orientation.signs 4 0xb397917340314371))).map Grid.toRows)
private def box27688_13_gram20_run0 : Option (Grid 12) := box27688_13_gram20_run0Rows.map Grid.ofRows
private theorem box27688_13_gram20_run0_eq : (box27688_13_gram19_left.bind (run row27688Orientation.signs 4 0xb397917340314371)) = box27688_13_gram20_run0 := by decide +kernel

private theorem box27688_13_gram20_run : box27688_13_gram19_left.bind (run row27688Orientation.signs 4 0xb397917340314371) = box27688_13_gram20_run0 :=
  box27688_13_gram20_run0_eq

private def box27688_13_gram20_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram20_run0 0 0 3 7 (37110452018676) false).map Grid.toRows)
private def box27688_13_gram20_left : Option (Grid 12) := box27688_13_gram20_leftRows.map Grid.ofRows
private theorem box27688_13_gram20_left_eq : splitChild? row27688Orientation.signs box27688_13_gram20_run0 0 0 3 7 (37110452018676) false = box27688_13_gram20_left := by decide +kernel

private def box27688_13_gram20_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram20_run0 0 0 3 7 (37110452018676) true).map Grid.toRows)
private def box27688_13_gram20_right : Option (Grid 12) := box27688_13_gram20_rightRows.map Grid.ofRows
private theorem box27688_13_gram20_right_eq : splitChild? row27688Orientation.signs box27688_13_gram20_run0 0 0 3 7 (37110452018676) true = box27688_13_gram20_right := by decide +kernel

private def box27688_13_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram20_left.bind (run row27688Orientation.signs 13 0xb573b39775a19740a173907340319740a387b193914343717031))).map Grid.toRows)
private def box27688_13_gram21_run0 : Option (Grid 12) := box27688_13_gram21_run0Rows.map Grid.ofRows
private theorem box27688_13_gram21_run0_eq : (box27688_13_gram20_left.bind (run row27688Orientation.signs 13 0xb573b39775a19740a173907340319740a387b193914343717031)) = box27688_13_gram21_run0 := by decide +kernel

private theorem box27688_13_gram21_run : box27688_13_gram20_left.bind (run row27688Orientation.signs 13 0xb573b39775a19740a173907340319740a387b193914343717031) = box27688_13_gram21_run0 :=
  box27688_13_gram21_run0_eq

private def box27688_13_gram21_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram21_run0 0 0 1 7 (-109739690435162) false).map Grid.toRows)
private def box27688_13_gram21_left : Option (Grid 12) := box27688_13_gram21_leftRows.map Grid.ofRows
private theorem box27688_13_gram21_left_eq : splitChild? row27688Orientation.signs box27688_13_gram21_run0 0 0 1 7 (-109739690435162) false = box27688_13_gram21_left := by decide +kernel

private def box27688_13_gram21_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram21_run0 0 0 1 7 (-109739690435162) true).map Grid.toRows)
private def box27688_13_gram21_right : Option (Grid 12) := box27688_13_gram21_rightRows.map Grid.ofRows
private theorem box27688_13_gram21_right_eq : splitChild? row27688Orientation.signs box27688_13_gram21_run0 0 0 1 7 (-109739690435162) true = box27688_13_gram21_right := by decide +kernel

private def box27688_13_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram21_left.bind (run row27688Orientation.signs 32 0xb194917491b3b49397b1b7a1b341b43191b7b397b1a5b493b1739173a152b3719740b39752b6b1a5b573b2739073b3719740b397a287b1a575a3b573b1732173907375a1b3718271403132709740b1a5a17381734371327175317031))).map Grid.toRows)
private def box27688_13_gram22_run0 : Option (Grid 12) := box27688_13_gram22_run0Rows.map Grid.ofRows
private theorem box27688_13_gram22_run0_eq : (box27688_13_gram21_left.bind (run row27688Orientation.signs 32 0xb194917491b3b49397b1b7a1b341b43191b7b397b1a5b493b1739173a152b3719740b39752b6b1a5b573b2739073b3719740b397a287b1a575a3b573b1732173907375a1b3718271403132709740b1a5a17381734371327175317031)) = box27688_13_gram22_run0 := by decide +kernel

private def box27688_13_gram22_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram22_run0.bind (run row27688Orientation.signs 14 0xb194917491b3b49397b1b7a1b341b43191b7b397b1a5b493b1739173))).map Grid.toRows)
private def box27688_13_gram22_run32 : Option (Grid 12) := box27688_13_gram22_run32Rows.map Grid.ofRows
private theorem box27688_13_gram22_run32_eq : (box27688_13_gram22_run0.bind (run row27688Orientation.signs 14 0xb194917491b3b49397b1b7a1b341b43191b7b397b1a5b493b1739173)) = box27688_13_gram22_run32 := by decide +kernel

private theorem box27688_13_gram22_run : box27688_13_gram21_left.bind (run row27688Orientation.signs 46 0xb194917491b3b49397b1b7a1b341b43191b7b397b1a5b493b1739173a152b3719740b39752b6b1a5b573b2739073b3719740b397a287b1a575a3b573b1732173907375a1b3718271403132709740b1a5a17381734371327175317031) = box27688_13_gram22_run32 :=
  run_from_eq row27688Orientation.signs 32 14 0xb194917491b3b49397b1b7a1b341b43191b7b397b1a5b493b1739173a152b3719740b39752b6b1a5b573b2739073b3719740b397a287b1a575a3b573b1732173907375a1b3718271403132709740b1a5a17381734371327175317031 box27688_13_gram22_run0_eq (box27688_13_gram22_run32_eq)

def box27688_13_gram22 : Tree 12 := .close 46 0xb194917491b3b49397b1b7a1b341b43191b7b397b1a5b493b1739173a152b3719740b39752b6b1a5b573b2739073b3719740b397a287b1a575a3b573b1732173907375a1b3718271403132709740b1a5a17381734371327175317031
private theorem box27688_13_gram22_checked : box27688_13_gram22.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram21_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram22_run (by decide +kernel)

private def box27688_13_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram21_right.bind (run row27688Orientation.signs 32 0x71b9b1a5b7a39173a15252a1b371a371a25152b6b1a5b273a152b571b371b39752b6b573b273b1737532b3719740b397a28752b6b1a575a3b573b27382732173907375a1403132709740a173907343717031))).map Grid.toRows)
private def box27688_13_gram23_run0 : Option (Grid 12) := box27688_13_gram23_run0Rows.map Grid.ofRows
private theorem box27688_13_gram23_run0_eq : (box27688_13_gram21_right.bind (run row27688Orientation.signs 32 0x71b9b1a5b7a39173a15252a1b371a371a25152b6b1a5b273a152b571b371b39752b6b573b273b1737532b3719740b397a28752b6b1a575a3b573b27382732173907375a1403132709740a173907343717031)) = box27688_13_gram23_run0 := by decide +kernel

private def box27688_13_gram23_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram23_run0.bind (run row27688Orientation.signs 9 0x71b9b1a5b7a39173a15252a1b371a371a251))).map Grid.toRows)
private def box27688_13_gram23_run32 : Option (Grid 12) := box27688_13_gram23_run32Rows.map Grid.ofRows
private theorem box27688_13_gram23_run32_eq : (box27688_13_gram23_run0.bind (run row27688Orientation.signs 9 0x71b9b1a5b7a39173a15252a1b371a371a251)) = box27688_13_gram23_run32 := by decide +kernel

private theorem box27688_13_gram23_run : box27688_13_gram21_right.bind (run row27688Orientation.signs 41 0x71b9b1a5b7a39173a15252a1b371a371a25152b6b1a5b273a152b571b371b39752b6b573b273b1737532b3719740b397a28752b6b1a575a3b573b27382732173907375a1403132709740a173907343717031) = box27688_13_gram23_run32 :=
  run_from_eq row27688Orientation.signs 32 9 0x71b9b1a5b7a39173a15252a1b371a371a25152b6b1a5b273a152b571b371b39752b6b573b273b1737532b3719740b397a28752b6b1a575a3b573b27382732173907375a1403132709740a173907343717031 box27688_13_gram23_run0_eq (box27688_13_gram23_run32_eq)

def box27688_13_gram23 : Tree 12 := .close 41 0x71b9b1a5b7a39173a15252a1b371a371a25152b6b1a5b273a152b571b371b39752b6b573b273b1737532b3719740b397a28752b6b1a575a3b573b27382732173907375a1403132709740a173907343717031
private theorem box27688_13_gram23_checked : box27688_13_gram23.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram21_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram23_run (by decide +kernel)

def box27688_13_gram21 : Tree 12 := .split 13 0xb573b39775a19740a173907340319740a387b193914343717031 1 7 (-109739690435162) box27688_13_gram22 box27688_13_gram23
private theorem box27688_13_gram21_checked : box27688_13_gram21.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram20_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram21_run box27688_13_gram21_left_eq box27688_13_gram21_right_eq box27688_13_gram22_checked box27688_13_gram23_checked

private def box27688_13_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram20_right.bind (run row27688Orientation.signs 32 0x327575a3527353727352753252b6b26575a3b573b2735371b397528752b6b37575a3b57353719740b39775a382739073403132709740a3874371327175317031))).map Grid.toRows)
private def box27688_13_gram24_run0 : Option (Grid 12) := box27688_13_gram24_run0Rows.map Grid.ofRows
private theorem box27688_13_gram24_run0_eq : (box27688_13_gram20_right.bind (run row27688Orientation.signs 32 0x327575a3527353727352753252b6b26575a3b573b2735371b397528752b6b37575a3b57353719740b39775a382739073403132709740a3874371327175317031)) = box27688_13_gram24_run0 := by decide +kernel

private theorem box27688_13_gram24_run : box27688_13_gram20_right.bind (run row27688Orientation.signs 32 0x327575a3527353727352753252b6b26575a3b573b2735371b397528752b6b37575a3b57353719740b39775a382739073403132709740a3874371327175317031) = box27688_13_gram24_run0 :=
  box27688_13_gram24_run0_eq

def box27688_13_gram24 : Tree 12 := .close 32 0x327575a3527353727352753252b6b26575a3b573b2735371b397528752b6b37575a3b57353719740b39775a382739073403132709740a3874371327175317031
private theorem box27688_13_gram24_checked : box27688_13_gram24.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram20_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram24_run (by decide +kernel)

def box27688_13_gram20 : Tree 12 := .split 4 0xb397917340314371 3 7 (37110452018676) box27688_13_gram21 box27688_13_gram24
private theorem box27688_13_gram20_checked : box27688_13_gram20.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram19_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram20_run box27688_13_gram20_left_eq box27688_13_gram20_right_eq box27688_13_gram21_checked box27688_13_gram24_checked

private def box27688_13_gram25_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram19_right.bind (run row27688Orientation.signs 2 0xb1a2a187))).map Grid.toRows)
private def box27688_13_gram25_run0 : Option (Grid 12) := box27688_13_gram25_run0Rows.map Grid.ofRows
private theorem box27688_13_gram25_run0_eq : (box27688_13_gram19_right.bind (run row27688Orientation.signs 2 0xb1a2a187)) = box27688_13_gram25_run0 := by decide +kernel

private theorem box27688_13_gram25_run : box27688_13_gram19_right.bind (run row27688Orientation.signs 2 0xb1a2a187) = box27688_13_gram25_run0 :=
  box27688_13_gram25_run0_eq

private def box27688_13_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram25_run0 0 0 3 7 (37110452018676) false).map Grid.toRows)
private def box27688_13_gram25_left : Option (Grid 12) := box27688_13_gram25_leftRows.map Grid.ofRows
private theorem box27688_13_gram25_left_eq : splitChild? row27688Orientation.signs box27688_13_gram25_run0 0 0 3 7 (37110452018676) false = box27688_13_gram25_left := by decide +kernel

private def box27688_13_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram25_run0 0 0 3 7 (37110452018676) true).map Grid.toRows)
private def box27688_13_gram25_right : Option (Grid 12) := box27688_13_gram25_rightRows.map Grid.ofRows
private theorem box27688_13_gram25_right_eq : splitChild? row27688Orientation.signs box27688_13_gram25_run0 0 0 3 7 (37110452018676) true = box27688_13_gram25_right := by decide +kernel

private def box27688_13_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram25_left.bind (run row27688Orientation.signs 18 0xb173b3719740b193b3719140b1a5b57375a3a17375a14031a387a1878173914343717031))).map Grid.toRows)
private def box27688_13_gram26_run0 : Option (Grid 12) := box27688_13_gram26_run0Rows.map Grid.ofRows
private theorem box27688_13_gram26_run0_eq : (box27688_13_gram25_left.bind (run row27688Orientation.signs 18 0xb173b3719740b193b3719140b1a5b57375a3a17375a14031a387a1878173914343717031)) = box27688_13_gram26_run0 := by decide +kernel

private theorem box27688_13_gram26_run : box27688_13_gram25_left.bind (run row27688Orientation.signs 18 0xb173b3719740b193b3719140b1a5b57375a3a17375a14031a387a1878173914343717031) = box27688_13_gram26_run0 :=
  box27688_13_gram26_run0_eq

private def box27688_13_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram26_run0 0 0 1 7 (-98798703990784) false).map Grid.toRows)
private def box27688_13_gram26_left : Option (Grid 12) := box27688_13_gram26_leftRows.map Grid.ofRows
private theorem box27688_13_gram26_left_eq : splitChild? row27688Orientation.signs box27688_13_gram26_run0 0 0 1 7 (-98798703990784) false = box27688_13_gram26_left := by decide +kernel

private def box27688_13_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram26_run0 0 0 1 7 (-98798703990784) true).map Grid.toRows)
private def box27688_13_gram26_right : Option (Grid 12) := box27688_13_gram26_rightRows.map Grid.ofRows
private theorem box27688_13_gram26_right_eq : splitChild? row27688Orientation.signs box27688_13_gram26_run0 0 0 1 7 (-98798703990784) true = box27688_13_gram26_right := by decide +kernel

private def box27688_13_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram26_left.bind (run row27688Orientation.signs 32 0xba5353a2b562a352b2a152a1b571a251b34175215321321052b6b276b1a521a575a3b493b273b173a152b571b3715321b39752b6b1a5b573b273b173a15276327532b371974063b9b39752b6b1a5b573b273b1739073b371974096b7b397b197a287b1a58273217390736372b571403132709740b197a187907343717031))).map Grid.toRows)
private def box27688_13_gram27_run0 : Option (Grid 12) := box27688_13_gram27_run0Rows.map Grid.ofRows
private theorem box27688_13_gram27_run0_eq : (box27688_13_gram26_left.bind (run row27688Orientation.signs 32 0xba5353a2b562a352b2a152a1b571a251b34175215321321052b6b276b1a521a575a3b493b273b173a152b571b3715321b39752b6b1a5b573b273b173a15276327532b371974063b9b39752b6b1a5b573b273b1739073b371974096b7b397b197a287b1a58273217390736372b571403132709740b197a187907343717031)) = box27688_13_gram27_run0 := by decide +kernel

private def box27688_13_gram27_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram27_run0.bind (run row27688Orientation.signs 31 0xba5353a2b562a352b2a152a1b571a251b34175215321321052b6b276b1a521a575a3b493b273b173a152b571b3715321b39752b6b1a5b573b273b173a152))).map Grid.toRows)
private def box27688_13_gram27_run32 : Option (Grid 12) := box27688_13_gram27_run32Rows.map Grid.ofRows
private theorem box27688_13_gram27_run32_eq : (box27688_13_gram27_run0.bind (run row27688Orientation.signs 31 0xba5353a2b562a352b2a152a1b571a251b34175215321321052b6b276b1a521a575a3b493b273b173a152b571b3715321b39752b6b1a5b573b273b173a152)) = box27688_13_gram27_run32 := by decide +kernel

private theorem box27688_13_gram27_run : box27688_13_gram26_left.bind (run row27688Orientation.signs 63 0xba5353a2b562a352b2a152a1b571a251b34175215321321052b6b276b1a521a575a3b493b273b173a152b571b3715321b39752b6b1a5b573b273b173a15276327532b371974063b9b39752b6b1a5b573b273b1739073b371974096b7b397b197a287b1a58273217390736372b571403132709740b197a187907343717031) = box27688_13_gram27_run32 :=
  run_from_eq row27688Orientation.signs 32 31 0xba5353a2b562a352b2a152a1b571a251b34175215321321052b6b276b1a521a575a3b493b273b173a152b571b3715321b39752b6b1a5b573b273b173a15276327532b371974063b9b39752b6b1a5b573b273b1739073b371974096b7b397b197a287b1a58273217390736372b571403132709740b197a187907343717031 box27688_13_gram27_run0_eq (box27688_13_gram27_run32_eq)

def box27688_13_gram27 : Tree 12 := .close 63 0xba5353a2b562a352b2a152a1b571a251b34175215321321052b6b276b1a521a575a3b493b273b173a152b571b3715321b39752b6b1a5b573b273b173a15276327532b371974063b9b39752b6b1a5b573b273b1739073b371974096b7b397b197a287b1a58273217390736372b571403132709740b197a187907343717031
private theorem box27688_13_gram27_checked : box27688_13_gram27.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram26_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram27_run (by decide +kernel)

private def box27688_13_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram26_right.bind (run row27688Orientation.signs 32 0x21b661a5a675b193a67376537632753275a152a1b37153216370914063b7b39752b6b1a521a56072a1527632b571974063b7b39752b6b273b173907376327532b571b371974063b996b7b39752b6b573b273b1739073b3719740b397b197a287b1a58273527321739043b571403132709740b197a187a17391439043758143717031))).map Grid.toRows)
private def box27688_13_gram28_run0 : Option (Grid 12) := box27688_13_gram28_run0Rows.map Grid.ofRows
private theorem box27688_13_gram28_run0_eq : (box27688_13_gram26_right.bind (run row27688Orientation.signs 32 0x21b661a5a675b193a67376537632753275a152a1b37153216370914063b7b39752b6b1a521a56072a1527632b571974063b7b39752b6b273b173907376327532b571b371974063b996b7b39752b6b573b273b1739073b3719740b397b197a287b1a58273527321739043b571403132709740b197a187a17391439043758143717031)) = box27688_13_gram28_run0 := by decide +kernel

private def box27688_13_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram28_run0.bind (run row27688Orientation.signs 32 0x21b661a5a675b193a67376537632753275a152a1b37153216370914063b7b39752b6b1a521a56072a1527632b571974063b7b39752b6b273b173907376327532b571))).map Grid.toRows)
private def box27688_13_gram28_run32 : Option (Grid 12) := box27688_13_gram28_run32Rows.map Grid.ofRows
private theorem box27688_13_gram28_run32_eq : (box27688_13_gram28_run0.bind (run row27688Orientation.signs 32 0x21b661a5a675b193a67376537632753275a152a1b37153216370914063b7b39752b6b1a521a56072a1527632b571974063b7b39752b6b273b173907376327532b571)) = box27688_13_gram28_run32 := by decide +kernel

private def box27688_13_gram28_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram28_run32.bind (run row27688Orientation.signs 1 0x21b6))).map Grid.toRows)
private def box27688_13_gram28_run64 : Option (Grid 12) := box27688_13_gram28_run64Rows.map Grid.ofRows
private theorem box27688_13_gram28_run64_eq : (box27688_13_gram28_run32.bind (run row27688Orientation.signs 1 0x21b6)) = box27688_13_gram28_run64 := by decide +kernel

private theorem box27688_13_gram28_run : box27688_13_gram26_right.bind (run row27688Orientation.signs 65 0x21b661a5a675b193a67376537632753275a152a1b37153216370914063b7b39752b6b1a521a56072a1527632b571974063b7b39752b6b273b173907376327532b571b371974063b996b7b39752b6b573b273b1739073b3719740b397b197a287b1a58273527321739043b571403132709740b197a187a17391439043758143717031) = box27688_13_gram28_run64 :=
  run_from_eq row27688Orientation.signs 32 33 0x21b661a5a675b193a67376537632753275a152a1b37153216370914063b7b39752b6b1a521a56072a1527632b571974063b7b39752b6b273b173907376327532b571b371974063b996b7b39752b6b573b273b1739073b3719740b397b197a287b1a58273527321739043b571403132709740b197a187a17391439043758143717031 box27688_13_gram28_run0_eq (run_from_eq row27688Orientation.signs 32 1 0x21b661a5a675b193a67376537632753275a152a1b37153216370914063b7b39752b6b1a521a56072a1527632b571974063b7b39752b6b273b173907376327532b571 box27688_13_gram28_run32_eq (box27688_13_gram28_run64_eq))

def box27688_13_gram28 : Tree 12 := .close 65 0x21b661a5a675b193a67376537632753275a152a1b37153216370914063b7b39752b6b1a521a56072a1527632b571974063b7b39752b6b273b173907376327532b571b371974063b996b7b39752b6b573b273b1739073b3719740b397b197a287b1a58273527321739043b571403132709740b197a187a17391439043758143717031
private theorem box27688_13_gram28_checked : box27688_13_gram28.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram26_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram28_run (by decide +kernel)

def box27688_13_gram26 : Tree 12 := .split 18 0xb173b3719740b193b3719140b1a5b57375a3a17375a14031a387a1878173914343717031 1 7 (-98798703990784) box27688_13_gram27 box27688_13_gram28
private theorem box27688_13_gram26_checked : box27688_13_gram26.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram25_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram26_run box27688_13_gram26_left_eq box27688_13_gram26_right_eq box27688_13_gram27_checked box27688_13_gram28_checked

private def box27688_13_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram25_right.bind (run row27688Orientation.signs 20 0xb39752b675a3b573b27352739740b397b375907350735371974075a3637240313270a38743717031))).map Grid.toRows)
private def box27688_13_gram29_run0 : Option (Grid 12) := box27688_13_gram29_run0Rows.map Grid.ofRows
private theorem box27688_13_gram29_run0_eq : (box27688_13_gram25_right.bind (run row27688Orientation.signs 20 0xb39752b675a3b573b27352739740b397b375907350735371974075a3637240313270a38743717031)) = box27688_13_gram29_run0 := by decide +kernel

private theorem box27688_13_gram29_run : box27688_13_gram25_right.bind (run row27688Orientation.signs 20 0xb39752b675a3b573b27352739740b397b375907350735371974075a3637240313270a38743717031) = box27688_13_gram29_run0 :=
  box27688_13_gram29_run0_eq

private def box27688_13_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram29_run0 0 0 1 7 (-98798703990784) false).map Grid.toRows)
private def box27688_13_gram29_left : Option (Grid 12) := box27688_13_gram29_leftRows.map Grid.ofRows
private theorem box27688_13_gram29_left_eq : splitChild? row27688Orientation.signs box27688_13_gram29_run0 0 0 1 7 (-98798703990784) false = box27688_13_gram29_left := by decide +kernel

private def box27688_13_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram29_run0 0 0 1 7 (-98798703990784) true).map Grid.toRows)
private def box27688_13_gram29_right : Option (Grid 12) := box27688_13_gram29_rightRows.map Grid.ofRows
private theorem box27688_13_gram29_right_eq : splitChild? row27688Orientation.signs box27688_13_gram29_run0 0 0 1 7 (-98798703990784) true = box27688_13_gram29_right := by decide +kernel

private def box27688_13_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram29_left.bind (run row27688Orientation.signs 32 0xb275b765b26575a3b573b2735273b7635372b56263527632753263b9b39752b6b26575a39673b573b273527376b2635296703270974052b6b3a5b265b2735273907376b260526371537132717031))).map Grid.toRows)
private def box27688_13_gram30_run0 : Option (Grid 12) := box27688_13_gram30_run0Rows.map Grid.ofRows
private theorem box27688_13_gram30_run0_eq : (box27688_13_gram29_left.bind (run row27688Orientation.signs 32 0xb275b765b26575a3b573b2735273b7635372b56263527632753263b9b39752b6b26575a39673b573b273527376b2635296703270974052b6b3a5b265b2735273907376b260526371537132717031)) = box27688_13_gram30_run0 := by decide +kernel

private def box27688_13_gram30_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram30_run0.bind (run row27688Orientation.signs 7 0xb275b765b26575a3b573b2735273))).map Grid.toRows)
private def box27688_13_gram30_run32 : Option (Grid 12) := box27688_13_gram30_run32Rows.map Grid.ofRows
private theorem box27688_13_gram30_run32_eq : (box27688_13_gram30_run0.bind (run row27688Orientation.signs 7 0xb275b765b26575a3b573b2735273)) = box27688_13_gram30_run32 := by decide +kernel

private theorem box27688_13_gram30_run : box27688_13_gram29_left.bind (run row27688Orientation.signs 39 0xb275b765b26575a3b573b2735273b7635372b56263527632753263b9b39752b6b26575a39673b573b273527376b2635296703270974052b6b3a5b265b2735273907376b260526371537132717031) = box27688_13_gram30_run32 :=
  run_from_eq row27688Orientation.signs 32 7 0xb275b765b26575a3b573b2735273b7635372b56263527632753263b9b39752b6b26575a39673b573b273527376b2635296703270974052b6b3a5b265b2735273907376b260526371537132717031 box27688_13_gram30_run0_eq (box27688_13_gram30_run32_eq)

def box27688_13_gram30 : Tree 12 := .close 39 0xb275b765b26575a3b573b2735273b7635372b56263527632753263b9b39752b6b26575a39673b573b273527376b2635296703270974052b6b3a5b265b2735273907376b260526371537132717031
private theorem box27688_13_gram30_checked : box27688_13_gram30.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram29_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram30_run (by decide +kernel)

private def box27688_13_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram29_right.bind (run row27688Orientation.signs 13 0x71527532325152b6b573b273527321733270b3a575a353717031))).map Grid.toRows)
private def box27688_13_gram31_run0 : Option (Grid 12) := box27688_13_gram31_run0Rows.map Grid.ofRows
private theorem box27688_13_gram31_run0_eq : (box27688_13_gram29_right.bind (run row27688Orientation.signs 13 0x71527532325152b6b573b273527321733270b3a575a353717031)) = box27688_13_gram31_run0 := by decide +kernel

private theorem box27688_13_gram31_run : box27688_13_gram29_right.bind (run row27688Orientation.signs 13 0x71527532325152b6b573b273527321733270b3a575a353717031) = box27688_13_gram31_run0 :=
  box27688_13_gram31_run0_eq

def box27688_13_gram31 : Tree 12 := .close 13 0x71527532325152b6b573b273527321733270b3a575a353717031
private theorem box27688_13_gram31_checked : box27688_13_gram31.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram29_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram31_run (by decide +kernel)

def box27688_13_gram29 : Tree 12 := .split 20 0xb39752b675a3b573b27352739740b397b375907350735371974075a3637240313270a38743717031 1 7 (-98798703990784) box27688_13_gram30 box27688_13_gram31
private theorem box27688_13_gram29_checked : box27688_13_gram29.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram25_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram29_run box27688_13_gram29_left_eq box27688_13_gram29_right_eq box27688_13_gram30_checked box27688_13_gram31_checked

def box27688_13_gram25 : Tree 12 := .split 2 0xb1a2a187 3 7 (37110452018676) box27688_13_gram26 box27688_13_gram29
private theorem box27688_13_gram25_checked : box27688_13_gram25.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram19_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram25_run box27688_13_gram25_left_eq box27688_13_gram25_right_eq box27688_13_gram26_checked box27688_13_gram29_checked

def box27688_13_gram19 : Tree 12 := .split 0 0x0 1 7 (-104269197212973) box27688_13_gram20 box27688_13_gram25
private theorem box27688_13_gram19_checked : box27688_13_gram19.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram18_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram19_run box27688_13_gram19_left_eq box27688_13_gram19_right_eq box27688_13_gram20_checked box27688_13_gram25_checked

private def box27688_13_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram18_right.bind (run row27688Orientation.signs 8 0x75a35073537175a3a387327175317031))).map Grid.toRows)
private def box27688_13_gram32_run0 : Option (Grid 12) := box27688_13_gram32_run0Rows.map Grid.ofRows
private theorem box27688_13_gram32_run0_eq : (box27688_13_gram18_right.bind (run row27688Orientation.signs 8 0x75a35073537175a3a387327175317031)) = box27688_13_gram32_run0 := by decide +kernel

private theorem box27688_13_gram32_run : box27688_13_gram18_right.bind (run row27688Orientation.signs 8 0x75a35073537175a3a387327175317031) = box27688_13_gram32_run0 :=
  box27688_13_gram32_run0_eq

private def box27688_13_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram32_run0 0 0 1 7 (-104269197212973) false).map Grid.toRows)
private def box27688_13_gram32_left : Option (Grid 12) := box27688_13_gram32_leftRows.map Grid.ofRows
private theorem box27688_13_gram32_left_eq : splitChild? row27688Orientation.signs box27688_13_gram32_run0 0 0 1 7 (-104269197212973) false = box27688_13_gram32_left := by decide +kernel

private def box27688_13_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram32_run0 0 0 1 7 (-104269197212973) true).map Grid.toRows)
private def box27688_13_gram32_right : Option (Grid 12) := box27688_13_gram32_rightRows.map Grid.ofRows
private theorem box27688_13_gram32_right_eq : splitChild? row27688Orientation.signs box27688_13_gram32_run0 0 0 1 7 (-104269197212973) true = box27688_13_gram32_right := by decide +kernel

private def box27688_13_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram32_left.bind (run row27688Orientation.signs 12 0xa8757583857373a885a753a7a387a37575a3537173517531))).map Grid.toRows)
private def box27688_13_gram33_run0 : Option (Grid 12) := box27688_13_gram33_run0Rows.map Grid.ofRows
private theorem box27688_13_gram33_run0_eq : (box27688_13_gram32_left.bind (run row27688Orientation.signs 12 0xa8757583857373a885a753a7a387a37575a3537173517531)) = box27688_13_gram33_run0 := by decide +kernel

private theorem box27688_13_gram33_run : box27688_13_gram32_left.bind (run row27688Orientation.signs 12 0xa8757583857373a885a753a7a387a37575a3537173517531) = box27688_13_gram33_run0 :=
  box27688_13_gram33_run0_eq

def box27688_13_gram33 : Tree 12 := .close 12 0xa8757583857373a885a753a7a387a37575a3537173517531
private theorem box27688_13_gram33_checked : box27688_13_gram33.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram32_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram33_run (by decide +kernel)

private def box27688_13_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram32_right.bind (run row27688Orientation.signs 2 0x40314371))).map Grid.toRows)
private def box27688_13_gram34_run0 : Option (Grid 12) := box27688_13_gram34_run0Rows.map Grid.ofRows
private theorem box27688_13_gram34_run0_eq : (box27688_13_gram32_right.bind (run row27688Orientation.signs 2 0x40314371)) = box27688_13_gram34_run0 := by decide +kernel

private theorem box27688_13_gram34_run : box27688_13_gram32_right.bind (run row27688Orientation.signs 2 0x40314371) = box27688_13_gram34_run0 :=
  box27688_13_gram34_run0_eq

private def box27688_13_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram34_run0 0 0 3 7 (55966771851372) false).map Grid.toRows)
private def box27688_13_gram34_left : Option (Grid 12) := box27688_13_gram34_leftRows.map Grid.ofRows
private theorem box27688_13_gram34_left_eq : splitChild? row27688Orientation.signs box27688_13_gram34_run0 0 0 3 7 (55966771851372) false = box27688_13_gram34_left := by decide +kernel

private def box27688_13_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27688Orientation.signs box27688_13_gram34_run0 0 0 3 7 (55966771851372) true).map Grid.toRows)
private def box27688_13_gram34_right : Option (Grid 12) := box27688_13_gram34_rightRows.map Grid.ofRows
private theorem box27688_13_gram34_right_eq : splitChild? row27688Orientation.signs box27688_13_gram34_run0 0 0 3 7 (55966771851372) true = box27688_13_gram34_right := by decide +kernel

private def box27688_13_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram34_left.bind (run row27688Orientation.signs 32 0x5210217575a3527375325371503152b675a3b573b2733270b397b3a5537170515031974075a3b57390735371705140319740a387b3a575a3b573537143717031))).map Grid.toRows)
private def box27688_13_gram35_run0 : Option (Grid 12) := box27688_13_gram35_run0Rows.map Grid.ofRows
private theorem box27688_13_gram35_run0_eq : (box27688_13_gram34_left.bind (run row27688Orientation.signs 32 0x5210217575a3527375325371503152b675a3b573b2733270b397b3a5537170515031974075a3b57390735371705140319740a387b3a575a3b573537143717031)) = box27688_13_gram35_run0 := by decide +kernel

private theorem box27688_13_gram35_run : box27688_13_gram34_left.bind (run row27688Orientation.signs 32 0x5210217575a3527375325371503152b675a3b573b2733270b397b3a5537170515031974075a3b57390735371705140319740a387b3a575a3b573537143717031) = box27688_13_gram35_run0 :=
  box27688_13_gram35_run0_eq

def box27688_13_gram35 : Tree 12 := .close 32 0x5210217575a3527375325371503152b675a3b573b2733270b397b3a5537170515031974075a3b57390735371705140319740a387b3a575a3b573537143717031
private theorem box27688_13_gram35_checked : box27688_13_gram35.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram34_left = true :=
  Tree.checkToFrom_close_eq box27688_13_gram35_run (by decide +kernel)

private def box27688_13_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27688_13_gram34_right.bind (run row27688Orientation.signs 7 0xa37575a353a7a387a37575a37531))).map Grid.toRows)
private def box27688_13_gram36_run0 : Option (Grid 12) := box27688_13_gram36_run0Rows.map Grid.ofRows
private theorem box27688_13_gram36_run0_eq : (box27688_13_gram34_right.bind (run row27688Orientation.signs 7 0xa37575a353a7a387a37575a37531)) = box27688_13_gram36_run0 := by decide +kernel

private theorem box27688_13_gram36_run : box27688_13_gram34_right.bind (run row27688Orientation.signs 7 0xa37575a353a7a387a37575a37531) = box27688_13_gram36_run0 :=
  box27688_13_gram36_run0_eq

def box27688_13_gram36 : Tree 12 := .close 7 0xa37575a353a7a387a37575a37531
private theorem box27688_13_gram36_checked : box27688_13_gram36.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram34_right = true :=
  Tree.checkToFrom_close_eq box27688_13_gram36_run (by decide +kernel)

def box27688_13_gram34 : Tree 12 := .split 2 0x40314371 3 7 (55966771851372) box27688_13_gram35 box27688_13_gram36
private theorem box27688_13_gram34_checked : box27688_13_gram34.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram32_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram34_run box27688_13_gram34_left_eq box27688_13_gram34_right_eq box27688_13_gram35_checked box27688_13_gram36_checked

def box27688_13_gram32 : Tree 12 := .split 8 0x75a35073537175a3a387327175317031 1 7 (-104269197212973) box27688_13_gram33 box27688_13_gram34
private theorem box27688_13_gram32_checked : box27688_13_gram32.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram18_right = true :=
  Tree.checkToFrom_split_eq box27688_13_gram32_run box27688_13_gram32_left_eq box27688_13_gram32_right_eq box27688_13_gram33_checked box27688_13_gram34_checked

def box27688_13_gram18 : Tree 12 := .split 0 0x0 3 7 (46538611935024) box27688_13_gram19 box27688_13_gram32
theorem box27688_13_gram18_checked : box27688_13_gram18.checkToFrom row27688Orientation.signs (fun _ => false) box27688_13_gram17_left = true :=
  Tree.checkToFrom_split_eq box27688_13_gram18_run box27688_13_gram18_left_eq box27688_13_gram18_right_eq box27688_13_gram19_checked box27688_13_gram32_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
