module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram1825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1824_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471))).map Grid.toRows)
private def box27686_27_gram1825_run0 : Option (Grid 12) := box27686_27_gram1825_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1825_run0_eq : (box27686_27_gram1824_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471)) = box27686_27_gram1825_run0 := by decide +kernel

private theorem box27686_27_gram1825_run : box27686_27_gram1824_left.bind (run row27686Orientation.signs 4 0x9741917375a1a471) = box27686_27_gram1825_run0 :=
  box27686_27_gram1825_run0_eq

private def box27686_27_gram1825_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1825_run0 0 0 3 7 (32307654408944) false).map Grid.toRows)
private def box27686_27_gram1825_left : Option (Grid 12) := box27686_27_gram1825_leftRows.map Grid.ofRows
private theorem box27686_27_gram1825_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1825_run0 0 0 3 7 (32307654408944) false = box27686_27_gram1825_left := by decide +kernel

private def box27686_27_gram1825_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1825_run0 0 0 3 7 (32307654408944) true).map Grid.toRows)
private def box27686_27_gram1825_right : Option (Grid 12) := box27686_27_gram1825_rightRows.map Grid.ofRows
private theorem box27686_27_gram1825_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1825_run0 0 0 3 7 (32307654408944) true = box27686_27_gram1825_right := by decide +kernel

private def box27686_27_gram1826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1825_left.bind (run row27686Orientation.signs 7 0x9740974140315073914343717031))).map Grid.toRows)
private def box27686_27_gram1826_run0 : Option (Grid 12) := box27686_27_gram1826_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1826_run0_eq : (box27686_27_gram1825_left.bind (run row27686Orientation.signs 7 0x9740974140315073914343717031)) = box27686_27_gram1826_run0 := by decide +kernel

private theorem box27686_27_gram1826_run : box27686_27_gram1825_left.bind (run row27686Orientation.signs 7 0x9740974140315073914343717031) = box27686_27_gram1826_run0 :=
  box27686_27_gram1826_run0_eq

private def box27686_27_gram1826_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1826_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram1826_left : Option (Grid 12) := box27686_27_gram1826_leftRows.map Grid.ofRows
private theorem box27686_27_gram1826_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1826_run0 0 0 1 10 (129890654105473) false = box27686_27_gram1826_left := by decide +kernel

private def box27686_27_gram1826_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1826_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram1826_right : Option (Grid 12) := box27686_27_gram1826_rightRows.map Grid.ofRows
private theorem box27686_27_gram1826_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1826_run0 0 0 1 10 (129890654105473) true = box27686_27_gram1826_right := by decide +kernel

private def box27686_27_gram1827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1826_left.bind (run row27686Orientation.signs 32 0x71a881a771948793819397839873917387a197319174819397839873917387a197319174819397839873917387a19174819397839873917387a181939783987387a18193917391749783987398a0a9838073987187a3a073a341a940a471a051))).map Grid.toRows)
private def box27686_27_gram1827_run0 : Option (Grid 12) := box27686_27_gram1827_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1827_run0_eq : (box27686_27_gram1826_left.bind (run row27686Orientation.signs 32 0x71a881a771948793819397839873917387a197319174819397839873917387a197319174819397839873917387a19174819397839873917387a181939783987387a18193917391749783987398a0a9838073987187a3a073a341a940a471a051)) = box27686_27_gram1827_run0 := by decide +kernel

private def box27686_27_gram1827_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1827_run0.bind (run row27686Orientation.signs 16 0x71a881a771948793819397839873917387a197319174819397839873917387a1))).map Grid.toRows)
private def box27686_27_gram1827_run32 : Option (Grid 12) := box27686_27_gram1827_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1827_run32_eq : (box27686_27_gram1827_run0.bind (run row27686Orientation.signs 16 0x71a881a771948793819397839873917387a197319174819397839873917387a1)) = box27686_27_gram1827_run32 := by decide +kernel

private theorem box27686_27_gram1827_run : box27686_27_gram1826_left.bind (run row27686Orientation.signs 48 0x71a881a771948793819397839873917387a197319174819397839873917387a197319174819397839873917387a19174819397839873917387a181939783987387a18193917391749783987398a0a9838073987187a3a073a341a940a471a051) = box27686_27_gram1827_run32 :=
  run_from_eq row27686Orientation.signs 32 16 0x71a881a771948793819397839873917387a197319174819397839873917387a197319174819397839873917387a19174819397839873917387a181939783987387a18193917391749783987398a0a9838073987187a3a073a341a940a471a051 box27686_27_gram1827_run0_eq (box27686_27_gram1827_run32_eq)

def box27686_27_gram1827 : Tree 12 := .close 48 0x71a881a771948793819397839873917387a197319174819397839873917387a197319174819397839873917387a19174819397839873917387a181939783987387a18193917391749783987398a0a9838073987187a3a073a341a940a471a051
private theorem box27686_27_gram1827_checked : box27686_27_gram1827.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1826_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1827_run (by decide +kernel)

private def box27686_27_gram1828_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1826_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051))).map Grid.toRows)
private def box27686_27_gram1828_run0 : Option (Grid 12) := box27686_27_gram1828_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1828_run0_eq : (box27686_27_gram1826_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051)) = box27686_27_gram1828_run0 := by decide +kernel

private theorem box27686_27_gram1828_run : box27686_27_gram1826_right.bind (run row27686Orientation.signs 4 0x87a3a341a471a051) = box27686_27_gram1828_run0 :=
  box27686_27_gram1828_run0_eq

private def box27686_27_gram1828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1828_run0 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1828_left : Option (Grid 12) := box27686_27_gram1828_leftRows.map Grid.ofRows
private theorem box27686_27_gram1828_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1828_run0 0 0 1 7 (-106535309679835) false = box27686_27_gram1828_left := by decide +kernel

private def box27686_27_gram1828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1828_run0 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1828_right : Option (Grid 12) := box27686_27_gram1828_rightRows.map Grid.ofRows
private theorem box27686_27_gram1828_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1828_run0 0 0 1 7 (-106535309679835) true = box27686_27_gram1828_right := by decide +kernel

private def box27686_27_gram1829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1828_left.bind (run row27686Orientation.signs 14 0xa09490a3a493a983a073a3414031a940981080739143a47143717031))).map Grid.toRows)
private def box27686_27_gram1829_run0 : Option (Grid 12) := box27686_27_gram1829_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1829_run0_eq : (box27686_27_gram1828_left.bind (run row27686Orientation.signs 14 0xa09490a3a493a983a073a3414031a940981080739143a47143717031)) = box27686_27_gram1829_run0 := by decide +kernel

private theorem box27686_27_gram1829_run : box27686_27_gram1828_left.bind (run row27686Orientation.signs 14 0xa09490a3a493a983a073a3414031a940981080739143a47143717031) = box27686_27_gram1829_run0 :=
  box27686_27_gram1829_run0_eq

def box27686_27_gram1829 : Tree 12 := .close 14 0xa09490a3a493a983a073a3414031a940981080739143a47143717031
private theorem box27686_27_gram1829_checked : box27686_27_gram1829.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1828_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1829_run (by decide +kernel)

private def box27686_27_gram1830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1828_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3b573ba81b7818741b7a8b398b19898a3b1938193ba83a2739173a341a490a940b398917498a390a387938493a98397839873a9409740981087a390a380a3a98352732173a073a34140313270a940a073914375a1a47143717031))).map Grid.toRows)
private def box27686_27_gram1830_run0 : Option (Grid 12) := box27686_27_gram1830_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1830_run0_eq : (box27686_27_gram1828_right.bind (run row27686Orientation.signs 32 0xa152a25152b6b265b2a3b573ba81b7818741b7a8b398b19898a3b1938193ba83a2739173a341a490a940b398917498a390a387938493a98397839873a9409740981087a390a380a3a98352732173a073a34140313270a940a073914375a1a47143717031)) = box27686_27_gram1830_run0 := by decide +kernel

private def box27686_27_gram1830_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1830_run0.bind (run row27686Orientation.signs 18 0xa152a25152b6b265b2a3b573ba81b7818741b7a8b398b19898a3b1938193ba83a2739173))).map Grid.toRows)
private def box27686_27_gram1830_run32 : Option (Grid 12) := box27686_27_gram1830_run32Rows.map Grid.ofRows
private theorem box27686_27_gram1830_run32_eq : (box27686_27_gram1830_run0.bind (run row27686Orientation.signs 18 0xa152a25152b6b265b2a3b573ba81b7818741b7a8b398b19898a3b1938193ba83a2739173)) = box27686_27_gram1830_run32 := by decide +kernel

private theorem box27686_27_gram1830_run : box27686_27_gram1828_right.bind (run row27686Orientation.signs 50 0xa152a25152b6b265b2a3b573ba81b7818741b7a8b398b19898a3b1938193ba83a2739173a341a490a940b398917498a390a387938493a98397839873a9409740981087a390a380a3a98352732173a073a34140313270a940a073914375a1a47143717031) = box27686_27_gram1830_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0xa152a25152b6b265b2a3b573ba81b7818741b7a8b398b19898a3b1938193ba83a2739173a341a490a940b398917498a390a387938493a98397839873a9409740981087a390a380a3a98352732173a073a34140313270a940a073914375a1a47143717031 box27686_27_gram1830_run0_eq (box27686_27_gram1830_run32_eq)

def box27686_27_gram1830 : Tree 12 := .close 50 0xa152a25152b6b265b2a3b573ba81b7818741b7a8b398b19898a3b1938193ba83a2739173a341a490a940b398917498a390a387938493a98397839873a9409740981087a390a380a3a98352732173a073a34140313270a940a073914375a1a47143717031
private theorem box27686_27_gram1830_checked : box27686_27_gram1830.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1828_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1830_run (by decide +kernel)

def box27686_27_gram1828 : Tree 12 := .split 4 0x87a3a341a471a051 1 7 (-106535309679835) box27686_27_gram1829 box27686_27_gram1830
private theorem box27686_27_gram1828_checked : box27686_27_gram1828.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1826_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1828_run box27686_27_gram1828_left_eq box27686_27_gram1828_right_eq box27686_27_gram1829_checked box27686_27_gram1830_checked

def box27686_27_gram1826 : Tree 12 := .split 7 0x9740974140315073914343717031 1 10 (129890654105473) box27686_27_gram1827 box27686_27_gram1828
private theorem box27686_27_gram1826_checked : box27686_27_gram1826.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1825_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1826_run box27686_27_gram1826_left_eq box27686_27_gram1826_right_eq box27686_27_gram1827_checked box27686_27_gram1828_checked

private def box27686_27_gram1831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1825_right.bind (run row27686Orientation.signs 5 0x97404031507343717031))).map Grid.toRows)
private def box27686_27_gram1831_run0 : Option (Grid 12) := box27686_27_gram1831_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1831_run0_eq : (box27686_27_gram1825_right.bind (run row27686Orientation.signs 5 0x97404031507343717031)) = box27686_27_gram1831_run0 := by decide +kernel

private theorem box27686_27_gram1831_run : box27686_27_gram1825_right.bind (run row27686Orientation.signs 5 0x97404031507343717031) = box27686_27_gram1831_run0 :=
  box27686_27_gram1831_run0_eq

private def box27686_27_gram1831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1831_run0 0 0 1 10 (129890654105473) false).map Grid.toRows)
private def box27686_27_gram1831_left : Option (Grid 12) := box27686_27_gram1831_leftRows.map Grid.ofRows
private theorem box27686_27_gram1831_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1831_run0 0 0 1 10 (129890654105473) false = box27686_27_gram1831_left := by decide +kernel

private def box27686_27_gram1831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1831_run0 0 0 1 10 (129890654105473) true).map Grid.toRows)
private def box27686_27_gram1831_right : Option (Grid 12) := box27686_27_gram1831_rightRows.map Grid.ofRows
private theorem box27686_27_gram1831_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1831_run0 0 0 1 10 (129890654105473) true = box27686_27_gram1831_right := by decide +kernel

private def box27686_27_gram1832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1831_left.bind (run row27686Orientation.signs 22 0x9174978387a181939173917497839873984087a3849380739871a34184a084a787a380a3a073a471a051a341))).map Grid.toRows)
private def box27686_27_gram1832_run0 : Option (Grid 12) := box27686_27_gram1832_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1832_run0_eq : (box27686_27_gram1831_left.bind (run row27686Orientation.signs 22 0x9174978387a181939173917497839873984087a3849380739871a34184a084a787a380a3a073a471a051a341)) = box27686_27_gram1832_run0 := by decide +kernel

private theorem box27686_27_gram1832_run : box27686_27_gram1831_left.bind (run row27686Orientation.signs 22 0x9174978387a181939173917497839873984087a3849380739871a34184a084a787a380a3a073a471a051a341) = box27686_27_gram1832_run0 :=
  box27686_27_gram1832_run0_eq

def box27686_27_gram1832 : Tree 12 := .close 22 0x9174978387a181939173917497839873984087a3849380739871a34184a084a787a380a3a073a471a051a341
private theorem box27686_27_gram1832_checked : box27686_27_gram1832.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1831_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1832_run (by decide +kernel)

private def box27686_27_gram1833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1831_right.bind (run row27686Orientation.signs 16 0x90a3a98398a0a940984084a787a38493a983a0738073a34187a3a471a051a341))).map Grid.toRows)
private def box27686_27_gram1833_run0 : Option (Grid 12) := box27686_27_gram1833_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1833_run0_eq : (box27686_27_gram1831_right.bind (run row27686Orientation.signs 16 0x90a3a98398a0a940984084a787a38493a983a0738073a34187a3a471a051a341)) = box27686_27_gram1833_run0 := by decide +kernel

private theorem box27686_27_gram1833_run : box27686_27_gram1831_right.bind (run row27686Orientation.signs 16 0x90a3a98398a0a940984084a787a38493a983a0738073a34187a3a471a051a341) = box27686_27_gram1833_run0 :=
  box27686_27_gram1833_run0_eq

private def box27686_27_gram1833_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1833_run0 0 0 1 7 (-106535309679835) false).map Grid.toRows)
private def box27686_27_gram1833_left : Option (Grid 12) := box27686_27_gram1833_leftRows.map Grid.ofRows
private theorem box27686_27_gram1833_left_eq : splitChild? row27686Orientation.signs box27686_27_gram1833_run0 0 0 1 7 (-106535309679835) false = box27686_27_gram1833_left := by decide +kernel

private def box27686_27_gram1833_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram1833_run0 0 0 1 7 (-106535309679835) true).map Grid.toRows)
private def box27686_27_gram1833_right : Option (Grid 12) := box27686_27_gram1833_rightRows.map Grid.ofRows
private theorem box27686_27_gram1833_right_eq : splitChild? row27686Orientation.signs box27686_27_gram1833_run0 0 0 1 7 (-106535309679835) true = box27686_27_gram1833_right := by decide +kernel

private def box27686_27_gram1834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1833_left.bind (run row27686Orientation.signs 11 0xa174a493a9839873a341a490a940a073a47143717031))).map Grid.toRows)
private def box27686_27_gram1834_run0 : Option (Grid 12) := box27686_27_gram1834_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1834_run0_eq : (box27686_27_gram1833_left.bind (run row27686Orientation.signs 11 0xa174a493a9839873a341a490a940a073a47143717031)) = box27686_27_gram1834_run0 := by decide +kernel

private theorem box27686_27_gram1834_run : box27686_27_gram1833_left.bind (run row27686Orientation.signs 11 0xa174a493a9839873a341a490a940a073a47143717031) = box27686_27_gram1834_run0 :=
  box27686_27_gram1834_run0_eq

def box27686_27_gram1834 : Tree 12 := .close 11 0xa174a493a9839873a341a490a940a073a47143717031
private theorem box27686_27_gram1834_checked : box27686_27_gram1834.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1833_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1834_run (by decide +kernel)

private def box27686_27_gram1835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram1833_right.bind (run row27686Orientation.signs 20 0xa094a08490a384938073a09143a984a791a4917497a387a3a493a9839873a3414031a940a4714371))).map Grid.toRows)
private def box27686_27_gram1835_run0 : Option (Grid 12) := box27686_27_gram1835_run0Rows.map Grid.ofRows
private theorem box27686_27_gram1835_run0_eq : (box27686_27_gram1833_right.bind (run row27686Orientation.signs 20 0xa094a08490a384938073a09143a984a791a4917497a387a3a493a9839873a3414031a940a4714371)) = box27686_27_gram1835_run0 := by decide +kernel

private theorem box27686_27_gram1835_run : box27686_27_gram1833_right.bind (run row27686Orientation.signs 20 0xa094a08490a384938073a09143a984a791a4917497a387a3a493a9839873a3414031a940a4714371) = box27686_27_gram1835_run0 :=
  box27686_27_gram1835_run0_eq

def box27686_27_gram1835 : Tree 12 := .close 20 0xa094a08490a384938073a09143a984a791a4917497a387a3a493a9839873a3414031a940a4714371
private theorem box27686_27_gram1835_checked : box27686_27_gram1835.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1833_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram1835_run (by decide +kernel)

def box27686_27_gram1833 : Tree 12 := .split 16 0x90a3a98398a0a940984084a787a38493a983a0738073a34187a3a471a051a341 1 7 (-106535309679835) box27686_27_gram1834 box27686_27_gram1835
private theorem box27686_27_gram1833_checked : box27686_27_gram1833.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1831_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1833_run box27686_27_gram1833_left_eq box27686_27_gram1833_right_eq box27686_27_gram1834_checked box27686_27_gram1835_checked

def box27686_27_gram1831 : Tree 12 := .split 5 0x97404031507343717031 1 10 (129890654105473) box27686_27_gram1832 box27686_27_gram1833
private theorem box27686_27_gram1831_checked : box27686_27_gram1831.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1825_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1831_run box27686_27_gram1831_left_eq box27686_27_gram1831_right_eq box27686_27_gram1832_checked box27686_27_gram1833_checked

def box27686_27_gram1825 : Tree 12 := .split 4 0x9741917375a1a471 3 7 (32307654408944) box27686_27_gram1826 box27686_27_gram1831
theorem box27686_27_gram1825_checked : box27686_27_gram1825.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram1824_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram1825_run box27686_27_gram1825_left_eq box27686_27_gram1825_right_eq box27686_27_gram1826_checked box27686_27_gram1831_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
