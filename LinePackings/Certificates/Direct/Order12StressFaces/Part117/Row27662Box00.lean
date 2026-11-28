module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data

public import LinePackings.Certificates.Direct.Order12StressFaces.Part117.Row27662Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 27662 on coherence interval 0

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box27662_0_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row27662Pattern row27662Cuts (203787883138514, 204157319045446)))).map Grid.toRows)
private def box27662_0_start : Option (Grid 12) := box27662_0_startRows.map Grid.ofRows
private theorem box27662_0_start_eq : (some (angleStart row27662Pattern row27662Cuts (203787883138514, 204157319045446))) = box27662_0_start := by decide +kernel

private def box27662_0_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_start.bind (run row27662Orientation.signs 10 0xa152a052a2533210b27676b25021439021509240))).map Grid.toRows)
private def box27662_0_gram0_run0 : Option (Grid 12) := box27662_0_gram0_run0Rows.map Grid.ofRows
private theorem box27662_0_gram0_run0_eq : (box27662_0_start.bind (run row27662Orientation.signs 10 0xa152a052a2533210b27676b25021439021509240)) = box27662_0_gram0_run0 := by decide +kernel

private theorem box27662_0_gram0_run : box27662_0_start.bind (run row27662Orientation.signs 10 0xa152a052a2533210b27676b25021439021509240) = box27662_0_gram0_run0 :=
  box27662_0_gram0_run0_eq

private def box27662_0_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram0_run0 0 0 1 7 (-108883598559678) false).map Grid.toRows)
private def box27662_0_gram0_left : Option (Grid 12) := box27662_0_gram0_leftRows.map Grid.ofRows
private theorem box27662_0_gram0_left_eq : splitChild? row27662Orientation.signs box27662_0_gram0_run0 0 0 1 7 (-108883598559678) false = box27662_0_gram0_left := by decide +kernel

private def box27662_0_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram0_run0 0 0 1 7 (-108883598559678) true).map Grid.toRows)
private def box27662_0_gram0_right : Option (Grid 12) := box27662_0_gram0_rightRows.map Grid.ofRows
private theorem box27662_0_gram0_right_eq : splitChild? row27662Orientation.signs box27662_0_gram0_run0 0 0 1 7 (-108883598559678) true = box27662_0_gram0_right := by decide +kernel

private theorem box27662_0_gram1_run : box27662_0_gram0_left.bind (run row27662Orientation.signs 0 0x0) = box27662_0_gram0_left :=
  run_from_zero row27662Orientation.signs 0 box27662_0_gram0_left

private def box27662_0_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram0_left 0 0 3 7 (84656324290586) false).map Grid.toRows)
private def box27662_0_gram1_left : Option (Grid 12) := box27662_0_gram1_leftRows.map Grid.ofRows
private theorem box27662_0_gram1_left_eq : splitChild? row27662Orientation.signs box27662_0_gram0_left 0 0 3 7 (84656324290586) false = box27662_0_gram1_left := by decide +kernel

private def box27662_0_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram0_left 0 0 3 7 (84656324290586) true).map Grid.toRows)
private def box27662_0_gram1_right : Option (Grid 12) := box27662_0_gram1_rightRows.map Grid.ofRows
private theorem box27662_0_gram1_right_eq : splitChild? row27662Orientation.signs box27662_0_gram0_left 0 0 3 7 (84656324290586) true = box27662_0_gram1_right := by decide +kernel

private def box27662_0_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram1_left.bind (run row27662Orientation.signs 10 0xb1939173b1a8b3a7b18773a5a175a783ba73a753))).map Grid.toRows)
private def box27662_0_gram2_run0 : Option (Grid 12) := box27662_0_gram2_run0Rows.map Grid.ofRows
private theorem box27662_0_gram2_run0_eq : (box27662_0_gram1_left.bind (run row27662Orientation.signs 10 0xb1939173b1a8b3a7b18773a5a175a783ba73a753)) = box27662_0_gram2_run0 := by decide +kernel

private theorem box27662_0_gram2_run : box27662_0_gram1_left.bind (run row27662Orientation.signs 10 0xb1939173b1a8b3a7b18773a5a175a783ba73a753) = box27662_0_gram2_run0 :=
  box27662_0_gram2_run0_eq

def box27662_0_gram2 : Tree 12 := .close 10 0xb1939173b1a8b3a7b18773a5a175a783ba73a753
private theorem box27662_0_gram2_checked : box27662_0_gram2.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram1_left = true :=
  Tree.checkToFrom_close_eq box27662_0_gram2_run (by decide +kernel)

private def box27662_0_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram1_right.bind (run row27662Orientation.signs 2 0x31203271))).map Grid.toRows)
private def box27662_0_gram3_run0 : Option (Grid 12) := box27662_0_gram3_run0Rows.map Grid.ofRows
private theorem box27662_0_gram3_run0_eq : (box27662_0_gram1_right.bind (run row27662Orientation.signs 2 0x31203271)) = box27662_0_gram3_run0 := by decide +kernel

private theorem box27662_0_gram3_run : box27662_0_gram1_right.bind (run row27662Orientation.signs 2 0x31203271) = box27662_0_gram3_run0 :=
  box27662_0_gram3_run0_eq

def box27662_0_gram3 : Tree 12 := .close 2 0x31203271
private theorem box27662_0_gram3_checked : box27662_0_gram3.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram1_right = true :=
  Tree.checkToFrom_close_eq box27662_0_gram3_run (by decide +kernel)

def box27662_0_gram1 : Tree 12 := .split 0 0x0 3 7 (84656324290586) box27662_0_gram2 box27662_0_gram3
private theorem box27662_0_gram1_checked : box27662_0_gram1.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram0_left = true :=
  Tree.checkToFrom_split_eq box27662_0_gram1_run box27662_0_gram1_left_eq box27662_0_gram1_right_eq box27662_0_gram2_checked box27662_0_gram3_checked

private theorem box27662_0_gram4_run : box27662_0_gram0_right.bind (run row27662Orientation.signs 0 0x0) = box27662_0_gram0_right :=
  run_from_zero row27662Orientation.signs 0 box27662_0_gram0_right

private def box27662_0_gram4_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram0_right 0 0 3 7 (111320701832466) false).map Grid.toRows)
private def box27662_0_gram4_left : Option (Grid 12) := box27662_0_gram4_leftRows.map Grid.ofRows
private theorem box27662_0_gram4_left_eq : splitChild? row27662Orientation.signs box27662_0_gram0_right 0 0 3 7 (111320701832466) false = box27662_0_gram4_left := by decide +kernel

private def box27662_0_gram4_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram0_right 0 0 3 7 (111320701832466) true).map Grid.toRows)
private def box27662_0_gram4_right : Option (Grid 12) := box27662_0_gram4_rightRows.map Grid.ofRows
private theorem box27662_0_gram4_right_eq : splitChild? row27662Orientation.signs box27662_0_gram0_right 0 0 3 7 (111320701832466) true = box27662_0_gram4_right := by decide +kernel

private def box27662_0_gram5_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram4_left.bind (run row27662Orientation.signs 5 0xba7373a8b3a7a783a753))).map Grid.toRows)
private def box27662_0_gram5_run0 : Option (Grid 12) := box27662_0_gram5_run0Rows.map Grid.ofRows
private theorem box27662_0_gram5_run0_eq : (box27662_0_gram4_left.bind (run row27662Orientation.signs 5 0xba7373a8b3a7a783a753)) = box27662_0_gram5_run0 := by decide +kernel

private theorem box27662_0_gram5_run : box27662_0_gram4_left.bind (run row27662Orientation.signs 5 0xba7373a8b3a7a783a753) = box27662_0_gram5_run0 :=
  box27662_0_gram5_run0_eq

private def box27662_0_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram5_run0 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27662_0_gram5_left : Option (Grid 12) := box27662_0_gram5_leftRows.map Grid.ofRows
private theorem box27662_0_gram5_left_eq : splitChild? row27662Orientation.signs box27662_0_gram5_run0 0 0 1 7 (-61246738316794) false = box27662_0_gram5_left := by decide +kernel

private def box27662_0_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram5_run0 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27662_0_gram5_right : Option (Grid 12) := box27662_0_gram5_rightRows.map Grid.ofRows
private theorem box27662_0_gram5_right_eq : splitChild? row27662Orientation.signs box27662_0_gram5_run0 0 0 1 7 (-61246738316794) true = box27662_0_gram5_right := by decide +kernel

private theorem box27662_0_gram6_run : box27662_0_gram5_left.bind (run row27662Orientation.signs 0 0x0) = box27662_0_gram5_left :=
  run_from_zero row27662Orientation.signs 0 box27662_0_gram5_left

private def box27662_0_gram6_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram5_left 0 0 3 7 (77431070250671) false).map Grid.toRows)
private def box27662_0_gram6_left : Option (Grid 12) := box27662_0_gram6_leftRows.map Grid.ofRows
private theorem box27662_0_gram6_left_eq : splitChild? row27662Orientation.signs box27662_0_gram5_left 0 0 3 7 (77431070250671) false = box27662_0_gram6_left := by decide +kernel

private def box27662_0_gram6_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram5_left 0 0 3 7 (77431070250671) true).map Grid.toRows)
private def box27662_0_gram6_right : Option (Grid 12) := box27662_0_gram6_rightRows.map Grid.ofRows
private theorem box27662_0_gram6_right_eq : splitChild? row27662Orientation.signs box27662_0_gram5_left 0 0 3 7 (77431070250671) true = box27662_0_gram6_right := by decide +kernel

private def box27662_0_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram6_left.bind (run row27662Orientation.signs 11 0xa051a031503153a773a5a175a783a173a073a7537031))).map Grid.toRows)
private def box27662_0_gram7_run0 : Option (Grid 12) := box27662_0_gram7_run0Rows.map Grid.ofRows
private theorem box27662_0_gram7_run0_eq : (box27662_0_gram6_left.bind (run row27662Orientation.signs 11 0xa051a031503153a773a5a175a783a173a073a7537031)) = box27662_0_gram7_run0 := by decide +kernel

private theorem box27662_0_gram7_run : box27662_0_gram6_left.bind (run row27662Orientation.signs 11 0xa051a031503153a773a5a175a783a173a073a7537031) = box27662_0_gram7_run0 :=
  box27662_0_gram7_run0_eq

def box27662_0_gram7 : Tree 12 := .close 11 0xa051a031503153a773a5a175a783a173a073a7537031
private theorem box27662_0_gram7_checked : box27662_0_gram7.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram6_left = true :=
  Tree.checkToFrom_close_eq box27662_0_gram7_run (by decide +kernel)

private def box27662_0_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram6_right.bind (run row27662Orientation.signs 2 0xb3a7a783))).map Grid.toRows)
private def box27662_0_gram8_run0 : Option (Grid 12) := box27662_0_gram8_run0Rows.map Grid.ofRows
private theorem box27662_0_gram8_run0_eq : (box27662_0_gram6_right.bind (run row27662Orientation.signs 2 0xb3a7a783)) = box27662_0_gram8_run0 := by decide +kernel

private theorem box27662_0_gram8_run : box27662_0_gram6_right.bind (run row27662Orientation.signs 2 0xb3a7a783) = box27662_0_gram8_run0 :=
  box27662_0_gram8_run0_eq

private def box27662_0_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram8_run0 0 0 1 7 (-85065168438236) false).map Grid.toRows)
private def box27662_0_gram8_left : Option (Grid 12) := box27662_0_gram8_leftRows.map Grid.ofRows
private theorem box27662_0_gram8_left_eq : splitChild? row27662Orientation.signs box27662_0_gram8_run0 0 0 1 7 (-85065168438236) false = box27662_0_gram8_left := by decide +kernel

private def box27662_0_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram8_run0 0 0 1 7 (-85065168438236) true).map Grid.toRows)
private def box27662_0_gram8_right : Option (Grid 12) := box27662_0_gram8_rightRows.map Grid.ofRows
private theorem box27662_0_gram8_right_eq : splitChild? row27662Orientation.signs box27662_0_gram8_run0 0 0 1 7 (-85065168438236) true = box27662_0_gram8_right := by decide +kernel

private def box27662_0_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram8_left.bind (run row27662Orientation.signs 20 0x5431534043b9b4a8b3a7b497a475ba81a781a481ba71a7519741a1b8b1a7b187a175b19391735471))).map Grid.toRows)
private def box27662_0_gram9_run0 : Option (Grid 12) := box27662_0_gram9_run0Rows.map Grid.ofRows
private theorem box27662_0_gram9_run0_eq : (box27662_0_gram8_left.bind (run row27662Orientation.signs 20 0x5431534043b9b4a8b3a7b497a475ba81a781a481ba71a7519741a1b8b1a7b187a175b19391735471)) = box27662_0_gram9_run0 := by decide +kernel

private theorem box27662_0_gram9_run : box27662_0_gram8_left.bind (run row27662Orientation.signs 20 0x5431534043b9b4a8b3a7b497a475ba81a781a481ba71a7519741a1b8b1a7b187a175b19391735471) = box27662_0_gram9_run0 :=
  box27662_0_gram9_run0_eq

def box27662_0_gram9 : Tree 12 := .close 20 0x5431534043b9b4a8b3a7b497a475ba81a781a481ba71a7519741a1b8b1a7b187a175b19391735471
private theorem box27662_0_gram9_checked : box27662_0_gram9.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram8_left = true :=
  Tree.checkToFrom_close_eq box27662_0_gram9_run (by decide +kernel)

private def box27662_0_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram8_right.bind (run row27662Orientation.signs 32 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a1938273914380435043a781a481ba71405150219840321043b9a9b8b4a8a19380435043a481ba71a971405197412150984043b9a9b8a1b8b4a8b1a780435043a481ba719840a93043b9a1b8b4a8b1a7b1939143a0438043a481ba7143b9a1b8b4a8b1a7a481ba71a1b8b1a7b184b193914343b9b4a8b3a7a475a175ba738073a753547153717031))).map Grid.toRows)
private def box27662_0_gram10_run0 : Option (Grid 12) := box27662_0_gram10_run0Rows.map Grid.ofRows
private theorem box27662_0_gram10_run0_eq : (box27662_0_gram8_right.bind (run row27662Orientation.signs 32 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a1938273914380435043a781a481ba71405150219840321043b9a9b8b4a8a19380435043a481ba71a971405197412150984043b9a9b8a1b8b4a8b1a780435043a481ba719840a93043b9a1b8b4a8b1a7b1939143a0438043a481ba7143b9a1b8b4a8b1a7a481ba71a1b8b1a7b184b193914343b9b4a8b3a7a475a175ba738073a753547153717031)) = box27662_0_gram10_run0 := by decide +kernel

private def box27662_0_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram10_run0.bind (run row27662Orientation.signs 32 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a1938273914380435043a781a481ba71405150219840321043b9a9b8b4a8a19380435043a481ba71a971405197412150984043b9a9b8a1b8b4a8b1a780435043a481ba719840a930))).map Grid.toRows)
private def box27662_0_gram10_run32 : Option (Grid 12) := box27662_0_gram10_run32Rows.map Grid.ofRows
private theorem box27662_0_gram10_run32_eq : (box27662_0_gram10_run0.bind (run row27662Orientation.signs 32 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a1938273914380435043a781a481ba71405150219840321043b9a9b8b4a8a19380435043a481ba71a971405197412150984043b9a9b8a1b8b4a8b1a780435043a481ba719840a930)) = box27662_0_gram10_run32 := by decide +kernel

private def box27662_0_gram10_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram10_run32.bind (run row27662Orientation.signs 32 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a193827391438043))).map Grid.toRows)
private def box27662_0_gram10_run64 : Option (Grid 12) := box27662_0_gram10_run64Rows.map Grid.ofRows
private theorem box27662_0_gram10_run64_eq : (box27662_0_gram10_run32.bind (run row27662Orientation.signs 32 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a193827391438043)) = box27662_0_gram10_run64 := by decide +kernel

private def box27662_0_gram10_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram10_run64.bind (run row27662Orientation.signs 14 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493))).map Grid.toRows)
private def box27662_0_gram10_run96 : Option (Grid 12) := box27662_0_gram10_run96Rows.map Grid.ofRows
private theorem box27662_0_gram10_run96_eq : (box27662_0_gram10_run64.bind (run row27662Orientation.signs 14 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493)) = box27662_0_gram10_run96 := by decide +kernel

private theorem box27662_0_gram10_run : box27662_0_gram8_right.bind (run row27662Orientation.signs 110 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a1938273914380435043a781a481ba71405150219840321043b9a9b8b4a8a19380435043a481ba71a971405197412150984043b9a9b8a1b8b4a8b1a780435043a481ba719840a93043b9a1b8b4a8b1a7b1939143a0438043a481ba7143b9a1b8b4a8b1a7a481ba71a1b8b1a7b184b193914343b9b4a8b3a7a475a175ba738073a753547153717031) = box27662_0_gram10_run96 :=
  run_from_eq row27662Orientation.signs 32 78 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a1938273914380435043a781a481ba71405150219840321043b9a9b8b4a8a19380435043a481ba71a971405197412150984043b9a9b8a1b8b4a8b1a780435043a481ba719840a93043b9a1b8b4a8b1a7b1939143a0438043a481ba7143b9a1b8b4a8b1a7a481ba71a1b8b1a7b184b193914343b9b4a8b3a7a475a175ba738073a753547153717031 box27662_0_gram10_run0_eq (run_from_eq row27662Orientation.signs 32 46 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a1938273914380435043a781a481ba71405150219840321043b9a9b8b4a8a19380435043a481ba71a971405197412150984043b9a9b8a1b8b4a8b1a780435043a481ba719840a930 box27662_0_gram10_run32_eq (run_from_eq row27662Orientation.signs 32 14 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a193827391438043 box27662_0_gram10_run64_eq (box27662_0_gram10_run96_eq)))

def box27662_0_gram10 : Tree 12 := .close 110 0x904343717341439043b9b4a8b3a7b497a795a475975495a3ba93a493a953a78140519541a94043b9a9b8b4a8a094a084a19391435043a481ba71a97140519741502143902180984043b9a9b8b4a8b3a7a475a175a1938273914380435043a781a481ba71405150219840321043b9a9b8b4a8a19380435043a481ba71a971405197412150984043b9a9b8a1b8b4a8b1a780435043a481ba719840a93043b9a1b8b4a8b1a7b1939143a0438043a481ba7143b9a1b8b4a8b1a7a481ba71a1b8b1a7b184b193914343b9b4a8b3a7a475a175ba738073a753547153717031
private theorem box27662_0_gram10_checked : box27662_0_gram10.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram8_right = true :=
  Tree.checkToFrom_close_eq box27662_0_gram10_run (by decide +kernel)

def box27662_0_gram8 : Tree 12 := .split 2 0xb3a7a783 1 7 (-85065168438236) box27662_0_gram9 box27662_0_gram10
private theorem box27662_0_gram8_checked : box27662_0_gram8.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram6_right = true :=
  Tree.checkToFrom_split_eq box27662_0_gram8_run box27662_0_gram8_left_eq box27662_0_gram8_right_eq box27662_0_gram9_checked box27662_0_gram10_checked

def box27662_0_gram6 : Tree 12 := .split 0 0x0 3 7 (77431070250671) box27662_0_gram7 box27662_0_gram8
private theorem box27662_0_gram6_checked : box27662_0_gram6.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram5_left = true :=
  Tree.checkToFrom_split_eq box27662_0_gram6_run box27662_0_gram6_left_eq box27662_0_gram6_right_eq box27662_0_gram7_checked box27662_0_gram8_checked

private def box27662_0_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram5_right.bind (run row27662Orientation.signs 16 0x734143b9b4a8b3a743757154a753a45354715371734143b9b4a8a47571545471))).map Grid.toRows)
private def box27662_0_gram11_run0 : Option (Grid 12) := box27662_0_gram11_run0Rows.map Grid.ofRows
private theorem box27662_0_gram11_run0_eq : (box27662_0_gram5_right.bind (run row27662Orientation.signs 16 0x734143b9b4a8b3a743757154a753a45354715371734143b9b4a8a47571545471)) = box27662_0_gram11_run0 := by decide +kernel

private theorem box27662_0_gram11_run : box27662_0_gram5_right.bind (run row27662Orientation.signs 16 0x734143b9b4a8b3a743757154a753a45354715371734143b9b4a8a47571545471) = box27662_0_gram11_run0 :=
  box27662_0_gram11_run0_eq

def box27662_0_gram11 : Tree 12 := .close 16 0x734143b9b4a8b3a743757154a753a45354715371734143b9b4a8a47571545471
private theorem box27662_0_gram11_checked : box27662_0_gram11.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram5_right = true :=
  Tree.checkToFrom_close_eq box27662_0_gram11_run (by decide +kernel)

def box27662_0_gram5 : Tree 12 := .split 5 0xba7373a8b3a7a783a753 1 7 (-61246738316794) box27662_0_gram6 box27662_0_gram11
private theorem box27662_0_gram5_checked : box27662_0_gram5.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram4_left = true :=
  Tree.checkToFrom_split_eq box27662_0_gram5_run box27662_0_gram5_left_eq box27662_0_gram5_right_eq box27662_0_gram6_checked box27662_0_gram11_checked

private def box27662_0_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram4_right.bind (run row27662Orientation.signs 2 0xb397a753))).map Grid.toRows)
private def box27662_0_gram12_run0 : Option (Grid 12) := box27662_0_gram12_run0Rows.map Grid.ofRows
private theorem box27662_0_gram12_run0_eq : (box27662_0_gram4_right.bind (run row27662Orientation.signs 2 0xb397a753)) = box27662_0_gram12_run0 := by decide +kernel

private theorem box27662_0_gram12_run : box27662_0_gram4_right.bind (run row27662Orientation.signs 2 0xb397a753) = box27662_0_gram12_run0 :=
  box27662_0_gram12_run0_eq

private def box27662_0_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram12_run0 0 0 1 7 (-61246738316794) false).map Grid.toRows)
private def box27662_0_gram12_left : Option (Grid 12) := box27662_0_gram12_leftRows.map Grid.ofRows
private theorem box27662_0_gram12_left_eq : splitChild? row27662Orientation.signs box27662_0_gram12_run0 0 0 1 7 (-61246738316794) false = box27662_0_gram12_left := by decide +kernel

private def box27662_0_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27662Orientation.signs box27662_0_gram12_run0 0 0 1 7 (-61246738316794) true).map Grid.toRows)
private def box27662_0_gram12_right : Option (Grid 12) := box27662_0_gram12_rightRows.map Grid.ofRows
private theorem box27662_0_gram12_right_eq : splitChild? row27662Orientation.signs box27662_0_gram12_run0 0 0 1 7 (-61246738316794) true = box27662_0_gram12_right := by decide +kernel

private def box27662_0_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram12_left.bind (run row27662Orientation.signs 32 0x52b9b5a892b7b2a6ba75b59395739253b3523210b5a8b2a6b574ba21b187b193b35285217321532121303210b5a8b497b5749753a253ba829541852153212130321082739173a25373215321213032102130a175547182713271))).map Grid.toRows)
private def box27662_0_gram13_run0 : Option (Grid 12) := box27662_0_gram13_run0Rows.map Grid.ofRows
private theorem box27662_0_gram13_run0_eq : (box27662_0_gram12_left.bind (run row27662Orientation.signs 32 0x52b9b5a892b7b2a6ba75b59395739253b3523210b5a8b2a6b574ba21b187b193b35285217321532121303210b5a8b497b5749753a253ba829541852153212130321082739173a25373215321213032102130a175547182713271)) = box27662_0_gram13_run0 := by decide +kernel

private def box27662_0_gram13_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram13_run0.bind (run row27662Orientation.signs 13 0x52b9b5a892b7b2a6ba75b59395739253b3523210b5a8b2a6b574))).map Grid.toRows)
private def box27662_0_gram13_run32 : Option (Grid 12) := box27662_0_gram13_run32Rows.map Grid.ofRows
private theorem box27662_0_gram13_run32_eq : (box27662_0_gram13_run0.bind (run row27662Orientation.signs 13 0x52b9b5a892b7b2a6ba75b59395739253b3523210b5a8b2a6b574)) = box27662_0_gram13_run32 := by decide +kernel

private theorem box27662_0_gram13_run : box27662_0_gram12_left.bind (run row27662Orientation.signs 45 0x52b9b5a892b7b2a6ba75b59395739253b3523210b5a8b2a6b574ba21b187b193b35285217321532121303210b5a8b497b5749753a253ba829541852153212130321082739173a25373215321213032102130a175547182713271) = box27662_0_gram13_run32 :=
  run_from_eq row27662Orientation.signs 32 13 0x52b9b5a892b7b2a6ba75b59395739253b3523210b5a8b2a6b574ba21b187b193b35285217321532121303210b5a8b497b5749753a253ba829541852153212130321082739173a25373215321213032102130a175547182713271 box27662_0_gram13_run0_eq (box27662_0_gram13_run32_eq)

def box27662_0_gram13 : Tree 12 := .close 45 0x52b9b5a892b7b2a6ba75b59395739253b3523210b5a8b2a6b574ba21b187b193b35285217321532121303210b5a8b497b5749753a253ba829541852153212130321082739173a25373215321213032102130a175547182713271
private theorem box27662_0_gram13_checked : box27662_0_gram13.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram12_left = true :=
  Tree.checkToFrom_close_eq box27662_0_gram13_run (by decide +kernel)

private def box27662_0_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram12_right.bind (run row27662Orientation.signs 32 0xb975975495a3b593b352a94095403210a9b8b5a8ba71a971857140519741502198402130b197b187a785a175a9547154a453914380435043857154714371327195419731715480a3b1939143a043547143718541a47571545471))).map Grid.toRows)
private def box27662_0_gram14_run0 : Option (Grid 12) := box27662_0_gram14_run0Rows.map Grid.ofRows
private theorem box27662_0_gram14_run0_eq : (box27662_0_gram12_right.bind (run row27662Orientation.signs 32 0xb975975495a3b593b352a94095403210a9b8b5a8ba71a971857140519741502198402130b197b187a785a175a9547154a453914380435043857154714371327195419731715480a3b1939143a043547143718541a47571545471)) = box27662_0_gram14_run0 := by decide +kernel

private def box27662_0_gram14_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27662_0_gram14_run0.bind (run row27662Orientation.signs 13 0xb975975495a3b593b352a94095403210a9b8b5a8ba71a9718571))).map Grid.toRows)
private def box27662_0_gram14_run32 : Option (Grid 12) := box27662_0_gram14_run32Rows.map Grid.ofRows
private theorem box27662_0_gram14_run32_eq : (box27662_0_gram14_run0.bind (run row27662Orientation.signs 13 0xb975975495a3b593b352a94095403210a9b8b5a8ba71a9718571)) = box27662_0_gram14_run32 := by decide +kernel

private theorem box27662_0_gram14_run : box27662_0_gram12_right.bind (run row27662Orientation.signs 45 0xb975975495a3b593b352a94095403210a9b8b5a8ba71a971857140519741502198402130b197b187a785a175a9547154a453914380435043857154714371327195419731715480a3b1939143a043547143718541a47571545471) = box27662_0_gram14_run32 :=
  run_from_eq row27662Orientation.signs 32 13 0xb975975495a3b593b352a94095403210a9b8b5a8ba71a971857140519741502198402130b197b187a785a175a9547154a453914380435043857154714371327195419731715480a3b1939143a043547143718541a47571545471 box27662_0_gram14_run0_eq (box27662_0_gram14_run32_eq)

def box27662_0_gram14 : Tree 12 := .close 45 0xb975975495a3b593b352a94095403210a9b8b5a8ba71a971857140519741502198402130b197b187a785a175a9547154a453914380435043857154714371327195419731715480a3b1939143a043547143718541a47571545471
private theorem box27662_0_gram14_checked : box27662_0_gram14.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram12_right = true :=
  Tree.checkToFrom_close_eq box27662_0_gram14_run (by decide +kernel)

def box27662_0_gram12 : Tree 12 := .split 2 0xb397a753 1 7 (-61246738316794) box27662_0_gram13 box27662_0_gram14
private theorem box27662_0_gram12_checked : box27662_0_gram12.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram4_right = true :=
  Tree.checkToFrom_split_eq box27662_0_gram12_run box27662_0_gram12_left_eq box27662_0_gram12_right_eq box27662_0_gram13_checked box27662_0_gram14_checked

def box27662_0_gram4 : Tree 12 := .split 0 0x0 3 7 (111320701832466) box27662_0_gram5 box27662_0_gram12
private theorem box27662_0_gram4_checked : box27662_0_gram4.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_gram0_right = true :=
  Tree.checkToFrom_split_eq box27662_0_gram4_run box27662_0_gram4_left_eq box27662_0_gram4_right_eq box27662_0_gram5_checked box27662_0_gram12_checked

def box27662_0_gram0 : Tree 12 := .split 10 0xa152a052a2533210b27676b25021439021509240 1 7 (-108883598559678) box27662_0_gram1 box27662_0_gram4
private theorem box27662_0_gram0_checked : box27662_0_gram0.checkToFrom row27662Orientation.signs (fun _ => false) box27662_0_start = true :=
  Tree.checkToFrom_split_eq box27662_0_gram0_run box27662_0_gram0_left_eq box27662_0_gram0_right_eq box27662_0_gram1_checked box27662_0_gram4_checked

def box27662_0 : CoherenceTree 12 := .box box27662_0_gram0

theorem box27662_0_checked : box27662_0.withAngles row27662Pattern row27662Orientation.signs row27662Cuts
    (fun _ _ => false) (203787883138514, 204157319045446) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row27662Pattern) (s := row27662Orientation.signs) (cuts := row27662Cuts)
    (finish := (fun _ _ => false)) (b := (203787883138514, 204157319045446)) (t := box27662_0_gram0)
    box27662_0_start_eq box27662_0_gram0_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
