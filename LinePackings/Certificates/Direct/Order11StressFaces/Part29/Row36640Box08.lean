module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data

public import LinePackings.Certificates.Direct.Order11StressFaces.Part29.Row36640Data
import LinePackings.Geometry.Gram.RankThreeCheckpoints

/-! # Gram checks for row 36640 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000

private def box36640_8_startRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((some (angleStart row36640Pattern row36640Cuts (197656654458315, 198086519524310)))).map Grid.toRows)
private def box36640_8_start : Option (Grid 11) := box36640_8_startRows.map Grid.ofRows
private theorem box36640_8_start_eq : (some (angleStart row36640Pattern row36640Cuts (197656654458315, 198086519524310))) = box36640_8_start := by decide +kernel

private def box36640_8_gram0_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_start.bind (run row36640Orientation.signs 3 0x938787939387))).map Grid.toRows)
private def box36640_8_gram0_run0 : Option (Grid 11) := box36640_8_gram0_run0Rows.map Grid.ofRows
private theorem box36640_8_gram0_run0_eq : (box36640_8_start.bind (run row36640Orientation.signs 3 0x938787939387)) = box36640_8_gram0_run0 := by decide +kernel

private theorem box36640_8_gram0_run : box36640_8_start.bind (run row36640Orientation.signs 3 0x938787939387) = box36640_8_gram0_run0 :=
  box36640_8_gram0_run0_eq

private def box36640_8_gram0_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram0_run0 0 0 4 5 (100548886175953) false).map Grid.toRows)
private def box36640_8_gram0_left : Option (Grid 11) := box36640_8_gram0_leftRows.map Grid.ofRows
private theorem box36640_8_gram0_left_eq : splitChild? row36640Orientation.signs box36640_8_gram0_run0 0 0 4 5 (100548886175953) false = box36640_8_gram0_left := by decide +kernel

private def box36640_8_gram0_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram0_run0 0 0 4 5 (100548886175953) true).map Grid.toRows)
private def box36640_8_gram0_right : Option (Grid 11) := box36640_8_gram0_rightRows.map Grid.ofRows
private theorem box36640_8_gram0_right_eq : splitChild? row36640Orientation.signs box36640_8_gram0_run0 0 0 4 5 (100548886175953) true = box36640_8_gram0_right := by decide +kernel

private theorem box36640_8_gram1_run : box36640_8_gram0_left.bind (run row36640Orientation.signs 0 0x0) = box36640_8_gram0_left :=
  run_from_zero row36640Orientation.signs 0 box36640_8_gram0_left

private def box36640_8_gram1_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram0_left 0 0 5 6 (100548886175953) false).map Grid.toRows)
private def box36640_8_gram1_left : Option (Grid 11) := box36640_8_gram1_leftRows.map Grid.ofRows
private theorem box36640_8_gram1_left_eq : splitChild? row36640Orientation.signs box36640_8_gram0_left 0 0 5 6 (100548886175953) false = box36640_8_gram1_left := by decide +kernel

private def box36640_8_gram1_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram0_left 0 0 5 6 (100548886175953) true).map Grid.toRows)
private def box36640_8_gram1_right : Option (Grid 11) := box36640_8_gram1_rightRows.map Grid.ofRows
private theorem box36640_8_gram1_right_eq : splitChild? row36640Orientation.signs box36640_8_gram0_left 0 0 5 6 (100548886175953) true = box36640_8_gram1_right := by decide +kernel

private def box36640_8_gram2_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram1_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_8_gram2_run0 : Option (Grid 11) := box36640_8_gram2_run0Rows.map Grid.ofRows
private theorem box36640_8_gram2_run0_eq : (box36640_8_gram1_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_8_gram2_run0 := by decide +kernel

private theorem box36640_8_gram2_run : box36640_8_gram1_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_8_gram2_run0 :=
  box36640_8_gram2_run0_eq

private def box36640_8_gram2_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram2_run0 0 0 4 5 (51780069501775) false).map Grid.toRows)
private def box36640_8_gram2_left : Option (Grid 11) := box36640_8_gram2_leftRows.map Grid.ofRows
private theorem box36640_8_gram2_left_eq : splitChild? row36640Orientation.signs box36640_8_gram2_run0 0 0 4 5 (51780069501775) false = box36640_8_gram2_left := by decide +kernel

private def box36640_8_gram2_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram2_run0 0 0 4 5 (51780069501775) true).map Grid.toRows)
private def box36640_8_gram2_right : Option (Grid 11) := box36640_8_gram2_rightRows.map Grid.ofRows
private theorem box36640_8_gram2_right_eq : splitChild? row36640Orientation.signs box36640_8_gram2_run0 0 0 4 5 (51780069501775) true = box36640_8_gram2_right := by decide +kernel

private def box36640_8_gram3_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram2_left.bind (run row36640Orientation.signs 8 0x9041549140515021312032102194915454919154a452))).map Grid.toRows)
private def box36640_8_gram3_run0 : Option (Grid 11) := box36640_8_gram3_run0Rows.map Grid.ofRows
private theorem box36640_8_gram3_run0_eq : (box36640_8_gram2_left.bind (run row36640Orientation.signs 8 0x9041549140515021312032102194915454919154a452)) = box36640_8_gram3_run0 := by decide +kernel

private def box36640_8_gram3_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram3_run0.bind (run row36640Orientation.signs 3 0x904154914051))).map Grid.toRows)
private def box36640_8_gram3_run8 : Option (Grid 11) := box36640_8_gram3_run8Rows.map Grid.ofRows
private theorem box36640_8_gram3_run8_eq : (box36640_8_gram3_run0.bind (run row36640Orientation.signs 3 0x904154914051)) = box36640_8_gram3_run8 := by decide +kernel

private theorem box36640_8_gram3_run : box36640_8_gram2_left.bind (run row36640Orientation.signs 11 0x9041549140515021312032102194915454919154a452) = box36640_8_gram3_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x9041549140515021312032102194915454919154a452 box36640_8_gram3_run0_eq (box36640_8_gram3_run8_eq)

private def box36640_8_gram3_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram3_run8 0 0 5 6 (51780069501775) false).map Grid.toRows)
private def box36640_8_gram3_left : Option (Grid 11) := box36640_8_gram3_leftRows.map Grid.ofRows
private theorem box36640_8_gram3_left_eq : splitChild? row36640Orientation.signs box36640_8_gram3_run8 0 0 5 6 (51780069501775) false = box36640_8_gram3_left := by decide +kernel

private def box36640_8_gram3_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram3_run8 0 0 5 6 (51780069501775) true).map Grid.toRows)
private def box36640_8_gram3_right : Option (Grid 11) := box36640_8_gram3_rightRows.map Grid.ofRows
private theorem box36640_8_gram3_right_eq : splitChild? row36640Orientation.signs box36640_8_gram3_run8 0 0 5 6 (51780069501775) true = box36640_8_gram3_right := by decide +kernel

private def box36640_8_gram4_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram3_left.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a165a96470838073a0928092984290a170a182a971a9a465a96465a2a092a062a452a265a96496549651))).map Grid.toRows)
private def box36640_8_gram4_run0 : Option (Grid 11) := box36640_8_gram4_run0Rows.map Grid.ofRows
private theorem box36640_8_gram4_run0_eq : (box36640_8_gram3_left.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a165a96470838073a0928092984290a170a182a971a9a465a96465a2a092a062a452a265a96496549651)) = box36640_8_gram4_run0 := by decide +kernel

private def box36640_8_gram4_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram4_run0.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a165a96470838073a0928092984290a170a182a971a9a465a964))).map Grid.toRows)
private def box36640_8_gram4_run8 : Option (Grid 11) := box36640_8_gram4_run8Rows.map Grid.ofRows
private theorem box36640_8_gram4_run8_eq : (box36640_8_gram4_run0.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a165a96470838073a0928092984290a170a182a971a9a465a964)) = box36640_8_gram4_run8 := by decide +kernel

private def box36640_8_gram4_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram4_run8.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a165a96470838073a092))).map Grid.toRows)
private def box36640_8_gram4_run16 : Option (Grid 11) := box36640_8_gram4_run16Rows.map Grid.ofRows
private theorem box36640_8_gram4_run16_eq : (box36640_8_gram4_run8.bind (run row36640Orientation.signs 8 0xa71071a9a09890a7a165a96470838073a092)) = box36640_8_gram4_run16 := by decide +kernel

private def box36640_8_gram4_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram4_run16.bind (run row36640Orientation.signs 1 0xa710))).map Grid.toRows)
private def box36640_8_gram4_run24 : Option (Grid 11) := box36640_8_gram4_run24Rows.map Grid.ofRows
private theorem box36640_8_gram4_run24_eq : (box36640_8_gram4_run16.bind (run row36640Orientation.signs 1 0xa710)) = box36640_8_gram4_run24 := by decide +kernel

private theorem box36640_8_gram4_run : box36640_8_gram3_left.bind (run row36640Orientation.signs 25 0xa71071a9a09890a7a165a96470838073a0928092984290a170a182a971a9a465a96465a2a092a062a452a265a96496549651) = box36640_8_gram4_run24 :=
  run_from_eq row36640Orientation.signs 8 17 0xa71071a9a09890a7a165a96470838073a0928092984290a170a182a971a9a465a96465a2a092a062a452a265a96496549651 box36640_8_gram4_run0_eq (run_from_eq row36640Orientation.signs 8 9 0xa71071a9a09890a7a165a96470838073a0928092984290a170a182a971a9a465a964 box36640_8_gram4_run8_eq (run_from_eq row36640Orientation.signs 8 1 0xa71071a9a09890a7a165a96470838073a092 box36640_8_gram4_run16_eq (box36640_8_gram4_run24_eq)))

def box36640_8_gram4 : Tree 11 := .close 25 0xa71071a9a09890a7a165a96470838073a0928092984290a170a182a971a9a465a96465a2a092a062a452a265a96496549651
private theorem box36640_8_gram4_checked : box36640_8_gram4.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram3_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram4_run (by decide +kernel)

private theorem box36640_8_gram5_run : box36640_8_gram3_right.bind (run row36640Orientation.signs 0 0x0) = box36640_8_gram3_right :=
  run_from_zero row36640Orientation.signs 0 box36640_8_gram3_right

private def box36640_8_gram5_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram3_right 0 0 5 6 (76164477838864) false).map Grid.toRows)
private def box36640_8_gram5_left : Option (Grid 11) := box36640_8_gram5_leftRows.map Grid.ofRows
private theorem box36640_8_gram5_left_eq : splitChild? row36640Orientation.signs box36640_8_gram3_right 0 0 5 6 (76164477838864) false = box36640_8_gram5_left := by decide +kernel

private def box36640_8_gram5_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram3_right 0 0 5 6 (76164477838864) true).map Grid.toRows)
private def box36640_8_gram5_right : Option (Grid 11) := box36640_8_gram5_rightRows.map Grid.ofRows
private theorem box36640_8_gram5_right_eq : splitChild? row36640Orientation.signs box36640_8_gram3_right 0 0 5 6 (76164477838864) true = box36640_8_gram5_right := by decide +kernel

private def box36640_8_gram6_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram5_left.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a9a09890a77083a0928092a761904182a971a982a6a964a06240515021a465a2652165619496549651))).map Grid.toRows)
private def box36640_8_gram6_run0 : Option (Grid 11) := box36640_8_gram6_run0Rows.map Grid.ofRows
private theorem box36640_8_gram6_run0_eq : (box36640_8_gram5_left.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a9a09890a77083a0928092a761904182a971a982a6a964a06240515021a465a2652165619496549651)) = box36640_8_gram6_run0 := by decide +kernel

private def box36640_8_gram6_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram6_run0.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a9a09890a77083a0928092a761904182a971a982a6a964a062))).map Grid.toRows)
private def box36640_8_gram6_run8 : Option (Grid 11) := box36640_8_gram6_run8Rows.map Grid.ofRows
private theorem box36640_8_gram6_run8_eq : (box36640_8_gram6_run0.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a9a09890a77083a0928092a761904182a971a982a6a964a062)) = box36640_8_gram6_run8 := by decide +kernel

private def box36640_8_gram6_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram6_run8.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a9a09890a77083a092))).map Grid.toRows)
private def box36640_8_gram6_run16 : Option (Grid 11) := box36640_8_gram6_run16Rows.map Grid.ofRows
private theorem box36640_8_gram6_run16_eq : (box36640_8_gram6_run8.bind (run row36640Orientation.signs 8 0x80738092984270a1a76171a0829087a9a09890a77083a092)) = box36640_8_gram6_run16 := by decide +kernel

private def box36640_8_gram6_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram6_run16.bind (run row36640Orientation.signs 4 0x80738092984270a1))).map Grid.toRows)
private def box36640_8_gram6_run24 : Option (Grid 11) := box36640_8_gram6_run24Rows.map Grid.ofRows
private theorem box36640_8_gram6_run24_eq : (box36640_8_gram6_run16.bind (run row36640Orientation.signs 4 0x80738092984270a1)) = box36640_8_gram6_run24 := by decide +kernel

private theorem box36640_8_gram6_run : box36640_8_gram5_left.bind (run row36640Orientation.signs 28 0x80738092984270a1a76171a0829087a9a09890a77083a0928092a761904182a971a982a6a964a06240515021a465a2652165619496549651) = box36640_8_gram6_run24 :=
  run_from_eq row36640Orientation.signs 8 20 0x80738092984270a1a76171a0829087a9a09890a77083a0928092a761904182a971a982a6a964a06240515021a465a2652165619496549651 box36640_8_gram6_run0_eq (run_from_eq row36640Orientation.signs 8 12 0x80738092984270a1a76171a0829087a9a09890a77083a0928092a761904182a971a982a6a964a062 box36640_8_gram6_run8_eq (run_from_eq row36640Orientation.signs 8 4 0x80738092984270a1a76171a0829087a9a09890a77083a092 box36640_8_gram6_run16_eq (box36640_8_gram6_run24_eq)))

def box36640_8_gram6 : Tree 11 := .close 28 0x80738092984270a1a76171a0829087a9a09890a77083a0928092a761904182a971a982a6a964a06240515021a465a2652165619496549651
private theorem box36640_8_gram6_checked : box36640_8_gram6.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram5_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram6_run (by decide +kernel)

private def box36640_8_gram7_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram5_right.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3a392a052a942405150213120321082a642a6a465a265a1652165619496549651))).map Grid.toRows)
private def box36640_8_gram7_run0 : Option (Grid 11) := box36640_8_gram7_run0Rows.map Grid.ofRows
private theorem box36640_8_gram7_run0_eq : (box36640_8_gram5_right.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3a392a052a942405150213120321082a642a6a465a265a1652165619496549651)) = box36640_8_gram7_run0 := by decide +kernel

private def box36640_8_gram7_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram7_run0.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3a392a052a942405150213120321082a6))).map Grid.toRows)
private def box36640_8_gram7_run8 : Option (Grid 11) := box36640_8_gram7_run8Rows.map Grid.ofRows
private theorem box36640_8_gram7_run8_eq : (box36640_8_gram7_run0.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3a392a052a942405150213120321082a6)) = box36640_8_gram7_run8 := by decide +kernel

private def box36640_8_gram7_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram7_run8.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3))).map Grid.toRows)
private def box36640_8_gram7_run16 : Option (Grid 11) := box36640_8_gram7_run16Rows.map Grid.ofRows
private theorem box36640_8_gram7_run16_eq : (box36640_8_gram7_run8.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3)) = box36640_8_gram7_run16 := by decide +kernel

private def box36640_8_gram7_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram7_run16.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a76190413210))).map Grid.toRows)
private def box36640_8_gram7_run24 : Option (Grid 11) := box36640_8_gram7_run24Rows.map Grid.ofRows
private theorem box36640_8_gram7_run24_eq : (box36640_8_gram7_run16.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a76190413210)) = box36640_8_gram7_run24 := by decide +kernel

private def box36640_8_gram7_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram7_run24.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a09893878793))).map Grid.toRows)
private def box36640_8_gram7_run32 : Option (Grid 11) := box36640_8_gram7_run32Rows.map Grid.ofRows
private theorem box36640_8_gram7_run32_eq : (box36640_8_gram7_run24.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a09893878793)) = box36640_8_gram7_run32 := by decide +kernel

private def box36640_8_gram7_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram7_run32.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a1))).map Grid.toRows)
private def box36640_8_gram7_run40 : Option (Grid 11) := box36640_8_gram7_run40Rows.map Grid.ofRows
private theorem box36640_8_gram7_run40_eq : (box36640_8_gram7_run32.bind (run row36640Orientation.signs 8 0xa170a12071a970a9a098908370838073a09280929382984290a1)) = box36640_8_gram7_run40 := by decide +kernel

private def box36640_8_gram7_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram7_run40.bind (run row36640Orientation.signs 5 0xa170a12071a970a9a098))).map Grid.toRows)
private def box36640_8_gram7_run48 : Option (Grid 11) := box36640_8_gram7_run48Rows.map Grid.ofRows
private theorem box36640_8_gram7_run48_eq : (box36640_8_gram7_run40.bind (run row36640Orientation.signs 5 0xa170a12071a970a9a098)) = box36640_8_gram7_run48 := by decide +kernel

private theorem box36640_8_gram7_run : box36640_8_gram5_right.bind (run row36640Orientation.signs 53 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3a392a052a942405150213120321082a642a6a465a265a1652165619496549651) = box36640_8_gram7_run48 :=
  run_from_eq row36640Orientation.signs 8 45 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3a392a052a942405150213120321082a642a6a465a265a1652165619496549651 box36640_8_gram7_run0_eq (run_from_eq row36640Orientation.signs 8 37 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3a392a052a942405150213120321082a6 box36640_8_gram7_run8_eq (run_from_eq row36640Orientation.signs 8 29 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3 box36640_8_gram7_run16_eq (run_from_eq row36640Orientation.signs 8 21 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a76190413210 box36640_8_gram7_run24_eq (run_from_eq row36640Orientation.signs 8 13 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a09893878793 box36640_8_gram7_run32_eq (run_from_eq row36640Orientation.signs 8 5 0xa170a12071a970a9a098908370838073a09280929382984290a1 box36640_8_gram7_run40_eq (box36640_8_gram7_run48_eq))))))

def box36640_8_gram7 : Tree 11 := .close 53 0xa170a12071a970a9a098908370838073a09280929382984290a170a1a76171a0829071a9a0989387879390837083a09280929342a7619041321082a971a943a8a3989387a964925487a3a392a052a942405150213120321082a642a6a465a265a1652165619496549651
private theorem box36640_8_gram7_checked : box36640_8_gram7.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram5_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram7_run (by decide +kernel)

def box36640_8_gram5 : Tree 11 := .split 0 0x0 5 6 (76164477838864) box36640_8_gram6 box36640_8_gram7
private theorem box36640_8_gram5_checked : box36640_8_gram5.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram3_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram5_run box36640_8_gram5_left_eq box36640_8_gram5_right_eq box36640_8_gram6_checked box36640_8_gram7_checked

def box36640_8_gram3 : Tree 11 := .split 11 0x9041549140515021312032102194915454919154a452 5 6 (51780069501775) box36640_8_gram4 box36640_8_gram5
private theorem box36640_8_gram3_checked : box36640_8_gram3.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram2_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram3_run box36640_8_gram3_left_eq box36640_8_gram3_right_eq box36640_8_gram4_checked box36640_8_gram5_checked

private def box36640_8_gram8_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram2_right.bind (run row36640Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box36640_8_gram8_run0 : Option (Grid 11) := box36640_8_gram8_run0Rows.map Grid.ofRows
private theorem box36640_8_gram8_run0_eq : (box36640_8_gram2_right.bind (run row36640Orientation.signs 2 0x21949154)) = box36640_8_gram8_run0 := by decide +kernel

private theorem box36640_8_gram8_run : box36640_8_gram2_right.bind (run row36640Orientation.signs 2 0x21949154) = box36640_8_gram8_run0 :=
  box36640_8_gram8_run0_eq

private def box36640_8_gram8_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram8_run0 0 0 5 6 (51780069501775) false).map Grid.toRows)
private def box36640_8_gram8_left : Option (Grid 11) := box36640_8_gram8_leftRows.map Grid.ofRows
private theorem box36640_8_gram8_left_eq : splitChild? row36640Orientation.signs box36640_8_gram8_run0 0 0 5 6 (51780069501775) false = box36640_8_gram8_left := by decide +kernel

private def box36640_8_gram8_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram8_run0 0 0 5 6 (51780069501775) true).map Grid.toRows)
private def box36640_8_gram8_right : Option (Grid 11) := box36640_8_gram8_rightRows.map Grid.ofRows
private theorem box36640_8_gram8_right_eq : splitChild? row36640Orientation.signs box36640_8_gram8_run0 0 0 5 6 (51780069501775) true = box36640_8_gram8_right := by decide +kernel

private def box36640_8_gram9_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram8_left.bind (run row36640Orientation.signs 8 0x65a2a062605250213120a265216565a2a26565a282a6a2659651))).map Grid.toRows)
private def box36640_8_gram9_run0 : Option (Grid 11) := box36640_8_gram9_run0Rows.map Grid.ofRows
private theorem box36640_8_gram9_run0_eq : (box36640_8_gram8_left.bind (run row36640Orientation.signs 8 0x65a2a062605250213120a265216565a2a26565a282a6a2659651)) = box36640_8_gram9_run0 := by decide +kernel

private def box36640_8_gram9_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram9_run0.bind (run row36640Orientation.signs 5 0x65a2a062605250213120))).map Grid.toRows)
private def box36640_8_gram9_run8 : Option (Grid 11) := box36640_8_gram9_run8Rows.map Grid.ofRows
private theorem box36640_8_gram9_run8_eq : (box36640_8_gram9_run0.bind (run row36640Orientation.signs 5 0x65a2a062605250213120)) = box36640_8_gram9_run8 := by decide +kernel

private theorem box36640_8_gram9_run : box36640_8_gram8_left.bind (run row36640Orientation.signs 13 0x65a2a062605250213120a265216565a2a26565a282a6a2659651) = box36640_8_gram9_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0x65a2a062605250213120a265216565a2a26565a282a6a2659651 box36640_8_gram9_run0_eq (box36640_8_gram9_run8_eq)

private def box36640_8_gram9_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram9_run8 0 0 4 5 (76164477838864) false).map Grid.toRows)
private def box36640_8_gram9_left : Option (Grid 11) := box36640_8_gram9_leftRows.map Grid.ofRows
private theorem box36640_8_gram9_left_eq : splitChild? row36640Orientation.signs box36640_8_gram9_run8 0 0 4 5 (76164477838864) false = box36640_8_gram9_left := by decide +kernel

private def box36640_8_gram9_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram9_run8 0 0 4 5 (76164477838864) true).map Grid.toRows)
private def box36640_8_gram9_right : Option (Grid 11) := box36640_8_gram9_rightRows.map Grid.ofRows
private theorem box36640_8_gram9_right_eq : splitChild? row36640Orientation.signs box36640_8_gram9_run8 0 0 4 5 (76164477838864) true = box36640_8_gram9_right := by decide +kernel

private def box36640_8_gram10_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram9_left.bind (run row36640Orientation.signs 8 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a09280929382984290a170a19051321082a971a942a6a4657194a96496549154a452))).map Grid.toRows)
private def box36640_8_gram10_run0 : Option (Grid 11) := box36640_8_gram10_run0Rows.map Grid.ofRows
private theorem box36640_8_gram10_run0_eq : (box36640_8_gram9_left.bind (run row36640Orientation.signs 8 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a09280929382984290a170a19051321082a971a942a6a4657194a96496549154a452)) = box36640_8_gram10_run0 := by decide +kernel

private def box36640_8_gram10_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram10_run0.bind (run row36640Orientation.signs 8 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a09280929382984290a170a19051321082a9))).map Grid.toRows)
private def box36640_8_gram10_run8 : Option (Grid 11) := box36640_8_gram10_run8Rows.map Grid.ofRows
private theorem box36640_8_gram10_run8_eq : (box36640_8_gram10_run0.bind (run row36640Orientation.signs 8 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a09280929382984290a170a19051321082a9)) = box36640_8_gram10_run8 := by decide +kernel

private def box36640_8_gram10_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram10_run8.bind (run row36640Orientation.signs 8 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a092))).map Grid.toRows)
private def box36640_8_gram10_run16 : Option (Grid 11) := box36640_8_gram10_run16Rows.map Grid.ofRows
private theorem box36640_8_gram10_run16_eq : (box36640_8_gram10_run8.bind (run row36640Orientation.signs 8 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a092)) = box36640_8_gram10_run16 := by decide +kernel

private def box36640_8_gram10_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram10_run16.bind (run row36640Orientation.signs 8 0x71636143438263a16371436171a03120321082a971a931a9a3983298a098))).map Grid.toRows)
private def box36640_8_gram10_run24 : Option (Grid 11) := box36640_8_gram10_run24Rows.map Grid.ofRows
private theorem box36640_8_gram10_run24_eq : (box36640_8_gram10_run16.bind (run row36640Orientation.signs 8 0x71636143438263a16371436171a03120321082a971a931a9a3983298a098)) = box36640_8_gram10_run24 := by decide +kernel

private def box36640_8_gram10_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram10_run24.bind (run row36640Orientation.signs 7 0x71636143438263a16371436171a0))).map Grid.toRows)
private def box36640_8_gram10_run32 : Option (Grid 11) := box36640_8_gram10_run32Rows.map Grid.ofRows
private theorem box36640_8_gram10_run32_eq : (box36640_8_gram10_run24.bind (run row36640Orientation.signs 7 0x71636143438263a16371436171a0)) = box36640_8_gram10_run32 := by decide +kernel

private theorem box36640_8_gram10_run : box36640_8_gram9_left.bind (run row36640Orientation.signs 39 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a09280929382984290a170a19051321082a971a942a6a4657194a96496549154a452) = box36640_8_gram10_run32 :=
  run_from_eq row36640Orientation.signs 8 31 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a09280929382984290a170a19051321082a971a942a6a4657194a96496549154a452 box36640_8_gram10_run0_eq (run_from_eq row36640Orientation.signs 8 23 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a09280929382984290a170a19051321082a9 box36640_8_gram10_run8_eq (run_from_eq row36640Orientation.signs 8 15 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a092 box36640_8_gram10_run16_eq (run_from_eq row36640Orientation.signs 8 7 0x71636143438263a16371436171a03120321082a971a931a9a3983298a098 box36640_8_gram10_run24_eq (box36640_8_gram10_run32_eq))))

def box36640_8_gram10 : Tree 11 := .close 39 0x71636143438263a16371436171a03120321082a971a931a9a3983298a0989387a96421548793908370838073a09280929382984290a170a19051321082a971a942a6a4657194a96496549154a452
private theorem box36640_8_gram10_checked : box36640_8_gram10.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram9_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram10_run (by decide +kernel)

private def box36640_8_gram11_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram9_right.bind (run row36640Orientation.signs 8 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452))).map Grid.toRows)
private def box36640_8_gram11_run0 : Option (Grid 11) := box36640_8_gram11_run0Rows.map Grid.ofRows
private theorem box36640_8_gram11_run0_eq : (box36640_8_gram9_right.bind (run row36640Orientation.signs 8 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452)) = box36640_8_gram11_run0 := by decide +kernel

private def box36640_8_gram11_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram11_run0.bind (run row36640Orientation.signs 8 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6))).map Grid.toRows)
private def box36640_8_gram11_run8 : Option (Grid 11) := box36640_8_gram11_run8Rows.map Grid.ofRows
private theorem box36640_8_gram11_run8_eq : (box36640_8_gram11_run0.bind (run row36640Orientation.signs 8 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6)) = box36640_8_gram11_run8 := by decide +kernel

private def box36640_8_gram11_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram11_run8.bind (run row36640Orientation.signs 8 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964))).map Grid.toRows)
private def box36640_8_gram11_run16 : Option (Grid 11) := box36640_8_gram11_run16Rows.map Grid.ofRows
private theorem box36640_8_gram11_run16_eq : (box36640_8_gram11_run8.bind (run row36640Orientation.signs 8 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964)) = box36640_8_gram11_run16 := by decide +kernel

private def box36640_8_gram11_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram11_run16.bind (run row36640Orientation.signs 8 0x9165619496739143439293824382984263a163717130))).map Grid.toRows)
private def box36640_8_gram11_run24 : Option (Grid 11) := box36640_8_gram11_run24Rows.map Grid.ofRows
private theorem box36640_8_gram11_run24_eq : (box36640_8_gram11_run16.bind (run row36640Orientation.signs 8 0x9165619496739143439293824382984263a163717130)) = box36640_8_gram11_run24 := by decide +kernel

private def box36640_8_gram11_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram11_run24.bind (run row36640Orientation.signs 3 0x916561949673))).map Grid.toRows)
private def box36640_8_gram11_run32 : Option (Grid 11) := box36640_8_gram11_run32Rows.map Grid.ofRows
private theorem box36640_8_gram11_run32_eq : (box36640_8_gram11_run24.bind (run row36640Orientation.signs 3 0x916561949673)) = box36640_8_gram11_run32 := by decide +kernel

private theorem box36640_8_gram11_run : box36640_8_gram9_right.bind (run row36640Orientation.signs 35 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452) = box36640_8_gram11_run32 :=
  run_from_eq row36640Orientation.signs 8 27 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452 box36640_8_gram11_run0_eq (run_from_eq row36640Orientation.signs 8 19 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6 box36640_8_gram11_run8_eq (run_from_eq row36640Orientation.signs 8 11 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964 box36640_8_gram11_run16_eq (run_from_eq row36640Orientation.signs 8 3 0x9165619496739143439293824382984263a163717130 box36640_8_gram11_run24_eq (box36640_8_gram11_run32_eq))))

def box36640_8_gram11 : Tree 11 := .close 35 0x9165619496739143439293824382984263a1637171303120321082a971a931a9a3983298a964984270a13120321082a971a942a621a6a465a16571946194a96496549154a452
private theorem box36640_8_gram11_checked : box36640_8_gram11.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram9_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram11_run (by decide +kernel)

def box36640_8_gram9 : Tree 11 := .split 13 0x65a2a062605250213120a265216565a2a26565a282a6a2659651 4 5 (76164477838864) box36640_8_gram10 box36640_8_gram11
private theorem box36640_8_gram9_checked : box36640_8_gram9.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram8_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram9_run box36640_8_gram9_left_eq box36640_8_gram9_right_eq box36640_8_gram10_checked box36640_8_gram11_checked

private def box36640_8_gram12_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram8_right.bind (run row36640Orientation.signs 1 0x3120))).map Grid.toRows)
private def box36640_8_gram12_run0 : Option (Grid 11) := box36640_8_gram12_run0Rows.map Grid.ofRows
private theorem box36640_8_gram12_run0_eq : (box36640_8_gram8_right.bind (run row36640Orientation.signs 1 0x3120)) = box36640_8_gram12_run0 := by decide +kernel

private theorem box36640_8_gram12_run : box36640_8_gram8_right.bind (run row36640Orientation.signs 1 0x3120) = box36640_8_gram12_run0 :=
  box36640_8_gram12_run0_eq

private def box36640_8_gram12_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram12_run0 0 0 4 5 (76164477838864) false).map Grid.toRows)
private def box36640_8_gram12_left : Option (Grid 11) := box36640_8_gram12_leftRows.map Grid.ofRows
private theorem box36640_8_gram12_left_eq : splitChild? row36640Orientation.signs box36640_8_gram12_run0 0 0 4 5 (76164477838864) false = box36640_8_gram12_left := by decide +kernel

private def box36640_8_gram12_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram12_run0 0 0 4 5 (76164477838864) true).map Grid.toRows)
private def box36640_8_gram12_right : Option (Grid 11) := box36640_8_gram12_rightRows.map Grid.ofRows
private theorem box36640_8_gram12_right_eq : splitChild? row36640Orientation.signs box36640_8_gram12_run0 0 0 4 5 (76164477838864) true = box36640_8_gram12_right := by decide +kernel

private def box36640_8_gram13_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram12_left.bind (run row36640Orientation.signs 6 0x96513120321091542154a452))).map Grid.toRows)
private def box36640_8_gram13_run0 : Option (Grid 11) := box36640_8_gram13_run0Rows.map Grid.ofRows
private theorem box36640_8_gram13_run0_eq : (box36640_8_gram12_left.bind (run row36640Orientation.signs 6 0x96513120321091542154a452)) = box36640_8_gram13_run0 := by decide +kernel

private theorem box36640_8_gram13_run : box36640_8_gram12_left.bind (run row36640Orientation.signs 6 0x96513120321091542154a452) = box36640_8_gram13_run0 :=
  box36640_8_gram13_run0_eq

private def box36640_8_gram13_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram13_run0 0 0 5 6 (76164477838864) false).map Grid.toRows)
private def box36640_8_gram13_left : Option (Grid 11) := box36640_8_gram13_leftRows.map Grid.ofRows
private theorem box36640_8_gram13_left_eq : splitChild? row36640Orientation.signs box36640_8_gram13_run0 0 0 5 6 (76164477838864) false = box36640_8_gram13_left := by decide +kernel

private def box36640_8_gram13_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram13_run0 0 0 5 6 (76164477838864) true).map Grid.toRows)
private def box36640_8_gram13_right : Option (Grid 11) := box36640_8_gram13_rightRows.map Grid.ofRows
private theorem box36640_8_gram13_right_eq : splitChild? row36640Orientation.signs box36640_8_gram13_run0 0 0 5 6 (76164477838864) true = box36640_8_gram13_right := by decide +kernel

private def box36640_8_gram14_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram13_left.bind (run row36640Orientation.signs 5 0x502182a6a465a2652165))).map Grid.toRows)
private def box36640_8_gram14_run0 : Option (Grid 11) := box36640_8_gram14_run0Rows.map Grid.ofRows
private theorem box36640_8_gram14_run0_eq : (box36640_8_gram13_left.bind (run row36640Orientation.signs 5 0x502182a6a465a2652165)) = box36640_8_gram14_run0 := by decide +kernel

private theorem box36640_8_gram14_run : box36640_8_gram13_left.bind (run row36640Orientation.signs 5 0x502182a6a465a2652165) = box36640_8_gram14_run0 :=
  box36640_8_gram14_run0_eq

private def box36640_8_gram14_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram14_run0 0 0 4 5 (63972273670319) false).map Grid.toRows)
private def box36640_8_gram14_left : Option (Grid 11) := box36640_8_gram14_leftRows.map Grid.ofRows
private theorem box36640_8_gram14_left_eq : splitChild? row36640Orientation.signs box36640_8_gram14_run0 0 0 4 5 (63972273670319) false = box36640_8_gram14_left := by decide +kernel

private def box36640_8_gram14_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram14_run0 0 0 4 5 (63972273670319) true).map Grid.toRows)
private def box36640_8_gram14_right : Option (Grid 11) := box36640_8_gram14_rightRows.map Grid.ofRows
private theorem box36640_8_gram14_right_eq : splitChild? row36640Orientation.signs box36640_8_gram14_run0 0 0 4 5 (63972273670319) true = box36640_8_gram14_right := by decide +kernel

private def box36640_8_gram15_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram14_left.bind (run row36640Orientation.signs 8 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098a96490837083a0928092a052a761904182a971a9a4656194a964965491544051))).map Grid.toRows)
private def box36640_8_gram15_run0 : Option (Grid 11) := box36640_8_gram15_run0Rows.map Grid.ofRows
private theorem box36640_8_gram15_run0_eq : (box36640_8_gram14_left.bind (run row36640Orientation.signs 8 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098a96490837083a0928092a052a761904182a971a9a4656194a964965491544051)) = box36640_8_gram15_run0 := by decide +kernel

private def box36640_8_gram15_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram15_run0.bind (run row36640Orientation.signs 8 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098a96490837083a0928092a052a7619041))).map Grid.toRows)
private def box36640_8_gram15_run8 : Option (Grid 11) := box36640_8_gram15_run8Rows.map Grid.ofRows
private theorem box36640_8_gram15_run8_eq : (box36640_8_gram15_run0.bind (run row36640Orientation.signs 8 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098a96490837083a0928092a052a7619041)) = box36640_8_gram15_run8 := by decide +kernel

private def box36640_8_gram15_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram15_run8.bind (run row36640Orientation.signs 8 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098))).map Grid.toRows)
private def box36640_8_gram15_run16 : Option (Grid 11) := box36640_8_gram15_run16Rows.map Grid.ofRows
private theorem box36640_8_gram15_run16_eq : (box36640_8_gram15_run8.bind (run row36640Orientation.signs 8 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098)) = box36640_8_gram15_run16 := by decide +kernel

private def box36640_8_gram15_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram15_run16.bind (run row36640Orientation.signs 6 0x8073809290a170a1a7618230))).map Grid.toRows)
private def box36640_8_gram15_run24 : Option (Grid 11) := box36640_8_gram15_run24Rows.map Grid.ofRows
private theorem box36640_8_gram15_run24_eq : (box36640_8_gram15_run16.bind (run row36640Orientation.signs 6 0x8073809290a170a1a7618230)) = box36640_8_gram15_run24 := by decide +kernel

private theorem box36640_8_gram15_run : box36640_8_gram14_left.bind (run row36640Orientation.signs 30 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098a96490837083a0928092a052a761904182a971a9a4656194a964965491544051) = box36640_8_gram15_run24 :=
  run_from_eq row36640Orientation.signs 8 22 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098a96490837083a0928092a052a761904182a971a9a4656194a964965491544051 box36640_8_gram15_run0_eq (run_from_eq row36640Orientation.signs 8 14 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098a96490837083a0928092a052a7619041 box36640_8_gram15_run8_eq (run_from_eq row36640Orientation.signs 8 6 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098 box36640_8_gram15_run16_eq (box36640_8_gram15_run24_eq)))

def box36640_8_gram15 : Tree 11 := .close 30 0x8073809290a170a1a7618230321087a982a971a931a9a3983298a098a96490837083a0928092a052a761904182a971a9a4656194a964965491544051
private theorem box36640_8_gram15_checked : box36640_8_gram15.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram14_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram15_run (by decide +kernel)

private def box36640_8_gram16_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram14_right.bind (run row36640Orientation.signs 8 0x964343a8a39763979382a761321082a971a931a9a3986194a96496549154))).map Grid.toRows)
private def box36640_8_gram16_run0 : Option (Grid 11) := box36640_8_gram16_run0Rows.map Grid.ofRows
private theorem box36640_8_gram16_run0_eq : (box36640_8_gram14_right.bind (run row36640Orientation.signs 8 0x964343a8a39763979382a761321082a971a931a9a3986194a96496549154)) = box36640_8_gram16_run0 := by decide +kernel

private def box36640_8_gram16_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram16_run0.bind (run row36640Orientation.signs 7 0x964343a8a39763979382a7613210))).map Grid.toRows)
private def box36640_8_gram16_run8 : Option (Grid 11) := box36640_8_gram16_run8Rows.map Grid.ofRows
private theorem box36640_8_gram16_run8_eq : (box36640_8_gram16_run0.bind (run row36640Orientation.signs 7 0x964343a8a39763979382a7613210)) = box36640_8_gram16_run8 := by decide +kernel

private theorem box36640_8_gram16_run : box36640_8_gram14_right.bind (run row36640Orientation.signs 15 0x964343a8a39763979382a761321082a971a931a9a3986194a96496549154) = box36640_8_gram16_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0x964343a8a39763979382a761321082a971a931a9a3986194a96496549154 box36640_8_gram16_run0_eq (box36640_8_gram16_run8_eq)

def box36640_8_gram16 : Tree 11 := .close 15 0x964343a8a39763979382a761321082a971a931a9a3986194a96496549154
private theorem box36640_8_gram16_checked : box36640_8_gram16.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram14_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram16_run (by decide +kernel)

def box36640_8_gram14 : Tree 11 := .split 5 0x502182a6a465a2652165 4 5 (63972273670319) box36640_8_gram15 box36640_8_gram16
private theorem box36640_8_gram14_checked : box36640_8_gram14.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram13_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram14_run box36640_8_gram14_left_eq box36640_8_gram14_right_eq box36640_8_gram15_checked box36640_8_gram16_checked

private def box36640_8_gram17_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram13_right.bind (run row36640Orientation.signs 8 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342321043a842a6a964a392a452a9423120321042a6a465a265a165216561949654))).map Grid.toRows)
private def box36640_8_gram17_run0 : Option (Grid 11) := box36640_8_gram17_run0Rows.map Grid.ofRows
private theorem box36640_8_gram17_run0_eq : (box36640_8_gram13_right.bind (run row36640Orientation.signs 8 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342321043a842a6a964a392a452a9423120321042a6a465a265a165216561949654)) = box36640_8_gram17_run0 := by decide +kernel

private def box36640_8_gram17_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram17_run0.bind (run row36640Orientation.signs 8 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342321043a842a6a964a392a452a9423120))).map Grid.toRows)
private def box36640_8_gram17_run8 : Option (Grid 11) := box36640_8_gram17_run8Rows.map Grid.ofRows
private theorem box36640_8_gram17_run8_eq : (box36640_8_gram17_run0.bind (run row36640Orientation.signs 8 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342321043a842a6a964a392a452a9423120)) = box36640_8_gram17_run8 := by decide +kernel

private def box36640_8_gram17_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram17_run8.bind (run row36640Orientation.signs 8 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342))).map Grid.toRows)
private def box36640_8_gram17_run16 : Option (Grid 11) := box36640_8_gram17_run16Rows.map Grid.ofRows
private theorem box36640_8_gram17_run16_eq : (box36640_8_gram17_run8.bind (run row36640Orientation.signs 8 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342)) = box36640_8_gram17_run16 := by decide +kernel

private def box36640_8_gram17_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram17_run16.bind (run row36640Orientation.signs 8 0x43a84397a3877496a36493648793964343a86397a4529342a36143a86397))).map Grid.toRows)
private def box36640_8_gram17_run24 : Option (Grid 11) := box36640_8_gram17_run24Rows.map Grid.ofRows
private theorem box36640_8_gram17_run24_eq : (box36640_8_gram17_run16.bind (run row36640Orientation.signs 8 0x43a84397a3877496a36493648793964343a86397a4529342a36143a86397)) = box36640_8_gram17_run24 := by decide +kernel

private def box36640_8_gram17_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram17_run24.bind (run row36640Orientation.signs 7 0x43a84397a3877496a36493648793))).map Grid.toRows)
private def box36640_8_gram17_run32 : Option (Grid 11) := box36640_8_gram17_run32Rows.map Grid.ofRows
private theorem box36640_8_gram17_run32_eq : (box36640_8_gram17_run24.bind (run row36640Orientation.signs 7 0x43a84397a3877496a36493648793)) = box36640_8_gram17_run32 := by decide +kernel

private theorem box36640_8_gram17_run : box36640_8_gram13_right.bind (run row36640Orientation.signs 39 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342321043a842a6a964a392a452a9423120321042a6a465a265a165216561949654) = box36640_8_gram17_run32 :=
  run_from_eq row36640Orientation.signs 8 31 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342321043a842a6a964a392a452a9423120321042a6a465a265a165216561949654 box36640_8_gram17_run0_eq (run_from_eq row36640Orientation.signs 8 23 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342321043a842a6a964a392a452a9423120 box36640_8_gram17_run8_eq (run_from_eq row36640Orientation.signs 8 15 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342 box36640_8_gram17_run16_eq (run_from_eq row36640Orientation.signs 8 7 0x43a84397a3877496a36493648793964343a86397a4529342a36143a86397 box36640_8_gram17_run24_eq (box36640_8_gram17_run32_eq))))

def box36640_8_gram17 : Tree 11 := .close 39 0x43a84397a3877496a36493648793964343a86397a4529342a36143a863979342a36143a8639742a6a392a4529342321043a842a6a964a392a452a9423120321042a6a465a265a165216561949654
private theorem box36640_8_gram17_checked : box36640_8_gram17.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram13_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram17_run (by decide +kernel)

def box36640_8_gram13 : Tree 11 := .split 6 0x96513120321091542154a452 5 6 (76164477838864) box36640_8_gram14 box36640_8_gram17
private theorem box36640_8_gram13_checked : box36640_8_gram13.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram12_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram13_run box36640_8_gram13_left_eq box36640_8_gram13_right_eq box36640_8_gram14_checked box36640_8_gram17_checked

private def box36640_8_gram18_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram12_right.bind (run row36640Orientation.signs 2 0x86549154))).map Grid.toRows)
private def box36640_8_gram18_run0 : Option (Grid 11) := box36640_8_gram18_run0Rows.map Grid.ofRows
private theorem box36640_8_gram18_run0_eq : (box36640_8_gram12_right.bind (run row36640Orientation.signs 2 0x86549154)) = box36640_8_gram18_run0 := by decide +kernel

private theorem box36640_8_gram18_run : box36640_8_gram12_right.bind (run row36640Orientation.signs 2 0x86549154) = box36640_8_gram18_run0 :=
  box36640_8_gram18_run0_eq

private def box36640_8_gram18_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram18_run0 0 0 5 6 (76164477838864) false).map Grid.toRows)
private def box36640_8_gram18_left : Option (Grid 11) := box36640_8_gram18_leftRows.map Grid.ofRows
private theorem box36640_8_gram18_left_eq : splitChild? row36640Orientation.signs box36640_8_gram18_run0 0 0 5 6 (76164477838864) false = box36640_8_gram18_left := by decide +kernel

private def box36640_8_gram18_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram18_run0 0 0 5 6 (76164477838864) true).map Grid.toRows)
private def box36640_8_gram18_right : Option (Grid 11) := box36640_8_gram18_rightRows.map Grid.ofRows
private theorem box36640_8_gram18_right_eq : splitChild? row36640Orientation.signs box36640_8_gram18_run0 0 0 5 6 (76164477838864) true = box36640_8_gram18_right := by decide +kernel

private def box36640_8_gram19_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram18_left.bind (run row36640Orientation.signs 8 0x312032103120321021653120321031203210a4656194a4523120321082a67465a2657165216596549651))).map Grid.toRows)
private def box36640_8_gram19_run0 : Option (Grid 11) := box36640_8_gram19_run0Rows.map Grid.ofRows
private theorem box36640_8_gram19_run0_eq : (box36640_8_gram18_left.bind (run row36640Orientation.signs 8 0x312032103120321021653120321031203210a4656194a4523120321082a67465a2657165216596549651)) = box36640_8_gram19_run0 := by decide +kernel

private def box36640_8_gram19_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram19_run0.bind (run row36640Orientation.signs 8 0x312032103120321021653120321031203210a4656194a4523120))).map Grid.toRows)
private def box36640_8_gram19_run8 : Option (Grid 11) := box36640_8_gram19_run8Rows.map Grid.ofRows
private theorem box36640_8_gram19_run8_eq : (box36640_8_gram19_run0.bind (run row36640Orientation.signs 8 0x312032103120321021653120321031203210a4656194a4523120)) = box36640_8_gram19_run8 := by decide +kernel

private def box36640_8_gram19_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram19_run8.bind (run row36640Orientation.signs 5 0x31203210312032102165))).map Grid.toRows)
private def box36640_8_gram19_run16 : Option (Grid 11) := box36640_8_gram19_run16Rows.map Grid.ofRows
private theorem box36640_8_gram19_run16_eq : (box36640_8_gram19_run8.bind (run row36640Orientation.signs 5 0x31203210312032102165)) = box36640_8_gram19_run16 := by decide +kernel

private theorem box36640_8_gram19_run : box36640_8_gram18_left.bind (run row36640Orientation.signs 21 0x312032103120321021653120321031203210a4656194a4523120321082a67465a2657165216596549651) = box36640_8_gram19_run16 :=
  run_from_eq row36640Orientation.signs 8 13 0x312032103120321021653120321031203210a4656194a4523120321082a67465a2657165216596549651 box36640_8_gram19_run0_eq (run_from_eq row36640Orientation.signs 8 5 0x312032103120321021653120321031203210a4656194a4523120 box36640_8_gram19_run8_eq (box36640_8_gram19_run16_eq))

private def box36640_8_gram19_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram19_run16 0 0 4 5 (88356682007408) false).map Grid.toRows)
private def box36640_8_gram19_left : Option (Grid 11) := box36640_8_gram19_leftRows.map Grid.ofRows
private theorem box36640_8_gram19_left_eq : splitChild? row36640Orientation.signs box36640_8_gram19_run16 0 0 4 5 (88356682007408) false = box36640_8_gram19_left := by decide +kernel

private def box36640_8_gram19_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram19_run16 0 0 4 5 (88356682007408) true).map Grid.toRows)
private def box36640_8_gram19_right : Option (Grid 11) := box36640_8_gram19_rightRows.map Grid.ofRows
private theorem box36640_8_gram19_right_eq : splitChild? row36640Orientation.signs box36640_8_gram19_run16 0 0 4 5 (88356682007408) true = box36640_8_gram19_right := by decide +kernel

private def box36640_8_gram20_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram19_left.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371a961a39842a67196a465a165216571946194a96496549154a062605242515021))).map Grid.toRows)
private def box36640_8_gram20_run0 : Option (Grid 11) := box36640_8_gram20_run0Rows.map Grid.ofRows
private theorem box36640_8_gram20_run0_eq : (box36640_8_gram19_left.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371a961a39842a67196a465a165216571946194a96496549154a062605242515021)) = box36640_8_gram20_run0 := by decide +kernel

private def box36640_8_gram20_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram20_run0.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371a961a39842a67196a465a16521657194))).map Grid.toRows)
private def box36640_8_gram20_run8 : Option (Grid 11) := box36640_8_gram20_run8Rows.map Grid.ofRows
private theorem box36640_8_gram20_run8_eq : (box36640_8_gram20_run0.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371a961a39842a67196a465a16521657194)) = box36640_8_gram20_run8 := by decide +kernel

private def box36640_8_gram20_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram20_run8.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371))).map Grid.toRows)
private def box36640_8_gram20_run16 : Option (Grid 11) := box36640_8_gram20_run16Rows.map Grid.ofRows
private theorem box36640_8_gram20_run16_eq : (box36640_8_gram20_run8.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371)) = box36640_8_gram20_run16 := by decide +kernel

private def box36640_8_gram20_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram20_run16.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8))).map Grid.toRows)
private def box36640_8_gram20_run24 : Option (Grid 11) := box36640_8_gram20_run24Rows.map Grid.ofRows
private theorem box36640_8_gram20_run24_eq : (box36640_8_gram20_run16.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8)) = box36640_8_gram20_run24 := by decide +kernel

private def box36640_8_gram20_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram20_run24.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371))).map Grid.toRows)
private def box36640_8_gram20_run32 : Option (Grid 11) := box36640_8_gram20_run32Rows.map Grid.ofRows
private theorem box36640_8_gram20_run32_eq : (box36640_8_gram20_run24.bind (run row36640Orientation.signs 8 0x3210329893a731a7a384a48382734392a371)) = box36640_8_gram20_run32 := by decide +kernel

private def box36640_8_gram20_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram20_run32.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_8_gram20_run40 : Option (Grid 11) := box36640_8_gram20_run40Rows.map Grid.ofRows
private theorem box36640_8_gram20_run40_eq : (box36640_8_gram20_run32.bind (run row36640Orientation.signs 1 0x3210)) = box36640_8_gram20_run40 := by decide +kernel

private theorem box36640_8_gram20_run : box36640_8_gram19_left.bind (run row36640Orientation.signs 41 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371a961a39842a67196a465a165216571946194a96496549154a062605242515021) = box36640_8_gram20_run40 :=
  run_from_eq row36640Orientation.signs 8 33 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371a961a39842a67196a465a165216571946194a96496549154a062605242515021 box36640_8_gram20_run0_eq (run_from_eq row36640Orientation.signs 8 25 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371a961a39842a67196a465a16521657194 box36640_8_gram20_run8_eq (run_from_eq row36640Orientation.signs 8 17 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371 box36640_8_gram20_run16_eq (run_from_eq row36640Orientation.signs 8 9 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8 box36640_8_gram20_run24_eq (run_from_eq row36640Orientation.signs 8 1 0x3210329893a731a7a384a48382734392a371 box36640_8_gram20_run32_eq (box36640_8_gram20_run40_eq)))))

def box36640_8_gram20 : Tree 11 := .close 41 0x3210329893a731a7a384a48382734392a371a76171303120321082a972a931a943a8a3989387a964925487a393a170a1a371a961a39842a67196a465a165216571946194a96496549154a062605242515021
private theorem box36640_8_gram20_checked : box36640_8_gram20.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram19_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram20_run (by decide +kernel)

private def box36640_8_gram21_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram19_right.bind (run row36640Orientation.signs 8 0x9371934171303120321043a8329871963196619470a1a37163719361965192513120321082a931a9a39863977196216571946194a96498649654865482549154a0525021))).map Grid.toRows)
private def box36640_8_gram21_run0 : Option (Grid 11) := box36640_8_gram21_run0Rows.map Grid.ofRows
private theorem box36640_8_gram21_run0_eq : (box36640_8_gram19_right.bind (run row36640Orientation.signs 8 0x9371934171303120321043a8329871963196619470a1a37163719361965192513120321082a931a9a39863977196216571946194a96498649654865482549154a0525021)) = box36640_8_gram21_run0 := by decide +kernel

private def box36640_8_gram21_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram21_run0.bind (run row36640Orientation.signs 8 0x9371934171303120321043a8329871963196619470a1a37163719361965192513120321082a931a9a39863977196216571946194))).map Grid.toRows)
private def box36640_8_gram21_run8 : Option (Grid 11) := box36640_8_gram21_run8Rows.map Grid.ofRows
private theorem box36640_8_gram21_run8_eq : (box36640_8_gram21_run0.bind (run row36640Orientation.signs 8 0x9371934171303120321043a8329871963196619470a1a37163719361965192513120321082a931a9a39863977196216571946194)) = box36640_8_gram21_run8 := by decide +kernel

private def box36640_8_gram21_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram21_run8.bind (run row36640Orientation.signs 8 0x9371934171303120321043a8329871963196619470a1a371637193619651925131203210))).map Grid.toRows)
private def box36640_8_gram21_run16 : Option (Grid 11) := box36640_8_gram21_run16Rows.map Grid.ofRows
private theorem box36640_8_gram21_run16_eq : (box36640_8_gram21_run8.bind (run row36640Orientation.signs 8 0x9371934171303120321043a8329871963196619470a1a371637193619651925131203210)) = box36640_8_gram21_run16 := by decide +kernel

private def box36640_8_gram21_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram21_run16.bind (run row36640Orientation.signs 8 0x9371934171303120321043a83298719631966194))).map Grid.toRows)
private def box36640_8_gram21_run24 : Option (Grid 11) := box36640_8_gram21_run24Rows.map Grid.ofRows
private theorem box36640_8_gram21_run24_eq : (box36640_8_gram21_run16.bind (run row36640Orientation.signs 8 0x9371934171303120321043a83298719631966194)) = box36640_8_gram21_run24 := by decide +kernel

private def box36640_8_gram21_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram21_run24.bind (run row36640Orientation.signs 2 0x93719341))).map Grid.toRows)
private def box36640_8_gram21_run32 : Option (Grid 11) := box36640_8_gram21_run32Rows.map Grid.ofRows
private theorem box36640_8_gram21_run32_eq : (box36640_8_gram21_run24.bind (run row36640Orientation.signs 2 0x93719341)) = box36640_8_gram21_run32 := by decide +kernel

private theorem box36640_8_gram21_run : box36640_8_gram19_right.bind (run row36640Orientation.signs 34 0x9371934171303120321043a8329871963196619470a1a37163719361965192513120321082a931a9a39863977196216571946194a96498649654865482549154a0525021) = box36640_8_gram21_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0x9371934171303120321043a8329871963196619470a1a37163719361965192513120321082a931a9a39863977196216571946194a96498649654865482549154a0525021 box36640_8_gram21_run0_eq (run_from_eq row36640Orientation.signs 8 18 0x9371934171303120321043a8329871963196619470a1a37163719361965192513120321082a931a9a39863977196216571946194 box36640_8_gram21_run8_eq (run_from_eq row36640Orientation.signs 8 10 0x9371934171303120321043a8329871963196619470a1a371637193619651925131203210 box36640_8_gram21_run16_eq (run_from_eq row36640Orientation.signs 8 2 0x9371934171303120321043a83298719631966194 box36640_8_gram21_run24_eq (box36640_8_gram21_run32_eq))))

def box36640_8_gram21 : Tree 11 := .close 34 0x9371934171303120321043a8329871963196619470a1a37163719361965192513120321082a931a9a39863977196216571946194a96498649654865482549154a0525021
private theorem box36640_8_gram21_checked : box36640_8_gram21.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram19_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram21_run (by decide +kernel)

def box36640_8_gram19 : Tree 11 := .split 21 0x312032103120321021653120321031203210a4656194a4523120321082a67465a2657165216596549651 4 5 (88356682007408) box36640_8_gram20 box36640_8_gram21
private theorem box36640_8_gram19_checked : box36640_8_gram19.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram18_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram19_run box36640_8_gram19_left_eq box36640_8_gram19_right_eq box36640_8_gram20_checked box36640_8_gram21_checked

private def box36640_8_gram22_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram18_right.bind (run row36640Orientation.signs 8 0x32103120321031203210312032107465a265716521659651))).map Grid.toRows)
private def box36640_8_gram22_run0 : Option (Grid 11) := box36640_8_gram22_run0Rows.map Grid.ofRows
private theorem box36640_8_gram22_run0_eq : (box36640_8_gram18_right.bind (run row36640Orientation.signs 8 0x32103120321031203210312032107465a265716521659651)) = box36640_8_gram22_run0 := by decide +kernel

private def box36640_8_gram22_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram22_run0.bind (run row36640Orientation.signs 4 0x3210312032103120))).map Grid.toRows)
private def box36640_8_gram22_run8 : Option (Grid 11) := box36640_8_gram22_run8Rows.map Grid.ofRows
private theorem box36640_8_gram22_run8_eq : (box36640_8_gram22_run0.bind (run row36640Orientation.signs 4 0x3210312032103120)) = box36640_8_gram22_run8 := by decide +kernel

private theorem box36640_8_gram22_run : box36640_8_gram18_right.bind (run row36640Orientation.signs 12 0x32103120321031203210312032107465a265716521659651) = box36640_8_gram22_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x32103120321031203210312032107465a265716521659651 box36640_8_gram22_run0_eq (box36640_8_gram22_run8_eq)

private def box36640_8_gram22_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram22_run8 0 0 4 5 (88356682007408) false).map Grid.toRows)
private def box36640_8_gram22_left : Option (Grid 11) := box36640_8_gram22_leftRows.map Grid.ofRows
private theorem box36640_8_gram22_left_eq : splitChild? row36640Orientation.signs box36640_8_gram22_run8 0 0 4 5 (88356682007408) false = box36640_8_gram22_left := by decide +kernel

private def box36640_8_gram22_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram22_run8 0 0 4 5 (88356682007408) true).map Grid.toRows)
private def box36640_8_gram22_right : Option (Grid 11) := box36640_8_gram22_rightRows.map Grid.ofRows
private theorem box36640_8_gram22_right_eq : splitChild? row36640Orientation.signs box36640_8_gram22_run8 0 0 4 5 (88356682007408) true = box36640_8_gram22_right := by decide +kernel

private def box36640_8_gram23_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram22_left.bind (run row36640Orientation.signs 8 0x3120321031a732a4a38431844392324043a89254a452a371a7614051502142a681a621a67196a465a1657194619496549154a452))).map Grid.toRows)
private def box36640_8_gram23_run0 : Option (Grid 11) := box36640_8_gram23_run0Rows.map Grid.ofRows
private theorem box36640_8_gram23_run0_eq : (box36640_8_gram22_left.bind (run row36640Orientation.signs 8 0x3120321031a732a4a38431844392324043a89254a452a371a7614051502142a681a621a67196a465a1657194619496549154a452)) = box36640_8_gram23_run0 := by decide +kernel

private def box36640_8_gram23_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram23_run0.bind (run row36640Orientation.signs 8 0x3120321031a732a4a38431844392324043a89254a452a371a7614051502142a681a621a6))).map Grid.toRows)
private def box36640_8_gram23_run8 : Option (Grid 11) := box36640_8_gram23_run8Rows.map Grid.ofRows
private theorem box36640_8_gram23_run8_eq : (box36640_8_gram23_run0.bind (run row36640Orientation.signs 8 0x3120321031a732a4a38431844392324043a89254a452a371a7614051502142a681a621a6)) = box36640_8_gram23_run8 := by decide +kernel

private def box36640_8_gram23_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram23_run8.bind (run row36640Orientation.signs 8 0x3120321031a732a4a38431844392324043a89254))).map Grid.toRows)
private def box36640_8_gram23_run16 : Option (Grid 11) := box36640_8_gram23_run16Rows.map Grid.ofRows
private theorem box36640_8_gram23_run16_eq : (box36640_8_gram23_run8.bind (run row36640Orientation.signs 8 0x3120321031a732a4a38431844392324043a89254)) = box36640_8_gram23_run16 := by decide +kernel

private def box36640_8_gram23_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram23_run16.bind (run row36640Orientation.signs 2 0x31203210))).map Grid.toRows)
private def box36640_8_gram23_run24 : Option (Grid 11) := box36640_8_gram23_run24Rows.map Grid.ofRows
private theorem box36640_8_gram23_run24_eq : (box36640_8_gram23_run16.bind (run row36640Orientation.signs 2 0x31203210)) = box36640_8_gram23_run24 := by decide +kernel

private theorem box36640_8_gram23_run : box36640_8_gram22_left.bind (run row36640Orientation.signs 26 0x3120321031a732a4a38431844392324043a89254a452a371a7614051502142a681a621a67196a465a1657194619496549154a452) = box36640_8_gram23_run24 :=
  run_from_eq row36640Orientation.signs 8 18 0x3120321031a732a4a38431844392324043a89254a452a371a7614051502142a681a621a67196a465a1657194619496549154a452 box36640_8_gram23_run0_eq (run_from_eq row36640Orientation.signs 8 10 0x3120321031a732a4a38431844392324043a89254a452a371a7614051502142a681a621a6 box36640_8_gram23_run8_eq (run_from_eq row36640Orientation.signs 8 2 0x3120321031a732a4a38431844392324043a89254 box36640_8_gram23_run16_eq (box36640_8_gram23_run24_eq)))

def box36640_8_gram23 : Tree 11 := .close 26 0x3120321031a732a4a38431844392324043a89254a452a371a7614051502142a681a621a67196a465a1657194619496549154a452
private theorem box36640_8_gram23_checked : box36640_8_gram23.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram22_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram23_run (by decide +kernel)

private def box36640_8_gram24_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram22_right.bind (run row36640Orientation.signs 8 0x4195519491636391637131203298938782a68654825487a3a3719251854181a621a67196a16571946194965486549154))).map Grid.toRows)
private def box36640_8_gram24_run0 : Option (Grid 11) := box36640_8_gram24_run0Rows.map Grid.ofRows
private theorem box36640_8_gram24_run0_eq : (box36640_8_gram22_right.bind (run row36640Orientation.signs 8 0x4195519491636391637131203298938782a68654825487a3a3719251854181a621a67196a16571946194965486549154)) = box36640_8_gram24_run0 := by decide +kernel

private def box36640_8_gram24_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram24_run0.bind (run row36640Orientation.signs 8 0x4195519491636391637131203298938782a68654825487a3a3719251854181a6))).map Grid.toRows)
private def box36640_8_gram24_run8 : Option (Grid 11) := box36640_8_gram24_run8Rows.map Grid.ofRows
private theorem box36640_8_gram24_run8_eq : (box36640_8_gram24_run0.bind (run row36640Orientation.signs 8 0x4195519491636391637131203298938782a68654825487a3a3719251854181a6)) = box36640_8_gram24_run8 := by decide +kernel

private def box36640_8_gram24_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram24_run8.bind (run row36640Orientation.signs 8 0x41955194916363916371312032989387))).map Grid.toRows)
private def box36640_8_gram24_run16 : Option (Grid 11) := box36640_8_gram24_run16Rows.map Grid.ofRows
private theorem box36640_8_gram24_run16_eq : (box36640_8_gram24_run8.bind (run row36640Orientation.signs 8 0x41955194916363916371312032989387)) = box36640_8_gram24_run16 := by decide +kernel

private theorem box36640_8_gram24_run : box36640_8_gram22_right.bind (run row36640Orientation.signs 24 0x4195519491636391637131203298938782a68654825487a3a3719251854181a621a67196a16571946194965486549154) = box36640_8_gram24_run16 :=
  run_from_eq row36640Orientation.signs 8 16 0x4195519491636391637131203298938782a68654825487a3a3719251854181a621a67196a16571946194965486549154 box36640_8_gram24_run0_eq (run_from_eq row36640Orientation.signs 8 8 0x4195519491636391637131203298938782a68654825487a3a3719251854181a6 box36640_8_gram24_run8_eq (box36640_8_gram24_run16_eq))

def box36640_8_gram24 : Tree 11 := .close 24 0x4195519491636391637131203298938782a68654825487a3a3719251854181a621a67196a16571946194965486549154
private theorem box36640_8_gram24_checked : box36640_8_gram24.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram22_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram24_run (by decide +kernel)

def box36640_8_gram22 : Tree 11 := .split 12 0x32103120321031203210312032107465a265716521659651 4 5 (88356682007408) box36640_8_gram23 box36640_8_gram24
private theorem box36640_8_gram22_checked : box36640_8_gram22.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram18_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram22_run box36640_8_gram22_left_eq box36640_8_gram22_right_eq box36640_8_gram23_checked box36640_8_gram24_checked

def box36640_8_gram18 : Tree 11 := .split 2 0x86549154 5 6 (76164477838864) box36640_8_gram19 box36640_8_gram22
private theorem box36640_8_gram18_checked : box36640_8_gram18.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram12_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram18_run box36640_8_gram18_left_eq box36640_8_gram18_right_eq box36640_8_gram19_checked box36640_8_gram22_checked

def box36640_8_gram12 : Tree 11 := .split 1 0x3120 4 5 (76164477838864) box36640_8_gram13 box36640_8_gram18
private theorem box36640_8_gram12_checked : box36640_8_gram12.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram8_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram12_run box36640_8_gram12_left_eq box36640_8_gram12_right_eq box36640_8_gram13_checked box36640_8_gram18_checked

def box36640_8_gram8 : Tree 11 := .split 2 0x21949154 5 6 (51780069501775) box36640_8_gram9 box36640_8_gram12
private theorem box36640_8_gram8_checked : box36640_8_gram8.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram2_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram8_run box36640_8_gram8_left_eq box36640_8_gram8_right_eq box36640_8_gram9_checked box36640_8_gram12_checked

def box36640_8_gram2 : Tree 11 := .split 1 0xa265 4 5 (51780069501775) box36640_8_gram3 box36640_8_gram8
private theorem box36640_8_gram2_checked : box36640_8_gram2.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram1_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram2_run box36640_8_gram2_left_eq box36640_8_gram2_right_eq box36640_8_gram3_checked box36640_8_gram8_checked

private theorem box36640_8_gram25_run : box36640_8_gram1_right.bind (run row36640Orientation.signs 0 0x0) = box36640_8_gram1_right :=
  run_from_zero row36640Orientation.signs 0 box36640_8_gram1_right

private def box36640_8_gram25_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram1_right 0 0 5 6 (149317702850131) false).map Grid.toRows)
private def box36640_8_gram25_left : Option (Grid 11) := box36640_8_gram25_leftRows.map Grid.ofRows
private theorem box36640_8_gram25_left_eq : splitChild? row36640Orientation.signs box36640_8_gram1_right 0 0 5 6 (149317702850131) false = box36640_8_gram25_left := by decide +kernel

private def box36640_8_gram25_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram1_right 0 0 5 6 (149317702850131) true).map Grid.toRows)
private def box36640_8_gram25_right : Option (Grid 11) := box36640_8_gram25_rightRows.map Grid.ofRows
private theorem box36640_8_gram25_right_eq : splitChild? row36640Orientation.signs box36640_8_gram1_right 0 0 5 6 (149317702850131) true = box36640_8_gram25_right := by decide +kernel

private def box36640_8_gram26_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram25_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_8_gram26_run0 : Option (Grid 11) := box36640_8_gram26_run0Rows.map Grid.ofRows
private theorem box36640_8_gram26_run0_eq : (box36640_8_gram25_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_8_gram26_run0 := by decide +kernel

private theorem box36640_8_gram26_run : box36640_8_gram25_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_8_gram26_run0 :=
  box36640_8_gram26_run0_eq

private def box36640_8_gram26_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram26_run0 0 0 4 5 (51780069501775) false).map Grid.toRows)
private def box36640_8_gram26_left : Option (Grid 11) := box36640_8_gram26_leftRows.map Grid.ofRows
private theorem box36640_8_gram26_left_eq : splitChild? row36640Orientation.signs box36640_8_gram26_run0 0 0 4 5 (51780069501775) false = box36640_8_gram26_left := by decide +kernel

private def box36640_8_gram26_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram26_run0 0 0 4 5 (51780069501775) true).map Grid.toRows)
private def box36640_8_gram26_right : Option (Grid 11) := box36640_8_gram26_rightRows.map Grid.ofRows
private theorem box36640_8_gram26_right_eq : splitChild? row36640Orientation.signs box36640_8_gram26_run0 0 0 4 5 (51780069501775) true = box36640_8_gram26_right := by decide +kernel

private def box36640_8_gram27_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram26_left.bind (run row36640Orientation.signs 8 0x549132109654825491545491312021949154))).map Grid.toRows)
private def box36640_8_gram27_run0 : Option (Grid 11) := box36640_8_gram27_run0Rows.map Grid.ofRows
private theorem box36640_8_gram27_run0_eq : (box36640_8_gram26_left.bind (run row36640Orientation.signs 8 0x549132109654825491545491312021949154)) = box36640_8_gram27_run0 := by decide +kernel

private def box36640_8_gram27_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram27_run0.bind (run row36640Orientation.signs 1 0x5491))).map Grid.toRows)
private def box36640_8_gram27_run8 : Option (Grid 11) := box36640_8_gram27_run8Rows.map Grid.ofRows
private theorem box36640_8_gram27_run8_eq : (box36640_8_gram27_run0.bind (run row36640Orientation.signs 1 0x5491)) = box36640_8_gram27_run8 := by decide +kernel

private theorem box36640_8_gram27_run : box36640_8_gram26_left.bind (run row36640Orientation.signs 9 0x549132109654825491545491312021949154) = box36640_8_gram27_run8 :=
  run_from_eq row36640Orientation.signs 8 1 0x549132109654825491545491312021949154 box36640_8_gram27_run0_eq (box36640_8_gram27_run8_eq)

private def box36640_8_gram27_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram27_run8 0 0 5 6 (124933294513042) false).map Grid.toRows)
private def box36640_8_gram27_left : Option (Grid 11) := box36640_8_gram27_leftRows.map Grid.ofRows
private theorem box36640_8_gram27_left_eq : splitChild? row36640Orientation.signs box36640_8_gram27_run8 0 0 5 6 (124933294513042) false = box36640_8_gram27_left := by decide +kernel

private def box36640_8_gram27_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram27_run8 0 0 5 6 (124933294513042) true).map Grid.toRows)
private def box36640_8_gram27_right : Option (Grid 11) := box36640_8_gram27_rightRows.map Grid.ofRows
private theorem box36640_8_gram27_right_eq : splitChild? row36640Orientation.signs box36640_8_gram27_run8 0 0 5 6 (124933294513042) true = box36640_8_gram27_right := by decide +kernel

private def box36640_8_gram28_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram27_left.bind (run row36640Orientation.signs 8 0xa492a982a482829090838092984290418290809240519041502182a982a6219492544092a9429061904142a6a465a4529651905140515021a2652165615460525061))).map Grid.toRows)
private def box36640_8_gram28_run0 : Option (Grid 11) := box36640_8_gram28_run0Rows.map Grid.ofRows
private theorem box36640_8_gram28_run0_eq : (box36640_8_gram27_left.bind (run row36640Orientation.signs 8 0xa492a982a482829090838092984290418290809240519041502182a982a6219492544092a9429061904142a6a465a4529651905140515021a2652165615460525061)) = box36640_8_gram28_run0 := by decide +kernel

private def box36640_8_gram28_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram28_run0.bind (run row36640Orientation.signs 8 0xa492a982a482829090838092984290418290809240519041502182a982a6219492544092a9429061904142a6a465a4529651))).map Grid.toRows)
private def box36640_8_gram28_run8 : Option (Grid 11) := box36640_8_gram28_run8Rows.map Grid.ofRows
private theorem box36640_8_gram28_run8_eq : (box36640_8_gram28_run0.bind (run row36640Orientation.signs 8 0xa492a982a482829090838092984290418290809240519041502182a982a6219492544092a9429061904142a6a465a4529651)) = box36640_8_gram28_run8 := by decide +kernel

private def box36640_8_gram28_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram28_run8.bind (run row36640Orientation.signs 8 0xa492a982a482829090838092984290418290809240519041502182a982a621949254))).map Grid.toRows)
private def box36640_8_gram28_run16 : Option (Grid 11) := box36640_8_gram28_run16Rows.map Grid.ofRows
private theorem box36640_8_gram28_run16_eq : (box36640_8_gram28_run8.bind (run row36640Orientation.signs 8 0xa492a982a482829090838092984290418290809240519041502182a982a621949254)) = box36640_8_gram28_run16 := by decide +kernel

private def box36640_8_gram28_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram28_run16.bind (run row36640Orientation.signs 8 0xa492a982a482829090838092984290418290))).map Grid.toRows)
private def box36640_8_gram28_run24 : Option (Grid 11) := box36640_8_gram28_run24Rows.map Grid.ofRows
private theorem box36640_8_gram28_run24_eq : (box36640_8_gram28_run16.bind (run row36640Orientation.signs 8 0xa492a982a482829090838092984290418290)) = box36640_8_gram28_run24 := by decide +kernel

private def box36640_8_gram28_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram28_run24.bind (run row36640Orientation.signs 1 0xa492))).map Grid.toRows)
private def box36640_8_gram28_run32 : Option (Grid 11) := box36640_8_gram28_run32Rows.map Grid.ofRows
private theorem box36640_8_gram28_run32_eq : (box36640_8_gram28_run24.bind (run row36640Orientation.signs 1 0xa492)) = box36640_8_gram28_run32 := by decide +kernel

private theorem box36640_8_gram28_run : box36640_8_gram27_left.bind (run row36640Orientation.signs 33 0xa492a982a482829090838092984290418290809240519041502182a982a6219492544092a9429061904142a6a465a4529651905140515021a2652165615460525061) = box36640_8_gram28_run32 :=
  run_from_eq row36640Orientation.signs 8 25 0xa492a982a482829090838092984290418290809240519041502182a982a6219492544092a9429061904142a6a465a4529651905140515021a2652165615460525061 box36640_8_gram28_run0_eq (run_from_eq row36640Orientation.signs 8 17 0xa492a982a482829090838092984290418290809240519041502182a982a6219492544092a9429061904142a6a465a4529651 box36640_8_gram28_run8_eq (run_from_eq row36640Orientation.signs 8 9 0xa492a982a482829090838092984290418290809240519041502182a982a621949254 box36640_8_gram28_run16_eq (run_from_eq row36640Orientation.signs 8 1 0xa492a982a482829090838092984290418290 box36640_8_gram28_run24_eq (box36640_8_gram28_run32_eq))))

def box36640_8_gram28 : Tree 11 := .close 33 0xa492a982a482829090838092984290418290809240519041502182a982a6219492544092a9429061904142a6a465a4529651905140515021a2652165615460525061
private theorem box36640_8_gram28_checked : box36640_8_gram28.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram27_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram28_run (by decide +kernel)

private def box36640_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram27_right.bind (run row36640Orientation.signs 8 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a9828290938787a3a3928092a952a4529061905182a6a975a2658694965460525061))).map Grid.toRows)
private def box36640_8_gram29_run0 : Option (Grid 11) := box36640_8_gram29_run0Rows.map Grid.ofRows
private theorem box36640_8_gram29_run0_eq : (box36640_8_gram27_right.bind (run row36640Orientation.signs 8 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a9828290938787a3a3928092a952a4529061905182a6a975a2658694965460525061)) = box36640_8_gram29_run0 := by decide +kernel

private def box36640_8_gram29_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram29_run0.bind (run row36640Orientation.signs 8 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a9828290938787a3a3928092a952a4529061))).map Grid.toRows)
private def box36640_8_gram29_run8 : Option (Grid 11) := box36640_8_gram29_run8Rows.map Grid.ofRows
private theorem box36640_8_gram29_run8_eq : (box36640_8_gram29_run0.bind (run row36640Orientation.signs 8 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a9828290938787a3a3928092a952a4529061)) = box36640_8_gram29_run8 := by decide +kernel

private def box36640_8_gram29_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram29_run8.bind (run row36640Orientation.signs 8 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a982))).map Grid.toRows)
private def box36640_8_gram29_run16 : Option (Grid 11) := box36640_8_gram29_run16Rows.map Grid.ofRows
private theorem box36640_8_gram29_run16_eq : (box36640_8_gram29_run8.bind (run row36640Orientation.signs 8 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a982)) = box36640_8_gram29_run16 := by decide +kernel

private def box36640_8_gram29_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram29_run16.bind (run row36640Orientation.signs 7 0x54a885a6a48686a586a4a4828542))).map Grid.toRows)
private def box36640_8_gram29_run24 : Option (Grid 11) := box36640_8_gram29_run24Rows.map Grid.ofRows
private theorem box36640_8_gram29_run24_eq : (box36640_8_gram29_run16.bind (run row36640Orientation.signs 7 0x54a885a6a48686a586a4a4828542)) = box36640_8_gram29_run24 := by decide +kernel

private theorem box36640_8_gram29_run : box36640_8_gram27_right.bind (run row36640Orientation.signs 31 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a9828290938787a3a3928092a952a4529061905182a6a975a2658694965460525061) = box36640_8_gram29_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a9828290938787a3a3928092a952a4529061905182a6a975a2658694965460525061 box36640_8_gram29_run0_eq (run_from_eq row36640Orientation.signs 8 15 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a9828290938787a3a3928092a952a4529061 box36640_8_gram29_run8_eq (run_from_eq row36640Orientation.signs 8 7 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a982 box36640_8_gram29_run16_eq (box36640_8_gram29_run24_eq)))

def box36640_8_gram29 : Tree 11 := .close 31 0x54a885a6a48686a586a4a48285428290a49885a682a6908386928092a9828290938787a3a3928092a952a4529061905182a6a975a2658694965460525061
private theorem box36640_8_gram29_checked : box36640_8_gram29.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram27_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram29_run (by decide +kernel)

def box36640_8_gram27 : Tree 11 := .split 9 0x549132109654825491545491312021949154 5 6 (124933294513042) box36640_8_gram28 box36640_8_gram29
private theorem box36640_8_gram27_checked : box36640_8_gram27.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram26_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram27_run box36640_8_gram27_left_eq box36640_8_gram27_right_eq box36640_8_gram28_checked box36640_8_gram29_checked

private def box36640_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram26_right.bind (run row36640Orientation.signs 2 0x21949154))).map Grid.toRows)
private def box36640_8_gram30_run0 : Option (Grid 11) := box36640_8_gram30_run0Rows.map Grid.ofRows
private theorem box36640_8_gram30_run0_eq : (box36640_8_gram26_right.bind (run row36640Orientation.signs 2 0x21949154)) = box36640_8_gram30_run0 := by decide +kernel

private theorem box36640_8_gram30_run : box36640_8_gram26_right.bind (run row36640Orientation.signs 2 0x21949154) = box36640_8_gram30_run0 :=
  box36640_8_gram30_run0_eq

private def box36640_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram30_run0 0 0 4 5 (76164477838864) false).map Grid.toRows)
private def box36640_8_gram30_left : Option (Grid 11) := box36640_8_gram30_leftRows.map Grid.ofRows
private theorem box36640_8_gram30_left_eq : splitChild? row36640Orientation.signs box36640_8_gram30_run0 0 0 4 5 (76164477838864) false = box36640_8_gram30_left := by decide +kernel

private def box36640_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram30_run0 0 0 4 5 (76164477838864) true).map Grid.toRows)
private def box36640_8_gram30_right : Option (Grid 11) := box36640_8_gram30_rightRows.map Grid.ofRows
private theorem box36640_8_gram30_right_eq : splitChild? row36640Orientation.signs box36640_8_gram30_run0 0 0 4 5 (76164477838864) true = box36640_8_gram30_right := by decide +kernel

private def box36640_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram30_left.bind (run row36640Orientation.signs 7 0x3120321031203210825491542154))).map Grid.toRows)
private def box36640_8_gram31_run0 : Option (Grid 11) := box36640_8_gram31_run0Rows.map Grid.ofRows
private theorem box36640_8_gram31_run0_eq : (box36640_8_gram30_left.bind (run row36640Orientation.signs 7 0x3120321031203210825491542154)) = box36640_8_gram31_run0 := by decide +kernel

private theorem box36640_8_gram31_run : box36640_8_gram30_left.bind (run row36640Orientation.signs 7 0x3120321031203210825491542154) = box36640_8_gram31_run0 :=
  box36640_8_gram31_run0_eq

private def box36640_8_gram31_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram31_run0 0 0 5 6 (124933294513042) false).map Grid.toRows)
private def box36640_8_gram31_left : Option (Grid 11) := box36640_8_gram31_leftRows.map Grid.ofRows
private theorem box36640_8_gram31_left_eq : splitChild? row36640Orientation.signs box36640_8_gram31_run0 0 0 5 6 (124933294513042) false = box36640_8_gram31_left := by decide +kernel

private def box36640_8_gram31_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram31_run0 0 0 5 6 (124933294513042) true).map Grid.toRows)
private def box36640_8_gram31_right : Option (Grid 11) := box36640_8_gram31_rightRows.map Grid.ofRows
private theorem box36640_8_gram31_right_eq : splitChild? row36640Orientation.signs box36640_8_gram31_run0 0 0 5 6 (124933294513042) true = box36640_8_gram31_right := by decide +kernel

private def box36640_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram31_left.bind (run row36640Orientation.signs 8 0xa392a975756132107194a952a052502131207465a26521656154))).map Grid.toRows)
private def box36640_8_gram32_run0 : Option (Grid 11) := box36640_8_gram32_run0Rows.map Grid.ofRows
private theorem box36640_8_gram32_run0_eq : (box36640_8_gram31_left.bind (run row36640Orientation.signs 8 0xa392a975756132107194a952a052502131207465a26521656154)) = box36640_8_gram32_run0 := by decide +kernel

private def box36640_8_gram32_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram32_run0.bind (run row36640Orientation.signs 5 0xa392a975756132107194))).map Grid.toRows)
private def box36640_8_gram32_run8 : Option (Grid 11) := box36640_8_gram32_run8Rows.map Grid.ofRows
private theorem box36640_8_gram32_run8_eq : (box36640_8_gram32_run0.bind (run row36640Orientation.signs 5 0xa392a975756132107194)) = box36640_8_gram32_run8 := by decide +kernel

private theorem box36640_8_gram32_run : box36640_8_gram31_left.bind (run row36640Orientation.signs 13 0xa392a975756132107194a952a052502131207465a26521656154) = box36640_8_gram32_run8 :=
  run_from_eq row36640Orientation.signs 8 5 0xa392a975756132107194a952a052502131207465a26521656154 box36640_8_gram32_run0_eq (box36640_8_gram32_run8_eq)

private def box36640_8_gram32_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram32_run8 0 0 4 5 (63972273670319) false).map Grid.toRows)
private def box36640_8_gram32_left : Option (Grid 11) := box36640_8_gram32_leftRows.map Grid.ofRows
private theorem box36640_8_gram32_left_eq : splitChild? row36640Orientation.signs box36640_8_gram32_run8 0 0 4 5 (63972273670319) false = box36640_8_gram32_left := by decide +kernel

private def box36640_8_gram32_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram32_run8 0 0 4 5 (63972273670319) true).map Grid.toRows)
private def box36640_8_gram32_right : Option (Grid 11) := box36640_8_gram32_rightRows.map Grid.ofRows
private theorem box36640_8_gram32_right_eq : splitChild? row36640Orientation.signs box36640_8_gram32_run8 0 0 4 5 (63972273670319) true = box36640_8_gram32_right := by decide +kernel

private def box36640_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram32_left.bind (run row36640Orientation.signs 8 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761506196519041321043a882a642a6a465a16521657194865491546154a4524051))).map Grid.toRows)
private def box36640_8_gram33_run0 : Option (Grid 11) := box36640_8_gram33_run0Rows.map Grid.ofRows
private theorem box36640_8_gram33_run0_eq : (box36640_8_gram32_left.bind (run row36640Orientation.signs 8 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761506196519041321043a882a642a6a465a16521657194865491546154a4524051)) = box36640_8_gram33_run0 := by decide +kernel

private def box36640_8_gram33_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram33_run0.bind (run row36640Orientation.signs 8 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761506196519041321043a882a642a6a465))).map Grid.toRows)
private def box36640_8_gram33_run8 : Option (Grid 11) := box36640_8_gram33_run8Rows.map Grid.ofRows
private theorem box36640_8_gram33_run8_eq : (box36640_8_gram33_run0.bind (run row36640Orientation.signs 8 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761506196519041321043a882a642a6a465)) = box36640_8_gram33_run8 := by decide +kernel

private def box36640_8_gram33_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram33_run8.bind (run row36640Orientation.signs 8 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761))).map Grid.toRows)
private def box36640_8_gram33_run16 : Option (Grid 11) := box36640_8_gram33_run16Rows.map Grid.ofRows
private theorem box36640_8_gram33_run16_eq : (box36640_8_gram33_run8.bind (run row36640Orientation.signs 8 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761)) = box36640_8_gram33_run16 := by decide +kernel

private def box36640_8_gram33_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram33_run16.bind (run row36640Orientation.signs 8 0xa02121a0a120a0838092a361a02131606397a387))).map Grid.toRows)
private def box36640_8_gram33_run24 : Option (Grid 11) := box36640_8_gram33_run24Rows.map Grid.ofRows
private theorem box36640_8_gram33_run24_eq : (box36640_8_gram33_run16.bind (run row36640Orientation.signs 8 0xa02121a0a120a0838092a361a02131606397a387)) = box36640_8_gram33_run24 := by decide +kernel

private def box36640_8_gram33_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram33_run24.bind (run row36640Orientation.signs 2 0xa02121a0))).map Grid.toRows)
private def box36640_8_gram33_run32 : Option (Grid 11) := box36640_8_gram33_run32Rows.map Grid.ofRows
private theorem box36640_8_gram33_run32_eq : (box36640_8_gram33_run24.bind (run row36640Orientation.signs 2 0xa02121a0)) = box36640_8_gram33_run32 := by decide +kernel

private theorem box36640_8_gram33_run : box36640_8_gram32_left.bind (run row36640Orientation.signs 34 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761506196519041321043a882a642a6a465a16521657194865491546154a4524051) = box36640_8_gram33_run32 :=
  run_from_eq row36640Orientation.signs 8 26 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761506196519041321043a882a642a6a465a16521657194865491546154a4524051 box36640_8_gram33_run0_eq (run_from_eq row36640Orientation.signs 8 18 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761506196519041321043a882a642a6a465 box36640_8_gram33_run8_eq (run_from_eq row36640Orientation.signs 8 10 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761 box36640_8_gram33_run16_eq (run_from_eq row36640Orientation.signs 8 2 0xa02121a0a120a0838092a361a02131606397a387 box36640_8_gram33_run24_eq (box36640_8_gram33_run32_eq))))

def box36640_8_gram33 : Tree 11 := .close 34 0xa02121a0a120a0838092a361a02131606397a387a165619496542154879360529342a761506196519041321043a882a642a6a465a16521657194865491546154a4524051
private theorem box36640_8_gram33_checked : box36640_8_gram33.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram32_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram33_run (by decide +kernel)

private def box36640_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram32_right.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a3605293425342506196515341321043a882a642a6a46574658654915461542154a452))).map Grid.toRows)
private def box36640_8_gram34_run0 : Option (Grid 11) := box36640_8_gram34_run0Rows.map Grid.ofRows
private theorem box36640_8_gram34_run0_eq : (box36640_8_gram32_right.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a3605293425342506196515341321043a882a642a6a46574658654915461542154a452)) = box36640_8_gram34_run0 := by decide +kernel

private def box36640_8_gram34_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram34_run0.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a3605293425342506196515341321043a882a6))).map Grid.toRows)
private def box36640_8_gram34_run8 : Option (Grid 11) := box36640_8_gram34_run8Rows.map Grid.ofRows
private theorem box36640_8_gram34_run8_eq : (box36640_8_gram34_run0.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a3605293425342506196515341321043a882a6)) = box36640_8_gram34_run8 := by decide +kernel

private def box36640_8_gram34_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram34_run8.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a36052))).map Grid.toRows)
private def box36640_8_gram34_run16 : Option (Grid 11) := box36640_8_gram34_run16Rows.map Grid.ofRows
private theorem box36640_8_gram34_run16_eq : (box36640_8_gram34_run8.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a36052)) = box36640_8_gram34_run16 := by decide +kernel

private def box36640_8_gram34_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram34_run16.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a165))).map Grid.toRows)
private def box36640_8_gram34_run24 : Option (Grid 11) := box36640_8_gram34_run24Rows.map Grid.ofRows
private theorem box36640_8_gram34_run24_eq : (box36640_8_gram34_run16.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a165)) = box36640_8_gram34_run24 := by decide +kernel

private def box36640_8_gram34_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram34_run24.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371))).map Grid.toRows)
private def box36640_8_gram34_run32 : Option (Grid 11) := box36640_8_gram34_run32Rows.map Grid.ofRows
private theorem box36640_8_gram34_run32_eq : (box36640_8_gram34_run24.bind (run row36640Orientation.signs 8 0x432121303120321043a832989387319687938273a3716371)) = box36640_8_gram34_run32 := by decide +kernel

private def box36640_8_gram34_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram34_run32.bind (run row36640Orientation.signs 4 0x4321213031203210))).map Grid.toRows)
private def box36640_8_gram34_run40 : Option (Grid 11) := box36640_8_gram34_run40Rows.map Grid.ofRows
private theorem box36640_8_gram34_run40_eq : (box36640_8_gram34_run32.bind (run row36640Orientation.signs 4 0x4321213031203210)) = box36640_8_gram34_run40 := by decide +kernel

private theorem box36640_8_gram34_run : box36640_8_gram32_right.bind (run row36640Orientation.signs 44 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a3605293425342506196515341321043a882a642a6a46574658654915461542154a452) = box36640_8_gram34_run40 :=
  run_from_eq row36640Orientation.signs 8 36 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a3605293425342506196515341321043a882a642a6a46574658654915461542154a452 box36640_8_gram34_run0_eq (run_from_eq row36640Orientation.signs 8 28 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a3605293425342506196515341321043a882a6 box36640_8_gram34_run8_eq (run_from_eq row36640Orientation.signs 8 20 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a36052 box36640_8_gram34_run16_eq (run_from_eq row36640Orientation.signs 8 12 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a165 box36640_8_gram34_run24_eq (run_from_eq row36640Orientation.signs 8 4 0x432121303120321043a832989387319687938273a3716371 box36640_8_gram34_run32_eq (box36640_8_gram34_run40_eq)))))

def box36640_8_gram34 : Tree 11 := .close 44 0x432121303120321043a832989387319687938273a3716371a761936131603210639793873196a16521657294719461949654635487a3605293425342506196515341321043a882a642a6a46574658654915461542154a452
private theorem box36640_8_gram34_checked : box36640_8_gram34.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram32_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram34_run (by decide +kernel)

def box36640_8_gram32 : Tree 11 := .split 13 0xa392a975756132107194a952a052502131207465a26521656154 4 5 (63972273670319) box36640_8_gram33 box36640_8_gram34
private theorem box36640_8_gram32_checked : box36640_8_gram32.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram31_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram32_run box36640_8_gram32_left_eq box36640_8_gram32_right_eq box36640_8_gram33_checked box36640_8_gram34_checked

private def box36640_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram31_right.bind (run row36640Orientation.signs 8 0xa783a382a37182903120321032963196906363713160635490838092536263a19387719487649083a39280929382a9529061905182a6a9757465a26571659654865460525061))).map Grid.toRows)
private def box36640_8_gram35_run0 : Option (Grid 11) := box36640_8_gram35_run0Rows.map Grid.ofRows
private theorem box36640_8_gram35_run0_eq : (box36640_8_gram31_right.bind (run row36640Orientation.signs 8 0xa783a382a37182903120321032963196906363713160635490838092536263a19387719487649083a39280929382a9529061905182a6a9757465a26571659654865460525061)) = box36640_8_gram35_run0 := by decide +kernel

private def box36640_8_gram35_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram35_run0.bind (run row36640Orientation.signs 8 0xa783a382a37182903120321032963196906363713160635490838092536263a19387719487649083a39280929382a9529061905182a6))).map Grid.toRows)
private def box36640_8_gram35_run8 : Option (Grid 11) := box36640_8_gram35_run8Rows.map Grid.ofRows
private theorem box36640_8_gram35_run8_eq : (box36640_8_gram35_run0.bind (run row36640Orientation.signs 8 0xa783a382a37182903120321032963196906363713160635490838092536263a19387719487649083a39280929382a9529061905182a6)) = box36640_8_gram35_run8 := by decide +kernel

private def box36640_8_gram35_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram35_run8.bind (run row36640Orientation.signs 8 0xa783a382a37182903120321032963196906363713160635490838092536263a1938771948764))).map Grid.toRows)
private def box36640_8_gram35_run16 : Option (Grid 11) := box36640_8_gram35_run16Rows.map Grid.ofRows
private theorem box36640_8_gram35_run16_eq : (box36640_8_gram35_run8.bind (run row36640Orientation.signs 8 0xa783a382a37182903120321032963196906363713160635490838092536263a1938771948764)) = box36640_8_gram35_run16 := by decide +kernel

private def box36640_8_gram35_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram35_run16.bind (run row36640Orientation.signs 8 0xa783a382a37182903120321032963196906363713160))).map Grid.toRows)
private def box36640_8_gram35_run24 : Option (Grid 11) := box36640_8_gram35_run24Rows.map Grid.ofRows
private theorem box36640_8_gram35_run24_eq : (box36640_8_gram35_run16.bind (run row36640Orientation.signs 8 0xa783a382a37182903120321032963196906363713160)) = box36640_8_gram35_run24 := by decide +kernel

private def box36640_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram35_run24.bind (run row36640Orientation.signs 3 0xa783a382a371))).map Grid.toRows)
private def box36640_8_gram35_run32 : Option (Grid 11) := box36640_8_gram35_run32Rows.map Grid.ofRows
private theorem box36640_8_gram35_run32_eq : (box36640_8_gram35_run24.bind (run row36640Orientation.signs 3 0xa783a382a371)) = box36640_8_gram35_run32 := by decide +kernel

private theorem box36640_8_gram35_run : box36640_8_gram31_right.bind (run row36640Orientation.signs 35 0xa783a382a37182903120321032963196906363713160635490838092536263a19387719487649083a39280929382a9529061905182a6a9757465a26571659654865460525061) = box36640_8_gram35_run32 :=
  run_from_eq row36640Orientation.signs 8 27 0xa783a382a37182903120321032963196906363713160635490838092536263a19387719487649083a39280929382a9529061905182a6a9757465a26571659654865460525061 box36640_8_gram35_run0_eq (run_from_eq row36640Orientation.signs 8 19 0xa783a382a37182903120321032963196906363713160635490838092536263a19387719487649083a39280929382a9529061905182a6 box36640_8_gram35_run8_eq (run_from_eq row36640Orientation.signs 8 11 0xa783a382a37182903120321032963196906363713160635490838092536263a1938771948764 box36640_8_gram35_run16_eq (run_from_eq row36640Orientation.signs 8 3 0xa783a382a37182903120321032963196906363713160 box36640_8_gram35_run24_eq (box36640_8_gram35_run32_eq))))

def box36640_8_gram35 : Tree 11 := .close 35 0xa783a382a37182903120321032963196906363713160635490838092536263a19387719487649083a39280929382a9529061905182a6a9757465a26571659654865460525061
private theorem box36640_8_gram35_checked : box36640_8_gram35.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram31_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram35_run (by decide +kernel)

def box36640_8_gram31 : Tree 11 := .split 7 0x3120321031203210825491542154 5 6 (124933294513042) box36640_8_gram32 box36640_8_gram35
private theorem box36640_8_gram31_checked : box36640_8_gram31.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram30_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram31_run box36640_8_gram31_left_eq box36640_8_gram31_right_eq box36640_8_gram32_checked box36640_8_gram35_checked

private def box36640_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram30_right.bind (run row36640Orientation.signs 8 0x3210a9753120321081a62194865482549154))).map Grid.toRows)
private def box36640_8_gram36_run0 : Option (Grid 11) := box36640_8_gram36_run0Rows.map Grid.ofRows
private theorem box36640_8_gram36_run0_eq : (box36640_8_gram30_right.bind (run row36640Orientation.signs 8 0x3210a9753120321081a62194865482549154)) = box36640_8_gram36_run0 := by decide +kernel

private def box36640_8_gram36_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram36_run0.bind (run row36640Orientation.signs 1 0x3210))).map Grid.toRows)
private def box36640_8_gram36_run8 : Option (Grid 11) := box36640_8_gram36_run8Rows.map Grid.ofRows
private theorem box36640_8_gram36_run8_eq : (box36640_8_gram36_run0.bind (run row36640Orientation.signs 1 0x3210)) = box36640_8_gram36_run8 := by decide +kernel

private theorem box36640_8_gram36_run : box36640_8_gram30_right.bind (run row36640Orientation.signs 9 0x3210a9753120321081a62194865482549154) = box36640_8_gram36_run8 :=
  run_from_eq row36640Orientation.signs 8 1 0x3210a9753120321081a62194865482549154 box36640_8_gram36_run0_eq (box36640_8_gram36_run8_eq)

private def box36640_8_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram36_run8 0 0 5 6 (124933294513042) false).map Grid.toRows)
private def box36640_8_gram36_left : Option (Grid 11) := box36640_8_gram36_leftRows.map Grid.ofRows
private theorem box36640_8_gram36_left_eq : splitChild? row36640Orientation.signs box36640_8_gram36_run8 0 0 5 6 (124933294513042) false = box36640_8_gram36_left := by decide +kernel

private def box36640_8_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram36_run8 0 0 5 6 (124933294513042) true).map Grid.toRows)
private def box36640_8_gram36_right : Option (Grid 11) := box36640_8_gram36_rightRows.map Grid.ofRows
private theorem box36640_8_gram36_right_eq : splitChild? row36640Orientation.signs box36640_8_gram36_run8 0 0 5 6 (124933294513042) true = box36640_8_gram36_right := by decide +kernel

private def box36640_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram36_left.bind (run row36640Orientation.signs 4 0x7465a265a0525061))).map Grid.toRows)
private def box36640_8_gram37_run0 : Option (Grid 11) := box36640_8_gram37_run0Rows.map Grid.ofRows
private theorem box36640_8_gram37_run0_eq : (box36640_8_gram36_left.bind (run row36640Orientation.signs 4 0x7465a265a0525061)) = box36640_8_gram37_run0 := by decide +kernel

private theorem box36640_8_gram37_run : box36640_8_gram36_left.bind (run row36640Orientation.signs 4 0x7465a265a0525061) = box36640_8_gram37_run0 :=
  box36640_8_gram37_run0_eq

private def box36640_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram37_run0 0 0 4 5 (88356682007408) false).map Grid.toRows)
private def box36640_8_gram37_left : Option (Grid 11) := box36640_8_gram37_leftRows.map Grid.ofRows
private theorem box36640_8_gram37_left_eq : splitChild? row36640Orientation.signs box36640_8_gram37_run0 0 0 4 5 (88356682007408) false = box36640_8_gram37_left := by decide +kernel

private def box36640_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram37_run0 0 0 4 5 (88356682007408) true).map Grid.toRows)
private def box36640_8_gram37_right : Option (Grid 11) := box36640_8_gram37_rightRows.map Grid.ofRows
private theorem box36640_8_gram37_right_eq : splitChild? row36640Orientation.signs box36640_8_gram37_run0 0 0 4 5 (88356682007408) true = box36640_8_gram37_right := by decide +kernel

private def box36640_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram37_left.bind (run row36640Orientation.signs 8 0x63916371312032988290908380929073938270a13210a083a3928092938280418154a9619051405150213120938785a682a6719421948764965482549154))).map Grid.toRows)
private def box36640_8_gram38_run0 : Option (Grid 11) := box36640_8_gram38_run0Rows.map Grid.ofRows
private theorem box36640_8_gram38_run0_eq : (box36640_8_gram37_left.bind (run row36640Orientation.signs 8 0x63916371312032988290908380929073938270a13210a083a3928092938280418154a9619051405150213120938785a682a6719421948764965482549154)) = box36640_8_gram38_run0 := by decide +kernel

private def box36640_8_gram38_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram38_run0.bind (run row36640Orientation.signs 8 0x63916371312032988290908380929073938270a13210a083a3928092938280418154a96190514051502131209387))).map Grid.toRows)
private def box36640_8_gram38_run8 : Option (Grid 11) := box36640_8_gram38_run8Rows.map Grid.ofRows
private theorem box36640_8_gram38_run8_eq : (box36640_8_gram38_run0.bind (run row36640Orientation.signs 8 0x63916371312032988290908380929073938270a13210a083a3928092938280418154a96190514051502131209387)) = box36640_8_gram38_run8 := by decide +kernel

private def box36640_8_gram38_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram38_run8.bind (run row36640Orientation.signs 8 0x63916371312032988290908380929073938270a13210a083a39280929382))).map Grid.toRows)
private def box36640_8_gram38_run16 : Option (Grid 11) := box36640_8_gram38_run16Rows.map Grid.ofRows
private theorem box36640_8_gram38_run16_eq : (box36640_8_gram38_run8.bind (run row36640Orientation.signs 8 0x63916371312032988290908380929073938270a13210a083a39280929382)) = box36640_8_gram38_run16 := by decide +kernel

private def box36640_8_gram38_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram38_run16.bind (run row36640Orientation.signs 7 0x6391637131203298829090838092))).map Grid.toRows)
private def box36640_8_gram38_run24 : Option (Grid 11) := box36640_8_gram38_run24Rows.map Grid.ofRows
private theorem box36640_8_gram38_run24_eq : (box36640_8_gram38_run16.bind (run row36640Orientation.signs 7 0x6391637131203298829090838092)) = box36640_8_gram38_run24 := by decide +kernel

private theorem box36640_8_gram38_run : box36640_8_gram37_left.bind (run row36640Orientation.signs 31 0x63916371312032988290908380929073938270a13210a083a3928092938280418154a9619051405150213120938785a682a6719421948764965482549154) = box36640_8_gram38_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0x63916371312032988290908380929073938270a13210a083a3928092938280418154a9619051405150213120938785a682a6719421948764965482549154 box36640_8_gram38_run0_eq (run_from_eq row36640Orientation.signs 8 15 0x63916371312032988290908380929073938270a13210a083a3928092938280418154a96190514051502131209387 box36640_8_gram38_run8_eq (run_from_eq row36640Orientation.signs 8 7 0x63916371312032988290908380929073938270a13210a083a39280929382 box36640_8_gram38_run16_eq (box36640_8_gram38_run24_eq)))

def box36640_8_gram38 : Tree 11 := .close 31 0x63916371312032988290908380929073938270a13210a083a3928092938280418154a9619051405150213120938785a682a6719421948764965482549154
private theorem box36640_8_gram38_checked : box36640_8_gram38.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram38_run (by decide +kernel)

private def box36640_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram37_right.bind (run row36640Orientation.signs 8 0x6391637131203298938782a67194876496548254))).map Grid.toRows)
private def box36640_8_gram39_run0 : Option (Grid 11) := box36640_8_gram39_run0Rows.map Grid.ofRows
private theorem box36640_8_gram39_run0_eq : (box36640_8_gram37_right.bind (run row36640Orientation.signs 8 0x6391637131203298938782a67194876496548254)) = box36640_8_gram39_run0 := by decide +kernel

private def box36640_8_gram39_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram39_run0.bind (run row36640Orientation.signs 2 0x63916371))).map Grid.toRows)
private def box36640_8_gram39_run8 : Option (Grid 11) := box36640_8_gram39_run8Rows.map Grid.ofRows
private theorem box36640_8_gram39_run8_eq : (box36640_8_gram39_run0.bind (run row36640Orientation.signs 2 0x63916371)) = box36640_8_gram39_run8 := by decide +kernel

private theorem box36640_8_gram39_run : box36640_8_gram37_right.bind (run row36640Orientation.signs 10 0x6391637131203298938782a67194876496548254) = box36640_8_gram39_run8 :=
  run_from_eq row36640Orientation.signs 8 2 0x6391637131203298938782a67194876496548254 box36640_8_gram39_run0_eq (box36640_8_gram39_run8_eq)

def box36640_8_gram39 : Tree 11 := .close 10 0x6391637131203298938782a67194876496548254
private theorem box36640_8_gram39_checked : box36640_8_gram39.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram39_run (by decide +kernel)

def box36640_8_gram37 : Tree 11 := .split 4 0x7465a265a0525061 4 5 (88356682007408) box36640_8_gram38 box36640_8_gram39
private theorem box36640_8_gram37_checked : box36640_8_gram37.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram36_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram37_run box36640_8_gram37_left_eq box36640_8_gram37_right_eq box36640_8_gram38_checked box36640_8_gram39_checked

private def box36640_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram36_right.bind (run row36640Orientation.signs 8 0x2130329882a7938732963196876463549382536263a882a67465a26596548654a392a9619651))).map Grid.toRows)
private def box36640_8_gram40_run0 : Option (Grid 11) := box36640_8_gram40_run0Rows.map Grid.ofRows
private theorem box36640_8_gram40_run0_eq : (box36640_8_gram36_right.bind (run row36640Orientation.signs 8 0x2130329882a7938732963196876463549382536263a882a67465a26596548654a392a9619651)) = box36640_8_gram40_run0 := by decide +kernel

private def box36640_8_gram40_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram40_run0.bind (run row36640Orientation.signs 8 0x2130329882a7938732963196876463549382536263a8))).map Grid.toRows)
private def box36640_8_gram40_run8 : Option (Grid 11) := box36640_8_gram40_run8Rows.map Grid.ofRows
private theorem box36640_8_gram40_run8_eq : (box36640_8_gram40_run0.bind (run row36640Orientation.signs 8 0x2130329882a7938732963196876463549382536263a8)) = box36640_8_gram40_run8 := by decide +kernel

private def box36640_8_gram40_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram40_run8.bind (run row36640Orientation.signs 3 0x2130329882a7))).map Grid.toRows)
private def box36640_8_gram40_run16 : Option (Grid 11) := box36640_8_gram40_run16Rows.map Grid.ofRows
private theorem box36640_8_gram40_run16_eq : (box36640_8_gram40_run8.bind (run row36640Orientation.signs 3 0x2130329882a7)) = box36640_8_gram40_run16 := by decide +kernel

private theorem box36640_8_gram40_run : box36640_8_gram36_right.bind (run row36640Orientation.signs 19 0x2130329882a7938732963196876463549382536263a882a67465a26596548654a392a9619651) = box36640_8_gram40_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0x2130329882a7938732963196876463549382536263a882a67465a26596548654a392a9619651 box36640_8_gram40_run0_eq (run_from_eq row36640Orientation.signs 8 3 0x2130329882a7938732963196876463549382536263a8 box36640_8_gram40_run8_eq (box36640_8_gram40_run16_eq))

def box36640_8_gram40 : Tree 11 := .close 19 0x2130329882a7938732963196876463549382536263a882a67465a26596548654a392a9619651
private theorem box36640_8_gram40_checked : box36640_8_gram40.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram36_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram40_run (by decide +kernel)

def box36640_8_gram36 : Tree 11 := .split 9 0x3210a9753120321081a62194865482549154 5 6 (124933294513042) box36640_8_gram37 box36640_8_gram40
private theorem box36640_8_gram36_checked : box36640_8_gram36.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram30_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram36_run box36640_8_gram36_left_eq box36640_8_gram36_right_eq box36640_8_gram37_checked box36640_8_gram40_checked

def box36640_8_gram30 : Tree 11 := .split 2 0x21949154 4 5 (76164477838864) box36640_8_gram31 box36640_8_gram36
private theorem box36640_8_gram30_checked : box36640_8_gram30.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram26_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram30_run box36640_8_gram30_left_eq box36640_8_gram30_right_eq box36640_8_gram31_checked box36640_8_gram36_checked

def box36640_8_gram26 : Tree 11 := .split 1 0xa265 4 5 (51780069501775) box36640_8_gram27 box36640_8_gram30
private theorem box36640_8_gram26_checked : box36640_8_gram26.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram25_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram26_run box36640_8_gram26_left_eq box36640_8_gram26_right_eq box36640_8_gram27_checked box36640_8_gram30_checked

private def box36640_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram25_right.bind (run row36640Orientation.signs 8 0x60919061963160316390936031609630613091203196906363713120716590839061326080967194605290429051405132107496219491545062965260525061))).map Grid.toRows)
private def box36640_8_gram41_run0 : Option (Grid 11) := box36640_8_gram41_run0Rows.map Grid.ofRows
private theorem box36640_8_gram41_run0_eq : (box36640_8_gram25_right.bind (run row36640Orientation.signs 8 0x60919061963160316390936031609630613091203196906363713120716590839061326080967194605290429051405132107496219491545062965260525061)) = box36640_8_gram41_run0 := by decide +kernel

private def box36640_8_gram41_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram41_run0.bind (run row36640Orientation.signs 8 0x609190619631603163909360316096306130912031969063637131207165908390613260809671946052904290514051))).map Grid.toRows)
private def box36640_8_gram41_run8 : Option (Grid 11) := box36640_8_gram41_run8Rows.map Grid.ofRows
private theorem box36640_8_gram41_run8_eq : (box36640_8_gram41_run0.bind (run row36640Orientation.signs 8 0x609190619631603163909360316096306130912031969063637131207165908390613260809671946052904290514051)) = box36640_8_gram41_run8 := by decide +kernel

private def box36640_8_gram41_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram41_run8.bind (run row36640Orientation.signs 8 0x6091906196316031639093603160963061309120319690636371312071659083))).map Grid.toRows)
private def box36640_8_gram41_run16 : Option (Grid 11) := box36640_8_gram41_run16Rows.map Grid.ofRows
private theorem box36640_8_gram41_run16_eq : (box36640_8_gram41_run8.bind (run row36640Orientation.signs 8 0x6091906196316031639093603160963061309120319690636371312071659083)) = box36640_8_gram41_run16 := by decide +kernel

private def box36640_8_gram41_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram41_run16.bind (run row36640Orientation.signs 8 0x60919061963160316390936031609630))).map Grid.toRows)
private def box36640_8_gram41_run24 : Option (Grid 11) := box36640_8_gram41_run24Rows.map Grid.ofRows
private theorem box36640_8_gram41_run24_eq : (box36640_8_gram41_run16.bind (run row36640Orientation.signs 8 0x60919061963160316390936031609630)) = box36640_8_gram41_run24 := by decide +kernel

private theorem box36640_8_gram41_run : box36640_8_gram25_right.bind (run row36640Orientation.signs 32 0x60919061963160316390936031609630613091203196906363713120716590839061326080967194605290429051405132107496219491545062965260525061) = box36640_8_gram41_run24 :=
  run_from_eq row36640Orientation.signs 8 24 0x60919061963160316390936031609630613091203196906363713120716590839061326080967194605290429051405132107496219491545062965260525061 box36640_8_gram41_run0_eq (run_from_eq row36640Orientation.signs 8 16 0x609190619631603163909360316096306130912031969063637131207165908390613260809671946052904290514051 box36640_8_gram41_run8_eq (run_from_eq row36640Orientation.signs 8 8 0x6091906196316031639093603160963061309120319690636371312071659083 box36640_8_gram41_run16_eq (box36640_8_gram41_run24_eq)))

def box36640_8_gram41 : Tree 11 := .close 32 0x60919061963160316390936031609630613091203196906363713120716590839061326080967194605290429051405132107496219491545062965260525061
private theorem box36640_8_gram41_checked : box36640_8_gram41.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram25_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram41_run (by decide +kernel)

def box36640_8_gram25 : Tree 11 := .split 0 0x0 5 6 (149317702850131) box36640_8_gram26 box36640_8_gram41
private theorem box36640_8_gram25_checked : box36640_8_gram25.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram1_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram25_run box36640_8_gram25_left_eq box36640_8_gram25_right_eq box36640_8_gram26_checked box36640_8_gram41_checked

def box36640_8_gram1 : Tree 11 := .split 0 0x0 5 6 (100548886175953) box36640_8_gram2 box36640_8_gram25
private theorem box36640_8_gram1_checked : box36640_8_gram1.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram0_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram1_run box36640_8_gram1_left_eq box36640_8_gram1_right_eq box36640_8_gram2_checked box36640_8_gram25_checked

private theorem box36640_8_gram42_run : box36640_8_gram0_right.bind (run row36640Orientation.signs 0 0x0) = box36640_8_gram0_right :=
  run_from_zero row36640Orientation.signs 0 box36640_8_gram0_right

private def box36640_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram0_right 0 0 5 6 (77784012975744) false).map Grid.toRows)
private def box36640_8_gram42_left : Option (Grid 11) := box36640_8_gram42_leftRows.map Grid.ofRows
private theorem box36640_8_gram42_left_eq : splitChild? row36640Orientation.signs box36640_8_gram0_right 0 0 5 6 (77784012975744) false = box36640_8_gram42_left := by decide +kernel

private def box36640_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram0_right 0 0 5 6 (77784012975744) true).map Grid.toRows)
private def box36640_8_gram42_right : Option (Grid 11) := box36640_8_gram42_rightRows.map Grid.ofRows
private theorem box36640_8_gram42_right_eq : splitChild? row36640Orientation.signs box36640_8_gram0_right 0 0 5 6 (77784012975744) true = box36640_8_gram42_right := by decide +kernel

private def box36640_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram42_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265))).map Grid.toRows)
private def box36640_8_gram43_run0 : Option (Grid 11) := box36640_8_gram43_run0Rows.map Grid.ofRows
private theorem box36640_8_gram43_run0_eq : (box36640_8_gram42_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265)) = box36640_8_gram43_run0 := by decide +kernel

private theorem box36640_8_gram43_run : box36640_8_gram42_left.bind (run row36640Orientation.signs 4 0x3120321021a6a265) = box36640_8_gram43_run0 :=
  box36640_8_gram43_run0_eq

private def box36640_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram43_run0 0 0 4 5 (149317702850131) false).map Grid.toRows)
private def box36640_8_gram43_left : Option (Grid 11) := box36640_8_gram43_leftRows.map Grid.ofRows
private theorem box36640_8_gram43_left_eq : splitChild? row36640Orientation.signs box36640_8_gram43_run0 0 0 4 5 (149317702850131) false = box36640_8_gram43_left := by decide +kernel

private def box36640_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram43_run0 0 0 4 5 (149317702850131) true).map Grid.toRows)
private def box36640_8_gram43_right : Option (Grid 11) := box36640_8_gram43_rightRows.map Grid.ofRows
private theorem box36640_8_gram43_right_eq : splitChild? row36640Orientation.signs box36640_8_gram43_run0 0 0 4 5 (149317702850131) true = box36640_8_gram43_right := by decide +kernel

private theorem box36640_8_gram44_run : box36640_8_gram43_left.bind (run row36640Orientation.signs 0 0x0) = box36640_8_gram43_left :=
  run_from_zero row36640Orientation.signs 0 box36640_8_gram43_left

private def box36640_8_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram43_left 0 0 5 6 (40397632901670) false).map Grid.toRows)
private def box36640_8_gram44_left : Option (Grid 11) := box36640_8_gram44_leftRows.map Grid.ofRows
private theorem box36640_8_gram44_left_eq : splitChild? row36640Orientation.signs box36640_8_gram43_left 0 0 5 6 (40397632901670) false = box36640_8_gram44_left := by decide +kernel

private def box36640_8_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram43_left 0 0 5 6 (40397632901670) true).map Grid.toRows)
private def box36640_8_gram44_right : Option (Grid 11) := box36640_8_gram44_rightRows.map Grid.ofRows
private theorem box36640_8_gram44_right_eq : splitChild? row36640Orientation.signs box36640_8_gram43_left 0 0 5 6 (40397632901670) true = box36640_8_gram44_right := by decide +kernel

private def box36640_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram44_left.bind (run row36640Orientation.signs 1 0xa265))).map Grid.toRows)
private def box36640_8_gram45_run0 : Option (Grid 11) := box36640_8_gram45_run0Rows.map Grid.ofRows
private theorem box36640_8_gram45_run0_eq : (box36640_8_gram44_left.bind (run row36640Orientation.signs 1 0xa265)) = box36640_8_gram45_run0 := by decide +kernel

private theorem box36640_8_gram45_run : box36640_8_gram44_left.bind (run row36640Orientation.signs 1 0xa265) = box36640_8_gram45_run0 :=
  box36640_8_gram45_run0_eq

def box36640_8_gram45 : Tree 11 := .close 1 0xa265
private theorem box36640_8_gram45_checked : box36640_8_gram45.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram44_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram45_run (by decide +kernel)

private def box36640_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram44_right.bind (run row36640Orientation.signs 3 0x312032102165))).map Grid.toRows)
private def box36640_8_gram46_run0 : Option (Grid 11) := box36640_8_gram46_run0Rows.map Grid.ofRows
private theorem box36640_8_gram46_run0_eq : (box36640_8_gram44_right.bind (run row36640Orientation.signs 3 0x312032102165)) = box36640_8_gram46_run0 := by decide +kernel

private theorem box36640_8_gram46_run : box36640_8_gram44_right.bind (run row36640Orientation.signs 3 0x312032102165) = box36640_8_gram46_run0 :=
  box36640_8_gram46_run0_eq

private def box36640_8_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram46_run0 0 0 4 5 (124933294513042) false).map Grid.toRows)
private def box36640_8_gram46_left : Option (Grid 11) := box36640_8_gram46_leftRows.map Grid.ofRows
private theorem box36640_8_gram46_left_eq : splitChild? row36640Orientation.signs box36640_8_gram46_run0 0 0 4 5 (124933294513042) false = box36640_8_gram46_left := by decide +kernel

private def box36640_8_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram46_run0 0 0 4 5 (124933294513042) true).map Grid.toRows)
private def box36640_8_gram46_right : Option (Grid 11) := box36640_8_gram46_rightRows.map Grid.ofRows
private theorem box36640_8_gram46_right_eq : splitChild? row36640Orientation.signs box36640_8_gram46_run0 0 0 4 5 (124933294513042) true = box36640_8_gram46_right := by decide +kernel

private def box36640_8_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram46_left.bind (run row36640Orientation.signs 4 0x7194905191545042))).map Grid.toRows)
private def box36640_8_gram47_run0 : Option (Grid 11) := box36640_8_gram47_run0Rows.map Grid.ofRows
private theorem box36640_8_gram47_run0_eq : (box36640_8_gram46_left.bind (run row36640Orientation.signs 4 0x7194905191545042)) = box36640_8_gram47_run0 := by decide +kernel

private theorem box36640_8_gram47_run : box36640_8_gram46_left.bind (run row36640Orientation.signs 4 0x7194905191545042) = box36640_8_gram47_run0 :=
  box36640_8_gram47_run0_eq

private def box36640_8_gram47_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram47_run0 0 0 5 6 (59090822938707) false).map Grid.toRows)
private def box36640_8_gram47_left : Option (Grid 11) := box36640_8_gram47_leftRows.map Grid.ofRows
private theorem box36640_8_gram47_left_eq : splitChild? row36640Orientation.signs box36640_8_gram47_run0 0 0 5 6 (59090822938707) false = box36640_8_gram47_left := by decide +kernel

private def box36640_8_gram47_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram47_run0 0 0 5 6 (59090822938707) true).map Grid.toRows)
private def box36640_8_gram47_right : Option (Grid 11) := box36640_8_gram47_rightRows.map Grid.ofRows
private theorem box36640_8_gram47_right_eq : splitChild? row36640Orientation.signs box36640_8_gram47_run0 0 0 5 6 (59090822938707) true = box36640_8_gram47_right := by decide +kernel

private def box36640_8_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram47_left.bind (run row36640Orientation.signs 8 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a052605250429651a45140515021312071a9a965a2654265a16571652165619496549651))).map Grid.toRows)
private def box36640_8_gram48_run0 : Option (Grid 11) := box36640_8_gram48_run0Rows.map Grid.ofRows
private theorem box36640_8_gram48_run0_eq : (box36640_8_gram47_left.bind (run row36640Orientation.signs 8 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a052605250429651a45140515021312071a9a965a2654265a16571652165619496549651)) = box36640_8_gram48_run0 := by decide +kernel

private def box36640_8_gram48_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram48_run0.bind (run row36640Orientation.signs 8 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a052605250429651a45140515021312071a9a965))).map Grid.toRows)
private def box36640_8_gram48_run8 : Option (Grid 11) := box36640_8_gram48_run8Rows.map Grid.ofRows
private theorem box36640_8_gram48_run8_eq : (box36640_8_gram48_run0.bind (run row36640Orientation.signs 8 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a052605250429651a45140515021312071a9a965)) = box36640_8_gram48_run8 := by decide +kernel

private def box36640_8_gram48_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram48_run8.bind (run row36640Orientation.signs 8 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a0526052))).map Grid.toRows)
private def box36640_8_gram48_run16 : Option (Grid 11) := box36640_8_gram48_run16Rows.map Grid.ofRows
private theorem box36640_8_gram48_run16_eq : (box36640_8_gram48_run8.bind (run row36640Orientation.signs 8 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a0526052)) = box36640_8_gram48_run16 := by decide +kernel

private def box36640_8_gram48_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram48_run16.bind (run row36640Orientation.signs 8 0x921090739342324043a8a371a761405171a03120321090a1))).map Grid.toRows)
private def box36640_8_gram48_run24 : Option (Grid 11) := box36640_8_gram48_run24Rows.map Grid.ofRows
private theorem box36640_8_gram48_run24_eq : (box36640_8_gram48_run16.bind (run row36640Orientation.signs 8 0x921090739342324043a8a371a761405171a03120321090a1)) = box36640_8_gram48_run24 := by decide +kernel

private def box36640_8_gram48_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram48_run24.bind (run row36640Orientation.signs 4 0x9210907393423240))).map Grid.toRows)
private def box36640_8_gram48_run32 : Option (Grid 11) := box36640_8_gram48_run32Rows.map Grid.ofRows
private theorem box36640_8_gram48_run32_eq : (box36640_8_gram48_run24.bind (run row36640Orientation.signs 4 0x9210907393423240)) = box36640_8_gram48_run32 := by decide +kernel

private theorem box36640_8_gram48_run : box36640_8_gram47_left.bind (run row36640Orientation.signs 36 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a052605250429651a45140515021312071a9a965a2654265a16571652165619496549651) = box36640_8_gram48_run32 :=
  run_from_eq row36640Orientation.signs 8 28 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a052605250429651a45140515021312071a9a965a2654265a16571652165619496549651 box36640_8_gram48_run0_eq (run_from_eq row36640Orientation.signs 8 20 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a052605250429651a45140515021312071a9a965 box36640_8_gram48_run8_eq (run_from_eq row36640Orientation.signs 8 12 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a0526052 box36640_8_gram48_run16_eq (run_from_eq row36640Orientation.signs 8 4 0x921090739342324043a8a371a761405171a03120321090a1 box36640_8_gram48_run24_eq (box36640_8_gram48_run32_eq))))

def box36640_8_gram48 : Tree 11 := .close 36 0x921090739342324043a8a371a761405171a03120321090a170a17196a465a1656194a062a052605250429651a45140515021312071a9a965a2654265a16571652165619496549651
private theorem box36640_8_gram48_checked : box36640_8_gram48.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram47_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram48_run (by decide +kernel)

private def box36640_8_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram47_right.bind (run row36640Orientation.signs 8 0xa37131203210938787a3a3713120321071947465a2654265716521659651))).map Grid.toRows)
private def box36640_8_gram49_run0 : Option (Grid 11) := box36640_8_gram49_run0Rows.map Grid.ofRows
private theorem box36640_8_gram49_run0_eq : (box36640_8_gram47_right.bind (run row36640Orientation.signs 8 0xa37131203210938787a3a3713120321071947465a2654265716521659651)) = box36640_8_gram49_run0 := by decide +kernel

private def box36640_8_gram49_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram49_run0.bind (run row36640Orientation.signs 7 0xa37131203210938787a3a3713120))).map Grid.toRows)
private def box36640_8_gram49_run8 : Option (Grid 11) := box36640_8_gram49_run8Rows.map Grid.ofRows
private theorem box36640_8_gram49_run8_eq : (box36640_8_gram49_run0.bind (run row36640Orientation.signs 7 0xa37131203210938787a3a3713120)) = box36640_8_gram49_run8 := by decide +kernel

private theorem box36640_8_gram49_run : box36640_8_gram47_right.bind (run row36640Orientation.signs 15 0xa37131203210938787a3a3713120321071947465a2654265716521659651) = box36640_8_gram49_run8 :=
  run_from_eq row36640Orientation.signs 8 7 0xa37131203210938787a3a3713120321071947465a2654265716521659651 box36640_8_gram49_run0_eq (box36640_8_gram49_run8_eq)

private def box36640_8_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram49_run8 0 0 4 5 (112741090344497) false).map Grid.toRows)
private def box36640_8_gram49_left : Option (Grid 11) := box36640_8_gram49_leftRows.map Grid.ofRows
private theorem box36640_8_gram49_left_eq : splitChild? row36640Orientation.signs box36640_8_gram49_run8 0 0 4 5 (112741090344497) false = box36640_8_gram49_left := by decide +kernel

private def box36640_8_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram49_run8 0 0 4 5 (112741090344497) true).map Grid.toRows)
private def box36640_8_gram49_right : Option (Grid 11) := box36640_8_gram49_rightRows.map Grid.ofRows
private theorem box36640_8_gram49_right_eq : splitChild? row36640Orientation.signs box36640_8_gram49_run8 0 0 4 5 (112741090344497) true = box36640_8_gram49_right := by decide +kernel

private def box36640_8_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram49_left.bind (run row36640Orientation.signs 8 0xa961a93193213120321031a9a398329882a6a965a16521656194986496548654925482549154))).map Grid.toRows)
private def box36640_8_gram50_run0 : Option (Grid 11) := box36640_8_gram50_run0Rows.map Grid.ofRows
private theorem box36640_8_gram50_run0_eq : (box36640_8_gram49_left.bind (run row36640Orientation.signs 8 0xa961a93193213120321031a9a398329882a6a965a16521656194986496548654925482549154)) = box36640_8_gram50_run0 := by decide +kernel

private def box36640_8_gram50_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram50_run0.bind (run row36640Orientation.signs 8 0xa961a93193213120321031a9a398329882a6a965a165))).map Grid.toRows)
private def box36640_8_gram50_run8 : Option (Grid 11) := box36640_8_gram50_run8Rows.map Grid.ofRows
private theorem box36640_8_gram50_run8_eq : (box36640_8_gram50_run0.bind (run row36640Orientation.signs 8 0xa961a93193213120321031a9a398329882a6a965a165)) = box36640_8_gram50_run8 := by decide +kernel

private def box36640_8_gram50_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram50_run8.bind (run row36640Orientation.signs 3 0xa961a9319321))).map Grid.toRows)
private def box36640_8_gram50_run16 : Option (Grid 11) := box36640_8_gram50_run16Rows.map Grid.ofRows
private theorem box36640_8_gram50_run16_eq : (box36640_8_gram50_run8.bind (run row36640Orientation.signs 3 0xa961a9319321)) = box36640_8_gram50_run16 := by decide +kernel

private theorem box36640_8_gram50_run : box36640_8_gram49_left.bind (run row36640Orientation.signs 19 0xa961a93193213120321031a9a398329882a6a965a16521656194986496548654925482549154) = box36640_8_gram50_run16 :=
  run_from_eq row36640Orientation.signs 8 11 0xa961a93193213120321031a9a398329882a6a965a16521656194986496548654925482549154 box36640_8_gram50_run0_eq (run_from_eq row36640Orientation.signs 8 3 0xa961a93193213120321031a9a398329882a6a965a165 box36640_8_gram50_run8_eq (box36640_8_gram50_run16_eq))

def box36640_8_gram50 : Tree 11 := .close 19 0xa961a93193213120321031a9a398329882a6a965a16521656194986496548654925482549154
private theorem box36640_8_gram50_checked : box36640_8_gram50.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram49_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram50_run (by decide +kernel)

private def box36640_8_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram49_right.bind (run row36640Orientation.signs 8 0x63916371713031203298639782a69864965486549254))).map Grid.toRows)
private def box36640_8_gram51_run0 : Option (Grid 11) := box36640_8_gram51_run0Rows.map Grid.ofRows
private theorem box36640_8_gram51_run0_eq : (box36640_8_gram49_right.bind (run row36640Orientation.signs 8 0x63916371713031203298639782a69864965486549254)) = box36640_8_gram51_run0 := by decide +kernel

private def box36640_8_gram51_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram51_run0.bind (run row36640Orientation.signs 3 0x639163717130))).map Grid.toRows)
private def box36640_8_gram51_run8 : Option (Grid 11) := box36640_8_gram51_run8Rows.map Grid.ofRows
private theorem box36640_8_gram51_run8_eq : (box36640_8_gram51_run0.bind (run row36640Orientation.signs 3 0x639163717130)) = box36640_8_gram51_run8 := by decide +kernel

private theorem box36640_8_gram51_run : box36640_8_gram49_right.bind (run row36640Orientation.signs 11 0x63916371713031203298639782a69864965486549254) = box36640_8_gram51_run8 :=
  run_from_eq row36640Orientation.signs 8 3 0x63916371713031203298639782a69864965486549254 box36640_8_gram51_run0_eq (box36640_8_gram51_run8_eq)

def box36640_8_gram51 : Tree 11 := .close 11 0x63916371713031203298639782a69864965486549254
private theorem box36640_8_gram51_checked : box36640_8_gram51.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram49_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram51_run (by decide +kernel)

def box36640_8_gram49 : Tree 11 := .split 15 0xa37131203210938787a3a3713120321071947465a2654265716521659651 4 5 (112741090344497) box36640_8_gram50 box36640_8_gram51
private theorem box36640_8_gram49_checked : box36640_8_gram49.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram49_run box36640_8_gram49_left_eq box36640_8_gram49_right_eq box36640_8_gram50_checked box36640_8_gram51_checked

def box36640_8_gram47 : Tree 11 := .split 4 0x7194905191545042 5 6 (59090822938707) box36640_8_gram48 box36640_8_gram49
private theorem box36640_8_gram47_checked : box36640_8_gram47.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram46_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram47_run box36640_8_gram47_left_eq box36640_8_gram47_right_eq box36640_8_gram48_checked box36640_8_gram49_checked

private def box36640_8_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram46_right.bind (run row36640Orientation.signs 8 0x9842a9519051405182a681a6a97574658654825491545042))).map Grid.toRows)
private def box36640_8_gram52_run0 : Option (Grid 11) := box36640_8_gram52_run0Rows.map Grid.ofRows
private theorem box36640_8_gram52_run0_eq : (box36640_8_gram46_right.bind (run row36640Orientation.signs 8 0x9842a9519051405182a681a6a97574658654825491545042)) = box36640_8_gram52_run0 := by decide +kernel

private def box36640_8_gram52_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram52_run0.bind (run row36640Orientation.signs 4 0x9842a95190514051))).map Grid.toRows)
private def box36640_8_gram52_run8 : Option (Grid 11) := box36640_8_gram52_run8Rows.map Grid.ofRows
private theorem box36640_8_gram52_run8_eq : (box36640_8_gram52_run0.bind (run row36640Orientation.signs 4 0x9842a95190514051)) = box36640_8_gram52_run8 := by decide +kernel

private theorem box36640_8_gram52_run : box36640_8_gram46_right.bind (run row36640Orientation.signs 12 0x9842a9519051405182a681a6a97574658654825491545042) = box36640_8_gram52_run8 :=
  run_from_eq row36640Orientation.signs 8 4 0x9842a9519051405182a681a6a97574658654825491545042 box36640_8_gram52_run0_eq (box36640_8_gram52_run8_eq)

private def box36640_8_gram52_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram52_run8 0 0 5 6 (59090822938707) false).map Grid.toRows)
private def box36640_8_gram52_left : Option (Grid 11) := box36640_8_gram52_leftRows.map Grid.ofRows
private theorem box36640_8_gram52_left_eq : splitChild? row36640Orientation.signs box36640_8_gram52_run8 0 0 5 6 (59090822938707) false = box36640_8_gram52_left := by decide +kernel

private def box36640_8_gram52_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram52_run8 0 0 5 6 (59090822938707) true).map Grid.toRows)
private def box36640_8_gram52_right : Option (Grid 11) := box36640_8_gram52_rightRows.map Grid.ofRows
private theorem box36640_8_gram52_right_eq : splitChild? row36640Orientation.signs box36640_8_gram52_run8 0 0 5 6 (59090822938707) true = box36640_8_gram52_right := by decide +kernel

private def box36640_8_gram53_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram52_left.bind (run row36640Orientation.signs 8 0x2190912092109073938232404365534143655341436553414365534131203210436570a15341312043103210719490547183a052502131203210a2652165))).map Grid.toRows)
private def box36640_8_gram53_run0 : Option (Grid 11) := box36640_8_gram53_run0Rows.map Grid.ofRows
private theorem box36640_8_gram53_run0_eq : (box36640_8_gram52_left.bind (run row36640Orientation.signs 8 0x2190912092109073938232404365534143655341436553414365534131203210436570a15341312043103210719490547183a052502131203210a2652165)) = box36640_8_gram53_run0 := by decide +kernel

private def box36640_8_gram53_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram53_run0.bind (run row36640Orientation.signs 8 0x2190912092109073938232404365534143655341436553414365534131203210436570a153413120431032107194))).map Grid.toRows)
private def box36640_8_gram53_run8 : Option (Grid 11) := box36640_8_gram53_run8Rows.map Grid.ofRows
private theorem box36640_8_gram53_run8_eq : (box36640_8_gram53_run0.bind (run row36640Orientation.signs 8 0x2190912092109073938232404365534143655341436553414365534131203210436570a153413120431032107194)) = box36640_8_gram53_run8 := by decide +kernel

private def box36640_8_gram53_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram53_run8.bind (run row36640Orientation.signs 8 0x219091209210907393823240436553414365534143655341436553413120))).map Grid.toRows)
private def box36640_8_gram53_run16 : Option (Grid 11) := box36640_8_gram53_run16Rows.map Grid.ofRows
private theorem box36640_8_gram53_run16_eq : (box36640_8_gram53_run8.bind (run row36640Orientation.signs 8 0x219091209210907393823240436553414365534143655341436553413120)) = box36640_8_gram53_run16 := by decide +kernel

private def box36640_8_gram53_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram53_run16.bind (run row36640Orientation.signs 7 0x2190912092109073938232404365))).map Grid.toRows)
private def box36640_8_gram53_run24 : Option (Grid 11) := box36640_8_gram53_run24Rows.map Grid.ofRows
private theorem box36640_8_gram53_run24_eq : (box36640_8_gram53_run16.bind (run row36640Orientation.signs 7 0x2190912092109073938232404365)) = box36640_8_gram53_run24 := by decide +kernel

private theorem box36640_8_gram53_run : box36640_8_gram52_left.bind (run row36640Orientation.signs 31 0x2190912092109073938232404365534143655341436553414365534131203210436570a15341312043103210719490547183a052502131203210a2652165) = box36640_8_gram53_run24 :=
  run_from_eq row36640Orientation.signs 8 23 0x2190912092109073938232404365534143655341436553414365534131203210436570a15341312043103210719490547183a052502131203210a2652165 box36640_8_gram53_run0_eq (run_from_eq row36640Orientation.signs 8 15 0x2190912092109073938232404365534143655341436553414365534131203210436570a153413120431032107194 box36640_8_gram53_run8_eq (run_from_eq row36640Orientation.signs 8 7 0x219091209210907393823240436553414365534143655341436553413120 box36640_8_gram53_run16_eq (box36640_8_gram53_run24_eq)))

def box36640_8_gram53 : Tree 11 := .close 31 0x2190912092109073938232404365534143655341436553414365534131203210436570a15341312043103210719490547183a052502131203210a2652165
private theorem box36640_8_gram53_checked : box36640_8_gram53.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram52_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram53_run (by decide +kernel)

private def box36640_8_gram54_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram52_right.bind (run row36640Orientation.signs 8 0x63a1a39163919361312032103298938782a6a265216563848764965486549651))).map Grid.toRows)
private def box36640_8_gram54_run0 : Option (Grid 11) := box36640_8_gram54_run0Rows.map Grid.ofRows
private theorem box36640_8_gram54_run0_eq : (box36640_8_gram52_right.bind (run row36640Orientation.signs 8 0x63a1a39163919361312032103298938782a6a265216563848764965486549651)) = box36640_8_gram54_run0 := by decide +kernel

private def box36640_8_gram54_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram54_run0.bind (run row36640Orientation.signs 8 0x63a1a391639193613120321032989387))).map Grid.toRows)
private def box36640_8_gram54_run8 : Option (Grid 11) := box36640_8_gram54_run8Rows.map Grid.ofRows
private theorem box36640_8_gram54_run8_eq : (box36640_8_gram54_run0.bind (run row36640Orientation.signs 8 0x63a1a391639193613120321032989387)) = box36640_8_gram54_run8 := by decide +kernel

private theorem box36640_8_gram54_run : box36640_8_gram52_right.bind (run row36640Orientation.signs 16 0x63a1a39163919361312032103298938782a6a265216563848764965486549651) = box36640_8_gram54_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0x63a1a39163919361312032103298938782a6a265216563848764965486549651 box36640_8_gram54_run0_eq (box36640_8_gram54_run8_eq)

def box36640_8_gram54 : Tree 11 := .close 16 0x63a1a39163919361312032103298938782a6a265216563848764965486549651
private theorem box36640_8_gram54_checked : box36640_8_gram54.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram52_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram54_run (by decide +kernel)

def box36640_8_gram52 : Tree 11 := .split 12 0x9842a9519051405182a681a6a97574658654825491545042 5 6 (59090822938707) box36640_8_gram53 box36640_8_gram54
private theorem box36640_8_gram52_checked : box36640_8_gram52.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram46_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram52_run box36640_8_gram52_left_eq box36640_8_gram52_right_eq box36640_8_gram53_checked box36640_8_gram54_checked

def box36640_8_gram46 : Tree 11 := .split 3 0x312032102165 4 5 (124933294513042) box36640_8_gram47 box36640_8_gram52
private theorem box36640_8_gram46_checked : box36640_8_gram46.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram44_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram46_run box36640_8_gram46_left_eq box36640_8_gram46_right_eq box36640_8_gram47_checked box36640_8_gram52_checked

def box36640_8_gram44 : Tree 11 := .split 0 0x0 5 6 (40397632901670) box36640_8_gram45 box36640_8_gram46
private theorem box36640_8_gram44_checked : box36640_8_gram44.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram43_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram44_run box36640_8_gram44_left_eq box36640_8_gram44_right_eq box36640_8_gram45_checked box36640_8_gram46_checked

private def box36640_8_gram55_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram43_right.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051504182a686a482545042a45140515041))).map Grid.toRows)
private def box36640_8_gram55_run0 : Option (Grid 11) := box36640_8_gram55_run0Rows.map Grid.ofRows
private theorem box36640_8_gram55_run0_eq : (box36640_8_gram43_right.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051504182a686a482545042a45140515041)) = box36640_8_gram55_run0 := by decide +kernel

private def box36640_8_gram55_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram55_run0.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051))).map Grid.toRows)
private def box36640_8_gram55_run8 : Option (Grid 11) := box36640_8_gram55_run8Rows.map Grid.ofRows
private theorem box36640_8_gram55_run8_eq : (box36640_8_gram55_run0.bind (run row36640Orientation.signs 8 0x41304320312032989285984285424051)) = box36640_8_gram55_run8 := by decide +kernel

private theorem box36640_8_gram55_run : box36640_8_gram43_right.bind (run row36640Orientation.signs 16 0x41304320312032989285984285424051504182a686a482545042a45140515041) = box36640_8_gram55_run8 :=
  run_from_eq row36640Orientation.signs 8 8 0x41304320312032989285984285424051504182a686a482545042a45140515041 box36640_8_gram55_run0_eq (box36640_8_gram55_run8_eq)

def box36640_8_gram55 : Tree 11 := .close 16 0x41304320312032989285984285424051504182a686a482545042a45140515041
private theorem box36640_8_gram55_checked : box36640_8_gram55.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram55_run (by decide +kernel)

def box36640_8_gram43 : Tree 11 := .split 4 0x3120321021a6a265 4 5 (149317702850131) box36640_8_gram44 box36640_8_gram55
private theorem box36640_8_gram43_checked : box36640_8_gram43.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram43_run box36640_8_gram43_left_eq box36640_8_gram43_right_eq box36640_8_gram44_checked box36640_8_gram55_checked

private theorem box36640_8_gram56_run : box36640_8_gram42_right.bind (run row36640Orientation.signs 0 0x0) = box36640_8_gram42_right :=
  run_from_zero row36640Orientation.signs 0 box36640_8_gram42_right

private def box36640_8_gram56_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram42_right 0 0 5 6 (115170393049817) false).map Grid.toRows)
private def box36640_8_gram56_left : Option (Grid 11) := box36640_8_gram56_leftRows.map Grid.ofRows
private theorem box36640_8_gram56_left_eq : splitChild? row36640Orientation.signs box36640_8_gram42_right 0 0 5 6 (115170393049817) false = box36640_8_gram56_left := by decide +kernel

private def box36640_8_gram56_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram42_right 0 0 5 6 (115170393049817) true).map Grid.toRows)
private def box36640_8_gram56_right : Option (Grid 11) := box36640_8_gram56_rightRows.map Grid.ofRows
private theorem box36640_8_gram56_right_eq : splitChild? row36640Orientation.signs box36640_8_gram42_right 0 0 5 6 (115170393049817) true = box36640_8_gram56_right := by decide +kernel

private def box36640_8_gram57_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram56_left.bind (run row36640Orientation.signs 5 0x3210216521a67465a265))).map Grid.toRows)
private def box36640_8_gram57_run0 : Option (Grid 11) := box36640_8_gram57_run0Rows.map Grid.ofRows
private theorem box36640_8_gram57_run0_eq : (box36640_8_gram56_left.bind (run row36640Orientation.signs 5 0x3210216521a67465a265)) = box36640_8_gram57_run0 := by decide +kernel

private theorem box36640_8_gram57_run : box36640_8_gram56_left.bind (run row36640Orientation.signs 5 0x3210216521a67465a265) = box36640_8_gram57_run0 :=
  box36640_8_gram57_run0_eq

private def box36640_8_gram57_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram57_run0 0 0 4 5 (135676081173989) false).map Grid.toRows)
private def box36640_8_gram57_left : Option (Grid 11) := box36640_8_gram57_leftRows.map Grid.ofRows
private theorem box36640_8_gram57_left_eq : splitChild? row36640Orientation.signs box36640_8_gram57_run0 0 0 4 5 (135676081173989) false = box36640_8_gram57_left := by decide +kernel

private def box36640_8_gram57_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row36640Orientation.signs box36640_8_gram57_run0 0 0 4 5 (135676081173989) true).map Grid.toRows)
private def box36640_8_gram57_right : Option (Grid 11) := box36640_8_gram57_rightRows.map Grid.ofRows
private theorem box36640_8_gram57_right_eq : splitChild? row36640Orientation.signs box36640_8_gram57_run0 0 0 4 5 (135676081173989) true = box36640_8_gram57_right := by decide +kernel

private def box36640_8_gram58_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram57_left.bind (run row36640Orientation.signs 8 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361718363a1a37131203298938782a681a6a9757594719487649654865482549154))).map Grid.toRows)
private def box36640_8_gram58_run0 : Option (Grid 11) := box36640_8_gram58_run0Rows.map Grid.ofRows
private theorem box36640_8_gram58_run0_eq : (box36640_8_gram57_left.bind (run row36640Orientation.signs 8 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361718363a1a37131203298938782a681a6a9757594719487649654865482549154)) = box36640_8_gram58_run0 := by decide +kernel

private def box36640_8_gram58_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram58_run0.bind (run row36640Orientation.signs 8 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361718363a1a37131203298938782a681a6))).map Grid.toRows)
private def box36640_8_gram58_run8 : Option (Grid 11) := box36640_8_gram58_run8Rows.map Grid.ofRows
private theorem box36640_8_gram58_run8_eq : (box36640_8_gram58_run0.bind (run row36640Orientation.signs 8 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361718363a1a37131203298938782a681a6)) = box36640_8_gram58_run8 := by decide +kernel

private def box36640_8_gram58_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram58_run8.bind (run row36640Orientation.signs 8 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361))).map Grid.toRows)
private def box36640_8_gram58_run16 : Option (Grid 11) := box36640_8_gram58_run16Rows.map Grid.ofRows
private theorem box36640_8_gram58_run16_eq : (box36640_8_gram58_run8.bind (run row36640Orientation.signs 8 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361)) = box36640_8_gram58_run16 := by decide +kernel

private def box36640_8_gram58_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram58_run16.bind (run row36640Orientation.signs 8 0x2165659461949684965486548573546391634392536298326391963121303120))).map Grid.toRows)
private def box36640_8_gram58_run24 : Option (Grid 11) := box36640_8_gram58_run24Rows.map Grid.ofRows
private theorem box36640_8_gram58_run24_eq : (box36640_8_gram58_run16.bind (run row36640Orientation.signs 8 0x2165659461949684965486548573546391634392536298326391963121303120)) = box36640_8_gram58_run24 := by decide +kernel

private def box36640_8_gram58_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram58_run24.bind (run row36640Orientation.signs 8 0x21656594619496849654865485735463))).map Grid.toRows)
private def box36640_8_gram58_run32 : Option (Grid 11) := box36640_8_gram58_run32Rows.map Grid.ofRows
private theorem box36640_8_gram58_run32_eq : (box36640_8_gram58_run24.bind (run row36640Orientation.signs 8 0x21656594619496849654865485735463)) = box36640_8_gram58_run32 := by decide +kernel

private theorem box36640_8_gram58_run : box36640_8_gram57_left.bind (run row36640Orientation.signs 40 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361718363a1a37131203298938782a681a6a9757594719487649654865482549154) = box36640_8_gram58_run32 :=
  run_from_eq row36640Orientation.signs 8 32 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361718363a1a37131203298938782a681a6a9757594719487649654865482549154 box36640_8_gram58_run0_eq (run_from_eq row36640Orientation.signs 8 24 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361718363a1a37131203298938782a681a6 box36640_8_gram58_run8_eq (run_from_eq row36640Orientation.signs 8 16 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361 box36640_8_gram58_run16_eq (run_from_eq row36640Orientation.signs 8 8 0x2165659461949684965486548573546391634392536298326391963121303120 box36640_8_gram58_run24_eq (box36640_8_gram58_run32_eq))))

def box36640_8_gram58 : Tree 11 := .close 40 0x21656594619496849654865485735463916343925362983263919631213031203210329893873196879396a163719361718363a1a37131203298938782a681a6a9757594719487649654865482549154
private theorem box36640_8_gram58_checked : box36640_8_gram58.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram57_left = true :=
  Tree.checkToFrom_close_eq box36640_8_gram58_run (by decide +kernel)

private def box36640_8_gram59_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram57_right.bind (run row36640Orientation.signs 3 0x847674658654))).map Grid.toRows)
private def box36640_8_gram59_run0 : Option (Grid 11) := box36640_8_gram59_run0Rows.map Grid.ofRows
private theorem box36640_8_gram59_run0_eq : (box36640_8_gram57_right.bind (run row36640Orientation.signs 3 0x847674658654)) = box36640_8_gram59_run0 := by decide +kernel

private theorem box36640_8_gram59_run : box36640_8_gram57_right.bind (run row36640Orientation.signs 3 0x847674658654) = box36640_8_gram59_run0 :=
  box36640_8_gram59_run0_eq

def box36640_8_gram59 : Tree 11 := .close 3 0x847674658654
private theorem box36640_8_gram59_checked : box36640_8_gram59.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram57_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram59_run (by decide +kernel)

def box36640_8_gram57 : Tree 11 := .split 5 0x3210216521a67465a265 4 5 (135676081173989) box36640_8_gram58 box36640_8_gram59
private theorem box36640_8_gram57_checked : box36640_8_gram57.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram56_left = true :=
  Tree.checkToFrom_split_eq box36640_8_gram57_run box36640_8_gram57_left_eq box36640_8_gram57_right_eq box36640_8_gram58_checked box36640_8_gram59_checked

private def box36640_8_gram60_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box36640_8_gram56_right.bind (run row36640Orientation.signs 3 0x648774658654))).map Grid.toRows)
private def box36640_8_gram60_run0 : Option (Grid 11) := box36640_8_gram60_run0Rows.map Grid.ofRows
private theorem box36640_8_gram60_run0_eq : (box36640_8_gram56_right.bind (run row36640Orientation.signs 3 0x648774658654)) = box36640_8_gram60_run0 := by decide +kernel

private theorem box36640_8_gram60_run : box36640_8_gram56_right.bind (run row36640Orientation.signs 3 0x648774658654) = box36640_8_gram60_run0 :=
  box36640_8_gram60_run0_eq

def box36640_8_gram60 : Tree 11 := .close 3 0x648774658654
private theorem box36640_8_gram60_checked : box36640_8_gram60.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram56_right = true :=
  Tree.checkToFrom_close_eq box36640_8_gram60_run (by decide +kernel)

def box36640_8_gram56 : Tree 11 := .split 0 0x0 5 6 (115170393049817) box36640_8_gram57 box36640_8_gram60
private theorem box36640_8_gram56_checked : box36640_8_gram56.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram42_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram56_run box36640_8_gram56_left_eq box36640_8_gram56_right_eq box36640_8_gram57_checked box36640_8_gram60_checked

def box36640_8_gram42 : Tree 11 := .split 0 0x0 5 6 (77784012975744) box36640_8_gram43 box36640_8_gram56
private theorem box36640_8_gram42_checked : box36640_8_gram42.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_gram0_right = true :=
  Tree.checkToFrom_split_eq box36640_8_gram42_run box36640_8_gram42_left_eq box36640_8_gram42_right_eq box36640_8_gram43_checked box36640_8_gram56_checked

def box36640_8_gram0 : Tree 11 := .split 3 0x938787939387 4 5 (100548886175953) box36640_8_gram1 box36640_8_gram42
private theorem box36640_8_gram0_checked : box36640_8_gram0.checkToFrom row36640Orientation.signs (fun _ => false) box36640_8_start = true :=
  Tree.checkToFrom_split_eq box36640_8_gram0_run box36640_8_gram0_left_eq box36640_8_gram0_right_eq box36640_8_gram1_checked box36640_8_gram42_checked

def box36640_8 : CoherenceTree 11 := .box box36640_8_gram0

theorem box36640_8_checked : box36640_8.withAngles row36640Pattern row36640Orientation.signs row36640Cuts
    (fun _ _ => false) (197656654458315, 198086519524310) = true :=
  CoherenceTree.withAngles_box_of_eq (p := row36640Pattern) (s := row36640Orientation.signs) (cuts := row36640Cuts)
    (finish := (fun _ _ => false)) (b := (197656654458315, 198086519524310)) (t := box36640_8_gram0)
    box36640_8_start_eq box36640_8_gram0_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
