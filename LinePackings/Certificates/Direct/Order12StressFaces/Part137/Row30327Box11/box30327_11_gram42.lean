module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30327Box11.Bounds

/-! # Gram checks for row 30327 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30327_11_gram42_run : box30327_11_gram22_right.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram22_right :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram22_right

private def box30327_11_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram22_right 0 0 0 8 (162539828117554) false).map Grid.toRows)
private def box30327_11_gram42_left : Option (Grid 12) := box30327_11_gram42_leftRows.map Grid.ofRows
private theorem box30327_11_gram42_left_eq : splitChild? row30327Orientation.signs box30327_11_gram22_right 0 0 0 8 (162539828117554) false = box30327_11_gram42_left := by decide +kernel

private def box30327_11_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram22_right 0 0 0 8 (162539828117554) true).map Grid.toRows)
private def box30327_11_gram42_right : Option (Grid 12) := box30327_11_gram42_rightRows.map Grid.ofRows
private theorem box30327_11_gram42_right_eq : splitChild? row30327Orientation.signs box30327_11_gram22_right 0 0 0 8 (162539828117554) true = box30327_11_gram42_right := by decide +kernel

private theorem box30327_11_gram43_run : box30327_11_gram42_left.bind (run row30327Orientation.signs 0 0x0) = box30327_11_gram42_left :=
  run_from_zero row30327Orientation.signs 0 box30327_11_gram42_left

private def box30327_11_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram42_left 0 0 0 5 (185380471069630) false).map Grid.toRows)
private def box30327_11_gram43_left : Option (Grid 12) := box30327_11_gram43_leftRows.map Grid.ofRows
private theorem box30327_11_gram43_left_eq : splitChild? row30327Orientation.signs box30327_11_gram42_left 0 0 0 5 (185380471069630) false = box30327_11_gram43_left := by decide +kernel

private def box30327_11_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram42_left 0 0 0 5 (185380471069630) true).map Grid.toRows)
private def box30327_11_gram43_right : Option (Grid 12) := box30327_11_gram43_rightRows.map Grid.ofRows
private theorem box30327_11_gram43_right_eq : splitChild? row30327Orientation.signs box30327_11_gram42_left 0 0 0 5 (185380471069630) true = box30327_11_gram43_right := by decide +kernel

private def box30327_11_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram43_left.bind (run row30327Orientation.signs 1 0x2150))).map Grid.toRows)
private def box30327_11_gram44_run0 : Option (Grid 12) := box30327_11_gram44_run0Rows.map Grid.ofRows
private theorem box30327_11_gram44_run0_eq : (box30327_11_gram43_left.bind (run row30327Orientation.signs 1 0x2150)) = box30327_11_gram44_run0 := by decide +kernel

private theorem box30327_11_gram44_run : box30327_11_gram43_left.bind (run row30327Orientation.signs 1 0x2150) = box30327_11_gram44_run0 :=
  box30327_11_gram44_run0_eq

private def box30327_11_gram44_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram44_run0 0 0 0 8 (139699185165478) false).map Grid.toRows)
private def box30327_11_gram44_left : Option (Grid 12) := box30327_11_gram44_leftRows.map Grid.ofRows
private theorem box30327_11_gram44_left_eq : splitChild? row30327Orientation.signs box30327_11_gram44_run0 0 0 0 8 (139699185165478) false = box30327_11_gram44_left := by decide +kernel

private def box30327_11_gram44_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram44_run0 0 0 0 8 (139699185165478) true).map Grid.toRows)
private def box30327_11_gram44_right : Option (Grid 12) := box30327_11_gram44_rightRows.map Grid.ofRows
private theorem box30327_11_gram44_right_eq : splitChild? row30327Orientation.signs box30327_11_gram44_run0 0 0 0 8 (139699185165478) true = box30327_11_gram44_right := by decide +kernel

private def box30327_11_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram44_left.bind (run row30327Orientation.signs 10 0x5280825082b5b285508282508210b2a881508210))).map Grid.toRows)
private def box30327_11_gram45_run0 : Option (Grid 12) := box30327_11_gram45_run0Rows.map Grid.ofRows
private theorem box30327_11_gram45_run0_eq : (box30327_11_gram44_left.bind (run row30327Orientation.signs 10 0x5280825082b5b285508282508210b2a881508210)) = box30327_11_gram45_run0 := by decide +kernel

private theorem box30327_11_gram45_run : box30327_11_gram44_left.bind (run row30327Orientation.signs 10 0x5280825082b5b285508282508210b2a881508210) = box30327_11_gram45_run0 :=
  box30327_11_gram45_run0_eq

def box30327_11_gram45 : Tree 12 := .close 10 0x5280825082b5b285508282508210b2a881508210
private theorem box30327_11_gram45_checked : box30327_11_gram45.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram44_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram45_run (by decide +kernel)

private def box30327_11_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram44_right.bind (run row30327Orientation.signs 6 0x42a664a24210a08540854051))).map Grid.toRows)
private def box30327_11_gram46_run0 : Option (Grid 12) := box30327_11_gram46_run0Rows.map Grid.ofRows
private theorem box30327_11_gram46_run0_eq : (box30327_11_gram44_right.bind (run row30327Orientation.signs 6 0x42a664a24210a08540854051)) = box30327_11_gram46_run0 := by decide +kernel

private theorem box30327_11_gram46_run : box30327_11_gram44_right.bind (run row30327Orientation.signs 6 0x42a664a24210a08540854051) = box30327_11_gram46_run0 :=
  box30327_11_gram46_run0_eq

private def box30327_11_gram46_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram46_run0 0 0 0 5 (173960149593592) false).map Grid.toRows)
private def box30327_11_gram46_left : Option (Grid 12) := box30327_11_gram46_leftRows.map Grid.ofRows
private theorem box30327_11_gram46_left_eq : splitChild? row30327Orientation.signs box30327_11_gram46_run0 0 0 0 5 (173960149593592) false = box30327_11_gram46_left := by decide +kernel

private def box30327_11_gram46_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram46_run0 0 0 0 5 (173960149593592) true).map Grid.toRows)
private def box30327_11_gram46_right : Option (Grid 12) := box30327_11_gram46_rightRows.map Grid.ofRows
private theorem box30327_11_gram46_right_eq : splitChild? row30327Orientation.signs box30327_11_gram46_run0 0 0 0 5 (173960149593592) true = box30327_11_gram46_right := by decide +kernel

private def box30327_11_gram47_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram46_left.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a640a6b485a48570b364a260a2b052a052a9424051b4a054104210a2b5b285b2a1a05140514021825054108210421040a6a185b085a08560a2a1524051815021505410))).map Grid.toRows)
private def box30327_11_gram47_run0 : Option (Grid 12) := box30327_11_gram47_run0Rows.map Grid.ofRows
private theorem box30327_11_gram47_run0_eq : (box30327_11_gram46_left.bind (run row30327Orientation.signs 32 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a640a6b485a48570b364a260a2b052a052a9424051b4a054104210a2b5b285b2a1a05140514021825054108210421040a6a185b085a08560a2a1524051815021505410)) = box30327_11_gram47_run0 := by decide +kernel

private def box30327_11_gram47_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram47_run0.bind (run row30327Orientation.signs 13 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a640a6))).map Grid.toRows)
private def box30327_11_gram47_run32 : Option (Grid 12) := box30327_11_gram47_run32Rows.map Grid.ofRows
private theorem box30327_11_gram47_run32_eq : (box30327_11_gram47_run0.bind (run row30327Orientation.signs 13 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a640a6)) = box30327_11_gram47_run32 := by decide +kernel

private theorem box30327_11_gram47_run : box30327_11_gram46_left.bind (run row30327Orientation.signs 45 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a640a6b485a48570b364a260a2b052a052a9424051b4a054104210a2b5b285b2a1a05140514021825054108210421040a6a185b085a08560a2a1524051815021505410) = box30327_11_gram47_run32 :=
  run_from_eq row30327Orientation.signs 32 13 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a640a6b485a48570b364a260a2b052a052a9424051b4a054104210a2b5b285b2a1a05140514021825054108210421040a6a185b085a08560a2a1524051815021505410 box30327_11_gram47_run0_eq (box30327_11_gram47_run32_eq)

def box30327_11_gram47 : Tree 12 := .close 45 0x64977496769464a2a6b076b0b7a074a0421074a9a4b842a640a6b485a48570b364a260a2b052a052a9424051b4a054104210a2b5b285b2a1a05140514021825054108210421040a6a185b085a08560a2a1524051815021505410
private theorem box30327_11_gram47_checked : box30327_11_gram47.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram46_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram47_run (by decide +kernel)

private def box30327_11_gram48_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram46_right.bind (run row30327Orientation.signs 21 0x5041542042a664a2405240515410a4b842a6b485a4854052b4a054104210b085a0854085405121505410))).map Grid.toRows)
private def box30327_11_gram48_run0 : Option (Grid 12) := box30327_11_gram48_run0Rows.map Grid.ofRows
private theorem box30327_11_gram48_run0_eq : (box30327_11_gram46_right.bind (run row30327Orientation.signs 21 0x5041542042a664a2405240515410a4b842a6b485a4854052b4a054104210b085a0854085405121505410)) = box30327_11_gram48_run0 := by decide +kernel

private theorem box30327_11_gram48_run : box30327_11_gram46_right.bind (run row30327Orientation.signs 21 0x5041542042a664a2405240515410a4b842a6b485a4854052b4a054104210b085a0854085405121505410) = box30327_11_gram48_run0 :=
  box30327_11_gram48_run0_eq

def box30327_11_gram48 : Tree 12 := .close 21 0x5041542042a664a2405240515410a4b842a6b485a4854052b4a054104210b085a0854085405121505410
private theorem box30327_11_gram48_checked : box30327_11_gram48.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram46_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram48_run (by decide +kernel)

def box30327_11_gram46 : Tree 12 := .split 6 0x42a664a24210a08540854051 0 5 (173960149593592) box30327_11_gram47 box30327_11_gram48
private theorem box30327_11_gram46_checked : box30327_11_gram46.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram44_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram46_run box30327_11_gram46_left_eq box30327_11_gram46_right_eq box30327_11_gram47_checked box30327_11_gram48_checked

def box30327_11_gram44 : Tree 12 := .split 1 0x2150 0 8 (139699185165478) box30327_11_gram45 box30327_11_gram46
private theorem box30327_11_gram44_checked : box30327_11_gram44.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram43_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram44_run box30327_11_gram44_left_eq box30327_11_gram44_right_eq box30327_11_gram45_checked box30327_11_gram46_checked

private def box30327_11_gram49_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram43_right.bind (run row30327Orientation.signs 32 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421021a5a254a15440a240515410421042a621a5a254a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a664a240515410421042a6a0854085405154802150))).map Grid.toRows)
private def box30327_11_gram49_run0 : Option (Grid 12) := box30327_11_gram49_run0Rows.map Grid.ofRows
private theorem box30327_11_gram49_run0_eq : (box30327_11_gram43_right.bind (run row30327Orientation.signs 32 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421021a5a254a15440a240515410421042a621a5a254a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a664a240515410421042a6a0854085405154802150)) = box30327_11_gram49_run0 := by decide +kernel

private def box30327_11_gram49_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram49_run0.bind (run row30327Orientation.signs 32 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421021a5a254a15440a240515410421042a621a5a254a15464a240a240515410421042a621a5a15464a240a240515410421042a6))).map Grid.toRows)
private def box30327_11_gram49_run32 : Option (Grid 12) := box30327_11_gram49_run32Rows.map Grid.ofRows
private theorem box30327_11_gram49_run32_eq : (box30327_11_gram49_run0.bind (run row30327Orientation.signs 32 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421021a5a254a15440a240515410421042a621a5a254a15464a240a240515410421042a621a5a15464a240a240515410421042a6)) = box30327_11_gram49_run32 := by decide +kernel

private def box30327_11_gram49_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram49_run32.bind (run row30327Orientation.signs 20 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5))).map Grid.toRows)
private def box30327_11_gram49_run64 : Option (Grid 12) := box30327_11_gram49_run64Rows.map Grid.ofRows
private theorem box30327_11_gram49_run64_eq : (box30327_11_gram49_run32.bind (run row30327Orientation.signs 20 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5)) = box30327_11_gram49_run64 := by decide +kernel

private theorem box30327_11_gram49_run : box30327_11_gram43_right.bind (run row30327Orientation.signs 84 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421021a5a254a15440a240515410421042a621a5a254a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a664a240515410421042a6a0854085405154802150) = box30327_11_gram49_run64 :=
  run_from_eq row30327Orientation.signs 32 52 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421021a5a254a15440a240515410421042a621a5a254a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a664a240515410421042a6a0854085405154802150 box30327_11_gram49_run0_eq (run_from_eq row30327Orientation.signs 32 20 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421021a5a254a15440a240515410421042a621a5a254a15464a240a240515410421042a621a5a15464a240a240515410421042a6 box30327_11_gram49_run32_eq (box30327_11_gram49_run64_eq))

private def box30327_11_gram49_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram49_run64 0 0 0 8 (139699185165478) false).map Grid.toRows)
private def box30327_11_gram49_left : Option (Grid 12) := box30327_11_gram49_leftRows.map Grid.ofRows
private theorem box30327_11_gram49_left_eq : splitChild? row30327Orientation.signs box30327_11_gram49_run64 0 0 0 8 (139699185165478) false = box30327_11_gram49_left := by decide +kernel

private def box30327_11_gram49_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30327Orientation.signs box30327_11_gram49_run64 0 0 0 8 (139699185165478) true).map Grid.toRows)
private def box30327_11_gram49_right : Option (Grid 12) := box30327_11_gram49_rightRows.map Grid.ofRows
private theorem box30327_11_gram49_right_eq : splitChild? row30327Orientation.signs box30327_11_gram49_run64 0 0 0 8 (139699185165478) true = box30327_11_gram49_right := by decide +kernel

private def box30327_11_gram50_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram49_left.bind (run row30327Orientation.signs 32 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a2405154104210b2a842a621a5a2548254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a085a254a15464a240a2405154104210))).map Grid.toRows)
private def box30327_11_gram50_run0 : Option (Grid 12) := box30327_11_gram50_run0Rows.map Grid.ofRows
private theorem box30327_11_gram50_run0_eq : (box30327_11_gram49_left.bind (run row30327Orientation.signs 32 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a2405154104210b2a842a621a5a2548254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a085a254a15464a240a2405154104210)) = box30327_11_gram50_run0 := by decide +kernel

private def box30327_11_gram50_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram50_run0.bind (run row30327Orientation.signs 32 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a24051))).map Grid.toRows)
private def box30327_11_gram50_run32 : Option (Grid 12) := box30327_11_gram50_run32Rows.map Grid.ofRows
private theorem box30327_11_gram50_run32_eq : (box30327_11_gram50_run0.bind (run row30327Orientation.signs 32 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a24051)) = box30327_11_gram50_run32 := by decide +kernel

private def box30327_11_gram50_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram50_run32.bind (run row30327Orientation.signs 17 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a2405154104210))).map Grid.toRows)
private def box30327_11_gram50_run64 : Option (Grid 12) := box30327_11_gram50_run64Rows.map Grid.ofRows
private theorem box30327_11_gram50_run64_eq : (box30327_11_gram50_run32.bind (run row30327Orientation.signs 17 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a2405154104210)) = box30327_11_gram50_run64 := by decide +kernel

private theorem box30327_11_gram50_run : box30327_11_gram49_left.bind (run row30327Orientation.signs 81 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a2405154104210b2a842a621a5a2548254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a085a254a15464a240a2405154104210) = box30327_11_gram50_run64 :=
  run_from_eq row30327Orientation.signs 32 49 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a2405154104210b2a842a621a5a2548254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a085a254a15464a240a2405154104210 box30327_11_gram50_run0_eq (run_from_eq row30327Orientation.signs 32 17 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a24051 box30327_11_gram50_run32_eq (box30327_11_gram50_run64_eq))

def box30327_11_gram50 : Tree 12 := .close 81 0x5041542042a6a4854051541040a2a052a2b5a485b2858254a05440a240515410421042a6a2b521a5a485b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a240515410421042a6a2b521a5b2858254a15464a240a2405154104210b2a842a621a5a2548254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a085a254a15464a240a2405154104210
private theorem box30327_11_gram50_checked : box30327_11_gram50.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram49_left = true :=
  Tree.checkToFrom_close_eq box30327_11_gram50_run (by decide +kernel)

private def box30327_11_gram51_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram49_right.bind (run row30327Orientation.signs 5 0x50415420408540515480))).map Grid.toRows)
private def box30327_11_gram51_run0 : Option (Grid 12) := box30327_11_gram51_run0Rows.map Grid.ofRows
private theorem box30327_11_gram51_run0_eq : (box30327_11_gram49_right.bind (run row30327Orientation.signs 5 0x50415420408540515480)) = box30327_11_gram51_run0 := by decide +kernel

private theorem box30327_11_gram51_run : box30327_11_gram49_right.bind (run row30327Orientation.signs 5 0x50415420408540515480) = box30327_11_gram51_run0 :=
  box30327_11_gram51_run0_eq

def box30327_11_gram51 : Tree 12 := .close 5 0x50415420408540515480
private theorem box30327_11_gram51_checked : box30327_11_gram51.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram49_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram51_run (by decide +kernel)

def box30327_11_gram49 : Tree 12 := .split 84 0x42a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421042a621a5a254a15464a240a240515410421021a5a254a15440a240515410421042a621a5a254a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a621a5a15464a240a240515410421042a664a240a240515410421042a664a240515410421042a6a0854085405154802150 0 8 (139699185165478) box30327_11_gram50 box30327_11_gram51
private theorem box30327_11_gram49_checked : box30327_11_gram49.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram43_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram49_run box30327_11_gram49_left_eq box30327_11_gram49_right_eq box30327_11_gram50_checked box30327_11_gram51_checked

def box30327_11_gram43 : Tree 12 := .split 0 0x0 0 5 (185380471069630) box30327_11_gram44 box30327_11_gram49
private theorem box30327_11_gram43_checked : box30327_11_gram43.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram42_left = true :=
  Tree.checkToFrom_split_eq box30327_11_gram43_run box30327_11_gram43_left_eq box30327_11_gram43_right_eq box30327_11_gram44_checked box30327_11_gram49_checked

private def box30327_11_gram52_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30327_11_gram42_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a042a074a942a6a084a25464a260a2a9424051a4b842a6b485a485a085805470b34250b4305410b085405150414380541042104085))).map Grid.toRows)
private def box30327_11_gram52_run0 : Option (Grid 12) := box30327_11_gram52_run0Rows.map Grid.ofRows
private theorem box30327_11_gram52_run0_eq : (box30327_11_gram42_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a042a074a942a6a084a25464a260a2a9424051a4b842a6b485a485a085805470b34250b4305410b085405150414380541042104085)) = box30327_11_gram52_run0 := by decide +kernel

private theorem box30327_11_gram52_run : box30327_11_gram42_right.bind (run row30327Orientation.signs 32 0x64977496769464a276a074a042a074a942a6a084a25464a260a2a9424051a4b842a6b485a485a085805470b34250b4305410b085405150414380541042104085) = box30327_11_gram52_run0 :=
  box30327_11_gram52_run0_eq

def box30327_11_gram52 : Tree 12 := .close 32 0x64977496769464a276a074a042a074a942a6a084a25464a260a2a9424051a4b842a6b485a485a085805470b34250b4305410b085405150414380541042104085
private theorem box30327_11_gram52_checked : box30327_11_gram52.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram42_right = true :=
  Tree.checkToFrom_close_eq box30327_11_gram52_run (by decide +kernel)

def box30327_11_gram42 : Tree 12 := .split 0 0x0 0 8 (162539828117554) box30327_11_gram43 box30327_11_gram52
theorem box30327_11_gram42_checked : box30327_11_gram42.checkToFrom row30327Orientation.signs (fun _ => false) box30327_11_gram22_right = true :=
  Tree.checkToFrom_split_eq box30327_11_gram42_run box30327_11_gram42_left_eq box30327_11_gram42_right_eq box30327_11_gram43_checked box30327_11_gram52_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
