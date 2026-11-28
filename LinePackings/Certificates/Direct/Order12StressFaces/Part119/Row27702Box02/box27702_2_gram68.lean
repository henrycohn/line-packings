module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box02.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box02.Bounds

/-! # Gram checks for row 27702 on coherence interval 2

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_2_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram0_right.bind (run row27702Orientation.signs 3 0x98b1ba81b041))).map Grid.toRows)
private def box27702_2_gram68_run0 : Option (Grid 12) := box27702_2_gram68_run0Rows.map Grid.ofRows
private theorem box27702_2_gram68_run0_eq : (box27702_2_gram0_right.bind (run row27702Orientation.signs 3 0x98b1ba81b041)) = box27702_2_gram68_run0 := by decide +kernel

private theorem box27702_2_gram68_run : box27702_2_gram0_right.bind (run row27702Orientation.signs 3 0x98b1ba81b041) = box27702_2_gram68_run0 :=
  box27702_2_gram68_run0_eq

private def box27702_2_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram68_run0 0 0 3 11 (-99101426744733) false).map Grid.toRows)
private def box27702_2_gram68_left : Option (Grid 12) := box27702_2_gram68_leftRows.map Grid.ofRows
private theorem box27702_2_gram68_left_eq : splitChild? row27702Orientation.signs box27702_2_gram68_run0 0 0 3 11 (-99101426744733) false = box27702_2_gram68_left := by decide +kernel

private def box27702_2_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram68_run0 0 0 3 11 (-99101426744733) true).map Grid.toRows)
private def box27702_2_gram68_right : Option (Grid 12) := box27702_2_gram68_rightRows.map Grid.ofRows
private theorem box27702_2_gram68_right_eq : splitChild? row27702Orientation.signs box27702_2_gram68_run0 0 0 3 11 (-99101426744733) true = box27702_2_gram68_right := by decide +kernel

private def box27702_2_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram68_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a291a981b031b490219021609140a4b881b4b18498b361b384939083608398b18091b031b4909140b31063b961b980b4b18498b3b4938493908398b18091b0319140b130b31080b498b3b4938493b0314031b310a9b8a1b5b1939143b04343b1))).map Grid.toRows)
private def box27702_2_gram69_run0 : Option (Grid 12) := box27702_2_gram69_run0Rows.map Grid.ofRows
private theorem box27702_2_gram69_run0_eq : (box27702_2_gram68_left.bind (run row27702Orientation.signs 32 0xb062b24042a7a291a981b031b490219021609140a4b881b4b18498b361b384939083608398b18091b031b4909140b31063b961b980b4b18498b3b4938493908398b18091b0319140b130b31080b498b3b4938493b0314031b310a9b8a1b5b1939143b04343b1)) = box27702_2_gram69_run0 := by decide +kernel

private def box27702_2_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram69_run0.bind (run row27702Orientation.signs 19 0xb062b24042a7a291a981b031b490219021609140a4b881b4b18498b361b384939083608398b1))).map Grid.toRows)
private def box27702_2_gram69_run32 : Option (Grid 12) := box27702_2_gram69_run32Rows.map Grid.ofRows
private theorem box27702_2_gram69_run32_eq : (box27702_2_gram69_run0.bind (run row27702Orientation.signs 19 0xb062b24042a7a291a981b031b490219021609140a4b881b4b18498b361b384939083608398b1)) = box27702_2_gram69_run32 := by decide +kernel

private theorem box27702_2_gram69_run : box27702_2_gram68_left.bind (run row27702Orientation.signs 51 0xb062b24042a7a291a981b031b490219021609140a4b881b4b18498b361b384939083608398b18091b031b4909140b31063b961b980b4b18498b3b4938493908398b18091b0319140b130b31080b498b3b4938493b0314031b310a9b8a1b5b1939143b04343b1) = box27702_2_gram69_run32 :=
  run_from_eq row27702Orientation.signs 32 19 0xb062b24042a7a291a981b031b490219021609140a4b881b4b18498b361b384939083608398b18091b031b4909140b31063b961b980b4b18498b3b4938493908398b18091b0319140b130b31080b498b3b4938493b0314031b310a9b8a1b5b1939143b04343b1 box27702_2_gram69_run0_eq (box27702_2_gram69_run32_eq)

def box27702_2_gram69 : Tree 12 := .close 51 0xb062b24042a7a291a981b031b490219021609140a4b881b4b18498b361b384939083608398b18091b031b4909140b31063b961b980b4b18498b3b4938493908398b18091b0319140b130b31080b498b3b4938493b0314031b310a9b8a1b5b1939143b04343b1
private theorem box27702_2_gram69_checked : box27702_2_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram68_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram69_run (by decide +kernel)

private def box27702_2_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram68_right.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_2_gram70_run0 : Option (Grid 12) := box27702_2_gram70_run0Rows.map Grid.ofRows
private theorem box27702_2_gram70_run0_eq : (box27702_2_gram68_right.bind (run row27702Orientation.signs 1 0xb386)) = box27702_2_gram70_run0 := by decide +kernel

private theorem box27702_2_gram70_run : box27702_2_gram68_right.bind (run row27702Orientation.signs 1 0xb386) = box27702_2_gram70_run0 :=
  box27702_2_gram70_run0_eq

private def box27702_2_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram70_run0 0 0 1 11 (149703583873479) false).map Grid.toRows)
private def box27702_2_gram70_left : Option (Grid 12) := box27702_2_gram70_leftRows.map Grid.ofRows
private theorem box27702_2_gram70_left_eq : splitChild? row27702Orientation.signs box27702_2_gram70_run0 0 0 1 11 (149703583873479) false = box27702_2_gram70_left := by decide +kernel

private def box27702_2_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram70_run0 0 0 1 11 (149703583873479) true).map Grid.toRows)
private def box27702_2_gram70_right : Option (Grid 12) := box27702_2_gram70_rightRows.map Grid.ofRows
private theorem box27702_2_gram70_right_eq : splitChild? row27702Orientation.signs box27702_2_gram70_run0 0 0 1 11 (149703583873479) true = box27702_2_gram70_right := by decide +kernel

private def box27702_2_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram70_left.bind (run row27702Orientation.signs 1 0xa1b5))).map Grid.toRows)
private def box27702_2_gram71_run0 : Option (Grid 12) := box27702_2_gram71_run0Rows.map Grid.ofRows
private theorem box27702_2_gram71_run0_eq : (box27702_2_gram70_left.bind (run row27702Orientation.signs 1 0xa1b5)) = box27702_2_gram71_run0 := by decide +kernel

private theorem box27702_2_gram71_run : box27702_2_gram70_left.bind (run row27702Orientation.signs 1 0xa1b5) = box27702_2_gram71_run0 :=
  box27702_2_gram71_run0_eq

private def box27702_2_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram71_run0 0 0 3 11 (-71099018605046) false).map Grid.toRows)
private def box27702_2_gram71_left : Option (Grid 12) := box27702_2_gram71_leftRows.map Grid.ofRows
private theorem box27702_2_gram71_left_eq : splitChild? row27702Orientation.signs box27702_2_gram71_run0 0 0 3 11 (-71099018605046) false = box27702_2_gram71_left := by decide +kernel

private def box27702_2_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram71_run0 0 0 3 11 (-71099018605046) true).map Grid.toRows)
private def box27702_2_gram71_right : Option (Grid 12) := box27702_2_gram71_rightRows.map Grid.ofRows
private theorem box27702_2_gram71_right_eq : splitChild? row27702Orientation.signs box27702_2_gram71_run0 0 0 3 11 (-71099018605046) true = box27702_2_gram71_right := by decide +kernel

private def box27702_2_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram71_left.bind (run row27702Orientation.signs 4 0x549063b950b1b031))).map Grid.toRows)
private def box27702_2_gram72_run0 : Option (Grid 12) := box27702_2_gram72_run0Rows.map Grid.ofRows
private theorem box27702_2_gram72_run0_eq : (box27702_2_gram71_left.bind (run row27702Orientation.signs 4 0x549063b950b1b031)) = box27702_2_gram72_run0 := by decide +kernel

private theorem box27702_2_gram72_run : box27702_2_gram71_left.bind (run row27702Orientation.signs 4 0x549063b950b1b031) = box27702_2_gram72_run0 :=
  box27702_2_gram72_run0_eq

private def box27702_2_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram72_run0 0 0 1 11 (127378574881880) false).map Grid.toRows)
private def box27702_2_gram72_left : Option (Grid 12) := box27702_2_gram72_leftRows.map Grid.ofRows
private theorem box27702_2_gram72_left_eq : splitChild? row27702Orientation.signs box27702_2_gram72_run0 0 0 1 11 (127378574881880) false = box27702_2_gram72_left := by decide +kernel

private def box27702_2_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram72_run0 0 0 1 11 (127378574881880) true).map Grid.toRows)
private def box27702_2_gram72_right : Option (Grid 12) := box27702_2_gram72_rightRows.map Grid.ofRows
private theorem box27702_2_gram72_right_eq : splitChild? row27702Orientation.signs box27702_2_gram72_run0 0 0 1 11 (127378574881880) true = box27702_2_gram72_right := by decide +kernel

private def box27702_2_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram72_left.bind (run row27702Orientation.signs 4 0x9140534154b143b1))).map Grid.toRows)
private def box27702_2_gram73_run0 : Option (Grid 12) := box27702_2_gram73_run0Rows.map Grid.ofRows
private theorem box27702_2_gram73_run0_eq : (box27702_2_gram72_left.bind (run row27702Orientation.signs 4 0x9140534154b143b1)) = box27702_2_gram73_run0 := by decide +kernel

private theorem box27702_2_gram73_run : box27702_2_gram72_left.bind (run row27702Orientation.signs 4 0x9140534154b143b1) = box27702_2_gram73_run0 :=
  box27702_2_gram73_run0_eq

private def box27702_2_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram73_run0 0 0 3 11 (-85100222674890) false).map Grid.toRows)
private def box27702_2_gram73_left : Option (Grid 12) := box27702_2_gram73_leftRows.map Grid.ofRows
private theorem box27702_2_gram73_left_eq : splitChild? row27702Orientation.signs box27702_2_gram73_run0 0 0 3 11 (-85100222674890) false = box27702_2_gram73_left := by decide +kernel

private def box27702_2_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram73_run0 0 0 3 11 (-85100222674890) true).map Grid.toRows)
private def box27702_2_gram73_right : Option (Grid 12) := box27702_2_gram73_rightRows.map Grid.ofRows
private theorem box27702_2_gram73_right_eq : splitChild? row27702Orientation.signs box27702_2_gram73_run0 0 0 3 11 (-85100222674890) true = box27702_2_gram73_right := by decide +kernel

private def box27702_2_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram73_left.bind (run row27702Orientation.signs 32 0xb49343b1b42042a7b263a291a981219091403210a4b892b69083b263ba538091216091403210ba85618484936083856380915341403121b0549086b963b9a9b8a3b898b365b364b391b361b380b3b49343b150b1b031))).map Grid.toRows)
private def box27702_2_gram74_run0 : Option (Grid 12) := box27702_2_gram74_run0Rows.map Grid.ofRows
private theorem box27702_2_gram74_run0_eq : (box27702_2_gram73_left.bind (run row27702Orientation.signs 32 0xb49343b1b42042a7b263a291a981219091403210a4b892b69083b263ba538091216091403210ba85618484936083856380915341403121b0549086b963b9a9b8a3b898b365b364b391b361b380b3b49343b150b1b031)) = box27702_2_gram74_run0 := by decide +kernel

private def box27702_2_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram74_run0.bind (run row27702Orientation.signs 11 0xb49343b1b42042a7b263a291a981219091403210a4b8))).map Grid.toRows)
private def box27702_2_gram74_run32 : Option (Grid 12) := box27702_2_gram74_run32Rows.map Grid.ofRows
private theorem box27702_2_gram74_run32_eq : (box27702_2_gram74_run0.bind (run row27702Orientation.signs 11 0xb49343b1b42042a7b263a291a981219091403210a4b8)) = box27702_2_gram74_run32 := by decide +kernel

private theorem box27702_2_gram74_run : box27702_2_gram73_left.bind (run row27702Orientation.signs 43 0xb49343b1b42042a7b263a291a981219091403210a4b892b69083b263ba538091216091403210ba85618484936083856380915341403121b0549086b963b9a9b8a3b898b365b364b391b361b380b3b49343b150b1b031) = box27702_2_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0xb49343b1b42042a7b263a291a981219091403210a4b892b69083b263ba538091216091403210ba85618484936083856380915341403121b0549086b963b9a9b8a3b898b365b364b391b361b380b3b49343b150b1b031 box27702_2_gram74_run0_eq (box27702_2_gram74_run32_eq)

def box27702_2_gram74 : Tree 12 := .close 43 0xb49343b1b42042a7b263a291a981219091403210a4b892b69083b263ba538091216091403210ba85618484936083856380915341403121b0549086b963b9a9b8a3b898b365b364b391b361b380b3b49343b150b1b031
private theorem box27702_2_gram74_checked : box27702_2_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram74_run (by decide +kernel)

private def box27702_2_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram73_right.bind (run row27702Orientation.signs 16 0x219092b6b263321021b0a4b8ba8586b365b384938563b26363b998b365b391b3))).map Grid.toRows)
private def box27702_2_gram75_run0 : Option (Grid 12) := box27702_2_gram75_run0Rows.map Grid.ofRows
private theorem box27702_2_gram75_run0_eq : (box27702_2_gram73_right.bind (run row27702Orientation.signs 16 0x219092b6b263321021b0a4b8ba8586b365b384938563b26363b998b365b391b3)) = box27702_2_gram75_run0 := by decide +kernel

private theorem box27702_2_gram75_run : box27702_2_gram73_right.bind (run row27702Orientation.signs 16 0x219092b6b263321021b0a4b8ba8586b365b384938563b26363b998b365b391b3) = box27702_2_gram75_run0 :=
  box27702_2_gram75_run0_eq

private def box27702_2_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram75_run0 0 0 1 11 (116216070386080) false).map Grid.toRows)
private def box27702_2_gram75_left : Option (Grid 12) := box27702_2_gram75_leftRows.map Grid.ofRows
private theorem box27702_2_gram75_left_eq : splitChild? row27702Orientation.signs box27702_2_gram75_run0 0 0 1 11 (116216070386080) false = box27702_2_gram75_left := by decide +kernel

private def box27702_2_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram75_run0 0 0 1 11 (116216070386080) true).map Grid.toRows)
private def box27702_2_gram75_right : Option (Grid 12) := box27702_2_gram75_rightRows.map Grid.ofRows
private theorem box27702_2_gram75_right_eq : splitChild? row27702Orientation.signs box27702_2_gram75_run0 0 0 1 11 (116216070386080) true = box27702_2_gram75_right := by decide +kernel

private def box27702_2_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram75_left.bind (run row27702Orientation.signs 32 0xa274a472a2b1ba81a481ba2142b021b0b24042a7a1b58163a472b042a2b1a481ba2121b0b24042a7ba8561b385638163a2b1a481403142b021b061b5ba8565b384938563b26384b153b143b1b0313210))).map Grid.toRows)
private def box27702_2_gram76_run0 : Option (Grid 12) := box27702_2_gram76_run0Rows.map Grid.ofRows
private theorem box27702_2_gram76_run0_eq : (box27702_2_gram75_left.bind (run row27702Orientation.signs 32 0xa274a472a2b1ba81a481ba2142b021b0b24042a7a1b58163a472b042a2b1a481ba2121b0b24042a7ba8561b385638163a2b1a481403142b021b061b5ba8565b384938563b26384b153b143b1b0313210)) = box27702_2_gram76_run0 := by decide +kernel

private def box27702_2_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram76_run0.bind (run row27702Orientation.signs 8 0xa274a472a2b1ba81a481ba2142b021b0))).map Grid.toRows)
private def box27702_2_gram76_run32 : Option (Grid 12) := box27702_2_gram76_run32Rows.map Grid.ofRows
private theorem box27702_2_gram76_run32_eq : (box27702_2_gram76_run0.bind (run row27702Orientation.signs 8 0xa274a472a2b1ba81a481ba2142b021b0)) = box27702_2_gram76_run32 := by decide +kernel

private theorem box27702_2_gram76_run : box27702_2_gram75_left.bind (run row27702Orientation.signs 40 0xa274a472a2b1ba81a481ba2142b021b0b24042a7a1b58163a472b042a2b1a481ba2121b0b24042a7ba8561b385638163a2b1a481403142b021b061b5ba8565b384938563b26384b153b143b1b0313210) = box27702_2_gram76_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xa274a472a2b1ba81a481ba2142b021b0b24042a7a1b58163a472b042a2b1a481ba2121b0b24042a7ba8561b385638163a2b1a481403142b021b061b5ba8565b384938563b26384b153b143b1b0313210 box27702_2_gram76_run0_eq (box27702_2_gram76_run32_eq)

def box27702_2_gram76 : Tree 12 := .close 40 0xa274a472a2b1ba81a481ba2142b021b0b24042a7a1b58163a472b042a2b1a481ba2121b0b24042a7ba8561b385638163a2b1a481403142b021b061b5ba8565b384938563b26384b153b143b1b0313210
private theorem box27702_2_gram76_checked : box27702_2_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram75_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram76_run (by decide +kernel)

private def box27702_2_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram75_right.bind (run row27702Orientation.signs 14 0xb42042a7a291a98121b0a9b8a4b8a1b591b3849343b1ba81b041b031))).map Grid.toRows)
private def box27702_2_gram77_run0 : Option (Grid 12) := box27702_2_gram77_run0Rows.map Grid.ofRows
private theorem box27702_2_gram77_run0_eq : (box27702_2_gram75_right.bind (run row27702Orientation.signs 14 0xb42042a7a291a98121b0a9b8a4b8a1b591b3849343b1ba81b041b031)) = box27702_2_gram77_run0 := by decide +kernel

private theorem box27702_2_gram77_run : box27702_2_gram75_right.bind (run row27702Orientation.signs 14 0xb42042a7a291a98121b0a9b8a4b8a1b591b3849343b1ba81b041b031) = box27702_2_gram77_run0 :=
  box27702_2_gram77_run0_eq

def box27702_2_gram77 : Tree 12 := .close 14 0xb42042a7a291a98121b0a9b8a4b8a1b591b3849343b1ba81b041b031
private theorem box27702_2_gram77_checked : box27702_2_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram75_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram77_run (by decide +kernel)

def box27702_2_gram75 : Tree 12 := .split 16 0x219092b6b263321021b0a4b8ba8586b365b384938563b26363b998b365b391b3 1 11 (116216070386080) box27702_2_gram76 box27702_2_gram77
private theorem box27702_2_gram75_checked : box27702_2_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram73_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram75_run box27702_2_gram75_left_eq box27702_2_gram75_right_eq box27702_2_gram76_checked box27702_2_gram77_checked

def box27702_2_gram73 : Tree 12 := .split 4 0x9140534154b143b1 3 11 (-85100222674890) box27702_2_gram74 box27702_2_gram75
private theorem box27702_2_gram73_checked : box27702_2_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram72_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram73_run box27702_2_gram73_left_eq box27702_2_gram73_right_eq box27702_2_gram74_checked box27702_2_gram75_checked

private def box27702_2_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram72_right.bind (run row27702Orientation.signs 16 0xb42042a7a291a98121b0a9b8a4b8a1b58493914384b143b1ba81b041b431b031))).map Grid.toRows)
private def box27702_2_gram78_run0 : Option (Grid 12) := box27702_2_gram78_run0Rows.map Grid.ofRows
private theorem box27702_2_gram78_run0_eq : (box27702_2_gram72_right.bind (run row27702Orientation.signs 16 0xb42042a7a291a98121b0a9b8a4b8a1b58493914384b143b1ba81b041b431b031)) = box27702_2_gram78_run0 := by decide +kernel

private theorem box27702_2_gram78_run : box27702_2_gram72_right.bind (run row27702Orientation.signs 16 0xb42042a7a291a98121b0a9b8a4b8a1b58493914384b143b1ba81b041b431b031) = box27702_2_gram78_run0 :=
  box27702_2_gram78_run0_eq

def box27702_2_gram78 : Tree 12 := .close 16 0xb42042a7a291a98121b0a9b8a4b8a1b58493914384b143b1ba81b041b431b031
private theorem box27702_2_gram78_checked : box27702_2_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram72_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram78_run (by decide +kernel)

def box27702_2_gram72 : Tree 12 := .split 4 0x549063b950b1b031 1 11 (127378574881880) box27702_2_gram73 box27702_2_gram78
private theorem box27702_2_gram72_checked : box27702_2_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram71_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram72_run box27702_2_gram72_left_eq box27702_2_gram72_right_eq box27702_2_gram73_checked box27702_2_gram78_checked

private def box27702_2_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram71_right.bind (run row27702Orientation.signs 11 0x82b6b38686b992b698b3b386b26386b943b963b898b3))).map Grid.toRows)
private def box27702_2_gram79_run0 : Option (Grid 12) := box27702_2_gram79_run0Rows.map Grid.ofRows
private theorem box27702_2_gram79_run0_eq : (box27702_2_gram71_right.bind (run row27702Orientation.signs 11 0x82b6b38686b992b698b3b386b26386b943b963b898b3)) = box27702_2_gram79_run0 := by decide +kernel

private theorem box27702_2_gram79_run : box27702_2_gram71_right.bind (run row27702Orientation.signs 11 0x82b6b38686b992b698b3b386b26386b943b963b898b3) = box27702_2_gram79_run0 :=
  box27702_2_gram79_run0_eq

private def box27702_2_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram79_run0 0 0 1 11 (127378574881880) false).map Grid.toRows)
private def box27702_2_gram79_left : Option (Grid 12) := box27702_2_gram79_leftRows.map Grid.ofRows
private theorem box27702_2_gram79_left_eq : splitChild? row27702Orientation.signs box27702_2_gram79_run0 0 0 1 11 (127378574881880) false = box27702_2_gram79_left := by decide +kernel

private def box27702_2_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram79_run0 0 0 1 11 (127378574881880) true).map Grid.toRows)
private def box27702_2_gram79_right : Option (Grid 12) := box27702_2_gram79_rightRows.map Grid.ofRows
private theorem box27702_2_gram79_right_eq : splitChild? row27702Orientation.signs box27702_2_gram79_run0 0 0 1 11 (127378574881880) true = box27702_2_gram79_right := by decide +kernel

private def box27702_2_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram79_left.bind (run row27702Orientation.signs 11 0x21b061b565b3b2635341321054b121b0549050b1b031))).map Grid.toRows)
private def box27702_2_gram80_run0 : Option (Grid 12) := box27702_2_gram80_run0Rows.map Grid.ofRows
private theorem box27702_2_gram80_run0_eq : (box27702_2_gram79_left.bind (run row27702Orientation.signs 11 0x21b061b565b3b2635341321054b121b0549050b1b031)) = box27702_2_gram80_run0 := by decide +kernel

private theorem box27702_2_gram80_run : box27702_2_gram79_left.bind (run row27702Orientation.signs 11 0x21b061b565b3b2635341321054b121b0549050b1b031) = box27702_2_gram80_run0 :=
  box27702_2_gram80_run0_eq

private def box27702_2_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram80_run0 0 0 1 11 (116216070386080) false).map Grid.toRows)
private def box27702_2_gram80_left : Option (Grid 12) := box27702_2_gram80_leftRows.map Grid.ofRows
private theorem box27702_2_gram80_left_eq : splitChild? row27702Orientation.signs box27702_2_gram80_run0 0 0 1 11 (116216070386080) false = box27702_2_gram80_left := by decide +kernel

private def box27702_2_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_2_gram80_run0 0 0 1 11 (116216070386080) true).map Grid.toRows)
private def box27702_2_gram80_right : Option (Grid 12) := box27702_2_gram80_rightRows.map Grid.ofRows
private theorem box27702_2_gram80_right_eq : splitChild? row27702Orientation.signs box27702_2_gram80_run0 0 0 1 11 (116216070386080) true = box27702_2_gram80_right := by decide +kernel

private def box27702_2_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram80_left.bind (run row27702Orientation.signs 18 0xa681a6212130321021a88163a681a2818261326121b061b881b361b3b263a2b1b0313210))).map Grid.toRows)
private def box27702_2_gram81_run0 : Option (Grid 12) := box27702_2_gram81_run0Rows.map Grid.ofRows
private theorem box27702_2_gram81_run0_eq : (box27702_2_gram80_left.bind (run row27702Orientation.signs 18 0xa681a6212130321021a88163a681a2818261326121b061b881b361b3b263a2b1b0313210)) = box27702_2_gram81_run0 := by decide +kernel

private theorem box27702_2_gram81_run : box27702_2_gram80_left.bind (run row27702Orientation.signs 18 0xa681a6212130321021a88163a681a2818261326121b061b881b361b3b263a2b1b0313210) = box27702_2_gram81_run0 :=
  box27702_2_gram81_run0_eq

def box27702_2_gram81 : Tree 12 := .close 18 0xa681a6212130321021a88163a681a2818261326121b061b881b361b3b263a2b1b0313210
private theorem box27702_2_gram81_checked : box27702_2_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram80_left = true :=
  Tree.checkToFrom_close_eq box27702_2_gram81_run (by decide +kernel)

private def box27702_2_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram80_right.bind (run row27702Orientation.signs 32 0x9241429092402130321042a792b632b442b343b2a472a481a2818261b240213042a781b532b461b38563b263a481a28182619140321061b842a781b561b565b385639053a2b1a4815341403142b021b0a1b581b5ba8565b382b391b384938563b26354b153b143b150b1ba81b0313210))).map Grid.toRows)
private def box27702_2_gram82_run0 : Option (Grid 12) := box27702_2_gram82_run0Rows.map Grid.ofRows
private theorem box27702_2_gram82_run0_eq : (box27702_2_gram80_right.bind (run row27702Orientation.signs 32 0x9241429092402130321042a792b632b442b343b2a472a481a2818261b240213042a781b532b461b38563b263a481a28182619140321061b842a781b561b565b385639053a2b1a4815341403142b021b0a1b581b5ba8565b382b391b384938563b26354b153b143b150b1ba81b0313210)) = box27702_2_gram82_run0 := by decide +kernel

private def box27702_2_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram82_run0.bind (run row27702Orientation.signs 24 0x9241429092402130321042a792b632b442b343b2a472a481a2818261b240213042a781b532b461b38563b263a481a281))).map Grid.toRows)
private def box27702_2_gram82_run32 : Option (Grid 12) := box27702_2_gram82_run32Rows.map Grid.ofRows
private theorem box27702_2_gram82_run32_eq : (box27702_2_gram82_run0.bind (run row27702Orientation.signs 24 0x9241429092402130321042a792b632b442b343b2a472a481a2818261b240213042a781b532b461b38563b263a481a281)) = box27702_2_gram82_run32 := by decide +kernel

private theorem box27702_2_gram82_run : box27702_2_gram80_right.bind (run row27702Orientation.signs 56 0x9241429092402130321042a792b632b442b343b2a472a481a2818261b240213042a781b532b461b38563b263a481a28182619140321061b842a781b561b565b385639053a2b1a4815341403142b021b0a1b581b5ba8565b382b391b384938563b26354b153b143b150b1ba81b0313210) = box27702_2_gram82_run32 :=
  run_from_eq row27702Orientation.signs 32 24 0x9241429092402130321042a792b632b442b343b2a472a481a2818261b240213042a781b532b461b38563b263a481a28182619140321061b842a781b561b565b385639053a2b1a4815341403142b021b0a1b581b5ba8565b382b391b384938563b26354b153b143b150b1ba81b0313210 box27702_2_gram82_run0_eq (box27702_2_gram82_run32_eq)

def box27702_2_gram82 : Tree 12 := .close 56 0x9241429092402130321042a792b632b442b343b2a472a481a2818261b240213042a781b532b461b38563b263a481a28182619140321061b842a781b561b565b385639053a2b1a4815341403142b021b0a1b581b5ba8565b382b391b384938563b26354b153b143b150b1ba81b0313210
private theorem box27702_2_gram82_checked : box27702_2_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram80_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram82_run (by decide +kernel)

def box27702_2_gram80 : Tree 12 := .split 11 0x21b061b565b3b2635341321054b121b0549050b1b031 1 11 (116216070386080) box27702_2_gram81 box27702_2_gram82
private theorem box27702_2_gram80_checked : box27702_2_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram79_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram80_run box27702_2_gram80_left_eq box27702_2_gram80_right_eq box27702_2_gram81_checked box27702_2_gram82_checked

private def box27702_2_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram79_right.bind (run row27702Orientation.signs 31 0x4290924042a792b69083a28142b021b0b24042a7a2918091a9818261403121b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_2_gram83_run0 : Option (Grid 12) := box27702_2_gram83_run0Rows.map Grid.ofRows
private theorem box27702_2_gram83_run0_eq : (box27702_2_gram79_right.bind (run row27702Orientation.signs 31 0x4290924042a792b69083a28142b021b0b24042a7a2918091a9818261403121b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031)) = box27702_2_gram83_run0 := by decide +kernel

private theorem box27702_2_gram83_run : box27702_2_gram79_right.bind (run row27702Orientation.signs 31 0x4290924042a792b69083a28142b021b0b24042a7a2918091a9818261403121b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031) = box27702_2_gram83_run0 :=
  box27702_2_gram83_run0_eq

def box27702_2_gram83 : Tree 12 := .close 31 0x4290924042a792b69083a28142b021b0b24042a7a2918091a9818261403121b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031
private theorem box27702_2_gram83_checked : box27702_2_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram79_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram83_run (by decide +kernel)

def box27702_2_gram79 : Tree 12 := .split 11 0x82b6b38686b992b698b3b386b26386b943b963b898b3 1 11 (127378574881880) box27702_2_gram80 box27702_2_gram83
private theorem box27702_2_gram79_checked : box27702_2_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram71_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram79_run box27702_2_gram79_left_eq box27702_2_gram79_right_eq box27702_2_gram80_checked box27702_2_gram83_checked

def box27702_2_gram71 : Tree 12 := .split 1 0xa1b5 3 11 (-71099018605046) box27702_2_gram72 box27702_2_gram79
private theorem box27702_2_gram71_checked : box27702_2_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram70_left = true :=
  Tree.checkToFrom_split_eq box27702_2_gram71_run box27702_2_gram71_left_eq box27702_2_gram71_right_eq box27702_2_gram72_checked box27702_2_gram79_checked

private def box27702_2_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_2_gram70_right.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_2_gram84_run0 : Option (Grid 12) := box27702_2_gram84_run0Rows.map Grid.ofRows
private theorem box27702_2_gram84_run0_eq : (box27702_2_gram70_right.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_2_gram84_run0 := by decide +kernel

private theorem box27702_2_gram84_run : box27702_2_gram70_right.bind (run row27702Orientation.signs 1 0x43b1) = box27702_2_gram84_run0 :=
  box27702_2_gram84_run0_eq

def box27702_2_gram84 : Tree 12 := .close 1 0x43b1
private theorem box27702_2_gram84_checked : box27702_2_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_2_gram84_run (by decide +kernel)

def box27702_2_gram70 : Tree 12 := .split 1 0xb386 1 11 (149703583873479) box27702_2_gram71 box27702_2_gram84
private theorem box27702_2_gram70_checked : box27702_2_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram70_run box27702_2_gram70_left_eq box27702_2_gram70_right_eq box27702_2_gram71_checked box27702_2_gram84_checked

def box27702_2_gram68 : Tree 12 := .split 3 0x98b1ba81b041 3 11 (-99101426744733) box27702_2_gram69 box27702_2_gram70
theorem box27702_2_gram68_checked : box27702_2_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_2_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_2_gram68_run box27702_2_gram68_left_eq box27702_2_gram68_right_eq box27702_2_gram69_checked box27702_2_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
