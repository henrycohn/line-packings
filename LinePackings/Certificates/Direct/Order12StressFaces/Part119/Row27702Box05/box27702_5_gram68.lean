module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box05.Bounds

/-! # Gram checks for row 27702 on coherence interval 5

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_5_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041))).map Grid.toRows)
private def box27702_5_gram68_run0 : Option (Grid 12) := box27702_5_gram68_run0Rows.map Grid.ofRows
private theorem box27702_5_gram68_run0_eq : (box27702_5_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041)) = box27702_5_gram68_run0 := by decide +kernel

private theorem box27702_5_gram68_run : box27702_5_gram0_right.bind (run row27702Orientation.signs 8 0xa1b5b184849398b184b143b1ba81b041) = box27702_5_gram68_run0 :=
  box27702_5_gram68_run0_eq

private def box27702_5_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram68_run0 0 0 3 11 (-99472659594816) false).map Grid.toRows)
private def box27702_5_gram68_left : Option (Grid 12) := box27702_5_gram68_leftRows.map Grid.ofRows
private theorem box27702_5_gram68_left_eq : splitChild? row27702Orientation.signs box27702_5_gram68_run0 0 0 3 11 (-99472659594816) false = box27702_5_gram68_left := by decide +kernel

private def box27702_5_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram68_run0 0 0 3 11 (-99472659594816) true).map Grid.toRows)
private def box27702_5_gram68_right : Option (Grid 12) := box27702_5_gram68_rightRows.map Grid.ofRows
private theorem box27702_5_gram68_right_eq : splitChild? row27702Orientation.signs box27702_5_gram68_run0 0 0 3 11 (-99472659594816) true = box27702_5_gram68_right := by decide +kernel

private def box27702_5_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram68_left.bind (run row27702Orientation.signs 17 0xb096609464b3904360b26491b391b261b031403121b061b961b3b1939143b04343b1))).map Grid.toRows)
private def box27702_5_gram69_run0 : Option (Grid 12) := box27702_5_gram69_run0Rows.map Grid.ofRows
private theorem box27702_5_gram69_run0_eq : (box27702_5_gram68_left.bind (run row27702Orientation.signs 17 0xb096609464b3904360b26491b391b261b031403121b061b961b3b1939143b04343b1)) = box27702_5_gram69_run0 := by decide +kernel

private theorem box27702_5_gram69_run : box27702_5_gram68_left.bind (run row27702Orientation.signs 17 0xb096609464b3904360b26491b391b261b031403121b061b961b3b1939143b04343b1) = box27702_5_gram69_run0 :=
  box27702_5_gram69_run0_eq

def box27702_5_gram69 : Tree 12 := .close 17 0xb096609464b3904360b26491b391b261b031403121b061b961b3b1939143b04343b1
private theorem box27702_5_gram69_checked : box27702_5_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram68_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram69_run (by decide +kernel)

private theorem box27702_5_gram70_run : box27702_5_gram68_right.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram68_right :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram68_right

private def box27702_5_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram68_right 0 0 1 11 (143391183852095) false).map Grid.toRows)
private def box27702_5_gram70_left : Option (Grid 12) := box27702_5_gram70_leftRows.map Grid.ofRows
private theorem box27702_5_gram70_left_eq : splitChild? row27702Orientation.signs box27702_5_gram68_right 0 0 1 11 (143391183852095) false = box27702_5_gram70_left := by decide +kernel

private def box27702_5_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram68_right 0 0 1 11 (143391183852095) true).map Grid.toRows)
private def box27702_5_gram70_right : Option (Grid 12) := box27702_5_gram70_rightRows.map Grid.ofRows
private theorem box27702_5_gram70_right_eq : splitChild? row27702Orientation.signs box27702_5_gram68_right 0 0 1 11 (143391183852095) true = box27702_5_gram70_right := by decide +kernel

private theorem box27702_5_gram71_run : box27702_5_gram70_left.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram70_left :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram70_left

private def box27702_5_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram70_left 0 0 3 11 (-72443166390066) false).map Grid.toRows)
private def box27702_5_gram71_left : Option (Grid 12) := box27702_5_gram71_leftRows.map Grid.ofRows
private theorem box27702_5_gram71_left_eq : splitChild? row27702Orientation.signs box27702_5_gram70_left 0 0 3 11 (-72443166390066) false = box27702_5_gram71_left := by decide +kernel

private def box27702_5_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram70_left 0 0 3 11 (-72443166390066) true).map Grid.toRows)
private def box27702_5_gram71_right : Option (Grid 12) := box27702_5_gram71_rightRows.map Grid.ofRows
private theorem box27702_5_gram71_right_eq : splitChild? row27702Orientation.signs box27702_5_gram70_left 0 0 3 11 (-72443166390066) true = box27702_5_gram71_right := by decide +kernel

private theorem box27702_5_gram72_run : box27702_5_gram71_left.bind (run row27702Orientation.signs 0 0x0) = box27702_5_gram71_left :=
  run_from_zero row27702Orientation.signs 0 box27702_5_gram71_left

private def box27702_5_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram71_left 0 0 1 11 (124503711959004) false).map Grid.toRows)
private def box27702_5_gram72_left : Option (Grid 12) := box27702_5_gram72_leftRows.map Grid.ofRows
private theorem box27702_5_gram72_left_eq : splitChild? row27702Orientation.signs box27702_5_gram71_left 0 0 1 11 (124503711959004) false = box27702_5_gram72_left := by decide +kernel

private def box27702_5_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram71_left 0 0 1 11 (124503711959004) true).map Grid.toRows)
private def box27702_5_gram72_right : Option (Grid 12) := box27702_5_gram72_rightRows.map Grid.ofRows
private theorem box27702_5_gram72_right_eq : splitChild? row27702Orientation.signs box27702_5_gram71_left 0 0 1 11 (124503711959004) true = box27702_5_gram72_right := by decide +kernel

private def box27702_5_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram72_left.bind (run row27702Orientation.signs 4 0x403154b143b1b031))).map Grid.toRows)
private def box27702_5_gram73_run0 : Option (Grid 12) := box27702_5_gram73_run0Rows.map Grid.ofRows
private theorem box27702_5_gram73_run0_eq : (box27702_5_gram72_left.bind (run row27702Orientation.signs 4 0x403154b143b1b031)) = box27702_5_gram73_run0 := by decide +kernel

private theorem box27702_5_gram73_run : box27702_5_gram72_left.bind (run row27702Orientation.signs 4 0x403154b143b1b031) = box27702_5_gram73_run0 :=
  box27702_5_gram73_run0_eq

private def box27702_5_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram73_run0 0 0 3 11 (-85957912992441) false).map Grid.toRows)
private def box27702_5_gram73_left : Option (Grid 12) := box27702_5_gram73_leftRows.map Grid.ofRows
private theorem box27702_5_gram73_left_eq : splitChild? row27702Orientation.signs box27702_5_gram73_run0 0 0 3 11 (-85957912992441) false = box27702_5_gram73_left := by decide +kernel

private def box27702_5_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram73_run0 0 0 3 11 (-85957912992441) true).map Grid.toRows)
private def box27702_5_gram73_right : Option (Grid 12) := box27702_5_gram73_rightRows.map Grid.ofRows
private theorem box27702_5_gram73_right_eq : splitChild? row27702Orientation.signs box27702_5_gram73_run0 0 0 3 11 (-85957912992441) true = box27702_5_gram73_right := by decide +kernel

private def box27702_5_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram73_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a29132b02190a9b892b69083b263ba538091b26153415490216091403210a4b861b3849390836083ba5380915341403121b0549086b963b9a3b8618498b364b391b380b3b493849343b150b1b031))).map Grid.toRows)
private def box27702_5_gram74_run0 : Option (Grid 12) := box27702_5_gram74_run0Rows.map Grid.ofRows
private theorem box27702_5_gram74_run0_eq : (box27702_5_gram73_left.bind (run row27702Orientation.signs 32 0xb42042a7b263a29132b02190a9b892b69083b263ba538091b26153415490216091403210a4b861b3849390836083ba5380915341403121b0549086b963b9a3b8618498b364b391b380b3b493849343b150b1b031)) = box27702_5_gram74_run0 := by decide +kernel

private def box27702_5_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram74_run0.bind (run row27702Orientation.signs 10 0xb42042a7b263a29132b02190a9b892b69083b263))).map Grid.toRows)
private def box27702_5_gram74_run32 : Option (Grid 12) := box27702_5_gram74_run32Rows.map Grid.ofRows
private theorem box27702_5_gram74_run32_eq : (box27702_5_gram74_run0.bind (run row27702Orientation.signs 10 0xb42042a7b263a29132b02190a9b892b69083b263)) = box27702_5_gram74_run32 := by decide +kernel

private theorem box27702_5_gram74_run : box27702_5_gram73_left.bind (run row27702Orientation.signs 42 0xb42042a7b263a29132b02190a9b892b69083b263ba538091b26153415490216091403210a4b861b3849390836083ba5380915341403121b0549086b963b9a3b8618498b364b391b380b3b493849343b150b1b031) = box27702_5_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 10 0xb42042a7b263a29132b02190a9b892b69083b263ba538091b26153415490216091403210a4b861b3849390836083ba5380915341403121b0549086b963b9a3b8618498b364b391b380b3b493849343b150b1b031 box27702_5_gram74_run0_eq (box27702_5_gram74_run32_eq)

def box27702_5_gram74 : Tree 12 := .close 42 0xb42042a7b263a29132b02190a9b892b69083b263ba538091b26153415490216091403210a4b861b3849390836083ba5380915341403121b0549086b963b9a3b8618498b364b391b380b3b493849343b150b1b031
private theorem box27702_5_gram74_checked : box27702_5_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram74_run (by decide +kernel)

private def box27702_5_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram73_right.bind (run row27702Orientation.signs 9 0x92b6b263321021b0b263321021b063b998b3))).map Grid.toRows)
private def box27702_5_gram75_run0 : Option (Grid 12) := box27702_5_gram75_run0Rows.map Grid.ofRows
private theorem box27702_5_gram75_run0_eq : (box27702_5_gram73_right.bind (run row27702Orientation.signs 9 0x92b6b263321021b0b263321021b063b998b3)) = box27702_5_gram75_run0 := by decide +kernel

private theorem box27702_5_gram75_run : box27702_5_gram73_right.bind (run row27702Orientation.signs 9 0x92b6b263321021b0b263321021b063b998b3) = box27702_5_gram75_run0 :=
  box27702_5_gram75_run0_eq

private def box27702_5_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram75_run0 0 0 1 11 (115059976012458) false).map Grid.toRows)
private def box27702_5_gram75_left : Option (Grid 12) := box27702_5_gram75_leftRows.map Grid.ofRows
private theorem box27702_5_gram75_left_eq : splitChild? row27702Orientation.signs box27702_5_gram75_run0 0 0 1 11 (115059976012458) false = box27702_5_gram75_left := by decide +kernel

private def box27702_5_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram75_run0 0 0 1 11 (115059976012458) true).map Grid.toRows)
private def box27702_5_gram75_right : Option (Grid 12) := box27702_5_gram75_rightRows.map Grid.ofRows
private theorem box27702_5_gram75_right_eq : splitChild? row27702Orientation.signs box27702_5_gram75_run0 0 0 1 11 (115059976012458) true = box27702_5_gram75_right := by decide +kernel

private def box27702_5_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram75_left.bind (run row27702Orientation.signs 23 0xb42042a7a472a2b1ba81a48121b042a781b3b2638163a2b13261321061b342b021b0a4b861b565b3849353b1b031))).map Grid.toRows)
private def box27702_5_gram76_run0 : Option (Grid 12) := box27702_5_gram76_run0Rows.map Grid.ofRows
private theorem box27702_5_gram76_run0_eq : (box27702_5_gram75_left.bind (run row27702Orientation.signs 23 0xb42042a7a472a2b1ba81a48121b042a781b3b2638163a2b13261321061b342b021b0a4b861b565b3849353b1b031)) = box27702_5_gram76_run0 := by decide +kernel

private theorem box27702_5_gram76_run : box27702_5_gram75_left.bind (run row27702Orientation.signs 23 0xb42042a7a472a2b1ba81a48121b042a781b3b2638163a2b13261321061b342b021b0a4b861b565b3849353b1b031) = box27702_5_gram76_run0 :=
  box27702_5_gram76_run0_eq

def box27702_5_gram76 : Tree 12 := .close 23 0xb42042a7a472a2b1ba81a48121b042a781b3b2638163a2b13261321061b342b021b0a4b861b565b3849353b1b031
private theorem box27702_5_gram76_checked : box27702_5_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram75_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram76_run (by decide +kernel)

private def box27702_5_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram75_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b09140a9b8a4b8a1b591b3b493849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_5_gram77_run0 : Option (Grid 12) := box27702_5_gram77_run0Rows.map Grid.ofRows
private theorem box27702_5_gram77_run0_eq : (box27702_5_gram75_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b09140a9b8a4b8a1b591b3b493849384b143b1ba81b041b031)) = box27702_5_gram77_run0 := by decide +kernel

private theorem box27702_5_gram77_run : box27702_5_gram75_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b09140a9b8a4b8a1b591b3b493849384b143b1ba81b041b031) = box27702_5_gram77_run0 :=
  box27702_5_gram77_run0_eq

def box27702_5_gram77 : Tree 12 := .close 17 0xb42042a7a291a98121b09140a9b8a4b8a1b591b3b493849384b143b1ba81b041b031
private theorem box27702_5_gram77_checked : box27702_5_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram75_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram77_run (by decide +kernel)

def box27702_5_gram75 : Tree 12 := .split 9 0x92b6b263321021b0b263321021b063b998b3 1 11 (115059976012458) box27702_5_gram76 box27702_5_gram77
private theorem box27702_5_gram75_checked : box27702_5_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram73_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram75_run box27702_5_gram75_left_eq box27702_5_gram75_right_eq box27702_5_gram76_checked box27702_5_gram77_checked

def box27702_5_gram73 : Tree 12 := .split 4 0x403154b143b1b031 3 11 (-85957912992441) box27702_5_gram74 box27702_5_gram75
private theorem box27702_5_gram73_checked : box27702_5_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram72_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram73_run box27702_5_gram73_left_eq box27702_5_gram73_right_eq box27702_5_gram74_checked box27702_5_gram75_checked

private def box27702_5_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram72_right.bind (run row27702Orientation.signs 18 0xb42042a7b493a291a981a48121b0a9b8a1b581b484939843914384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_5_gram78_run0 : Option (Grid 12) := box27702_5_gram78_run0Rows.map Grid.ofRows
private theorem box27702_5_gram78_run0_eq : (box27702_5_gram72_right.bind (run row27702Orientation.signs 18 0xb42042a7b493a291a981a48121b0a9b8a1b581b484939843914384b143b1ba81b041b031)) = box27702_5_gram78_run0 := by decide +kernel

private theorem box27702_5_gram78_run : box27702_5_gram72_right.bind (run row27702Orientation.signs 18 0xb42042a7b493a291a981a48121b0a9b8a1b581b484939843914384b143b1ba81b041b031) = box27702_5_gram78_run0 :=
  box27702_5_gram78_run0_eq

def box27702_5_gram78 : Tree 12 := .close 18 0xb42042a7b493a291a981a48121b0a9b8a1b581b484939843914384b143b1ba81b041b031
private theorem box27702_5_gram78_checked : box27702_5_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram72_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram78_run (by decide +kernel)

def box27702_5_gram72 : Tree 12 := .split 0 0x0 1 11 (124503711959004) box27702_5_gram73 box27702_5_gram78
private theorem box27702_5_gram72_checked : box27702_5_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram71_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram72_run box27702_5_gram72_left_eq box27702_5_gram72_right_eq box27702_5_gram73_checked box27702_5_gram78_checked

private def box27702_5_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram71_right.bind (run row27702Orientation.signs 7 0xb38686b998b3b38663b8a6b565b3))).map Grid.toRows)
private def box27702_5_gram79_run0 : Option (Grid 12) := box27702_5_gram79_run0Rows.map Grid.ofRows
private theorem box27702_5_gram79_run0_eq : (box27702_5_gram71_right.bind (run row27702Orientation.signs 7 0xb38686b998b3b38663b8a6b565b3)) = box27702_5_gram79_run0 := by decide +kernel

private theorem box27702_5_gram79_run : box27702_5_gram71_right.bind (run row27702Orientation.signs 7 0xb38686b998b3b38663b8a6b565b3) = box27702_5_gram79_run0 :=
  box27702_5_gram79_run0_eq

private def box27702_5_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram79_run0 0 0 1 11 (124503711959004) false).map Grid.toRows)
private def box27702_5_gram79_left : Option (Grid 12) := box27702_5_gram79_leftRows.map Grid.ofRows
private theorem box27702_5_gram79_left_eq : splitChild? row27702Orientation.signs box27702_5_gram79_run0 0 0 1 11 (124503711959004) false = box27702_5_gram79_left := by decide +kernel

private def box27702_5_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram79_run0 0 0 1 11 (124503711959004) true).map Grid.toRows)
private def box27702_5_gram79_right : Option (Grid 12) := box27702_5_gram79_rightRows.map Grid.ofRows
private theorem box27702_5_gram79_right_eq : splitChild? row27702Orientation.signs box27702_5_gram79_run0 0 0 1 11 (124503711959004) true = box27702_5_gram79_right := by decide +kernel

private def box27702_5_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram79_left.bind (run row27702Orientation.signs 7 0x21b082b6b2639140321021b0b031))).map Grid.toRows)
private def box27702_5_gram80_run0 : Option (Grid 12) := box27702_5_gram80_run0Rows.map Grid.ofRows
private theorem box27702_5_gram80_run0_eq : (box27702_5_gram79_left.bind (run row27702Orientation.signs 7 0x21b082b6b2639140321021b0b031)) = box27702_5_gram80_run0 := by decide +kernel

private theorem box27702_5_gram80_run : box27702_5_gram79_left.bind (run row27702Orientation.signs 7 0x21b082b6b2639140321021b0b031) = box27702_5_gram80_run0 :=
  box27702_5_gram80_run0_eq

private def box27702_5_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram80_run0 0 0 3 11 (-62803692937881) false).map Grid.toRows)
private def box27702_5_gram80_left : Option (Grid 12) := box27702_5_gram80_leftRows.map Grid.ofRows
private theorem box27702_5_gram80_left_eq : splitChild? row27702Orientation.signs box27702_5_gram80_run0 0 0 3 11 (-62803692937881) false = box27702_5_gram80_left := by decide +kernel

private def box27702_5_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_5_gram80_run0 0 0 3 11 (-62803692937881) true).map Grid.toRows)
private def box27702_5_gram80_right : Option (Grid 12) := box27702_5_gram80_rightRows.map Grid.ofRows
private theorem box27702_5_gram80_right_eq : splitChild? row27702Orientation.signs box27702_5_gram80_run0 0 0 3 11 (-62803692937881) true = box27702_5_gram80_right := by decide +kernel

private def box27702_5_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram80_left.bind (run row27702Orientation.signs 32 0x904292414031432121b04290b2409240321042a792b642b3a472a481a28182612130321061b842a742b391b39083b26381638091a281a2618261326121b091403210a69561b39083b263a2b18091a681403121b086b963b9a9b8a4b861b598b365b391b380b38493b26353b143b1b0313210))).map Grid.toRows)
private def box27702_5_gram81_run0 : Option (Grid 12) := box27702_5_gram81_run0Rows.map Grid.ofRows
private theorem box27702_5_gram81_run0_eq : (box27702_5_gram80_left.bind (run row27702Orientation.signs 32 0x904292414031432121b04290b2409240321042a792b642b3a472a481a28182612130321061b842a742b391b39083b26381638091a281a2618261326121b091403210a69561b39083b263a2b18091a681403121b086b963b9a9b8a4b861b598b365b391b380b38493b26353b143b1b0313210)) = box27702_5_gram81_run0 := by decide +kernel

private def box27702_5_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram81_run0.bind (run row27702Orientation.signs 25 0x904292414031432121b04290b2409240321042a792b642b3a472a481a28182612130321061b842a742b391b39083b2638163))).map Grid.toRows)
private def box27702_5_gram81_run32 : Option (Grid 12) := box27702_5_gram81_run32Rows.map Grid.ofRows
private theorem box27702_5_gram81_run32_eq : (box27702_5_gram81_run0.bind (run row27702Orientation.signs 25 0x904292414031432121b04290b2409240321042a792b642b3a472a481a28182612130321061b842a742b391b39083b2638163)) = box27702_5_gram81_run32 := by decide +kernel

private theorem box27702_5_gram81_run : box27702_5_gram80_left.bind (run row27702Orientation.signs 57 0x904292414031432121b04290b2409240321042a792b642b3a472a481a28182612130321061b842a742b391b39083b26381638091a281a2618261326121b091403210a69561b39083b263a2b18091a681403121b086b963b9a9b8a4b861b598b365b391b380b38493b26353b143b1b0313210) = box27702_5_gram81_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0x904292414031432121b04290b2409240321042a792b642b3a472a481a28182612130321061b842a742b391b39083b26381638091a281a2618261326121b091403210a69561b39083b263a2b18091a681403121b086b963b9a9b8a4b861b598b365b391b380b38493b26353b143b1b0313210 box27702_5_gram81_run0_eq (box27702_5_gram81_run32_eq)

def box27702_5_gram81 : Tree 12 := .close 57 0x904292414031432121b04290b2409240321042a792b642b3a472a481a28182612130321061b842a742b391b39083b26381638091a281a2618261326121b091403210a69561b39083b263a2b18091a681403121b086b963b9a9b8a4b861b598b365b391b380b38493b26353b143b1b0313210
private theorem box27702_5_gram81_checked : box27702_5_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram80_left = true :=
  Tree.checkToFrom_close_eq box27702_5_gram81_run (by decide +kernel)

private def box27702_5_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram80_right.bind (run row27702Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27702_5_gram82_run0 : Option (Grid 12) := box27702_5_gram82_run0Rows.map Grid.ofRows
private theorem box27702_5_gram82_run0_eq : (box27702_5_gram80_right.bind (run row27702Orientation.signs 1 0x98b3)) = box27702_5_gram82_run0 := by decide +kernel

private theorem box27702_5_gram82_run : box27702_5_gram80_right.bind (run row27702Orientation.signs 1 0x98b3) = box27702_5_gram82_run0 :=
  box27702_5_gram82_run0_eq

def box27702_5_gram82 : Tree 12 := .close 1 0x98b3
private theorem box27702_5_gram82_checked : box27702_5_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram80_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram82_run (by decide +kernel)

def box27702_5_gram80 : Tree 12 := .split 7 0x21b082b6b2639140321021b0b031 3 11 (-62803692937881) box27702_5_gram81 box27702_5_gram82
private theorem box27702_5_gram80_checked : box27702_5_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram79_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram80_run box27702_5_gram80_left_eq box27702_5_gram80_right_eq box27702_5_gram81_checked box27702_5_gram82_checked

private def box27702_5_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram79_right.bind (run row27702Orientation.signs 32 0x82a18291a28121b0b24092408240914042a7a26121b0618464b39083b263a2918091a981a681b481b261826121b08230a9b8a4b861b8a1b581b48094618464b391b380b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_5_gram83_run0 : Option (Grid 12) := box27702_5_gram83_run0Rows.map Grid.ofRows
private theorem box27702_5_gram83_run0_eq : (box27702_5_gram79_right.bind (run row27702Orientation.signs 32 0x82a18291a28121b0b24092408240914042a7a26121b0618464b39083b263a2918091a981a681b481b261826121b08230a9b8a4b861b8a1b581b48094618464b391b380b3849384b143b1ba81b041b031)) = box27702_5_gram83_run0 := by decide +kernel

private def box27702_5_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram83_run0.bind (run row27702Orientation.signs 8 0x82a18291a28121b0b240924082409140))).map Grid.toRows)
private def box27702_5_gram83_run32 : Option (Grid 12) := box27702_5_gram83_run32Rows.map Grid.ofRows
private theorem box27702_5_gram83_run32_eq : (box27702_5_gram83_run0.bind (run row27702Orientation.signs 8 0x82a18291a28121b0b240924082409140)) = box27702_5_gram83_run32 := by decide +kernel

private theorem box27702_5_gram83_run : box27702_5_gram79_right.bind (run row27702Orientation.signs 40 0x82a18291a28121b0b24092408240914042a7a26121b0618464b39083b263a2918091a981a681b481b261826121b08230a9b8a4b861b8a1b581b48094618464b391b380b3849384b143b1ba81b041b031) = box27702_5_gram83_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0x82a18291a28121b0b24092408240914042a7a26121b0618464b39083b263a2918091a981a681b481b261826121b08230a9b8a4b861b8a1b581b48094618464b391b380b3849384b143b1ba81b041b031 box27702_5_gram83_run0_eq (box27702_5_gram83_run32_eq)

def box27702_5_gram83 : Tree 12 := .close 40 0x82a18291a28121b0b24092408240914042a7a26121b0618464b39083b263a2918091a981a681b481b261826121b08230a9b8a4b861b8a1b581b48094618464b391b380b3849384b143b1ba81b041b031
private theorem box27702_5_gram83_checked : box27702_5_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram79_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram83_run (by decide +kernel)

def box27702_5_gram79 : Tree 12 := .split 7 0xb38686b998b3b38663b8a6b565b3 1 11 (124503711959004) box27702_5_gram80 box27702_5_gram83
private theorem box27702_5_gram79_checked : box27702_5_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram71_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram79_run box27702_5_gram79_left_eq box27702_5_gram79_right_eq box27702_5_gram80_checked box27702_5_gram83_checked

def box27702_5_gram71 : Tree 12 := .split 0 0x0 3 11 (-72443166390066) box27702_5_gram72 box27702_5_gram79
private theorem box27702_5_gram71_checked : box27702_5_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram70_left = true :=
  Tree.checkToFrom_split_eq box27702_5_gram71_run box27702_5_gram71_left_eq box27702_5_gram71_right_eq box27702_5_gram72_checked box27702_5_gram79_checked

private def box27702_5_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_5_gram70_right.bind (run row27702Orientation.signs 3 0x984384b143b1))).map Grid.toRows)
private def box27702_5_gram84_run0 : Option (Grid 12) := box27702_5_gram84_run0Rows.map Grid.ofRows
private theorem box27702_5_gram84_run0_eq : (box27702_5_gram70_right.bind (run row27702Orientation.signs 3 0x984384b143b1)) = box27702_5_gram84_run0 := by decide +kernel

private theorem box27702_5_gram84_run : box27702_5_gram70_right.bind (run row27702Orientation.signs 3 0x984384b143b1) = box27702_5_gram84_run0 :=
  box27702_5_gram84_run0_eq

def box27702_5_gram84 : Tree 12 := .close 3 0x984384b143b1
private theorem box27702_5_gram84_checked : box27702_5_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_5_gram84_run (by decide +kernel)

def box27702_5_gram70 : Tree 12 := .split 0 0x0 1 11 (143391183852095) box27702_5_gram71 box27702_5_gram84
private theorem box27702_5_gram70_checked : box27702_5_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram70_run box27702_5_gram70_left_eq box27702_5_gram70_right_eq box27702_5_gram71_checked box27702_5_gram84_checked

def box27702_5_gram68 : Tree 12 := .split 8 0xa1b5b184849398b184b143b1ba81b041 3 11 (-99472659594816) box27702_5_gram69 box27702_5_gram70
theorem box27702_5_gram68_checked : box27702_5_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_5_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_5_gram68_run box27702_5_gram68_left_eq box27702_5_gram68_right_eq box27702_5_gram69_checked box27702_5_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
