module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box03.Bounds

/-! # Gram checks for row 27702 on coherence interval 3

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_3_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram0_right.bind (run row27702Orientation.signs 5 0x61b8a1b598b1ba81b041))).map Grid.toRows)
private def box27702_3_gram68_run0 : Option (Grid 12) := box27702_3_gram68_run0Rows.map Grid.ofRows
private theorem box27702_3_gram68_run0_eq : (box27702_3_gram0_right.bind (run row27702Orientation.signs 5 0x61b8a1b598b1ba81b041)) = box27702_3_gram68_run0 := by decide +kernel

private theorem box27702_3_gram68_run : box27702_3_gram0_right.bind (run row27702Orientation.signs 5 0x61b8a1b598b1ba81b041) = box27702_3_gram68_run0 :=
  box27702_3_gram68_run0_eq

private def box27702_3_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram68_run0 0 0 3 11 (-99221799106897) false).map Grid.toRows)
private def box27702_3_gram68_left : Option (Grid 12) := box27702_3_gram68_leftRows.map Grid.ofRows
private theorem box27702_3_gram68_left_eq : splitChild? row27702Orientation.signs box27702_3_gram68_run0 0 0 3 11 (-99221799106897) false = box27702_3_gram68_left := by decide +kernel

private def box27702_3_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram68_run0 0 0 3 11 (-99221799106897) true).map Grid.toRows)
private def box27702_3_gram68_right : Option (Grid 12) := box27702_3_gram68_rightRows.map Grid.ofRows
private theorem box27702_3_gram68_right_eq : splitChild? row27702Orientation.signs box27702_3_gram68_run0 0 0 3 11 (-99221799106897) true = box27702_3_gram68_right := by decide +kernel

private def box27702_3_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram68_left.bind (run row27702Orientation.signs 32 0xb42042a7b296a291a98192b02190216061b960b9a4b881b4b18498b361b3b49384939083a95398b1b031b130b31063b980b498b3b493b0314031b310a9b88493b193914343b1b031))).map Grid.toRows)
private def box27702_3_gram69_run0 : Option (Grid 12) := box27702_3_gram69_run0Rows.map Grid.ofRows
private theorem box27702_3_gram69_run0_eq : (box27702_3_gram68_left.bind (run row27702Orientation.signs 32 0xb42042a7b296a291a98192b02190216061b960b9a4b881b4b18498b361b3b49384939083a95398b1b031b130b31063b980b498b3b493b0314031b310a9b88493b193914343b1b031)) = box27702_3_gram69_run0 := by decide +kernel

private def box27702_3_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram69_run0.bind (run row27702Orientation.signs 4 0xb42042a7b296a291))).map Grid.toRows)
private def box27702_3_gram69_run32 : Option (Grid 12) := box27702_3_gram69_run32Rows.map Grid.ofRows
private theorem box27702_3_gram69_run32_eq : (box27702_3_gram69_run0.bind (run row27702Orientation.signs 4 0xb42042a7b296a291)) = box27702_3_gram69_run32 := by decide +kernel

private theorem box27702_3_gram69_run : box27702_3_gram68_left.bind (run row27702Orientation.signs 36 0xb42042a7b296a291a98192b02190216061b960b9a4b881b4b18498b361b3b49384939083a95398b1b031b130b31063b980b498b3b493b0314031b310a9b88493b193914343b1b031) = box27702_3_gram69_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0xb42042a7b296a291a98192b02190216061b960b9a4b881b4b18498b361b3b49384939083a95398b1b031b130b31063b980b498b3b493b0314031b310a9b88493b193914343b1b031 box27702_3_gram69_run0_eq (box27702_3_gram69_run32_eq)

def box27702_3_gram69 : Tree 12 := .close 36 0xb42042a7b296a291a98192b02190216061b960b9a4b881b4b18498b361b3b49384939083a95398b1b031b130b31063b980b498b3b493b0314031b310a9b88493b193914343b1b031
private theorem box27702_3_gram69_checked : box27702_3_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram68_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram69_run (by decide +kernel)

private def box27702_3_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram68_right.bind (run row27702Orientation.signs 3 0xb38663b9b386))).map Grid.toRows)
private def box27702_3_gram70_run0 : Option (Grid 12) := box27702_3_gram70_run0Rows.map Grid.ofRows
private theorem box27702_3_gram70_run0_eq : (box27702_3_gram68_right.bind (run row27702Orientation.signs 3 0xb38663b9b386)) = box27702_3_gram70_run0 := by decide +kernel

private theorem box27702_3_gram70_run : box27702_3_gram68_right.bind (run row27702Orientation.signs 3 0xb38663b9b386) = box27702_3_gram70_run0 :=
  box27702_3_gram70_run0_eq

private def box27702_3_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram70_run0 0 0 1 11 (147266388617935) false).map Grid.toRows)
private def box27702_3_gram70_left : Option (Grid 12) := box27702_3_gram70_leftRows.map Grid.ofRows
private theorem box27702_3_gram70_left_eq : splitChild? row27702Orientation.signs box27702_3_gram70_run0 0 0 1 11 (147266388617935) false = box27702_3_gram70_left := by decide +kernel

private def box27702_3_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram70_run0 0 0 1 11 (147266388617935) true).map Grid.toRows)
private def box27702_3_gram70_right : Option (Grid 12) := box27702_3_gram70_rightRows.map Grid.ofRows
private theorem box27702_3_gram70_right_eq : splitChild? row27702Orientation.signs box27702_3_gram70_run0 0 0 1 11 (147266388617935) true = box27702_3_gram70_right := by decide +kernel

private theorem box27702_3_gram71_run : box27702_3_gram70_left.bind (run row27702Orientation.signs 0 0x0) = box27702_3_gram70_left :=
  run_from_zero row27702Orientation.signs 0 box27702_3_gram70_left

private def box27702_3_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram70_left 0 0 3 11 (-71544082714491) false).map Grid.toRows)
private def box27702_3_gram71_left : Option (Grid 12) := box27702_3_gram71_leftRows.map Grid.ofRows
private theorem box27702_3_gram71_left_eq : splitChild? row27702Orientation.signs box27702_3_gram70_left 0 0 3 11 (-71544082714491) false = box27702_3_gram71_left := by decide +kernel

private def box27702_3_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram70_left 0 0 3 11 (-71544082714491) true).map Grid.toRows)
private def box27702_3_gram71_right : Option (Grid 12) := box27702_3_gram71_rightRows.map Grid.ofRows
private theorem box27702_3_gram71_right_eq : splitChild? row27702Orientation.signs box27702_3_gram70_left 0 0 3 11 (-71544082714491) true = box27702_3_gram71_right := by decide +kernel

private def box27702_3_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram71_left.bind (run row27702Orientation.signs 3 0x549050b1b031))).map Grid.toRows)
private def box27702_3_gram72_run0 : Option (Grid 12) := box27702_3_gram72_run0Rows.map Grid.ofRows
private theorem box27702_3_gram72_run0_eq : (box27702_3_gram71_left.bind (run row27702Orientation.signs 3 0x549050b1b031)) = box27702_3_gram72_run0 := by decide +kernel

private theorem box27702_3_gram72_run : box27702_3_gram71_left.bind (run row27702Orientation.signs 3 0x549050b1b031) = box27702_3_gram72_run0 :=
  box27702_3_gram72_run0_eq

private def box27702_3_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram72_run0 0 0 1 11 (126256061335886) false).map Grid.toRows)
private def box27702_3_gram72_left : Option (Grid 12) := box27702_3_gram72_leftRows.map Grid.ofRows
private theorem box27702_3_gram72_left_eq : splitChild? row27702Orientation.signs box27702_3_gram72_run0 0 0 1 11 (126256061335886) false = box27702_3_gram72_left := by decide +kernel

private def box27702_3_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram72_run0 0 0 1 11 (126256061335886) true).map Grid.toRows)
private def box27702_3_gram72_right : Option (Grid 12) := box27702_3_gram72_rightRows.map Grid.ofRows
private theorem box27702_3_gram72_right_eq : splitChild? row27702Orientation.signs box27702_3_gram72_run0 0 0 1 11 (126256061335886) true = box27702_3_gram72_right := by decide +kernel

private def box27702_3_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram72_left.bind (run row27702Orientation.signs 2 0x84b1b031))).map Grid.toRows)
private def box27702_3_gram73_run0 : Option (Grid 12) := box27702_3_gram73_run0Rows.map Grid.ofRows
private theorem box27702_3_gram73_run0_eq : (box27702_3_gram72_left.bind (run row27702Orientation.signs 2 0x84b1b031)) = box27702_3_gram73_run0 := by decide +kernel

private theorem box27702_3_gram73_run : box27702_3_gram72_left.bind (run row27702Orientation.signs 2 0x84b1b031) = box27702_3_gram73_run0 :=
  box27702_3_gram73_run0_eq

private def box27702_3_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram73_run0 0 0 3 11 (-85382940910694) false).map Grid.toRows)
private def box27702_3_gram73_left : Option (Grid 12) := box27702_3_gram73_leftRows.map Grid.ofRows
private theorem box27702_3_gram73_left_eq : splitChild? row27702Orientation.signs box27702_3_gram73_run0 0 0 3 11 (-85382940910694) false = box27702_3_gram73_left := by decide +kernel

private def box27702_3_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram73_run0 0 0 3 11 (-85382940910694) true).map Grid.toRows)
private def box27702_3_gram73_right : Option (Grid 12) := box27702_3_gram73_rightRows.map Grid.ofRows
private theorem box27702_3_gram73_right_eq : splitChild? row27702Orientation.signs box27702_3_gram73_run0 0 0 3 11 (-85382940910694) true = box27702_3_gram73_right := by decide +kernel

private def box27702_3_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram73_left.bind (run row27702Orientation.signs 32 0x40b242b0b24042a7a291a98121909140a4b892b69083b263ba5380915341549032108493908354b1403121b063b9a9b8a3b880b498b391b380b3b493849343b150b1b031))).map Grid.toRows)
private def box27702_3_gram74_run0 : Option (Grid 12) := box27702_3_gram74_run0Rows.map Grid.ofRows
private theorem box27702_3_gram74_run0_eq : (box27702_3_gram73_left.bind (run row27702Orientation.signs 32 0x40b242b0b24042a7a291a98121909140a4b892b69083b263ba5380915341549032108493908354b1403121b063b9a9b8a3b880b498b391b380b3b493849343b150b1b031)) = box27702_3_gram74_run0 := by decide +kernel

private def box27702_3_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram74_run0.bind (run row27702Orientation.signs 2 0x40b242b0))).map Grid.toRows)
private def box27702_3_gram74_run32 : Option (Grid 12) := box27702_3_gram74_run32Rows.map Grid.ofRows
private theorem box27702_3_gram74_run32_eq : (box27702_3_gram74_run0.bind (run row27702Orientation.signs 2 0x40b242b0)) = box27702_3_gram74_run32 := by decide +kernel

private theorem box27702_3_gram74_run : box27702_3_gram73_left.bind (run row27702Orientation.signs 34 0x40b242b0b24042a7a291a98121909140a4b892b69083b263ba5380915341549032108493908354b1403121b063b9a9b8a3b880b498b391b380b3b493849343b150b1b031) = box27702_3_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x40b242b0b24042a7a291a98121909140a4b892b69083b263ba5380915341549032108493908354b1403121b063b9a9b8a3b880b498b391b380b3b493849343b150b1b031 box27702_3_gram74_run0_eq (box27702_3_gram74_run32_eq)

def box27702_3_gram74 : Tree 12 := .close 34 0x40b242b0b24042a7a291a98121909140a4b892b69083b263ba5380915341549032108493908354b1403121b063b9a9b8a3b880b498b391b380b3b493849343b150b1b031
private theorem box27702_3_gram74_checked : box27702_3_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram74_run (by decide +kernel)

private def box27702_3_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram73_right.bind (run row27702Orientation.signs 12 0x92b6b263321021b0b263321052b021b086b3b26363b998b3))).map Grid.toRows)
private def box27702_3_gram75_run0 : Option (Grid 12) := box27702_3_gram75_run0Rows.map Grid.ofRows
private theorem box27702_3_gram75_run0_eq : (box27702_3_gram73_right.bind (run row27702Orientation.signs 12 0x92b6b263321021b0b263321052b021b086b3b26363b998b3)) = box27702_3_gram75_run0 := by decide +kernel

private theorem box27702_3_gram75_run : box27702_3_gram73_right.bind (run row27702Orientation.signs 12 0x92b6b263321021b0b263321052b021b086b3b26363b998b3) = box27702_3_gram75_run0 :=
  box27702_3_gram75_run0_eq

private def box27702_3_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram75_run0 0 0 1 11 (115750897694862) false).map Grid.toRows)
private def box27702_3_gram75_left : Option (Grid 12) := box27702_3_gram75_leftRows.map Grid.ofRows
private theorem box27702_3_gram75_left_eq : splitChild? row27702Orientation.signs box27702_3_gram75_run0 0 0 1 11 (115750897694862) false = box27702_3_gram75_left := by decide +kernel

private def box27702_3_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram75_run0 0 0 1 11 (115750897694862) true).map Grid.toRows)
private def box27702_3_gram75_right : Option (Grid 12) := box27702_3_gram75_rightRows.map Grid.ofRows
private theorem box27702_3_gram75_right_eq : splitChild? row27702Orientation.signs box27702_3_gram75_run0 0 0 1 11 (115750897694862) true = box27702_3_gram75_right := by decide +kernel

private def box27702_3_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram75_left.bind (run row27702Orientation.signs 32 0x208682a5a2b452a4ba84a274a472a2b152b1ba81a4818261ba2121b0b24042a782b381b38563b2638163a2b1326121b03210ba8565b361b38563b2635341403142b021b03210a4b861b565b3849354b153b143b1b03121b0))).map Grid.toRows)
private def box27702_3_gram76_run0 : Option (Grid 12) := box27702_3_gram76_run0Rows.map Grid.ofRows
private theorem box27702_3_gram76_run0_eq : (box27702_3_gram75_left.bind (run row27702Orientation.signs 32 0x208682a5a2b452a4ba84a274a472a2b152b1ba81a4818261ba2121b0b24042a782b381b38563b2638163a2b1326121b03210ba8565b361b38563b2635341403142b021b03210a4b861b565b3849354b153b143b1b03121b0)) = box27702_3_gram76_run0 := by decide +kernel

private def box27702_3_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram76_run0.bind (run row27702Orientation.signs 12 0x208682a5a2b452a4ba84a274a472a2b152b1ba81a4818261))).map Grid.toRows)
private def box27702_3_gram76_run32 : Option (Grid 12) := box27702_3_gram76_run32Rows.map Grid.ofRows
private theorem box27702_3_gram76_run32_eq : (box27702_3_gram76_run0.bind (run row27702Orientation.signs 12 0x208682a5a2b452a4ba84a274a472a2b152b1ba81a4818261)) = box27702_3_gram76_run32 := by decide +kernel

private theorem box27702_3_gram76_run : box27702_3_gram75_left.bind (run row27702Orientation.signs 44 0x208682a5a2b452a4ba84a274a472a2b152b1ba81a4818261ba2121b0b24042a782b381b38563b2638163a2b1326121b03210ba8565b361b38563b2635341403142b021b03210a4b861b565b3849354b153b143b1b03121b0) = box27702_3_gram76_run32 :=
  run_from_eq row27702Orientation.signs 32 12 0x208682a5a2b452a4ba84a274a472a2b152b1ba81a4818261ba2121b0b24042a782b381b38563b2638163a2b1326121b03210ba8565b361b38563b2635341403142b021b03210a4b861b565b3849354b153b143b1b03121b0 box27702_3_gram76_run0_eq (box27702_3_gram76_run32_eq)

def box27702_3_gram76 : Tree 12 := .close 44 0x208682a5a2b452a4ba84a274a472a2b152b1ba81a4818261ba2121b0b24042a782b381b38563b2638163a2b1326121b03210ba8565b361b38563b2635341403142b021b03210a4b861b565b3849354b153b143b1b03121b0
private theorem box27702_3_gram76_checked : box27702_3_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram75_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram76_run (by decide +kernel)

private def box27702_3_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram75_right.bind (run row27702Orientation.signs 15 0xb42042a7a291a98121b0a9b8a4b8a1b591b3b493849343b1ba81b041b031))).map Grid.toRows)
private def box27702_3_gram77_run0 : Option (Grid 12) := box27702_3_gram77_run0Rows.map Grid.ofRows
private theorem box27702_3_gram77_run0_eq : (box27702_3_gram75_right.bind (run row27702Orientation.signs 15 0xb42042a7a291a98121b0a9b8a4b8a1b591b3b493849343b1ba81b041b031)) = box27702_3_gram77_run0 := by decide +kernel

private theorem box27702_3_gram77_run : box27702_3_gram75_right.bind (run row27702Orientation.signs 15 0xb42042a7a291a98121b0a9b8a4b8a1b591b3b493849343b1ba81b041b031) = box27702_3_gram77_run0 :=
  box27702_3_gram77_run0_eq

def box27702_3_gram77 : Tree 12 := .close 15 0xb42042a7a291a98121b0a9b8a4b8a1b591b3b493849343b1ba81b041b031
private theorem box27702_3_gram77_checked : box27702_3_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram75_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram77_run (by decide +kernel)

def box27702_3_gram75 : Tree 12 := .split 12 0x92b6b263321021b0b263321052b021b086b3b26363b998b3 1 11 (115750897694862) box27702_3_gram76 box27702_3_gram77
private theorem box27702_3_gram75_checked : box27702_3_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram73_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram75_run box27702_3_gram75_left_eq box27702_3_gram75_right_eq box27702_3_gram76_checked box27702_3_gram77_checked

def box27702_3_gram73 : Tree 12 := .split 2 0x84b1b031 3 11 (-85382940910694) box27702_3_gram74 box27702_3_gram75
private theorem box27702_3_gram73_checked : box27702_3_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram72_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram73_run box27702_3_gram73_left_eq box27702_3_gram73_right_eq box27702_3_gram74_checked box27702_3_gram75_checked

private def box27702_3_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram72_right.bind (run row27702Orientation.signs 18 0xb42042a7b493a291a98121b0b310a9b8a4b8a1b581b48493914384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_3_gram78_run0 : Option (Grid 12) := box27702_3_gram78_run0Rows.map Grid.ofRows
private theorem box27702_3_gram78_run0_eq : (box27702_3_gram72_right.bind (run row27702Orientation.signs 18 0xb42042a7b493a291a98121b0b310a9b8a4b8a1b581b48493914384b143b1ba81b041b031)) = box27702_3_gram78_run0 := by decide +kernel

private theorem box27702_3_gram78_run : box27702_3_gram72_right.bind (run row27702Orientation.signs 18 0xb42042a7b493a291a98121b0b310a9b8a4b8a1b581b48493914384b143b1ba81b041b031) = box27702_3_gram78_run0 :=
  box27702_3_gram78_run0_eq

def box27702_3_gram78 : Tree 12 := .close 18 0xb42042a7b493a291a98121b0b310a9b8a4b8a1b581b48493914384b143b1ba81b041b031
private theorem box27702_3_gram78_checked : box27702_3_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram72_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram78_run (by decide +kernel)

def box27702_3_gram72 : Tree 12 := .split 3 0x549050b1b031 1 11 (126256061335886) box27702_3_gram73 box27702_3_gram78
private theorem box27702_3_gram72_checked : box27702_3_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram71_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram72_run box27702_3_gram72_left_eq box27702_3_gram72_right_eq box27702_3_gram73_checked box27702_3_gram78_checked

private def box27702_3_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram71_right.bind (run row27702Orientation.signs 13 0xa68186b992b698b382b6b386b26386b963b8a6b5619598b365b3))).map Grid.toRows)
private def box27702_3_gram79_run0 : Option (Grid 12) := box27702_3_gram79_run0Rows.map Grid.ofRows
private theorem box27702_3_gram79_run0_eq : (box27702_3_gram71_right.bind (run row27702Orientation.signs 13 0xa68186b992b698b382b6b386b26386b963b8a6b5619598b365b3)) = box27702_3_gram79_run0 := by decide +kernel

private theorem box27702_3_gram79_run : box27702_3_gram71_right.bind (run row27702Orientation.signs 13 0xa68186b992b698b382b6b386b26386b963b8a6b5619598b365b3) = box27702_3_gram79_run0 :=
  box27702_3_gram79_run0_eq

private def box27702_3_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram79_run0 0 0 1 11 (126256061335886) false).map Grid.toRows)
private def box27702_3_gram79_left : Option (Grid 12) := box27702_3_gram79_leftRows.map Grid.ofRows
private theorem box27702_3_gram79_left_eq : splitChild? row27702Orientation.signs box27702_3_gram79_run0 0 0 1 11 (126256061335886) false = box27702_3_gram79_left := by decide +kernel

private def box27702_3_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram79_run0 0 0 1 11 (126256061335886) true).map Grid.toRows)
private def box27702_3_gram79_right : Option (Grid 12) := box27702_3_gram79_rightRows.map Grid.ofRows
private theorem box27702_3_gram79_right_eq : splitChild? row27702Orientation.signs box27702_3_gram79_run0 0 0 1 11 (126256061335886) true = box27702_3_gram79_right := by decide +kernel

private def box27702_3_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram79_left.bind (run row27702Orientation.signs 17 0xb2633210a9b8ba85856321b061b565b3b2635341321054b121b0549043b150b1b031))).map Grid.toRows)
private def box27702_3_gram80_run0 : Option (Grid 12) := box27702_3_gram80_run0Rows.map Grid.ofRows
private theorem box27702_3_gram80_run0_eq : (box27702_3_gram79_left.bind (run row27702Orientation.signs 17 0xb2633210a9b8ba85856321b061b565b3b2635341321054b121b0549043b150b1b031)) = box27702_3_gram80_run0 := by decide +kernel

private theorem box27702_3_gram80_run : box27702_3_gram79_left.bind (run row27702Orientation.signs 17 0xb2633210a9b8ba85856321b061b565b3b2635341321054b121b0549043b150b1b031) = box27702_3_gram80_run0 :=
  box27702_3_gram80_run0_eq

private def box27702_3_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram80_run0 0 0 1 11 (115750897694862) false).map Grid.toRows)
private def box27702_3_gram80_left : Option (Grid 12) := box27702_3_gram80_leftRows.map Grid.ofRows
private theorem box27702_3_gram80_left_eq : splitChild? row27702Orientation.signs box27702_3_gram80_run0 0 0 1 11 (115750897694862) false = box27702_3_gram80_left := by decide +kernel

private def box27702_3_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_3_gram80_run0 0 0 1 11 (115750897694862) true).map Grid.toRows)
private def box27702_3_gram80_right : Option (Grid 12) := box27702_3_gram80_rightRows.map Grid.ofRows
private theorem box27702_3_gram80_right_eq : splitChild? row27702Orientation.signs box27702_3_gram80_run0 0 0 1 11 (115750897694862) true = box27702_3_gram80_right := by decide +kernel

private def box27702_3_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram80_left.bind (run row27702Orientation.signs 16 0xa681a6212130321061b821a88163a2818261326121b061b881b361b3a2b1b031))).map Grid.toRows)
private def box27702_3_gram81_run0 : Option (Grid 12) := box27702_3_gram81_run0Rows.map Grid.ofRows
private theorem box27702_3_gram81_run0_eq : (box27702_3_gram80_left.bind (run row27702Orientation.signs 16 0xa681a6212130321061b821a88163a2818261326121b061b881b361b3a2b1b031)) = box27702_3_gram81_run0 := by decide +kernel

private theorem box27702_3_gram81_run : box27702_3_gram80_left.bind (run row27702Orientation.signs 16 0xa681a6212130321061b821a88163a2818261326121b061b881b361b3a2b1b031) = box27702_3_gram81_run0 :=
  box27702_3_gram81_run0_eq

def box27702_3_gram81 : Tree 12 := .close 16 0xa681a6212130321061b821a88163a2818261326121b061b881b361b3a2b1b031
private theorem box27702_3_gram81_checked : box27702_3_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram80_left = true :=
  Tree.checkToFrom_close_eq box27702_3_gram81_run (by decide +kernel)

private def box27702_3_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram80_right.bind (run row27702Orientation.signs 32 0x804282a1a2618261a621213042a732b48163a672a47276428091a681a481a281826142a781b561b38563a481a281a2618261534142b021b061b8a1b581b561b5a69565b364b382b391b380b38493856354b153b143b1a2b1ba81b031))).map Grid.toRows)
private def box27702_3_gram82_run0 : Option (Grid 12) := box27702_3_gram82_run0Rows.map Grid.ofRows
private theorem box27702_3_gram82_run0_eq : (box27702_3_gram80_right.bind (run row27702Orientation.signs 32 0x804282a1a2618261a621213042a732b48163a672a47276428091a681a481a281826142a781b561b38563a481a281a2618261534142b021b061b8a1b581b561b5a69565b364b382b391b380b38493856354b153b143b1a2b1ba81b031)) = box27702_3_gram82_run0 := by decide +kernel

private def box27702_3_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram82_run0.bind (run row27702Orientation.signs 14 0x804282a1a2618261a621213042a732b48163a672a47276428091a681))).map Grid.toRows)
private def box27702_3_gram82_run32 : Option (Grid 12) := box27702_3_gram82_run32Rows.map Grid.ofRows
private theorem box27702_3_gram82_run32_eq : (box27702_3_gram82_run0.bind (run row27702Orientation.signs 14 0x804282a1a2618261a621213042a732b48163a672a47276428091a681)) = box27702_3_gram82_run32 := by decide +kernel

private theorem box27702_3_gram82_run : box27702_3_gram80_right.bind (run row27702Orientation.signs 46 0x804282a1a2618261a621213042a732b48163a672a47276428091a681a481a281826142a781b561b38563a481a281a2618261534142b021b061b8a1b581b561b5a69565b364b382b391b380b38493856354b153b143b1a2b1ba81b031) = box27702_3_gram82_run32 :=
  run_from_eq row27702Orientation.signs 32 14 0x804282a1a2618261a621213042a732b48163a672a47276428091a681a481a281826142a781b561b38563a481a281a2618261534142b021b061b8a1b581b561b5a69565b364b382b391b380b38493856354b153b143b1a2b1ba81b031 box27702_3_gram82_run0_eq (box27702_3_gram82_run32_eq)

def box27702_3_gram82 : Tree 12 := .close 46 0x804282a1a2618261a621213042a732b48163a672a47276428091a681a481a281826142a781b561b38563a481a281a2618261534142b021b061b8a1b581b561b5a69565b364b382b391b380b38493856354b153b143b1a2b1ba81b031
private theorem box27702_3_gram82_checked : box27702_3_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram80_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram82_run (by decide +kernel)

def box27702_3_gram80 : Tree 12 := .split 17 0xb2633210a9b8ba85856321b061b565b3b2635341321054b121b0549043b150b1b031 1 11 (115750897694862) box27702_3_gram81 box27702_3_gram82
private theorem box27702_3_gram80_checked : box27702_3_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram79_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram80_run box27702_3_gram80_left_eq box27702_3_gram80_right_eq box27702_3_gram81_checked box27702_3_gram82_checked

private def box27702_3_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram79_right.bind (run row27702Orientation.signs 31 0x4290924042a792b69083a281b240824042a7a2918091a9818261403142b021b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_3_gram83_run0 : Option (Grid 12) := box27702_3_gram83_run0Rows.map Grid.ofRows
private theorem box27702_3_gram83_run0_eq : (box27702_3_gram79_right.bind (run row27702Orientation.signs 31 0x4290924042a792b69083a281b240824042a7a2918091a9818261403142b021b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031)) = box27702_3_gram83_run0 := by decide +kernel

private theorem box27702_3_gram83_run : box27702_3_gram79_right.bind (run row27702Orientation.signs 31 0x4290924042a792b69083a281b240824042a7a2918091a9818261403142b021b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031) = box27702_3_gram83_run0 :=
  box27702_3_gram83_run0_eq

def box27702_3_gram83 : Tree 12 := .close 31 0x4290924042a792b69083a281b240824042a7a2918091a9818261403142b021b0a9b8a4b861b8a1b581b4618464b391b380b3849384b143b1ba81b041b031
private theorem box27702_3_gram83_checked : box27702_3_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram79_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram83_run (by decide +kernel)

def box27702_3_gram79 : Tree 12 := .split 13 0xa68186b992b698b382b6b386b26386b963b8a6b5619598b365b3 1 11 (126256061335886) box27702_3_gram80 box27702_3_gram83
private theorem box27702_3_gram79_checked : box27702_3_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram71_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram79_run box27702_3_gram79_left_eq box27702_3_gram79_right_eq box27702_3_gram80_checked box27702_3_gram83_checked

def box27702_3_gram71 : Tree 12 := .split 0 0x0 3 11 (-71544082714491) box27702_3_gram72 box27702_3_gram79
private theorem box27702_3_gram71_checked : box27702_3_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram70_left = true :=
  Tree.checkToFrom_split_eq box27702_3_gram71_run box27702_3_gram71_left_eq box27702_3_gram71_right_eq box27702_3_gram72_checked box27702_3_gram79_checked

private def box27702_3_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_3_gram70_right.bind (run row27702Orientation.signs 1 0x43b1))).map Grid.toRows)
private def box27702_3_gram84_run0 : Option (Grid 12) := box27702_3_gram84_run0Rows.map Grid.ofRows
private theorem box27702_3_gram84_run0_eq : (box27702_3_gram70_right.bind (run row27702Orientation.signs 1 0x43b1)) = box27702_3_gram84_run0 := by decide +kernel

private theorem box27702_3_gram84_run : box27702_3_gram70_right.bind (run row27702Orientation.signs 1 0x43b1) = box27702_3_gram84_run0 :=
  box27702_3_gram84_run0_eq

def box27702_3_gram84 : Tree 12 := .close 1 0x43b1
private theorem box27702_3_gram84_checked : box27702_3_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_3_gram84_run (by decide +kernel)

def box27702_3_gram70 : Tree 12 := .split 3 0xb38663b9b386 1 11 (147266388617935) box27702_3_gram71 box27702_3_gram84
private theorem box27702_3_gram70_checked : box27702_3_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram70_run box27702_3_gram70_left_eq box27702_3_gram70_right_eq box27702_3_gram71_checked box27702_3_gram84_checked

def box27702_3_gram68 : Tree 12 := .split 5 0x61b8a1b598b1ba81b041 3 11 (-99221799106897) box27702_3_gram69 box27702_3_gram70
theorem box27702_3_gram68_checked : box27702_3_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_3_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_3_gram68_run box27702_3_gram68_left_eq box27702_3_gram68_right_eq box27702_3_gram69_checked box27702_3_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
