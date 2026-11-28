module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box04.Bounds

/-! # Gram checks for row 27702 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_4_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram0_right.bind (run row27702Orientation.signs 4 0xa1b5ba81b351b041))).map Grid.toRows)
private def box27702_4_gram68_run0 : Option (Grid 12) := box27702_4_gram68_run0Rows.map Grid.ofRows
private theorem box27702_4_gram68_run0_eq : (box27702_4_gram0_right.bind (run row27702Orientation.signs 4 0xa1b5ba81b351b041)) = box27702_4_gram68_run0 := by decide +kernel

private theorem box27702_4_gram68_run : box27702_4_gram0_right.bind (run row27702Orientation.signs 4 0xa1b5ba81b351b041) = box27702_4_gram68_run0 :=
  box27702_4_gram68_run0_eq

private def box27702_4_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram68_run0 0 0 3 11 (-99345504353191) false).map Grid.toRows)
private def box27702_4_gram68_left : Option (Grid 12) := box27702_4_gram68_leftRows.map Grid.ofRows
private theorem box27702_4_gram68_left_eq : splitChild? row27702Orientation.signs box27702_4_gram68_run0 0 0 3 11 (-99345504353191) false = box27702_4_gram68_left := by decide +kernel

private def box27702_4_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram68_run0 0 0 3 11 (-99345504353191) true).map Grid.toRows)
private def box27702_4_gram68_right : Option (Grid 12) := box27702_4_gram68_rightRows.map Grid.ofRows
private theorem box27702_4_gram68_right_eq : splitChild? row27702Orientation.signs box27702_4_gram68_run0 0 0 3 11 (-99345504353191) true = box27702_4_gram68_right := by decide +kernel

private def box27702_4_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram68_left.bind (run row27702Orientation.signs 32 0x32a5a2745263a253a47265b1a291a981534154b052b042b032b021b0b490b260b130b31063b961b960b9a4b898b361b3b4938493904360b298b150b1b341b431b0314031b31063b9a9b8a3b898b3b193914343b1b031))).map Grid.toRows)
private def box27702_4_gram69_run0 : Option (Grid 12) := box27702_4_gram69_run0Rows.map Grid.ofRows
private theorem box27702_4_gram69_run0_eq : (box27702_4_gram68_left.bind (run row27702Orientation.signs 32 0x32a5a2745263a253a47265b1a291a981534154b052b042b032b021b0b490b260b130b31063b961b960b9a4b898b361b3b4938493904360b298b150b1b341b431b0314031b31063b9a9b8a3b898b3b193914343b1b031)) = box27702_4_gram69_run0 := by decide +kernel

private def box27702_4_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram69_run0.bind (run row27702Orientation.signs 11 0x32a5a2745263a253a47265b1a291a981534154b052b0))).map Grid.toRows)
private def box27702_4_gram69_run32 : Option (Grid 12) := box27702_4_gram69_run32Rows.map Grid.ofRows
private theorem box27702_4_gram69_run32_eq : (box27702_4_gram69_run0.bind (run row27702Orientation.signs 11 0x32a5a2745263a253a47265b1a291a981534154b052b0)) = box27702_4_gram69_run32 := by decide +kernel

private theorem box27702_4_gram69_run : box27702_4_gram68_left.bind (run row27702Orientation.signs 43 0x32a5a2745263a253a47265b1a291a981534154b052b042b032b021b0b490b260b130b31063b961b960b9a4b898b361b3b4938493904360b298b150b1b341b431b0314031b31063b9a9b8a3b898b3b193914343b1b031) = box27702_4_gram69_run32 :=
  run_from_eq row27702Orientation.signs 32 11 0x32a5a2745263a253a47265b1a291a981534154b052b042b032b021b0b490b260b130b31063b961b960b9a4b898b361b3b4938493904360b298b150b1b341b431b0314031b31063b9a9b8a3b898b3b193914343b1b031 box27702_4_gram69_run0_eq (box27702_4_gram69_run32_eq)

def box27702_4_gram69 : Tree 12 := .close 43 0x32a5a2745263a253a47265b1a291a981534154b052b042b032b021b0b490b260b130b31063b961b960b9a4b898b361b3b4938493904360b298b150b1b341b431b0314031b31063b9a9b8a3b898b3b193914343b1b031
private theorem box27702_4_gram69_checked : box27702_4_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram68_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram69_run (by decide +kernel)

private def box27702_4_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram68_right.bind (run row27702Orientation.signs 1 0xb386))).map Grid.toRows)
private def box27702_4_gram70_run0 : Option (Grid 12) := box27702_4_gram70_run0Rows.map Grid.ofRows
private theorem box27702_4_gram70_run0_eq : (box27702_4_gram68_right.bind (run row27702Orientation.signs 1 0xb386)) = box27702_4_gram70_run0 := by decide +kernel

private theorem box27702_4_gram70_run : box27702_4_gram68_right.bind (run row27702Orientation.signs 1 0xb386) = box27702_4_gram70_run0 :=
  box27702_4_gram70_run0_eq

private def box27702_4_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram70_run0 0 0 1 11 (144873039150375) false).map Grid.toRows)
private def box27702_4_gram70_left : Option (Grid 12) := box27702_4_gram70_leftRows.map Grid.ofRows
private theorem box27702_4_gram70_left_eq : splitChild? row27702Orientation.signs box27702_4_gram70_run0 0 0 1 11 (144873039150375) false = box27702_4_gram70_left := by decide +kernel

private def box27702_4_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram70_run0 0 0 1 11 (144873039150375) true).map Grid.toRows)
private def box27702_4_gram70_right : Option (Grid 12) := box27702_4_gram70_rightRows.map Grid.ofRows
private theorem box27702_4_gram70_right_eq : splitChild? row27702Orientation.signs box27702_4_gram70_run0 0 0 1 11 (144873039150375) true = box27702_4_gram70_right := by decide +kernel

private theorem box27702_4_gram71_run : box27702_4_gram70_left.bind (run row27702Orientation.signs 0 0x0) = box27702_4_gram70_left :=
  run_from_zero row27702Orientation.signs 0 box27702_4_gram70_left

private def box27702_4_gram71_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram70_left 0 0 3 11 (-71992112516847) false).map Grid.toRows)
private def box27702_4_gram71_left : Option (Grid 12) := box27702_4_gram71_leftRows.map Grid.ofRows
private theorem box27702_4_gram71_left_eq : splitChild? row27702Orientation.signs box27702_4_gram70_left 0 0 3 11 (-71992112516847) false = box27702_4_gram71_left := by decide +kernel

private def box27702_4_gram71_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram70_left 0 0 3 11 (-71992112516847) true).map Grid.toRows)
private def box27702_4_gram71_right : Option (Grid 12) := box27702_4_gram71_rightRows.map Grid.ofRows
private theorem box27702_4_gram71_right_eq : splitChild? row27702Orientation.signs box27702_4_gram70_left 0 0 3 11 (-71992112516847) true = box27702_4_gram71_right := by decide +kernel

private def box27702_4_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram71_left.bind (run row27702Orientation.signs 3 0x549050b1b031))).map Grid.toRows)
private def box27702_4_gram72_run0 : Option (Grid 12) := box27702_4_gram72_run0Rows.map Grid.ofRows
private theorem box27702_4_gram72_run0_eq : (box27702_4_gram71_left.bind (run row27702Orientation.signs 3 0x549050b1b031)) = box27702_4_gram72_run0 := by decide +kernel

private theorem box27702_4_gram72_run : box27702_4_gram71_left.bind (run row27702Orientation.signs 3 0x549050b1b031) = box27702_4_gram72_run0 :=
  box27702_4_gram72_run0_eq

private def box27702_4_gram72_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram72_run0 0 0 1 11 (125153185527314) false).map Grid.toRows)
private def box27702_4_gram72_left : Option (Grid 12) := box27702_4_gram72_leftRows.map Grid.ofRows
private theorem box27702_4_gram72_left_eq : splitChild? row27702Orientation.signs box27702_4_gram72_run0 0 0 1 11 (125153185527314) false = box27702_4_gram72_left := by decide +kernel

private def box27702_4_gram72_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram72_run0 0 0 1 11 (125153185527314) true).map Grid.toRows)
private def box27702_4_gram72_right : Option (Grid 12) := box27702_4_gram72_rightRows.map Grid.ofRows
private theorem box27702_4_gram72_right_eq : splitChild? row27702Orientation.signs box27702_4_gram72_run0 0 0 1 11 (125153185527314) true = box27702_4_gram72_right := by decide +kernel

private def box27702_4_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram72_left.bind (run row27702Orientation.signs 5 0x403184b154b143b1b031))).map Grid.toRows)
private def box27702_4_gram73_run0 : Option (Grid 12) := box27702_4_gram73_run0Rows.map Grid.ofRows
private theorem box27702_4_gram73_run0_eq : (box27702_4_gram72_left.bind (run row27702Orientation.signs 5 0x403184b154b143b1b031)) = box27702_4_gram73_run0 := by decide +kernel

private theorem box27702_4_gram73_run : box27702_4_gram72_left.bind (run row27702Orientation.signs 5 0x403184b154b143b1b031) = box27702_4_gram73_run0 :=
  box27702_4_gram73_run0_eq

private def box27702_4_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram73_run0 0 0 3 11 (-85668808435019) false).map Grid.toRows)
private def box27702_4_gram73_left : Option (Grid 12) := box27702_4_gram73_leftRows.map Grid.ofRows
private theorem box27702_4_gram73_left_eq : splitChild? row27702Orientation.signs box27702_4_gram73_run0 0 0 3 11 (-85668808435019) false = box27702_4_gram73_left := by decide +kernel

private def box27702_4_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram73_run0 0 0 3 11 (-85668808435019) true).map Grid.toRows)
private def box27702_4_gram73_right : Option (Grid 12) := box27702_4_gram73_rightRows.map Grid.ofRows
private theorem box27702_4_gram73_right_eq : splitChild? row27702Orientation.signs box27702_4_gram73_run0 0 0 3 11 (-85668808435019) true = box27702_4_gram73_right := by decide +kernel

private def box27702_4_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram73_left.bind (run row27702Orientation.signs 32 0xb24042a7a291219092b69083b2638091a981b26191403210a4b8618461b384939083ba5380915341403121b0549063b9a9b8a3b898b364b391b380b3b49343b150b1b031))).map Grid.toRows)
private def box27702_4_gram74_run0 : Option (Grid 12) := box27702_4_gram74_run0Rows.map Grid.ofRows
private theorem box27702_4_gram74_run0_eq : (box27702_4_gram73_left.bind (run row27702Orientation.signs 32 0xb24042a7a291219092b69083b2638091a981b26191403210a4b8618461b384939083ba5380915341403121b0549063b9a9b8a3b898b364b391b380b3b49343b150b1b031)) = box27702_4_gram74_run0 := by decide +kernel

private def box27702_4_gram74_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram74_run0.bind (run row27702Orientation.signs 2 0xb24042a7))).map Grid.toRows)
private def box27702_4_gram74_run32 : Option (Grid 12) := box27702_4_gram74_run32Rows.map Grid.ofRows
private theorem box27702_4_gram74_run32_eq : (box27702_4_gram74_run0.bind (run row27702Orientation.signs 2 0xb24042a7)) = box27702_4_gram74_run32 := by decide +kernel

private theorem box27702_4_gram74_run : box27702_4_gram73_left.bind (run row27702Orientation.signs 34 0xb24042a7a291219092b69083b2638091a981b26191403210a4b8618461b384939083ba5380915341403121b0549063b9a9b8a3b898b364b391b380b3b49343b150b1b031) = box27702_4_gram74_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0xb24042a7a291219092b69083b2638091a981b26191403210a4b8618461b384939083ba5380915341403121b0549063b9a9b8a3b898b364b391b380b3b49343b150b1b031 box27702_4_gram74_run0_eq (box27702_4_gram74_run32_eq)

def box27702_4_gram74 : Tree 12 := .close 34 0xb24042a7a291219092b69083b2638091a981b26191403210a4b8618461b384939083ba5380915341403121b0549063b9a9b8a3b898b364b391b380b3b49343b150b1b031
private theorem box27702_4_gram74_checked : box27702_4_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram74_run (by decide +kernel)

private def box27702_4_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram73_right.bind (run row27702Orientation.signs 14 0x92b6b263321021b0b263321021b0b263321021b086b3b26363b998b3))).map Grid.toRows)
private def box27702_4_gram75_run0 : Option (Grid 12) := box27702_4_gram75_run0Rows.map Grid.ofRows
private theorem box27702_4_gram75_run0_eq : (box27702_4_gram73_right.bind (run row27702Orientation.signs 14 0x92b6b263321021b0b263321021b0b263321021b086b3b26363b998b3)) = box27702_4_gram75_run0 := by decide +kernel

private theorem box27702_4_gram75_run : box27702_4_gram73_right.bind (run row27702Orientation.signs 14 0x92b6b263321021b0b263321021b0b263321021b086b3b26363b998b3) = box27702_4_gram75_run0 :=
  box27702_4_gram75_run0_eq

private def box27702_4_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram75_run0 0 0 1 11 (115293258715784) false).map Grid.toRows)
private def box27702_4_gram75_left : Option (Grid 12) := box27702_4_gram75_leftRows.map Grid.ofRows
private theorem box27702_4_gram75_left_eq : splitChild? row27702Orientation.signs box27702_4_gram75_run0 0 0 1 11 (115293258715784) false = box27702_4_gram75_left := by decide +kernel

private def box27702_4_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram75_run0 0 0 1 11 (115293258715784) true).map Grid.toRows)
private def box27702_4_gram75_right : Option (Grid 12) := box27702_4_gram75_rightRows.map Grid.ofRows
private theorem box27702_4_gram75_right_eq : splitChild? row27702Orientation.signs box27702_4_gram75_run0 0 0 1 11 (115293258715784) true = box27702_4_gram75_right := by decide +kernel

private def box27702_4_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram75_left.bind (run row27702Orientation.signs 32 0x42a7a2b4ba84a274a472a2b1ba81a481ba2121b0b24042a781b38163a2b121b0ba8561b38563b263534142b03210a4b861b565b3849354b153b143b1b03121b0))).map Grid.toRows)
private def box27702_4_gram76_run0 : Option (Grid 12) := box27702_4_gram76_run0Rows.map Grid.ofRows
private theorem box27702_4_gram76_run0_eq : (box27702_4_gram75_left.bind (run row27702Orientation.signs 32 0x42a7a2b4ba84a274a472a2b1ba81a481ba2121b0b24042a781b38163a2b121b0ba8561b38563b263534142b03210a4b861b565b3849354b153b143b1b03121b0)) = box27702_4_gram76_run0 := by decide +kernel

private theorem box27702_4_gram76_run : box27702_4_gram75_left.bind (run row27702Orientation.signs 32 0x42a7a2b4ba84a274a472a2b1ba81a481ba2121b0b24042a781b38163a2b121b0ba8561b38563b263534142b03210a4b861b565b3849354b153b143b1b03121b0) = box27702_4_gram76_run0 :=
  box27702_4_gram76_run0_eq

def box27702_4_gram76 : Tree 12 := .close 32 0x42a7a2b4ba84a274a472a2b1ba81a481ba2121b0b24042a781b38163a2b121b0ba8561b38563b263534142b03210a4b861b565b3849354b153b143b1b03121b0
private theorem box27702_4_gram76_checked : box27702_4_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram75_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram76_run (by decide +kernel)

private def box27702_4_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram75_right.bind (run row27702Orientation.signs 15 0xb42042a7a291a98121b0a9b8a4b8a1b591b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_4_gram77_run0 : Option (Grid 12) := box27702_4_gram77_run0Rows.map Grid.ofRows
private theorem box27702_4_gram77_run0_eq : (box27702_4_gram75_right.bind (run row27702Orientation.signs 15 0xb42042a7a291a98121b0a9b8a4b8a1b591b3849384b143b1ba81b041b031)) = box27702_4_gram77_run0 := by decide +kernel

private theorem box27702_4_gram77_run : box27702_4_gram75_right.bind (run row27702Orientation.signs 15 0xb42042a7a291a98121b0a9b8a4b8a1b591b3849384b143b1ba81b041b031) = box27702_4_gram77_run0 :=
  box27702_4_gram77_run0_eq

def box27702_4_gram77 : Tree 12 := .close 15 0xb42042a7a291a98121b0a9b8a4b8a1b591b3849384b143b1ba81b041b031
private theorem box27702_4_gram77_checked : box27702_4_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram75_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram77_run (by decide +kernel)

def box27702_4_gram75 : Tree 12 := .split 14 0x92b6b263321021b0b263321021b0b263321021b086b3b26363b998b3 1 11 (115293258715784) box27702_4_gram76 box27702_4_gram77
private theorem box27702_4_gram75_checked : box27702_4_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram73_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram75_run box27702_4_gram75_left_eq box27702_4_gram75_right_eq box27702_4_gram76_checked box27702_4_gram77_checked

def box27702_4_gram73 : Tree 12 := .split 5 0x403184b154b143b1b031 3 11 (-85668808435019) box27702_4_gram74 box27702_4_gram75
private theorem box27702_4_gram73_checked : box27702_4_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram72_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram73_run box27702_4_gram73_left_eq box27702_4_gram73_right_eq box27702_4_gram74_checked box27702_4_gram75_checked

private def box27702_4_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram72_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b8a1b581b48493914398b143b1ba81b041b431b031))).map Grid.toRows)
private def box27702_4_gram78_run0 : Option (Grid 12) := box27702_4_gram78_run0Rows.map Grid.ofRows
private theorem box27702_4_gram78_run0_eq : (box27702_4_gram72_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b8a1b581b48493914398b143b1ba81b041b431b031)) = box27702_4_gram78_run0 := by decide +kernel

private theorem box27702_4_gram78_run : box27702_4_gram72_right.bind (run row27702Orientation.signs 17 0xb42042a7a291a98121b0a9b8a4b8a1b581b48493914398b143b1ba81b041b431b031) = box27702_4_gram78_run0 :=
  box27702_4_gram78_run0_eq

def box27702_4_gram78 : Tree 12 := .close 17 0xb42042a7a291a98121b0a9b8a4b8a1b581b48493914398b143b1ba81b041b431b031
private theorem box27702_4_gram78_checked : box27702_4_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram72_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram78_run (by decide +kernel)

def box27702_4_gram72 : Tree 12 := .split 3 0x549050b1b031 1 11 (125153185527314) box27702_4_gram73 box27702_4_gram78
private theorem box27702_4_gram72_checked : box27702_4_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram71_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram72_run box27702_4_gram72_left_eq box27702_4_gram72_right_eq box27702_4_gram73_checked box27702_4_gram78_checked

private def box27702_4_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram71_right.bind (run row27702Orientation.signs 4 0xb38686b998b363b8))).map Grid.toRows)
private def box27702_4_gram79_run0 : Option (Grid 12) := box27702_4_gram79_run0Rows.map Grid.ofRows
private theorem box27702_4_gram79_run0_eq : (box27702_4_gram71_right.bind (run row27702Orientation.signs 4 0xb38686b998b363b8)) = box27702_4_gram79_run0 := by decide +kernel

private theorem box27702_4_gram79_run : box27702_4_gram71_right.bind (run row27702Orientation.signs 4 0xb38686b998b363b8) = box27702_4_gram79_run0 :=
  box27702_4_gram79_run0_eq

private def box27702_4_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram79_run0 0 0 1 11 (125153185527314) false).map Grid.toRows)
private def box27702_4_gram79_left : Option (Grid 12) := box27702_4_gram79_leftRows.map Grid.ofRows
private theorem box27702_4_gram79_left_eq : splitChild? row27702Orientation.signs box27702_4_gram79_run0 0 0 1 11 (125153185527314) false = box27702_4_gram79_left := by decide +kernel

private def box27702_4_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram79_run0 0 0 1 11 (125153185527314) true).map Grid.toRows)
private def box27702_4_gram79_right : Option (Grid 12) := box27702_4_gram79_rightRows.map Grid.ofRows
private theorem box27702_4_gram79_right_eq : splitChild? row27702Orientation.signs box27702_4_gram79_run0 0 0 1 11 (125153185527314) true = box27702_4_gram79_right := by decide +kernel

private def box27702_4_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram79_left.bind (run row27702Orientation.signs 12 0x21b0b263321021b0b263321082b665b352b021b050b1b031))).map Grid.toRows)
private def box27702_4_gram80_run0 : Option (Grid 12) := box27702_4_gram80_run0Rows.map Grid.ofRows
private theorem box27702_4_gram80_run0_eq : (box27702_4_gram79_left.bind (run row27702Orientation.signs 12 0x21b0b263321021b0b263321082b665b352b021b050b1b031)) = box27702_4_gram80_run0 := by decide +kernel

private theorem box27702_4_gram80_run : box27702_4_gram79_left.bind (run row27702Orientation.signs 12 0x21b0b263321021b0b263321082b665b352b021b050b1b031) = box27702_4_gram80_run0 :=
  box27702_4_gram80_run0_eq

private def box27702_4_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram80_run0 0 0 3 11 (-61954907038530) false).map Grid.toRows)
private def box27702_4_gram80_left : Option (Grid 12) := box27702_4_gram80_leftRows.map Grid.ofRows
private theorem box27702_4_gram80_left_eq : splitChild? row27702Orientation.signs box27702_4_gram80_run0 0 0 3 11 (-61954907038530) false = box27702_4_gram80_left := by decide +kernel

private def box27702_4_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_4_gram80_run0 0 0 3 11 (-61954907038530) true).map Grid.toRows)
private def box27702_4_gram80_right : Option (Grid 12) := box27702_4_gram80_rightRows.map Grid.ofRows
private theorem box27702_4_gram80_right_eq : splitChild? row27702Orientation.signs box27702_4_gram80_run0 0 0 3 11 (-61954907038530) true = box27702_4_gram80_right := by decide +kernel

private def box27702_4_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram80_left.bind (run row27702Orientation.signs 32 0x4092904240314321429092402130321042a792b642b39083b263a4728091a481a281826132612130321061b842a742b3b2638163a2818261326121b03210a29561b3b2635263a2b152b1403121b086b963b9a9b8a4b892b661b5ba8598b365b391b380b384938563b26353b143b1b0313210))).map Grid.toRows)
private def box27702_4_gram81_run0 : Option (Grid 12) := box27702_4_gram81_run0Rows.map Grid.ofRows
private theorem box27702_4_gram81_run0_eq : (box27702_4_gram80_left.bind (run row27702Orientation.signs 32 0x4092904240314321429092402130321042a792b642b39083b263a4728091a481a281826132612130321061b842a742b3b2638163a2818261326121b03210a29561b3b2635263a2b152b1403121b086b963b9a9b8a4b892b661b5ba8598b365b391b380b384938563b26353b143b1b0313210)) = box27702_4_gram81_run0 := by decide +kernel

private def box27702_4_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram81_run0.bind (run row27702Orientation.signs 25 0x4092904240314321429092402130321042a792b642b39083b263a4728091a481a281826132612130321061b842a742b3b263))).map Grid.toRows)
private def box27702_4_gram81_run32 : Option (Grid 12) := box27702_4_gram81_run32Rows.map Grid.ofRows
private theorem box27702_4_gram81_run32_eq : (box27702_4_gram81_run0.bind (run row27702Orientation.signs 25 0x4092904240314321429092402130321042a792b642b39083b263a4728091a481a281826132612130321061b842a742b3b263)) = box27702_4_gram81_run32 := by decide +kernel

private theorem box27702_4_gram81_run : box27702_4_gram80_left.bind (run row27702Orientation.signs 57 0x4092904240314321429092402130321042a792b642b39083b263a4728091a481a281826132612130321061b842a742b3b2638163a2818261326121b03210a29561b3b2635263a2b152b1403121b086b963b9a9b8a4b892b661b5ba8598b365b391b380b384938563b26353b143b1b0313210) = box27702_4_gram81_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0x4092904240314321429092402130321042a792b642b39083b263a4728091a481a281826132612130321061b842a742b3b2638163a2818261326121b03210a29561b3b2635263a2b152b1403121b086b963b9a9b8a4b892b661b5ba8598b365b391b380b384938563b26353b143b1b0313210 box27702_4_gram81_run0_eq (box27702_4_gram81_run32_eq)

def box27702_4_gram81 : Tree 12 := .close 57 0x4092904240314321429092402130321042a792b642b39083b263a4728091a481a281826132612130321061b842a742b3b2638163a2818261326121b03210a29561b3b2635263a2b152b1403121b086b963b9a9b8a4b892b661b5ba8598b365b391b380b384938563b26353b143b1b0313210
private theorem box27702_4_gram81_checked : box27702_4_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram80_left = true :=
  Tree.checkToFrom_close_eq box27702_4_gram81_run (by decide +kernel)

private def box27702_4_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram80_right.bind (run row27702Orientation.signs 1 0x98b3))).map Grid.toRows)
private def box27702_4_gram82_run0 : Option (Grid 12) := box27702_4_gram82_run0Rows.map Grid.ofRows
private theorem box27702_4_gram82_run0_eq : (box27702_4_gram80_right.bind (run row27702Orientation.signs 1 0x98b3)) = box27702_4_gram82_run0 := by decide +kernel

private theorem box27702_4_gram82_run : box27702_4_gram80_right.bind (run row27702Orientation.signs 1 0x98b3) = box27702_4_gram82_run0 :=
  box27702_4_gram82_run0_eq

def box27702_4_gram82 : Tree 12 := .close 1 0x98b3
private theorem box27702_4_gram82_checked : box27702_4_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram80_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram82_run (by decide +kernel)

def box27702_4_gram80 : Tree 12 := .split 12 0x21b0b263321021b0b263321082b665b352b021b050b1b031 3 11 (-61954907038530) box27702_4_gram81 box27702_4_gram82
private theorem box27702_4_gram80_checked : box27702_4_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram79_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram80_run box27702_4_gram80_left_eq box27702_4_gram80_right_eq box27702_4_gram81_checked box27702_4_gram82_checked

private def box27702_4_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram79_right.bind (run row27702Orientation.signs 32 0x4290924042a792b69083a28142b021b0b240824042a7b263a2918091a981826121b0321092b682b681b4b263b261403121b0a9b8a4b861b8a1b5618464b391b380b3849384b143b1ba81b041b031))).map Grid.toRows)
private def box27702_4_gram83_run0 : Option (Grid 12) := box27702_4_gram83_run0Rows.map Grid.ofRows
private theorem box27702_4_gram83_run0_eq : (box27702_4_gram79_right.bind (run row27702Orientation.signs 32 0x4290924042a792b69083a28142b021b0b240824042a7b263a2918091a981826121b0321092b682b681b4b263b261403121b0a9b8a4b861b8a1b5618464b391b380b3849384b143b1ba81b041b031)) = box27702_4_gram83_run0 := by decide +kernel

private def box27702_4_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram83_run0.bind (run row27702Orientation.signs 7 0x4290924042a792b69083a28142b0))).map Grid.toRows)
private def box27702_4_gram83_run32 : Option (Grid 12) := box27702_4_gram83_run32Rows.map Grid.ofRows
private theorem box27702_4_gram83_run32_eq : (box27702_4_gram83_run0.bind (run row27702Orientation.signs 7 0x4290924042a792b69083a28142b0)) = box27702_4_gram83_run32 := by decide +kernel

private theorem box27702_4_gram83_run : box27702_4_gram79_right.bind (run row27702Orientation.signs 39 0x4290924042a792b69083a28142b021b0b240824042a7b263a2918091a981826121b0321092b682b681b4b263b261403121b0a9b8a4b861b8a1b5618464b391b380b3849384b143b1ba81b041b031) = box27702_4_gram83_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0x4290924042a792b69083a28142b021b0b240824042a7b263a2918091a981826121b0321092b682b681b4b263b261403121b0a9b8a4b861b8a1b5618464b391b380b3849384b143b1ba81b041b031 box27702_4_gram83_run0_eq (box27702_4_gram83_run32_eq)

def box27702_4_gram83 : Tree 12 := .close 39 0x4290924042a792b69083a28142b021b0b240824042a7b263a2918091a981826121b0321092b682b681b4b263b261403121b0a9b8a4b861b8a1b5618464b391b380b3849384b143b1ba81b041b031
private theorem box27702_4_gram83_checked : box27702_4_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram79_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram83_run (by decide +kernel)

def box27702_4_gram79 : Tree 12 := .split 4 0xb38686b998b363b8 1 11 (125153185527314) box27702_4_gram80 box27702_4_gram83
private theorem box27702_4_gram79_checked : box27702_4_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram71_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram79_run box27702_4_gram79_left_eq box27702_4_gram79_right_eq box27702_4_gram80_checked box27702_4_gram83_checked

def box27702_4_gram71 : Tree 12 := .split 0 0x0 3 11 (-71992112516847) box27702_4_gram72 box27702_4_gram79
private theorem box27702_4_gram71_checked : box27702_4_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram70_left = true :=
  Tree.checkToFrom_split_eq box27702_4_gram71_run box27702_4_gram71_left_eq box27702_4_gram71_right_eq box27702_4_gram72_checked box27702_4_gram79_checked

private def box27702_4_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_4_gram70_right.bind (run row27702Orientation.signs 4 0x984398b184b143b1))).map Grid.toRows)
private def box27702_4_gram84_run0 : Option (Grid 12) := box27702_4_gram84_run0Rows.map Grid.ofRows
private theorem box27702_4_gram84_run0_eq : (box27702_4_gram70_right.bind (run row27702Orientation.signs 4 0x984398b184b143b1)) = box27702_4_gram84_run0 := by decide +kernel

private theorem box27702_4_gram84_run : box27702_4_gram70_right.bind (run row27702Orientation.signs 4 0x984398b184b143b1) = box27702_4_gram84_run0 :=
  box27702_4_gram84_run0_eq

def box27702_4_gram84 : Tree 12 := .close 4 0x984398b184b143b1
private theorem box27702_4_gram84_checked : box27702_4_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_4_gram84_run (by decide +kernel)

def box27702_4_gram70 : Tree 12 := .split 1 0xb386 1 11 (144873039150375) box27702_4_gram71 box27702_4_gram84
private theorem box27702_4_gram70_checked : box27702_4_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram70_run box27702_4_gram70_left_eq box27702_4_gram70_right_eq box27702_4_gram71_checked box27702_4_gram84_checked

def box27702_4_gram68 : Tree 12 := .split 4 0xa1b5ba81b351b041 3 11 (-99345504353191) box27702_4_gram69 box27702_4_gram70
theorem box27702_4_gram68_checked : box27702_4_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_4_gram0_right = true :=
  Tree.checkToFrom_split_eq box27702_4_gram68_run box27702_4_gram68_left_eq box27702_4_gram68_right_eq box27702_4_gram69_checked box27702_4_gram70_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
