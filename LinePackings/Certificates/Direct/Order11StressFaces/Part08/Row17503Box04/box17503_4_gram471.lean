module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box04.Bounds

/-! # Gram checks for row 17503 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_4_gram471_run : box17503_4_gram470_left.bind (run row17503Orientation.signs 0 0x0) = box17503_4_gram470_left :=
  run_from_zero row17503Orientation.signs 0 box17503_4_gram470_left

private def box17503_4_gram471_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram470_left 0 0 1 8 (121934801418028) false).map Grid.toRows)
private def box17503_4_gram471_left : Option (Grid 11) := box17503_4_gram471_leftRows.map Grid.ofRows
private theorem box17503_4_gram471_left_eq : splitChild? row17503Orientation.signs box17503_4_gram470_left 0 0 1 8 (121934801418028) false = box17503_4_gram471_left := by decide +kernel

private def box17503_4_gram471_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram470_left 0 0 1 8 (121934801418028) true).map Grid.toRows)
private def box17503_4_gram471_right : Option (Grid 11) := box17503_4_gram471_rightRows.map Grid.ofRows
private theorem box17503_4_gram471_right_eq : splitChild? row17503Orientation.signs box17503_4_gram470_left 0 0 1 8 (121934801418028) true = box17503_4_gram471_right := by decide +kernel

private def box17503_4_gram472_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram471_left.bind (run row17503Orientation.signs 7 0x518353a8a08384a1a38187318031))).map Grid.toRows)
private def box17503_4_gram472_run0 : Option (Grid 11) := box17503_4_gram472_run0Rows.map Grid.ofRows
private theorem box17503_4_gram472_run0_eq : (box17503_4_gram471_left.bind (run row17503Orientation.signs 7 0x518353a8a08384a1a38187318031)) = box17503_4_gram472_run0 := by decide +kernel

private theorem box17503_4_gram472_run : box17503_4_gram471_left.bind (run row17503Orientation.signs 7 0x518353a8a08384a1a38187318031) = box17503_4_gram472_run0 :=
  box17503_4_gram472_run0_eq

private def box17503_4_gram472_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram472_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram472_left : Option (Grid 11) := box17503_4_gram472_leftRows.map Grid.ofRows
private theorem box17503_4_gram472_left_eq : splitChild? row17503Orientation.signs box17503_4_gram472_run0 0 0 1 10 (106655564436005) false = box17503_4_gram472_left := by decide +kernel

private def box17503_4_gram472_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram472_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram472_right : Option (Grid 11) := box17503_4_gram472_rightRows.map Grid.ofRows
private theorem box17503_4_gram472_right_eq : splitChild? row17503Orientation.signs box17503_4_gram472_run0 0 0 1 10 (106655564436005) true = box17503_4_gram472_right := by decide +kernel

private def box17503_4_gram473_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram472_left.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4918487a175a174a174814381408184a075a851a887a384a1a381a0814081a371))).map Grid.toRows)
private def box17503_4_gram473_run0 : Option (Grid 11) := box17503_4_gram473_run0Rows.map Grid.ofRows
private theorem box17503_4_gram473_run0_eq : (box17503_4_gram472_left.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4918487a175a174a174814381408184a075a851a887a384a1a381a0814081a371)) = box17503_4_gram473_run0 := by decide +kernel

private def box17503_4_gram473_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram473_run0.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4918487a175a174a174814381408184a0))).map Grid.toRows)
private def box17503_4_gram473_run8 : Option (Grid 11) := box17503_4_gram473_run8Rows.map Grid.ofRows
private theorem box17503_4_gram473_run8_eq : (box17503_4_gram473_run0.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4918487a175a174a174814381408184a0)) = box17503_4_gram473_run8 := by decide +kernel

private def box17503_4_gram473_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram473_run8.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4))).map Grid.toRows)
private def box17503_4_gram473_run16 : Option (Grid 11) := box17503_4_gram473_run16Rows.map Grid.ofRows
private theorem box17503_4_gram473_run16_eq : (box17503_4_gram473_run8.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4)) = box17503_4_gram473_run16 := by decide +kernel

private def box17503_4_gram473_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram473_run16.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187))).map Grid.toRows)
private def box17503_4_gram473_run24 : Option (Grid 11) := box17503_4_gram473_run24Rows.map Grid.ofRows
private theorem box17503_4_gram473_run24_eq : (box17503_4_gram473_run16.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187)) = box17503_4_gram473_run24 := by decide +kernel

private def box17503_4_gram473_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram473_run24.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296))).map Grid.toRows)
private def box17503_4_gram473_run32 : Option (Grid 11) := box17503_4_gram473_run32Rows.map Grid.ofRows
private theorem box17503_4_gram473_run32_eq : (box17503_4_gram473_run24.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296)) = box17503_4_gram473_run32 := by decide +kernel

private def box17503_4_gram473_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram473_run32.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a251425197212180))).map Grid.toRows)
private def box17503_4_gram473_run40 : Option (Grid 11) := box17503_4_gram473_run40Rows.map Grid.ofRows
private theorem box17503_4_gram473_run40_eq : (box17503_4_gram473_run32.bind (run row17503Orientation.signs 8 0x92767285924392a182a14281a251425197212180)) = box17503_4_gram473_run40 := by decide +kernel

private def box17503_4_gram473_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram473_run40.bind (run row17503Orientation.signs 2 0x92767285))).map Grid.toRows)
private def box17503_4_gram473_run48 : Option (Grid 11) := box17503_4_gram473_run48Rows.map Grid.ofRows
private theorem box17503_4_gram473_run48_eq : (box17503_4_gram473_run40.bind (run row17503Orientation.signs 2 0x92767285)) = box17503_4_gram473_run48 := by decide +kernel

private theorem box17503_4_gram473_run : box17503_4_gram472_left.bind (run row17503Orientation.signs 50 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4918487a175a174a174814381408184a075a851a887a384a1a381a0814081a371) = box17503_4_gram473_run48 :=
  run_from_eq row17503Orientation.signs 8 42 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4918487a175a174a174814381408184a075a851a887a384a1a381a0814081a371 box17503_4_gram473_run0_eq (run_from_eq row17503Orientation.signs 8 34 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4918487a175a174a174814381408184a0 box17503_4_gram473_run8_eq (run_from_eq row17503Orientation.signs 8 26 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4 box17503_4_gram473_run16_eq (run_from_eq row17503Orientation.signs 8 18 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187 box17503_4_gram473_run24_eq (run_from_eq row17503Orientation.signs 8 10 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296 box17503_4_gram473_run32_eq (run_from_eq row17503Orientation.signs 8 2 0x92767285924392a182a14281a251425197212180 box17503_4_gram473_run40_eq (box17503_4_gram473_run48_eq))))))

def box17503_4_gram473 : Tree 11 := .close 50 0x92767285924392a182a14281a25142519721218082402130429692767251324051874296927675a1978193817251425164a75187918475a154a1a981873184a0518771a4918487a175a174a174814381408184a075a851a887a384a1a381a0814081a371
private theorem box17503_4_gram473_checked : box17503_4_gram473.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram472_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram473_run (by decide +kernel)

private def box17503_4_gram474_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram472_right.bind (run row17503Orientation.signs 8 0x51834081904184a053a884a1a0814081a371))).map Grid.toRows)
private def box17503_4_gram474_run0 : Option (Grid 11) := box17503_4_gram474_run0Rows.map Grid.ofRows
private theorem box17503_4_gram474_run0_eq : (box17503_4_gram472_right.bind (run row17503Orientation.signs 8 0x51834081904184a053a884a1a0814081a371)) = box17503_4_gram474_run0 := by decide +kernel

private def box17503_4_gram474_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram474_run0.bind (run row17503Orientation.signs 1 0x5183))).map Grid.toRows)
private def box17503_4_gram474_run8 : Option (Grid 11) := box17503_4_gram474_run8Rows.map Grid.ofRows
private theorem box17503_4_gram474_run8_eq : (box17503_4_gram474_run0.bind (run row17503Orientation.signs 1 0x5183)) = box17503_4_gram474_run8 := by decide +kernel

private theorem box17503_4_gram474_run : box17503_4_gram472_right.bind (run row17503Orientation.signs 9 0x51834081904184a053a884a1a0814081a371) = box17503_4_gram474_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x51834081904184a053a884a1a0814081a371 box17503_4_gram474_run0_eq (box17503_4_gram474_run8_eq)

private def box17503_4_gram474_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram474_run8 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram474_left : Option (Grid 11) := box17503_4_gram474_leftRows.map Grid.ofRows
private theorem box17503_4_gram474_left_eq : splitChild? row17503Orientation.signs box17503_4_gram474_run8 0 0 8 10 (-132287420100098) false = box17503_4_gram474_left := by decide +kernel

private def box17503_4_gram474_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram474_run8 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram474_right : Option (Grid 11) := box17503_4_gram474_rightRows.map Grid.ofRows
private theorem box17503_4_gram474_right_eq : splitChild? row17503Orientation.signs box17503_4_gram474_run8 0 0 8 10 (-132287420100098) true = box17503_4_gram474_right := by decide +kernel

private def box17503_4_gram475_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram474_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a285918475a192a182a197818271a25184a0a980218075a851a882a571a4918487a174a17481a08184a0))).map Grid.toRows)
private def box17503_4_gram475_run0 : Option (Grid 11) := box17503_4_gram475_run0Rows.map Grid.ofRows
private theorem box17503_4_gram475_run0_eq : (box17503_4_gram474_left.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a285918475a192a182a197818271a25184a0a980218075a851a882a571a4918487a174a17481a08184a0)) = box17503_4_gram475_run0 := by decide +kernel

private def box17503_4_gram475_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram475_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a285918475a192a182a197818271a25184a0a980218075a851a8))).map Grid.toRows)
private def box17503_4_gram475_run8 : Option (Grid 11) := box17503_4_gram475_run8Rows.map Grid.ofRows
private theorem box17503_4_gram475_run8_eq : (box17503_4_gram475_run0.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a285918475a192a182a197818271a25184a0a980218075a851a8)) = box17503_4_gram475_run8 := by decide +kernel

private def box17503_4_gram475_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram475_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a285918475a192a182a1))).map Grid.toRows)
private def box17503_4_gram475_run16 : Option (Grid 11) := box17503_4_gram475_run16Rows.map Grid.ofRows
private theorem box17503_4_gram475_run16_eq : (box17503_4_gram475_run8.bind (run row17503Orientation.signs 8 0x219882a721a77296927672a5a285918475a192a182a1)) = box17503_4_gram475_run16 := by decide +kernel

private def box17503_4_gram475_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram475_run16.bind (run row17503Orientation.signs 3 0x219882a721a7))).map Grid.toRows)
private def box17503_4_gram475_run24 : Option (Grid 11) := box17503_4_gram475_run24Rows.map Grid.ofRows
private theorem box17503_4_gram475_run24_eq : (box17503_4_gram475_run16.bind (run row17503Orientation.signs 3 0x219882a721a7)) = box17503_4_gram475_run24 := by decide +kernel

private theorem box17503_4_gram475_run : box17503_4_gram474_left.bind (run row17503Orientation.signs 27 0x219882a721a77296927672a5a285918475a192a182a197818271a25184a0a980218075a851a882a571a4918487a174a17481a08184a0) = box17503_4_gram475_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x219882a721a77296927672a5a285918475a192a182a197818271a25184a0a980218075a851a882a571a4918487a174a17481a08184a0 box17503_4_gram475_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x219882a721a77296927672a5a285918475a192a182a197818271a25184a0a980218075a851a8 box17503_4_gram475_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x219882a721a77296927672a5a285918475a192a182a1 box17503_4_gram475_run16_eq (box17503_4_gram475_run24_eq)))

def box17503_4_gram475 : Tree 11 := .close 27 0x219882a721a77296927672a5a285918475a192a182a197818271a25184a0a980218075a851a882a571a4918487a174a17481a08184a0
private theorem box17503_4_gram475_checked : box17503_4_gram475.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram474_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram475_run (by decide +kernel)

private def box17503_4_gram476_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram474_right.bind (run row17503Orientation.signs 8 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081a2517251904184a0215075a853a851a850a89184718387a184a1a081408184a0))).map Grid.toRows)
private def box17503_4_gram476_run0 : Option (Grid 11) := box17503_4_gram476_run0Rows.map Grid.ofRows
private theorem box17503_4_gram476_run0_eq : (box17503_4_gram474_right.bind (run row17503Orientation.signs 8 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081a2517251904184a0215075a853a851a850a89184718387a184a1a081408184a0)) = box17503_4_gram476_run0 := by decide +kernel

private def box17503_4_gram476_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram476_run0.bind (run row17503Orientation.signs 8 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081a2517251904184a0215075a853a851a8))).map Grid.toRows)
private def box17503_4_gram476_run8 : Option (Grid 11) := box17503_4_gram476_run8Rows.map Grid.ofRows
private theorem box17503_4_gram476_run8_eq : (box17503_4_gram476_run0.bind (run row17503Orientation.signs 8 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081a2517251904184a0215075a853a851a8)) = box17503_4_gram476_run8 := by decide +kernel

private def box17503_4_gram476_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram476_run8.bind (run row17503Orientation.signs 8 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081))).map Grid.toRows)
private def box17503_4_gram476_run16 : Option (Grid 11) := box17503_4_gram476_run16Rows.map Grid.ofRows
private theorem box17503_4_gram476_run16_eq : (box17503_4_gram476_run8.bind (run row17503Orientation.signs 8 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081)) = box17503_4_gram476_run16 := by decide +kernel

private def box17503_4_gram476_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram476_run16.bind (run row17503Orientation.signs 8 0x907660949084905292a1a98184a0648070a89276))).map Grid.toRows)
private def box17503_4_gram476_run24 : Option (Grid 11) := box17503_4_gram476_run24Rows.map Grid.ofRows
private theorem box17503_4_gram476_run24_eq : (box17503_4_gram476_run16.bind (run row17503Orientation.signs 8 0x907660949084905292a1a98184a0648070a89276)) = box17503_4_gram476_run24 := by decide +kernel

private def box17503_4_gram476_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram476_run24.bind (run row17503Orientation.signs 2 0x90766094))).map Grid.toRows)
private def box17503_4_gram476_run32 : Option (Grid 11) := box17503_4_gram476_run32Rows.map Grid.ofRows
private theorem box17503_4_gram476_run32_eq : (box17503_4_gram476_run24.bind (run row17503Orientation.signs 2 0x90766094)) = box17503_4_gram476_run32 := by decide +kernel

private theorem box17503_4_gram476_run : box17503_4_gram474_right.bind (run row17503Orientation.signs 34 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081a2517251904184a0215075a853a851a850a89184718387a184a1a081408184a0) = box17503_4_gram476_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081a2517251904184a0215075a853a851a850a89184718387a184a1a081408184a0 box17503_4_gram476_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081a2517251904184a0215075a853a851a8 box17503_4_gram476_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081 box17503_4_gram476_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x907660949084905292a1a98184a0648070a89276 box17503_4_gram476_run24_eq (box17503_4_gram476_run32_eq))))

def box17503_4_gram476 : Tree 11 := .close 34 0x907660949084905292a1a98184a0648070a8927691849543605254a19781938143814081a2517251904184a0215075a853a851a850a89184718387a184a1a081408184a0
private theorem box17503_4_gram476_checked : box17503_4_gram476.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram474_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram476_run (by decide +kernel)

def box17503_4_gram474 : Tree 11 := .split 9 0x51834081904184a053a884a1a0814081a371 8 10 (-132287420100098) box17503_4_gram475 box17503_4_gram476
private theorem box17503_4_gram474_checked : box17503_4_gram474.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram472_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram474_run box17503_4_gram474_left_eq box17503_4_gram474_right_eq box17503_4_gram475_checked box17503_4_gram476_checked

def box17503_4_gram472 : Tree 11 := .split 7 0x518353a8a08384a1a38187318031 1 10 (106655564436005) box17503_4_gram473 box17503_4_gram474
private theorem box17503_4_gram472_checked : box17503_4_gram472.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram471_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram472_run box17503_4_gram472_left_eq box17503_4_gram472_right_eq box17503_4_gram473_checked box17503_4_gram474_checked

private def box17503_4_gram477_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram471_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_4_gram477_run0 : Option (Grid 11) := box17503_4_gram477_run0Rows.map Grid.ofRows
private theorem box17503_4_gram477_run0_eq : (box17503_4_gram471_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_4_gram477_run0 := by decide +kernel

private theorem box17503_4_gram477_run : box17503_4_gram471_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_4_gram477_run0 :=
  box17503_4_gram477_run0_eq

private def box17503_4_gram477_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram477_run0 0 0 1 10 (106655564436005) false).map Grid.toRows)
private def box17503_4_gram477_left : Option (Grid 11) := box17503_4_gram477_leftRows.map Grid.ofRows
private theorem box17503_4_gram477_left_eq : splitChild? row17503Orientation.signs box17503_4_gram477_run0 0 0 1 10 (106655564436005) false = box17503_4_gram477_left := by decide +kernel

private def box17503_4_gram477_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram477_run0 0 0 1 10 (106655564436005) true).map Grid.toRows)
private def box17503_4_gram477_right : Option (Grid 11) := box17503_4_gram477_rightRows.map Grid.ofRows
private theorem box17503_4_gram477_right_eq : splitChild? row17503Orientation.signs box17503_4_gram477_run0 0 0 1 10 (106655564436005) true = box17503_4_gram477_right := by decide +kernel

private def box17503_4_gram478_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram477_left.bind (run row17503Orientation.signs 4 0xa041408184a1a371))).map Grid.toRows)
private def box17503_4_gram478_run0 : Option (Grid 11) := box17503_4_gram478_run0Rows.map Grid.ofRows
private theorem box17503_4_gram478_run0_eq : (box17503_4_gram477_left.bind (run row17503Orientation.signs 4 0xa041408184a1a371)) = box17503_4_gram478_run0 := by decide +kernel

private theorem box17503_4_gram478_run : box17503_4_gram477_left.bind (run row17503Orientation.signs 4 0xa041408184a1a371) = box17503_4_gram478_run0 :=
  box17503_4_gram478_run0_eq

private def box17503_4_gram478_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram478_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram478_left : Option (Grid 11) := box17503_4_gram478_leftRows.map Grid.ofRows
private theorem box17503_4_gram478_left_eq : splitChild? row17503Orientation.signs box17503_4_gram478_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram478_left := by decide +kernel

private def box17503_4_gram478_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram478_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram478_right : Option (Grid 11) := box17503_4_gram478_rightRows.map Grid.ofRows
private theorem box17503_4_gram478_right_eq : splitChild? row17503Orientation.signs box17503_4_gram478_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram478_right := by decide +kernel

private def box17503_4_gram479_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram478_left.bind (run row17503Orientation.signs 8 0x725187a175a171a4875375a174a151a89083745375a154a193814381512075a853a891a851a850a882a584a1a381a081))).map Grid.toRows)
private def box17503_4_gram479_run0 : Option (Grid 11) := box17503_4_gram479_run0Rows.map Grid.ofRows
private theorem box17503_4_gram479_run0_eq : (box17503_4_gram478_left.bind (run row17503Orientation.signs 8 0x725187a175a171a4875375a174a151a89083745375a154a193814381512075a853a891a851a850a882a584a1a381a081)) = box17503_4_gram479_run0 := by decide +kernel

private def box17503_4_gram479_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram479_run0.bind (run row17503Orientation.signs 8 0x725187a175a171a4875375a174a151a89083745375a154a193814381512075a8))).map Grid.toRows)
private def box17503_4_gram479_run8 : Option (Grid 11) := box17503_4_gram479_run8Rows.map Grid.ofRows
private theorem box17503_4_gram479_run8_eq : (box17503_4_gram479_run0.bind (run row17503Orientation.signs 8 0x725187a175a171a4875375a174a151a89083745375a154a193814381512075a8)) = box17503_4_gram479_run8 := by decide +kernel

private def box17503_4_gram479_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram479_run8.bind (run row17503Orientation.signs 8 0x725187a175a171a4875375a174a151a8))).map Grid.toRows)
private def box17503_4_gram479_run16 : Option (Grid 11) := box17503_4_gram479_run16Rows.map Grid.ofRows
private theorem box17503_4_gram479_run16_eq : (box17503_4_gram479_run8.bind (run row17503Orientation.signs 8 0x725187a175a171a4875375a174a151a8)) = box17503_4_gram479_run16 := by decide +kernel

private theorem box17503_4_gram479_run : box17503_4_gram478_left.bind (run row17503Orientation.signs 24 0x725187a175a171a4875375a174a151a89083745375a154a193814381512075a853a891a851a850a882a584a1a381a081) = box17503_4_gram479_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x725187a175a171a4875375a174a151a89083745375a154a193814381512075a853a891a851a850a882a584a1a381a081 box17503_4_gram479_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x725187a175a171a4875375a174a151a89083745375a154a193814381512075a8 box17503_4_gram479_run8_eq (box17503_4_gram479_run16_eq))

private def box17503_4_gram479_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram479_run16 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram479_left : Option (Grid 11) := box17503_4_gram479_leftRows.map Grid.ofRows
private theorem box17503_4_gram479_left_eq : splitChild? row17503Orientation.signs box17503_4_gram479_run16 0 0 1 8 (134340177725078) false = box17503_4_gram479_left := by decide +kernel

private def box17503_4_gram479_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram479_run16 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram479_right : Option (Grid 11) := box17503_4_gram479_rightRows.map Grid.ofRows
private theorem box17503_4_gram479_right_eq : splitChild? row17503Orientation.signs box17503_4_gram479_run16 0 0 1 8 (134340177725078) true = box17503_4_gram479_right := by decide +kernel

private def box17503_4_gram480_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram479_left.bind (run row17503Orientation.signs 8 0x9082905292a182a1a9819081a25190312180215051a89276918484a1978187318031))).map Grid.toRows)
private def box17503_4_gram480_run0 : Option (Grid 11) := box17503_4_gram480_run0Rows.map Grid.ofRows
private theorem box17503_4_gram480_run0_eq : (box17503_4_gram479_left.bind (run row17503Orientation.signs 8 0x9082905292a182a1a9819081a25190312180215051a89276918484a1978187318031)) = box17503_4_gram480_run0 := by decide +kernel

private def box17503_4_gram480_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram480_run0.bind (run row17503Orientation.signs 8 0x9082905292a182a1a9819081a25190312180))).map Grid.toRows)
private def box17503_4_gram480_run8 : Option (Grid 11) := box17503_4_gram480_run8Rows.map Grid.ofRows
private theorem box17503_4_gram480_run8_eq : (box17503_4_gram480_run0.bind (run row17503Orientation.signs 8 0x9082905292a182a1a9819081a25190312180)) = box17503_4_gram480_run8 := by decide +kernel

private def box17503_4_gram480_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram480_run8.bind (run row17503Orientation.signs 1 0x9082))).map Grid.toRows)
private def box17503_4_gram480_run16 : Option (Grid 11) := box17503_4_gram480_run16Rows.map Grid.ofRows
private theorem box17503_4_gram480_run16_eq : (box17503_4_gram480_run8.bind (run row17503Orientation.signs 1 0x9082)) = box17503_4_gram480_run16 := by decide +kernel

private theorem box17503_4_gram480_run : box17503_4_gram479_left.bind (run row17503Orientation.signs 17 0x9082905292a182a1a9819081a25190312180215051a89276918484a1978187318031) = box17503_4_gram480_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x9082905292a182a1a9819081a25190312180215051a89276918484a1978187318031 box17503_4_gram480_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x9082905292a182a1a9819081a25190312180 box17503_4_gram480_run8_eq (box17503_4_gram480_run16_eq))

def box17503_4_gram480 : Tree 11 := .close 17 0x9082905292a182a1a9819081a25190312180215051a89276918484a1978187318031
private theorem box17503_4_gram480_checked : box17503_4_gram480.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram479_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram480_run (by decide +kernel)

private def box17503_4_gram481_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram479_right.bind (run row17503Orientation.signs 8 0x80929082905292a1a25182a0a9802180215051a850a89276908484a190a1a9819781a08187318031))).map Grid.toRows)
private def box17503_4_gram481_run0 : Option (Grid 11) := box17503_4_gram481_run0Rows.map Grid.ofRows
private theorem box17503_4_gram481_run0_eq : (box17503_4_gram479_right.bind (run row17503Orientation.signs 8 0x80929082905292a1a25182a0a9802180215051a850a89276908484a190a1a9819781a08187318031)) = box17503_4_gram481_run0 := by decide +kernel

private def box17503_4_gram481_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram481_run0.bind (run row17503Orientation.signs 8 0x80929082905292a1a25182a0a9802180215051a850a89276))).map Grid.toRows)
private def box17503_4_gram481_run8 : Option (Grid 11) := box17503_4_gram481_run8Rows.map Grid.ofRows
private theorem box17503_4_gram481_run8_eq : (box17503_4_gram481_run0.bind (run row17503Orientation.signs 8 0x80929082905292a1a25182a0a9802180215051a850a89276)) = box17503_4_gram481_run8 := by decide +kernel

private def box17503_4_gram481_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram481_run8.bind (run row17503Orientation.signs 4 0x80929082905292a1))).map Grid.toRows)
private def box17503_4_gram481_run16 : Option (Grid 11) := box17503_4_gram481_run16Rows.map Grid.ofRows
private theorem box17503_4_gram481_run16_eq : (box17503_4_gram481_run8.bind (run row17503Orientation.signs 4 0x80929082905292a1)) = box17503_4_gram481_run16 := by decide +kernel

private theorem box17503_4_gram481_run : box17503_4_gram479_right.bind (run row17503Orientation.signs 20 0x80929082905292a1a25182a0a9802180215051a850a89276908484a190a1a9819781a08187318031) = box17503_4_gram481_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x80929082905292a1a25182a0a9802180215051a850a89276908484a190a1a9819781a08187318031 box17503_4_gram481_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x80929082905292a1a25182a0a9802180215051a850a89276 box17503_4_gram481_run8_eq (box17503_4_gram481_run16_eq))

def box17503_4_gram481 : Tree 11 := .close 20 0x80929082905292a1a25182a0a9802180215051a850a89276908484a190a1a9819781a08187318031
private theorem box17503_4_gram481_checked : box17503_4_gram481.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram479_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram481_run (by decide +kernel)

def box17503_4_gram479 : Tree 11 := .split 24 0x725187a175a171a4875375a174a151a89083745375a154a193814381512075a853a891a851a850a882a584a1a381a081 1 8 (134340177725078) box17503_4_gram480 box17503_4_gram481
private theorem box17503_4_gram479_checked : box17503_4_gram479.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram478_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram479_run box17503_4_gram479_left_eq box17503_4_gram479_right_eq box17503_4_gram480_checked box17503_4_gram481_checked

private def box17503_4_gram482_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram478_right.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a84298927672a5a28575a19781a37182a0a98071a487a174a17481a2519041215051a850a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_4_gram482_run0 : Option (Grid 11) := box17503_4_gram482_run0Rows.map Grid.ofRows
private theorem box17503_4_gram482_run0_eq : (box17503_4_gram478_right.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a84298927672a5a28575a19781a37182a0a98071a487a174a17481a2519041215051a850a8918487a384a1a381a081)) = box17503_4_gram482_run0 := by decide +kernel

private def box17503_4_gram482_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram482_run0.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a84298927672a5a28575a19781a37182a0a98071a487a174a17481a2519041))).map Grid.toRows)
private def box17503_4_gram482_run8 : Option (Grid 11) := box17503_4_gram482_run8Rows.map Grid.ofRows
private theorem box17503_4_gram482_run8_eq : (box17503_4_gram482_run0.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a84298927672a5a28575a19781a37182a0a98071a487a174a17481a2519041)) = box17503_4_gram482_run8 := by decide +kernel

private def box17503_4_gram482_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram482_run8.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a84298927672a5a28575a19781a371))).map Grid.toRows)
private def box17503_4_gram482_run16 : Option (Grid 11) := box17503_4_gram482_run16Rows.map Grid.ofRows
private theorem box17503_4_gram482_run16_eq : (box17503_4_gram482_run8.bind (run row17503Orientation.signs 8 0xa24142a02130321021a932a84298927672a5a28575a19781a371)) = box17503_4_gram482_run16 := by decide +kernel

private def box17503_4_gram482_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram482_run16.bind (run row17503Orientation.signs 5 0xa24142a02130321021a9))).map Grid.toRows)
private def box17503_4_gram482_run24 : Option (Grid 11) := box17503_4_gram482_run24Rows.map Grid.ofRows
private theorem box17503_4_gram482_run24_eq : (box17503_4_gram482_run16.bind (run row17503Orientation.signs 5 0xa24142a02130321021a9)) = box17503_4_gram482_run24 := by decide +kernel

private theorem box17503_4_gram482_run : box17503_4_gram478_right.bind (run row17503Orientation.signs 29 0xa24142a02130321021a932a84298927672a5a28575a19781a37182a0a98071a487a174a17481a2519041215051a850a8918487a384a1a381a081) = box17503_4_gram482_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa24142a02130321021a932a84298927672a5a28575a19781a37182a0a98071a487a174a17481a2519041215051a850a8918487a384a1a381a081 box17503_4_gram482_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa24142a02130321021a932a84298927672a5a28575a19781a37182a0a98071a487a174a17481a2519041 box17503_4_gram482_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa24142a02130321021a932a84298927672a5a28575a19781a371 box17503_4_gram482_run16_eq (box17503_4_gram482_run24_eq)))

def box17503_4_gram482 : Tree 11 := .close 29 0xa24142a02130321021a932a84298927672a5a28575a19781a37182a0a98071a487a174a17481a2519041215051a850a8918487a384a1a381a081
private theorem box17503_4_gram482_checked : box17503_4_gram482.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram478_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram482_run (by decide +kernel)

def box17503_4_gram478 : Tree 11 := .split 4 0xa041408184a1a371 8 10 (-132287420100098) box17503_4_gram479 box17503_4_gram482
private theorem box17503_4_gram478_checked : box17503_4_gram478.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram477_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram478_run box17503_4_gram478_left_eq box17503_4_gram478_right_eq box17503_4_gram479_checked box17503_4_gram482_checked

private def box17503_4_gram483_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram477_right.bind (run row17503Orientation.signs 5 0xa041408191a451a484a1))).map Grid.toRows)
private def box17503_4_gram483_run0 : Option (Grid 11) := box17503_4_gram483_run0Rows.map Grid.ofRows
private theorem box17503_4_gram483_run0_eq : (box17503_4_gram477_right.bind (run row17503Orientation.signs 5 0xa041408191a451a484a1)) = box17503_4_gram483_run0 := by decide +kernel

private theorem box17503_4_gram483_run : box17503_4_gram477_right.bind (run row17503Orientation.signs 5 0xa041408191a451a484a1) = box17503_4_gram483_run0 :=
  box17503_4_gram483_run0_eq

private def box17503_4_gram483_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram483_run0 0 0 8 10 (-132287420100098) false).map Grid.toRows)
private def box17503_4_gram483_left : Option (Grid 11) := box17503_4_gram483_leftRows.map Grid.ofRows
private theorem box17503_4_gram483_left_eq : splitChild? row17503Orientation.signs box17503_4_gram483_run0 0 0 8 10 (-132287420100098) false = box17503_4_gram483_left := by decide +kernel

private def box17503_4_gram483_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram483_run0 0 0 8 10 (-132287420100098) true).map Grid.toRows)
private def box17503_4_gram483_right : Option (Grid 11) := box17503_4_gram483_rightRows.map Grid.ofRows
private theorem box17503_4_gram483_right_eq : splitChild? row17503Orientation.signs box17503_4_gram483_run0 0 0 8 10 (-132287420100098) true = box17503_4_gram483_right := by decide +kernel

private def box17503_4_gram484_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram483_left.bind (run row17503Orientation.signs 3 0x91a882a5a285))).map Grid.toRows)
private def box17503_4_gram484_run0 : Option (Grid 11) := box17503_4_gram484_run0Rows.map Grid.ofRows
private theorem box17503_4_gram484_run0_eq : (box17503_4_gram483_left.bind (run row17503Orientation.signs 3 0x91a882a5a285)) = box17503_4_gram484_run0 := by decide +kernel

private theorem box17503_4_gram484_run : box17503_4_gram483_left.bind (run row17503Orientation.signs 3 0x91a882a5a285) = box17503_4_gram484_run0 :=
  box17503_4_gram484_run0_eq

private def box17503_4_gram484_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram484_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram484_left : Option (Grid 11) := box17503_4_gram484_leftRows.map Grid.ofRows
private theorem box17503_4_gram484_left_eq : splitChild? row17503Orientation.signs box17503_4_gram484_run0 0 0 1 8 (134340177725078) false = box17503_4_gram484_left := by decide +kernel

private def box17503_4_gram484_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram484_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram484_right : Option (Grid 11) := box17503_4_gram484_rightRows.map Grid.ofRows
private theorem box17503_4_gram484_right_eq : splitChild? row17503Orientation.signs box17503_4_gram484_run0 0 0 1 8 (134340177725078) true = box17503_4_gram484_right := by decide +kernel

private def box17503_4_gram485_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram484_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a850a8a981a0818031))).map Grid.toRows)
private def box17503_4_gram485_run0 : Option (Grid 11) := box17503_4_gram485_run0Rows.map Grid.ofRows
private theorem box17503_4_gram485_run0_eq : (box17503_4_gram484_left.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a850a8a981a0818031)) = box17503_4_gram485_run0 := by decide +kernel

private def box17503_4_gram485_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram485_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a1a251))).map Grid.toRows)
private def box17503_4_gram485_run8 : Option (Grid 11) := box17503_4_gram485_run8Rows.map Grid.ofRows
private theorem box17503_4_gram485_run8_eq : (box17503_4_gram485_run0.bind (run row17503Orientation.signs 6 0x21a77296a28597a192a1a251)) = box17503_4_gram485_run8 := by decide +kernel

private theorem box17503_4_gram485_run : box17503_4_gram484_left.bind (run row17503Orientation.signs 14 0x21a77296a28597a192a1a25182a02180215051a850a8a981a0818031) = box17503_4_gram485_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x21a77296a28597a192a1a25182a02180215051a850a8a981a0818031 box17503_4_gram485_run0_eq (box17503_4_gram485_run8_eq)

def box17503_4_gram485 : Tree 11 := .close 14 0x21a77296a28597a192a1a25182a02180215051a850a8a981a0818031
private theorem box17503_4_gram485_checked : box17503_4_gram485.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram484_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram485_run (by decide +kernel)

private def box17503_4_gram486_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram484_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a850a851987183954387a154a1a081a941a03153a891a851a8a381938143818031))).map Grid.toRows)
private def box17503_4_gram486_run0 : Option (Grid 11) := box17503_4_gram486_run0Rows.map Grid.ofRows
private theorem box17503_4_gram486_run0_eq : (box17503_4_gram484_right.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a850a851987183954387a154a1a081a941a03153a891a851a8a381938143818031)) = box17503_4_gram486_run0 := by decide +kernel

private def box17503_4_gram486_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram486_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a850a851987183954387a154a1a081a941))).map Grid.toRows)
private def box17503_4_gram486_run8 : Option (Grid 11) := box17503_4_gram486_run8Rows.map Grid.ofRows
private theorem box17503_4_gram486_run8_eq : (box17503_4_gram486_run0.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a850a851987183954387a154a1a081a941)) = box17503_4_gram486_run8 := by decide +kernel

private def box17503_4_gram486_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram486_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a8))).map Grid.toRows)
private def box17503_4_gram486_run16 : Option (Grid 11) := box17503_4_gram486_run16Rows.map Grid.ofRows
private theorem box17503_4_gram486_run16_eq : (box17503_4_gram486_run8.bind (run row17503Orientation.signs 8 0x21a77296a28597a192a1a25182a02180215051a8)) = box17503_4_gram486_run16 := by decide +kernel

private def box17503_4_gram486_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram486_run16.bind (run row17503Orientation.signs 2 0x21a77296))).map Grid.toRows)
private def box17503_4_gram486_run24 : Option (Grid 11) := box17503_4_gram486_run24Rows.map Grid.ofRows
private theorem box17503_4_gram486_run24_eq : (box17503_4_gram486_run16.bind (run row17503Orientation.signs 2 0x21a77296)) = box17503_4_gram486_run24 := by decide +kernel

private theorem box17503_4_gram486_run : box17503_4_gram484_right.bind (run row17503Orientation.signs 26 0x21a77296a28597a192a1a25182a02180215051a850a851987183954387a154a1a081a941a03153a891a851a8a381938143818031) = box17503_4_gram486_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x21a77296a28597a192a1a25182a02180215051a850a851987183954387a154a1a081a941a03153a891a851a8a381938143818031 box17503_4_gram486_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x21a77296a28597a192a1a25182a02180215051a850a851987183954387a154a1a081a941 box17503_4_gram486_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x21a77296a28597a192a1a25182a02180215051a8 box17503_4_gram486_run16_eq (box17503_4_gram486_run24_eq)))

def box17503_4_gram486 : Tree 11 := .close 26 0x21a77296a28597a192a1a25182a02180215051a850a851987183954387a154a1a081a941a03153a891a851a8a381938143818031
private theorem box17503_4_gram486_checked : box17503_4_gram486.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram484_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram486_run (by decide +kernel)

def box17503_4_gram484 : Tree 11 := .split 3 0x91a882a5a285 1 8 (134340177725078) box17503_4_gram485 box17503_4_gram486
private theorem box17503_4_gram484_checked : box17503_4_gram484.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram483_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram484_run box17503_4_gram484_left_eq box17503_4_gram484_right_eq box17503_4_gram485_checked box17503_4_gram486_checked

private def box17503_4_gram487_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram483_right.bind (run row17503Orientation.signs 3 0x9031938191a8))).map Grid.toRows)
private def box17503_4_gram487_run0 : Option (Grid 11) := box17503_4_gram487_run0Rows.map Grid.ofRows
private theorem box17503_4_gram487_run0_eq : (box17503_4_gram483_right.bind (run row17503Orientation.signs 3 0x9031938191a8)) = box17503_4_gram487_run0 := by decide +kernel

private theorem box17503_4_gram487_run : box17503_4_gram483_right.bind (run row17503Orientation.signs 3 0x9031938191a8) = box17503_4_gram487_run0 :=
  box17503_4_gram487_run0_eq

private def box17503_4_gram487_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram487_run0 0 0 1 8 (134340177725078) false).map Grid.toRows)
private def box17503_4_gram487_left : Option (Grid 11) := box17503_4_gram487_leftRows.map Grid.ofRows
private theorem box17503_4_gram487_left_eq : splitChild? row17503Orientation.signs box17503_4_gram487_run0 0 0 1 8 (134340177725078) false = box17503_4_gram487_left := by decide +kernel

private def box17503_4_gram487_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_4_gram487_run0 0 0 1 8 (134340177725078) true).map Grid.toRows)
private def box17503_4_gram487_right : Option (Grid 11) := box17503_4_gram487_rightRows.map Grid.ofRows
private theorem box17503_4_gram487_right_eq : splitChild? row17503Orientation.signs box17503_4_gram487_run0 0 0 1 8 (134340177725078) true = box17503_4_gram487_right := by decide +kernel

private def box17503_4_gram488_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram487_left.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215075a851a850a89184908484a190a140a1a981a0818031))).map Grid.toRows)
private def box17503_4_gram488_run0 : Option (Grid 11) := box17503_4_gram488_run0Rows.map Grid.ofRows
private theorem box17503_4_gram488_run0_eq : (box17503_4_gram487_left.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215075a851a850a89184908484a190a140a1a981a0818031)) = box17503_4_gram488_run0 := by decide +kernel

private def box17503_4_gram488_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram488_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215075a851a850a8))).map Grid.toRows)
private def box17503_4_gram488_run8 : Option (Grid 11) := box17503_4_gram488_run8Rows.map Grid.ofRows
private theorem box17503_4_gram488_run8_eq : (box17503_4_gram488_run0.bind (run row17503Orientation.signs 8 0x927672a5a28597a175a192a1a25182a0a9802180215075a851a850a8)) = box17503_4_gram488_run8 := by decide +kernel

private def box17503_4_gram488_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram488_run8.bind (run row17503Orientation.signs 6 0x927672a5a28597a175a192a1))).map Grid.toRows)
private def box17503_4_gram488_run16 : Option (Grid 11) := box17503_4_gram488_run16Rows.map Grid.ofRows
private theorem box17503_4_gram488_run16_eq : (box17503_4_gram488_run8.bind (run row17503Orientation.signs 6 0x927672a5a28597a175a192a1)) = box17503_4_gram488_run16 := by decide +kernel

private theorem box17503_4_gram488_run : box17503_4_gram487_left.bind (run row17503Orientation.signs 22 0x927672a5a28597a175a192a1a25182a0a9802180215075a851a850a89184908484a190a140a1a981a0818031) = box17503_4_gram488_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x927672a5a28597a175a192a1a25182a0a9802180215075a851a850a89184908484a190a140a1a981a0818031 box17503_4_gram488_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x927672a5a28597a175a192a1a25182a0a9802180215075a851a850a8 box17503_4_gram488_run8_eq (box17503_4_gram488_run16_eq))

def box17503_4_gram488 : Tree 11 := .close 22 0x927672a5a28597a175a192a1a25182a0a9802180215075a851a850a89184908484a190a140a1a981a0818031
private theorem box17503_4_gram488_checked : box17503_4_gram488.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram487_left = true :=
  Tree.checkToFrom_close_eq box17503_4_gram488_run (by decide +kernel)

private def box17503_4_gram489_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram487_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a25182a0a9802180215091a851a850a89184908487a384a190a1a981a381a08140818031))).map Grid.toRows)
private def box17503_4_gram489_run0 : Option (Grid 11) := box17503_4_gram489_run0Rows.map Grid.ofRows
private theorem box17503_4_gram489_run0_eq : (box17503_4_gram487_right.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a25182a0a9802180215091a851a850a89184908487a384a190a1a981a381a08140818031)) = box17503_4_gram489_run0 := by decide +kernel

private def box17503_4_gram489_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram489_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a25182a0a9802180215091a851a850a891849084))).map Grid.toRows)
private def box17503_4_gram489_run8 : Option (Grid 11) := box17503_4_gram489_run8Rows.map Grid.ofRows
private theorem box17503_4_gram489_run8_eq : (box17503_4_gram489_run0.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a25182a0a9802180215091a851a850a891849084)) = box17503_4_gram489_run8 := by decide +kernel

private def box17503_4_gram489_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram489_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a25182a0))).map Grid.toRows)
private def box17503_4_gram489_run16 : Option (Grid 11) := box17503_4_gram489_run16Rows.map Grid.ofRows
private theorem box17503_4_gram489_run16_eq : (box17503_4_gram489_run8.bind (run row17503Orientation.signs 8 0x219882a721a772969276a28597a187a192a172a1a25182a0)) = box17503_4_gram489_run16 := by decide +kernel

private def box17503_4_gram489_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_4_gram489_run16.bind (run row17503Orientation.signs 4 0x219882a721a77296))).map Grid.toRows)
private def box17503_4_gram489_run24 : Option (Grid 11) := box17503_4_gram489_run24Rows.map Grid.ofRows
private theorem box17503_4_gram489_run24_eq : (box17503_4_gram489_run16.bind (run row17503Orientation.signs 4 0x219882a721a77296)) = box17503_4_gram489_run24 := by decide +kernel

private theorem box17503_4_gram489_run : box17503_4_gram487_right.bind (run row17503Orientation.signs 28 0x219882a721a772969276a28597a187a192a172a1a25182a0a9802180215091a851a850a89184908487a384a190a1a981a381a08140818031) = box17503_4_gram489_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x219882a721a772969276a28597a187a192a172a1a25182a0a9802180215091a851a850a89184908487a384a190a1a981a381a08140818031 box17503_4_gram489_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x219882a721a772969276a28597a187a192a172a1a25182a0a9802180215091a851a850a891849084 box17503_4_gram489_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x219882a721a772969276a28597a187a192a172a1a25182a0 box17503_4_gram489_run16_eq (box17503_4_gram489_run24_eq)))

def box17503_4_gram489 : Tree 11 := .close 28 0x219882a721a772969276a28597a187a192a172a1a25182a0a9802180215091a851a850a89184908487a384a190a1a981a381a08140818031
private theorem box17503_4_gram489_checked : box17503_4_gram489.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram487_right = true :=
  Tree.checkToFrom_close_eq box17503_4_gram489_run (by decide +kernel)

def box17503_4_gram487 : Tree 11 := .split 3 0x9031938191a8 1 8 (134340177725078) box17503_4_gram488 box17503_4_gram489
private theorem box17503_4_gram487_checked : box17503_4_gram487.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram483_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram487_run box17503_4_gram487_left_eq box17503_4_gram487_right_eq box17503_4_gram488_checked box17503_4_gram489_checked

def box17503_4_gram483 : Tree 11 := .split 5 0xa041408191a451a484a1 8 10 (-132287420100098) box17503_4_gram484 box17503_4_gram487
private theorem box17503_4_gram483_checked : box17503_4_gram483.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram477_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram483_run box17503_4_gram483_left_eq box17503_4_gram483_right_eq box17503_4_gram484_checked box17503_4_gram487_checked

def box17503_4_gram477 : Tree 11 := .split 1 0x8031 1 10 (106655564436005) box17503_4_gram478 box17503_4_gram483
private theorem box17503_4_gram477_checked : box17503_4_gram477.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram471_right = true :=
  Tree.checkToFrom_split_eq box17503_4_gram477_run box17503_4_gram477_left_eq box17503_4_gram477_right_eq box17503_4_gram478_checked box17503_4_gram483_checked

def box17503_4_gram471 : Tree 11 := .split 0 0x0 1 8 (121934801418028) box17503_4_gram472 box17503_4_gram477
theorem box17503_4_gram471_checked : box17503_4_gram471.checkToFrom row17503Orientation.signs (fun _ => false) box17503_4_gram470_left = true :=
  Tree.checkToFrom_split_eq box17503_4_gram471_run box17503_4_gram471_left_eq box17503_4_gram471_right_eq box17503_4_gram472_checked box17503_4_gram477_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
