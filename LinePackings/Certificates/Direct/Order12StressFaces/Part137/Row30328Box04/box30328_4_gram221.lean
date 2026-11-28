module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part137.Row30328Box04.Bounds

/-! # Gram checks for row 30328 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box30328_4_gram221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram211_right.bind (run row30328Orientation.signs 4 0xb052a052b2512150))).map Grid.toRows)
private def box30328_4_gram221_run0 : Option (Grid 12) := box30328_4_gram221_run0Rows.map Grid.ofRows
private theorem box30328_4_gram221_run0_eq : (box30328_4_gram211_right.bind (run row30328Orientation.signs 4 0xb052a052b2512150)) = box30328_4_gram221_run0 := by decide +kernel

private theorem box30328_4_gram221_run : box30328_4_gram211_right.bind (run row30328Orientation.signs 4 0xb052a052b2512150) = box30328_4_gram221_run0 :=
  box30328_4_gram221_run0_eq

private def box30328_4_gram221_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram221_run0 0 0 0 7 (133852244287610) false).map Grid.toRows)
private def box30328_4_gram221_left : Option (Grid 12) := box30328_4_gram221_leftRows.map Grid.ofRows
private theorem box30328_4_gram221_left_eq : splitChild? row30328Orientation.signs box30328_4_gram221_run0 0 0 0 7 (133852244287610) false = box30328_4_gram221_left := by decide +kernel

private def box30328_4_gram221_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram221_run0 0 0 0 7 (133852244287610) true).map Grid.toRows)
private def box30328_4_gram221_right : Option (Grid 12) := box30328_4_gram221_rightRows.map Grid.ofRows
private theorem box30328_4_gram221_right_eq : splitChild? row30328Orientation.signs box30328_4_gram221_run0 0 0 0 7 (133852244287610) true = box30328_4_gram221_right := by decide +kernel

private def box30328_4_gram222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram221_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0))).map Grid.toRows)
private def box30328_4_gram222_run0 : Option (Grid 12) := box30328_4_gram222_run0Rows.map Grid.ofRows
private theorem box30328_4_gram222_run0_eq : (box30328_4_gram221_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0)) = box30328_4_gram222_run0 := by decide +kernel

private theorem box30328_4_gram222_run : box30328_4_gram221_left.bind (run row30328Orientation.signs 6 0x6372a07272a03270a07272a0) = box30328_4_gram222_run0 :=
  box30328_4_gram222_run0_eq

private def box30328_4_gram222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram222_run0 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram222_left : Option (Grid 12) := box30328_4_gram222_leftRows.map Grid.ofRows
private theorem box30328_4_gram222_left_eq : splitChild? row30328Orientation.signs box30328_4_gram222_run0 0 0 5 7 (-136189205807270) false = box30328_4_gram222_left := by decide +kernel

private def box30328_4_gram222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram222_run0 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram222_right : Option (Grid 12) := box30328_4_gram222_rightRows.map Grid.ofRows
private theorem box30328_4_gram222_right_eq : splitChild? row30328Orientation.signs box30328_4_gram222_run0 0 0 5 7 (-136189205807270) true = box30328_4_gram222_right := by decide +kernel

private def box30328_4_gram223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram222_left.bind (run row30328Orientation.signs 32 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0))).map Grid.toRows)
private def box30328_4_gram223_run0 : Option (Grid 12) := box30328_4_gram223_run0Rows.map Grid.ofRows
private theorem box30328_4_gram223_run0_eq : (box30328_4_gram222_left.bind (run row30328Orientation.signs 32 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0)) = box30328_4_gram223_run0 := by decide +kernel

private def box30328_4_gram223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram223_run0.bind (run row30328Orientation.signs 32 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0))).map Grid.toRows)
private def box30328_4_gram223_run32 : Option (Grid 12) := box30328_4_gram223_run32Rows.map Grid.ofRows
private theorem box30328_4_gram223_run32_eq : (box30328_4_gram223_run0.bind (run row30328Orientation.signs 32 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0)) = box30328_4_gram223_run32 := by decide +kernel

private def box30328_4_gram223_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram223_run32.bind (run row30328Orientation.signs 32 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0))).map Grid.toRows)
private def box30328_4_gram223_run64 : Option (Grid 12) := box30328_4_gram223_run64Rows.map Grid.ofRows
private theorem box30328_4_gram223_run64_eq : (box30328_4_gram223_run32.bind (run row30328Orientation.signs 32 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0)) = box30328_4_gram223_run64 := by decide +kernel

private def box30328_4_gram223_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram223_run64.bind (run row30328Orientation.signs 9 0xa8b7b073807387536072b052a051a1b0b2a0))).map Grid.toRows)
private def box30328_4_gram223_run96 : Option (Grid 12) := box30328_4_gram223_run96Rows.map Grid.ofRows
private theorem box30328_4_gram223_run96_eq : (box30328_4_gram223_run64.bind (run row30328Orientation.signs 9 0xa8b7b073807387536072b052a051a1b0b2a0)) = box30328_4_gram223_run96 := by decide +kernel

private theorem box30328_4_gram223_run : box30328_4_gram222_left.bind (run row30328Orientation.signs 105 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0) = box30328_4_gram223_run96 :=
  run_from_eq row30328Orientation.signs 32 73 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0 box30328_4_gram223_run0_eq (run_from_eq row30328Orientation.signs 32 41 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0 box30328_4_gram223_run32_eq (run_from_eq row30328Orientation.signs 32 9 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0 box30328_4_gram223_run64_eq (box30328_4_gram223_run96_eq)))

private def box30328_4_gram223_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram223_run96 0 0 0 5 (145662115723982) false).map Grid.toRows)
private def box30328_4_gram223_left : Option (Grid 12) := box30328_4_gram223_leftRows.map Grid.ofRows
private theorem box30328_4_gram223_left_eq : splitChild? row30328Orientation.signs box30328_4_gram223_run96 0 0 0 5 (145662115723982) false = box30328_4_gram223_left := by decide +kernel

private def box30328_4_gram223_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram223_run96 0 0 0 5 (145662115723982) true).map Grid.toRows)
private def box30328_4_gram223_right : Option (Grid 12) := box30328_4_gram223_rightRows.map Grid.ofRows
private theorem box30328_4_gram223_right_eq : splitChild? row30328Orientation.signs box30328_4_gram223_run96 0 0 0 5 (145662115723982) true = box30328_4_gram223_right := by decide +kernel

private def box30328_4_gram224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram223_left.bind (run row30328Orientation.signs 21 0x80738762805282b6825386a072a03210a0b58073a8538753a672a372b052a051a8b072a0215082305310))).map Grid.toRows)
private def box30328_4_gram224_run0 : Option (Grid 12) := box30328_4_gram224_run0Rows.map Grid.ofRows
private theorem box30328_4_gram224_run0_eq : (box30328_4_gram223_left.bind (run row30328Orientation.signs 21 0x80738762805282b6825386a072a03210a0b58073a8538753a672a372b052a051a8b072a0215082305310)) = box30328_4_gram224_run0 := by decide +kernel

private theorem box30328_4_gram224_run : box30328_4_gram223_left.bind (run row30328Orientation.signs 21 0x80738762805282b6825386a072a03210a0b58073a8538753a672a372b052a051a8b072a0215082305310) = box30328_4_gram224_run0 :=
  box30328_4_gram224_run0_eq

def box30328_4_gram224 : Tree 12 := .close 21 0x80738762805282b6825386a072a03210a0b58073a8538753a672a372b052a051a8b072a0215082305310
private theorem box30328_4_gram224_checked : box30328_4_gram224.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram223_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram224_run (by decide +kernel)

private def box30328_4_gram225_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram223_right.bind (run row30328Orientation.signs 31 0x80738762805286a072a082b6807387538253a051a1b086a0321053b7a0b58073a8538753a672a372b0526052a051a8b065b072a0215082306520b3105310))).map Grid.toRows)
private def box30328_4_gram225_run0 : Option (Grid 12) := box30328_4_gram225_run0Rows.map Grid.ofRows
private theorem box30328_4_gram225_run0_eq : (box30328_4_gram223_right.bind (run row30328Orientation.signs 31 0x80738762805286a072a082b6807387538253a051a1b086a0321053b7a0b58073a8538753a672a372b0526052a051a8b065b072a0215082306520b3105310)) = box30328_4_gram225_run0 := by decide +kernel

private theorem box30328_4_gram225_run : box30328_4_gram223_right.bind (run row30328Orientation.signs 31 0x80738762805286a072a082b6807387538253a051a1b086a0321053b7a0b58073a8538753a672a372b0526052a051a8b065b072a0215082306520b3105310) = box30328_4_gram225_run0 :=
  box30328_4_gram225_run0_eq

def box30328_4_gram225 : Tree 12 := .close 31 0x80738762805286a072a082b6807387538253a051a1b086a0321053b7a0b58073a8538753a672a372b0526052a051a8b065b072a0215082306520b3105310
private theorem box30328_4_gram225_checked : box30328_4_gram225.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram223_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram225_run (by decide +kernel)

def box30328_4_gram223 : Tree 12 := .split 105 0xa8b7b073807387536072b052a051a1b0b2a0b310531053b7a0b5b073b052b3a0b2a031707130a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a0713072b5a0b571a5b073a3723172b052a051a1b0b3a0b2a072a032a072b5a0b571a5b073a372b052a051a1b0b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073a372b052b3a0b2a072a032a0a0b5b073b3a2a372b052b2a072a032a0a0b5a372b052b2a072a032a0a0b5a372b05272a03270a0b5b2a5b0a5ba7572a0 0 5 (145662115723982) box30328_4_gram224 box30328_4_gram225
private theorem box30328_4_gram223_checked : box30328_4_gram223.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram222_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram223_run box30328_4_gram223_left_eq box30328_4_gram223_right_eq box30328_4_gram224_checked box30328_4_gram225_checked

private def box30328_4_gram226_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram222_right.bind (run row30328Orientation.signs 20 0xb2a763b8a3b7b37663b8b37672a086706370a0b571a58073605265b765a7b3a7b0a787b5a1b5ba75))).map Grid.toRows)
private def box30328_4_gram226_run0 : Option (Grid 12) := box30328_4_gram226_run0Rows.map Grid.ofRows
private theorem box30328_4_gram226_run0_eq : (box30328_4_gram222_right.bind (run row30328Orientation.signs 20 0xb2a763b8a3b7b37663b8b37672a086706370a0b571a58073605265b765a7b3a7b0a787b5a1b5ba75)) = box30328_4_gram226_run0 := by decide +kernel

private theorem box30328_4_gram226_run : box30328_4_gram222_right.bind (run row30328Orientation.signs 20 0xb2a763b8a3b7b37663b8b37672a086706370a0b571a58073605265b765a7b3a7b0a787b5a1b5ba75) = box30328_4_gram226_run0 :=
  box30328_4_gram226_run0_eq

private def box30328_4_gram226_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram226_run0 0 0 0 5 (145662115723982) false).map Grid.toRows)
private def box30328_4_gram226_left : Option (Grid 12) := box30328_4_gram226_leftRows.map Grid.ofRows
private theorem box30328_4_gram226_left_eq : splitChild? row30328Orientation.signs box30328_4_gram226_run0 0 0 0 5 (145662115723982) false = box30328_4_gram226_left := by decide +kernel

private def box30328_4_gram226_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram226_run0 0 0 0 5 (145662115723982) true).map Grid.toRows)
private def box30328_4_gram226_right : Option (Grid 12) := box30328_4_gram226_rightRows.map Grid.ofRows
private theorem box30328_4_gram226_right_eq : splitChild? row30328Orientation.signs box30328_4_gram226_run0 0 0 0 5 (145662115723982) true = box30328_4_gram226_right := by decide +kernel

private def box30328_4_gram227_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram226_left.bind (run row30328Orientation.signs 32 0x763232a063b8a3b7a0b7a2b572b5b3a58675b2758753a372b052a051a1b072a032a087305310b21053b7a0b7b0a7a3723172b0528052a051b3a0b2a072a032a08230a1203120a3b7a0b782b6b37671a5a172b05272a07120b21063b8a0b5b05286502150))).map Grid.toRows)
private def box30328_4_gram227_run0 : Option (Grid 12) := box30328_4_gram227_run0Rows.map Grid.ofRows
private theorem box30328_4_gram227_run0_eq : (box30328_4_gram226_left.bind (run row30328Orientation.signs 32 0x763232a063b8a3b7a0b7a2b572b5b3a58675b2758753a372b052a051a1b072a032a087305310b21053b7a0b7b0a7a3723172b0528052a051b3a0b2a072a032a08230a1203120a3b7a0b782b6b37671a5a172b05272a07120b21063b8a0b5b05286502150)) = box30328_4_gram227_run0 := by decide +kernel

private def box30328_4_gram227_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram227_run0.bind (run row30328Orientation.signs 18 0x763232a063b8a3b7a0b7a2b572b5b3a58675b2758753a372b052a051a1b072a032a08730))).map Grid.toRows)
private def box30328_4_gram227_run32 : Option (Grid 12) := box30328_4_gram227_run32Rows.map Grid.ofRows
private theorem box30328_4_gram227_run32_eq : (box30328_4_gram227_run0.bind (run row30328Orientation.signs 18 0x763232a063b8a3b7a0b7a2b572b5b3a58675b2758753a372b052a051a1b072a032a08730)) = box30328_4_gram227_run32 := by decide +kernel

private theorem box30328_4_gram227_run : box30328_4_gram226_left.bind (run row30328Orientation.signs 50 0x763232a063b8a3b7a0b7a2b572b5b3a58675b2758753a372b052a051a1b072a032a087305310b21053b7a0b7b0a7a3723172b0528052a051b3a0b2a072a032a08230a1203120a3b7a0b782b6b37671a5a172b05272a07120b21063b8a0b5b05286502150) = box30328_4_gram227_run32 :=
  run_from_eq row30328Orientation.signs 32 18 0x763232a063b8a3b7a0b7a2b572b5b3a58675b2758753a372b052a051a1b072a032a087305310b21053b7a0b7b0a7a3723172b0528052a051b3a0b2a072a032a08230a1203120a3b7a0b782b6b37671a5a172b05272a07120b21063b8a0b5b05286502150 box30328_4_gram227_run0_eq (box30328_4_gram227_run32_eq)

def box30328_4_gram227 : Tree 12 := .close 50 0x763232a063b8a3b7a0b7a2b572b5b3a58675b2758753a372b052a051a1b072a032a087305310b21053b7a0b7b0a7a3723172b0528052a051b3a0b2a072a032a08230a1203120a3b7a0b782b6b37671a5a172b05272a07120b21063b8a0b5b05286502150
private theorem box30328_4_gram227_checked : box30328_4_gram227.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram226_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram227_run (by decide +kernel)

private def box30328_4_gram228_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram226_right.bind (run row30328Orientation.signs 32 0x80535382805285325310321082b65376317671a563858675b265a172617261b082508730713065206120531071a56073a1723172b0528052b2a072a032a0713063b8a3b753b782b6b376a0b571a58673b073a1723172b052b2a072a032a0637082508230713063b8b376a0b571a5a372a1723172b0526052b2a072a032a08670637065207120a0b571a5a152b05260522150))).map Grid.toRows)
private def box30328_4_gram228_run0 : Option (Grid 12) := box30328_4_gram228_run0Rows.map Grid.ofRows
private theorem box30328_4_gram228_run0_eq : (box30328_4_gram226_right.bind (run row30328Orientation.signs 32 0x80535382805285325310321082b65376317671a563858675b265a172617261b082508730713065206120531071a56073a1723172b0528052b2a072a032a0713063b8a3b753b782b6b376a0b571a58673b073a1723172b052b2a072a032a0637082508230713063b8b376a0b571a5a372a1723172b0526052b2a072a032a08670637065207120a0b571a5a152b05260522150)) = box30328_4_gram228_run0 := by decide +kernel

private def box30328_4_gram228_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram228_run0.bind (run row30328Orientation.signs 32 0x80535382805285325310321082b65376317671a563858675b265a172617261b082508730713065206120531071a56073a1723172b0528052b2a072a032a0713063b8a3b753b782b6b376a0b571a58673b073))).map Grid.toRows)
private def box30328_4_gram228_run32 : Option (Grid 12) := box30328_4_gram228_run32Rows.map Grid.ofRows
private theorem box30328_4_gram228_run32_eq : (box30328_4_gram228_run0.bind (run row30328Orientation.signs 32 0x80535382805285325310321082b65376317671a563858675b265a172617261b082508730713065206120531071a56073a1723172b0528052b2a072a032a0713063b8a3b753b782b6b376a0b571a58673b073)) = box30328_4_gram228_run32 := by decide +kernel

private def box30328_4_gram228_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram228_run32.bind (run row30328Orientation.signs 9 0x80535382805285325310321082b653763176))).map Grid.toRows)
private def box30328_4_gram228_run64 : Option (Grid 12) := box30328_4_gram228_run64Rows.map Grid.ofRows
private theorem box30328_4_gram228_run64_eq : (box30328_4_gram228_run32.bind (run row30328Orientation.signs 9 0x80535382805285325310321082b653763176)) = box30328_4_gram228_run64 := by decide +kernel

private theorem box30328_4_gram228_run : box30328_4_gram226_right.bind (run row30328Orientation.signs 73 0x80535382805285325310321082b65376317671a563858675b265a172617261b082508730713065206120531071a56073a1723172b0528052b2a072a032a0713063b8a3b753b782b6b376a0b571a58673b073a1723172b052b2a072a032a0637082508230713063b8b376a0b571a5a372a1723172b0526052b2a072a032a08670637065207120a0b571a5a152b05260522150) = box30328_4_gram228_run64 :=
  run_from_eq row30328Orientation.signs 32 41 0x80535382805285325310321082b65376317671a563858675b265a172617261b082508730713065206120531071a56073a1723172b0528052b2a072a032a0713063b8a3b753b782b6b376a0b571a58673b073a1723172b052b2a072a032a0637082508230713063b8b376a0b571a5a372a1723172b0526052b2a072a032a08670637065207120a0b571a5a152b05260522150 box30328_4_gram228_run0_eq (run_from_eq row30328Orientation.signs 32 9 0x80535382805285325310321082b65376317671a563858675b265a172617261b082508730713065206120531071a56073a1723172b0528052b2a072a032a0713063b8a3b753b782b6b376a0b571a58673b073 box30328_4_gram228_run32_eq (box30328_4_gram228_run64_eq))

def box30328_4_gram228 : Tree 12 := .close 73 0x80535382805285325310321082b65376317671a563858675b265a172617261b082508730713065206120531071a56073a1723172b0528052b2a072a032a0713063b8a3b753b782b6b376a0b571a58673b073a1723172b052b2a072a032a0637082508230713063b8b376a0b571a5a372a1723172b0526052b2a072a032a08670637065207120a0b571a5a152b05260522150
private theorem box30328_4_gram228_checked : box30328_4_gram228.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram226_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram228_run (by decide +kernel)

def box30328_4_gram226 : Tree 12 := .split 20 0xb2a763b8a3b7b37663b8b37672a086706370a0b571a58073605265b765a7b3a7b0a787b5a1b5ba75 0 5 (145662115723982) box30328_4_gram227 box30328_4_gram228
private theorem box30328_4_gram226_checked : box30328_4_gram226.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram222_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram226_run box30328_4_gram226_left_eq box30328_4_gram226_right_eq box30328_4_gram227_checked box30328_4_gram228_checked

def box30328_4_gram222 : Tree 12 := .split 6 0x6372a07272a03270a07272a0 5 7 (-136189205807270) box30328_4_gram223 box30328_4_gram226
private theorem box30328_4_gram222_checked : box30328_4_gram222.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram221_left = true :=
  Tree.checkToFrom_split_eq box30328_4_gram222_run box30328_4_gram222_left_eq box30328_4_gram222_right_eq box30328_4_gram223_checked box30328_4_gram226_checked

private def box30328_4_gram229_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram221_right.bind (run row30328Orientation.signs 32 0x71a5a372a1723172a07272a032a0713071a56572a372a1723172a07272a032a0713053a771a5a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a032707120a07272a0a07272a0a120a07380737230))).map Grid.toRows)
private def box30328_4_gram229_run0 : Option (Grid 12) := box30328_4_gram229_run0Rows.map Grid.ofRows
private theorem box30328_4_gram229_run0_eq : (box30328_4_gram221_right.bind (run row30328Orientation.signs 32 0x71a5a372a1723172a07272a032a0713071a56572a372a1723172a07272a032a0713053a771a5a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a032707120a07272a0a07272a0a120a07380737230)) = box30328_4_gram229_run0 := by decide +kernel

private def box30328_4_gram229_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram229_run0.bind (run row30328Orientation.signs 26 0x71a5a372a1723172a07272a032a0713071a56572a372a1723172a07272a032a0713053a771a5a1723172a072713071a5a1723172))).map Grid.toRows)
private def box30328_4_gram229_run32 : Option (Grid 12) := box30328_4_gram229_run32Rows.map Grid.ofRows
private theorem box30328_4_gram229_run32_eq : (box30328_4_gram229_run0.bind (run row30328Orientation.signs 26 0x71a5a372a1723172a07272a032a0713071a56572a372a1723172a07272a032a0713053a771a5a1723172a072713071a5a1723172)) = box30328_4_gram229_run32 := by decide +kernel

private theorem box30328_4_gram229_run : box30328_4_gram221_right.bind (run row30328Orientation.signs 58 0x71a5a372a1723172a07272a032a0713071a56572a372a1723172a07272a032a0713053a771a5a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a032707120a07272a0a07272a0a120a07380737230) = box30328_4_gram229_run32 :=
  run_from_eq row30328Orientation.signs 32 26 0x71a5a372a1723172a07272a032a0713071a56572a372a1723172a07272a032a0713053a771a5a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a032707120a07272a0a07272a0a120a07380737230 box30328_4_gram229_run0_eq (box30328_4_gram229_run32_eq)

private def box30328_4_gram229_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram229_run32 0 0 5 7 (-136189205807270) false).map Grid.toRows)
private def box30328_4_gram229_left : Option (Grid 12) := box30328_4_gram229_leftRows.map Grid.ofRows
private theorem box30328_4_gram229_left_eq : splitChild? row30328Orientation.signs box30328_4_gram229_run32 0 0 5 7 (-136189205807270) false = box30328_4_gram229_left := by decide +kernel

private def box30328_4_gram229_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30328Orientation.signs box30328_4_gram229_run32 0 0 5 7 (-136189205807270) true).map Grid.toRows)
private def box30328_4_gram229_right : Option (Grid 12) := box30328_4_gram229_rightRows.map Grid.ofRows
private theorem box30328_4_gram229_right_eq : splitChild? row30328Orientation.signs box30328_4_gram229_run32 0 0 5 7 (-136189205807270) true = box30328_4_gram229_right := by decide +kernel

private def box30328_4_gram230_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram229_left.bind (run row30328Orientation.signs 32 0x632060b832a780b6728680738253873287b086b086a032a06370a8308730531053b782b680b6a0b5b073a3723172b0526052a8b0b3a0b2a032a086508230652065726372b052605286a0b2a072a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310))).map Grid.toRows)
private def box30328_4_gram230_run0 : Option (Grid 12) := box30328_4_gram230_run0Rows.map Grid.ofRows
private theorem box30328_4_gram230_run0_eq : (box30328_4_gram229_left.bind (run row30328Orientation.signs 32 0x632060b832a780b6728680738253873287b086b086a032a06370a8308730531053b782b680b6a0b5b073a3723172b0526052a8b0b3a0b2a032a086508230652065726372b052605286a0b2a072a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310)) = box30328_4_gram230_run0 := by decide +kernel

private def box30328_4_gram230_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram230_run0.bind (run row30328Orientation.signs 20 0x632060b832a780b6728680738253873287b086b086a032a06370a8308730531053b782b680b6a0b5))).map Grid.toRows)
private def box30328_4_gram230_run32 : Option (Grid 12) := box30328_4_gram230_run32Rows.map Grid.ofRows
private theorem box30328_4_gram230_run32_eq : (box30328_4_gram230_run0.bind (run row30328Orientation.signs 20 0x632060b832a780b6728680738253873287b086b086a032a06370a8308730531053b782b680b6a0b5)) = box30328_4_gram230_run32 := by decide +kernel

private theorem box30328_4_gram230_run : box30328_4_gram229_left.bind (run row30328Orientation.signs 52 0x632060b832a780b6728680738253873287b086b086a032a06370a8308730531053b782b680b6a0b5b073a3723172b0526052a8b0b3a0b2a032a086508230652065726372b052605286a0b2a072a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310) = box30328_4_gram230_run32 :=
  run_from_eq row30328Orientation.signs 32 20 0x632060b832a780b6728680738253873287b086b086a032a06370a8308730531053b782b680b6a0b5b073a3723172b0526052a8b0b3a0b2a032a086508230652065726372b052605286a0b2a072a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310 box30328_4_gram230_run0_eq (box30328_4_gram230_run32_eq)

def box30328_4_gram230 : Tree 12 := .close 52 0x632060b832a780b6728680738253873287b086b086a032a06370a8308730531053b782b680b6a0b5b073a3723172b0526052a8b0b3a0b2a032a086508230652065726372b052605286a0b2a072a0a8b7b2a7a0b571a5b0a5ba75a853a6726572b0526052b2715310
private theorem box30328_4_gram230_checked : box30328_4_gram230.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram229_left = true :=
  Tree.checkToFrom_close_eq box30328_4_gram230_run (by decide +kernel)

private def box30328_4_gram231_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram229_right.bind (run row30328Orientation.signs 32 0x7063637260727632321063b831b7b3a5b1a571a5a17586a071305310a3b7a1b7b3a58073a6723172a0726052a8b032a071305310a8b7a3b7b3a787b5b3a571a5b0a5ba756572a372a1723172b052b27172a032a071305310))).map Grid.toRows)
private def box30328_4_gram231_run0 : Option (Grid 12) := box30328_4_gram231_run0Rows.map Grid.ofRows
private theorem box30328_4_gram231_run0_eq : (box30328_4_gram229_right.bind (run row30328Orientation.signs 32 0x7063637260727632321063b831b7b3a5b1a571a5a17586a071305310a3b7a1b7b3a58073a6723172a0726052a8b032a071305310a8b7a3b7b3a787b5b3a571a5b0a5ba756572a372a1723172b052b27172a032a071305310)) = box30328_4_gram231_run0 := by decide +kernel

private def box30328_4_gram231_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30328_4_gram231_run0.bind (run row30328Orientation.signs 12 0x7063637260727632321063b831b7b3a5b1a571a5a17586a0))).map Grid.toRows)
private def box30328_4_gram231_run32 : Option (Grid 12) := box30328_4_gram231_run32Rows.map Grid.ofRows
private theorem box30328_4_gram231_run32_eq : (box30328_4_gram231_run0.bind (run row30328Orientation.signs 12 0x7063637260727632321063b831b7b3a5b1a571a5a17586a0)) = box30328_4_gram231_run32 := by decide +kernel

private theorem box30328_4_gram231_run : box30328_4_gram229_right.bind (run row30328Orientation.signs 44 0x7063637260727632321063b831b7b3a5b1a571a5a17586a071305310a3b7a1b7b3a58073a6723172a0726052a8b032a071305310a8b7a3b7b3a787b5b3a571a5b0a5ba756572a372a1723172b052b27172a032a071305310) = box30328_4_gram231_run32 :=
  run_from_eq row30328Orientation.signs 32 12 0x7063637260727632321063b831b7b3a5b1a571a5a17586a071305310a3b7a1b7b3a58073a6723172a0726052a8b032a071305310a8b7a3b7b3a787b5b3a571a5b0a5ba756572a372a1723172b052b27172a032a071305310 box30328_4_gram231_run0_eq (box30328_4_gram231_run32_eq)

def box30328_4_gram231 : Tree 12 := .close 44 0x7063637260727632321063b831b7b3a5b1a571a5a17586a071305310a3b7a1b7b3a58073a6723172a0726052a8b032a071305310a8b7a3b7b3a787b5b3a571a5b0a5ba756572a372a1723172b052b27172a032a071305310
private theorem box30328_4_gram231_checked : box30328_4_gram231.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram229_right = true :=
  Tree.checkToFrom_close_eq box30328_4_gram231_run (by decide +kernel)

def box30328_4_gram229 : Tree 12 := .split 58 0x71a5a372a1723172a07272a032a0713071a56572a372a1723172a07272a032a0713053a771a5a1723172a072713071a5a172317272a032a0713071a5a372a1723172a07272a032a0713071a5a1723172a07272a032a07130a3723172a07272a032707120a07272a0a07272a0a120a07380737230 5 7 (-136189205807270) box30328_4_gram230 box30328_4_gram231
private theorem box30328_4_gram229_checked : box30328_4_gram229.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram221_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram229_run box30328_4_gram229_left_eq box30328_4_gram229_right_eq box30328_4_gram230_checked box30328_4_gram231_checked

def box30328_4_gram221 : Tree 12 := .split 4 0xb052a052b2512150 0 7 (133852244287610) box30328_4_gram222 box30328_4_gram229
theorem box30328_4_gram221_checked : box30328_4_gram221.checkToFrom row30328Orientation.signs (fun _ => false) box30328_4_gram211_right = true :=
  Tree.checkToFrom_split_eq box30328_4_gram221_run box30328_4_gram221_left_eq box30328_4_gram221_right_eq box30328_4_gram222_checked box30328_4_gram229_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
