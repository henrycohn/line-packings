module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box11.Bounds

/-! # Gram checks for row 27702 on coherence interval 11

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_11_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram47_right.bind (run row27702Orientation.signs 11 0xb38686b963b9b38698b386b963b943b9b38698b386b3))).map Grid.toRows)
private def box27702_11_gram77_run0 : Option (Grid 12) := box27702_11_gram77_run0Rows.map Grid.ofRows
private theorem box27702_11_gram77_run0_eq : (box27702_11_gram47_right.bind (run row27702Orientation.signs 11 0xb38686b963b9b38698b386b963b943b9b38698b386b3)) = box27702_11_gram77_run0 := by decide +kernel

private theorem box27702_11_gram77_run : box27702_11_gram47_right.bind (run row27702Orientation.signs 11 0xb38686b963b9b38698b386b963b943b9b38698b386b3) = box27702_11_gram77_run0 :=
  box27702_11_gram77_run0_eq

private def box27702_11_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram77_run0 0 0 1 11 (86329924782289) false).map Grid.toRows)
private def box27702_11_gram77_left : Option (Grid 12) := box27702_11_gram77_leftRows.map Grid.ofRows
private theorem box27702_11_gram77_left_eq : splitChild? row27702Orientation.signs box27702_11_gram77_run0 0 0 1 11 (86329924782289) false = box27702_11_gram77_left := by decide +kernel

private def box27702_11_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram77_run0 0 0 1 11 (86329924782289) true).map Grid.toRows)
private def box27702_11_gram77_right : Option (Grid 12) := box27702_11_gram77_rightRows.map Grid.ofRows
private theorem box27702_11_gram77_right_eq : splitChild? row27702Orientation.signs box27702_11_gram77_run0 0 0 1 11 (86329924782289) true = box27702_11_gram77_right := by decide +kernel

private def box27702_11_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram77_left.bind (run row27702Orientation.signs 8 0x3210403121b061b565b353b143b1b031))).map Grid.toRows)
private def box27702_11_gram78_run0 : Option (Grid 12) := box27702_11_gram78_run0Rows.map Grid.ofRows
private theorem box27702_11_gram78_run0_eq : (box27702_11_gram77_left.bind (run row27702Orientation.signs 8 0x3210403121b061b565b353b143b1b031)) = box27702_11_gram78_run0 := by decide +kernel

private theorem box27702_11_gram78_run : box27702_11_gram77_left.bind (run row27702Orientation.signs 8 0x3210403121b061b565b353b143b1b031) = box27702_11_gram78_run0 :=
  box27702_11_gram78_run0_eq

private def box27702_11_gram78_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram78_run0 0 0 3 11 (-70832876769412) false).map Grid.toRows)
private def box27702_11_gram78_left : Option (Grid 12) := box27702_11_gram78_leftRows.map Grid.ofRows
private theorem box27702_11_gram78_left_eq : splitChild? row27702Orientation.signs box27702_11_gram78_run0 0 0 3 11 (-70832876769412) false = box27702_11_gram78_left := by decide +kernel

private def box27702_11_gram78_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram78_run0 0 0 3 11 (-70832876769412) true).map Grid.toRows)
private def box27702_11_gram78_right : Option (Grid 12) := box27702_11_gram78_rightRows.map Grid.ofRows
private theorem box27702_11_gram78_right_eq : splitChild? row27702Orientation.signs box27702_11_gram78_run0 0 0 3 11 (-70832876769412) true = box27702_11_gram78_right := by decide +kernel

private def box27702_11_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram78_left.bind (run row27702Orientation.signs 32 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b26182613261b321502121303210a29595b365b3928352638163a182613280325361b2618261326121303210a9b8a295ba8565b3928352638163613285b152b15361826132612130321081636132326121303210a9b8613232612130321082b686b365b361b38563326152b021b086b963b961b898b381b361b3ba5353b150b1b031))).map Grid.toRows)
private def box27702_11_gram79_run0 : Option (Grid 12) := box27702_11_gram79_run0Rows.map Grid.ofRows
private theorem box27702_11_gram79_run0_eq : (box27702_11_gram78_left.bind (run row27702Orientation.signs 32 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b26182613261b321502121303210a29595b365b3928352638163a182613280325361b2618261326121303210a9b8a295ba8565b3928352638163613285b152b15361826132612130321081636132326121303210a9b8613232612130321082b686b365b361b38563326152b021b086b963b961b898b381b361b3ba5353b150b1b031)) = box27702_11_gram79_run0 := by decide +kernel

private def box27702_11_gram79_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram79_run0.bind (run row27702Orientation.signs 32 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b26182613261b321502121303210a29595b365b3928352638163a182613280325361b2618261326121303210a9b8a295ba8565b3928352638163613285b152b15361))).map Grid.toRows)
private def box27702_11_gram79_run32 : Option (Grid 12) := box27702_11_gram79_run32Rows.map Grid.ofRows
private theorem box27702_11_gram79_run32_eq : (box27702_11_gram79_run0.bind (run row27702Orientation.signs 32 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b26182613261b321502121303210a29595b365b3928352638163a182613280325361b2618261326121303210a9b8a295ba8565b3928352638163613285b152b15361)) = box27702_11_gram79_run32 := by decide +kernel

private def box27702_11_gram79_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram79_run32.bind (run row27702Orientation.signs 32 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b261))).map Grid.toRows)
private def box27702_11_gram79_run64 : Option (Grid 12) := box27702_11_gram79_run64Rows.map Grid.ofRows
private theorem box27702_11_gram79_run64_eq : (box27702_11_gram79_run32.bind (run row27702Orientation.signs 32 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b261)) = box27702_11_gram79_run64 := by decide +kernel

private def box27702_11_gram79_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram79_run64.bind (run row27702Orientation.signs 16 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3))).map Grid.toRows)
private def box27702_11_gram79_run96 : Option (Grid 12) := box27702_11_gram79_run96Rows.map Grid.ofRows
private theorem box27702_11_gram79_run96_eq : (box27702_11_gram79_run64.bind (run row27702Orientation.signs 16 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3)) = box27702_11_gram79_run96 := by decide +kernel

private theorem box27702_11_gram79_run : box27702_11_gram78_left.bind (run row27702Orientation.signs 112 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b26182613261b321502121303210a29595b365b3928352638163a182613280325361b2618261326121303210a9b8a295ba8565b3928352638163613285b152b15361826132612130321081636132326121303210a9b8613232612130321082b686b365b361b38563326152b021b086b963b961b898b381b361b3ba5353b150b1b031) = box27702_11_gram79_run96 :=
  run_from_eq row27702Orientation.signs 32 80 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b26182613261b321502121303210a29595b365b3928352638163a182613280325361b2618261326121303210a9b8a295ba8565b3928352638163613285b152b15361826132612130321081636132326121303210a9b8613232612130321082b686b365b361b38563326152b021b086b963b961b898b381b361b3ba5353b150b1b031 box27702_11_gram79_run0_eq (run_from_eq row27702Orientation.signs 32 48 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b26182613261b321502121303210a29595b365b3928352638163a182613280325361b2618261326121303210a9b8a295ba8565b3928352638163613285b152b15361 box27702_11_gram79_run32_eq (run_from_eq row27702Orientation.signs 32 16 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b261 box27702_11_gram79_run64_eq (box27702_11_gram79_run96_eq)))

def box27702_11_gram79 : Tree 12 := .close 112 0xa9729742924192314231213043203210a9b842a791b6a295ba8598b395b391b3928385635263ba81536182613261b321a4902130321063b9a9b8a095ba8598b386b395b365b385638163905391b2a182a082613252b142b180b1ba815361b26182613261b321502121303210a29595b365b3928352638163a182613280325361b2618261326121303210a9b8a295ba8565b3928352638163613285b152b15361826132612130321081636132326121303210a9b8613232612130321082b686b365b361b38563326152b021b086b963b961b898b381b361b3ba5353b150b1b031
private theorem box27702_11_gram79_checked : box27702_11_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram78_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram79_run (by decide +kernel)

private def box27702_11_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram78_right.bind (run row27702Orientation.signs 11 0x321032b6b2632163326121b0b21063b861b861b3b031))).map Grid.toRows)
private def box27702_11_gram80_run0 : Option (Grid 12) := box27702_11_gram80_run0Rows.map Grid.ofRows
private theorem box27702_11_gram80_run0_eq : (box27702_11_gram78_right.bind (run row27702Orientation.signs 11 0x321032b6b2632163326121b0b21063b861b861b3b031)) = box27702_11_gram80_run0 := by decide +kernel

private theorem box27702_11_gram80_run : box27702_11_gram78_right.bind (run row27702Orientation.signs 11 0x321032b6b2632163326121b0b21063b861b861b3b031) = box27702_11_gram80_run0 :=
  box27702_11_gram80_run0_eq

def box27702_11_gram80 : Tree 12 := .close 11 0x321032b6b2632163326121b0b21063b861b861b3b031
private theorem box27702_11_gram80_checked : box27702_11_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram78_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram80_run (by decide +kernel)

def box27702_11_gram78 : Tree 12 := .split 8 0x3210403121b061b565b353b143b1b031 3 11 (-70832876769412) box27702_11_gram79 box27702_11_gram80
private theorem box27702_11_gram78_checked : box27702_11_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram77_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram78_run box27702_11_gram78_left_eq box27702_11_gram78_right_eq box27702_11_gram79_checked box27702_11_gram80_checked

private def box27702_11_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram77_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041))).map Grid.toRows)
private def box27702_11_gram81_run0 : Option (Grid 12) := box27702_11_gram81_run0Rows.map Grid.ofRows
private theorem box27702_11_gram81_run0_eq : (box27702_11_gram77_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041)) = box27702_11_gram81_run0 := by decide +kernel

private theorem box27702_11_gram81_run : box27702_11_gram77_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041) = box27702_11_gram81_run0 :=
  box27702_11_gram81_run0_eq

private def box27702_11_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram81_run0 0 0 3 11 (-70832876769412) false).map Grid.toRows)
private def box27702_11_gram81_left : Option (Grid 12) := box27702_11_gram81_leftRows.map Grid.ofRows
private theorem box27702_11_gram81_left_eq : splitChild? row27702Orientation.signs box27702_11_gram81_run0 0 0 3 11 (-70832876769412) false = box27702_11_gram81_left := by decide +kernel

private def box27702_11_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram81_run0 0 0 3 11 (-70832876769412) true).map Grid.toRows)
private def box27702_11_gram81_right : Option (Grid 12) := box27702_11_gram81_rightRows.map Grid.ofRows
private theorem box27702_11_gram81_right_eq : splitChild? row27702Orientation.signs box27702_11_gram81_run0 0 0 3 11 (-70832876769412) true = box27702_11_gram81_right := by decide +kernel

private def box27702_11_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram81_left.bind (run row27702Orientation.signs 3 0x823086b363b9))).map Grid.toRows)
private def box27702_11_gram82_run0 : Option (Grid 12) := box27702_11_gram82_run0Rows.map Grid.ofRows
private theorem box27702_11_gram82_run0_eq : (box27702_11_gram81_left.bind (run row27702Orientation.signs 3 0x823086b363b9)) = box27702_11_gram82_run0 := by decide +kernel

private theorem box27702_11_gram82_run : box27702_11_gram81_left.bind (run row27702Orientation.signs 3 0x823086b363b9) = box27702_11_gram82_run0 :=
  box27702_11_gram82_run0_eq

private def box27702_11_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram82_run0 0 0 1 11 (96468917178487) false).map Grid.toRows)
private def box27702_11_gram82_left : Option (Grid 12) := box27702_11_gram82_leftRows.map Grid.ofRows
private theorem box27702_11_gram82_left_eq : splitChild? row27702Orientation.signs box27702_11_gram82_run0 0 0 1 11 (96468917178487) false = box27702_11_gram82_left := by decide +kernel

private def box27702_11_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram82_run0 0 0 1 11 (96468917178487) true).map Grid.toRows)
private def box27702_11_gram82_right : Option (Grid 12) := box27702_11_gram82_rightRows.map Grid.ofRows
private theorem box27702_11_gram82_right_eq : splitChild? row27702Orientation.signs box27702_11_gram82_run0 0 0 1 11 (96468917178487) true = box27702_11_gram82_right := by decide +kernel

private def box27702_11_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram82_left.bind (run row27702Orientation.signs 32 0xa9b8a1b5ba8521303210b26385b1ba81326121303210326121303210a1b5a0b5ba85816385b132612130321061b83261213032108163a2b1b2615261326121b061b3ba81b26121b0914061b861b595b365b381b3856353b1b031))).map Grid.toRows)
private def box27702_11_gram83_run0 : Option (Grid 12) := box27702_11_gram83_run0Rows.map Grid.ofRows
private theorem box27702_11_gram83_run0_eq : (box27702_11_gram82_left.bind (run row27702Orientation.signs 32 0xa9b8a1b5ba8521303210b26385b1ba81326121303210326121303210a1b5a0b5ba85816385b132612130321061b83261213032108163a2b1b2615261326121b061b3ba81b26121b0914061b861b595b365b381b3856353b1b031)) = box27702_11_gram83_run0 := by decide +kernel

private def box27702_11_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram83_run0.bind (run row27702Orientation.signs 13 0xa9b8a1b5ba8521303210b26385b1ba8132612130321032612130))).map Grid.toRows)
private def box27702_11_gram83_run32 : Option (Grid 12) := box27702_11_gram83_run32Rows.map Grid.ofRows
private theorem box27702_11_gram83_run32_eq : (box27702_11_gram83_run0.bind (run row27702Orientation.signs 13 0xa9b8a1b5ba8521303210b26385b1ba8132612130321032612130)) = box27702_11_gram83_run32 := by decide +kernel

private theorem box27702_11_gram83_run : box27702_11_gram82_left.bind (run row27702Orientation.signs 45 0xa9b8a1b5ba8521303210b26385b1ba81326121303210326121303210a1b5a0b5ba85816385b132612130321061b83261213032108163a2b1b2615261326121b061b3ba81b26121b0914061b861b595b365b381b3856353b1b031) = box27702_11_gram83_run32 :=
  run_from_eq row27702Orientation.signs 32 13 0xa9b8a1b5ba8521303210b26385b1ba81326121303210326121303210a1b5a0b5ba85816385b132612130321061b83261213032108163a2b1b2615261326121b061b3ba81b26121b0914061b861b595b365b381b3856353b1b031 box27702_11_gram83_run0_eq (box27702_11_gram83_run32_eq)

private def box27702_11_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram83_run32 0 0 3 11 (-79845850411110) false).map Grid.toRows)
private def box27702_11_gram83_left : Option (Grid 12) := box27702_11_gram83_leftRows.map Grid.ofRows
private theorem box27702_11_gram83_left_eq : splitChild? row27702Orientation.signs box27702_11_gram83_run32 0 0 3 11 (-79845850411110) false = box27702_11_gram83_left := by decide +kernel

private def box27702_11_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram83_run32 0 0 3 11 (-79845850411110) true).map Grid.toRows)
private def box27702_11_gram83_right : Option (Grid 12) := box27702_11_gram83_rightRows.map Grid.ofRows
private theorem box27702_11_gram83_right_eq : splitChild? row27702Orientation.signs box27702_11_gram83_run32 0 0 3 11 (-79845850411110) true = box27702_11_gram83_right := by decide +kernel

private def box27702_11_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram83_left.bind (run row27702Orientation.signs 32 0x208682a5a295a27485635263a47252b1a281826192414231a49021303210a9b842a7a1b5a095ba8586b365b361b385638163a082a472613243918091ba81a28192618261326142319031403121b0a49063b9a9b8a1b5a095ba8598b386b395b385b365b391b381b361b380b3b263905353b143b150b1ba813261b0313210))).map Grid.toRows)
private def box27702_11_gram84_run0 : Option (Grid 12) := box27702_11_gram84_run0Rows.map Grid.ofRows
private theorem box27702_11_gram84_run0_eq : (box27702_11_gram83_left.bind (run row27702Orientation.signs 32 0x208682a5a295a27485635263a47252b1a281826192414231a49021303210a9b842a7a1b5a095ba8586b365b361b385638163a082a472613243918091ba81a28192618261326142319031403121b0a49063b9a9b8a1b5a095ba8598b386b395b385b365b391b381b361b380b3b263905353b143b150b1ba813261b0313210)) = box27702_11_gram84_run0 := by decide +kernel

private def box27702_11_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram84_run0.bind (run row27702Orientation.signs 31 0x208682a5a295a27485635263a47252b1a281826192414231a49021303210a9b842a7a1b5a095ba8586b365b361b385638163a082a472613243918091ba81))).map Grid.toRows)
private def box27702_11_gram84_run32 : Option (Grid 12) := box27702_11_gram84_run32Rows.map Grid.ofRows
private theorem box27702_11_gram84_run32_eq : (box27702_11_gram84_run0.bind (run row27702Orientation.signs 31 0x208682a5a295a27485635263a47252b1a281826192414231a49021303210a9b842a7a1b5a095ba8586b365b361b385638163a082a472613243918091ba81)) = box27702_11_gram84_run32 := by decide +kernel

private theorem box27702_11_gram84_run : box27702_11_gram83_left.bind (run row27702Orientation.signs 63 0x208682a5a295a27485635263a47252b1a281826192414231a49021303210a9b842a7a1b5a095ba8586b365b361b385638163a082a472613243918091ba81a28192618261326142319031403121b0a49063b9a9b8a1b5a095ba8598b386b395b385b365b391b381b361b380b3b263905353b143b150b1ba813261b0313210) = box27702_11_gram84_run32 :=
  run_from_eq row27702Orientation.signs 32 31 0x208682a5a295a27485635263a47252b1a281826192414231a49021303210a9b842a7a1b5a095ba8586b365b361b385638163a082a472613243918091ba81a28192618261326142319031403121b0a49063b9a9b8a1b5a095ba8598b386b395b385b365b391b381b361b380b3b263905353b143b150b1ba813261b0313210 box27702_11_gram84_run0_eq (box27702_11_gram84_run32_eq)

def box27702_11_gram84 : Tree 12 := .close 63 0x208682a5a295a27485635263a47252b1a281826192414231a49021303210a9b842a7a1b5a095ba8586b365b361b385638163a082a472613243918091ba81a28192618261326142319031403121b0a49063b9a9b8a1b5a095ba8598b386b395b385b365b391b381b361b380b3b263905353b143b150b1ba813261b0313210
private theorem box27702_11_gram84_checked : box27702_11_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram83_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram84_run (by decide +kernel)

private def box27702_11_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram83_right.bind (run row27702Orientation.signs 32 0x924042a7a2955263a47252b1a28192618261423190314031a4902130b210a9b8a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3905353b143b132b150b1ba81b031))).map Grid.toRows)
private def box27702_11_gram85_run0 : Option (Grid 12) := box27702_11_gram85_run0Rows.map Grid.ofRows
private theorem box27702_11_gram85_run0_eq : (box27702_11_gram83_right.bind (run row27702Orientation.signs 32 0x924042a7a2955263a47252b1a28192618261423190314031a4902130b210a9b8a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3905353b143b132b150b1ba81b031)) = box27702_11_gram85_run0 := by decide +kernel

private def box27702_11_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram85_run0.bind (run row27702Orientation.signs 3 0x924042a7a295))).map Grid.toRows)
private def box27702_11_gram85_run32 : Option (Grid 12) := box27702_11_gram85_run32Rows.map Grid.ofRows
private theorem box27702_11_gram85_run32_eq : (box27702_11_gram85_run0.bind (run row27702Orientation.signs 3 0x924042a7a295)) = box27702_11_gram85_run32 := by decide +kernel

private theorem box27702_11_gram85_run : box27702_11_gram83_right.bind (run row27702Orientation.signs 35 0x924042a7a2955263a47252b1a28192618261423190314031a4902130b210a9b8a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3905353b143b132b150b1ba81b031) = box27702_11_gram85_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0x924042a7a2955263a47252b1a28192618261423190314031a4902130b210a9b8a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3905353b143b132b150b1ba81b031 box27702_11_gram85_run0_eq (box27702_11_gram85_run32_eq)

def box27702_11_gram85 : Tree 12 := .close 35 0x924042a7a2955263a47252b1a28192618261423190314031a4902130b210a9b8a1b5a0b5a095ba8598b386b395b385b365b391b381b361b3905353b143b132b150b1ba81b031
private theorem box27702_11_gram85_checked : box27702_11_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram83_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram85_run (by decide +kernel)

def box27702_11_gram83 : Tree 12 := .split 45 0xa9b8a1b5ba8521303210b26385b1ba81326121303210326121303210a1b5a0b5ba85816385b132612130321061b83261213032108163a2b1b2615261326121b061b3ba81b26121b0914061b861b595b365b381b3856353b1b031 3 11 (-79845850411110) box27702_11_gram84 box27702_11_gram85
private theorem box27702_11_gram83_checked : box27702_11_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram82_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram83_run box27702_11_gram83_left_eq box27702_11_gram83_right_eq box27702_11_gram84_checked box27702_11_gram85_checked

private def box27702_11_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram82_right.bind (run row27702Orientation.signs 20 0x21b0b263321021b0b2633210b261403121b09140a1b561b565b361b3849384b153b143b1ba81b031))).map Grid.toRows)
private def box27702_11_gram86_run0 : Option (Grid 12) := box27702_11_gram86_run0Rows.map Grid.ofRows
private theorem box27702_11_gram86_run0_eq : (box27702_11_gram82_right.bind (run row27702Orientation.signs 20 0x21b0b263321021b0b2633210b261403121b09140a1b561b565b361b3849384b153b143b1ba81b031)) = box27702_11_gram86_run0 := by decide +kernel

private theorem box27702_11_gram86_run : box27702_11_gram82_right.bind (run row27702Orientation.signs 20 0x21b0b263321021b0b2633210b261403121b09140a1b561b565b361b3849384b153b143b1ba81b031) = box27702_11_gram86_run0 :=
  box27702_11_gram86_run0_eq

private def box27702_11_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram86_run0 0 0 3 11 (-79845850411110) false).map Grid.toRows)
private def box27702_11_gram86_left : Option (Grid 12) := box27702_11_gram86_leftRows.map Grid.ofRows
private theorem box27702_11_gram86_left_eq : splitChild? row27702Orientation.signs box27702_11_gram86_run0 0 0 3 11 (-79845850411110) false = box27702_11_gram86_left := by decide +kernel

private def box27702_11_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_11_gram86_run0 0 0 3 11 (-79845850411110) true).map Grid.toRows)
private def box27702_11_gram86_right : Option (Grid 12) := box27702_11_gram86_rightRows.map Grid.ofRows
private theorem box27702_11_gram86_right_eq : splitChild? row27702Orientation.signs box27702_11_gram86_run0 0 0 3 11 (-79845850411110) true = box27702_11_gram86_right := by decide +kernel

private def box27702_11_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram86_left.bind (run row27702Orientation.signs 32 0x72a992a7a29797a5a274a972a472a2818261924142b021b075909740b24042a7a27440b2a472706297427642b042a281826121b0b240a9b842a792b66053a47282b1ba816481a281826142b021b0a4b8ba8586b365b381b361b384938563b2638163a2b13261321063b998b395b364b391b361b3905353b143b150b1b031))).map Grid.toRows)
private def box27702_11_gram87_run0 : Option (Grid 12) := box27702_11_gram87_run0Rows.map Grid.ofRows
private theorem box27702_11_gram87_run0_eq : (box27702_11_gram86_left.bind (run row27702Orientation.signs 32 0x72a992a7a29797a5a274a972a472a2818261924142b021b075909740b24042a7a27440b2a472706297427642b042a281826121b0b240a9b842a792b66053a47282b1ba816481a281826142b021b0a4b8ba8586b365b381b361b384938563b2638163a2b13261321063b998b395b364b391b361b3905353b143b150b1b031)) = box27702_11_gram87_run0 := by decide +kernel

private def box27702_11_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram87_run0.bind (run row27702Orientation.signs 31 0x72a992a7a29797a5a274a972a472a2818261924142b021b075909740b24042a7a27440b2a472706297427642b042a281826121b0b240a9b842a792b66053))).map Grid.toRows)
private def box27702_11_gram87_run32 : Option (Grid 12) := box27702_11_gram87_run32Rows.map Grid.ofRows
private theorem box27702_11_gram87_run32_eq : (box27702_11_gram87_run0.bind (run row27702Orientation.signs 31 0x72a992a7a29797a5a274a972a472a2818261924142b021b075909740b24042a7a27440b2a472706297427642b042a281826121b0b240a9b842a792b66053)) = box27702_11_gram87_run32 := by decide +kernel

private theorem box27702_11_gram87_run : box27702_11_gram86_left.bind (run row27702Orientation.signs 63 0x72a992a7a29797a5a274a972a472a2818261924142b021b075909740b24042a7a27440b2a472706297427642b042a281826121b0b240a9b842a792b66053a47282b1ba816481a281826142b021b0a4b8ba8586b365b381b361b384938563b2638163a2b13261321063b998b395b364b391b361b3905353b143b150b1b031) = box27702_11_gram87_run32 :=
  run_from_eq row27702Orientation.signs 32 31 0x72a992a7a29797a5a274a972a472a2818261924142b021b075909740b24042a7a27440b2a472706297427642b042a281826121b0b240a9b842a792b66053a47282b1ba816481a281826142b021b0a4b8ba8586b365b381b361b384938563b2638163a2b13261321063b998b395b364b391b361b3905353b143b150b1b031 box27702_11_gram87_run0_eq (box27702_11_gram87_run32_eq)

def box27702_11_gram87 : Tree 12 := .close 63 0x72a992a7a29797a5a274a972a472a2818261924142b021b075909740b24042a7a27440b2a472706297427642b042a281826121b0b240a9b842a792b66053a47282b1ba816481a281826142b021b0a4b8ba8586b365b381b361b384938563b2638163a2b13261321063b998b395b364b391b361b3905353b143b150b1b031
private theorem box27702_11_gram87_checked : box27702_11_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram86_left = true :=
  Tree.checkToFrom_close_eq box27702_11_gram87_run (by decide +kernel)

private def box27702_11_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram86_right.bind (run row27702Orientation.signs 32 0x218682a5a27485635263a47282a1a28182614231a49021303210a9b861b852a842a7a1b5a095ba8586b365b385638163a082a4728091ba81a481a281428182613261903142b021b063b9a9b861b8a1b5ba8598b386b395b385b365b391b381b361b380b38563b26353b132b150b1b0313210))).map Grid.toRows)
private def box27702_11_gram88_run0 : Option (Grid 12) := box27702_11_gram88_run0Rows.map Grid.ofRows
private theorem box27702_11_gram88_run0_eq : (box27702_11_gram86_right.bind (run row27702Orientation.signs 32 0x218682a5a27485635263a47282a1a28182614231a49021303210a9b861b852a842a7a1b5a095ba8586b365b385638163a082a4728091ba81a481a281428182613261903142b021b063b9a9b861b8a1b5ba8598b386b395b385b365b391b381b361b380b38563b26353b132b150b1b0313210)) = box27702_11_gram88_run0 := by decide +kernel

private def box27702_11_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram88_run0.bind (run row27702Orientation.signs 25 0x218682a5a27485635263a47282a1a28182614231a49021303210a9b861b852a842a7a1b5a095ba8586b365b385638163a082))).map Grid.toRows)
private def box27702_11_gram88_run32 : Option (Grid 12) := box27702_11_gram88_run32Rows.map Grid.ofRows
private theorem box27702_11_gram88_run32_eq : (box27702_11_gram88_run0.bind (run row27702Orientation.signs 25 0x218682a5a27485635263a47282a1a28182614231a49021303210a9b861b852a842a7a1b5a095ba8586b365b385638163a082)) = box27702_11_gram88_run32 := by decide +kernel

private theorem box27702_11_gram88_run : box27702_11_gram86_right.bind (run row27702Orientation.signs 57 0x218682a5a27485635263a47282a1a28182614231a49021303210a9b861b852a842a7a1b5a095ba8586b365b385638163a082a4728091ba81a481a281428182613261903142b021b063b9a9b861b8a1b5ba8598b386b395b385b365b391b381b361b380b38563b26353b132b150b1b0313210) = box27702_11_gram88_run32 :=
  run_from_eq row27702Orientation.signs 32 25 0x218682a5a27485635263a47282a1a28182614231a49021303210a9b861b852a842a7a1b5a095ba8586b365b385638163a082a4728091ba81a481a281428182613261903142b021b063b9a9b861b8a1b5ba8598b386b395b385b365b391b381b361b380b38563b26353b132b150b1b0313210 box27702_11_gram88_run0_eq (box27702_11_gram88_run32_eq)

def box27702_11_gram88 : Tree 12 := .close 57 0x218682a5a27485635263a47282a1a28182614231a49021303210a9b861b852a842a7a1b5a095ba8586b365b385638163a082a4728091ba81a481a281428182613261903142b021b063b9a9b861b8a1b5ba8598b386b395b385b365b391b381b361b380b38563b26353b132b150b1b0313210
private theorem box27702_11_gram88_checked : box27702_11_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram86_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram88_run (by decide +kernel)

def box27702_11_gram86 : Tree 12 := .split 20 0x21b0b263321021b0b2633210b261403121b09140a1b561b565b361b3849384b153b143b1ba81b031 3 11 (-79845850411110) box27702_11_gram87 box27702_11_gram88
private theorem box27702_11_gram86_checked : box27702_11_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram82_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram86_run box27702_11_gram86_left_eq box27702_11_gram86_right_eq box27702_11_gram87_checked box27702_11_gram88_checked

def box27702_11_gram82 : Tree 12 := .split 3 0x823086b363b9 1 11 (96468917178487) box27702_11_gram83 box27702_11_gram86
private theorem box27702_11_gram82_checked : box27702_11_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram81_left = true :=
  Tree.checkToFrom_split_eq box27702_11_gram82_run box27702_11_gram82_left_eq box27702_11_gram82_right_eq box27702_11_gram83_checked box27702_11_gram86_checked

private def box27702_11_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_11_gram81_right.bind (run row27702Orientation.signs 9 0xb98383b993b8b39898b3b39898b3b39898b3))).map Grid.toRows)
private def box27702_11_gram89_run0 : Option (Grid 12) := box27702_11_gram89_run0Rows.map Grid.ofRows
private theorem box27702_11_gram89_run0_eq : (box27702_11_gram81_right.bind (run row27702Orientation.signs 9 0xb98383b993b8b39898b3b39898b3b39898b3)) = box27702_11_gram89_run0 := by decide +kernel

private theorem box27702_11_gram89_run : box27702_11_gram81_right.bind (run row27702Orientation.signs 9 0xb98383b993b8b39898b3b39898b3b39898b3) = box27702_11_gram89_run0 :=
  box27702_11_gram89_run0_eq

def box27702_11_gram89 : Tree 12 := .close 9 0xb98383b993b8b39898b3b39898b3b39898b3
private theorem box27702_11_gram89_checked : box27702_11_gram89.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram81_right = true :=
  Tree.checkToFrom_close_eq box27702_11_gram89_run (by decide +kernel)

def box27702_11_gram81 : Tree 12 := .split 3 0xa1b5ba81b041 3 11 (-70832876769412) box27702_11_gram82 box27702_11_gram89
private theorem box27702_11_gram81_checked : box27702_11_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram77_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram81_run box27702_11_gram81_left_eq box27702_11_gram81_right_eq box27702_11_gram82_checked box27702_11_gram89_checked

def box27702_11_gram77 : Tree 12 := .split 11 0xb38686b963b9b38698b386b963b943b9b38698b386b3 1 11 (86329924782289) box27702_11_gram78 box27702_11_gram81
theorem box27702_11_gram77_checked : box27702_11_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_11_gram47_right = true :=
  Tree.checkToFrom_split_eq box27702_11_gram77_run box27702_11_gram77_left_eq box27702_11_gram77_right_eq box27702_11_gram78_checked box27702_11_gram81_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
