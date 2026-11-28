module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box06.Bounds

/-! # Gram checks for row 27702 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_6_gram67_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram43_right.bind (run row27702Orientation.signs 7 0x63b9b38686b963b9b38698b363b9))).map Grid.toRows)
private def box27702_6_gram67_run0 : Option (Grid 12) := box27702_6_gram67_run0Rows.map Grid.ofRows
private theorem box27702_6_gram67_run0_eq : (box27702_6_gram43_right.bind (run row27702Orientation.signs 7 0x63b9b38686b963b9b38698b363b9)) = box27702_6_gram67_run0 := by decide +kernel

private theorem box27702_6_gram67_run : box27702_6_gram43_right.bind (run row27702Orientation.signs 7 0x63b9b38686b963b9b38698b363b9) = box27702_6_gram67_run0 :=
  box27702_6_gram67_run0_eq

private def box27702_6_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram67_run0 0 0 1 11 (84361777975328) false).map Grid.toRows)
private def box27702_6_gram67_left : Option (Grid 12) := box27702_6_gram67_leftRows.map Grid.ofRows
private theorem box27702_6_gram67_left_eq : splitChild? row27702Orientation.signs box27702_6_gram67_run0 0 0 1 11 (84361777975328) false = box27702_6_gram67_left := by decide +kernel

private def box27702_6_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram67_run0 0 0 1 11 (84361777975328) true).map Grid.toRows)
private def box27702_6_gram67_right : Option (Grid 12) := box27702_6_gram67_rightRows.map Grid.ofRows
private theorem box27702_6_gram67_right_eq : splitChild? row27702Orientation.signs box27702_6_gram67_run0 0 0 1 11 (84361777975328) true = box27702_6_gram67_right := by decide +kernel

private def box27702_6_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram67_left.bind (run row27702Orientation.signs 32 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332b12130321032b6b263b2612130321032b661b321b0b21061b565b3b031))).map Grid.toRows)
private def box27702_6_gram68_run0 : Option (Grid 12) := box27702_6_gram68_run0Rows.map Grid.ofRows
private theorem box27702_6_gram68_run0_eq : (box27702_6_gram67_left.bind (run row27702Orientation.signs 32 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332b12130321032b6b263b2612130321032b661b321b0b21061b565b3b031)) = box27702_6_gram68_run0 := by decide +kernel

private def box27702_6_gram68_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram68_run0.bind (run row27702Orientation.signs 8 0xb1626132b2312130321063b932b1b261))).map Grid.toRows)
private def box27702_6_gram68_run32 : Option (Grid 12) := box27702_6_gram68_run32Rows.map Grid.ofRows
private theorem box27702_6_gram68_run32_eq : (box27702_6_gram68_run0.bind (run row27702Orientation.signs 8 0xb1626132b2312130321063b932b1b261)) = box27702_6_gram68_run32 := by decide +kernel

private theorem box27702_6_gram68_run : box27702_6_gram67_left.bind (run row27702Orientation.signs 40 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332b12130321032b6b263b2612130321032b661b321b0b21061b565b3b031) = box27702_6_gram68_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332b12130321032b6b263b2612130321032b661b321b0b21061b565b3b031 box27702_6_gram68_run0_eq (box27702_6_gram68_run32_eq)

def box27702_6_gram68 : Tree 12 := .close 40 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332b12130321032b6b263b2612130321032b661b321b0b21061b565b3b031
private theorem box27702_6_gram68_checked : box27702_6_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram67_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram68_run (by decide +kernel)

private def box27702_6_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram67_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041))).map Grid.toRows)
private def box27702_6_gram69_run0 : Option (Grid 12) := box27702_6_gram69_run0Rows.map Grid.ofRows
private theorem box27702_6_gram69_run0_eq : (box27702_6_gram67_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041)) = box27702_6_gram69_run0 := by decide +kernel

private theorem box27702_6_gram69_run : box27702_6_gram67_right.bind (run row27702Orientation.signs 6 0x321021b0b031a1b5ba81b041) = box27702_6_gram69_run0 :=
  box27702_6_gram69_run0_eq

private def box27702_6_gram69_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram69_run0 0 0 3 11 (-67012219249739) false).map Grid.toRows)
private def box27702_6_gram69_left : Option (Grid 12) := box27702_6_gram69_leftRows.map Grid.ofRows
private theorem box27702_6_gram69_left_eq : splitChild? row27702Orientation.signs box27702_6_gram69_run0 0 0 3 11 (-67012219249739) false = box27702_6_gram69_left := by decide +kernel

private def box27702_6_gram69_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram69_run0 0 0 3 11 (-67012219249739) true).map Grid.toRows)
private def box27702_6_gram69_right : Option (Grid 12) := box27702_6_gram69_rightRows.map Grid.ofRows
private theorem box27702_6_gram69_right_eq : splitChild? row27702Orientation.signs box27702_6_gram69_run0 0 0 3 11 (-67012219249739) true = box27702_6_gram69_right := by decide +kernel

private def box27702_6_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram69_left.bind (run row27702Orientation.signs 32 0x91b6b26381636132326121303210613232612130321061323261213032106132326121303210613232615490213032106132a2b1ba813261502121303210b2635263816361323261213032106132326121303210326121303210326121b086b361b38563b263526163b961b882b661b598b365b353b1b031))).map Grid.toRows)
private def box27702_6_gram70_run0 : Option (Grid 12) := box27702_6_gram70_run0Rows.map Grid.ofRows
private theorem box27702_6_gram70_run0_eq : (box27702_6_gram69_left.bind (run row27702Orientation.signs 32 0x91b6b26381636132326121303210613232612130321061323261213032106132326121303210613232615490213032106132a2b1ba813261502121303210b2635263816361323261213032106132326121303210326121303210326121b086b361b38563b263526163b961b882b661b598b365b353b1b031)) = box27702_6_gram70_run0 := by decide +kernel

private def box27702_6_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram70_run0.bind (run row27702Orientation.signs 28 0x91b6b26381636132326121303210613232612130321061323261213032106132326121303210613232615490213032106132a2b1ba813261))).map Grid.toRows)
private def box27702_6_gram70_run32 : Option (Grid 12) := box27702_6_gram70_run32Rows.map Grid.ofRows
private theorem box27702_6_gram70_run32_eq : (box27702_6_gram70_run0.bind (run row27702Orientation.signs 28 0x91b6b26381636132326121303210613232612130321061323261213032106132326121303210613232615490213032106132a2b1ba813261)) = box27702_6_gram70_run32 := by decide +kernel

private theorem box27702_6_gram70_run : box27702_6_gram69_left.bind (run row27702Orientation.signs 60 0x91b6b26381636132326121303210613232612130321061323261213032106132326121303210613232615490213032106132a2b1ba813261502121303210b2635263816361323261213032106132326121303210326121303210326121b086b361b38563b263526163b961b882b661b598b365b353b1b031) = box27702_6_gram70_run32 :=
  run_from_eq row27702Orientation.signs 32 28 0x91b6b26381636132326121303210613232612130321061323261213032106132326121303210613232615490213032106132a2b1ba813261502121303210b2635263816361323261213032106132326121303210326121303210326121b086b361b38563b263526163b961b882b661b598b365b353b1b031 box27702_6_gram70_run0_eq (box27702_6_gram70_run32_eq)

private def box27702_6_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram70_run32 0 0 1 11 (95078056290220) false).map Grid.toRows)
private def box27702_6_gram70_left : Option (Grid 12) := box27702_6_gram70_leftRows.map Grid.ofRows
private theorem box27702_6_gram70_left_eq : splitChild? row27702Orientation.signs box27702_6_gram70_run32 0 0 1 11 (95078056290220) false = box27702_6_gram70_left := by decide +kernel

private def box27702_6_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_6_gram70_run32 0 0 1 11 (95078056290220) true).map Grid.toRows)
private def box27702_6_gram70_right : Option (Grid 12) := box27702_6_gram70_rightRows.map Grid.ofRows
private theorem box27702_6_gram70_right_eq : splitChild? row27702Orientation.signs box27702_6_gram70_run32 0 0 1 11 (95078056290220) true = box27702_6_gram70_right := by decide +kernel

private def box27702_6_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram70_left.bind (run row27702Orientation.signs 32 0xa15454a3a382a182a472a35252b182a1a281b261826132615341423154214321a490a94021303210a9b852a842a7a1b5a0b5ba85856381639053a182a082a472ba3261328032a2815361b26182613261423140315021a49021303210a9b8a3b8a1b5a0b5ba8565b361b380b3526381639053a082613285b154b153b143b182b132b180b150b1a2818261b03121303210))).map Grid.toRows)
private def box27702_6_gram71_run0 : Option (Grid 12) := box27702_6_gram71_run0Rows.map Grid.ofRows
private theorem box27702_6_gram71_run0_eq : (box27702_6_gram70_left.bind (run row27702Orientation.signs 32 0xa15454a3a382a182a472a35252b182a1a281b261826132615341423154214321a490a94021303210a9b852a842a7a1b5a0b5ba85856381639053a182a082a472ba3261328032a2815361b26182613261423140315021a49021303210a9b8a3b8a1b5a0b5ba8565b361b380b3526381639053a082613285b154b153b143b182b132b180b150b1a2818261b03121303210)) = box27702_6_gram71_run0 := by decide +kernel

private def box27702_6_gram71_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram71_run0.bind (run row27702Orientation.signs 32 0xa15454a3a382a182a472a35252b182a1a281b261826132615341423154214321a490a94021303210a9b852a842a7a1b5a0b5ba85856381639053a182a082a472ba3261328032a2815361b26182613261))).map Grid.toRows)
private def box27702_6_gram71_run32 : Option (Grid 12) := box27702_6_gram71_run32Rows.map Grid.ofRows
private theorem box27702_6_gram71_run32_eq : (box27702_6_gram71_run0.bind (run row27702Orientation.signs 32 0xa15454a3a382a182a472a35252b182a1a281b261826132615341423154214321a490a94021303210a9b852a842a7a1b5a0b5ba85856381639053a182a082a472ba3261328032a2815361b26182613261)) = box27702_6_gram71_run32 := by decide +kernel

private def box27702_6_gram71_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram71_run32.bind (run row27702Orientation.signs 8 0xa15454a3a382a182a472a35252b182a1))).map Grid.toRows)
private def box27702_6_gram71_run64 : Option (Grid 12) := box27702_6_gram71_run64Rows.map Grid.ofRows
private theorem box27702_6_gram71_run64_eq : (box27702_6_gram71_run32.bind (run row27702Orientation.signs 8 0xa15454a3a382a182a472a35252b182a1)) = box27702_6_gram71_run64 := by decide +kernel

private theorem box27702_6_gram71_run : box27702_6_gram70_left.bind (run row27702Orientation.signs 72 0xa15454a3a382a182a472a35252b182a1a281b261826132615341423154214321a490a94021303210a9b852a842a7a1b5a0b5ba85856381639053a182a082a472ba3261328032a2815361b26182613261423140315021a49021303210a9b8a3b8a1b5a0b5ba8565b361b380b3526381639053a082613285b154b153b143b182b132b180b150b1a2818261b03121303210) = box27702_6_gram71_run64 :=
  run_from_eq row27702Orientation.signs 32 40 0xa15454a3a382a182a472a35252b182a1a281b261826132615341423154214321a490a94021303210a9b852a842a7a1b5a0b5ba85856381639053a182a082a472ba3261328032a2815361b26182613261423140315021a49021303210a9b8a3b8a1b5a0b5ba8565b361b380b3526381639053a082613285b154b153b143b182b132b180b150b1a2818261b03121303210 box27702_6_gram71_run0_eq (run_from_eq row27702Orientation.signs 32 8 0xa15454a3a382a182a472a35252b182a1a281b261826132615341423154214321a490a94021303210a9b852a842a7a1b5a0b5ba85856381639053a182a082a472ba3261328032a2815361b26182613261 box27702_6_gram71_run32_eq (box27702_6_gram71_run64_eq))

def box27702_6_gram71 : Tree 12 := .close 72 0xa15454a3a382a182a472a35252b182a1a281b261826132615341423154214321a490a94021303210a9b852a842a7a1b5a0b5ba85856381639053a182a082a472ba3261328032a2815361b26182613261423140315021a49021303210a9b8a3b8a1b5a0b5ba8565b361b380b3526381639053a082613285b154b153b143b182b132b180b150b1a2818261b03121303210
private theorem box27702_6_gram71_checked : box27702_6_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram70_left = true :=
  Tree.checkToFrom_close_eq box27702_6_gram71_run (by decide +kernel)

private def box27702_6_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram70_right.bind (run row27702Orientation.signs 32 0x9241924042a792b6a472a2818261a490a9b842a7a1b5a0b5a082a472613282b18091ba81a28182614231ba2121303210a1b591b380b3b263905353b143b182b150b1ba813261b03121303210))).map Grid.toRows)
private def box27702_6_gram72_run0 : Option (Grid 12) := box27702_6_gram72_run0Rows.map Grid.ofRows
private theorem box27702_6_gram72_run0_eq : (box27702_6_gram70_right.bind (run row27702Orientation.signs 32 0x9241924042a792b6a472a2818261a490a9b842a7a1b5a0b5a082a472613282b18091ba81a28182614231ba2121303210a1b591b380b3b263905353b143b182b150b1ba813261b03121303210)) = box27702_6_gram72_run0 := by decide +kernel

private def box27702_6_gram72_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram72_run0.bind (run row27702Orientation.signs 6 0x9241924042a792b6a472a281))).map Grid.toRows)
private def box27702_6_gram72_run32 : Option (Grid 12) := box27702_6_gram72_run32Rows.map Grid.ofRows
private theorem box27702_6_gram72_run32_eq : (box27702_6_gram72_run0.bind (run row27702Orientation.signs 6 0x9241924042a792b6a472a281)) = box27702_6_gram72_run32 := by decide +kernel

private theorem box27702_6_gram72_run : box27702_6_gram70_right.bind (run row27702Orientation.signs 38 0x9241924042a792b6a472a2818261a490a9b842a7a1b5a0b5a082a472613282b18091ba81a28182614231ba2121303210a1b591b380b3b263905353b143b182b150b1ba813261b03121303210) = box27702_6_gram72_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0x9241924042a792b6a472a2818261a490a9b842a7a1b5a0b5a082a472613282b18091ba81a28182614231ba2121303210a1b591b380b3b263905353b143b182b150b1ba813261b03121303210 box27702_6_gram72_run0_eq (box27702_6_gram72_run32_eq)

def box27702_6_gram72 : Tree 12 := .close 38 0x9241924042a792b6a472a2818261a490a9b842a7a1b5a0b5a082a472613282b18091ba81a28182614231ba2121303210a1b591b380b3b263905353b143b182b150b1ba813261b03121303210
private theorem box27702_6_gram72_checked : box27702_6_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram72_run (by decide +kernel)

def box27702_6_gram70 : Tree 12 := .split 60 0x91b6b26381636132326121303210613232612130321061323261213032106132326121303210613232615490213032106132a2b1ba813261502121303210b2635263816361323261213032106132326121303210326121303210326121b086b361b38563b263526163b961b882b661b598b365b353b1b031 1 11 (95078056290220) box27702_6_gram71 box27702_6_gram72
private theorem box27702_6_gram70_checked : box27702_6_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram69_left = true :=
  Tree.checkToFrom_split_eq box27702_6_gram70_run box27702_6_gram70_left_eq box27702_6_gram70_right_eq box27702_6_gram71_checked box27702_6_gram72_checked

private def box27702_6_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram69_right.bind (run row27702Orientation.signs 32 0x82a5a29595b38563526353618261526121303210a9b861b892b632b6b386ba8565b361b38563b263816353b121b0b21086b963b861b8b39882b661b598b365b353b1b031))).map Grid.toRows)
private def box27702_6_gram73_run0 : Option (Grid 12) := box27702_6_gram73_run0Rows.map Grid.ofRows
private theorem box27702_6_gram73_run0_eq : (box27702_6_gram69_right.bind (run row27702Orientation.signs 32 0x82a5a29595b38563526353618261526121303210a9b861b892b632b6b386ba8565b361b38563b263816353b121b0b21086b963b861b8b39882b661b598b365b353b1b031)) = box27702_6_gram73_run0 := by decide +kernel

private def box27702_6_gram73_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_6_gram73_run0.bind (run row27702Orientation.signs 2 0x82a5a295))).map Grid.toRows)
private def box27702_6_gram73_run32 : Option (Grid 12) := box27702_6_gram73_run32Rows.map Grid.ofRows
private theorem box27702_6_gram73_run32_eq : (box27702_6_gram73_run0.bind (run row27702Orientation.signs 2 0x82a5a295)) = box27702_6_gram73_run32 := by decide +kernel

private theorem box27702_6_gram73_run : box27702_6_gram69_right.bind (run row27702Orientation.signs 34 0x82a5a29595b38563526353618261526121303210a9b861b892b632b6b386ba8565b361b38563b263816353b121b0b21086b963b861b8b39882b661b598b365b353b1b031) = box27702_6_gram73_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x82a5a29595b38563526353618261526121303210a9b861b892b632b6b386ba8565b361b38563b263816353b121b0b21086b963b861b8b39882b661b598b365b353b1b031 box27702_6_gram73_run0_eq (box27702_6_gram73_run32_eq)

def box27702_6_gram73 : Tree 12 := .close 34 0x82a5a29595b38563526353618261526121303210a9b861b892b632b6b386ba8565b361b38563b263816353b121b0b21086b963b861b8b39882b661b598b365b353b1b031
private theorem box27702_6_gram73_checked : box27702_6_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram69_right = true :=
  Tree.checkToFrom_close_eq box27702_6_gram73_run (by decide +kernel)

def box27702_6_gram69 : Tree 12 := .split 6 0x321021b0b031a1b5ba81b041 3 11 (-67012219249739) box27702_6_gram70 box27702_6_gram73
private theorem box27702_6_gram69_checked : box27702_6_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram67_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram69_run box27702_6_gram69_left_eq box27702_6_gram69_right_eq box27702_6_gram70_checked box27702_6_gram73_checked

def box27702_6_gram67 : Tree 12 := .split 7 0x63b9b38686b963b9b38698b363b9 1 11 (84361777975328) box27702_6_gram68 box27702_6_gram69
theorem box27702_6_gram67_checked : box27702_6_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_6_gram43_right = true :=
  Tree.checkToFrom_split_eq box27702_6_gram67_run box27702_6_gram67_left_eq box27702_6_gram67_right_eq box27702_6_gram68_checked box27702_6_gram69_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
