module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box08.Bounds

/-! # Gram checks for row 27702 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_8_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram47_right.bind (run row27702Orientation.signs 27 0x63b9b38686b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b363b9))).map Grid.toRows)
private def box27702_8_gram75_run0 : Option (Grid 12) := box27702_8_gram75_run0Rows.map Grid.ofRows
private theorem box27702_8_gram75_run0_eq : (box27702_8_gram47_right.bind (run row27702Orientation.signs 27 0x63b9b38686b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b363b9)) = box27702_8_gram75_run0 := by decide +kernel

private theorem box27702_8_gram75_run : box27702_8_gram47_right.bind (run row27702Orientation.signs 27 0x63b9b38686b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b363b9) = box27702_8_gram75_run0 :=
  box27702_8_gram75_run0_eq

private def box27702_8_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram75_run0 0 0 1 11 (85159430561877) false).map Grid.toRows)
private def box27702_8_gram75_left : Option (Grid 12) := box27702_8_gram75_leftRows.map Grid.ofRows
private theorem box27702_8_gram75_left_eq : splitChild? row27702Orientation.signs box27702_8_gram75_run0 0 0 1 11 (85159430561877) false = box27702_8_gram75_left := by decide +kernel

private def box27702_8_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram75_run0 0 0 1 11 (85159430561877) true).map Grid.toRows)
private def box27702_8_gram75_right : Option (Grid 12) := box27702_8_gram75_rightRows.map Grid.ofRows
private theorem box27702_8_gram75_right_eq : splitChild? row27702Orientation.signs box27702_8_gram75_run0 0 0 1 11 (85159430561877) true = box27702_8_gram75_right := by decide +kernel

private def box27702_8_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram75_left.bind (run row27702Orientation.signs 32 0x613232b121303210b26332b121303210b26332b121303210b26332b121303210b26332b121303210b26332612130321032b1213061b8b263816332b1321061b8b2638163326121b061b8b2968163321092b661b321b0b21061b565b353b1b031))).map Grid.toRows)
private def box27702_8_gram76_run0 : Option (Grid 12) := box27702_8_gram76_run0Rows.map Grid.ofRows
private theorem box27702_8_gram76_run0_eq : (box27702_8_gram75_left.bind (run row27702Orientation.signs 32 0x613232b121303210b26332b121303210b26332b121303210b26332b121303210b26332b121303210b26332612130321032b1213061b8b263816332b1321061b8b2638163326121b061b8b2968163321092b661b321b0b21061b565b353b1b031)) = box27702_8_gram76_run0 := by decide +kernel

private def box27702_8_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram76_run0.bind (run row27702Orientation.signs 16 0x613232b121303210b26332b121303210b26332b121303210b26332b121303210))).map Grid.toRows)
private def box27702_8_gram76_run32 : Option (Grid 12) := box27702_8_gram76_run32Rows.map Grid.ofRows
private theorem box27702_8_gram76_run32_eq : (box27702_8_gram76_run0.bind (run row27702Orientation.signs 16 0x613232b121303210b26332b121303210b26332b121303210b26332b121303210)) = box27702_8_gram76_run32 := by decide +kernel

private theorem box27702_8_gram76_run : box27702_8_gram75_left.bind (run row27702Orientation.signs 48 0x613232b121303210b26332b121303210b26332b121303210b26332b121303210b26332b121303210b26332612130321032b1213061b8b263816332b1321061b8b2638163326121b061b8b2968163321092b661b321b0b21061b565b353b1b031) = box27702_8_gram76_run32 :=
  run_from_eq row27702Orientation.signs 32 16 0x613232b121303210b26332b121303210b26332b121303210b26332b121303210b26332b121303210b26332612130321032b1213061b8b263816332b1321061b8b2638163326121b061b8b2968163321092b661b321b0b21061b565b353b1b031 box27702_8_gram76_run0_eq (box27702_8_gram76_run32_eq)

private def box27702_8_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram76_run32 0 0 3 11 (-68530589985706) false).map Grid.toRows)
private def box27702_8_gram76_left : Option (Grid 12) := box27702_8_gram76_leftRows.map Grid.ofRows
private theorem box27702_8_gram76_left_eq : splitChild? row27702Orientation.signs box27702_8_gram76_run32 0 0 3 11 (-68530589985706) false = box27702_8_gram76_left := by decide +kernel

private def box27702_8_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram76_run32 0 0 3 11 (-68530589985706) true).map Grid.toRows)
private def box27702_8_gram76_right : Option (Grid 12) := box27702_8_gram76_rightRows.map Grid.ofRows
private theorem box27702_8_gram76_right_eq : splitChild? row27702Orientation.signs box27702_8_gram76_run32 0 0 3 11 (-68530589985706) true = box27702_8_gram76_right := by decide +kernel

private def box27702_8_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram76_left.bind (run row27702Orientation.signs 31 0x31b2b362b162613232b1b261b2312130321063b961b3b1326132b2613261b231b32121303210b2632163613232612130321063b961b36132326121303210))).map Grid.toRows)
private def box27702_8_gram77_run0 : Option (Grid 12) := box27702_8_gram77_run0Rows.map Grid.ofRows
private theorem box27702_8_gram77_run0_eq : (box27702_8_gram76_left.bind (run row27702Orientation.signs 31 0x31b2b362b162613232b1b261b2312130321063b961b3b1326132b2613261b231b32121303210b2632163613232612130321063b961b36132326121303210)) = box27702_8_gram77_run0 := by decide +kernel

private theorem box27702_8_gram77_run : box27702_8_gram76_left.bind (run row27702Orientation.signs 31 0x31b2b362b162613232b1b261b2312130321063b961b3b1326132b2613261b231b32121303210b2632163613232612130321063b961b36132326121303210) = box27702_8_gram77_run0 :=
  box27702_8_gram77_run0_eq

def box27702_8_gram77 : Tree 12 := .close 31 0x31b2b362b162613232b1b261b2312130321063b961b3b1326132b2613261b231b32121303210b2632163613232612130321063b961b36132326121303210
private theorem box27702_8_gram77_checked : box27702_8_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram76_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram77_run (by decide +kernel)

private def box27702_8_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram76_right.bind (run row27702Orientation.signs 10 0x321032b9b39892b698b321b3b26332b1b2313210))).map Grid.toRows)
private def box27702_8_gram78_run0 : Option (Grid 12) := box27702_8_gram78_run0Rows.map Grid.ofRows
private theorem box27702_8_gram78_run0_eq : (box27702_8_gram76_right.bind (run row27702Orientation.signs 10 0x321032b9b39892b698b321b3b26332b1b2313210)) = box27702_8_gram78_run0 := by decide +kernel

private theorem box27702_8_gram78_run : box27702_8_gram76_right.bind (run row27702Orientation.signs 10 0x321032b9b39892b698b321b3b26332b1b2313210) = box27702_8_gram78_run0 :=
  box27702_8_gram78_run0_eq

def box27702_8_gram78 : Tree 12 := .close 10 0x321032b9b39892b698b321b3b26332b1b2313210
private theorem box27702_8_gram78_checked : box27702_8_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram76_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram78_run (by decide +kernel)

def box27702_8_gram76 : Tree 12 := .split 48 0x613232b121303210b26332b121303210b26332b121303210b26332b121303210b26332b121303210b26332612130321032b1213061b8b263816332b1321061b8b2638163326121b061b8b2968163321092b661b321b0b21061b565b353b1b031 3 11 (-68530589985706) box27702_8_gram77 box27702_8_gram78
private theorem box27702_8_gram76_checked : box27702_8_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram75_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram76_run box27702_8_gram76_left_eq box27702_8_gram76_right_eq box27702_8_gram77_checked box27702_8_gram78_checked

private def box27702_8_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram75_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041))).map Grid.toRows)
private def box27702_8_gram79_run0 : Option (Grid 12) := box27702_8_gram79_run0Rows.map Grid.ofRows
private theorem box27702_8_gram79_run0_eq : (box27702_8_gram75_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041)) = box27702_8_gram79_run0 := by decide +kernel

private theorem box27702_8_gram79_run : box27702_8_gram75_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041) = box27702_8_gram79_run0 :=
  box27702_8_gram79_run0_eq

private def box27702_8_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram79_run0 0 0 3 11 (-68530589985706) false).map Grid.toRows)
private def box27702_8_gram79_left : Option (Grid 12) := box27702_8_gram79_leftRows.map Grid.ofRows
private theorem box27702_8_gram79_left_eq : splitChild? row27702Orientation.signs box27702_8_gram79_run0 0 0 3 11 (-68530589985706) false = box27702_8_gram79_left := by decide +kernel

private def box27702_8_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram79_run0 0 0 3 11 (-68530589985706) true).map Grid.toRows)
private def box27702_8_gram79_right : Option (Grid 12) := box27702_8_gram79_rightRows.map Grid.ofRows
private theorem box27702_8_gram79_right_eq : splitChild? row27702Orientation.signs box27702_8_gram79_run0 0 0 3 11 (-68530589985706) true = box27702_8_gram79_right := by decide +kernel

private def box27702_8_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram79_left.bind (run row27702Orientation.signs 12 0xb263321086b352b021b063b961b598b365b353b150b1b031))).map Grid.toRows)
private def box27702_8_gram80_run0 : Option (Grid 12) := box27702_8_gram80_run0Rows.map Grid.ofRows
private theorem box27702_8_gram80_run0_eq : (box27702_8_gram79_left.bind (run row27702Orientation.signs 12 0xb263321086b352b021b063b961b598b365b353b150b1b031)) = box27702_8_gram80_run0 := by decide +kernel

private theorem box27702_8_gram80_run : box27702_8_gram79_left.bind (run row27702Orientation.signs 12 0xb263321086b352b021b063b961b598b365b353b150b1b031) = box27702_8_gram80_run0 :=
  box27702_8_gram80_run0_eq

private def box27702_8_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram80_run0 0 0 1 11 (95647496589175) false).map Grid.toRows)
private def box27702_8_gram80_left : Option (Grid 12) := box27702_8_gram80_leftRows.map Grid.ofRows
private theorem box27702_8_gram80_left_eq : splitChild? row27702Orientation.signs box27702_8_gram80_run0 0 0 1 11 (95647496589175) false = box27702_8_gram80_left := by decide +kernel

private def box27702_8_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram80_run0 0 0 1 11 (95647496589175) true).map Grid.toRows)
private def box27702_8_gram80_right : Option (Grid 12) := box27702_8_gram80_rightRows.map Grid.ofRows
private theorem box27702_8_gram80_right_eq : splitChild? row27702Orientation.signs box27702_8_gram80_run0 0 0 1 11 (95647496589175) true = box27702_8_gram80_right := by decide +kernel

private def box27702_8_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram80_left.bind (run row27702Orientation.signs 32 0x4290924042a79283a472a281826132614231a49021303210a9b8a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba85856381639053a2b13261403121b0ba8595b365b382b361b38563b26353b143b132b150b1b03121b0))).map Grid.toRows)
private def box27702_8_gram81_run0 : Option (Grid 12) := box27702_8_gram81_run0Rows.map Grid.ofRows
private theorem box27702_8_gram81_run0_eq : (box27702_8_gram80_left.bind (run row27702Orientation.signs 32 0x4290924042a79283a472a281826132614231a49021303210a9b8a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba85856381639053a2b13261403121b0ba8595b365b382b361b38563b26353b143b132b150b1b03121b0)) = box27702_8_gram81_run0 := by decide +kernel

private def box27702_8_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram81_run0.bind (run row27702Orientation.signs 18 0x4290924042a79283a472a281826132614231a49021303210a9b8a1b5a0b5ba858163a082))).map Grid.toRows)
private def box27702_8_gram81_run32 : Option (Grid 12) := box27702_8_gram81_run32Rows.map Grid.ofRows
private theorem box27702_8_gram81_run32_eq : (box27702_8_gram81_run0.bind (run row27702Orientation.signs 18 0x4290924042a79283a472a281826132614231a49021303210a9b8a1b5a0b5ba858163a082)) = box27702_8_gram81_run32 := by decide +kernel

private theorem box27702_8_gram81_run : box27702_8_gram80_left.bind (run row27702Orientation.signs 50 0x4290924042a79283a472a281826132614231a49021303210a9b8a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba85856381639053a2b13261403121b0ba8595b365b382b361b38563b26353b143b132b150b1b03121b0) = box27702_8_gram81_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0x4290924042a79283a472a281826132614231a49021303210a9b8a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba85856381639053a2b13261403121b0ba8595b365b382b361b38563b26353b143b132b150b1b03121b0 box27702_8_gram81_run0_eq (box27702_8_gram81_run32_eq)

def box27702_8_gram81 : Tree 12 := .close 50 0x4290924042a79283a472a281826132614231a49021303210a9b8a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba85856381639053a2b13261403121b0ba8595b365b382b361b38563b26353b143b132b150b1b03121b0
private theorem box27702_8_gram81_checked : box27702_8_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram80_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram81_run (by decide +kernel)

private def box27702_8_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram80_right.bind (run row27702Orientation.signs 25 0x21b0b26332613210a9b861b821b0b2638163a2b1403121b091403210a1b5ba8561b38563826384b153b143b1ba81b03121b0))).map Grid.toRows)
private def box27702_8_gram82_run0 : Option (Grid 12) := box27702_8_gram82_run0Rows.map Grid.ofRows
private theorem box27702_8_gram82_run0_eq : (box27702_8_gram80_right.bind (run row27702Orientation.signs 25 0x21b0b26332613210a9b861b821b0b2638163a2b1403121b091403210a1b5ba8561b38563826384b153b143b1ba81b03121b0)) = box27702_8_gram82_run0 := by decide +kernel

private theorem box27702_8_gram82_run : box27702_8_gram80_right.bind (run row27702Orientation.signs 25 0x21b0b26332613210a9b861b821b0b2638163a2b1403121b091403210a1b5ba8561b38563826384b153b143b1ba81b03121b0) = box27702_8_gram82_run0 :=
  box27702_8_gram82_run0_eq

private def box27702_8_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram82_run0 0 0 3 11 (-77695023376912) false).map Grid.toRows)
private def box27702_8_gram82_left : Option (Grid 12) := box27702_8_gram82_leftRows.map Grid.ofRows
private theorem box27702_8_gram82_left_eq : splitChild? row27702Orientation.signs box27702_8_gram82_run0 0 0 3 11 (-77695023376912) false = box27702_8_gram82_left := by decide +kernel

private def box27702_8_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_8_gram82_run0 0 0 3 11 (-77695023376912) true).map Grid.toRows)
private def box27702_8_gram82_right : Option (Grid 12) := box27702_8_gram82_rightRows.map Grid.ofRows
private theorem box27702_8_gram82_right_eq : splitChild? row27702Orientation.signs box27702_8_gram82_run0 0 0 3 11 (-77695023376912) true = box27702_8_gram82_right := by decide +kernel

private def box27702_8_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram82_left.bind (run row27702Orientation.signs 32 0x321032b921a892a5a295a194a27452638163a972a472974252b1a481a2818261924121b0b2403210a9b842a7a1b586b365b361b384939263a472ba81a481a28182613261403142b021b063b9a4b842a7a1b5ba8598b386b395b385b391b381b361b38493b26353b143b1a28182613261b0313210))).map Grid.toRows)
private def box27702_8_gram83_run0 : Option (Grid 12) := box27702_8_gram83_run0Rows.map Grid.ofRows
private theorem box27702_8_gram83_run0_eq : (box27702_8_gram82_left.bind (run row27702Orientation.signs 32 0x321032b921a892a5a295a194a27452638163a972a472974252b1a481a2818261924121b0b2403210a9b842a7a1b586b365b361b384939263a472ba81a481a28182613261403142b021b063b9a4b842a7a1b5ba8598b386b395b385b391b381b361b38493b26353b143b1a28182613261b0313210)) = box27702_8_gram83_run0 := by decide +kernel

private def box27702_8_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram83_run0.bind (run row27702Orientation.signs 26 0x321032b921a892a5a295a194a27452638163a972a472974252b1a481a2818261924121b0b2403210a9b842a7a1b586b365b361b3))).map Grid.toRows)
private def box27702_8_gram83_run32 : Option (Grid 12) := box27702_8_gram83_run32Rows.map Grid.ofRows
private theorem box27702_8_gram83_run32_eq : (box27702_8_gram83_run0.bind (run row27702Orientation.signs 26 0x321032b921a892a5a295a194a27452638163a972a472974252b1a481a2818261924121b0b2403210a9b842a7a1b586b365b361b3)) = box27702_8_gram83_run32 := by decide +kernel

private theorem box27702_8_gram83_run : box27702_8_gram82_left.bind (run row27702Orientation.signs 58 0x321032b921a892a5a295a194a27452638163a972a472974252b1a481a2818261924121b0b2403210a9b842a7a1b586b365b361b384939263a472ba81a481a28182613261403142b021b063b9a4b842a7a1b5ba8598b386b395b385b391b381b361b38493b26353b143b1a28182613261b0313210) = box27702_8_gram83_run32 :=
  run_from_eq row27702Orientation.signs 32 26 0x321032b921a892a5a295a194a27452638163a972a472974252b1a481a2818261924121b0b2403210a9b842a7a1b586b365b361b384939263a472ba81a481a28182613261403142b021b063b9a4b842a7a1b5ba8598b386b395b385b391b381b361b38493b26353b143b1a28182613261b0313210 box27702_8_gram83_run0_eq (box27702_8_gram83_run32_eq)

def box27702_8_gram83 : Tree 12 := .close 58 0x321032b921a892a5a295a194a27452638163a972a472974252b1a481a2818261924121b0b2403210a9b842a7a1b586b365b361b384939263a472ba81a481a28182613261403142b021b063b9a4b842a7a1b5ba8598b386b395b385b391b381b361b38493b26353b143b1a28182613261b0313210
private theorem box27702_8_gram83_checked : box27702_8_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram82_left = true :=
  Tree.checkToFrom_close_eq box27702_8_gram83_run (by decide +kernel)

private def box27702_8_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram82_right.bind (run row27702Orientation.signs 31 0x4290924042a7a472a2814281926182614231903121b0a490a9b861b8a0b5a095ba8598b386b395b385b391b381b361b3b263905353b132b150b1b0313210))).map Grid.toRows)
private def box27702_8_gram84_run0 : Option (Grid 12) := box27702_8_gram84_run0Rows.map Grid.ofRows
private theorem box27702_8_gram84_run0_eq : (box27702_8_gram82_right.bind (run row27702Orientation.signs 31 0x4290924042a7a472a2814281926182614231903121b0a490a9b861b8a0b5a095ba8598b386b395b385b391b381b361b3b263905353b132b150b1b0313210)) = box27702_8_gram84_run0 := by decide +kernel

private theorem box27702_8_gram84_run : box27702_8_gram82_right.bind (run row27702Orientation.signs 31 0x4290924042a7a472a2814281926182614231903121b0a490a9b861b8a0b5a095ba8598b386b395b385b391b381b361b3b263905353b132b150b1b0313210) = box27702_8_gram84_run0 :=
  box27702_8_gram84_run0_eq

def box27702_8_gram84 : Tree 12 := .close 31 0x4290924042a7a472a2814281926182614231903121b0a490a9b861b8a0b5a095ba8598b386b395b385b391b381b361b3b263905353b132b150b1b0313210
private theorem box27702_8_gram84_checked : box27702_8_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram82_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram84_run (by decide +kernel)

def box27702_8_gram82 : Tree 12 := .split 25 0x21b0b26332613210a9b861b821b0b2638163a2b1403121b091403210a1b5ba8561b38563826384b153b143b1ba81b03121b0 3 11 (-77695023376912) box27702_8_gram83 box27702_8_gram84
private theorem box27702_8_gram82_checked : box27702_8_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram80_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram82_run box27702_8_gram82_left_eq box27702_8_gram82_right_eq box27702_8_gram83_checked box27702_8_gram84_checked

def box27702_8_gram80 : Tree 12 := .split 12 0xb263321086b352b021b063b961b598b365b353b150b1b031 1 11 (95647496589175) box27702_8_gram81 box27702_8_gram82
private theorem box27702_8_gram80_checked : box27702_8_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram79_left = true :=
  Tree.checkToFrom_split_eq box27702_8_gram80_run box27702_8_gram80_left_eq box27702_8_gram80_right_eq box27702_8_gram81_checked box27702_8_gram82_checked

private def box27702_8_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram79_right.bind (run row27702Orientation.signs 32 0xa653a362a632a28153618261326121303210a3b8a3b5ba85a68565b361b3856381632163a68153613261321086b963b961b8b39898b381b361b321b063b8b398a6b561b598b365b353b1b031))).map Grid.toRows)
private def box27702_8_gram85_run0 : Option (Grid 12) := box27702_8_gram85_run0Rows.map Grid.ofRows
private theorem box27702_8_gram85_run0_eq : (box27702_8_gram79_right.bind (run row27702Orientation.signs 32 0xa653a362a632a28153618261326121303210a3b8a3b5ba85a68565b361b3856381632163a68153613261321086b963b961b8b39898b381b361b321b063b8b398a6b561b598b365b353b1b031)) = box27702_8_gram85_run0 := by decide +kernel

private def box27702_8_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_8_gram85_run0.bind (run row27702Orientation.signs 6 0xa653a362a632a28153618261))).map Grid.toRows)
private def box27702_8_gram85_run32 : Option (Grid 12) := box27702_8_gram85_run32Rows.map Grid.ofRows
private theorem box27702_8_gram85_run32_eq : (box27702_8_gram85_run0.bind (run row27702Orientation.signs 6 0xa653a362a632a28153618261)) = box27702_8_gram85_run32 := by decide +kernel

private theorem box27702_8_gram85_run : box27702_8_gram79_right.bind (run row27702Orientation.signs 38 0xa653a362a632a28153618261326121303210a3b8a3b5ba85a68565b361b3856381632163a68153613261321086b963b961b8b39898b381b361b321b063b8b398a6b561b598b365b353b1b031) = box27702_8_gram85_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0xa653a362a632a28153618261326121303210a3b8a3b5ba85a68565b361b3856381632163a68153613261321086b963b961b8b39898b381b361b321b063b8b398a6b561b598b365b353b1b031 box27702_8_gram85_run0_eq (box27702_8_gram85_run32_eq)

def box27702_8_gram85 : Tree 12 := .close 38 0xa653a362a632a28153618261326121303210a3b8a3b5ba85a68565b361b3856381632163a68153613261321086b963b961b8b39898b381b361b321b063b8b398a6b561b598b365b353b1b031
private theorem box27702_8_gram85_checked : box27702_8_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram79_right = true :=
  Tree.checkToFrom_close_eq box27702_8_gram85_run (by decide +kernel)

def box27702_8_gram79 : Tree 12 := .split 3 0xa1b5ba81b041 3 11 (-68530589985706) box27702_8_gram80 box27702_8_gram85
private theorem box27702_8_gram79_checked : box27702_8_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram75_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram79_run box27702_8_gram79_left_eq box27702_8_gram79_right_eq box27702_8_gram80_checked box27702_8_gram85_checked

def box27702_8_gram75 : Tree 12 := .split 27 0x63b9b38686b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b386b963b9b38698b363b9 1 11 (85159430561877) box27702_8_gram76 box27702_8_gram79
theorem box27702_8_gram75_checked : box27702_8_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_8_gram47_right = true :=
  Tree.checkToFrom_split_eq box27702_8_gram75_run box27702_8_gram75_left_eq box27702_8_gram75_right_eq box27702_8_gram76_checked box27702_8_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
