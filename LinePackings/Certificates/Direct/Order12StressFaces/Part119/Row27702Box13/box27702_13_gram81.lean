module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box13.Bounds

/-! # Gram checks for row 27702 on coherence interval 13

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_13_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram53_right.bind (run row27702Orientation.signs 1 0x43b9))).map Grid.toRows)
private def box27702_13_gram81_run0 : Option (Grid 12) := box27702_13_gram81_run0Rows.map Grid.ofRows
private theorem box27702_13_gram81_run0_eq : (box27702_13_gram53_right.bind (run row27702Orientation.signs 1 0x43b9)) = box27702_13_gram81_run0 := by decide +kernel

private theorem box27702_13_gram81_run : box27702_13_gram53_right.bind (run row27702Orientation.signs 1 0x43b9) = box27702_13_gram81_run0 :=
  box27702_13_gram81_run0_eq

private def box27702_13_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram81_run0 0 0 1 11 (87091604822939) false).map Grid.toRows)
private def box27702_13_gram81_left : Option (Grid 12) := box27702_13_gram81_leftRows.map Grid.ofRows
private theorem box27702_13_gram81_left_eq : splitChild? row27702Orientation.signs box27702_13_gram81_run0 0 0 1 11 (87091604822939) false = box27702_13_gram81_left := by decide +kernel

private def box27702_13_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram81_run0 0 0 1 11 (87091604822939) true).map Grid.toRows)
private def box27702_13_gram81_right : Option (Grid 12) := box27702_13_gram81_rightRows.map Grid.ofRows
private theorem box27702_13_gram81_right_eq : splitChild? row27702Orientation.signs box27702_13_gram81_run0 0 0 1 11 (87091604822939) true = box27702_13_gram81_right := by decide +kernel

private def box27702_13_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram81_left.bind (run row27702Orientation.signs 2 0x403143b1))).map Grid.toRows)
private def box27702_13_gram82_run0 : Option (Grid 12) := box27702_13_gram82_run0Rows.map Grid.ofRows
private theorem box27702_13_gram82_run0_eq : (box27702_13_gram81_left.bind (run row27702Orientation.signs 2 0x403143b1)) = box27702_13_gram82_run0 := by decide +kernel

private theorem box27702_13_gram82_run : box27702_13_gram81_left.bind (run row27702Orientation.signs 2 0x403143b1) = box27702_13_gram82_run0 :=
  box27702_13_gram82_run0_eq

private def box27702_13_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram82_run0 0 0 3 11 (-72384472858514) false).map Grid.toRows)
private def box27702_13_gram82_left : Option (Grid 12) := box27702_13_gram82_leftRows.map Grid.ofRows
private theorem box27702_13_gram82_left_eq : splitChild? row27702Orientation.signs box27702_13_gram82_run0 0 0 3 11 (-72384472858514) false = box27702_13_gram82_left := by decide +kernel

private def box27702_13_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram82_run0 0 0 3 11 (-72384472858514) true).map Grid.toRows)
private def box27702_13_gram82_right : Option (Grid 12) := box27702_13_gram82_rightRows.map Grid.ofRows
private theorem box27702_13_gram82_right_eq : splitChild? row27702Orientation.signs box27702_13_gram82_run0 0 0 3 11 (-72384472858514) true = box27702_13_gram82_right := by decide +kernel

private def box27702_13_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram82_left.bind (run row27702Orientation.signs 32 0xa29595b3928352638163613252b153618261326121303210a9b8ba8565b3856381636132536132612130321032612130321065b3613285b1536132612130321065b36132536132612130321081636132326121303210613232612130321032612130321061b88163326121b082b68563b263321086b365b361b352b021b063b961b598b365b3ba5353b150b1b031))).map Grid.toRows)
private def box27702_13_gram83_run0 : Option (Grid 12) := box27702_13_gram83_run0Rows.map Grid.ofRows
private theorem box27702_13_gram83_run0_eq : (box27702_13_gram82_left.bind (run row27702Orientation.signs 32 0xa29595b3928352638163613252b153618261326121303210a9b8ba8565b3856381636132536132612130321032612130321065b3613285b1536132612130321065b36132536132612130321081636132326121303210613232612130321032612130321061b88163326121b082b68563b263321086b365b361b352b021b063b961b598b365b3ba5353b150b1b031)) = box27702_13_gram83_run0 := by decide +kernel

private def box27702_13_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram83_run0.bind (run row27702Orientation.signs 32 0xa29595b3928352638163613252b153618261326121303210a9b8ba8565b3856381636132536132612130321032612130321065b3613285b1536132612130321065b3613253613261213032108163))).map Grid.toRows)
private def box27702_13_gram83_run32 : Option (Grid 12) := box27702_13_gram83_run32Rows.map Grid.ofRows
private theorem box27702_13_gram83_run32_eq : (box27702_13_gram83_run0.bind (run row27702Orientation.signs 32 0xa29595b3928352638163613252b153618261326121303210a9b8ba8565b3856381636132536132612130321032612130321065b3613285b1536132612130321065b3613253613261213032108163)) = box27702_13_gram83_run32 := by decide +kernel

private def box27702_13_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram83_run32.bind (run row27702Orientation.signs 7 0xa29595b3928352638163613252b1))).map Grid.toRows)
private def box27702_13_gram83_run64 : Option (Grid 12) := box27702_13_gram83_run64Rows.map Grid.ofRows
private theorem box27702_13_gram83_run64_eq : (box27702_13_gram83_run32.bind (run row27702Orientation.signs 7 0xa29595b3928352638163613252b1)) = box27702_13_gram83_run64 := by decide +kernel

private theorem box27702_13_gram83_run : box27702_13_gram82_left.bind (run row27702Orientation.signs 71 0xa29595b3928352638163613252b153618261326121303210a9b8ba8565b3856381636132536132612130321032612130321065b3613285b1536132612130321065b36132536132612130321081636132326121303210613232612130321032612130321061b88163326121b082b68563b263321086b365b361b352b021b063b961b598b365b3ba5353b150b1b031) = box27702_13_gram83_run64 :=
  run_from_eq row27702Orientation.signs 32 39 0xa29595b3928352638163613252b153618261326121303210a9b8ba8565b3856381636132536132612130321032612130321065b3613285b1536132612130321065b36132536132612130321081636132326121303210613232612130321032612130321061b88163326121b082b68563b263321086b365b361b352b021b063b961b598b365b3ba5353b150b1b031 box27702_13_gram83_run0_eq (run_from_eq row27702Orientation.signs 32 7 0xa29595b3928352638163613252b153618261326121303210a9b8ba8565b3856381636132536132612130321032612130321065b3613285b1536132612130321065b3613253613261213032108163 box27702_13_gram83_run32_eq (box27702_13_gram83_run64_eq))

private def box27702_13_gram83_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram83_run64 0 0 1 11 (77190052702837) false).map Grid.toRows)
private def box27702_13_gram83_left : Option (Grid 12) := box27702_13_gram83_leftRows.map Grid.ofRows
private theorem box27702_13_gram83_left_eq : splitChild? row27702Orientation.signs box27702_13_gram83_run64 0 0 1 11 (77190052702837) false = box27702_13_gram83_left := by decide +kernel

private def box27702_13_gram83_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram83_run64 0 0 1 11 (77190052702837) true).map Grid.toRows)
private def box27702_13_gram83_right : Option (Grid 12) := box27702_13_gram83_rightRows.map Grid.ofRows
private theorem box27702_13_gram83_right_eq : splitChild? row27702Orientation.signs box27702_13_gram83_run64 0 0 1 11 (77190052702837) true = box27702_13_gram83_right := by decide +kernel

private def box27702_13_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram83_left.bind (run row27702Orientation.signs 32 0x82a5a295a27495b382b3a472a2b152b142b132b1b26182614231b321a4902130b2103210a9b892b6a1b5a0b5ba8561b321b39053a082803285b153b143b182b132b180b150b1b261b231b0315021))).map Grid.toRows)
private def box27702_13_gram84_run0 : Option (Grid 12) := box27702_13_gram84_run0Rows.map Grid.ofRows
private theorem box27702_13_gram84_run0_eq : (box27702_13_gram83_left.bind (run row27702Orientation.signs 32 0x82a5a295a27495b382b3a472a2b152b142b132b1b26182614231b321a4902130b2103210a9b892b6a1b5a0b5ba8561b321b39053a082803285b153b143b182b132b180b150b1b261b231b0315021)) = box27702_13_gram84_run0 := by decide +kernel

private def box27702_13_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram84_run0.bind (run row27702Orientation.signs 7 0x82a5a295a27495b382b3a472a2b1))).map Grid.toRows)
private def box27702_13_gram84_run32 : Option (Grid 12) := box27702_13_gram84_run32Rows.map Grid.ofRows
private theorem box27702_13_gram84_run32_eq : (box27702_13_gram84_run0.bind (run row27702Orientation.signs 7 0x82a5a295a27495b382b3a472a2b1)) = box27702_13_gram84_run32 := by decide +kernel

private theorem box27702_13_gram84_run : box27702_13_gram83_left.bind (run row27702Orientation.signs 39 0x82a5a295a27495b382b3a472a2b152b142b132b1b26182614231b321a4902130b2103210a9b892b6a1b5a0b5ba8561b321b39053a082803285b153b143b182b132b180b150b1b261b231b0315021) = box27702_13_gram84_run32 :=
  run_from_eq row27702Orientation.signs 32 7 0x82a5a295a27495b382b3a472a2b152b142b132b1b26182614231b321a4902130b2103210a9b892b6a1b5a0b5ba8561b321b39053a082803285b153b143b182b132b180b150b1b261b231b0315021 box27702_13_gram84_run0_eq (box27702_13_gram84_run32_eq)

def box27702_13_gram84 : Tree 12 := .close 39 0x82a5a295a27495b382b3a472a2b152b142b132b1b26182614231b321a4902130b2103210a9b892b6a1b5a0b5ba8561b321b39053a082803285b153b143b182b132b180b150b1b261b231b0315021
private theorem box27702_13_gram84_checked : box27702_13_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram83_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram84_run (by decide +kernel)

private def box27702_13_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram83_right.bind (run row27702Orientation.signs 32 0xb962b24192412130321042a7a274a472a281826132614231a49021303210a9b842a7a1b5a0b5ba8581639053a0826132803285b1a2b180b1ba81b261826132615021a49021303210a9b8a1b5a0b5ba8595b391b38163905391b2a0826132803285b153b152b180b150b1ba81b26182613261b03121303210))).map Grid.toRows)
private def box27702_13_gram85_run0 : Option (Grid 12) := box27702_13_gram85_run0Rows.map Grid.ofRows
private theorem box27702_13_gram85_run0_eq : (box27702_13_gram83_right.bind (run row27702Orientation.signs 32 0xb962b24192412130321042a7a274a472a281826132614231a49021303210a9b842a7a1b5a0b5ba8581639053a0826132803285b1a2b180b1ba81b261826132615021a49021303210a9b8a1b5a0b5ba8595b391b38163905391b2a0826132803285b153b152b180b150b1ba81b26182613261b03121303210)) = box27702_13_gram85_run0 := by decide +kernel

private def box27702_13_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram85_run0.bind (run row27702Orientation.signs 28 0xb962b24192412130321042a7a274a472a281826132614231a49021303210a9b842a7a1b5a0b5ba8581639053a0826132803285b1a2b180b1))).map Grid.toRows)
private def box27702_13_gram85_run32 : Option (Grid 12) := box27702_13_gram85_run32Rows.map Grid.ofRows
private theorem box27702_13_gram85_run32_eq : (box27702_13_gram85_run0.bind (run row27702Orientation.signs 28 0xb962b24192412130321042a7a274a472a281826132614231a49021303210a9b842a7a1b5a0b5ba8581639053a0826132803285b1a2b180b1)) = box27702_13_gram85_run32 := by decide +kernel

private theorem box27702_13_gram85_run : box27702_13_gram83_right.bind (run row27702Orientation.signs 60 0xb962b24192412130321042a7a274a472a281826132614231a49021303210a9b842a7a1b5a0b5ba8581639053a0826132803285b1a2b180b1ba81b261826132615021a49021303210a9b8a1b5a0b5ba8595b391b38163905391b2a0826132803285b153b152b180b150b1ba81b26182613261b03121303210) = box27702_13_gram85_run32 :=
  run_from_eq row27702Orientation.signs 32 28 0xb962b24192412130321042a7a274a472a281826132614231a49021303210a9b842a7a1b5a0b5ba8581639053a0826132803285b1a2b180b1ba81b261826132615021a49021303210a9b8a1b5a0b5ba8595b391b38163905391b2a0826132803285b153b152b180b150b1ba81b26182613261b03121303210 box27702_13_gram85_run0_eq (box27702_13_gram85_run32_eq)

def box27702_13_gram85 : Tree 12 := .close 60 0xb962b24192412130321042a7a274a472a281826132614231a49021303210a9b842a7a1b5a0b5ba8581639053a0826132803285b1a2b180b1ba81b261826132615021a49021303210a9b8a1b5a0b5ba8595b391b38163905391b2a0826132803285b153b152b180b150b1ba81b26182613261b03121303210
private theorem box27702_13_gram85_checked : box27702_13_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram83_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram85_run (by decide +kernel)

def box27702_13_gram83 : Tree 12 := .split 71 0xa29595b3928352638163613252b153618261326121303210a9b8ba8565b3856381636132536132612130321032612130321065b3613285b1536132612130321065b36132536132612130321081636132326121303210613232612130321032612130321061b88163326121b082b68563b263321086b365b361b352b021b063b961b598b365b3ba5353b150b1b031 1 11 (77190052702837) box27702_13_gram84 box27702_13_gram85
private theorem box27702_13_gram83_checked : box27702_13_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram82_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram83_run box27702_13_gram83_left_eq box27702_13_gram83_right_eq box27702_13_gram84_checked box27702_13_gram85_checked

private def box27702_13_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram82_right.bind (run row27702Orientation.signs 4 0xb69363b8b39898b3))).map Grid.toRows)
private def box27702_13_gram86_run0 : Option (Grid 12) := box27702_13_gram86_run0Rows.map Grid.ofRows
private theorem box27702_13_gram86_run0_eq : (box27702_13_gram82_right.bind (run row27702Orientation.signs 4 0xb69363b8b39898b3)) = box27702_13_gram86_run0 := by decide +kernel

private theorem box27702_13_gram86_run : box27702_13_gram82_right.bind (run row27702Orientation.signs 4 0xb69363b8b39898b3) = box27702_13_gram86_run0 :=
  box27702_13_gram86_run0_eq

def box27702_13_gram86 : Tree 12 := .close 4 0xb69363b8b39898b3
private theorem box27702_13_gram86_checked : box27702_13_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram82_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram86_run (by decide +kernel)

def box27702_13_gram82 : Tree 12 := .split 2 0x403143b1 3 11 (-72384472858514) box27702_13_gram83 box27702_13_gram86
private theorem box27702_13_gram82_checked : box27702_13_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram81_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram82_run box27702_13_gram82_left_eq box27702_13_gram82_right_eq box27702_13_gram83_checked box27702_13_gram86_checked

private def box27702_13_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram81_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041))).map Grid.toRows)
private def box27702_13_gram87_run0 : Option (Grid 12) := box27702_13_gram87_run0Rows.map Grid.ofRows
private theorem box27702_13_gram87_run0_eq : (box27702_13_gram81_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041)) = box27702_13_gram87_run0 := by decide +kernel

private theorem box27702_13_gram87_run : box27702_13_gram81_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041) = box27702_13_gram87_run0 :=
  box27702_13_gram87_run0_eq

private def box27702_13_gram87_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram87_run0 0 0 3 11 (-72384472858514) false).map Grid.toRows)
private def box27702_13_gram87_left : Option (Grid 12) := box27702_13_gram87_leftRows.map Grid.ofRows
private theorem box27702_13_gram87_left_eq : splitChild? row27702Orientation.signs box27702_13_gram87_run0 0 0 3 11 (-72384472858514) false = box27702_13_gram87_left := by decide +kernel

private def box27702_13_gram87_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram87_run0 0 0 3 11 (-72384472858514) true).map Grid.toRows)
private def box27702_13_gram87_right : Option (Grid 12) := box27702_13_gram87_rightRows.map Grid.ofRows
private theorem box27702_13_gram87_right_eq : splitChild? row27702Orientation.signs box27702_13_gram87_run0 0 0 3 11 (-72384472858514) true = box27702_13_gram87_right := by decide +kernel

private def box27702_13_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram87_left.bind (run row27702Orientation.signs 2 0x823063b9))).map Grid.toRows)
private def box27702_13_gram88_run0 : Option (Grid 12) := box27702_13_gram88_run0Rows.map Grid.ofRows
private theorem box27702_13_gram88_run0_eq : (box27702_13_gram87_left.bind (run row27702Orientation.signs 2 0x823063b9)) = box27702_13_gram88_run0 := by decide +kernel

private theorem box27702_13_gram88_run : box27702_13_gram87_left.bind (run row27702Orientation.signs 2 0x823063b9) = box27702_13_gram88_run0 :=
  box27702_13_gram88_run0_eq

private def box27702_13_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram88_run0 0 0 1 11 (96993156943041) false).map Grid.toRows)
private def box27702_13_gram88_left : Option (Grid 12) := box27702_13_gram88_leftRows.map Grid.ofRows
private theorem box27702_13_gram88_left_eq : splitChild? row27702Orientation.signs box27702_13_gram88_run0 0 0 1 11 (96993156943041) false = box27702_13_gram88_left := by decide +kernel

private def box27702_13_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram88_run0 0 0 1 11 (96993156943041) true).map Grid.toRows)
private def box27702_13_gram88_right : Option (Grid 12) := box27702_13_gram88_rightRows.map Grid.ofRows
private theorem box27702_13_gram88_right_eq : splitChild? row27702Orientation.signs box27702_13_gram88_run0 0 0 1 11 (96993156943041) true = box27702_13_gram88_right := by decide +kernel

private def box27702_13_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram88_left.bind (run row27702Orientation.signs 15 0xa0b5a2b1ba8121b0b2633210526121b0914061b565b381b384b153b1b031))).map Grid.toRows)
private def box27702_13_gram89_run0 : Option (Grid 12) := box27702_13_gram89_run0Rows.map Grid.ofRows
private theorem box27702_13_gram89_run0_eq : (box27702_13_gram88_left.bind (run row27702Orientation.signs 15 0xa0b5a2b1ba8121b0b2633210526121b0914061b565b381b384b153b1b031)) = box27702_13_gram89_run0 := by decide +kernel

private theorem box27702_13_gram89_run : box27702_13_gram88_left.bind (run row27702Orientation.signs 15 0xa0b5a2b1ba8121b0b2633210526121b0914061b565b381b384b153b1b031) = box27702_13_gram89_run0 :=
  box27702_13_gram89_run0_eq

private def box27702_13_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram89_run0 0 0 3 11 (-81293143220793) false).map Grid.toRows)
private def box27702_13_gram89_left : Option (Grid 12) := box27702_13_gram89_leftRows.map Grid.ofRows
private theorem box27702_13_gram89_left_eq : splitChild? row27702Orientation.signs box27702_13_gram89_run0 0 0 3 11 (-81293143220793) false = box27702_13_gram89_left := by decide +kernel

private def box27702_13_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram89_run0 0 0 3 11 (-81293143220793) true).map Grid.toRows)
private def box27702_13_gram89_right : Option (Grid 12) := box27702_13_gram89_rightRows.map Grid.ofRows
private theorem box27702_13_gram89_right_eq : splitChild? row27702Orientation.signs box27702_13_gram89_run0 0 0 3 11 (-81293143220793) true = box27702_13_gram89_right := by decide +kernel

private def box27702_13_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram89_left.bind (run row27702Orientation.signs 32 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba816481a2818261924140314321602121b0a4903210a9b842a792b6a1b5a095ba858563b26381636053a472ba81a2818261326121b0a4903210a9b8a1b5a095ba8586b365b361b384938563b2638163ba81326142319031403142b021b063b9a9b8a1b5ba8598b386b395b385b365b391b361b38563b26353b143b150b1b0313210))).map Grid.toRows)
private def box27702_13_gram90_run0 : Option (Grid 12) := box27702_13_gram90_run0Rows.map Grid.ofRows
private theorem box27702_13_gram90_run0_eq : (box27702_13_gram89_left.bind (run row27702Orientation.signs 32 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba816481a2818261924140314321602121b0a4903210a9b842a792b6a1b5a095ba858563b26381636053a472ba81a2818261326121b0a4903210a9b8a1b5a095ba8586b365b361b384938563b2638163ba81326142319031403142b021b063b9a9b8a1b5ba8598b386b395b385b365b391b361b38563b26353b143b150b1b0313210)) = box27702_13_gram90_run0 := by decide +kernel

private def box27702_13_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram90_run0.bind (run row27702Orientation.signs 32 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba816481a2818261924140314321602121b0a4903210a9b842a792b6a1b5a095ba858563b26381636053a472ba81a2818261326121b0a4903210a9b8a1b5a095ba85))).map Grid.toRows)
private def box27702_13_gram90_run32 : Option (Grid 12) := box27702_13_gram90_run32Rows.map Grid.ofRows
private theorem box27702_13_gram90_run32_eq : (box27702_13_gram90_run0.bind (run row27702Orientation.signs 32 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba816481a2818261924140314321602121b0a4903210a9b842a792b6a1b5a095ba858563b26381636053a472ba81a2818261326121b0a4903210a9b8a1b5a095ba85)) = box27702_13_gram90_run32 := by decide +kernel

private def box27702_13_gram90_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram90_run32.bind (run row27702Orientation.signs 32 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba81))).map Grid.toRows)
private def box27702_13_gram90_run64 : Option (Grid 12) := box27702_13_gram90_run64Rows.map Grid.ofRows
private theorem box27702_13_gram90_run64_eq : (box27702_13_gram90_run32.bind (run row27702Orientation.signs 32 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba81)) = box27702_13_gram90_run64 := by decide +kernel

private def box27702_13_gram90_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram90_run64.bind (run row27702Orientation.signs 2 0x90a7a097))).map Grid.toRows)
private def box27702_13_gram90_run96 : Option (Grid 12) := box27702_13_gram90_run96Rows.map Grid.ofRows
private theorem box27702_13_gram90_run96_eq : (box27702_13_gram90_run64.bind (run row27702Orientation.signs 2 0x90a7a097)) = box27702_13_gram90_run96 := by decide +kernel

private theorem box27702_13_gram90_run : box27702_13_gram89_left.bind (run row27702Orientation.signs 98 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba816481a2818261924140314321602121b0a4903210a9b842a792b6a1b5a095ba858563b26381636053a472ba81a2818261326121b0a4903210a9b8a1b5a095ba8586b365b361b384938563b2638163ba81326142319031403142b021b063b9a9b8a1b5ba8598b386b395b385b365b391b361b38563b26353b143b150b1b0313210) = box27702_13_gram90_run96 :=
  run_from_eq row27702Orientation.signs 32 66 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba816481a2818261924140314321602121b0a4903210a9b842a792b6a1b5a095ba858563b26381636053a472ba81a2818261326121b0a4903210a9b8a1b5a095ba8586b365b361b384938563b2638163ba81326142319031403142b021b063b9a9b8a1b5ba8598b386b395b385b365b391b361b38563b26353b143b150b1b0313210 box27702_13_gram90_run0_eq (run_from_eq row27702Orientation.signs 32 34 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba816481a2818261924140314321602121b0a4903210a9b842a792b6a1b5a095ba858563b26381636053a472ba81a2818261326121b0a4903210a9b8a1b5a095ba85 box27702_13_gram90_run32_eq (run_from_eq row27702Orientation.signs 32 2 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba81 box27702_13_gram90_run64_eq (box27702_13_gram90_run96_eq)))

def box27702_13_gram90 : Tree 12 := .close 98 0x90a7a09797a5a09570947592a092a97292414031432121b0974042a797a5a295b2637592a972a47270627642924197a0a49097403210a9b842a770629742764252b1ba816481a2818261924140314321602121b0a4903210a9b842a792b6a1b5a095ba858563b26381636053a472ba81a2818261326121b0a4903210a9b8a1b5a095ba8586b365b361b384938563b2638163ba81326142319031403142b021b063b9a9b8a1b5ba8598b386b395b385b365b391b361b38563b26353b143b150b1b0313210
private theorem box27702_13_gram90_checked : box27702_13_gram90.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram89_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram90_run (by decide +kernel)

private def box27702_13_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram89_right.bind (run row27702Orientation.signs 32 0x82a5a2745263a47252b1a28182614231a49021303210a9b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a49063b9a9b861b8a1b5a0b5ba8598b386b395b385b365b391b381b361b380b38563b263905353b132b1a0b150b1b0313210))).map Grid.toRows)
private def box27702_13_gram91_run0 : Option (Grid 12) := box27702_13_gram91_run0Rows.map Grid.ofRows
private theorem box27702_13_gram91_run0_eq : (box27702_13_gram89_right.bind (run row27702Orientation.signs 32 0x82a5a2745263a47252b1a28182614231a49021303210a9b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a49063b9a9b861b8a1b5a0b5ba8598b386b395b385b365b391b381b361b380b38563b263905353b132b1a0b150b1b0313210)) = box27702_13_gram91_run0 := by decide +kernel

private def box27702_13_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram91_run0.bind (run row27702Orientation.signs 23 0x82a5a2745263a47252b1a28182614231a49021303210a9b842a7a1b5a095ba8585638163a082a47243918091ba81))).map Grid.toRows)
private def box27702_13_gram91_run32 : Option (Grid 12) := box27702_13_gram91_run32Rows.map Grid.ofRows
private theorem box27702_13_gram91_run32_eq : (box27702_13_gram91_run0.bind (run row27702Orientation.signs 23 0x82a5a2745263a47252b1a28182614231a49021303210a9b842a7a1b5a095ba8585638163a082a47243918091ba81)) = box27702_13_gram91_run32 := by decide +kernel

private theorem box27702_13_gram91_run : box27702_13_gram89_right.bind (run row27702Orientation.signs 55 0x82a5a2745263a47252b1a28182614231a49021303210a9b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a49063b9a9b861b8a1b5a0b5ba8598b386b395b385b365b391b381b361b380b38563b263905353b132b1a0b150b1b0313210) = box27702_13_gram91_run32 :=
  run_from_eq row27702Orientation.signs 32 23 0x82a5a2745263a47252b1a28182614231a49021303210a9b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a49063b9a9b861b8a1b5a0b5ba8598b386b395b385b365b391b381b361b380b38563b263905353b132b1a0b150b1b0313210 box27702_13_gram91_run0_eq (box27702_13_gram91_run32_eq)

def box27702_13_gram91 : Tree 12 := .close 55 0x82a5a2745263a47252b1a28182614231a49021303210a9b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a49063b9a9b861b8a1b5a0b5ba8598b386b395b385b365b391b381b361b380b38563b263905353b132b1a0b150b1b0313210
private theorem box27702_13_gram91_checked : box27702_13_gram91.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram89_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram91_run (by decide +kernel)

def box27702_13_gram89 : Tree 12 := .split 15 0xa0b5a2b1ba8121b0b2633210526121b0914061b565b381b384b153b1b031 3 11 (-81293143220793) box27702_13_gram90 box27702_13_gram91
private theorem box27702_13_gram89_checked : box27702_13_gram89.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram88_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram89_run box27702_13_gram89_left_eq box27702_13_gram89_right_eq box27702_13_gram90_checked box27702_13_gram91_checked

private def box27702_13_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram88_right.bind (run row27702Orientation.signs 10 0x9140a6b5a1b561b565b3849384b153b143b1ba81))).map Grid.toRows)
private def box27702_13_gram92_run0 : Option (Grid 12) := box27702_13_gram92_run0Rows.map Grid.ofRows
private theorem box27702_13_gram92_run0_eq : (box27702_13_gram88_right.bind (run row27702Orientation.signs 10 0x9140a6b5a1b561b565b3849384b153b143b1ba81)) = box27702_13_gram92_run0 := by decide +kernel

private theorem box27702_13_gram92_run : box27702_13_gram88_right.bind (run row27702Orientation.signs 10 0x9140a6b5a1b561b565b3849384b153b143b1ba81) = box27702_13_gram92_run0 :=
  box27702_13_gram92_run0_eq

private def box27702_13_gram92_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram92_run0 0 0 3 11 (-81293143220793) false).map Grid.toRows)
private def box27702_13_gram92_left : Option (Grid 12) := box27702_13_gram92_leftRows.map Grid.ofRows
private theorem box27702_13_gram92_left_eq : splitChild? row27702Orientation.signs box27702_13_gram92_run0 0 0 3 11 (-81293143220793) false = box27702_13_gram92_left := by decide +kernel

private def box27702_13_gram92_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram92_run0 0 0 3 11 (-81293143220793) true).map Grid.toRows)
private def box27702_13_gram92_right : Option (Grid 12) := box27702_13_gram92_rightRows.map Grid.ofRows
private theorem box27702_13_gram92_right_eq : splitChild? row27702Orientation.signs box27702_13_gram92_run0 0 0 3 11 (-81293143220793) true = box27702_13_gram92_right := by decide +kernel

private def box27702_13_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram92_left.bind (run row27702Orientation.signs 32 0xb26382b121b03210b263326121b03210b261a26121b081b38163a653a681b26121b0a4b865b361b38493b2615261403121b063b961b5ba8598b386b385b365b361b3856353b143b1b031))).map Grid.toRows)
private def box27702_13_gram93_run0 : Option (Grid 12) := box27702_13_gram93_run0Rows.map Grid.ofRows
private theorem box27702_13_gram93_run0_eq : (box27702_13_gram92_left.bind (run row27702Orientation.signs 32 0xb26382b121b03210b263326121b03210b261a26121b081b38163a653a681b26121b0a4b865b361b38493b2615261403121b063b961b5ba8598b386b385b365b361b3856353b143b1b031)) = box27702_13_gram93_run0 := by decide +kernel

private def box27702_13_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram93_run0.bind (run row27702Orientation.signs 5 0xb26382b121b03210b263))).map Grid.toRows)
private def box27702_13_gram93_run32 : Option (Grid 12) := box27702_13_gram93_run32Rows.map Grid.ofRows
private theorem box27702_13_gram93_run32_eq : (box27702_13_gram93_run0.bind (run row27702Orientation.signs 5 0xb26382b121b03210b263)) = box27702_13_gram93_run32 := by decide +kernel

private theorem box27702_13_gram93_run : box27702_13_gram92_left.bind (run row27702Orientation.signs 37 0xb26382b121b03210b263326121b03210b261a26121b081b38163a653a681b26121b0a4b865b361b38493b2615261403121b063b961b5ba8598b386b385b365b361b3856353b143b1b031) = box27702_13_gram93_run32 :=
  run_from_eq row27702Orientation.signs 32 5 0xb26382b121b03210b263326121b03210b261a26121b081b38163a653a681b26121b0a4b865b361b38493b2615261403121b063b961b5ba8598b386b385b365b361b3856353b143b1b031 box27702_13_gram93_run0_eq (box27702_13_gram93_run32_eq)

private def box27702_13_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram93_run32 0 0 1 11 (101943933003092) false).map Grid.toRows)
private def box27702_13_gram93_left : Option (Grid 12) := box27702_13_gram93_leftRows.map Grid.ofRows
private theorem box27702_13_gram93_left_eq : splitChild? row27702Orientation.signs box27702_13_gram93_run32 0 0 1 11 (101943933003092) false = box27702_13_gram93_left := by decide +kernel

private def box27702_13_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_13_gram93_run32 0 0 1 11 (101943933003092) true).map Grid.toRows)
private def box27702_13_gram93_right : Option (Grid 12) := box27702_13_gram93_rightRows.map Grid.ofRows
private theorem box27702_13_gram93_right_eq : splitChild? row27702Orientation.signs box27702_13_gram93_run32 0 0 1 11 (101943933003092) true = box27702_13_gram93_right := by decide +kernel

private def box27702_13_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram93_left.bind (run row27702Orientation.signs 26 0x542052a842a7a274a47285b152b182a1a281b261826142b021b0549042a781b361b3905354b153b150b1a281b2618261b03121b0))).map Grid.toRows)
private def box27702_13_gram94_run0 : Option (Grid 12) := box27702_13_gram94_run0Rows.map Grid.ofRows
private theorem box27702_13_gram94_run0_eq : (box27702_13_gram93_left.bind (run row27702Orientation.signs 26 0x542052a842a7a274a47285b152b182a1a281b261826142b021b0549042a781b361b3905354b153b150b1a281b2618261b03121b0)) = box27702_13_gram94_run0 := by decide +kernel

private theorem box27702_13_gram94_run : box27702_13_gram93_left.bind (run row27702Orientation.signs 26 0x542052a842a7a274a47285b152b182a1a281b261826142b021b0549042a781b361b3905354b153b150b1a281b2618261b03121b0) = box27702_13_gram94_run0 :=
  box27702_13_gram94_run0_eq

def box27702_13_gram94 : Tree 12 := .close 26 0x542052a842a7a274a47285b152b182a1a281b261826142b021b0549042a781b361b3905354b153b150b1a281b2618261b03121b0
private theorem box27702_13_gram94_checked : box27702_13_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram93_left = true :=
  Tree.checkToFrom_close_eq box27702_13_gram94_run (by decide +kernel)

private def box27702_13_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram93_right.bind (run row27702Orientation.signs 32 0x208682a552a4a274a47285b154b152b1a281b261826142b021b05490a4b842a7a1b581b361b3b4938493b26384b143b182b150b1ba81a2818261b03121b03210))).map Grid.toRows)
private def box27702_13_gram95_run0 : Option (Grid 12) := box27702_13_gram95_run0Rows.map Grid.ofRows
private theorem box27702_13_gram95_run0_eq : (box27702_13_gram93_right.bind (run row27702Orientation.signs 32 0x208682a552a4a274a47285b154b152b1a281b261826142b021b05490a4b842a7a1b581b361b3b4938493b26384b143b182b150b1ba81a2818261b03121b03210)) = box27702_13_gram95_run0 := by decide +kernel

private theorem box27702_13_gram95_run : box27702_13_gram93_right.bind (run row27702Orientation.signs 32 0x208682a552a4a274a47285b154b152b1a281b261826142b021b05490a4b842a7a1b581b361b3b4938493b26384b143b182b150b1ba81a2818261b03121b03210) = box27702_13_gram95_run0 :=
  box27702_13_gram95_run0_eq

def box27702_13_gram95 : Tree 12 := .close 32 0x208682a552a4a274a47285b154b152b1a281b261826142b021b05490a4b842a7a1b581b361b3b4938493b26384b143b182b150b1ba81a2818261b03121b03210
private theorem box27702_13_gram95_checked : box27702_13_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram93_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram95_run (by decide +kernel)

def box27702_13_gram93 : Tree 12 := .split 37 0xb26382b121b03210b263326121b03210b261a26121b081b38163a653a681b26121b0a4b865b361b38493b2615261403121b063b961b5ba8598b386b385b365b361b3856353b143b1b031 1 11 (101943933003092) box27702_13_gram94 box27702_13_gram95
private theorem box27702_13_gram93_checked : box27702_13_gram93.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram92_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram93_run box27702_13_gram93_left_eq box27702_13_gram93_right_eq box27702_13_gram94_checked box27702_13_gram95_checked

private def box27702_13_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram92_right.bind (run row27702Orientation.signs 32 0x90a7a09797a57592a09290429241403121b09740b24042a770629742764252b1a281826121b0a490a9b852a842a7a1b56053a082a472ba81a281b2619261826142b021b0a490a9b842a7a1b5a09586b38091ba81a481a281b261a2618261903121b063b9a9b861b8a0b5ba85a68598b386b395b385b365b364b391b381b361b380b38563a65353b150b1b031))).map Grid.toRows)
private def box27702_13_gram96_run0 : Option (Grid 12) := box27702_13_gram96_run0Rows.map Grid.ofRows
private theorem box27702_13_gram96_run0_eq : (box27702_13_gram92_right.bind (run row27702Orientation.signs 32 0x90a7a09797a57592a09290429241403121b09740b24042a770629742764252b1a281826121b0a490a9b852a842a7a1b56053a082a472ba81a281b2619261826142b021b0a490a9b842a7a1b5a09586b38091ba81a481a281b261a2618261903121b063b9a9b861b8a0b5ba85a68598b386b395b385b365b364b391b381b361b380b38563a65353b150b1b031)) = box27702_13_gram96_run0 := by decide +kernel

private def box27702_13_gram96_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram96_run0.bind (run row27702Orientation.signs 32 0x90a7a09797a57592a09290429241403121b09740b24042a770629742764252b1a281826121b0a490a9b852a842a7a1b56053a082a472ba81a281b2619261826142b021b0a490a9b842a7a1b5))).map Grid.toRows)
private def box27702_13_gram96_run32 : Option (Grid 12) := box27702_13_gram96_run32Rows.map Grid.ofRows
private theorem box27702_13_gram96_run32_eq : (box27702_13_gram96_run0.bind (run row27702Orientation.signs 32 0x90a7a09797a57592a09290429241403121b09740b24042a770629742764252b1a281826121b0a490a9b852a842a7a1b56053a082a472ba81a281b2619261826142b021b0a490a9b842a7a1b5)) = box27702_13_gram96_run32 := by decide +kernel

private def box27702_13_gram96_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram96_run32.bind (run row27702Orientation.signs 6 0x90a7a09797a57592a0929042))).map Grid.toRows)
private def box27702_13_gram96_run64 : Option (Grid 12) := box27702_13_gram96_run64Rows.map Grid.ofRows
private theorem box27702_13_gram96_run64_eq : (box27702_13_gram96_run32.bind (run row27702Orientation.signs 6 0x90a7a09797a57592a0929042)) = box27702_13_gram96_run64 := by decide +kernel

private theorem box27702_13_gram96_run : box27702_13_gram92_right.bind (run row27702Orientation.signs 70 0x90a7a09797a57592a09290429241403121b09740b24042a770629742764252b1a281826121b0a490a9b852a842a7a1b56053a082a472ba81a281b2619261826142b021b0a490a9b842a7a1b5a09586b38091ba81a481a281b261a2618261903121b063b9a9b861b8a0b5ba85a68598b386b395b385b365b364b391b381b361b380b38563a65353b150b1b031) = box27702_13_gram96_run64 :=
  run_from_eq row27702Orientation.signs 32 38 0x90a7a09797a57592a09290429241403121b09740b24042a770629742764252b1a281826121b0a490a9b852a842a7a1b56053a082a472ba81a281b2619261826142b021b0a490a9b842a7a1b5a09586b38091ba81a481a281b261a2618261903121b063b9a9b861b8a0b5ba85a68598b386b395b385b365b364b391b381b361b380b38563a65353b150b1b031 box27702_13_gram96_run0_eq (run_from_eq row27702Orientation.signs 32 6 0x90a7a09797a57592a09290429241403121b09740b24042a770629742764252b1a281826121b0a490a9b852a842a7a1b56053a082a472ba81a281b2619261826142b021b0a490a9b842a7a1b5 box27702_13_gram96_run32_eq (box27702_13_gram96_run64_eq))

def box27702_13_gram96 : Tree 12 := .close 70 0x90a7a09797a57592a09290429241403121b09740b24042a770629742764252b1a281826121b0a490a9b852a842a7a1b56053a082a472ba81a281b2619261826142b021b0a490a9b842a7a1b5a09586b38091ba81a481a281b261a2618261903121b063b9a9b861b8a0b5ba85a68598b386b395b385b365b364b391b381b361b380b38563a65353b150b1b031
private theorem box27702_13_gram96_checked : box27702_13_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram92_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram96_run (by decide +kernel)

def box27702_13_gram92 : Tree 12 := .split 10 0x9140a6b5a1b561b565b3849384b153b143b1ba81 3 11 (-81293143220793) box27702_13_gram93 box27702_13_gram96
private theorem box27702_13_gram92_checked : box27702_13_gram92.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram88_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram92_run box27702_13_gram92_left_eq box27702_13_gram92_right_eq box27702_13_gram93_checked box27702_13_gram96_checked

def box27702_13_gram88 : Tree 12 := .split 2 0x823063b9 1 11 (96993156943041) box27702_13_gram89 box27702_13_gram92
private theorem box27702_13_gram88_checked : box27702_13_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram87_left = true :=
  Tree.checkToFrom_split_eq box27702_13_gram88_run box27702_13_gram88_left_eq box27702_13_gram88_right_eq box27702_13_gram89_checked box27702_13_gram92_checked

private def box27702_13_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_13_gram87_right.bind (run row27702Orientation.signs 4 0xb69363b8b39898b3))).map Grid.toRows)
private def box27702_13_gram97_run0 : Option (Grid 12) := box27702_13_gram97_run0Rows.map Grid.ofRows
private theorem box27702_13_gram97_run0_eq : (box27702_13_gram87_right.bind (run row27702Orientation.signs 4 0xb69363b8b39898b3)) = box27702_13_gram97_run0 := by decide +kernel

private theorem box27702_13_gram97_run : box27702_13_gram87_right.bind (run row27702Orientation.signs 4 0xb69363b8b39898b3) = box27702_13_gram97_run0 :=
  box27702_13_gram97_run0_eq

def box27702_13_gram97 : Tree 12 := .close 4 0xb69363b8b39898b3
private theorem box27702_13_gram97_checked : box27702_13_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram87_right = true :=
  Tree.checkToFrom_close_eq box27702_13_gram97_run (by decide +kernel)

def box27702_13_gram87 : Tree 12 := .split 3 0xa1b5ba81b041 3 11 (-72384472858514) box27702_13_gram88 box27702_13_gram97
private theorem box27702_13_gram87_checked : box27702_13_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram81_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram87_run box27702_13_gram87_left_eq box27702_13_gram87_right_eq box27702_13_gram88_checked box27702_13_gram97_checked

def box27702_13_gram81 : Tree 12 := .split 1 0x43b9 1 11 (87091604822939) box27702_13_gram82 box27702_13_gram87
theorem box27702_13_gram81_checked : box27702_13_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_13_gram53_right = true :=
  Tree.checkToFrom_split_eq box27702_13_gram81_run box27702_13_gram81_left_eq box27702_13_gram81_right_eq box27702_13_gram82_checked box27702_13_gram87_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
