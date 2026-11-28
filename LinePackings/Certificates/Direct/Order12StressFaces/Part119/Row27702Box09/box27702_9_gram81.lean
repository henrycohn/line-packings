module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box09.Bounds

/-! # Gram checks for row 27702 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_9_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram51_right.bind (run row27702Orientation.signs 11 0xb38686b963b9b38698b386b963b943b9b38698b386b3))).map Grid.toRows)
private def box27702_9_gram81_run0 : Option (Grid 12) := box27702_9_gram81_run0Rows.map Grid.ofRows
private theorem box27702_9_gram81_run0_eq : (box27702_9_gram51_right.bind (run row27702Orientation.signs 11 0xb38686b963b9b38698b386b963b943b9b38698b386b3)) = box27702_9_gram81_run0 := by decide +kernel

private theorem box27702_9_gram81_run : box27702_9_gram51_right.bind (run row27702Orientation.signs 11 0xb38686b963b9b38698b386b963b943b9b38698b386b3) = box27702_9_gram81_run0 :=
  box27702_9_gram81_run0_eq

private def box27702_9_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram81_run0 0 0 1 11 (85553168844910) false).map Grid.toRows)
private def box27702_9_gram81_left : Option (Grid 12) := box27702_9_gram81_leftRows.map Grid.ofRows
private theorem box27702_9_gram81_left_eq : splitChild? row27702Orientation.signs box27702_9_gram81_run0 0 0 1 11 (85553168844910) false = box27702_9_gram81_left := by decide +kernel

private def box27702_9_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram81_run0 0 0 1 11 (85553168844910) true).map Grid.toRows)
private def box27702_9_gram81_right : Option (Grid 12) := box27702_9_gram81_rightRows.map Grid.ofRows
private theorem box27702_9_gram81_right_eq : splitChild? row27702Orientation.signs box27702_9_gram81_run0 0 0 1 11 (85553168844910) true = box27702_9_gram81_right := by decide +kernel

private def box27702_9_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram81_left.bind (run row27702Orientation.signs 9 0x3210403121b0521061b565b343b150b1b031))).map Grid.toRows)
private def box27702_9_gram82_run0 : Option (Grid 12) := box27702_9_gram82_run0Rows.map Grid.ofRows
private theorem box27702_9_gram82_run0_eq : (box27702_9_gram81_left.bind (run row27702Orientation.signs 9 0x3210403121b0521061b565b343b150b1b031)) = box27702_9_gram82_run0 := by decide +kernel

private theorem box27702_9_gram82_run : box27702_9_gram81_left.bind (run row27702Orientation.signs 9 0x3210403121b0521061b565b343b150b1b031) = box27702_9_gram82_run0 :=
  box27702_9_gram82_run0_eq

private def box27702_9_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram82_run0 0 0 3 11 (-69294700404997) false).map Grid.toRows)
private def box27702_9_gram82_left : Option (Grid 12) := box27702_9_gram82_leftRows.map Grid.ofRows
private theorem box27702_9_gram82_left_eq : splitChild? row27702Orientation.signs box27702_9_gram82_run0 0 0 3 11 (-69294700404997) false = box27702_9_gram82_left := by decide +kernel

private def box27702_9_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram82_run0 0 0 3 11 (-69294700404997) true).map Grid.toRows)
private def box27702_9_gram82_right : Option (Grid 12) := box27702_9_gram82_rightRows.map Grid.ofRows
private theorem box27702_9_gram82_right_eq : splitChild? row27702Orientation.signs box27702_9_gram82_run0 0 0 3 11 (-69294700404997) true = box27702_9_gram82_right := by decide +kernel

private def box27702_9_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram82_left.bind (run row27702Orientation.signs 32 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095ba8595b365b39283856352639053a0826132803252b180b15361b26182613261b231502121303210a9b8a4b8a295ba8565b39283856352638163613285b184b153618261326121303210a9b8ba8585638163613285b132612130321086b365b361b384938563826381635261326121b063b961b898b381b361b3ba5353b1b031))).map Grid.toRows)
private def box27702_9_gram83_run0 : Option (Grid 12) := box27702_9_gram83_run0Rows.map Grid.ofRows
private theorem box27702_9_gram83_run0_eq : (box27702_9_gram82_left.bind (run row27702Orientation.signs 32 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095ba8595b365b39283856352639053a0826132803252b180b15361b26182613261b231502121303210a9b8a4b8a295ba8565b39283856352638163613285b184b153618261326121303210a9b8ba8585638163613285b132612130321086b365b361b384938563826381635261326121b063b961b898b381b361b3ba5353b1b031)) = box27702_9_gram83_run0 := by decide +kernel

private def box27702_9_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram83_run0.bind (run row27702Orientation.signs 32 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095ba8595b365b39283856352639053a0826132803252b180b15361b26182613261b231502121303210a9b8a4b8a295ba8565b39283856352638163613285b184b1))).map Grid.toRows)
private def box27702_9_gram83_run32 : Option (Grid 12) := box27702_9_gram83_run32Rows.map Grid.ofRows
private theorem box27702_9_gram83_run32_eq : (box27702_9_gram83_run0.bind (run row27702Orientation.signs 32 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095ba8595b365b39283856352639053a0826132803252b180b15361b26182613261b231502121303210a9b8a4b8a295ba8565b39283856352638163613285b184b1)) = box27702_9_gram83_run32 := by decide +kernel

private def box27702_9_gram83_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram83_run32.bind (run row27702Orientation.signs 24 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095))).map Grid.toRows)
private def box27702_9_gram83_run64 : Option (Grid 12) := box27702_9_gram83_run64Rows.map Grid.ofRows
private theorem box27702_9_gram83_run64_eq : (box27702_9_gram83_run32.bind (run row27702Orientation.signs 24 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095)) = box27702_9_gram83_run64 := by decide +kernel

private theorem box27702_9_gram83_run : box27702_9_gram82_left.bind (run row27702Orientation.signs 88 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095ba8595b365b39283856352639053a0826132803252b180b15361b26182613261b231502121303210a9b8a4b8a295ba8565b39283856352638163613285b184b153618261326121303210a9b8ba8585638163613285b132612130321086b365b361b384938563826381635261326121b063b961b898b381b361b3ba5353b1b031) = box27702_9_gram83_run64 :=
  run_from_eq row27702Orientation.signs 32 56 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095ba8595b365b39283856352639053a0826132803252b180b15361b26182613261b231502121303210a9b8a4b8a295ba8565b39283856352638163613285b184b153618261326121303210a9b8ba8585638163613285b132612130321086b365b361b384938563826381635261326121b063b961b898b381b361b3ba5353b1b031 box27702_9_gram83_run0_eq (run_from_eq row27702Orientation.signs 32 24 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095ba8595b365b39283856352639053a0826132803252b180b15361b26182613261b231502121303210a9b8a4b8a295ba8565b39283856352638163613285b184b1 box27702_9_gram83_run32_eq (box27702_9_gram83_run64_eq))

def box27702_9_gram83 : Tree 12 := .close 88 0x208682a5a295a27486b395b352b38563a47252b15361b261b2314231b3216321a49021303210a9b842a792b6a295a095ba8595b365b39283856352639053a0826132803252b180b15361b26182613261b231502121303210a9b8a4b8a295ba8565b39283856352638163613285b184b153618261326121303210a9b8ba8585638163613285b132612130321086b365b361b384938563826381635261326121b063b961b898b381b361b3ba5353b1b031
private theorem box27702_9_gram83_checked : box27702_9_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram82_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram83_run (by decide +kernel)

private def box27702_9_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram82_right.bind (run row27702Orientation.signs 15 0xb362b261326121b0b21063b8b398619498b364b391b361b3914343b1b031))).map Grid.toRows)
private def box27702_9_gram84_run0 : Option (Grid 12) := box27702_9_gram84_run0Rows.map Grid.ofRows
private theorem box27702_9_gram84_run0_eq : (box27702_9_gram82_right.bind (run row27702Orientation.signs 15 0xb362b261326121b0b21063b8b398619498b364b391b361b3914343b1b031)) = box27702_9_gram84_run0 := by decide +kernel

private theorem box27702_9_gram84_run : box27702_9_gram82_right.bind (run row27702Orientation.signs 15 0xb362b261326121b0b21063b8b398619498b364b391b361b3914343b1b031) = box27702_9_gram84_run0 :=
  box27702_9_gram84_run0_eq

def box27702_9_gram84 : Tree 12 := .close 15 0xb362b261326121b0b21063b8b398619498b364b391b361b3914343b1b031
private theorem box27702_9_gram84_checked : box27702_9_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram82_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram84_run (by decide +kernel)

def box27702_9_gram82 : Tree 12 := .split 9 0x3210403121b0521061b565b343b150b1b031 3 11 (-69294700404997) box27702_9_gram83 box27702_9_gram84
private theorem box27702_9_gram82_checked : box27702_9_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram81_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram82_run box27702_9_gram82_left_eq box27702_9_gram82_right_eq box27702_9_gram83_checked box27702_9_gram84_checked

private def box27702_9_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram81_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041))).map Grid.toRows)
private def box27702_9_gram85_run0 : Option (Grid 12) := box27702_9_gram85_run0Rows.map Grid.ofRows
private theorem box27702_9_gram85_run0_eq : (box27702_9_gram81_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041)) = box27702_9_gram85_run0 := by decide +kernel

private theorem box27702_9_gram85_run : box27702_9_gram81_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041) = box27702_9_gram85_run0 :=
  box27702_9_gram85_run0_eq

private def box27702_9_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram85_run0 0 0 3 11 (-69294700404997) false).map Grid.toRows)
private def box27702_9_gram85_left : Option (Grid 12) := box27702_9_gram85_leftRows.map Grid.ofRows
private theorem box27702_9_gram85_left_eq : splitChild? row27702Orientation.signs box27702_9_gram85_run0 0 0 3 11 (-69294700404997) false = box27702_9_gram85_left := by decide +kernel

private def box27702_9_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram85_run0 0 0 3 11 (-69294700404997) true).map Grid.toRows)
private def box27702_9_gram85_right : Option (Grid 12) := box27702_9_gram85_rightRows.map Grid.ofRows
private theorem box27702_9_gram85_right_eq : splitChild? row27702Orientation.signs box27702_9_gram85_run0 0 0 3 11 (-69294700404997) true = box27702_9_gram85_right := by decide +kernel

private def box27702_9_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram85_left.bind (run row27702Orientation.signs 13 0xb263321021b0b263321086b321b063b961b598b365b353b1b031))).map Grid.toRows)
private def box27702_9_gram86_run0 : Option (Grid 12) := box27702_9_gram86_run0Rows.map Grid.ofRows
private theorem box27702_9_gram86_run0_eq : (box27702_9_gram85_left.bind (run row27702Orientation.signs 13 0xb263321021b0b263321086b321b063b961b598b365b353b1b031)) = box27702_9_gram86_run0 := by decide +kernel

private theorem box27702_9_gram86_run : box27702_9_gram85_left.bind (run row27702Orientation.signs 13 0xb263321021b0b263321086b321b063b961b598b365b353b1b031) = box27702_9_gram86_run0 :=
  box27702_9_gram86_run0_eq

private def box27702_9_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram86_run0 0 0 1 11 (95925795842076) false).map Grid.toRows)
private def box27702_9_gram86_left : Option (Grid 12) := box27702_9_gram86_leftRows.map Grid.ofRows
private theorem box27702_9_gram86_left_eq : splitChild? row27702Orientation.signs box27702_9_gram86_run0 0 0 1 11 (95925795842076) false = box27702_9_gram86_left := by decide +kernel

private def box27702_9_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram86_run0 0 0 1 11 (95925795842076) true).map Grid.toRows)
private def box27702_9_gram86_right : Option (Grid 12) := box27702_9_gram86_rightRows.map Grid.ofRows
private theorem box27702_9_gram86_right_eq : splitChild? row27702Orientation.signs box27702_9_gram86_run0 0 0 1 11 (95925795842076) true = box27702_9_gram86_right := by decide +kernel

private def box27702_9_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram86_left.bind (run row27702Orientation.signs 32 0xb962b241924042a742b1a2818261924140314321a49021303210a9b842a792b6a1b5a0b5ba85b263a082a472613285b142b180b1ba81a28182613261a49021303210a9b842a7a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba8591b3856381639053a2b1326121b061b891b6ba8595b365b382b381b361b38563b26353b132b150b1b031))).map Grid.toRows)
private def box27702_9_gram87_run0 : Option (Grid 12) := box27702_9_gram87_run0Rows.map Grid.ofRows
private theorem box27702_9_gram87_run0_eq : (box27702_9_gram86_left.bind (run row27702Orientation.signs 32 0xb962b241924042a742b1a2818261924140314321a49021303210a9b842a792b6a1b5a0b5ba85b263a082a472613285b142b180b1ba81a28182613261a49021303210a9b842a7a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba8591b3856381639053a2b1326121b061b891b6ba8595b365b382b381b361b38563b26353b132b150b1b031)) = box27702_9_gram87_run0 := by decide +kernel

private def box27702_9_gram87_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram87_run0.bind (run row27702Orientation.signs 32 0xb962b241924042a742b1a2818261924140314321a49021303210a9b842a792b6a1b5a0b5ba85b263a082a472613285b142b180b1ba81a28182613261a49021303210a9b842a7a1b5a0b5ba858163a0826132))).map Grid.toRows)
private def box27702_9_gram87_run32 : Option (Grid 12) := box27702_9_gram87_run32Rows.map Grid.ofRows
private theorem box27702_9_gram87_run32_eq : (box27702_9_gram87_run0.bind (run row27702Orientation.signs 32 0xb962b241924042a742b1a2818261924140314321a49021303210a9b842a792b6a1b5a0b5ba85b263a082a472613285b142b180b1ba81a28182613261a49021303210a9b842a7a1b5a0b5ba858163a0826132)) = box27702_9_gram87_run32 := by decide +kernel

private def box27702_9_gram87_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram87_run32.bind (run row27702Orientation.signs 9 0xb962b241924042a742b1a281826192414031))).map Grid.toRows)
private def box27702_9_gram87_run64 : Option (Grid 12) := box27702_9_gram87_run64Rows.map Grid.ofRows
private theorem box27702_9_gram87_run64_eq : (box27702_9_gram87_run32.bind (run row27702Orientation.signs 9 0xb962b241924042a742b1a281826192414031)) = box27702_9_gram87_run64 := by decide +kernel

private theorem box27702_9_gram87_run : box27702_9_gram86_left.bind (run row27702Orientation.signs 73 0xb962b241924042a742b1a2818261924140314321a49021303210a9b842a792b6a1b5a0b5ba85b263a082a472613285b142b180b1ba81a28182613261a49021303210a9b842a7a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba8591b3856381639053a2b1326121b061b891b6ba8595b365b382b381b361b38563b26353b132b150b1b031) = box27702_9_gram87_run64 :=
  run_from_eq row27702Orientation.signs 32 41 0xb962b241924042a742b1a2818261924140314321a49021303210a9b842a792b6a1b5a0b5ba85b263a082a472613285b142b180b1ba81a28182613261a49021303210a9b842a7a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba8591b3856381639053a2b1326121b061b891b6ba8595b365b382b381b361b38563b26353b132b150b1b031 box27702_9_gram87_run0_eq (run_from_eq row27702Orientation.signs 32 9 0xb962b241924042a742b1a2818261924140314321a49021303210a9b842a792b6a1b5a0b5ba85b263a082a472613285b142b180b1ba81a28182613261a49021303210a9b842a7a1b5a0b5ba858163a0826132 box27702_9_gram87_run32_eq (box27702_9_gram87_run64_eq))

def box27702_9_gram87 : Tree 12 := .close 73 0xb962b241924042a742b1a2818261924140314321a49021303210a9b842a792b6a1b5a0b5ba85b263a082a472613285b142b180b1ba81a28182613261a49021303210a9b842a7a1b5a0b5ba858163a082613285b180b1ba81a281826132612130321061b8a1b5ba8591b3856381639053a2b1326121b061b891b6ba8595b365b382b381b361b38563b26353b132b150b1b031
private theorem box27702_9_gram87_checked : box27702_9_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram86_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram87_run (by decide +kernel)

private def box27702_9_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram86_right.bind (run row27702Orientation.signs 19 0xa9b8b263ba81326181b361b38163a2b121b09140a1b561b565b361b3826384b153b1ba81b031))).map Grid.toRows)
private def box27702_9_gram88_run0 : Option (Grid 12) := box27702_9_gram88_run0Rows.map Grid.ofRows
private theorem box27702_9_gram88_run0_eq : (box27702_9_gram86_right.bind (run row27702Orientation.signs 19 0xa9b8b263ba81326181b361b38163a2b121b09140a1b561b565b361b3826384b153b1ba81b031)) = box27702_9_gram88_run0 := by decide +kernel

private theorem box27702_9_gram88_run : box27702_9_gram86_right.bind (run row27702Orientation.signs 19 0xa9b8b263ba81326181b361b38163a2b121b09140a1b561b565b361b3826384b153b1ba81b031) = box27702_9_gram88_run0 :=
  box27702_9_gram88_run0_eq

private def box27702_9_gram88_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram88_run0 0 0 3 11 (-78409308635735) false).map Grid.toRows)
private def box27702_9_gram88_left : Option (Grid 12) := box27702_9_gram88_leftRows.map Grid.ofRows
private theorem box27702_9_gram88_left_eq : splitChild? row27702Orientation.signs box27702_9_gram88_run0 0 0 3 11 (-78409308635735) false = box27702_9_gram88_left := by decide +kernel

private def box27702_9_gram88_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_9_gram88_run0 0 0 3 11 (-78409308635735) true).map Grid.toRows)
private def box27702_9_gram88_right : Option (Grid 12) := box27702_9_gram88_rightRows.map Grid.ofRows
private theorem box27702_9_gram88_right_eq : splitChild? row27702Orientation.signs box27702_9_gram88_run0 0 0 3 11 (-78409308635735) true = box27702_9_gram88_right := by decide +kernel

private def box27702_9_gram89_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram88_left.bind (run row27702Orientation.signs 32 0x9042924142a7a2749263a472a481a2818261326121b0321042a7a1b586b361b38493b263a472ba81a481a28182613261423142b021b0321063b998b386b391b381b361b38493b26343b1b03121b03210))).map Grid.toRows)
private def box27702_9_gram89_run0 : Option (Grid 12) := box27702_9_gram89_run0Rows.map Grid.ofRows
private theorem box27702_9_gram89_run0_eq : (box27702_9_gram88_left.bind (run row27702Orientation.signs 32 0x9042924142a7a2749263a472a481a2818261326121b0321042a7a1b586b361b38493b263a472ba81a481a28182613261423142b021b0321063b998b386b391b381b361b38493b26343b1b03121b03210)) = box27702_9_gram89_run0 := by decide +kernel

private def box27702_9_gram89_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram89_run0.bind (run row27702Orientation.signs 8 0x9042924142a7a2749263a472a481a281))).map Grid.toRows)
private def box27702_9_gram89_run32 : Option (Grid 12) := box27702_9_gram89_run32Rows.map Grid.ofRows
private theorem box27702_9_gram89_run32_eq : (box27702_9_gram89_run0.bind (run row27702Orientation.signs 8 0x9042924142a7a2749263a472a481a281)) = box27702_9_gram89_run32 := by decide +kernel

private theorem box27702_9_gram89_run : box27702_9_gram88_left.bind (run row27702Orientation.signs 40 0x9042924142a7a2749263a472a481a2818261326121b0321042a7a1b586b361b38493b263a472ba81a481a28182613261423142b021b0321063b998b386b391b381b361b38493b26343b1b03121b03210) = box27702_9_gram89_run32 :=
  run_from_eq row27702Orientation.signs 32 8 0x9042924142a7a2749263a472a481a2818261326121b0321042a7a1b586b361b38493b263a472ba81a481a28182613261423142b021b0321063b998b386b391b381b361b38493b26343b1b03121b03210 box27702_9_gram89_run0_eq (box27702_9_gram89_run32_eq)

def box27702_9_gram89 : Tree 12 := .close 40 0x9042924142a7a2749263a472a481a2818261326121b0321042a7a1b586b361b38493b263a472ba81a481a28182613261423142b021b0321063b998b386b391b381b361b38493b26343b1b03121b03210
private theorem box27702_9_gram89_checked : box27702_9_gram89.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram88_left = true :=
  Tree.checkToFrom_close_eq box27702_9_gram89_run (by decide +kernel)

private def box27702_9_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram88_right.bind (run row27702Orientation.signs 32 0xa9729742a28182619241423121303210a9b842a7ba858563a472a28142818261326142b021b0a49063b9a9b861b8a0b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b150b1b0313210))).map Grid.toRows)
private def box27702_9_gram90_run0 : Option (Grid 12) := box27702_9_gram90_run0Rows.map Grid.ofRows
private theorem box27702_9_gram90_run0_eq : (box27702_9_gram88_right.bind (run row27702Orientation.signs 32 0xa9729742a28182619241423121303210a9b842a7ba858563a472a28142818261326142b021b0a49063b9a9b861b8a0b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b150b1b0313210)) = box27702_9_gram90_run0 := by decide +kernel

private def box27702_9_gram90_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram90_run0.bind (run row27702Orientation.signs 9 0xa9729742a28182619241423121303210a9b8))).map Grid.toRows)
private def box27702_9_gram90_run32 : Option (Grid 12) := box27702_9_gram90_run32Rows.map Grid.ofRows
private theorem box27702_9_gram90_run32_eq : (box27702_9_gram90_run0.bind (run row27702Orientation.signs 9 0xa9729742a28182619241423121303210a9b8)) = box27702_9_gram90_run32 := by decide +kernel

private theorem box27702_9_gram90_run : box27702_9_gram88_right.bind (run row27702Orientation.signs 41 0xa9729742a28182619241423121303210a9b842a7ba858563a472a28142818261326142b021b0a49063b9a9b861b8a0b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b150b1b0313210) = box27702_9_gram90_run32 :=
  run_from_eq row27702Orientation.signs 32 9 0xa9729742a28182619241423121303210a9b842a7ba858563a472a28142818261326142b021b0a49063b9a9b861b8a0b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b150b1b0313210 box27702_9_gram90_run0_eq (box27702_9_gram90_run32_eq)

def box27702_9_gram90 : Tree 12 := .close 41 0xa9729742a28182619241423121303210a9b842a7ba858563a472a28142818261326142b021b0a49063b9a9b861b8a0b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b150b1b0313210
private theorem box27702_9_gram90_checked : box27702_9_gram90.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram88_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram90_run (by decide +kernel)

def box27702_9_gram88 : Tree 12 := .split 19 0xa9b8b263ba81326181b361b38163a2b121b09140a1b561b565b361b3826384b153b1ba81b031 3 11 (-78409308635735) box27702_9_gram89 box27702_9_gram90
private theorem box27702_9_gram88_checked : box27702_9_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram86_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram88_run box27702_9_gram88_left_eq box27702_9_gram88_right_eq box27702_9_gram89_checked box27702_9_gram90_checked

def box27702_9_gram86 : Tree 12 := .split 13 0xb263321021b0b263321086b321b063b961b598b365b353b1b031 1 11 (95925795842076) box27702_9_gram87 box27702_9_gram88
private theorem box27702_9_gram86_checked : box27702_9_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram85_left = true :=
  Tree.checkToFrom_split_eq box27702_9_gram86_run box27702_9_gram86_left_eq box27702_9_gram86_right_eq box27702_9_gram87_checked box27702_9_gram88_checked

private def box27702_9_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram85_right.bind (run row27702Orientation.signs 32 0x52a3a2635263a653a362a632a2815361826132612130321063b9a3b861b8b398ba85a68598b365b361b385638163216353615261326121b0321086b963b961b8b39898b365b381b361b353b1b03121b063b8b398a6b561b598b365b3b031))).map Grid.toRows)
private def box27702_9_gram91_run0 : Option (Grid 12) := box27702_9_gram91_run0Rows.map Grid.ofRows
private theorem box27702_9_gram91_run0_eq : (box27702_9_gram85_right.bind (run row27702Orientation.signs 32 0x52a3a2635263a653a362a632a2815361826132612130321063b9a3b861b8b398ba85a68598b365b361b385638163216353615261326121b0321086b963b961b8b39898b365b381b361b353b1b03121b063b8b398a6b561b598b365b3b031)) = box27702_9_gram91_run0 := by decide +kernel

private def box27702_9_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_9_gram91_run0.bind (run row27702Orientation.signs 15 0x52a3a2635263a653a362a632a2815361826132612130321063b9a3b861b8))).map Grid.toRows)
private def box27702_9_gram91_run32 : Option (Grid 12) := box27702_9_gram91_run32Rows.map Grid.ofRows
private theorem box27702_9_gram91_run32_eq : (box27702_9_gram91_run0.bind (run row27702Orientation.signs 15 0x52a3a2635263a653a362a632a2815361826132612130321063b9a3b861b8)) = box27702_9_gram91_run32 := by decide +kernel

private theorem box27702_9_gram91_run : box27702_9_gram85_right.bind (run row27702Orientation.signs 47 0x52a3a2635263a653a362a632a2815361826132612130321063b9a3b861b8b398ba85a68598b365b361b385638163216353615261326121b0321086b963b961b8b39898b365b381b361b353b1b03121b063b8b398a6b561b598b365b3b031) = box27702_9_gram91_run32 :=
  run_from_eq row27702Orientation.signs 32 15 0x52a3a2635263a653a362a632a2815361826132612130321063b9a3b861b8b398ba85a68598b365b361b385638163216353615261326121b0321086b963b961b8b39898b365b381b361b353b1b03121b063b8b398a6b561b598b365b3b031 box27702_9_gram91_run0_eq (box27702_9_gram91_run32_eq)

def box27702_9_gram91 : Tree 12 := .close 47 0x52a3a2635263a653a362a632a2815361826132612130321063b9a3b861b8b398ba85a68598b365b361b385638163216353615261326121b0321086b963b961b8b39898b365b381b361b353b1b03121b063b8b398a6b561b598b365b3b031
private theorem box27702_9_gram91_checked : box27702_9_gram91.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram85_right = true :=
  Tree.checkToFrom_close_eq box27702_9_gram91_run (by decide +kernel)

def box27702_9_gram85 : Tree 12 := .split 3 0xa1b5ba81b041 3 11 (-69294700404997) box27702_9_gram86 box27702_9_gram91
private theorem box27702_9_gram85_checked : box27702_9_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram81_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram85_run box27702_9_gram85_left_eq box27702_9_gram85_right_eq box27702_9_gram86_checked box27702_9_gram91_checked

def box27702_9_gram81 : Tree 12 := .split 11 0xb38686b963b9b38698b386b963b943b9b38698b386b3 1 11 (85553168844910) box27702_9_gram82 box27702_9_gram85
theorem box27702_9_gram81_checked : box27702_9_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_9_gram51_right = true :=
  Tree.checkToFrom_split_eq box27702_9_gram81_run box27702_9_gram81_left_eq box27702_9_gram81_right_eq box27702_9_gram82_checked box27702_9_gram85_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
