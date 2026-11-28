module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box07.Bounds

/-! # Gram checks for row 27702 on coherence interval 7

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_7_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram47_right.bind (run row27702Orientation.signs 15 0x63b9b38686b963b9b38698b386b963b9b38698b386b963b9b38698b363b9))).map Grid.toRows)
private def box27702_7_gram75_run0 : Option (Grid 12) := box27702_7_gram75_run0Rows.map Grid.ofRows
private theorem box27702_7_gram75_run0_eq : (box27702_7_gram47_right.bind (run row27702Orientation.signs 15 0x63b9b38686b963b9b38698b386b963b9b38698b386b963b9b38698b363b9)) = box27702_7_gram75_run0 := by decide +kernel

private theorem box27702_7_gram75_run : box27702_7_gram47_right.bind (run row27702Orientation.signs 15 0x63b9b38686b963b9b38698b386b963b9b38698b386b963b9b38698b363b9) = box27702_7_gram75_run0 :=
  box27702_7_gram75_run0_eq

private def box27702_7_gram75_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram75_run0 0 0 1 11 (84762265434220) false).map Grid.toRows)
private def box27702_7_gram75_left : Option (Grid 12) := box27702_7_gram75_leftRows.map Grid.ofRows
private theorem box27702_7_gram75_left_eq : splitChild? row27702Orientation.signs box27702_7_gram75_run0 0 0 1 11 (84762265434220) false = box27702_7_gram75_left := by decide +kernel

private def box27702_7_gram75_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram75_run0 0 0 1 11 (84762265434220) true).map Grid.toRows)
private def box27702_7_gram75_right : Option (Grid 12) := box27702_7_gram75_rightRows.map Grid.ofRows
private theorem box27702_7_gram75_right_eq : splitChild? row27702Orientation.signs box27702_7_gram75_run0 0 0 1 11 (84762265434220) true = box27702_7_gram75_right := by decide +kernel

private def box27702_7_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram75_left.bind (run row27702Orientation.signs 32 0x63b9613232b1b261b3212130321063b9613232b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332612130321032b1213061b8b263816332b13210b263326121b061b8b2968163321092b661b321b0b21061b565b3b031))).map Grid.toRows)
private def box27702_7_gram76_run0 : Option (Grid 12) := box27702_7_gram76_run0Rows.map Grid.ofRows
private theorem box27702_7_gram76_run0_eq : (box27702_7_gram75_left.bind (run row27702Orientation.signs 32 0x63b9613232b1b261b3212130321063b9613232b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332612130321032b1213061b8b263816332b13210b263326121b061b8b2968163321092b661b321b0b21061b565b3b031)) = box27702_7_gram76_run0 := by decide +kernel

private def box27702_7_gram76_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram76_run0.bind (run row27702Orientation.signs 20 0x63b9613232b1b261b3212130321063b9613232b1b261b32121303210613232b1b261213032106132))).map Grid.toRows)
private def box27702_7_gram76_run32 : Option (Grid 12) := box27702_7_gram76_run32Rows.map Grid.ofRows
private theorem box27702_7_gram76_run32_eq : (box27702_7_gram76_run0.bind (run row27702Orientation.signs 20 0x63b9613232b1b261b3212130321063b9613232b1b261b32121303210613232b1b261213032106132)) = box27702_7_gram76_run32 := by decide +kernel

private theorem box27702_7_gram76_run : box27702_7_gram75_left.bind (run row27702Orientation.signs 52 0x63b9613232b1b261b3212130321063b9613232b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332612130321032b1213061b8b263816332b13210b263326121b061b8b2968163321092b661b321b0b21061b565b3b031) = box27702_7_gram76_run32 :=
  run_from_eq row27702Orientation.signs 32 20 0x63b9613232b1b261b3212130321063b9613232b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332612130321032b1213061b8b263816332b13210b263326121b061b8b2968163321092b661b321b0b21061b565b3b031 box27702_7_gram76_run0_eq (box27702_7_gram76_run32_eq)

private def box27702_7_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram76_run32 0 0 1 11 (74159654773980) false).map Grid.toRows)
private def box27702_7_gram76_left : Option (Grid 12) := box27702_7_gram76_leftRows.map Grid.ofRows
private theorem box27702_7_gram76_left_eq : splitChild? row27702Orientation.signs box27702_7_gram76_run32 0 0 1 11 (74159654773980) false = box27702_7_gram76_left := by decide +kernel

private def box27702_7_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram76_run32 0 0 1 11 (74159654773980) true).map Grid.toRows)
private def box27702_7_gram76_right : Option (Grid 12) := box27702_7_gram76_rightRows.map Grid.ofRows
private theorem box27702_7_gram76_right_eq : splitChild? row27702Orientation.signs box27702_7_gram76_run32 0 0 1 11 (74159654773980) true = box27702_7_gram76_right := by decide +kernel

private def box27702_7_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram76_left.bind (run row27702Orientation.signs 2 0xb261b231))).map Grid.toRows)
private def box27702_7_gram77_run0 : Option (Grid 12) := box27702_7_gram77_run0Rows.map Grid.ofRows
private theorem box27702_7_gram77_run0_eq : (box27702_7_gram76_left.bind (run row27702Orientation.signs 2 0xb261b231)) = box27702_7_gram77_run0 := by decide +kernel

private theorem box27702_7_gram77_run : box27702_7_gram76_left.bind (run row27702Orientation.signs 2 0xb261b231) = box27702_7_gram77_run0 :=
  box27702_7_gram77_run0_eq

def box27702_7_gram77 : Tree 12 := .close 2 0xb261b231
private theorem box27702_7_gram77_checked : box27702_7_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram76_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram77_run (by decide +kernel)

private def box27702_7_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram76_right.bind (run row27702Orientation.signs 7 0xb162613232b1b261b23121303210))).map Grid.toRows)
private def box27702_7_gram78_run0 : Option (Grid 12) := box27702_7_gram78_run0Rows.map Grid.ofRows
private theorem box27702_7_gram78_run0_eq : (box27702_7_gram76_right.bind (run row27702Orientation.signs 7 0xb162613232b1b261b23121303210)) = box27702_7_gram78_run0 := by decide +kernel

private theorem box27702_7_gram78_run : box27702_7_gram76_right.bind (run row27702Orientation.signs 7 0xb162613232b1b261b23121303210) = box27702_7_gram78_run0 :=
  box27702_7_gram78_run0_eq

def box27702_7_gram78 : Tree 12 := .close 7 0xb162613232b1b261b23121303210
private theorem box27702_7_gram78_checked : box27702_7_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram76_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram78_run (by decide +kernel)

def box27702_7_gram76 : Tree 12 := .split 52 0x63b9613232b1b261b3212130321063b9613232b1b261b32121303210613232b1b26121303210613232b121303210b26332b121303210b26332612130321032b1213061b8b263816332b13210b263326121b061b8b2968163321092b661b321b0b21061b565b3b031 1 11 (74159654773980) box27702_7_gram77 box27702_7_gram78
private theorem box27702_7_gram76_checked : box27702_7_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram75_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram76_run box27702_7_gram76_left_eq box27702_7_gram76_right_eq box27702_7_gram77_checked box27702_7_gram78_checked

private def box27702_7_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram75_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041))).map Grid.toRows)
private def box27702_7_gram79_run0 : Option (Grid 12) := box27702_7_gram79_run0Rows.map Grid.ofRows
private theorem box27702_7_gram79_run0_eq : (box27702_7_gram75_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041)) = box27702_7_gram79_run0 := by decide +kernel

private theorem box27702_7_gram79_run : box27702_7_gram75_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041) = box27702_7_gram79_run0 :=
  box27702_7_gram79_run0_eq

private def box27702_7_gram79_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram79_run0 0 0 3 11 (-67769769076174) false).map Grid.toRows)
private def box27702_7_gram79_left : Option (Grid 12) := box27702_7_gram79_leftRows.map Grid.ofRows
private theorem box27702_7_gram79_left_eq : splitChild? row27702Orientation.signs box27702_7_gram79_run0 0 0 3 11 (-67769769076174) false = box27702_7_gram79_left := by decide +kernel

private def box27702_7_gram79_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram79_run0 0 0 3 11 (-67769769076174) true).map Grid.toRows)
private def box27702_7_gram79_right : Option (Grid 12) := box27702_7_gram79_rightRows.map Grid.ofRows
private theorem box27702_7_gram79_right_eq : splitChild? row27702Orientation.signs box27702_7_gram79_run0 0 0 3 11 (-67769769076174) true = box27702_7_gram79_right := by decide +kernel

private def box27702_7_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram79_left.bind (run row27702Orientation.signs 32 0xb263326121303261213032106132326121303210816361323261213032106132326121303210326121303210326121303210326121303210326121b0b2633261321086b365b361b321b063b982b661b598b365b353b1b031))).map Grid.toRows)
private def box27702_7_gram80_run0 : Option (Grid 12) := box27702_7_gram80_run0Rows.map Grid.ofRows
private theorem box27702_7_gram80_run0_eq : (box27702_7_gram79_left.bind (run row27702Orientation.signs 32 0xb263326121303261213032106132326121303210816361323261213032106132326121303210326121303210326121303210326121303210326121b0b2633261321086b365b361b321b063b982b661b598b365b353b1b031)) = box27702_7_gram80_run0 := by decide +kernel

private def box27702_7_gram80_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram80_run0.bind (run row27702Orientation.signs 12 0xb26332612130326121303210613232612130321081636132))).map Grid.toRows)
private def box27702_7_gram80_run32 : Option (Grid 12) := box27702_7_gram80_run32Rows.map Grid.ofRows
private theorem box27702_7_gram80_run32_eq : (box27702_7_gram80_run0.bind (run row27702Orientation.signs 12 0xb26332612130326121303210613232612130321081636132)) = box27702_7_gram80_run32 := by decide +kernel

private theorem box27702_7_gram80_run : box27702_7_gram79_left.bind (run row27702Orientation.signs 44 0xb263326121303261213032106132326121303210816361323261213032106132326121303210326121303210326121303210326121303210326121b0b2633261321086b365b361b321b063b982b661b598b365b353b1b031) = box27702_7_gram80_run32 :=
  run_from_eq row27702Orientation.signs 32 12 0xb263326121303261213032106132326121303210816361323261213032106132326121303210326121303210326121303210326121303210326121b0b2633261321086b365b361b321b063b982b661b598b365b353b1b031 box27702_7_gram80_run0_eq (box27702_7_gram80_run32_eq)

private def box27702_7_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram80_run32 0 0 1 11 (95364876094460) false).map Grid.toRows)
private def box27702_7_gram80_left : Option (Grid 12) := box27702_7_gram80_leftRows.map Grid.ofRows
private theorem box27702_7_gram80_left_eq : splitChild? row27702Orientation.signs box27702_7_gram80_run32 0 0 1 11 (95364876094460) false = box27702_7_gram80_left := by decide +kernel

private def box27702_7_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram80_run32 0 0 1 11 (95364876094460) true).map Grid.toRows)
private def box27702_7_gram80_right : Option (Grid 12) := box27702_7_gram80_rightRows.map Grid.ofRows
private theorem box27702_7_gram80_right_eq : splitChild? row27702Orientation.signs box27702_7_gram80_run32 0 0 1 11 (95364876094460) true = box27702_7_gram80_right := by decide +kernel

private def box27702_7_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram80_left.bind (run row27702Orientation.signs 32 0x9132924132412130321042a7a472a281826132614231a49021303210a9b8a1b5a0b5ba8591b3856381639053a082613280b1ba81a2818261326140312130321091b6a1b5ba8595b365b361b380b385638163613285b153b143b1a2b132b150b1ba81b03121303210))).map Grid.toRows)
private def box27702_7_gram81_run0 : Option (Grid 12) := box27702_7_gram81_run0Rows.map Grid.ofRows
private theorem box27702_7_gram81_run0_eq : (box27702_7_gram80_left.bind (run row27702Orientation.signs 32 0x9132924132412130321042a7a472a281826132614231a49021303210a9b8a1b5a0b5ba8591b3856381639053a082613280b1ba81a2818261326140312130321091b6a1b5ba8595b365b361b380b385638163613285b153b143b1a2b132b150b1ba81b03121303210)) = box27702_7_gram81_run0 := by decide +kernel

private def box27702_7_gram81_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram81_run0.bind (run row27702Orientation.signs 20 0x9132924132412130321042a7a472a281826132614231a49021303210a9b8a1b5a0b5ba8591b38563))).map Grid.toRows)
private def box27702_7_gram81_run32 : Option (Grid 12) := box27702_7_gram81_run32Rows.map Grid.ofRows
private theorem box27702_7_gram81_run32_eq : (box27702_7_gram81_run0.bind (run row27702Orientation.signs 20 0x9132924132412130321042a7a472a281826132614231a49021303210a9b8a1b5a0b5ba8591b38563)) = box27702_7_gram81_run32 := by decide +kernel

private theorem box27702_7_gram81_run : box27702_7_gram80_left.bind (run row27702Orientation.signs 52 0x9132924132412130321042a7a472a281826132614231a49021303210a9b8a1b5a0b5ba8591b3856381639053a082613280b1ba81a2818261326140312130321091b6a1b5ba8595b365b361b380b385638163613285b153b143b1a2b132b150b1ba81b03121303210) = box27702_7_gram81_run32 :=
  run_from_eq row27702Orientation.signs 32 20 0x9132924132412130321042a7a472a281826132614231a49021303210a9b8a1b5a0b5ba8591b3856381639053a082613280b1ba81a2818261326140312130321091b6a1b5ba8595b365b361b380b385638163613285b153b143b1a2b132b150b1ba81b03121303210 box27702_7_gram81_run0_eq (box27702_7_gram81_run32_eq)

def box27702_7_gram81 : Tree 12 := .close 52 0x9132924132412130321042a7a472a281826132614231a49021303210a9b8a1b5a0b5ba8591b3856381639053a082613280b1ba81a2818261326140312130321091b6a1b5ba8595b365b361b380b385638163613285b153b143b1a2b132b150b1ba81b03121303210
private theorem box27702_7_gram81_checked : box27702_7_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram80_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram81_run (by decide +kernel)

private def box27702_7_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram80_right.bind (run row27702Orientation.signs 29 0x21303210a9b8a1b5ba81326121303210a1b5b2638163ba8132612130321061b8a1b5a0b58163ba81326161b8a1b521b09140a2b150b1ba81b031))).map Grid.toRows)
private def box27702_7_gram82_run0 : Option (Grid 12) := box27702_7_gram82_run0Rows.map Grid.ofRows
private theorem box27702_7_gram82_run0_eq : (box27702_7_gram80_right.bind (run row27702Orientation.signs 29 0x21303210a9b8a1b5ba81326121303210a1b5b2638163ba8132612130321061b8a1b5a0b58163ba81326161b8a1b521b09140a2b150b1ba81b031)) = box27702_7_gram82_run0 := by decide +kernel

private theorem box27702_7_gram82_run : box27702_7_gram80_right.bind (run row27702Orientation.signs 29 0x21303210a9b8a1b5ba81326121303210a1b5b2638163ba8132612130321061b8a1b5a0b58163ba81326161b8a1b521b09140a2b150b1ba81b031) = box27702_7_gram82_run0 :=
  box27702_7_gram82_run0_eq

private def box27702_7_gram82_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram82_run0 0 0 3 11 (-76983370688242) false).map Grid.toRows)
private def box27702_7_gram82_left : Option (Grid 12) := box27702_7_gram82_leftRows.map Grid.ofRows
private theorem box27702_7_gram82_left_eq : splitChild? row27702Orientation.signs box27702_7_gram82_run0 0 0 3 11 (-76983370688242) false = box27702_7_gram82_left := by decide +kernel

private def box27702_7_gram82_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_7_gram82_run0 0 0 3 11 (-76983370688242) true).map Grid.toRows)
private def box27702_7_gram82_right : Option (Grid 12) := box27702_7_gram82_rightRows.map Grid.ofRows
private theorem box27702_7_gram82_right_eq : splitChild? row27702Orientation.signs box27702_7_gram82_run0 0 0 3 11 (-76983370688242) true = box27702_7_gram82_right := by decide +kernel

private def box27702_7_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram82_left.bind (run row27702Orientation.signs 32 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8585639263a472ba81a28182613261403142b021b0a49063b9a9b842a7a1b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b143b150b1ba81a2818261b0313210))).map Grid.toRows)
private def box27702_7_gram83_run0 : Option (Grid 12) := box27702_7_gram83_run0Rows.map Grid.ofRows
private theorem box27702_7_gram83_run0_eq : (box27702_7_gram82_left.bind (run row27702Orientation.signs 32 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8585639263a472ba81a28182613261403142b021b0a49063b9a9b842a7a1b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b143b150b1ba81a2818261b0313210)) = box27702_7_gram83_run0 := by decide +kernel

private def box27702_7_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram83_run0.bind (run row27702Orientation.signs 15 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8585639263a472ba81))).map Grid.toRows)
private def box27702_7_gram83_run32 : Option (Grid 12) := box27702_7_gram83_run32Rows.map Grid.ofRows
private theorem box27702_7_gram83_run32_eq : (box27702_7_gram83_run0.bind (run row27702Orientation.signs 15 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8585639263a472ba81)) = box27702_7_gram83_run32 := by decide +kernel

private theorem box27702_7_gram83_run : box27702_7_gram82_left.bind (run row27702Orientation.signs 47 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8585639263a472ba81a28182613261403142b021b0a49063b9a9b842a7a1b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b143b150b1ba81a2818261b0313210) = box27702_7_gram83_run32 :=
  run_from_eq row27702Orientation.signs 32 15 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8585639263a472ba81a28182613261403142b021b0a49063b9a9b842a7a1b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b143b150b1ba81a2818261b0313210 box27702_7_gram83_run0_eq (box27702_7_gram83_run32_eq)

def box27702_7_gram83 : Tree 12 := .close 47 0xa9729742a2b19241ba2121b0b240a9b842a7a1b5ba8585639263a472ba81a28182613261403142b021b0a49063b9a9b842a7a1b5a095ba8598b386b395b385b365b391b381b361b38563b263905353b143b150b1ba81a2818261b0313210
private theorem box27702_7_gram83_checked : box27702_7_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram82_left = true :=
  Tree.checkToFrom_close_eq box27702_7_gram83_run (by decide +kernel)

private def box27702_7_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram82_right.bind (run row27702Orientation.signs 23 0x218682a58563526352b182a1a281826121305210321063b961b8a1b5ba8586b385b365b381b361b3856353b132b1))).map Grid.toRows)
private def box27702_7_gram84_run0 : Option (Grid 12) := box27702_7_gram84_run0Rows.map Grid.ofRows
private theorem box27702_7_gram84_run0_eq : (box27702_7_gram82_right.bind (run row27702Orientation.signs 23 0x218682a58563526352b182a1a281826121305210321063b961b8a1b5ba8586b385b365b381b361b3856353b132b1)) = box27702_7_gram84_run0 := by decide +kernel

private theorem box27702_7_gram84_run : box27702_7_gram82_right.bind (run row27702Orientation.signs 23 0x218682a58563526352b182a1a281826121305210321063b961b8a1b5ba8586b385b365b381b361b3856353b132b1) = box27702_7_gram84_run0 :=
  box27702_7_gram84_run0_eq

def box27702_7_gram84 : Tree 12 := .close 23 0x218682a58563526352b182a1a281826121305210321063b961b8a1b5ba8586b385b365b381b361b3856353b132b1
private theorem box27702_7_gram84_checked : box27702_7_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram82_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram84_run (by decide +kernel)

def box27702_7_gram82 : Tree 12 := .split 29 0x21303210a9b8a1b5ba81326121303210a1b5b2638163ba8132612130321061b8a1b5a0b58163ba81326161b8a1b521b09140a2b150b1ba81b031 3 11 (-76983370688242) box27702_7_gram83 box27702_7_gram84
private theorem box27702_7_gram82_checked : box27702_7_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram80_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram82_run box27702_7_gram82_left_eq box27702_7_gram82_right_eq box27702_7_gram83_checked box27702_7_gram84_checked

def box27702_7_gram80 : Tree 12 := .split 44 0xb263326121303261213032106132326121303210816361323261213032106132326121303210326121303210326121303210326121303210326121b0b2633261321086b365b361b321b063b982b661b598b365b353b1b031 1 11 (95364876094460) box27702_7_gram81 box27702_7_gram82
private theorem box27702_7_gram80_checked : box27702_7_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram79_left = true :=
  Tree.checkToFrom_split_eq box27702_7_gram80_run box27702_7_gram80_left_eq box27702_7_gram80_right_eq box27702_7_gram81_checked box27702_7_gram82_checked

private def box27702_7_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram79_right.bind (run row27702Orientation.signs 32 0xa162a1526132a28182612130321086b952a8a1b5a295ba85a685926598b395b365b38563526381632163613253618261526132612130321086b963b961b8b39832b698b365b381b361b3b26353b1326121b0b210a9b863b861b8b39882b6a6b561b598b365b353b1b031))).map Grid.toRows)
private def box27702_7_gram85_run0 : Option (Grid 12) := box27702_7_gram85_run0Rows.map Grid.ofRows
private theorem box27702_7_gram85_run0_eq : (box27702_7_gram79_right.bind (run row27702Orientation.signs 32 0xa162a1526132a28182612130321086b952a8a1b5a295ba85a685926598b395b365b38563526381632163613253618261526132612130321086b963b961b8b39832b698b365b381b361b3b26353b1326121b0b210a9b863b861b8b39882b6a6b561b598b365b353b1b031)) = box27702_7_gram85_run0 := by decide +kernel

private def box27702_7_gram85_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_7_gram85_run0.bind (run row27702Orientation.signs 21 0xa162a1526132a28182612130321086b952a8a1b5a295ba85a685926598b395b365b38563526381632163))).map Grid.toRows)
private def box27702_7_gram85_run32 : Option (Grid 12) := box27702_7_gram85_run32Rows.map Grid.ofRows
private theorem box27702_7_gram85_run32_eq : (box27702_7_gram85_run0.bind (run row27702Orientation.signs 21 0xa162a1526132a28182612130321086b952a8a1b5a295ba85a685926598b395b365b38563526381632163)) = box27702_7_gram85_run32 := by decide +kernel

private theorem box27702_7_gram85_run : box27702_7_gram79_right.bind (run row27702Orientation.signs 53 0xa162a1526132a28182612130321086b952a8a1b5a295ba85a685926598b395b365b38563526381632163613253618261526132612130321086b963b961b8b39832b698b365b381b361b3b26353b1326121b0b210a9b863b861b8b39882b6a6b561b598b365b353b1b031) = box27702_7_gram85_run32 :=
  run_from_eq row27702Orientation.signs 32 21 0xa162a1526132a28182612130321086b952a8a1b5a295ba85a685926598b395b365b38563526381632163613253618261526132612130321086b963b961b8b39832b698b365b381b361b3b26353b1326121b0b210a9b863b861b8b39882b6a6b561b598b365b353b1b031 box27702_7_gram85_run0_eq (box27702_7_gram85_run32_eq)

def box27702_7_gram85 : Tree 12 := .close 53 0xa162a1526132a28182612130321086b952a8a1b5a295ba85a685926598b395b365b38563526381632163613253618261526132612130321086b963b961b8b39832b698b365b381b361b3b26353b1326121b0b210a9b863b861b8b39882b6a6b561b598b365b353b1b031
private theorem box27702_7_gram85_checked : box27702_7_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram79_right = true :=
  Tree.checkToFrom_close_eq box27702_7_gram85_run (by decide +kernel)

def box27702_7_gram79 : Tree 12 := .split 3 0xa1b5ba81b041 3 11 (-67769769076174) box27702_7_gram80 box27702_7_gram85
private theorem box27702_7_gram79_checked : box27702_7_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram75_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram79_run box27702_7_gram79_left_eq box27702_7_gram79_right_eq box27702_7_gram80_checked box27702_7_gram85_checked

def box27702_7_gram75 : Tree 12 := .split 15 0x63b9b38686b963b9b38698b386b963b9b38698b386b963b9b38698b363b9 1 11 (84762265434220) box27702_7_gram76 box27702_7_gram79
theorem box27702_7_gram75_checked : box27702_7_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_7_gram47_right = true :=
  Tree.checkToFrom_split_eq box27702_7_gram75_run box27702_7_gram75_left_eq box27702_7_gram75_right_eq box27702_7_gram76_checked box27702_7_gram79_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
