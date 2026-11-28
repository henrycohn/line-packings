module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part119.Row27702Box14.Bounds

/-! # Gram checks for row 27702 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27702_14_gram85_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram33_right.bind (run row27702Orientation.signs 10 0x86b963b9b38698b386b943b963b8b38698b3b093))).map Grid.toRows)
private def box27702_14_gram85_run0 : Option (Grid 12) := box27702_14_gram85_run0Rows.map Grid.ofRows
private theorem box27702_14_gram85_run0_eq : (box27702_14_gram33_right.bind (run row27702Orientation.signs 10 0x86b963b9b38698b386b943b963b8b38698b3b093)) = box27702_14_gram85_run0 := by decide +kernel

private theorem box27702_14_gram85_run : box27702_14_gram33_right.bind (run row27702Orientation.signs 10 0x86b963b9b38698b386b943b963b8b38698b3b093) = box27702_14_gram85_run0 :=
  box27702_14_gram85_run0_eq

private def box27702_14_gram85_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram85_run0 0 0 1 11 (67903773022049) false).map Grid.toRows)
private def box27702_14_gram85_left : Option (Grid 12) := box27702_14_gram85_leftRows.map Grid.ofRows
private theorem box27702_14_gram85_left_eq : splitChild? row27702Orientation.signs box27702_14_gram85_run0 0 0 1 11 (67903773022049) false = box27702_14_gram85_left := by decide +kernel

private def box27702_14_gram85_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram85_run0 0 0 1 11 (67903773022049) true).map Grid.toRows)
private def box27702_14_gram85_right : Option (Grid 12) := box27702_14_gram85_rightRows.map Grid.ofRows
private theorem box27702_14_gram85_right_eq : splitChild? row27702Orientation.signs box27702_14_gram85_run0 0 0 1 11 (67903773022049) true = box27702_14_gram85_right := by decide +kernel

private def box27702_14_gram86_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram85_left.bind (run row27702Orientation.signs 10 0xb094403121b063b9b386618464b3849343b1b031))).map Grid.toRows)
private def box27702_14_gram86_run0 : Option (Grid 12) := box27702_14_gram86_run0Rows.map Grid.ofRows
private theorem box27702_14_gram86_run0_eq : (box27702_14_gram85_left.bind (run row27702Orientation.signs 10 0xb094403121b063b9b386618464b3849343b1b031)) = box27702_14_gram86_run0 := by decide +kernel

private theorem box27702_14_gram86_run : box27702_14_gram85_left.bind (run row27702Orientation.signs 10 0xb094403121b063b9b386618464b3849343b1b031) = box27702_14_gram86_run0 :=
  box27702_14_gram86_run0_eq

private def box27702_14_gram86_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram86_run0 0 0 1 11 (48341067640379) false).map Grid.toRows)
private def box27702_14_gram86_left : Option (Grid 12) := box27702_14_gram86_leftRows.map Grid.ofRows
private theorem box27702_14_gram86_left_eq : splitChild? row27702Orientation.signs box27702_14_gram86_run0 0 0 1 11 (48341067640379) false = box27702_14_gram86_left := by decide +kernel

private def box27702_14_gram86_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram86_run0 0 0 1 11 (48341067640379) true).map Grid.toRows)
private def box27702_14_gram86_right : Option (Grid 12) := box27702_14_gram86_rightRows.map Grid.ofRows
private theorem box27702_14_gram86_right_eq : splitChild? row27702Orientation.signs box27702_14_gram86_run0 0 0 1 11 (48341067640379) true = box27702_14_gram86_right := by decide +kernel

private def box27702_14_gram87_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram86_left.bind (run row27702Orientation.signs 23 0x312032b1b2612130321032b6b296619464312130b210321063b992b6619461b3914343b132b1b341b03121b0b210))).map Grid.toRows)
private def box27702_14_gram87_run0 : Option (Grid 12) := box27702_14_gram87_run0Rows.map Grid.ofRows
private theorem box27702_14_gram87_run0_eq : (box27702_14_gram86_left.bind (run row27702Orientation.signs 23 0x312032b1b2612130321032b6b296619464312130b210321063b992b6619461b3914343b132b1b341b03121b0b210)) = box27702_14_gram87_run0 := by decide +kernel

private theorem box27702_14_gram87_run : box27702_14_gram86_left.bind (run row27702Orientation.signs 23 0x312032b1b2612130321032b6b296619464312130b210321063b992b6619461b3914343b132b1b341b03121b0b210) = box27702_14_gram87_run0 :=
  box27702_14_gram87_run0_eq

def box27702_14_gram87 : Tree 12 := .close 23 0x312032b1b2612130321032b6b296619464312130b210321063b992b6619461b3914343b132b1b341b03121b0b210
private theorem box27702_14_gram87_checked : box27702_14_gram87.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram86_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram87_run (by decide +kernel)

private def box27702_14_gram88_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram86_right.bind (run row27702Orientation.signs 32 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b12130321063b9b386b26386b132b12130321063b9b38661b3b263816386b132b12130321032b12130321063b961b8b296816332b12130321061b892b632b6b296b38686b12130321092b632b661b321b0b21061b565b365b1b031))).map Grid.toRows)
private def box27702_14_gram88_run0 : Option (Grid 12) := box27702_14_gram88_run0Rows.map Grid.ofRows
private theorem box27702_14_gram88_run0_eq : (box27702_14_gram86_right.bind (run row27702Orientation.signs 32 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b12130321063b9b386b26386b132b12130321063b9b38661b3b263816386b132b12130321032b12130321063b961b8b296816332b12130321061b892b632b6b296b38686b12130321092b632b661b321b0b21061b565b365b1b031)) = box27702_14_gram88_run0 := by decide +kernel

private def box27702_14_gram88_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram88_run0.bind (run row27702Orientation.signs 32 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b12130321063b9b386b26386b132b12130321063b9b38661b3b263))).map Grid.toRows)
private def box27702_14_gram88_run32 : Option (Grid 12) := box27702_14_gram88_run32Rows.map Grid.ofRows
private theorem box27702_14_gram88_run32_eq : (box27702_14_gram88_run0.bind (run row27702Orientation.signs 32 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b12130321063b9b386b26386b132b12130321063b9b38661b3b263)) = box27702_14_gram88_run32 := by decide +kernel

private def box27702_14_gram88_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram88_run32.bind (run row27702Orientation.signs 3 0xb1626132b231))).map Grid.toRows)
private def box27702_14_gram88_run64 : Option (Grid 12) := box27702_14_gram88_run64Rows.map Grid.ofRows
private theorem box27702_14_gram88_run64_eq : (box27702_14_gram88_run32.bind (run row27702Orientation.signs 3 0xb1626132b231)) = box27702_14_gram88_run64 := by decide +kernel

private theorem box27702_14_gram88_run : box27702_14_gram86_right.bind (run row27702Orientation.signs 67 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b12130321063b9b386b26386b132b12130321063b9b38661b3b263816386b132b12130321032b12130321063b961b8b296816332b12130321061b892b632b6b296b38686b12130321092b632b661b321b0b21061b565b365b1b031) = box27702_14_gram88_run64 :=
  run_from_eq row27702Orientation.signs 32 35 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b12130321063b9b386b26386b132b12130321063b9b38661b3b263816386b132b12130321032b12130321063b961b8b296816332b12130321061b892b632b6b296b38686b12130321092b632b661b321b0b21061b565b365b1b031 box27702_14_gram88_run0_eq (run_from_eq row27702Orientation.signs 32 3 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b12130321063b9b386b26386b132b12130321063b9b38661b3b263 box27702_14_gram88_run32_eq (box27702_14_gram88_run64_eq))

def box27702_14_gram88 : Tree 12 := .close 67 0xb1626132b2312130321063b932b1b261b32121303210613232b1b26121303210613232b121303210b26332b12130321063b9b386b26386b132b12130321063b9b38661b3b263816386b132b12130321032b12130321063b961b8b296816332b12130321061b892b632b6b296b38686b12130321092b632b661b321b0b21061b565b365b1b031
private theorem box27702_14_gram88_checked : box27702_14_gram88.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram86_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram88_run (by decide +kernel)

def box27702_14_gram86 : Tree 12 := .split 10 0xb094403121b063b9b386618464b3849343b1b031 1 11 (48341067640379) box27702_14_gram87 box27702_14_gram88
private theorem box27702_14_gram86_checked : box27702_14_gram86.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram85_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram86_run box27702_14_gram86_left_eq box27702_14_gram86_right_eq box27702_14_gram87_checked box27702_14_gram88_checked

private theorem box27702_14_gram89_run : box27702_14_gram85_right.bind (run row27702Orientation.signs 0 0x0) = box27702_14_gram85_right :=
  run_from_zero row27702Orientation.signs 0 box27702_14_gram85_right

private def box27702_14_gram89_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram85_right 0 0 1 11 (87466478403719) false).map Grid.toRows)
private def box27702_14_gram89_left : Option (Grid 12) := box27702_14_gram89_leftRows.map Grid.ofRows
private theorem box27702_14_gram89_left_eq : splitChild? row27702Orientation.signs box27702_14_gram85_right 0 0 1 11 (87466478403719) false = box27702_14_gram89_left := by decide +kernel

private def box27702_14_gram89_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram85_right 0 0 1 11 (87466478403719) true).map Grid.toRows)
private def box27702_14_gram89_right : Option (Grid 12) := box27702_14_gram89_rightRows.map Grid.ofRows
private theorem box27702_14_gram89_right_eq : splitChild? row27702Orientation.signs box27702_14_gram85_right 0 0 1 11 (87466478403719) true = box27702_14_gram89_right := by decide +kernel

private def box27702_14_gram90_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram89_left.bind (run row27702Orientation.signs 3 0x4031849343b1))).map Grid.toRows)
private def box27702_14_gram90_run0 : Option (Grid 12) := box27702_14_gram90_run0Rows.map Grid.ofRows
private theorem box27702_14_gram90_run0_eq : (box27702_14_gram89_left.bind (run row27702Orientation.signs 3 0x4031849343b1)) = box27702_14_gram90_run0 := by decide +kernel

private theorem box27702_14_gram90_run : box27702_14_gram89_left.bind (run row27702Orientation.signs 3 0x4031849343b1) = box27702_14_gram90_run0 :=
  box27702_14_gram90_run0_eq

private def box27702_14_gram90_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram90_run0 0 0 3 11 (-73165358606687) false).map Grid.toRows)
private def box27702_14_gram90_left : Option (Grid 12) := box27702_14_gram90_leftRows.map Grid.ofRows
private theorem box27702_14_gram90_left_eq : splitChild? row27702Orientation.signs box27702_14_gram90_run0 0 0 3 11 (-73165358606687) false = box27702_14_gram90_left := by decide +kernel

private def box27702_14_gram90_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram90_run0 0 0 3 11 (-73165358606687) true).map Grid.toRows)
private def box27702_14_gram90_right : Option (Grid 12) := box27702_14_gram90_rightRows.map Grid.ofRows
private theorem box27702_14_gram90_right_eq : splitChild? row27702Orientation.signs box27702_14_gram90_run0 0 0 3 11 (-73165358606687) true = box27702_14_gram90_right := by decide +kernel

private def box27702_14_gram91_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram90_left.bind (run row27702Orientation.signs 32 0x8163613232612130321032612130321061323261213032106132326121303210613232612130321061323261213032103261213061323261321061b821b08563b26382639163816352613261321086b361b321b063b961b598b365b3ba5353b1b031))).map Grid.toRows)
private def box27702_14_gram91_run0 : Option (Grid 12) := box27702_14_gram91_run0Rows.map Grid.ofRows
private theorem box27702_14_gram91_run0_eq : (box27702_14_gram90_left.bind (run row27702Orientation.signs 32 0x8163613232612130321032612130321061323261213032106132326121303210613232612130321061323261213032103261213061323261321061b821b08563b26382639163816352613261321086b361b321b063b961b598b365b3ba5353b1b031)) = box27702_14_gram91_run0 := by decide +kernel

private def box27702_14_gram91_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram91_run0.bind (run row27702Orientation.signs 17 0x81636132326121303210326121303210613232612130321061323261213032106132))).map Grid.toRows)
private def box27702_14_gram91_run32 : Option (Grid 12) := box27702_14_gram91_run32Rows.map Grid.ofRows
private theorem box27702_14_gram91_run32_eq : (box27702_14_gram91_run0.bind (run row27702Orientation.signs 17 0x81636132326121303210326121303210613232612130321061323261213032106132)) = box27702_14_gram91_run32 := by decide +kernel

private theorem box27702_14_gram91_run : box27702_14_gram90_left.bind (run row27702Orientation.signs 49 0x8163613232612130321032612130321061323261213032106132326121303210613232612130321061323261213032103261213061323261321061b821b08563b26382639163816352613261321086b361b321b063b961b598b365b3ba5353b1b031) = box27702_14_gram91_run32 :=
  run_from_eq row27702Orientation.signs 32 17 0x8163613232612130321032612130321061323261213032106132326121303210613232612130321061323261213032103261213061323261321061b821b08563b26382639163816352613261321086b361b321b063b961b598b365b3ba5353b1b031 box27702_14_gram91_run0_eq (box27702_14_gram91_run32_eq)

private def box27702_14_gram91_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram91_run32 0 0 1 11 (77685125712884) false).map Grid.toRows)
private def box27702_14_gram91_left : Option (Grid 12) := box27702_14_gram91_leftRows.map Grid.ofRows
private theorem box27702_14_gram91_left_eq : splitChild? row27702Orientation.signs box27702_14_gram91_run32 0 0 1 11 (77685125712884) false = box27702_14_gram91_left := by decide +kernel

private def box27702_14_gram91_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram91_run32 0 0 1 11 (77685125712884) true).map Grid.toRows)
private def box27702_14_gram91_right : Option (Grid 12) := box27702_14_gram91_rightRows.map Grid.ofRows
private theorem box27702_14_gram91_right_eq : splitChild? row27702Orientation.signs box27702_14_gram91_run32 0 0 1 11 (77685125712884) true = box27702_14_gram91_right := by decide +kernel

private def box27702_14_gram92_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram91_left.bind (run row27702Orientation.signs 32 0xa295a27495b3a972a472974253b152b1b2614231b3214321a49021303210a9b842a792b6a0b5a295ba8595b39283a0826132803285b1a2b182b152b142b132b180b1ba815361b26182619031403150212130b21052103210a9b8a4b8a1b5ba8565b391b361b38163613285b184b153b143b152b132b150b1b261b03121303210))).map Grid.toRows)
private def box27702_14_gram92_run0 : Option (Grid 12) := box27702_14_gram92_run0Rows.map Grid.ofRows
private theorem box27702_14_gram92_run0_eq : (box27702_14_gram91_left.bind (run row27702Orientation.signs 32 0xa295a27495b3a972a472974253b152b1b2614231b3214321a49021303210a9b842a792b6a0b5a295ba8595b39283a0826132803285b1a2b182b152b142b132b180b1ba815361b26182619031403150212130b21052103210a9b8a4b8a1b5ba8565b391b361b38163613285b184b153b143b152b132b150b1b261b03121303210)) = box27702_14_gram92_run0 := by decide +kernel

private def box27702_14_gram92_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram92_run0.bind (run row27702Orientation.signs 32 0xa295a27495b3a972a472974253b152b1b2614231b3214321a49021303210a9b842a792b6a0b5a295ba8595b39283a0826132803285b1a2b182b152b142b132b1))).map Grid.toRows)
private def box27702_14_gram92_run32 : Option (Grid 12) := box27702_14_gram92_run32Rows.map Grid.ofRows
private theorem box27702_14_gram92_run32_eq : (box27702_14_gram92_run0.bind (run row27702Orientation.signs 32 0xa295a27495b3a972a472974253b152b1b2614231b3214321a49021303210a9b842a792b6a0b5a295ba8595b39283a0826132803285b1a2b182b152b142b132b1)) = box27702_14_gram92_run32 := by decide +kernel

private theorem box27702_14_gram92_run : box27702_14_gram91_left.bind (run row27702Orientation.signs 64 0xa295a27495b3a972a472974253b152b1b2614231b3214321a49021303210a9b842a792b6a0b5a295ba8595b39283a0826132803285b1a2b182b152b142b132b180b1ba815361b26182619031403150212130b21052103210a9b8a4b8a1b5ba8565b391b361b38163613285b184b153b143b152b132b150b1b261b03121303210) = box27702_14_gram92_run32 :=
  run_from_eq row27702Orientation.signs 32 32 0xa295a27495b3a972a472974253b152b1b2614231b3214321a49021303210a9b842a792b6a0b5a295ba8595b39283a0826132803285b1a2b182b152b142b132b180b1ba815361b26182619031403150212130b21052103210a9b8a4b8a1b5ba8565b391b361b38163613285b184b153b143b152b132b150b1b261b03121303210 box27702_14_gram92_run0_eq (box27702_14_gram92_run32_eq)

def box27702_14_gram92 : Tree 12 := .close 64 0xa295a27495b3a972a472974253b152b1b2614231b3214321a49021303210a9b842a792b6a0b5a295ba8595b39283a0826132803285b1a2b182b152b142b132b180b1ba815361b26182619031403150212130b21052103210a9b8a4b8a1b5ba8565b391b361b38163613285b184b153b143b152b132b150b1b261b03121303210
private theorem box27702_14_gram92_checked : box27702_14_gram92.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram91_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram92_run (by decide +kernel)

private def box27702_14_gram93_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram91_right.bind (run row27702Orientation.signs 32 0xb26321303210a9b8a1b5a0b5a095ba85ba813261613285b121303210a9b8a1b5ba858163613285b1ba813261903121303210a1b5ba8595b391b38163613285b153b150b13261b03121303210))).map Grid.toRows)
private def box27702_14_gram93_run0 : Option (Grid 12) := box27702_14_gram93_run0Rows.map Grid.ofRows
private theorem box27702_14_gram93_run0_eq : (box27702_14_gram91_right.bind (run row27702Orientation.signs 32 0xb26321303210a9b8a1b5a0b5a095ba85ba813261613285b121303210a9b8a1b5ba858163613285b1ba813261903121303210a1b5ba8595b391b38163613285b153b150b13261b03121303210)) = box27702_14_gram93_run0 := by decide +kernel

private def box27702_14_gram93_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram93_run0.bind (run row27702Orientation.signs 6 0xb26321303210a9b8a1b5a0b5))).map Grid.toRows)
private def box27702_14_gram93_run32 : Option (Grid 12) := box27702_14_gram93_run32Rows.map Grid.ofRows
private theorem box27702_14_gram93_run32_eq : (box27702_14_gram93_run0.bind (run row27702Orientation.signs 6 0xb26321303210a9b8a1b5a0b5)) = box27702_14_gram93_run32 := by decide +kernel

private theorem box27702_14_gram93_run : box27702_14_gram91_right.bind (run row27702Orientation.signs 38 0xb26321303210a9b8a1b5a0b5a095ba85ba813261613285b121303210a9b8a1b5ba858163613285b1ba813261903121303210a1b5ba8595b391b38163613285b153b150b13261b03121303210) = box27702_14_gram93_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0xb26321303210a9b8a1b5a0b5a095ba85ba813261613285b121303210a9b8a1b5ba858163613285b1ba813261903121303210a1b5ba8595b391b38163613285b153b150b13261b03121303210 box27702_14_gram93_run0_eq (box27702_14_gram93_run32_eq)

private def box27702_14_gram93_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram93_run32 0 0 3 11 (-82020867521375) false).map Grid.toRows)
private def box27702_14_gram93_left : Option (Grid 12) := box27702_14_gram93_leftRows.map Grid.ofRows
private theorem box27702_14_gram93_left_eq : splitChild? row27702Orientation.signs box27702_14_gram93_run32 0 0 3 11 (-82020867521375) false = box27702_14_gram93_left := by decide +kernel

private def box27702_14_gram93_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram93_run32 0 0 3 11 (-82020867521375) true).map Grid.toRows)
private def box27702_14_gram93_right : Option (Grid 12) := box27702_14_gram93_rightRows.map Grid.ofRows
private theorem box27702_14_gram93_right_eq : splitChild? row27702Orientation.signs box27702_14_gram93_run32 0 0 3 11 (-82020867521375) true = box27702_14_gram93_right := by decide +kernel

private def box27702_14_gram94_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram93_left.bind (run row27702Orientation.signs 32 0xa972974292414231213042a7a29592635263a4724391926132614231a49063b9a9b842a7a295a095ba8598b395b385b365b391b361b39283905353b152b150b18261b031a490))).map Grid.toRows)
private def box27702_14_gram94_run0 : Option (Grid 12) := box27702_14_gram94_run0Rows.map Grid.ofRows
private theorem box27702_14_gram94_run0_eq : (box27702_14_gram93_left.bind (run row27702Orientation.signs 32 0xa972974292414231213042a7a29592635263a4724391926132614231a49063b9a9b842a7a295a095ba8598b395b385b365b391b361b39283905353b152b150b18261b031a490)) = box27702_14_gram94_run0 := by decide +kernel

private def box27702_14_gram94_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram94_run0.bind (run row27702Orientation.signs 3 0xa97297429241))).map Grid.toRows)
private def box27702_14_gram94_run32 : Option (Grid 12) := box27702_14_gram94_run32Rows.map Grid.ofRows
private theorem box27702_14_gram94_run32_eq : (box27702_14_gram94_run0.bind (run row27702Orientation.signs 3 0xa97297429241)) = box27702_14_gram94_run32 := by decide +kernel

private theorem box27702_14_gram94_run : box27702_14_gram93_left.bind (run row27702Orientation.signs 35 0xa972974292414231213042a7a29592635263a4724391926132614231a49063b9a9b842a7a295a095ba8598b395b385b365b391b361b39283905353b152b150b18261b031a490) = box27702_14_gram94_run32 :=
  run_from_eq row27702Orientation.signs 32 3 0xa972974292414231213042a7a29592635263a4724391926132614231a49063b9a9b842a7a295a095ba8598b395b385b365b391b361b39283905353b152b150b18261b031a490 box27702_14_gram94_run0_eq (box27702_14_gram94_run32_eq)

def box27702_14_gram94 : Tree 12 := .close 35 0xa972974292414231213042a7a29592635263a4724391926132614231a49063b9a9b842a7a295a095ba8598b395b385b365b391b361b39283905353b152b150b18261b031a490
private theorem box27702_14_gram94_checked : box27702_14_gram94.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram93_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram94_run (by decide +kernel)

private def box27702_14_gram95_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram93_right.bind (run row27702Orientation.signs 32 0x82a5a295a27485635263a472a281536182614231a49021305210321086b963b9a9b842a792b6a1b5a0b5a295a095ba85926598b395b385b365b352b381b361b3b2639053613253b143b152b132b150b1ba81b231b031a49021303210))).map Grid.toRows)
private def box27702_14_gram95_run0 : Option (Grid 12) := box27702_14_gram95_run0Rows.map Grid.ofRows
private theorem box27702_14_gram95_run0_eq : (box27702_14_gram93_right.bind (run row27702Orientation.signs 32 0x82a5a295a27485635263a472a281536182614231a49021305210321086b963b9a9b842a792b6a1b5a0b5a295a095ba85926598b395b385b365b352b381b361b3b2639053613253b143b152b132b150b1ba81b231b031a49021303210)) = box27702_14_gram95_run0 := by decide +kernel

private def box27702_14_gram95_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram95_run0.bind (run row27702Orientation.signs 14 0x82a5a295a27485635263a472a281536182614231a490213052103210))).map Grid.toRows)
private def box27702_14_gram95_run32 : Option (Grid 12) := box27702_14_gram95_run32Rows.map Grid.ofRows
private theorem box27702_14_gram95_run32_eq : (box27702_14_gram95_run0.bind (run row27702Orientation.signs 14 0x82a5a295a27485635263a472a281536182614231a490213052103210)) = box27702_14_gram95_run32 := by decide +kernel

private theorem box27702_14_gram95_run : box27702_14_gram93_right.bind (run row27702Orientation.signs 46 0x82a5a295a27485635263a472a281536182614231a49021305210321086b963b9a9b842a792b6a1b5a0b5a295a095ba85926598b395b385b365b352b381b361b3b2639053613253b143b152b132b150b1ba81b231b031a49021303210) = box27702_14_gram95_run32 :=
  run_from_eq row27702Orientation.signs 32 14 0x82a5a295a27485635263a472a281536182614231a49021305210321086b963b9a9b842a792b6a1b5a0b5a295a095ba85926598b395b385b365b352b381b361b3b2639053613253b143b152b132b150b1ba81b231b031a49021303210 box27702_14_gram95_run0_eq (box27702_14_gram95_run32_eq)

def box27702_14_gram95 : Tree 12 := .close 46 0x82a5a295a27485635263a472a281536182614231a49021305210321086b963b9a9b842a792b6a1b5a0b5a295a095ba85926598b395b385b365b352b381b361b3b2639053613253b143b152b132b150b1ba81b231b031a49021303210
private theorem box27702_14_gram95_checked : box27702_14_gram95.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram93_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram95_run (by decide +kernel)

def box27702_14_gram93 : Tree 12 := .split 38 0xb26321303210a9b8a1b5a0b5a095ba85ba813261613285b121303210a9b8a1b5ba858163613285b1ba813261903121303210a1b5ba8595b391b38163613285b153b150b13261b03121303210 3 11 (-82020867521375) box27702_14_gram94 box27702_14_gram95
private theorem box27702_14_gram93_checked : box27702_14_gram93.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram91_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram93_run box27702_14_gram93_left_eq box27702_14_gram93_right_eq box27702_14_gram94_checked box27702_14_gram95_checked

def box27702_14_gram91 : Tree 12 := .split 49 0x8163613232612130321032612130321061323261213032106132326121303210613232612130321061323261213032103261213061323261321061b821b08563b26382639163816352613261321086b361b321b063b961b598b365b3ba5353b1b031 1 11 (77685125712884) box27702_14_gram92 box27702_14_gram93
private theorem box27702_14_gram91_checked : box27702_14_gram91.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram90_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram91_run box27702_14_gram91_left_eq box27702_14_gram91_right_eq box27702_14_gram92_checked box27702_14_gram93_checked

private def box27702_14_gram96_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram90_right.bind (run row27702Orientation.signs 2 0xb69363b8))).map Grid.toRows)
private def box27702_14_gram96_run0 : Option (Grid 12) := box27702_14_gram96_run0Rows.map Grid.ofRows
private theorem box27702_14_gram96_run0_eq : (box27702_14_gram90_right.bind (run row27702Orientation.signs 2 0xb69363b8)) = box27702_14_gram96_run0 := by decide +kernel

private theorem box27702_14_gram96_run : box27702_14_gram90_right.bind (run row27702Orientation.signs 2 0xb69363b8) = box27702_14_gram96_run0 :=
  box27702_14_gram96_run0_eq

def box27702_14_gram96 : Tree 12 := .close 2 0xb69363b8
private theorem box27702_14_gram96_checked : box27702_14_gram96.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram90_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram96_run (by decide +kernel)

def box27702_14_gram90 : Tree 12 := .split 3 0x4031849343b1 3 11 (-73165358606687) box27702_14_gram91 box27702_14_gram96
private theorem box27702_14_gram90_checked : box27702_14_gram90.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram89_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram90_run box27702_14_gram90_left_eq box27702_14_gram90_right_eq box27702_14_gram91_checked box27702_14_gram96_checked

private def box27702_14_gram97_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram89_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041))).map Grid.toRows)
private def box27702_14_gram97_run0 : Option (Grid 12) := box27702_14_gram97_run0Rows.map Grid.ofRows
private theorem box27702_14_gram97_run0_eq : (box27702_14_gram89_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041)) = box27702_14_gram97_run0 := by decide +kernel

private theorem box27702_14_gram97_run : box27702_14_gram89_right.bind (run row27702Orientation.signs 3 0xa1b5ba81b041) = box27702_14_gram97_run0 :=
  box27702_14_gram97_run0_eq

private def box27702_14_gram97_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram97_run0 0 0 3 11 (-73165358606687) false).map Grid.toRows)
private def box27702_14_gram97_left : Option (Grid 12) := box27702_14_gram97_leftRows.map Grid.ofRows
private theorem box27702_14_gram97_left_eq : splitChild? row27702Orientation.signs box27702_14_gram97_run0 0 0 3 11 (-73165358606687) false = box27702_14_gram97_left := by decide +kernel

private def box27702_14_gram97_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram97_run0 0 0 3 11 (-73165358606687) true).map Grid.toRows)
private def box27702_14_gram97_right : Option (Grid 12) := box27702_14_gram97_rightRows.map Grid.ofRows
private theorem box27702_14_gram97_right_eq : splitChild? row27702Orientation.signs box27702_14_gram97_run0 0 0 3 11 (-73165358606687) true = box27702_14_gram97_right := by decide +kernel

private def box27702_14_gram98_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram97_left.bind (run row27702Orientation.signs 2 0x823063b9))).map Grid.toRows)
private def box27702_14_gram98_run0 : Option (Grid 12) := box27702_14_gram98_run0Rows.map Grid.ofRows
private theorem box27702_14_gram98_run0_eq : (box27702_14_gram97_left.bind (run row27702Orientation.signs 2 0x823063b9)) = box27702_14_gram98_run0 := by decide +kernel

private theorem box27702_14_gram98_run : box27702_14_gram97_left.bind (run row27702Orientation.signs 2 0x823063b9) = box27702_14_gram98_run0 :=
  box27702_14_gram98_run0_eq

private def box27702_14_gram98_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram98_run0 0 0 1 11 (97247831094554) false).map Grid.toRows)
private def box27702_14_gram98_left : Option (Grid 12) := box27702_14_gram98_leftRows.map Grid.ofRows
private theorem box27702_14_gram98_left_eq : splitChild? row27702Orientation.signs box27702_14_gram98_run0 0 0 1 11 (97247831094554) false = box27702_14_gram98_left := by decide +kernel

private def box27702_14_gram98_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram98_run0 0 0 1 11 (97247831094554) true).map Grid.toRows)
private def box27702_14_gram98_right : Option (Grid 12) := box27702_14_gram98_rightRows.map Grid.ofRows
private theorem box27702_14_gram98_right_eq : splitChild? row27702Orientation.signs box27702_14_gram98_run0 0 0 1 11 (97247831094554) true = box27702_14_gram98_right := by decide +kernel

private def box27702_14_gram99_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram98_left.bind (run row27702Orientation.signs 24 0xb26121b0a9b8a0b5a2b1ba81b26121b061b88163b261526161b3403121b0914061b595b365b354b384b153b143b1b031))).map Grid.toRows)
private def box27702_14_gram99_run0 : Option (Grid 12) := box27702_14_gram99_run0Rows.map Grid.ofRows
private theorem box27702_14_gram99_run0_eq : (box27702_14_gram98_left.bind (run row27702Orientation.signs 24 0xb26121b0a9b8a0b5a2b1ba81b26121b061b88163b261526161b3403121b0914061b595b365b354b384b153b143b1b031)) = box27702_14_gram99_run0 := by decide +kernel

private theorem box27702_14_gram99_run : box27702_14_gram98_left.bind (run row27702Orientation.signs 24 0xb26121b0a9b8a0b5a2b1ba81b26121b061b88163b261526161b3403121b0914061b595b365b354b384b153b143b1b031) = box27702_14_gram99_run0 :=
  box27702_14_gram99_run0_eq

private def box27702_14_gram99_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram99_run0 0 0 3 11 (-82020867521375) false).map Grid.toRows)
private def box27702_14_gram99_left : Option (Grid 12) := box27702_14_gram99_leftRows.map Grid.ofRows
private theorem box27702_14_gram99_left_eq : splitChild? row27702Orientation.signs box27702_14_gram99_run0 0 0 3 11 (-82020867521375) false = box27702_14_gram99_left := by decide +kernel

private def box27702_14_gram99_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram99_run0 0 0 3 11 (-82020867521375) true).map Grid.toRows)
private def box27702_14_gram99_right : Option (Grid 12) := box27702_14_gram99_rightRows.map Grid.ofRows
private theorem box27702_14_gram99_right_eq : splitChild? row27702Orientation.signs box27702_14_gram99_run0 0 0 3 11 (-82020867521375) true = box27702_14_gram99_right := by decide +kernel

private def box27702_14_gram100_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram99_left.bind (run row27702Orientation.signs 32 0x8261326121b0a490a9b8a1b5a095ba858563b2633210a9b886b365b361b3ba81326142319031403142b021b063b9a1b5ba8598b395b385b391b381b361b3856353b143b150b1b031))).map Grid.toRows)
private def box27702_14_gram100_run0 : Option (Grid 12) := box27702_14_gram100_run0Rows.map Grid.ofRows
private theorem box27702_14_gram100_run0_eq : (box27702_14_gram99_left.bind (run row27702Orientation.signs 32 0x8261326121b0a490a9b8a1b5a095ba858563b2633210a9b886b365b361b3ba81326142319031403142b021b063b9a1b5ba8598b395b385b391b381b361b3856353b143b150b1b031)) = box27702_14_gram100_run0 := by decide +kernel

private def box27702_14_gram100_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram100_run0.bind (run row27702Orientation.signs 4 0x8261326121b0a490))).map Grid.toRows)
private def box27702_14_gram100_run32 : Option (Grid 12) := box27702_14_gram100_run32Rows.map Grid.ofRows
private theorem box27702_14_gram100_run32_eq : (box27702_14_gram100_run0.bind (run row27702Orientation.signs 4 0x8261326121b0a490)) = box27702_14_gram100_run32 := by decide +kernel

private theorem box27702_14_gram100_run : box27702_14_gram99_left.bind (run row27702Orientation.signs 36 0x8261326121b0a490a9b8a1b5a095ba858563b2633210a9b886b365b361b3ba81326142319031403142b021b063b9a1b5ba8598b395b385b391b381b361b3856353b143b150b1b031) = box27702_14_gram100_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0x8261326121b0a490a9b8a1b5a095ba858563b2633210a9b886b365b361b3ba81326142319031403142b021b063b9a1b5ba8598b395b385b391b381b361b3856353b143b150b1b031 box27702_14_gram100_run0_eq (box27702_14_gram100_run32_eq)

private def box27702_14_gram100_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram100_run32 0 0 1 11 (92357154749136) false).map Grid.toRows)
private def box27702_14_gram100_left : Option (Grid 12) := box27702_14_gram100_leftRows.map Grid.ofRows
private theorem box27702_14_gram100_left_eq : splitChild? row27702Orientation.signs box27702_14_gram100_run32 0 0 1 11 (92357154749136) false = box27702_14_gram100_left := by decide +kernel

private def box27702_14_gram100_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram100_run32 0 0 1 11 (92357154749136) true).map Grid.toRows)
private def box27702_14_gram100_right : Option (Grid 12) := box27702_14_gram100_rightRows.map Grid.ofRows
private theorem box27702_14_gram100_right_eq : splitChild? row27702Orientation.signs box27702_14_gram100_run32 0 0 1 11 (92357154749136) true = box27702_14_gram100_right := by decide +kernel

private def box27702_14_gram101_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram100_left.bind (run row27702Orientation.signs 32 0x82a5a274a47285b1a2b152b1b261826142b021b0a490a9b842a7a1b5a295a095ba85926595b385b365b381b361b39053a47285b153b152b150b1ba81a281b261b03121b0))).map Grid.toRows)
private def box27702_14_gram101_run0 : Option (Grid 12) := box27702_14_gram101_run0Rows.map Grid.ofRows
private theorem box27702_14_gram101_run0_eq : (box27702_14_gram100_left.bind (run row27702Orientation.signs 32 0x82a5a274a47285b1a2b152b1b261826142b021b0a490a9b842a7a1b5a295a095ba85926595b385b365b381b361b39053a47285b153b152b150b1ba81a281b261b03121b0)) = box27702_14_gram101_run0 := by decide +kernel

private def box27702_14_gram101_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram101_run0.bind (run row27702Orientation.signs 2 0x82a5a274))).map Grid.toRows)
private def box27702_14_gram101_run32 : Option (Grid 12) := box27702_14_gram101_run32Rows.map Grid.ofRows
private theorem box27702_14_gram101_run32_eq : (box27702_14_gram101_run0.bind (run row27702Orientation.signs 2 0x82a5a274)) = box27702_14_gram101_run32 := by decide +kernel

private theorem box27702_14_gram101_run : box27702_14_gram100_left.bind (run row27702Orientation.signs 34 0x82a5a274a47285b1a2b152b1b261826142b021b0a490a9b842a7a1b5a295a095ba85926595b385b365b381b361b39053a47285b153b152b150b1ba81a281b261b03121b0) = box27702_14_gram101_run32 :=
  run_from_eq row27702Orientation.signs 32 2 0x82a5a274a47285b1a2b152b1b261826142b021b0a490a9b842a7a1b5a295a095ba85926595b385b365b381b361b39053a47285b153b152b150b1ba81a281b261b03121b0 box27702_14_gram101_run0_eq (box27702_14_gram101_run32_eq)

def box27702_14_gram101 : Tree 12 := .close 34 0x82a5a274a47285b1a2b152b1b261826142b021b0a490a9b842a7a1b5a295a095ba85926595b385b365b381b361b39053a47285b153b152b150b1ba81a281b261b03121b0
private theorem box27702_14_gram101_checked : box27702_14_gram101.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram100_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram101_run (by decide +kernel)

private def box27702_14_gram102_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram100_right.bind (run row27702Orientation.signs 32 0x542052a842a7a274a47285b1a2b182b152b1ba81b2618261403142b021b0a490a9b842a7a1b5a095ba8595b385b381b361b3b263905385b154b153b143b150b1ba81a281b0313210))).map Grid.toRows)
private def box27702_14_gram102_run0 : Option (Grid 12) := box27702_14_gram102_run0Rows.map Grid.ofRows
private theorem box27702_14_gram102_run0_eq : (box27702_14_gram100_right.bind (run row27702Orientation.signs 32 0x542052a842a7a274a47285b1a2b182b152b1ba81b2618261403142b021b0a490a9b842a7a1b5a095ba8595b385b381b361b3b263905385b154b153b143b150b1ba81a281b0313210)) = box27702_14_gram102_run0 := by decide +kernel

private def box27702_14_gram102_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram102_run0.bind (run row27702Orientation.signs 4 0x542052a842a7a274))).map Grid.toRows)
private def box27702_14_gram102_run32 : Option (Grid 12) := box27702_14_gram102_run32Rows.map Grid.ofRows
private theorem box27702_14_gram102_run32_eq : (box27702_14_gram102_run0.bind (run row27702Orientation.signs 4 0x542052a842a7a274)) = box27702_14_gram102_run32 := by decide +kernel

private theorem box27702_14_gram102_run : box27702_14_gram100_right.bind (run row27702Orientation.signs 36 0x542052a842a7a274a47285b1a2b182b152b1ba81b2618261403142b021b0a490a9b842a7a1b5a095ba8595b385b381b361b3b263905385b154b153b143b150b1ba81a281b0313210) = box27702_14_gram102_run32 :=
  run_from_eq row27702Orientation.signs 32 4 0x542052a842a7a274a47285b1a2b182b152b1ba81b2618261403142b021b0a490a9b842a7a1b5a095ba8595b385b381b361b3b263905385b154b153b143b150b1ba81a281b0313210 box27702_14_gram102_run0_eq (box27702_14_gram102_run32_eq)

def box27702_14_gram102 : Tree 12 := .close 36 0x542052a842a7a274a47285b1a2b182b152b1ba81b2618261403142b021b0a490a9b842a7a1b5a095ba8595b385b381b361b3b263905385b154b153b143b150b1ba81a281b0313210
private theorem box27702_14_gram102_checked : box27702_14_gram102.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram100_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram102_run (by decide +kernel)

def box27702_14_gram100 : Tree 12 := .split 36 0x8261326121b0a490a9b8a1b5a095ba858563b2633210a9b886b365b361b3ba81326142319031403142b021b063b9a1b5ba8598b395b385b391b381b361b3856353b143b150b1b031 1 11 (92357154749136) box27702_14_gram101 box27702_14_gram102
private theorem box27702_14_gram100_checked : box27702_14_gram100.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram99_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram100_run box27702_14_gram100_left_eq box27702_14_gram100_right_eq box27702_14_gram101_checked box27702_14_gram102_checked

private def box27702_14_gram103_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram99_right.bind (run row27702Orientation.signs 32 0x924042a7a472a28192618261423140314321a49021303210a9b861b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a490321086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b132b150b1b03121b03210))).map Grid.toRows)
private def box27702_14_gram103_run0 : Option (Grid 12) := box27702_14_gram103_run0Rows.map Grid.ofRows
private theorem box27702_14_gram103_run0_eq : (box27702_14_gram99_right.bind (run row27702Orientation.signs 32 0x924042a7a472a28192618261423140314321a49021303210a9b861b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a490321086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b132b150b1b03121b03210)) = box27702_14_gram103_run0 := by decide +kernel

private def box27702_14_gram103_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram103_run0.bind (run row27702Orientation.signs 27 0x924042a7a472a28192618261423140314321a49021303210a9b861b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281))).map Grid.toRows)
private def box27702_14_gram103_run32 : Option (Grid 12) := box27702_14_gram103_run32Rows.map Grid.ofRows
private theorem box27702_14_gram103_run32_eq : (box27702_14_gram103_run0.bind (run row27702Orientation.signs 27 0x924042a7a472a28192618261423140314321a49021303210a9b861b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281)) = box27702_14_gram103_run32 := by decide +kernel

private theorem box27702_14_gram103_run : box27702_14_gram99_right.bind (run row27702Orientation.signs 59 0x924042a7a472a28192618261423140314321a49021303210a9b861b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a490321086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b132b150b1b03121b03210) = box27702_14_gram103_run32 :=
  run_from_eq row27702Orientation.signs 32 27 0x924042a7a472a28192618261423140314321a49021303210a9b861b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a490321086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b132b150b1b03121b03210 box27702_14_gram103_run0_eq (box27702_14_gram103_run32_eq)

def box27702_14_gram103 : Tree 12 := .close 59 0x924042a7a472a28192618261423140314321a49021303210a9b861b842a7a1b5a095ba8585638163a082a47243918091ba81a2814281826132614231903121b0a490321086b963b9a9b861b8a1b5a0b5a095ba8598b395b385b365b391b381b361b380b38563b263905353b132b150b1b03121b03210
private theorem box27702_14_gram103_checked : box27702_14_gram103.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram99_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram103_run (by decide +kernel)

def box27702_14_gram99 : Tree 12 := .split 24 0xb26121b0a9b8a0b5a2b1ba81b26121b061b88163b261526161b3403121b0914061b595b365b354b384b153b143b1b031 3 11 (-82020867521375) box27702_14_gram100 box27702_14_gram103
private theorem box27702_14_gram99_checked : box27702_14_gram99.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram98_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram99_run box27702_14_gram99_left_eq box27702_14_gram99_right_eq box27702_14_gram100_checked box27702_14_gram103_checked

private def box27702_14_gram104_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram98_right.bind (run row27702Orientation.signs 14 0x61b565b35341914054b140315410a1b5849384b143b150b1ba81b031))).map Grid.toRows)
private def box27702_14_gram104_run0 : Option (Grid 12) := box27702_14_gram104_run0Rows.map Grid.ofRows
private theorem box27702_14_gram104_run0_eq : (box27702_14_gram98_right.bind (run row27702Orientation.signs 14 0x61b565b35341914054b140315410a1b5849384b143b150b1ba81b031)) = box27702_14_gram104_run0 := by decide +kernel

private theorem box27702_14_gram104_run : box27702_14_gram98_right.bind (run row27702Orientation.signs 14 0x61b565b35341914054b140315410a1b5849384b143b150b1ba81b031) = box27702_14_gram104_run0 :=
  box27702_14_gram104_run0_eq

private def box27702_14_gram104_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram104_run0 0 0 3 11 (-82020867521375) false).map Grid.toRows)
private def box27702_14_gram104_left : Option (Grid 12) := box27702_14_gram104_leftRows.map Grid.ofRows
private theorem box27702_14_gram104_left_eq : splitChild? row27702Orientation.signs box27702_14_gram104_run0 0 0 3 11 (-82020867521375) false = box27702_14_gram104_left := by decide +kernel

private def box27702_14_gram104_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram104_run0 0 0 3 11 (-82020867521375) true).map Grid.toRows)
private def box27702_14_gram104_right : Option (Grid 12) := box27702_14_gram104_rightRows.map Grid.ofRows
private theorem box27702_14_gram104_right_eq : splitChild? row27702Orientation.signs box27702_14_gram104_run0 0 0 3 11 (-82020867521375) true = box27702_14_gram104_right := by decide +kernel

private def box27702_14_gram105_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram104_left.bind (run row27702Orientation.signs 30 0x21b0b263321021b081b38193b26391b3b26191403210a4b886b361b384939083ba538091403121b063b9a3b861b598b365b391b380b353b143b1b031))).map Grid.toRows)
private def box27702_14_gram105_run0 : Option (Grid 12) := box27702_14_gram105_run0Rows.map Grid.ofRows
private theorem box27702_14_gram105_run0_eq : (box27702_14_gram104_left.bind (run row27702Orientation.signs 30 0x21b0b263321021b081b38193b26391b3b26191403210a4b886b361b384939083ba538091403121b063b9a3b861b598b365b391b380b353b143b1b031)) = box27702_14_gram105_run0 := by decide +kernel

private theorem box27702_14_gram105_run : box27702_14_gram104_left.bind (run row27702Orientation.signs 30 0x21b0b263321021b081b38193b26391b3b26191403210a4b886b361b384939083ba538091403121b063b9a3b861b598b365b391b380b353b143b1b031) = box27702_14_gram105_run0 :=
  box27702_14_gram105_run0_eq

private def box27702_14_gram105_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram105_run0 0 0 1 11 (102138507439971) false).map Grid.toRows)
private def box27702_14_gram105_left : Option (Grid 12) := box27702_14_gram105_leftRows.map Grid.ofRows
private theorem box27702_14_gram105_left_eq : splitChild? row27702Orientation.signs box27702_14_gram105_run0 0 0 1 11 (102138507439971) false = box27702_14_gram105_left := by decide +kernel

private def box27702_14_gram105_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram105_run0 0 0 1 11 (102138507439971) true).map Grid.toRows)
private def box27702_14_gram105_right : Option (Grid 12) := box27702_14_gram105_rightRows.map Grid.ofRows
private theorem box27702_14_gram105_right_eq : splitChild? row27702Orientation.signs box27702_14_gram105_run0 0 0 1 11 (102138507439971) true = box27702_14_gram105_right := by decide +kernel

private def box27702_14_gram106_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram105_left.bind (run row27702Orientation.signs 32 0xa074a05470b240b2b492a092a082a972a4727062b7429742b04254b1a2b1924142b021b05490b240b720b420a9b8a4b842a790536053a472ba81a281b261826142b021b0a1b5ba8595b385b391b381b361b38563b26385b153b1a2b150b1b0313210))).map Grid.toRows)
private def box27702_14_gram106_run0 : Option (Grid 12) := box27702_14_gram106_run0Rows.map Grid.ofRows
private theorem box27702_14_gram106_run0_eq : (box27702_14_gram105_left.bind (run row27702Orientation.signs 32 0xa074a05470b240b2b492a092a082a972a4727062b7429742b04254b1a2b1924142b021b05490b240b720b420a9b8a4b842a790536053a472ba81a281b261826142b021b0a1b5ba8595b385b391b381b361b38563b26385b153b1a2b150b1b0313210)) = box27702_14_gram106_run0 := by decide +kernel

private def box27702_14_gram106_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram106_run0.bind (run row27702Orientation.signs 17 0xa074a05470b240b2b492a092a082a972a4727062b7429742b04254b1a2b1924142b0))).map Grid.toRows)
private def box27702_14_gram106_run32 : Option (Grid 12) := box27702_14_gram106_run32Rows.map Grid.ofRows
private theorem box27702_14_gram106_run32_eq : (box27702_14_gram106_run0.bind (run row27702Orientation.signs 17 0xa074a05470b240b2b492a092a082a972a4727062b7429742b04254b1a2b1924142b0)) = box27702_14_gram106_run32 := by decide +kernel

private theorem box27702_14_gram106_run : box27702_14_gram105_left.bind (run row27702Orientation.signs 49 0xa074a05470b240b2b492a092a082a972a4727062b7429742b04254b1a2b1924142b021b05490b240b720b420a9b8a4b842a790536053a472ba81a281b261826142b021b0a1b5ba8595b385b391b381b361b38563b26385b153b1a2b150b1b0313210) = box27702_14_gram106_run32 :=
  run_from_eq row27702Orientation.signs 32 17 0xa074a05470b240b2b492a092a082a972a4727062b7429742b04254b1a2b1924142b021b05490b240b720b420a9b8a4b842a790536053a472ba81a281b261826142b021b0a1b5ba8595b385b391b381b361b38563b26385b153b1a2b150b1b0313210 box27702_14_gram106_run0_eq (box27702_14_gram106_run32_eq)

def box27702_14_gram106 : Tree 12 := .close 49 0xa074a05470b240b2b492a092a082a972a4727062b7429742b04254b1a2b1924142b021b05490b240b720b420a9b8a4b842a790536053a472ba81a281b261826142b021b0a1b5ba8595b385b391b381b361b38563b26385b153b1a2b150b1b0313210
private theorem box27702_14_gram106_checked : box27702_14_gram106.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram105_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram106_run (by decide +kernel)

private def box27702_14_gram107_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram105_right.bind (run row27702Orientation.signs 19 0xb42042a7a281b261826121b0a4b8a1b581b361b3b4938493b26384b143b1a2b1ba81b0313210))).map Grid.toRows)
private def box27702_14_gram107_run0 : Option (Grid 12) := box27702_14_gram107_run0Rows.map Grid.ofRows
private theorem box27702_14_gram107_run0_eq : (box27702_14_gram105_right.bind (run row27702Orientation.signs 19 0xb42042a7a281b261826121b0a4b8a1b581b361b3b4938493b26384b143b1a2b1ba81b0313210)) = box27702_14_gram107_run0 := by decide +kernel

private theorem box27702_14_gram107_run : box27702_14_gram105_right.bind (run row27702Orientation.signs 19 0xb42042a7a281b261826121b0a4b8a1b581b361b3b4938493b26384b143b1a2b1ba81b0313210) = box27702_14_gram107_run0 :=
  box27702_14_gram107_run0_eq

def box27702_14_gram107 : Tree 12 := .close 19 0xb42042a7a281b261826121b0a4b8a1b581b361b3b4938493b26384b143b1a2b1ba81b0313210
private theorem box27702_14_gram107_checked : box27702_14_gram107.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram105_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram107_run (by decide +kernel)

def box27702_14_gram105 : Tree 12 := .split 30 0x21b0b263321021b081b38193b26391b3b26191403210a4b886b361b384939083ba538091403121b063b9a3b861b598b365b391b380b353b143b1b031 1 11 (102138507439971) box27702_14_gram106 box27702_14_gram107
private theorem box27702_14_gram105_checked : box27702_14_gram105.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram104_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram105_run box27702_14_gram105_left_eq box27702_14_gram105_right_eq box27702_14_gram106_checked box27702_14_gram107_checked

private def box27702_14_gram108_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram104_right.bind (run row27702Orientation.signs 32 0x109390429241924092a742a7a29797a57590a9709740a9b8a4b8a472706297427642ba8142a7a1b5a095a082a472ba81a2819261826142b021b0a9b8a4b842a7a1b56053ba81a281b261826121b0a1b586b3ba81b261903121b063b9a4b861b898b395b365b364b391b381b361b353b150b1b031))).map Grid.toRows)
private def box27702_14_gram108_run0 : Option (Grid 12) := box27702_14_gram108_run0Rows.map Grid.ofRows
private theorem box27702_14_gram108_run0_eq : (box27702_14_gram104_right.bind (run row27702Orientation.signs 32 0x109390429241924092a742a7a29797a57590a9709740a9b8a4b8a472706297427642ba8142a7a1b5a095a082a472ba81a2819261826142b021b0a9b8a4b842a7a1b56053ba81a281b261826121b0a1b586b3ba81b261903121b063b9a4b861b898b395b365b364b391b381b361b353b150b1b031)) = box27702_14_gram108_run0 := by decide +kernel

private def box27702_14_gram108_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram108_run0.bind (run row27702Orientation.signs 26 0x109390429241924092a742a7a29797a57590a9709740a9b8a4b8a472706297427642ba8142a7a1b5a095a082a472ba81a2819261))).map Grid.toRows)
private def box27702_14_gram108_run32 : Option (Grid 12) := box27702_14_gram108_run32Rows.map Grid.ofRows
private theorem box27702_14_gram108_run32_eq : (box27702_14_gram108_run0.bind (run row27702Orientation.signs 26 0x109390429241924092a742a7a29797a57590a9709740a9b8a4b8a472706297427642ba8142a7a1b5a095a082a472ba81a2819261)) = box27702_14_gram108_run32 := by decide +kernel

private theorem box27702_14_gram108_run : box27702_14_gram104_right.bind (run row27702Orientation.signs 58 0x109390429241924092a742a7a29797a57590a9709740a9b8a4b8a472706297427642ba8142a7a1b5a095a082a472ba81a2819261826142b021b0a9b8a4b842a7a1b56053ba81a281b261826121b0a1b586b3ba81b261903121b063b9a4b861b898b395b365b364b391b381b361b353b150b1b031) = box27702_14_gram108_run32 :=
  run_from_eq row27702Orientation.signs 32 26 0x109390429241924092a742a7a29797a57590a9709740a9b8a4b8a472706297427642ba8142a7a1b5a095a082a472ba81a2819261826142b021b0a9b8a4b842a7a1b56053ba81a281b261826121b0a1b586b3ba81b261903121b063b9a4b861b898b395b365b364b391b381b361b353b150b1b031 box27702_14_gram108_run0_eq (box27702_14_gram108_run32_eq)

def box27702_14_gram108 : Tree 12 := .close 58 0x109390429241924092a742a7a29797a57590a9709740a9b8a4b8a472706297427642ba8142a7a1b5a095a082a472ba81a2819261826142b021b0a9b8a4b842a7a1b56053ba81a281b261826121b0a1b586b3ba81b261903121b063b9a4b861b898b395b365b364b391b381b361b353b150b1b031
private theorem box27702_14_gram108_checked : box27702_14_gram108.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram104_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram108_run (by decide +kernel)

def box27702_14_gram104 : Tree 12 := .split 14 0x61b565b35341914054b140315410a1b5849384b143b150b1ba81b031 3 11 (-82020867521375) box27702_14_gram105 box27702_14_gram108
private theorem box27702_14_gram104_checked : box27702_14_gram104.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram98_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram104_run box27702_14_gram104_left_eq box27702_14_gram104_right_eq box27702_14_gram105_checked box27702_14_gram108_checked

def box27702_14_gram98 : Tree 12 := .split 2 0x823063b9 1 11 (97247831094554) box27702_14_gram99 box27702_14_gram104
private theorem box27702_14_gram98_checked : box27702_14_gram98.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram97_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram98_run box27702_14_gram98_left_eq box27702_14_gram98_right_eq box27702_14_gram99_checked box27702_14_gram104_checked

private def box27702_14_gram109_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram97_right.bind (run row27702Orientation.signs 2 0xb69363b8))).map Grid.toRows)
private def box27702_14_gram109_run0 : Option (Grid 12) := box27702_14_gram109_run0Rows.map Grid.ofRows
private theorem box27702_14_gram109_run0_eq : (box27702_14_gram97_right.bind (run row27702Orientation.signs 2 0xb69363b8)) = box27702_14_gram109_run0 := by decide +kernel

private theorem box27702_14_gram109_run : box27702_14_gram97_right.bind (run row27702Orientation.signs 2 0xb69363b8) = box27702_14_gram109_run0 :=
  box27702_14_gram109_run0_eq

def box27702_14_gram109 : Tree 12 := .close 2 0xb69363b8
private theorem box27702_14_gram109_checked : box27702_14_gram109.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram97_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram109_run (by decide +kernel)

def box27702_14_gram97 : Tree 12 := .split 3 0xa1b5ba81b041 3 11 (-73165358606687) box27702_14_gram98 box27702_14_gram109
private theorem box27702_14_gram97_checked : box27702_14_gram97.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram89_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram97_run box27702_14_gram97_left_eq box27702_14_gram97_right_eq box27702_14_gram98_checked box27702_14_gram109_checked

def box27702_14_gram89 : Tree 12 := .split 0 0x0 1 11 (87466478403719) box27702_14_gram90 box27702_14_gram97
private theorem box27702_14_gram89_checked : box27702_14_gram89.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram85_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram89_run box27702_14_gram89_left_eq box27702_14_gram89_right_eq box27702_14_gram90_checked box27702_14_gram97_checked

def box27702_14_gram85 : Tree 12 := .split 10 0x86b963b9b38698b386b943b963b8b38698b3b093 1 11 (67903773022049) box27702_14_gram86 box27702_14_gram89
theorem box27702_14_gram85_checked : box27702_14_gram85.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram33_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram85_run box27702_14_gram85_left_eq box27702_14_gram85_right_eq box27702_14_gram86_checked box27702_14_gram89_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
