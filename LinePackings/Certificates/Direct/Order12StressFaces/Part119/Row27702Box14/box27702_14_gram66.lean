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
private def box27702_14_gram66_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram56_right.bind (run row27702Orientation.signs 6 0x618461b3849363b998b364b3))).map Grid.toRows)
private def box27702_14_gram66_run0 : Option (Grid 12) := box27702_14_gram66_run0Rows.map Grid.ofRows
private theorem box27702_14_gram66_run0_eq : (box27702_14_gram56_right.bind (run row27702Orientation.signs 6 0x618461b3849363b998b364b3)) = box27702_14_gram66_run0 := by decide +kernel

private theorem box27702_14_gram66_run : box27702_14_gram56_right.bind (run row27702Orientation.signs 6 0x618461b3849363b998b364b3) = box27702_14_gram66_run0 :=
  box27702_14_gram66_run0_eq

private def box27702_14_gram66_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram66_run0 0 0 1 11 (87466478403719) false).map Grid.toRows)
private def box27702_14_gram66_left : Option (Grid 12) := box27702_14_gram66_leftRows.map Grid.ofRows
private theorem box27702_14_gram66_left_eq : splitChild? row27702Orientation.signs box27702_14_gram66_run0 0 0 1 11 (87466478403719) false = box27702_14_gram66_left := by decide +kernel

private def box27702_14_gram66_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram66_run0 0 0 1 11 (87466478403719) true).map Grid.toRows)
private def box27702_14_gram66_right : Option (Grid 12) := box27702_14_gram66_rightRows.map Grid.ofRows
private theorem box27702_14_gram66_right_eq : splitChild? row27702Orientation.signs box27702_14_gram66_run0 0 0 1 11 (87466478403719) true = box27702_14_gram66_right := by decide +kernel

private theorem box27702_14_gram67_run : box27702_14_gram66_left.bind (run row27702Orientation.signs 0 0x0) = box27702_14_gram66_left :=
  run_from_zero row27702Orientation.signs 0 box27702_14_gram66_left

private def box27702_14_gram67_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram66_left 0 0 3 11 (-100747463544934) false).map Grid.toRows)
private def box27702_14_gram67_left : Option (Grid 12) := box27702_14_gram67_leftRows.map Grid.ofRows
private theorem box27702_14_gram67_left_eq : splitChild? row27702Orientation.signs box27702_14_gram66_left 0 0 3 11 (-100747463544934) false = box27702_14_gram67_left := by decide +kernel

private def box27702_14_gram67_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram66_left 0 0 3 11 (-100747463544934) true).map Grid.toRows)
private def box27702_14_gram67_right : Option (Grid 12) := box27702_14_gram67_rightRows.map Grid.ofRows
private theorem box27702_14_gram67_right_eq : splitChild? row27702Orientation.signs box27702_14_gram66_left 0 0 3 11 (-100747463544934) true = box27702_14_gram67_right := by decide +kernel

private def box27702_14_gram68_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram67_left.bind (run row27702Orientation.signs 10 0x856386b365b361b363b9a3b8a6b598b365b3ba53))).map Grid.toRows)
private def box27702_14_gram68_run0 : Option (Grid 12) := box27702_14_gram68_run0Rows.map Grid.ofRows
private theorem box27702_14_gram68_run0_eq : (box27702_14_gram67_left.bind (run row27702Orientation.signs 10 0x856386b365b361b363b9a3b8a6b598b365b3ba53)) = box27702_14_gram68_run0 := by decide +kernel

private theorem box27702_14_gram68_run : box27702_14_gram67_left.bind (run row27702Orientation.signs 10 0x856386b365b361b363b9a3b8a6b598b365b3ba53) = box27702_14_gram68_run0 :=
  box27702_14_gram68_run0_eq

private def box27702_14_gram68_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram68_run0 0 0 1 11 (77685125712884) false).map Grid.toRows)
private def box27702_14_gram68_left : Option (Grid 12) := box27702_14_gram68_leftRows.map Grid.ofRows
private theorem box27702_14_gram68_left_eq : splitChild? row27702Orientation.signs box27702_14_gram68_run0 0 0 1 11 (77685125712884) false = box27702_14_gram68_left := by decide +kernel

private def box27702_14_gram68_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram68_run0 0 0 1 11 (77685125712884) true).map Grid.toRows)
private def box27702_14_gram68_right : Option (Grid 12) := box27702_14_gram68_rightRows.map Grid.ofRows
private theorem box27702_14_gram68_right_eq : splitChild? row27702Orientation.signs box27702_14_gram68_run0 0 0 1 11 (77685125712884) true = box27702_14_gram68_right := by decide +kernel

private def box27702_14_gram69_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram68_left.bind (run row27702Orientation.signs 32 0xa094a07440b2a0927092a972a47297427042a2b142b1b261924121b0b240a9b8a4b842a792b6a1b5ba53a253a05353b152b1b261326152b042b021b03210a4b853b8ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031))).map Grid.toRows)
private def box27702_14_gram69_run0 : Option (Grid 12) := box27702_14_gram69_run0Rows.map Grid.ofRows
private theorem box27702_14_gram69_run0_eq : (box27702_14_gram68_left.bind (run row27702Orientation.signs 32 0xa094a07440b2a0927092a972a47297427042a2b142b1b261924121b0b240a9b8a4b842a792b6a1b5ba53a253a05353b152b1b261326152b042b021b03210a4b853b8ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031)) = box27702_14_gram69_run0 := by decide +kernel

private def box27702_14_gram69_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram69_run0.bind (run row27702Orientation.signs 18 0xa094a07440b2a0927092a972a47297427042a2b142b1b261924121b0b240a9b8a4b842a7))).map Grid.toRows)
private def box27702_14_gram69_run32 : Option (Grid 12) := box27702_14_gram69_run32Rows.map Grid.ofRows
private theorem box27702_14_gram69_run32_eq : (box27702_14_gram69_run0.bind (run row27702Orientation.signs 18 0xa094a07440b2a0927092a972a47297427042a2b142b1b261924121b0b240a9b8a4b842a7)) = box27702_14_gram69_run32 := by decide +kernel

private theorem box27702_14_gram69_run : box27702_14_gram68_left.bind (run row27702Orientation.signs 50 0xa094a07440b2a0927092a972a47297427042a2b142b1b261924121b0b240a9b8a4b842a792b6a1b5ba53a253a05353b152b1b261326152b042b021b03210a4b853b8ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031) = box27702_14_gram69_run32 :=
  run_from_eq row27702Orientation.signs 32 18 0xa094a07440b2a0927092a972a47297427042a2b142b1b261924121b0b240a9b8a4b842a792b6a1b5ba53a253a05353b152b1b261326152b042b021b03210a4b853b8ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031 box27702_14_gram69_run0_eq (box27702_14_gram69_run32_eq)

def box27702_14_gram69 : Tree 12 := .close 50 0xa094a07440b2a0927092a972a47297427042a2b142b1b261924121b0b240a9b8a4b842a792b6a1b5ba53a253a05353b152b1b261326152b042b021b03210a4b853b8ba8591b361b3908385b180b1b26121b091b861b8618481b3849384b143b150b1b031
private theorem box27702_14_gram69_checked : box27702_14_gram69.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram68_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram69_run (by decide +kernel)

private def box27702_14_gram70_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram68_right.bind (run row27702Orientation.signs 32 0x42a7a274b263a263a47221b0321042a7a274b263a263a47242b021b0321042a7a274b263a263a47221b0321042a7b263a26321b03210b26342b021b03210b26321b03210b263a25352b121b03210b263a2b1b26121b03210b263a653b261526121b03210a4b8a1b561b565b39083ba5353b1b261534154b1809121b054909140618464b391b361b380b3849384b143b150b1b031))).map Grid.toRows)
private def box27702_14_gram70_run0 : Option (Grid 12) := box27702_14_gram70_run0Rows.map Grid.ofRows
private theorem box27702_14_gram70_run0_eq : (box27702_14_gram68_right.bind (run row27702Orientation.signs 32 0x42a7a274b263a263a47221b0321042a7a274b263a263a47242b021b0321042a7a274b263a263a47221b0321042a7b263a26321b03210b26342b021b03210b26321b03210b263a25352b121b03210b263a2b1b26121b03210b263a653b261526121b03210a4b8a1b561b565b39083ba5353b1b261534154b1809121b054909140618464b391b361b380b3849384b143b150b1b031)) = box27702_14_gram70_run0 := by decide +kernel

private def box27702_14_gram70_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram70_run0.bind (run row27702Orientation.signs 32 0x42a7a274b263a263a47221b0321042a7a274b263a263a47242b021b0321042a7a274b263a263a47221b0321042a7b263a26321b03210b26342b021b03210b26321b03210b263a25352b121b03210b263a2b1b261))).map Grid.toRows)
private def box27702_14_gram70_run32 : Option (Grid 12) := box27702_14_gram70_run32Rows.map Grid.ofRows
private theorem box27702_14_gram70_run32_eq : (box27702_14_gram70_run0.bind (run row27702Orientation.signs 32 0x42a7a274b263a263a47221b0321042a7a274b263a263a47242b021b0321042a7a274b263a263a47221b0321042a7b263a26321b03210b26342b021b03210b26321b03210b263a25352b121b03210b263a2b1b261)) = box27702_14_gram70_run32 := by decide +kernel

private def box27702_14_gram70_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram70_run32.bind (run row27702Orientation.signs 10 0x42a7a274b263a263a47221b0321042a7a274b263))).map Grid.toRows)
private def box27702_14_gram70_run64 : Option (Grid 12) := box27702_14_gram70_run64Rows.map Grid.ofRows
private theorem box27702_14_gram70_run64_eq : (box27702_14_gram70_run32.bind (run row27702Orientation.signs 10 0x42a7a274b263a263a47221b0321042a7a274b263)) = box27702_14_gram70_run64 := by decide +kernel

private theorem box27702_14_gram70_run : box27702_14_gram68_right.bind (run row27702Orientation.signs 74 0x42a7a274b263a263a47221b0321042a7a274b263a263a47242b021b0321042a7a274b263a263a47221b0321042a7b263a26321b03210b26342b021b03210b26321b03210b263a25352b121b03210b263a2b1b26121b03210b263a653b261526121b03210a4b8a1b561b565b39083ba5353b1b261534154b1809121b054909140618464b391b361b380b3849384b143b150b1b031) = box27702_14_gram70_run64 :=
  run_from_eq row27702Orientation.signs 32 42 0x42a7a274b263a263a47221b0321042a7a274b263a263a47242b021b0321042a7a274b263a263a47221b0321042a7b263a26321b03210b26342b021b03210b26321b03210b263a25352b121b03210b263a2b1b26121b03210b263a653b261526121b03210a4b8a1b561b565b39083ba5353b1b261534154b1809121b054909140618464b391b361b380b3849384b143b150b1b031 box27702_14_gram70_run0_eq (run_from_eq row27702Orientation.signs 32 10 0x42a7a274b263a263a47221b0321042a7a274b263a263a47242b021b0321042a7a274b263a263a47221b0321042a7b263a26321b03210b26342b021b03210b26321b03210b263a25352b121b03210b263a2b1b261 box27702_14_gram70_run32_eq (box27702_14_gram70_run64_eq))

private def box27702_14_gram70_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram70_run64 0 0 3 11 (-105683007099369) false).map Grid.toRows)
private def box27702_14_gram70_left : Option (Grid 12) := box27702_14_gram70_leftRows.map Grid.ofRows
private theorem box27702_14_gram70_left_eq : splitChild? row27702Orientation.signs box27702_14_gram70_run64 0 0 3 11 (-105683007099369) false = box27702_14_gram70_left := by decide +kernel

private def box27702_14_gram70_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram70_run64 0 0 3 11 (-105683007099369) true).map Grid.toRows)
private def box27702_14_gram70_right : Option (Grid 12) := box27702_14_gram70_rightRows.map Grid.ofRows
private theorem box27702_14_gram70_right_eq : splitChild? row27702Orientation.signs box27702_14_gram70_run64 0 0 3 11 (-105683007099369) true = box27702_14_gram70_right := by decide +kernel

private def box27702_14_gram71_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram70_left.bind (run row27702Orientation.signs 24 0xa472a2b1ba2142b021b0b490b240b420a4b842a7a1b5a274b4938493a263ba53a65340b2a47253b143b1b03142b03210))).map Grid.toRows)
private def box27702_14_gram71_run0 : Option (Grid 12) := box27702_14_gram71_run0Rows.map Grid.ofRows
private theorem box27702_14_gram71_run0_eq : (box27702_14_gram70_left.bind (run row27702Orientation.signs 24 0xa472a2b1ba2142b021b0b490b240b420a4b842a7a1b5a274b4938493a263ba53a65340b2a47253b143b1b03142b03210)) = box27702_14_gram71_run0 := by decide +kernel

private theorem box27702_14_gram71_run : box27702_14_gram70_left.bind (run row27702Orientation.signs 24 0xa472a2b1ba2142b021b0b490b240b420a4b842a7a1b5a274b4938493a263ba53a65340b2a47253b143b1b03142b03210) = box27702_14_gram71_run0 :=
  box27702_14_gram71_run0_eq

def box27702_14_gram71 : Tree 12 := .close 24 0xa472a2b1ba2142b021b0b490b240b420a4b842a7a1b5a274b4938493a263ba53a65340b2a47253b143b1b03142b03210
private theorem box27702_14_gram71_checked : box27702_14_gram71.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram70_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram71_run (by decide +kernel)

private def box27702_14_gram72_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram70_right.bind (run row27702Orientation.signs 20 0xa952a942a2b152b1924142b021b0b24052a9a9b842a792b698b395b391b3a263ba53a65353b1b031))).map Grid.toRows)
private def box27702_14_gram72_run0 : Option (Grid 12) := box27702_14_gram72_run0Rows.map Grid.ofRows
private theorem box27702_14_gram72_run0_eq : (box27702_14_gram70_right.bind (run row27702Orientation.signs 20 0xa952a942a2b152b1924142b021b0b24052a9a9b842a792b698b395b391b3a263ba53a65353b1b031)) = box27702_14_gram72_run0 := by decide +kernel

private theorem box27702_14_gram72_run : box27702_14_gram70_right.bind (run row27702Orientation.signs 20 0xa952a942a2b152b1924142b021b0b24052a9a9b842a792b698b395b391b3a263ba53a65353b1b031) = box27702_14_gram72_run0 :=
  box27702_14_gram72_run0_eq

def box27702_14_gram72 : Tree 12 := .close 20 0xa952a942a2b152b1924142b021b0b24052a9a9b842a792b698b395b391b3a263ba53a65353b1b031
private theorem box27702_14_gram72_checked : box27702_14_gram72.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram70_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram72_run (by decide +kernel)

def box27702_14_gram70 : Tree 12 := .split 74 0x42a7a274b263a263a47221b0321042a7a274b263a263a47242b021b0321042a7a274b263a263a47221b0321042a7b263a26321b03210b26342b021b03210b26321b03210b263a25352b121b03210b263a2b1b26121b03210b263a653b261526121b03210a4b8a1b561b565b39083ba5353b1b261534154b1809121b054909140618464b391b361b380b3849384b143b150b1b031 3 11 (-105683007099369) box27702_14_gram71 box27702_14_gram72
private theorem box27702_14_gram70_checked : box27702_14_gram70.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram68_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram70_run box27702_14_gram70_left_eq box27702_14_gram70_right_eq box27702_14_gram71_checked box27702_14_gram72_checked

def box27702_14_gram68 : Tree 12 := .split 10 0x856386b365b361b363b9a3b8a6b598b365b3ba53 1 11 (77685125712884) box27702_14_gram69 box27702_14_gram70
private theorem box27702_14_gram68_checked : box27702_14_gram68.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram67_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram68_run box27702_14_gram68_left_eq box27702_14_gram68_right_eq box27702_14_gram69_checked box27702_14_gram70_checked

private def box27702_14_gram73_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram67_right.bind (run row27702Orientation.signs 24 0x21b0b263321021b08563b26352638163b26152618230321086b361b321b063b991b861b861b598b386b365b381b3b031))).map Grid.toRows)
private def box27702_14_gram73_run0 : Option (Grid 12) := box27702_14_gram73_run0Rows.map Grid.ofRows
private theorem box27702_14_gram73_run0_eq : (box27702_14_gram67_right.bind (run row27702Orientation.signs 24 0x21b0b263321021b08563b26352638163b26152618230321086b361b321b063b991b861b861b598b386b365b381b3b031)) = box27702_14_gram73_run0 := by decide +kernel

private theorem box27702_14_gram73_run : box27702_14_gram67_right.bind (run row27702Orientation.signs 24 0x21b0b263321021b08563b26352638163b26152618230321086b361b321b063b991b861b861b598b386b365b381b3b031) = box27702_14_gram73_run0 :=
  box27702_14_gram73_run0_eq

private def box27702_14_gram73_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram73_run0 0 0 1 11 (77685125712884) false).map Grid.toRows)
private def box27702_14_gram73_left : Option (Grid 12) := box27702_14_gram73_leftRows.map Grid.ofRows
private theorem box27702_14_gram73_left_eq : splitChild? row27702Orientation.signs box27702_14_gram73_run0 0 0 1 11 (77685125712884) false = box27702_14_gram73_left := by decide +kernel

private def box27702_14_gram73_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram73_run0 0 0 1 11 (77685125712884) true).map Grid.toRows)
private def box27702_14_gram73_right : Option (Grid 12) := box27702_14_gram73_rightRows.map Grid.ofRows
private theorem box27702_14_gram73_right_eq : splitChild? row27702Orientation.signs box27702_14_gram73_run0 0 0 1 11 (77685125712884) true = box27702_14_gram73_right := by decide +kernel

private def box27702_14_gram74_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram73_left.bind (run row27702Orientation.signs 28 0x4290924042a7a295928352b142b1b261826132619031403121b03210a9b8a4b895b391b381b361b38493b263ba5384b153b143b132b1b031))).map Grid.toRows)
private def box27702_14_gram74_run0 : Option (Grid 12) := box27702_14_gram74_run0Rows.map Grid.ofRows
private theorem box27702_14_gram74_run0_eq : (box27702_14_gram73_left.bind (run row27702Orientation.signs 28 0x4290924042a7a295928352b142b1b261826132619031403121b03210a9b8a4b895b391b381b361b38493b263ba5384b153b143b132b1b031)) = box27702_14_gram74_run0 := by decide +kernel

private theorem box27702_14_gram74_run : box27702_14_gram73_left.bind (run row27702Orientation.signs 28 0x4290924042a7a295928352b142b1b261826132619031403121b03210a9b8a4b895b391b381b361b38493b263ba5384b153b143b132b1b031) = box27702_14_gram74_run0 :=
  box27702_14_gram74_run0_eq

def box27702_14_gram74 : Tree 12 := .close 28 0x4290924042a7a295928352b142b1b261826132619031403121b03210a9b8a4b895b391b381b361b38493b263ba5384b153b143b132b1b031
private theorem box27702_14_gram74_checked : box27702_14_gram74.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram73_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram74_run (by decide +kernel)

private def box27702_14_gram75_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram73_right.bind (run row27702Orientation.signs 32 0xb42042a7a295a274a972a472974252b1924121b0a9b8a4b842a7a295ba858493b263ba53a47285b152b1b26132619241432121b03210a9b8a4b8a3b842a7a295ba8585638163ba5352b1b26142b021b0a9b8a4b8a3b892b6ba8595b365b391b361b38493b26385b184b153b143b13261b0313210))).map Grid.toRows)
private def box27702_14_gram75_run0 : Option (Grid 12) := box27702_14_gram75_run0Rows.map Grid.ofRows
private theorem box27702_14_gram75_run0_eq : (box27702_14_gram73_right.bind (run row27702Orientation.signs 32 0xb42042a7a295a274a972a472974252b1924121b0a9b8a4b842a7a295ba858493b263ba53a47285b152b1b26132619241432121b03210a9b8a4b8a3b842a7a295ba8585638163ba5352b1b26142b021b0a9b8a4b8a3b892b6ba8595b365b391b361b38493b26385b184b153b143b13261b0313210)) = box27702_14_gram75_run0 := by decide +kernel

private def box27702_14_gram75_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram75_run0.bind (run row27702Orientation.signs 26 0xb42042a7a295a274a972a472974252b1924121b0a9b8a4b842a7a295ba858493b263ba53a47285b152b1b26132619241432121b0))).map Grid.toRows)
private def box27702_14_gram75_run32 : Option (Grid 12) := box27702_14_gram75_run32Rows.map Grid.ofRows
private theorem box27702_14_gram75_run32_eq : (box27702_14_gram75_run0.bind (run row27702Orientation.signs 26 0xb42042a7a295a274a972a472974252b1924121b0a9b8a4b842a7a295ba858493b263ba53a47285b152b1b26132619241432121b0)) = box27702_14_gram75_run32 := by decide +kernel

private theorem box27702_14_gram75_run : box27702_14_gram73_right.bind (run row27702Orientation.signs 58 0xb42042a7a295a274a972a472974252b1924121b0a9b8a4b842a7a295ba858493b263ba53a47285b152b1b26132619241432121b03210a9b8a4b8a3b842a7a295ba8585638163ba5352b1b26142b021b0a9b8a4b8a3b892b6ba8595b365b391b361b38493b26385b184b153b143b13261b0313210) = box27702_14_gram75_run32 :=
  run_from_eq row27702Orientation.signs 32 26 0xb42042a7a295a274a972a472974252b1924121b0a9b8a4b842a7a295ba858493b263ba53a47285b152b1b26132619241432121b03210a9b8a4b8a3b842a7a295ba8585638163ba5352b1b26142b021b0a9b8a4b8a3b892b6ba8595b365b391b361b38493b26385b184b153b143b13261b0313210 box27702_14_gram75_run0_eq (box27702_14_gram75_run32_eq)

def box27702_14_gram75 : Tree 12 := .close 58 0xb42042a7a295a274a972a472974252b1924121b0a9b8a4b842a7a295ba858493b263ba53a47285b152b1b26132619241432121b03210a9b8a4b8a3b842a7a295ba8585638163ba5352b1b26142b021b0a9b8a4b8a3b892b6ba8595b365b391b361b38493b26385b184b153b143b13261b0313210
private theorem box27702_14_gram75_checked : box27702_14_gram75.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram73_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram75_run (by decide +kernel)

def box27702_14_gram73 : Tree 12 := .split 24 0x21b0b263321021b08563b26352638163b26152618230321086b361b321b063b991b861b861b598b386b365b381b3b031 1 11 (77685125712884) box27702_14_gram74 box27702_14_gram75
private theorem box27702_14_gram73_checked : box27702_14_gram73.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram67_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram73_run box27702_14_gram73_left_eq box27702_14_gram73_right_eq box27702_14_gram74_checked box27702_14_gram75_checked

def box27702_14_gram67 : Tree 12 := .split 0 0x0 3 11 (-100747463544934) box27702_14_gram68 box27702_14_gram73
private theorem box27702_14_gram67_checked : box27702_14_gram67.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram66_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram67_run box27702_14_gram67_left_eq box27702_14_gram67_right_eq box27702_14_gram68_checked box27702_14_gram73_checked

private def box27702_14_gram76_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram66_right.bind (run row27702Orientation.signs 7 0xa6b565b365b143b150b1b041b031))).map Grid.toRows)
private def box27702_14_gram76_run0 : Option (Grid 12) := box27702_14_gram76_run0Rows.map Grid.ofRows
private theorem box27702_14_gram76_run0_eq : (box27702_14_gram66_right.bind (run row27702Orientation.signs 7 0xa6b565b365b143b150b1b041b031)) = box27702_14_gram76_run0 := by decide +kernel

private theorem box27702_14_gram76_run : box27702_14_gram66_right.bind (run row27702Orientation.signs 7 0xa6b565b365b143b150b1b041b031) = box27702_14_gram76_run0 :=
  box27702_14_gram76_run0_eq

private def box27702_14_gram76_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram76_run0 0 0 3 11 (-100747463544934) false).map Grid.toRows)
private def box27702_14_gram76_left : Option (Grid 12) := box27702_14_gram76_leftRows.map Grid.ofRows
private theorem box27702_14_gram76_left_eq : splitChild? row27702Orientation.signs box27702_14_gram76_run0 0 0 3 11 (-100747463544934) false = box27702_14_gram76_left := by decide +kernel

private def box27702_14_gram76_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram76_run0 0 0 3 11 (-100747463544934) true).map Grid.toRows)
private def box27702_14_gram76_right : Option (Grid 12) := box27702_14_gram76_rightRows.map Grid.ofRows
private theorem box27702_14_gram76_right_eq : splitChild? row27702Orientation.signs box27702_14_gram76_run0 0 0 3 11 (-100747463544934) true = box27702_14_gram76_right := by decide +kernel

private def box27702_14_gram77_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram76_left.bind (run row27702Orientation.signs 32 0xb26332102190914092b69083b263809191403210526165b3ba53b26153412160618464b361b38493608354b180914031541086b963b9a9b8a3b8a1b598b391b380b3b493ba5343b150b1b031))).map Grid.toRows)
private def box27702_14_gram77_run0 : Option (Grid 12) := box27702_14_gram77_run0Rows.map Grid.ofRows
private theorem box27702_14_gram77_run0_eq : (box27702_14_gram76_left.bind (run row27702Orientation.signs 32 0xb26332102190914092b69083b263809191403210526165b3ba53b26153412160618464b361b38493608354b180914031541086b963b9a9b8a3b8a1b598b391b380b3b493ba5343b150b1b031)) = box27702_14_gram77_run0 := by decide +kernel

private def box27702_14_gram77_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram77_run0.bind (run row27702Orientation.signs 6 0xb26332102190914092b69083))).map Grid.toRows)
private def box27702_14_gram77_run32 : Option (Grid 12) := box27702_14_gram77_run32Rows.map Grid.ofRows
private theorem box27702_14_gram77_run32_eq : (box27702_14_gram77_run0.bind (run row27702Orientation.signs 6 0xb26332102190914092b69083)) = box27702_14_gram77_run32 := by decide +kernel

private theorem box27702_14_gram77_run : box27702_14_gram76_left.bind (run row27702Orientation.signs 38 0xb26332102190914092b69083b263809191403210526165b3ba53b26153412160618464b361b38493608354b180914031541086b963b9a9b8a3b8a1b598b391b380b3b493ba5343b150b1b031) = box27702_14_gram77_run32 :=
  run_from_eq row27702Orientation.signs 32 6 0xb26332102190914092b69083b263809191403210526165b3ba53b26153412160618464b361b38493608354b180914031541086b963b9a9b8a3b8a1b598b391b380b3b493ba5343b150b1b031 box27702_14_gram77_run0_eq (box27702_14_gram77_run32_eq)

private def box27702_14_gram77_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram77_run32 0 0 1 11 (97247831094554) false).map Grid.toRows)
private def box27702_14_gram77_left : Option (Grid 12) := box27702_14_gram77_leftRows.map Grid.ofRows
private theorem box27702_14_gram77_left_eq : splitChild? row27702Orientation.signs box27702_14_gram77_run32 0 0 1 11 (97247831094554) false = box27702_14_gram77_left := by decide +kernel

private def box27702_14_gram77_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram77_run32 0 0 1 11 (97247831094554) true).map Grid.toRows)
private def box27702_14_gram77_right : Option (Grid 12) := box27702_14_gram77_rightRows.map Grid.ofRows
private theorem box27702_14_gram77_right_eq : splitChild? row27702Orientation.signs box27702_14_gram77_run32 0 0 1 11 (97247831094554) true = box27702_14_gram77_right := by decide +kernel

private def box27702_14_gram78_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram77_left.bind (run row27702Orientation.signs 17 0xb42042a7b263a263a653a25352b1534132b021b0a4b8b26354b1a2b1b03132b021b0))).map Grid.toRows)
private def box27702_14_gram78_run0 : Option (Grid 12) := box27702_14_gram78_run0Rows.map Grid.ofRows
private theorem box27702_14_gram78_run0_eq : (box27702_14_gram77_left.bind (run row27702Orientation.signs 17 0xb42042a7b263a263a653a25352b1534132b021b0a4b8b26354b1a2b1b03132b021b0)) = box27702_14_gram78_run0 := by decide +kernel

private theorem box27702_14_gram78_run : box27702_14_gram77_left.bind (run row27702Orientation.signs 17 0xb42042a7b263a263a653a25352b1534132b021b0a4b8b26354b1a2b1b03132b021b0) = box27702_14_gram78_run0 :=
  box27702_14_gram78_run0_eq

def box27702_14_gram78 : Tree 12 := .close 17 0xb42042a7b263a263a653a25352b1534132b021b0a4b8b26354b1a2b1b03132b021b0
private theorem box27702_14_gram78_checked : box27702_14_gram78.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram77_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram78_run (by decide +kernel)

private def box27702_14_gram79_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram77_right.bind (run row27702Orientation.signs 28 0xa274a263a653a472a63265b1a291a981a681534154b042b032b021b0a4b892b6a1b581b4618491b361b3b26384b140b1b041b431b03132b0))).map Grid.toRows)
private def box27702_14_gram79_run0 : Option (Grid 12) := box27702_14_gram79_run0Rows.map Grid.ofRows
private theorem box27702_14_gram79_run0_eq : (box27702_14_gram77_right.bind (run row27702Orientation.signs 28 0xa274a263a653a472a63265b1a291a981a681534154b042b032b021b0a4b892b6a1b581b4618491b361b3b26384b140b1b041b431b03132b0)) = box27702_14_gram79_run0 := by decide +kernel

private theorem box27702_14_gram79_run : box27702_14_gram77_right.bind (run row27702Orientation.signs 28 0xa274a263a653a472a63265b1a291a981a681534154b042b032b021b0a4b892b6a1b581b4618491b361b3b26384b140b1b041b431b03132b0) = box27702_14_gram79_run0 :=
  box27702_14_gram79_run0_eq

def box27702_14_gram79 : Tree 12 := .close 28 0xa274a263a653a472a63265b1a291a981a681534154b042b032b021b0a4b892b6a1b581b4618491b361b3b26384b140b1b041b431b03132b0
private theorem box27702_14_gram79_checked : box27702_14_gram79.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram77_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram79_run (by decide +kernel)

def box27702_14_gram77 : Tree 12 := .split 38 0xb26332102190914092b69083b263809191403210526165b3ba53b26153412160618464b361b38493608354b180914031541086b963b9a9b8a3b8a1b598b391b380b3b493ba5343b150b1b031 1 11 (97247831094554) box27702_14_gram78 box27702_14_gram79
private theorem box27702_14_gram77_checked : box27702_14_gram77.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram76_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram77_run box27702_14_gram77_left_eq box27702_14_gram77_right_eq box27702_14_gram78_checked box27702_14_gram79_checked

private def box27702_14_gram80_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram76_right.bind (run row27702Orientation.signs 9 0x549061b384939083809163b998b391b380b3))).map Grid.toRows)
private def box27702_14_gram80_run0 : Option (Grid 12) := box27702_14_gram80_run0Rows.map Grid.ofRows
private theorem box27702_14_gram80_run0_eq : (box27702_14_gram76_right.bind (run row27702Orientation.signs 9 0x549061b384939083809163b998b391b380b3)) = box27702_14_gram80_run0 := by decide +kernel

private theorem box27702_14_gram80_run : box27702_14_gram76_right.bind (run row27702Orientation.signs 9 0x549061b384939083809163b998b391b380b3) = box27702_14_gram80_run0 :=
  box27702_14_gram80_run0_eq

private def box27702_14_gram80_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram80_run0 0 0 1 11 (97247831094554) false).map Grid.toRows)
private def box27702_14_gram80_left : Option (Grid 12) := box27702_14_gram80_leftRows.map Grid.ofRows
private theorem box27702_14_gram80_left_eq : splitChild? row27702Orientation.signs box27702_14_gram80_run0 0 0 1 11 (97247831094554) false = box27702_14_gram80_left := by decide +kernel

private def box27702_14_gram80_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram80_run0 0 0 1 11 (97247831094554) true).map Grid.toRows)
private def box27702_14_gram80_right : Option (Grid 12) := box27702_14_gram80_rightRows.map Grid.ofRows
private theorem box27702_14_gram80_right_eq : splitChild? row27702Orientation.signs box27702_14_gram80_run0 0 0 1 11 (97247831094554) true = box27702_14_gram80_right := by decide +kernel

private def box27702_14_gram81_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram80_left.bind (run row27702Orientation.signs 19 0x21b0b263321021b0b263321021b0b261526121b061b565b353b153418230a0b584b154b1b031))).map Grid.toRows)
private def box27702_14_gram81_run0 : Option (Grid 12) := box27702_14_gram81_run0Rows.map Grid.ofRows
private theorem box27702_14_gram81_run0_eq : (box27702_14_gram80_left.bind (run row27702Orientation.signs 19 0x21b0b263321021b0b263321021b0b261526121b061b565b353b153418230a0b584b154b1b031)) = box27702_14_gram81_run0 := by decide +kernel

private theorem box27702_14_gram81_run : box27702_14_gram80_left.bind (run row27702Orientation.signs 19 0x21b0b263321021b0b263321021b0b261526121b061b565b353b153418230a0b584b154b1b031) = box27702_14_gram81_run0 :=
  box27702_14_gram81_run0_eq

private def box27702_14_gram81_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram81_run0 0 0 3 11 (-95811919990499) false).map Grid.toRows)
private def box27702_14_gram81_left : Option (Grid 12) := box27702_14_gram81_leftRows.map Grid.ofRows
private theorem box27702_14_gram81_left_eq : splitChild? row27702Orientation.signs box27702_14_gram81_run0 0 0 3 11 (-95811919990499) false = box27702_14_gram81_left := by decide +kernel

private def box27702_14_gram81_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27702Orientation.signs box27702_14_gram81_run0 0 0 3 11 (-95811919990499) true).map Grid.toRows)
private def box27702_14_gram81_right : Option (Grid 12) := box27702_14_gram81_rightRows.map Grid.ofRows
private theorem box27702_14_gram81_right_eq : splitChild? row27702Orientation.signs box27702_14_gram81_run0 0 0 3 11 (-95811919990499) true = box27702_14_gram81_right := by decide +kernel

private def box27702_14_gram82_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram81_left.bind (run row27702Orientation.signs 32 0xa074a054a0b370b240b2ba72a472b742b04254b1a2b1b78142b021b0b490b240b420a4b842a7a2958493908352b1b261403121b0a9b8a4b8a3b892b6a1b5ba8598b395b385b361b380b3b49384938563b263ba5353b143b1b0313210))).map Grid.toRows)
private def box27702_14_gram82_run0 : Option (Grid 12) := box27702_14_gram82_run0Rows.map Grid.ofRows
private theorem box27702_14_gram82_run0_eq : (box27702_14_gram81_left.bind (run row27702Orientation.signs 32 0xa074a054a0b370b240b2ba72a472b742b04254b1a2b1b78142b021b0b490b240b420a4b842a7a2958493908352b1b261403121b0a9b8a4b8a3b892b6a1b5ba8598b395b385b361b380b3b49384938563b263ba5353b143b1b0313210)) = box27702_14_gram82_run0 := by decide +kernel

private def box27702_14_gram82_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram82_run0.bind (run row27702Orientation.signs 14 0xa074a054a0b370b240b2ba72a472b742b04254b1a2b1b78142b021b0))).map Grid.toRows)
private def box27702_14_gram82_run32 : Option (Grid 12) := box27702_14_gram82_run32Rows.map Grid.ofRows
private theorem box27702_14_gram82_run32_eq : (box27702_14_gram82_run0.bind (run row27702Orientation.signs 14 0xa074a054a0b370b240b2ba72a472b742b04254b1a2b1b78142b021b0)) = box27702_14_gram82_run32 := by decide +kernel

private theorem box27702_14_gram82_run : box27702_14_gram81_left.bind (run row27702Orientation.signs 46 0xa074a054a0b370b240b2ba72a472b742b04254b1a2b1b78142b021b0b490b240b420a4b842a7a2958493908352b1b261403121b0a9b8a4b8a3b892b6a1b5ba8598b395b385b361b380b3b49384938563b263ba5353b143b1b0313210) = box27702_14_gram82_run32 :=
  run_from_eq row27702Orientation.signs 32 14 0xa074a054a0b370b240b2ba72a472b742b04254b1a2b1b78142b021b0b490b240b420a4b842a7a2958493908352b1b261403121b0a9b8a4b8a3b892b6a1b5ba8598b395b385b361b380b3b49384938563b263ba5353b143b1b0313210 box27702_14_gram82_run0_eq (box27702_14_gram82_run32_eq)

def box27702_14_gram82 : Tree 12 := .close 46 0xa074a054a0b370b240b2ba72a472b742b04254b1a2b1b78142b021b0b490b240b420a4b842a7a2958493908352b1b261403121b0a9b8a4b8a3b892b6a1b5ba8598b395b385b361b380b3b49384938563b263ba5353b143b1b0313210
private theorem box27702_14_gram82_checked : box27702_14_gram82.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram81_left = true :=
  Tree.checkToFrom_close_eq box27702_14_gram82_run (by decide +kernel)

private def box27702_14_gram83_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram81_right.bind (run row27702Orientation.signs 32 0xa074a05470b240b2a082a4727062b742b042804284b154b1a2b182b18241842142b021b0b240b720b420a4b842a784936083ba53a472a281b261a261826142b021b086b9a4b8a3b8a1b5ba8598b386b385b381b361b380b38563b263a65353b150b1b0313210))).map Grid.toRows)
private def box27702_14_gram83_run0 : Option (Grid 12) := box27702_14_gram83_run0Rows.map Grid.ofRows
private theorem box27702_14_gram83_run0_eq : (box27702_14_gram81_right.bind (run row27702Orientation.signs 32 0xa074a05470b240b2a082a4727062b742b042804284b154b1a2b182b18241842142b021b0b240b720b420a4b842a784936083ba53a472a281b261a261826142b021b086b9a4b8a3b8a1b5ba8598b386b385b381b361b380b38563b263a65353b150b1b0313210)) = box27702_14_gram83_run0 := by decide +kernel

private def box27702_14_gram83_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram83_run0.bind (run row27702Orientation.signs 19 0xa074a05470b240b2a082a4727062b742b042804284b154b1a2b182b18241842142b021b0b240))).map Grid.toRows)
private def box27702_14_gram83_run32 : Option (Grid 12) := box27702_14_gram83_run32Rows.map Grid.ofRows
private theorem box27702_14_gram83_run32_eq : (box27702_14_gram83_run0.bind (run row27702Orientation.signs 19 0xa074a05470b240b2a082a4727062b742b042804284b154b1a2b182b18241842142b021b0b240)) = box27702_14_gram83_run32 := by decide +kernel

private theorem box27702_14_gram83_run : box27702_14_gram81_right.bind (run row27702Orientation.signs 51 0xa074a05470b240b2a082a4727062b742b042804284b154b1a2b182b18241842142b021b0b240b720b420a4b842a784936083ba53a472a281b261a261826142b021b086b9a4b8a3b8a1b5ba8598b386b385b381b361b380b38563b263a65353b150b1b0313210) = box27702_14_gram83_run32 :=
  run_from_eq row27702Orientation.signs 32 19 0xa074a05470b240b2a082a4727062b742b042804284b154b1a2b182b18241842142b021b0b240b720b420a4b842a784936083ba53a472a281b261a261826142b021b086b9a4b8a3b8a1b5ba8598b386b385b381b361b380b38563b263a65353b150b1b0313210 box27702_14_gram83_run0_eq (box27702_14_gram83_run32_eq)

def box27702_14_gram83 : Tree 12 := .close 51 0xa074a05470b240b2a082a4727062b742b042804284b154b1a2b182b18241842142b021b0b240b720b420a4b842a784936083ba53a472a281b261a261826142b021b086b9a4b8a3b8a1b5ba8598b386b385b381b361b380b38563b263a65353b150b1b0313210
private theorem box27702_14_gram83_checked : box27702_14_gram83.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram81_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram83_run (by decide +kernel)

def box27702_14_gram81 : Tree 12 := .split 19 0x21b0b263321021b0b263321021b0b261526121b061b565b353b153418230a0b584b154b1b031 3 11 (-95811919990499) box27702_14_gram82 box27702_14_gram83
private theorem box27702_14_gram81_checked : box27702_14_gram81.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram80_left = true :=
  Tree.checkToFrom_split_eq box27702_14_gram81_run box27702_14_gram81_left_eq box27702_14_gram81_right_eq box27702_14_gram82_checked box27702_14_gram83_checked

private def box27702_14_gram84_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram80_right.bind (run row27702Orientation.signs 32 0xa074a054a0b370b240b2ba72a472b742b042a2b142b021b0b240b42042a7b263a263a653a2b1b26132b021b0321065b3ba53b261534121b0a4b8ba5354b1b261534121b0a3b8a1b5a0b5618464b361b3b493849384b154b143b1ba81b781b041b031))).map Grid.toRows)
private def box27702_14_gram84_run0 : Option (Grid 12) := box27702_14_gram84_run0Rows.map Grid.ofRows
private theorem box27702_14_gram84_run0_eq : (box27702_14_gram80_right.bind (run row27702Orientation.signs 32 0xa074a054a0b370b240b2ba72a472b742b042a2b142b021b0b240b42042a7b263a263a653a2b1b26132b021b0321065b3ba53b261534121b0a4b8ba5354b1b261534121b0a3b8a1b5a0b5618464b361b3b493849384b154b143b1ba81b781b041b031)) = box27702_14_gram84_run0 := by decide +kernel

private def box27702_14_gram84_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27702_14_gram84_run0.bind (run row27702Orientation.signs 17 0xa074a054a0b370b240b2ba72a472b742b042a2b142b021b0b240b42042a7b263a263))).map Grid.toRows)
private def box27702_14_gram84_run32 : Option (Grid 12) := box27702_14_gram84_run32Rows.map Grid.ofRows
private theorem box27702_14_gram84_run32_eq : (box27702_14_gram84_run0.bind (run row27702Orientation.signs 17 0xa074a054a0b370b240b2ba72a472b742b042a2b142b021b0b240b42042a7b263a263)) = box27702_14_gram84_run32 := by decide +kernel

private theorem box27702_14_gram84_run : box27702_14_gram80_right.bind (run row27702Orientation.signs 49 0xa074a054a0b370b240b2ba72a472b742b042a2b142b021b0b240b42042a7b263a263a653a2b1b26132b021b0321065b3ba53b261534121b0a4b8ba5354b1b261534121b0a3b8a1b5a0b5618464b361b3b493849384b154b143b1ba81b781b041b031) = box27702_14_gram84_run32 :=
  run_from_eq row27702Orientation.signs 32 17 0xa074a054a0b370b240b2ba72a472b742b042a2b142b021b0b240b42042a7b263a263a653a2b1b26132b021b0321065b3ba53b261534121b0a4b8ba5354b1b261534121b0a3b8a1b5a0b5618464b361b3b493849384b154b143b1ba81b781b041b031 box27702_14_gram84_run0_eq (box27702_14_gram84_run32_eq)

def box27702_14_gram84 : Tree 12 := .close 49 0xa074a054a0b370b240b2ba72a472b742b042a2b142b021b0b240b42042a7b263a263a653a2b1b26132b021b0321065b3ba53b261534121b0a4b8ba5354b1b261534121b0a3b8a1b5a0b5618464b361b3b493849384b154b143b1ba81b781b041b031
private theorem box27702_14_gram84_checked : box27702_14_gram84.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram80_right = true :=
  Tree.checkToFrom_close_eq box27702_14_gram84_run (by decide +kernel)

def box27702_14_gram80 : Tree 12 := .split 9 0x549061b384939083809163b998b391b380b3 1 11 (97247831094554) box27702_14_gram81 box27702_14_gram84
private theorem box27702_14_gram80_checked : box27702_14_gram80.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram76_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram80_run box27702_14_gram80_left_eq box27702_14_gram80_right_eq box27702_14_gram81_checked box27702_14_gram84_checked

def box27702_14_gram76 : Tree 12 := .split 7 0xa6b565b365b143b150b1b041b031 3 11 (-100747463544934) box27702_14_gram77 box27702_14_gram80
private theorem box27702_14_gram76_checked : box27702_14_gram76.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram66_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram76_run box27702_14_gram76_left_eq box27702_14_gram76_right_eq box27702_14_gram77_checked box27702_14_gram80_checked

def box27702_14_gram66 : Tree 12 := .split 6 0x618461b3849363b998b364b3 1 11 (87466478403719) box27702_14_gram67 box27702_14_gram76
theorem box27702_14_gram66_checked : box27702_14_gram66.checkToFrom row27702Orientation.signs (fun _ => false) box27702_14_gram56_right = true :=
  Tree.checkToFrom_split_eq box27702_14_gram66_run box27702_14_gram66_left_eq box27702_14_gram66_right_eq box27702_14_gram67_checked box27702_14_gram76_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
