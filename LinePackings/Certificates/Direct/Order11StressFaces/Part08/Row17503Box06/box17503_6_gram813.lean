module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box06.Bounds

/-! # Gram checks for row 17503 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_6_gram813_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram812_left.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram813_run0 : Option (Grid 11) := box17503_6_gram813_run0Rows.map Grid.ofRows
private theorem box17503_6_gram813_run0_eq : (box17503_6_gram812_left.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram813_run0 := by decide +kernel

private theorem box17503_6_gram813_run : box17503_6_gram812_left.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram813_run0 :=
  box17503_6_gram813_run0_eq

private def box17503_6_gram813_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram813_run0 0 0 1 10 (120908491555488) false).map Grid.toRows)
private def box17503_6_gram813_left : Option (Grid 11) := box17503_6_gram813_leftRows.map Grid.ofRows
private theorem box17503_6_gram813_left_eq : splitChild? row17503Orientation.signs box17503_6_gram813_run0 0 0 1 10 (120908491555488) false = box17503_6_gram813_left := by decide +kernel

private def box17503_6_gram813_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram813_run0 0 0 1 10 (120908491555488) true).map Grid.toRows)
private def box17503_6_gram813_right : Option (Grid 11) := box17503_6_gram813_rightRows.map Grid.ofRows
private theorem box17503_6_gram813_right_eq : splitChild? row17503Orientation.signs box17503_6_gram813_run0 0 0 1 10 (120908491555488) true = box17503_6_gram813_right := by decide +kernel

private def box17503_6_gram814_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram813_left.bind (run row17503Orientation.signs 1 0xa371))).map Grid.toRows)
private def box17503_6_gram814_run0 : Option (Grid 11) := box17503_6_gram814_run0Rows.map Grid.ofRows
private theorem box17503_6_gram814_run0_eq : (box17503_6_gram813_left.bind (run row17503Orientation.signs 1 0xa371)) = box17503_6_gram814_run0 := by decide +kernel

private theorem box17503_6_gram814_run : box17503_6_gram813_left.bind (run row17503Orientation.signs 1 0xa371) = box17503_6_gram814_run0 :=
  box17503_6_gram814_run0_eq

private def box17503_6_gram814_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram814_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram814_left : Option (Grid 11) := box17503_6_gram814_leftRows.map Grid.ofRows
private theorem box17503_6_gram814_left_eq : splitChild? row17503Orientation.signs box17503_6_gram814_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram814_left := by decide +kernel

private def box17503_6_gram814_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram814_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram814_right : Option (Grid 11) := box17503_6_gram814_rightRows.map Grid.ofRows
private theorem box17503_6_gram814_right_eq : splitChild? row17503Orientation.signs box17503_6_gram814_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram814_right := by decide +kernel

private theorem box17503_6_gram815_run : box17503_6_gram814_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram814_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram814_left

private def box17503_6_gram815_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram814_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram815_left : Option (Grid 11) := box17503_6_gram815_leftRows.map Grid.ofRows
private theorem box17503_6_gram815_left_eq : splitChild? row17503Orientation.signs box17503_6_gram814_left 0 0 1 8 (123295766157314) false = box17503_6_gram815_left := by decide +kernel

private def box17503_6_gram815_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram814_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram815_right : Option (Grid 11) := box17503_6_gram815_rightRows.map Grid.ofRows
private theorem box17503_6_gram815_right_eq : splitChild? row17503Orientation.signs box17503_6_gram814_left 0 0 1 8 (123295766157314) true = box17503_6_gram815_right := by decide +kernel

private def box17503_6_gram816_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram815_left.bind (run row17503Orientation.signs 8 0x904151a891845183408184a053a887a384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram816_run0 : Option (Grid 11) := box17503_6_gram816_run0Rows.map Grid.ofRows
private theorem box17503_6_gram816_run0_eq : (box17503_6_gram815_left.bind (run row17503Orientation.signs 8 0x904151a891845183408184a053a887a384a1a381a0818031)) = box17503_6_gram816_run0 := by decide +kernel

private def box17503_6_gram816_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram816_run0.bind (run row17503Orientation.signs 4 0x904151a891845183))).map Grid.toRows)
private def box17503_6_gram816_run8 : Option (Grid 11) := box17503_6_gram816_run8Rows.map Grid.ofRows
private theorem box17503_6_gram816_run8_eq : (box17503_6_gram816_run0.bind (run row17503Orientation.signs 4 0x904151a891845183)) = box17503_6_gram816_run8 := by decide +kernel

private theorem box17503_6_gram816_run : box17503_6_gram815_left.bind (run row17503Orientation.signs 12 0x904151a891845183408184a053a887a384a1a381a0818031) = box17503_6_gram816_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x904151a891845183408184a053a887a384a1a381a0818031 box17503_6_gram816_run0_eq (box17503_6_gram816_run8_eq)

private def box17503_6_gram816_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram816_run8 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram816_left : Option (Grid 11) := box17503_6_gram816_leftRows.map Grid.ofRows
private theorem box17503_6_gram816_left_eq : splitChild? row17503Orientation.signs box17503_6_gram816_run8 0 0 1 10 (108188775249349) false = box17503_6_gram816_left := by decide +kernel

private def box17503_6_gram816_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram816_run8 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram816_right : Option (Grid 11) := box17503_6_gram816_rightRows.map Grid.ofRows
private theorem box17503_6_gram816_right_eq : splitChild? row17503Orientation.signs box17503_6_gram816_run8 0 0 1 10 (108188775249349) true = box17503_6_gram816_right := by decide +kernel

private def box17503_6_gram817_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram816_left.bind (run row17503Orientation.signs 2 0x817387a1))).map Grid.toRows)
private def box17503_6_gram817_run0 : Option (Grid 11) := box17503_6_gram817_run0Rows.map Grid.ofRows
private theorem box17503_6_gram817_run0_eq : (box17503_6_gram816_left.bind (run row17503Orientation.signs 2 0x817387a1)) = box17503_6_gram817_run0 := by decide +kernel

private theorem box17503_6_gram817_run : box17503_6_gram816_left.bind (run row17503Orientation.signs 2 0x817387a1) = box17503_6_gram817_run0 :=
  box17503_6_gram817_run0_eq

def box17503_6_gram817 : Tree 11 := .close 2 0x817387a1
private theorem box17503_6_gram817_checked : box17503_6_gram817.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram816_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram817_run (by decide +kernel)

private def box17503_6_gram818_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram816_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98184a021a0958050a8a087a2859184908487a1408184a082a0a28587a350a282a1a381a251a041))).map Grid.toRows)
private def box17503_6_gram818_run0 : Option (Grid 11) := box17503_6_gram818_run0Rows.map Grid.ofRows
private theorem box17503_6_gram818_run0_eq : (box17503_6_gram816_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98184a021a0958050a8a087a2859184908487a1408184a082a0a28587a350a282a1a381a251a041)) = box17503_6_gram818_run0 := by decide +kernel

private def box17503_6_gram818_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram818_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98184a021a0958050a8a087a2859184908487a1408184a0))).map Grid.toRows)
private def box17503_6_gram818_run8 : Option (Grid 11) := box17503_6_gram818_run8Rows.map Grid.ofRows
private theorem box17503_6_gram818_run8_eq : (box17503_6_gram818_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98184a021a0958050a8a087a2859184908487a1408184a0)) = box17503_6_gram818_run8 := by decide +kernel

private def box17503_6_gram818_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram818_run8.bind (run row17503Orientation.signs 7 0x8094905292a1a98184a021a09580))).map Grid.toRows)
private def box17503_6_gram818_run16 : Option (Grid 11) := box17503_6_gram818_run16Rows.map Grid.ofRows
private theorem box17503_6_gram818_run16_eq : (box17503_6_gram818_run8.bind (run row17503Orientation.signs 7 0x8094905292a1a98184a021a09580)) = box17503_6_gram818_run16 := by decide +kernel

private theorem box17503_6_gram818_run : box17503_6_gram816_right.bind (run row17503Orientation.signs 23 0x8094905292a1a98184a021a0958050a8a087a2859184908487a1408184a082a0a28587a350a282a1a381a251a041) = box17503_6_gram818_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x8094905292a1a98184a021a0958050a8a087a2859184908487a1408184a082a0a28587a350a282a1a381a251a041 box17503_6_gram818_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x8094905292a1a98184a021a0958050a8a087a2859184908487a1408184a0 box17503_6_gram818_run8_eq (box17503_6_gram818_run16_eq))

def box17503_6_gram818 : Tree 11 := .close 23 0x8094905292a1a98184a021a0958050a8a087a2859184908487a1408184a082a0a28587a350a282a1a381a251a041
private theorem box17503_6_gram818_checked : box17503_6_gram818.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram816_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram818_run (by decide +kernel)

def box17503_6_gram816 : Tree 11 := .split 12 0x904151a891845183408184a053a887a384a1a381a0818031 1 10 (108188775249349) box17503_6_gram817 box17503_6_gram818
private theorem box17503_6_gram816_checked : box17503_6_gram816.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram815_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram816_run box17503_6_gram816_left_eq box17503_6_gram816_right_eq box17503_6_gram817_checked box17503_6_gram818_checked

private def box17503_6_gram819_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram815_right.bind (run row17503Orientation.signs 8 0x408184a05183a081408153a8a08384a1a3818031))).map Grid.toRows)
private def box17503_6_gram819_run0 : Option (Grid 11) := box17503_6_gram819_run0Rows.map Grid.ofRows
private theorem box17503_6_gram819_run0_eq : (box17503_6_gram815_right.bind (run row17503Orientation.signs 8 0x408184a05183a081408153a8a08384a1a3818031)) = box17503_6_gram819_run0 := by decide +kernel

private def box17503_6_gram819_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram819_run0.bind (run row17503Orientation.signs 2 0x408184a0))).map Grid.toRows)
private def box17503_6_gram819_run8 : Option (Grid 11) := box17503_6_gram819_run8Rows.map Grid.ofRows
private theorem box17503_6_gram819_run8_eq : (box17503_6_gram819_run0.bind (run row17503Orientation.signs 2 0x408184a0)) = box17503_6_gram819_run8 := by decide +kernel

private theorem box17503_6_gram819_run : box17503_6_gram815_right.bind (run row17503Orientation.signs 10 0x408184a05183a081408153a8a08384a1a3818031) = box17503_6_gram819_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x408184a05183a081408153a8a08384a1a3818031 box17503_6_gram819_run0_eq (box17503_6_gram819_run8_eq)

private def box17503_6_gram819_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram819_run8 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram819_left : Option (Grid 11) := box17503_6_gram819_leftRows.map Grid.ofRows
private theorem box17503_6_gram819_left_eq : splitChild? row17503Orientation.signs box17503_6_gram819_run8 0 0 1 10 (108188775249349) false = box17503_6_gram819_left := by decide +kernel

private def box17503_6_gram819_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram819_run8 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram819_right : Option (Grid 11) := box17503_6_gram819_rightRows.map Grid.ofRows
private theorem box17503_6_gram819_right_eq : splitChild? row17503Orientation.signs box17503_6_gram819_run8 0 0 1 10 (108188775249349) true = box17503_6_gram819_right := by decide +kernel

private def box17503_6_gram820_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram819_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a251904175a851a887a3a381a081))).map Grid.toRows)
private def box17503_6_gram820_run0 : Option (Grid 11) := box17503_6_gram820_run0Rows.map Grid.ofRows
private theorem box17503_6_gram820_run0_eq : (box17503_6_gram819_left.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a251904175a851a887a3a381a081)) = box17503_6_gram820_run0 := by decide +kernel

private def box17503_6_gram820_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram820_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a1))).map Grid.toRows)
private def box17503_6_gram820_run8 : Option (Grid 11) := box17503_6_gram820_run8Rows.map Grid.ofRows
private theorem box17503_6_gram820_run8_eq : (box17503_6_gram820_run0.bind (run row17503Orientation.signs 8 0xa21021a99276a28572859184978184a082a0a980a08787a1)) = box17503_6_gram820_run8 := by decide +kernel

private def box17503_6_gram820_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram820_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a285))).map Grid.toRows)
private def box17503_6_gram820_run16 : Option (Grid 11) := box17503_6_gram820_run16Rows.map Grid.ofRows
private theorem box17503_6_gram820_run16_eq : (box17503_6_gram820_run8.bind (run row17503Orientation.signs 4 0xa21021a99276a285)) = box17503_6_gram820_run16 := by decide +kernel

private theorem box17503_6_gram820_run : box17503_6_gram819_left.bind (run row17503Orientation.signs 20 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a251904175a851a887a3a381a081) = box17503_6_gram820_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a251904175a851a887a3a381a081 box17503_6_gram820_run0_eq (run_from_eq row17503Orientation.signs 8 4 0xa21021a99276a28572859184978184a082a0a980a08787a1 box17503_6_gram820_run8_eq (box17503_6_gram820_run16_eq))

def box17503_6_gram820 : Tree 11 := .close 20 0xa21021a99276a28572859184978184a082a0a980a08787a175a1a251904175a851a887a3a381a081
private theorem box17503_6_gram820_checked : box17503_6_gram820.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram819_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram820_run (by decide +kernel)

private def box17503_6_gram821_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram819_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a082a0a087918487a175a154a14081a25184a075a851a887a384a1a381a371a041))).map Grid.toRows)
private def box17503_6_gram821_run0 : Option (Grid 11) := box17503_6_gram821_run0Rows.map Grid.ofRows
private theorem box17503_6_gram821_run0_eq : (box17503_6_gram819_right.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a082a0a087918487a175a154a14081a25184a075a851a887a384a1a381a371a041)) = box17503_6_gram821_run0 := by decide +kernel

private def box17503_6_gram821_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram821_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a082a0a087918487a175a154a14081a251))).map Grid.toRows)
private def box17503_6_gram821_run8 : Option (Grid 11) := box17503_6_gram821_run8Rows.map Grid.ofRows
private theorem box17503_6_gram821_run8_eq : (box17503_6_gram821_run0.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a082a0a087918487a175a154a14081a251)) = box17503_6_gram821_run8 := by decide +kernel

private def box17503_6_gram821_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram821_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a0))).map Grid.toRows)
private def box17503_6_gram821_run16 : Option (Grid 11) := box17503_6_gram821_run16Rows.map Grid.ofRows
private theorem box17503_6_gram821_run16_eq : (box17503_6_gram821_run8.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a0)) = box17503_6_gram821_run16 := by decide +kernel

private def box17503_6_gram821_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram821_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a28572859084a974))).map Grid.toRows)
private def box17503_6_gram821_run24 : Option (Grid 11) := box17503_6_gram821_run24Rows.map Grid.ofRows
private theorem box17503_6_gram821_run24_eq : (box17503_6_gram821_run16.bind (run row17503Orientation.signs 8 0x905295a192a1a92121a021a99276a28572859084a974)) = box17503_6_gram821_run24 := by decide +kernel

private def box17503_6_gram821_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram821_run24.bind (run row17503Orientation.signs 3 0x905295a192a1))).map Grid.toRows)
private def box17503_6_gram821_run32 : Option (Grid 11) := box17503_6_gram821_run32Rows.map Grid.ofRows
private theorem box17503_6_gram821_run32_eq : (box17503_6_gram821_run24.bind (run row17503Orientation.signs 3 0x905295a192a1)) = box17503_6_gram821_run32 := by decide +kernel

private theorem box17503_6_gram821_run : box17503_6_gram819_right.bind (run row17503Orientation.signs 35 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a082a0a087918487a175a154a14081a25184a075a851a887a384a1a381a371a041) = box17503_6_gram821_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a082a0a087918487a175a154a14081a25184a075a851a887a384a1a381a371a041 box17503_6_gram821_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a082a0a087918487a175a154a14081a251 box17503_6_gram821_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a0 box17503_6_gram821_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x905295a192a1a92121a021a99276a28572859084a974 box17503_6_gram821_run24_eq (box17503_6_gram821_run32_eq))))

def box17503_6_gram821 : Tree 11 := .close 35 0x905295a192a1a92121a021a99276a28572859084a97474a1978182a050a8a2857451904184a082a0a087918487a175a154a14081a25184a075a851a887a384a1a381a371a041
private theorem box17503_6_gram821_checked : box17503_6_gram821.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram819_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram821_run (by decide +kernel)

def box17503_6_gram819 : Tree 11 := .split 10 0x408184a05183a081408153a8a08384a1a3818031 1 10 (108188775249349) box17503_6_gram820 box17503_6_gram821
private theorem box17503_6_gram819_checked : box17503_6_gram819.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram815_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram819_run box17503_6_gram819_left_eq box17503_6_gram819_right_eq box17503_6_gram820_checked box17503_6_gram821_checked

def box17503_6_gram815 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram816 box17503_6_gram819
private theorem box17503_6_gram815_checked : box17503_6_gram815.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram814_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram815_run box17503_6_gram815_left_eq box17503_6_gram815_right_eq box17503_6_gram816_checked box17503_6_gram819_checked

private def box17503_6_gram822_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram814_right.bind (run row17503Orientation.signs 3 0x53a8a083a381))).map Grid.toRows)
private def box17503_6_gram822_run0 : Option (Grid 11) := box17503_6_gram822_run0Rows.map Grid.ofRows
private theorem box17503_6_gram822_run0_eq : (box17503_6_gram814_right.bind (run row17503Orientation.signs 3 0x53a8a083a381)) = box17503_6_gram822_run0 := by decide +kernel

private theorem box17503_6_gram822_run : box17503_6_gram814_right.bind (run row17503Orientation.signs 3 0x53a8a083a381) = box17503_6_gram822_run0 :=
  box17503_6_gram822_run0_eq

private def box17503_6_gram822_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram822_run0 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram822_left : Option (Grid 11) := box17503_6_gram822_leftRows.map Grid.ofRows
private theorem box17503_6_gram822_left_eq : splitChild? row17503Orientation.signs box17503_6_gram822_run0 0 0 1 8 (123295766157314) false = box17503_6_gram822_left := by decide +kernel

private def box17503_6_gram822_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram822_run0 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram822_right : Option (Grid 11) := box17503_6_gram822_rightRows.map Grid.ofRows
private theorem box17503_6_gram822_right_eq : splitChild? row17503Orientation.signs box17503_6_gram822_run0 0 0 1 8 (123295766157314) true = box17503_6_gram822_right := by decide +kernel

private def box17503_6_gram823_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram822_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_6_gram823_run0 : Option (Grid 11) := box17503_6_gram823_run0Rows.map Grid.ofRows
private theorem box17503_6_gram823_run0_eq : (box17503_6_gram822_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_6_gram823_run0 := by decide +kernel

private theorem box17503_6_gram823_run : box17503_6_gram822_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_6_gram823_run0 :=
  box17503_6_gram823_run0_eq

def box17503_6_gram823 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_6_gram823_checked : box17503_6_gram823.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram822_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram823_run (by decide +kernel)

private def box17503_6_gram824_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram822_right.bind (run row17503Orientation.signs 8 0x9031938175a851a8918487a3518384a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram824_run0 : Option (Grid 11) := box17503_6_gram824_run0Rows.map Grid.ofRows
private theorem box17503_6_gram824_run0_eq : (box17503_6_gram822_right.bind (run row17503Orientation.signs 8 0x9031938175a851a8918487a3518384a1a381a0818031)) = box17503_6_gram824_run0 := by decide +kernel

private def box17503_6_gram824_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram824_run0.bind (run row17503Orientation.signs 3 0x9031938175a8))).map Grid.toRows)
private def box17503_6_gram824_run8 : Option (Grid 11) := box17503_6_gram824_run8Rows.map Grid.ofRows
private theorem box17503_6_gram824_run8_eq : (box17503_6_gram824_run0.bind (run row17503Orientation.signs 3 0x9031938175a8)) = box17503_6_gram824_run8 := by decide +kernel

private theorem box17503_6_gram824_run : box17503_6_gram822_right.bind (run row17503Orientation.signs 11 0x9031938175a851a8918487a3518384a1a381a0818031) = box17503_6_gram824_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x9031938175a851a8918487a3518384a1a381a0818031 box17503_6_gram824_run0_eq (box17503_6_gram824_run8_eq)

private def box17503_6_gram824_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram824_run8 0 0 1 10 (108188775249349) false).map Grid.toRows)
private def box17503_6_gram824_left : Option (Grid 11) := box17503_6_gram824_leftRows.map Grid.ofRows
private theorem box17503_6_gram824_left_eq : splitChild? row17503Orientation.signs box17503_6_gram824_run8 0 0 1 10 (108188775249349) false = box17503_6_gram824_left := by decide +kernel

private def box17503_6_gram824_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram824_run8 0 0 1 10 (108188775249349) true).map Grid.toRows)
private def box17503_6_gram824_right : Option (Grid 11) := box17503_6_gram824_rightRows.map Grid.ofRows
private theorem box17503_6_gram824_right_eq : splitChild? row17503Orientation.signs box17503_6_gram824_run8 0 0 1 10 (108188775249349) true = box17503_6_gram824_right := by decide +kernel

private def box17503_6_gram825_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram824_left.bind (run row17503Orientation.signs 8 0x521021a9518750879276a28572859184a97471837083817387a175a174a197817481873184a082a071a851a850a8a08787a575a140a1a081a251))).map Grid.toRows)
private def box17503_6_gram825_run0 : Option (Grid 11) := box17503_6_gram825_run0Rows.map Grid.ofRows
private theorem box17503_6_gram825_run0_eq : (box17503_6_gram824_left.bind (run row17503Orientation.signs 8 0x521021a9518750879276a28572859184a97471837083817387a175a174a197817481873184a082a071a851a850a8a08787a575a140a1a081a251)) = box17503_6_gram825_run0 := by decide +kernel

private def box17503_6_gram825_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram825_run0.bind (run row17503Orientation.signs 8 0x521021a9518750879276a28572859184a97471837083817387a175a174a197817481873184a082a071a8))).map Grid.toRows)
private def box17503_6_gram825_run8 : Option (Grid 11) := box17503_6_gram825_run8Rows.map Grid.ofRows
private theorem box17503_6_gram825_run8_eq : (box17503_6_gram825_run0.bind (run row17503Orientation.signs 8 0x521021a9518750879276a28572859184a97471837083817387a175a174a197817481873184a082a071a8)) = box17503_6_gram825_run8 := by decide +kernel

private def box17503_6_gram825_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram825_run8.bind (run row17503Orientation.signs 8 0x521021a9518750879276a28572859184a97471837083817387a1))).map Grid.toRows)
private def box17503_6_gram825_run16 : Option (Grid 11) := box17503_6_gram825_run16Rows.map Grid.ofRows
private theorem box17503_6_gram825_run16_eq : (box17503_6_gram825_run8.bind (run row17503Orientation.signs 8 0x521021a9518750879276a28572859184a97471837083817387a1)) = box17503_6_gram825_run16 := by decide +kernel

private def box17503_6_gram825_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram825_run16.bind (run row17503Orientation.signs 5 0x521021a9518750879276))).map Grid.toRows)
private def box17503_6_gram825_run24 : Option (Grid 11) := box17503_6_gram825_run24Rows.map Grid.ofRows
private theorem box17503_6_gram825_run24_eq : (box17503_6_gram825_run16.bind (run row17503Orientation.signs 5 0x521021a9518750879276)) = box17503_6_gram825_run24 := by decide +kernel

private theorem box17503_6_gram825_run : box17503_6_gram824_left.bind (run row17503Orientation.signs 29 0x521021a9518750879276a28572859184a97471837083817387a175a174a197817481873184a082a071a851a850a8a08787a575a140a1a081a251) = box17503_6_gram825_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x521021a9518750879276a28572859184a97471837083817387a175a174a197817481873184a082a071a851a850a8a08787a575a140a1a081a251 box17503_6_gram825_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x521021a9518750879276a28572859184a97471837083817387a175a174a197817481873184a082a071a8 box17503_6_gram825_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x521021a9518750879276a28572859184a97471837083817387a1 box17503_6_gram825_run16_eq (box17503_6_gram825_run24_eq)))

def box17503_6_gram825 : Tree 11 := .close 29 0x521021a9518750879276a28572859184a97471837083817387a175a174a197817481873184a082a071a851a850a8a08787a575a140a1a081a251
private theorem box17503_6_gram825_checked : box17503_6_gram825.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram824_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram825_run (by decide +kernel)

private def box17503_6_gram826_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram824_right.bind (run row17503Orientation.signs 8 0x72969285728575a1978182a0958075a850a8a087a28591849084718387a1408184a082a087a384a140a1a381a251a041))).map Grid.toRows)
private def box17503_6_gram826_run0 : Option (Grid 11) := box17503_6_gram826_run0Rows.map Grid.ofRows
private theorem box17503_6_gram826_run0_eq : (box17503_6_gram824_right.bind (run row17503Orientation.signs 8 0x72969285728575a1978182a0958075a850a8a087a28591849084718387a1408184a082a087a384a140a1a381a251a041)) = box17503_6_gram826_run0 := by decide +kernel

private def box17503_6_gram826_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram826_run0.bind (run row17503Orientation.signs 8 0x72969285728575a1978182a0958075a850a8a087a28591849084718387a14081))).map Grid.toRows)
private def box17503_6_gram826_run8 : Option (Grid 11) := box17503_6_gram826_run8Rows.map Grid.ofRows
private theorem box17503_6_gram826_run8_eq : (box17503_6_gram826_run0.bind (run row17503Orientation.signs 8 0x72969285728575a1978182a0958075a850a8a087a28591849084718387a14081)) = box17503_6_gram826_run8 := by decide +kernel

private def box17503_6_gram826_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram826_run8.bind (run row17503Orientation.signs 8 0x72969285728575a1978182a0958075a8))).map Grid.toRows)
private def box17503_6_gram826_run16 : Option (Grid 11) := box17503_6_gram826_run16Rows.map Grid.ofRows
private theorem box17503_6_gram826_run16_eq : (box17503_6_gram826_run8.bind (run row17503Orientation.signs 8 0x72969285728575a1978182a0958075a8)) = box17503_6_gram826_run16 := by decide +kernel

private theorem box17503_6_gram826_run : box17503_6_gram824_right.bind (run row17503Orientation.signs 24 0x72969285728575a1978182a0958075a850a8a087a28591849084718387a1408184a082a087a384a140a1a381a251a041) = box17503_6_gram826_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x72969285728575a1978182a0958075a850a8a087a28591849084718387a1408184a082a087a384a140a1a381a251a041 box17503_6_gram826_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x72969285728575a1978182a0958075a850a8a087a28591849084718387a14081 box17503_6_gram826_run8_eq (box17503_6_gram826_run16_eq))

def box17503_6_gram826 : Tree 11 := .close 24 0x72969285728575a1978182a0958075a850a8a087a28591849084718387a1408184a082a087a384a140a1a381a251a041
private theorem box17503_6_gram826_checked : box17503_6_gram826.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram824_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram826_run (by decide +kernel)

def box17503_6_gram824 : Tree 11 := .split 11 0x9031938175a851a8918487a3518384a1a381a0818031 1 10 (108188775249349) box17503_6_gram825 box17503_6_gram826
private theorem box17503_6_gram824_checked : box17503_6_gram824.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram822_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram824_run box17503_6_gram824_left_eq box17503_6_gram824_right_eq box17503_6_gram825_checked box17503_6_gram826_checked

def box17503_6_gram822 : Tree 11 := .split 3 0x53a8a083a381 1 8 (123295766157314) box17503_6_gram823 box17503_6_gram824
private theorem box17503_6_gram822_checked : box17503_6_gram822.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram814_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram822_run box17503_6_gram822_left_eq box17503_6_gram822_right_eq box17503_6_gram823_checked box17503_6_gram824_checked

def box17503_6_gram814 : Tree 11 := .split 1 0xa371 8 10 (-70029626330935) box17503_6_gram815 box17503_6_gram822
private theorem box17503_6_gram814_checked : box17503_6_gram814.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram813_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram814_run box17503_6_gram814_left_eq box17503_6_gram814_right_eq box17503_6_gram815_checked box17503_6_gram822_checked

private def box17503_6_gram827_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram813_right.bind (run row17503Orientation.signs 2 0x51a4a041))).map Grid.toRows)
private def box17503_6_gram827_run0 : Option (Grid 11) := box17503_6_gram827_run0Rows.map Grid.ofRows
private theorem box17503_6_gram827_run0_eq : (box17503_6_gram813_right.bind (run row17503Orientation.signs 2 0x51a4a041)) = box17503_6_gram827_run0 := by decide +kernel

private theorem box17503_6_gram827_run : box17503_6_gram813_right.bind (run row17503Orientation.signs 2 0x51a4a041) = box17503_6_gram827_run0 :=
  box17503_6_gram827_run0_eq

private def box17503_6_gram827_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram827_run0 0 0 8 10 (-70029626330935) false).map Grid.toRows)
private def box17503_6_gram827_left : Option (Grid 11) := box17503_6_gram827_leftRows.map Grid.ofRows
private theorem box17503_6_gram827_left_eq : splitChild? row17503Orientation.signs box17503_6_gram827_run0 0 0 8 10 (-70029626330935) false = box17503_6_gram827_left := by decide +kernel

private def box17503_6_gram827_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram827_run0 0 0 8 10 (-70029626330935) true).map Grid.toRows)
private def box17503_6_gram827_right : Option (Grid 11) := box17503_6_gram827_rightRows.map Grid.ofRows
private theorem box17503_6_gram827_right_eq : splitChild? row17503Orientation.signs box17503_6_gram827_run0 0 0 8 10 (-70029626330935) true = box17503_6_gram827_right := by decide +kernel

private theorem box17503_6_gram828_run : box17503_6_gram827_left.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram827_left :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram827_left

private def box17503_6_gram828_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram827_left 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram828_left : Option (Grid 11) := box17503_6_gram828_leftRows.map Grid.ofRows
private theorem box17503_6_gram828_left_eq : splitChild? row17503Orientation.signs box17503_6_gram827_left 0 0 1 8 (123295766157314) false = box17503_6_gram828_left := by decide +kernel

private def box17503_6_gram828_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram827_left 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram828_right : Option (Grid 11) := box17503_6_gram828_rightRows.map Grid.ofRows
private theorem box17503_6_gram828_right_eq : splitChild? row17503Orientation.signs box17503_6_gram827_left 0 0 1 8 (123295766157314) true = box17503_6_gram828_right := by decide +kernel

private def box17503_6_gram829_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram828_left.bind (run row17503Orientation.signs 6 0x9041408184a0a08140818031))).map Grid.toRows)
private def box17503_6_gram829_run0 : Option (Grid 11) := box17503_6_gram829_run0Rows.map Grid.ofRows
private theorem box17503_6_gram829_run0_eq : (box17503_6_gram828_left.bind (run row17503Orientation.signs 6 0x9041408184a0a08140818031)) = box17503_6_gram829_run0 := by decide +kernel

private theorem box17503_6_gram829_run : box17503_6_gram828_left.bind (run row17503Orientation.signs 6 0x9041408184a0a08140818031) = box17503_6_gram829_run0 :=
  box17503_6_gram829_run0_eq

private def box17503_6_gram829_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram829_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram829_left : Option (Grid 11) := box17503_6_gram829_leftRows.map Grid.ofRows
private theorem box17503_6_gram829_left_eq : splitChild? row17503Orientation.signs box17503_6_gram829_run0 0 0 1 10 (133628207861626) false = box17503_6_gram829_left := by decide +kernel

private def box17503_6_gram829_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram829_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram829_right : Option (Grid 11) := box17503_6_gram829_rightRows.map Grid.ofRows
private theorem box17503_6_gram829_right_eq : splitChild? row17503Orientation.signs box17503_6_gram829_run0 0 0 1 10 (133628207861626) true = box17503_6_gram829_right := by decide +kernel

private def box17503_6_gram830_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram829_left.bind (run row17503Orientation.signs 8 0x312021a99276a285728575a1a981978182a0a25151879184873184a075a8718387a151a887a3a381a081))).map Grid.toRows)
private def box17503_6_gram830_run0 : Option (Grid 11) := box17503_6_gram830_run0Rows.map Grid.ofRows
private theorem box17503_6_gram830_run0_eq : (box17503_6_gram829_left.bind (run row17503Orientation.signs 8 0x312021a99276a285728575a1a981978182a0a25151879184873184a075a8718387a151a887a3a381a081)) = box17503_6_gram830_run0 := by decide +kernel

private def box17503_6_gram830_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram830_run0.bind (run row17503Orientation.signs 8 0x312021a99276a285728575a1a981978182a0a251518791848731))).map Grid.toRows)
private def box17503_6_gram830_run8 : Option (Grid 11) := box17503_6_gram830_run8Rows.map Grid.ofRows
private theorem box17503_6_gram830_run8_eq : (box17503_6_gram830_run0.bind (run row17503Orientation.signs 8 0x312021a99276a285728575a1a981978182a0a251518791848731)) = box17503_6_gram830_run8 := by decide +kernel

private def box17503_6_gram830_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram830_run8.bind (run row17503Orientation.signs 5 0x312021a99276a2857285))).map Grid.toRows)
private def box17503_6_gram830_run16 : Option (Grid 11) := box17503_6_gram830_run16Rows.map Grid.ofRows
private theorem box17503_6_gram830_run16_eq : (box17503_6_gram830_run8.bind (run row17503Orientation.signs 5 0x312021a99276a2857285)) = box17503_6_gram830_run16 := by decide +kernel

private theorem box17503_6_gram830_run : box17503_6_gram829_left.bind (run row17503Orientation.signs 21 0x312021a99276a285728575a1a981978182a0a25151879184873184a075a8718387a151a887a3a381a081) = box17503_6_gram830_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x312021a99276a285728575a1a981978182a0a25151879184873184a075a8718387a151a887a3a381a081 box17503_6_gram830_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x312021a99276a285728575a1a981978182a0a251518791848731 box17503_6_gram830_run8_eq (box17503_6_gram830_run16_eq))

def box17503_6_gram830 : Tree 11 := .close 21 0x312021a99276a285728575a1a981978182a0a25151879184873184a075a8718387a151a887a3a381a081
private theorem box17503_6_gram830_checked : box17503_6_gram830.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram829_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram830_run (by decide +kernel)

private def box17503_6_gram831_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram829_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_6_gram831_run0 : Option (Grid 11) := box17503_6_gram831_run0Rows.map Grid.ofRows
private theorem box17503_6_gram831_run0_eq : (box17503_6_gram829_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_6_gram831_run0 := by decide +kernel

private theorem box17503_6_gram831_run : box17503_6_gram829_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_6_gram831_run0 :=
  box17503_6_gram831_run0_eq

private def box17503_6_gram831_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram831_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram831_left : Option (Grid 11) := box17503_6_gram831_leftRows.map Grid.ofRows
private theorem box17503_6_gram831_left_eq : splitChild? row17503Orientation.signs box17503_6_gram831_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram831_left := by decide +kernel

private def box17503_6_gram831_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram831_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram831_right : Option (Grid 11) := box17503_6_gram831_rightRows.map Grid.ofRows
private theorem box17503_6_gram831_right_eq : splitChild? row17503Orientation.signs box17503_6_gram831_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram831_right := by decide +kernel

private def box17503_6_gram832_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram831_left.bind (run row17503Orientation.signs 8 0x905292a1a92121a0a92021a9a2859285918490849543906282a0605254a192a1a98193814381a25184a053a851a850a882a59184a381408184a0))).map Grid.toRows)
private def box17503_6_gram832_run0 : Option (Grid 11) := box17503_6_gram832_run0Rows.map Grid.ofRows
private theorem box17503_6_gram832_run0_eq : (box17503_6_gram831_left.bind (run row17503Orientation.signs 8 0x905292a1a92121a0a92021a9a2859285918490849543906282a0605254a192a1a98193814381a25184a053a851a850a882a59184a381408184a0)) = box17503_6_gram832_run0 := by decide +kernel

private def box17503_6_gram832_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram832_run0.bind (run row17503Orientation.signs 8 0x905292a1a92121a0a92021a9a2859285918490849543906282a0605254a192a1a98193814381a25184a0))).map Grid.toRows)
private def box17503_6_gram832_run8 : Option (Grid 11) := box17503_6_gram832_run8Rows.map Grid.ofRows
private theorem box17503_6_gram832_run8_eq : (box17503_6_gram832_run0.bind (run row17503Orientation.signs 8 0x905292a1a92121a0a92021a9a2859285918490849543906282a0605254a192a1a98193814381a25184a0)) = box17503_6_gram832_run8 := by decide +kernel

private def box17503_6_gram832_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram832_run8.bind (run row17503Orientation.signs 8 0x905292a1a92121a0a92021a9a2859285918490849543906282a0))).map Grid.toRows)
private def box17503_6_gram832_run16 : Option (Grid 11) := box17503_6_gram832_run16Rows.map Grid.ofRows
private theorem box17503_6_gram832_run16_eq : (box17503_6_gram832_run8.bind (run row17503Orientation.signs 8 0x905292a1a92121a0a92021a9a2859285918490849543906282a0)) = box17503_6_gram832_run16 := by decide +kernel

private def box17503_6_gram832_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram832_run16.bind (run row17503Orientation.signs 5 0x905292a1a92121a0a920))).map Grid.toRows)
private def box17503_6_gram832_run24 : Option (Grid 11) := box17503_6_gram832_run24Rows.map Grid.ofRows
private theorem box17503_6_gram832_run24_eq : (box17503_6_gram832_run16.bind (run row17503Orientation.signs 5 0x905292a1a92121a0a920)) = box17503_6_gram832_run24 := by decide +kernel

private theorem box17503_6_gram832_run : box17503_6_gram831_left.bind (run row17503Orientation.signs 29 0x905292a1a92121a0a92021a9a2859285918490849543906282a0605254a192a1a98193814381a25184a053a851a850a882a59184a381408184a0) = box17503_6_gram832_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x905292a1a92121a0a92021a9a2859285918490849543906282a0605254a192a1a98193814381a25184a053a851a850a882a59184a381408184a0 box17503_6_gram832_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x905292a1a92121a0a92021a9a2859285918490849543906282a0605254a192a1a98193814381a25184a0 box17503_6_gram832_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x905292a1a92121a0a92021a9a2859285918490849543906282a0 box17503_6_gram832_run16_eq (box17503_6_gram832_run24_eq)))

def box17503_6_gram832 : Tree 11 := .close 29 0x905292a1a92121a0a92021a9a2859285918490849543906282a0605254a192a1a98193814381a25184a053a851a850a882a59184a381408184a0
private theorem box17503_6_gram832_checked : box17503_6_gram832.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram831_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram832_run (by decide +kernel)

private def box17503_6_gram833_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram831_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a2859184954354a1938184a082a0a25053a851a850a89184a3814381a081408184a0))).map Grid.toRows)
private def box17503_6_gram833_run0 : Option (Grid 11) := box17503_6_gram833_run0Rows.map Grid.ofRows
private theorem box17503_6_gram833_run0_eq : (box17503_6_gram831_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a2859184954354a1938184a082a0a25053a851a850a89184a3814381a081408184a0)) = box17503_6_gram833_run0 := by decide +kernel

private def box17503_6_gram833_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram833_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a2859184954354a1938184a082a0a25053a8))).map Grid.toRows)
private def box17503_6_gram833_run8 : Option (Grid 11) := box17503_6_gram833_run8Rows.map Grid.ofRows
private theorem box17503_6_gram833_run8_eq : (box17503_6_gram833_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98121a0a2859184954354a1938184a082a0a25053a8)) = box17503_6_gram833_run8 := by decide +kernel

private def box17503_6_gram833_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram833_run8.bind (run row17503Orientation.signs 6 0x8094905292a1a98121a0a285))).map Grid.toRows)
private def box17503_6_gram833_run16 : Option (Grid 11) := box17503_6_gram833_run16Rows.map Grid.ofRows
private theorem box17503_6_gram833_run16_eq : (box17503_6_gram833_run8.bind (run row17503Orientation.signs 6 0x8094905292a1a98121a0a285)) = box17503_6_gram833_run16 := by decide +kernel

private theorem box17503_6_gram833_run : box17503_6_gram831_right.bind (run row17503Orientation.signs 22 0x8094905292a1a98121a0a2859184954354a1938184a082a0a25053a851a850a89184a3814381a081408184a0) = box17503_6_gram833_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094905292a1a98121a0a2859184954354a1938184a082a0a25053a851a850a89184a3814381a081408184a0 box17503_6_gram833_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094905292a1a98121a0a2859184954354a1938184a082a0a25053a8 box17503_6_gram833_run8_eq (box17503_6_gram833_run16_eq))

def box17503_6_gram833 : Tree 11 := .close 22 0x8094905292a1a98121a0a2859184954354a1938184a082a0a25053a851a850a89184a3814381a081408184a0
private theorem box17503_6_gram833_checked : box17503_6_gram833.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram831_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram833_run (by decide +kernel)

def box17503_6_gram831 : Tree 11 := .split 1 0xa041 8 10 (-82749342637074) box17503_6_gram832 box17503_6_gram833
private theorem box17503_6_gram831_checked : box17503_6_gram831.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram829_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram831_run box17503_6_gram831_left_eq box17503_6_gram831_right_eq box17503_6_gram832_checked box17503_6_gram833_checked

def box17503_6_gram829 : Tree 11 := .split 6 0x9041408184a0a08140818031 1 10 (133628207861626) box17503_6_gram830 box17503_6_gram831
private theorem box17503_6_gram829_checked : box17503_6_gram829.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram828_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram829_run box17503_6_gram829_left_eq box17503_6_gram829_right_eq box17503_6_gram830_checked box17503_6_gram831_checked

private def box17503_6_gram834_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram828_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_6_gram834_run0 : Option (Grid 11) := box17503_6_gram834_run0Rows.map Grid.ofRows
private theorem box17503_6_gram834_run0_eq : (box17503_6_gram828_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_6_gram834_run0 := by decide +kernel

private theorem box17503_6_gram834_run : box17503_6_gram828_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_6_gram834_run0 :=
  box17503_6_gram834_run0_eq

private def box17503_6_gram834_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram834_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram834_left : Option (Grid 11) := box17503_6_gram834_leftRows.map Grid.ofRows
private theorem box17503_6_gram834_left_eq : splitChild? row17503Orientation.signs box17503_6_gram834_run0 0 0 1 10 (133628207861626) false = box17503_6_gram834_left := by decide +kernel

private def box17503_6_gram834_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram834_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram834_right : Option (Grid 11) := box17503_6_gram834_rightRows.map Grid.ofRows
private theorem box17503_6_gram834_right_eq : splitChild? row17503Orientation.signs box17503_6_gram834_run0 0 0 1 10 (133628207861626) true = box17503_6_gram834_right := by decide +kernel

private def box17503_6_gram835_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram834_left.bind (run row17503Orientation.signs 3 0xa25151a8a371))).map Grid.toRows)
private def box17503_6_gram835_run0 : Option (Grid 11) := box17503_6_gram835_run0Rows.map Grid.ofRows
private theorem box17503_6_gram835_run0_eq : (box17503_6_gram834_left.bind (run row17503Orientation.signs 3 0xa25151a8a371)) = box17503_6_gram835_run0 := by decide +kernel

private theorem box17503_6_gram835_run : box17503_6_gram834_left.bind (run row17503Orientation.signs 3 0xa25151a8a371) = box17503_6_gram835_run0 :=
  box17503_6_gram835_run0_eq

private def box17503_6_gram835_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram835_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram835_left : Option (Grid 11) := box17503_6_gram835_leftRows.map Grid.ofRows
private theorem box17503_6_gram835_left_eq : splitChild? row17503Orientation.signs box17503_6_gram835_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram835_left := by decide +kernel

private def box17503_6_gram835_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram835_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram835_right : Option (Grid 11) := box17503_6_gram835_rightRows.map Grid.ofRows
private theorem box17503_6_gram835_right_eq : splitChild? row17503Orientation.signs box17503_6_gram835_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram835_right := by decide +kernel

private def box17503_6_gram836_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram835_left.bind (run row17503Orientation.signs 8 0x72a121a0a28582a042a0a28587a174a17451904182a087a5954375a154a1938143814081a25175a853a851a850a882a5918487a384a1a381a081))).map Grid.toRows)
private def box17503_6_gram836_run0 : Option (Grid 11) := box17503_6_gram836_run0Rows.map Grid.ofRows
private theorem box17503_6_gram836_run0_eq : (box17503_6_gram835_left.bind (run row17503Orientation.signs 8 0x72a121a0a28582a042a0a28587a174a17451904182a087a5954375a154a1938143814081a25175a853a851a850a882a5918487a384a1a381a081)) = box17503_6_gram836_run0 := by decide +kernel

private def box17503_6_gram836_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram836_run0.bind (run row17503Orientation.signs 8 0x72a121a0a28582a042a0a28587a174a17451904182a087a5954375a154a1938143814081a25175a853a8))).map Grid.toRows)
private def box17503_6_gram836_run8 : Option (Grid 11) := box17503_6_gram836_run8Rows.map Grid.ofRows
private theorem box17503_6_gram836_run8_eq : (box17503_6_gram836_run0.bind (run row17503Orientation.signs 8 0x72a121a0a28582a042a0a28587a174a17451904182a087a5954375a154a1938143814081a25175a853a8)) = box17503_6_gram836_run8 := by decide +kernel

private def box17503_6_gram836_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram836_run8.bind (run row17503Orientation.signs 8 0x72a121a0a28582a042a0a28587a174a17451904182a087a59543))).map Grid.toRows)
private def box17503_6_gram836_run16 : Option (Grid 11) := box17503_6_gram836_run16Rows.map Grid.ofRows
private theorem box17503_6_gram836_run16_eq : (box17503_6_gram836_run8.bind (run row17503Orientation.signs 8 0x72a121a0a28582a042a0a28587a174a17451904182a087a59543)) = box17503_6_gram836_run16 := by decide +kernel

private def box17503_6_gram836_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram836_run16.bind (run row17503Orientation.signs 5 0x72a121a0a28582a042a0))).map Grid.toRows)
private def box17503_6_gram836_run24 : Option (Grid 11) := box17503_6_gram836_run24Rows.map Grid.ofRows
private theorem box17503_6_gram836_run24_eq : (box17503_6_gram836_run16.bind (run row17503Orientation.signs 5 0x72a121a0a28582a042a0)) = box17503_6_gram836_run24 := by decide +kernel

private theorem box17503_6_gram836_run : box17503_6_gram835_left.bind (run row17503Orientation.signs 29 0x72a121a0a28582a042a0a28587a174a17451904182a087a5954375a154a1938143814081a25175a853a851a850a882a5918487a384a1a381a081) = box17503_6_gram836_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x72a121a0a28582a042a0a28587a174a17451904182a087a5954375a154a1938143814081a25175a853a851a850a882a5918487a384a1a381a081 box17503_6_gram836_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x72a121a0a28582a042a0a28587a174a17451904182a087a5954375a154a1938143814081a25175a853a8 box17503_6_gram836_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x72a121a0a28582a042a0a28587a174a17451904182a087a59543 box17503_6_gram836_run16_eq (box17503_6_gram836_run24_eq)))

private def box17503_6_gram836_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram836_run24 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram836_left : Option (Grid 11) := box17503_6_gram836_leftRows.map Grid.ofRows
private theorem box17503_6_gram836_left_eq : splitChild? row17503Orientation.signs box17503_6_gram836_run24 0 0 1 8 (135617603363148) false = box17503_6_gram836_left := by decide +kernel

private def box17503_6_gram836_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram836_run24 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram836_right : Option (Grid 11) := box17503_6_gram836_rightRows.map Grid.ofRows
private theorem box17503_6_gram836_right_eq : splitChild? row17503Orientation.signs box17503_6_gram836_run24 0 0 1 8 (135617603363148) true = box17503_6_gram836_right := by decide +kernel

private def box17503_6_gram837_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram836_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692769285954387a184a1978193814381))).map Grid.toRows)
private def box17503_6_gram837_run0 : Option (Grid 11) := box17503_6_gram837_run0Rows.map Grid.ofRows
private theorem box17503_6_gram837_run0_eq : (box17503_6_gram836_left.bind (run row17503Orientation.signs 8 0x429882a742a7729692769285954387a184a1978193814381)) = box17503_6_gram837_run0 := by decide +kernel

private def box17503_6_gram837_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram837_run0.bind (run row17503Orientation.signs 4 0x429882a742a77296))).map Grid.toRows)
private def box17503_6_gram837_run8 : Option (Grid 11) := box17503_6_gram837_run8Rows.map Grid.ofRows
private theorem box17503_6_gram837_run8_eq : (box17503_6_gram837_run0.bind (run row17503Orientation.signs 4 0x429882a742a77296)) = box17503_6_gram837_run8 := by decide +kernel

private theorem box17503_6_gram837_run : box17503_6_gram836_left.bind (run row17503Orientation.signs 12 0x429882a742a7729692769285954387a184a1978193814381) = box17503_6_gram837_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x429882a742a7729692769285954387a184a1978193814381 box17503_6_gram837_run0_eq (box17503_6_gram837_run8_eq)

def box17503_6_gram837 : Tree 11 := .close 12 0x429882a742a7729692769285954387a184a1978193814381
private theorem box17503_6_gram837_checked : box17503_6_gram837.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram836_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram837_run (by decide +kernel)

private def box17503_6_gram838_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram836_right.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09180a9209184908491a2905284a192a1a981a0818031))).map Grid.toRows)
private def box17503_6_gram838_run0 : Option (Grid 11) := box17503_6_gram838_run0Rows.map Grid.ofRows
private theorem box17503_6_gram838_run0_eq : (box17503_6_gram836_right.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09180a9209184908491a2905284a192a1a981a0818031)) = box17503_6_gram838_run0 := by decide +kernel

private def box17503_6_gram838_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram838_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09180a9209184))).map Grid.toRows)
private def box17503_6_gram838_run8 : Option (Grid 11) := box17503_6_gram838_run8Rows.map Grid.ofRows
private theorem box17503_6_gram838_run8_eq : (box17503_6_gram838_run0.bind (run row17503Orientation.signs 8 0x976297a192a1a941a92121a09180a9209184)) = box17503_6_gram838_run8 := by decide +kernel

private def box17503_6_gram838_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram838_run8.bind (run row17503Orientation.signs 1 0x9762))).map Grid.toRows)
private def box17503_6_gram838_run16 : Option (Grid 11) := box17503_6_gram838_run16Rows.map Grid.ofRows
private theorem box17503_6_gram838_run16_eq : (box17503_6_gram838_run8.bind (run row17503Orientation.signs 1 0x9762)) = box17503_6_gram838_run16 := by decide +kernel

private theorem box17503_6_gram838_run : box17503_6_gram836_right.bind (run row17503Orientation.signs 17 0x976297a192a1a941a92121a09180a9209184908491a2905284a192a1a981a0818031) = box17503_6_gram838_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x976297a192a1a941a92121a09180a9209184908491a2905284a192a1a981a0818031 box17503_6_gram838_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x976297a192a1a941a92121a09180a9209184 box17503_6_gram838_run8_eq (box17503_6_gram838_run16_eq))

def box17503_6_gram838 : Tree 11 := .close 17 0x976297a192a1a941a92121a09180a9209184908491a2905284a192a1a981a0818031
private theorem box17503_6_gram838_checked : box17503_6_gram838.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram836_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram838_run (by decide +kernel)

def box17503_6_gram836 : Tree 11 := .split 29 0x72a121a0a28582a042a0a28587a174a17451904182a087a5954375a154a1938143814081a25175a853a851a850a882a5918487a384a1a381a081 1 8 (135617603363148) box17503_6_gram837 box17503_6_gram838
private theorem box17503_6_gram836_checked : box17503_6_gram836.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram835_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram836_run box17503_6_gram836_left_eq box17503_6_gram836_right_eq box17503_6_gram837_checked box17503_6_gram838_checked

private def box17503_6_gram839_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram835_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a285928572859184954397819381438184a082a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081))).map Grid.toRows)
private def box17503_6_gram839_run0 : Option (Grid 11) := box17503_6_gram839_run0Rows.map Grid.ofRows
private theorem box17503_6_gram839_run0_eq : (box17503_6_gram835_right.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a285928572859184954397819381438184a082a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081)) = box17503_6_gram839_run0 := by decide +kernel

private def box17503_6_gram839_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram839_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a285928572859184954397819381438184a082a0a285918487a175a154a182a0))).map Grid.toRows)
private def box17503_6_gram839_run8 : Option (Grid 11) := box17503_6_gram839_run8Rows.map Grid.ofRows
private theorem box17503_6_gram839_run8_eq : (box17503_6_gram839_run0.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a285928572859184954397819381438184a082a0a285918487a175a154a182a0)) = box17503_6_gram839_run8 := by decide +kernel

private def box17503_6_gram839_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram839_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a2859285728591849543978193814381))).map Grid.toRows)
private def box17503_6_gram839_run16 : Option (Grid 11) := box17503_6_gram839_run16Rows.map Grid.ofRows
private theorem box17503_6_gram839_run16_eq : (box17503_6_gram839_run8.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a2859285728591849543978193814381)) = box17503_6_gram839_run16 := by decide +kernel

private def box17503_6_gram839_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram839_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276))).map Grid.toRows)
private def box17503_6_gram839_run24 : Option (Grid 11) := box17503_6_gram839_run24Rows.map Grid.ofRows
private theorem box17503_6_gram839_run24_eq : (box17503_6_gram839_run16.bind (run row17503Orientation.signs 8 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276)) = box17503_6_gram839_run24 := by decide +kernel

private def box17503_6_gram839_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram839_run24.bind (run row17503Orientation.signs 7 0x21a7219772969276a28592859762))).map Grid.toRows)
private def box17503_6_gram839_run32 : Option (Grid 11) := box17503_6_gram839_run32Rows.map Grid.ofRows
private theorem box17503_6_gram839_run32_eq : (box17503_6_gram839_run24.bind (run row17503Orientation.signs 7 0x21a7219772969276a28592859762)) = box17503_6_gram839_run32 := by decide +kernel

private theorem box17503_6_gram839_run : box17503_6_gram835_right.bind (run row17503Orientation.signs 39 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a285928572859184954397819381438184a082a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081) = box17503_6_gram839_run32 :=
  run_from_eq row17503Orientation.signs 8 31 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a285928572859184954397819381438184a082a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081 box17503_6_gram839_run0_eq (run_from_eq row17503Orientation.signs 8 23 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a285928572859184954397819381438184a082a0a285918487a175a154a182a0 box17503_6_gram839_run8_eq (run_from_eq row17503Orientation.signs 8 15 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a2859285728591849543978193814381 box17503_6_gram839_run16_eq (run_from_eq row17503Orientation.signs 8 7 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276 box17503_6_gram839_run24_eq (box17503_6_gram839_run32_eq))))

def box17503_6_gram839 : Tree 11 := .close 39 0x21a7219772969276a2859285976292a172a1a981978182a021a072969276a285928572859184954397819381438184a082a0a285918487a175a154a182a075a853a851a887a384a140a1a381a081
private theorem box17503_6_gram839_checked : box17503_6_gram839.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram835_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram839_run (by decide +kernel)

def box17503_6_gram835 : Tree 11 := .split 3 0xa25151a8a371 8 10 (-82749342637074) box17503_6_gram836 box17503_6_gram839
private theorem box17503_6_gram835_checked : box17503_6_gram835.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram834_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram835_run box17503_6_gram835_left_eq box17503_6_gram835_right_eq box17503_6_gram836_checked box17503_6_gram839_checked

private def box17503_6_gram840_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram834_right.bind (run row17503Orientation.signs 7 0x90319381438191a484a1a371a041))).map Grid.toRows)
private def box17503_6_gram840_run0 : Option (Grid 11) := box17503_6_gram840_run0Rows.map Grid.ofRows
private theorem box17503_6_gram840_run0_eq : (box17503_6_gram834_right.bind (run row17503Orientation.signs 7 0x90319381438191a484a1a371a041)) = box17503_6_gram840_run0 := by decide +kernel

private theorem box17503_6_gram840_run : box17503_6_gram834_right.bind (run row17503Orientation.signs 7 0x90319381438191a484a1a371a041) = box17503_6_gram840_run0 :=
  box17503_6_gram840_run0_eq

private def box17503_6_gram840_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram840_run0 0 0 8 10 (-82749342637074) false).map Grid.toRows)
private def box17503_6_gram840_left : Option (Grid 11) := box17503_6_gram840_leftRows.map Grid.ofRows
private theorem box17503_6_gram840_left_eq : splitChild? row17503Orientation.signs box17503_6_gram840_run0 0 0 8 10 (-82749342637074) false = box17503_6_gram840_left := by decide +kernel

private def box17503_6_gram840_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram840_run0 0 0 8 10 (-82749342637074) true).map Grid.toRows)
private def box17503_6_gram840_right : Option (Grid 11) := box17503_6_gram840_rightRows.map Grid.ofRows
private theorem box17503_6_gram840_right_eq : splitChild? row17503Orientation.signs box17503_6_gram840_run0 0 0 8 10 (-82749342637074) true = box17503_6_gram840_right := by decide +kernel

private def box17503_6_gram841_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram840_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a081))).map Grid.toRows)
private def box17503_6_gram841_run0 : Option (Grid 11) := box17503_6_gram841_run0Rows.map Grid.ofRows
private theorem box17503_6_gram841_run0_eq : (box17503_6_gram840_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a054a1a25153a851a884a1a081)) = box17503_6_gram841_run0 := by decide +kernel

private def box17503_6_gram841_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram841_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_6_gram841_run8 : Option (Grid 11) := box17503_6_gram841_run8Rows.map Grid.ofRows
private theorem box17503_6_gram841_run8_eq : (box17503_6_gram841_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_6_gram841_run8 := by decide +kernel

private theorem box17503_6_gram841_run : box17503_6_gram840_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a054a1a25153a851a884a1a081) = box17503_6_gram841_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a054a1a25153a851a884a1a081 box17503_6_gram841_run0_eq (box17503_6_gram841_run8_eq)

private def box17503_6_gram841_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram841_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram841_left : Option (Grid 11) := box17503_6_gram841_leftRows.map Grid.ofRows
private theorem box17503_6_gram841_left_eq : splitChild? row17503Orientation.signs box17503_6_gram841_run8 0 0 1 8 (135617603363148) false = box17503_6_gram841_left := by decide +kernel

private def box17503_6_gram841_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram841_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram841_right : Option (Grid 11) := box17503_6_gram841_rightRows.map Grid.ofRows
private theorem box17503_6_gram841_right_eq : splitChild? row17503Orientation.signs box17503_6_gram841_run8 0 0 1 8 (135617603363148) true = box17503_6_gram841_right := by decide +kernel

private def box17503_6_gram842_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram841_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a1a081))).map Grid.toRows)
private def box17503_6_gram842_run0 : Option (Grid 11) := box17503_6_gram842_run0Rows.map Grid.ofRows
private theorem box17503_6_gram842_run0_eq : (box17503_6_gram841_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981408121a050a89184954384a1a081)) = box17503_6_gram842_run0 := by decide +kernel

private def box17503_6_gram842_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram842_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1))).map Grid.toRows)
private def box17503_6_gram842_run8 : Option (Grid 11) := box17503_6_gram842_run8Rows.map Grid.ofRows
private theorem box17503_6_gram842_run8_eq : (box17503_6_gram842_run0.bind (run row17503Orientation.signs 4 0x809490a2905292a1)) = box17503_6_gram842_run8 := by decide +kernel

private theorem box17503_6_gram842_run : box17503_6_gram841_left.bind (run row17503Orientation.signs 12 0x809490a2905292a1a981408121a050a89184954384a1a081) = box17503_6_gram842_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x809490a2905292a1a981408121a050a89184954384a1a081 box17503_6_gram842_run0_eq (box17503_6_gram842_run8_eq)

def box17503_6_gram842 : Tree 11 := .close 12 0x809490a2905292a1a981408121a050a89184954384a1a081
private theorem box17503_6_gram842_checked : box17503_6_gram842.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram841_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram842_run (by decide +kernel)

private def box17503_6_gram843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram841_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a091a850a8a9439543a981a38193814381a0818031))).map Grid.toRows)
private def box17503_6_gram843_run0 : Option (Grid 11) := box17503_6_gram843_run0Rows.map Grid.ofRows
private theorem box17503_6_gram843_run0_eq : (box17503_6_gram841_right.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a091a850a8a9439543a981a38193814381a0818031)) = box17503_6_gram843_run0 := by decide +kernel

private def box17503_6_gram843_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram843_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a091a850a8))).map Grid.toRows)
private def box17503_6_gram843_run8 : Option (Grid 11) := box17503_6_gram843_run8Rows.map Grid.ofRows
private theorem box17503_6_gram843_run8_eq : (box17503_6_gram843_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1408121a091a850a8)) = box17503_6_gram843_run8 := by decide +kernel

private theorem box17503_6_gram843_run : box17503_6_gram841_right.bind (run row17503Orientation.signs 16 0x809490a2905292a1408121a091a850a8a9439543a981a38193814381a0818031) = box17503_6_gram843_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a1408121a091a850a8a9439543a981a38193814381a0818031 box17503_6_gram843_run0_eq (box17503_6_gram843_run8_eq)

def box17503_6_gram843 : Tree 11 := .close 16 0x809490a2905292a1408121a091a850a8a9439543a981a38193814381a0818031
private theorem box17503_6_gram843_checked : box17503_6_gram843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram841_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram843_run (by decide +kernel)

def box17503_6_gram841 : Tree 11 := .split 10 0xa28582a0a28582a054a1a25153a851a884a1a081 1 8 (135617603363148) box17503_6_gram842 box17503_6_gram843
private theorem box17503_6_gram841_checked : box17503_6_gram841.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram840_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram841_run box17503_6_gram841_left_eq box17503_6_gram841_right_eq box17503_6_gram842_checked box17503_6_gram843_checked

private def box17503_6_gram844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram840_right.bind (run row17503Orientation.signs 8 0x9062a285928582a0a28582a09543605254a1a25153a851a850a884a1a081))).map Grid.toRows)
private def box17503_6_gram844_run0 : Option (Grid 11) := box17503_6_gram844_run0Rows.map Grid.ofRows
private theorem box17503_6_gram844_run0_eq : (box17503_6_gram840_right.bind (run row17503Orientation.signs 8 0x9062a285928582a0a28582a09543605254a1a25153a851a850a884a1a081)) = box17503_6_gram844_run0 := by decide +kernel

private def box17503_6_gram844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram844_run0.bind (run row17503Orientation.signs 7 0x9062a285928582a0a28582a09543))).map Grid.toRows)
private def box17503_6_gram844_run8 : Option (Grid 11) := box17503_6_gram844_run8Rows.map Grid.ofRows
private theorem box17503_6_gram844_run8_eq : (box17503_6_gram844_run0.bind (run row17503Orientation.signs 7 0x9062a285928582a0a28582a09543)) = box17503_6_gram844_run8 := by decide +kernel

private theorem box17503_6_gram844_run : box17503_6_gram840_right.bind (run row17503Orientation.signs 15 0x9062a285928582a0a28582a09543605254a1a25153a851a850a884a1a081) = box17503_6_gram844_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x9062a285928582a0a28582a09543605254a1a25153a851a850a884a1a081 box17503_6_gram844_run0_eq (box17503_6_gram844_run8_eq)

private def box17503_6_gram844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram844_run8 0 0 1 8 (135617603363148) false).map Grid.toRows)
private def box17503_6_gram844_left : Option (Grid 11) := box17503_6_gram844_leftRows.map Grid.ofRows
private theorem box17503_6_gram844_left_eq : splitChild? row17503Orientation.signs box17503_6_gram844_run8 0 0 1 8 (135617603363148) false = box17503_6_gram844_left := by decide +kernel

private def box17503_6_gram844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram844_run8 0 0 1 8 (135617603363148) true).map Grid.toRows)
private def box17503_6_gram844_right : Option (Grid 11) := box17503_6_gram844_rightRows.map Grid.ofRows
private theorem box17503_6_gram844_right_eq : splitChild? row17503Orientation.signs box17503_6_gram844_run8 0 0 1 8 (135617603363148) true = box17503_6_gram844_right := by decide +kernel

private def box17503_6_gram845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram844_left.bind (run row17503Orientation.signs 8 0x105350929582905292a1a981908182a021a0a92053a850a8928591849084954384a1a38193814381a08140818031))).map Grid.toRows)
private def box17503_6_gram845_run0 : Option (Grid 11) := box17503_6_gram845_run0Rows.map Grid.ofRows
private theorem box17503_6_gram845_run0_eq : (box17503_6_gram844_left.bind (run row17503Orientation.signs 8 0x105350929582905292a1a981908182a021a0a92053a850a8928591849084954384a1a38193814381a08140818031)) = box17503_6_gram845_run0 := by decide +kernel

private def box17503_6_gram845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram845_run0.bind (run row17503Orientation.signs 8 0x105350929582905292a1a981908182a021a0a92053a850a8928591849084))).map Grid.toRows)
private def box17503_6_gram845_run8 : Option (Grid 11) := box17503_6_gram845_run8Rows.map Grid.ofRows
private theorem box17503_6_gram845_run8_eq : (box17503_6_gram845_run0.bind (run row17503Orientation.signs 8 0x105350929582905292a1a981908182a021a0a92053a850a8928591849084)) = box17503_6_gram845_run8 := by decide +kernel

private def box17503_6_gram845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram845_run8.bind (run row17503Orientation.signs 7 0x105350929582905292a1a9819081))).map Grid.toRows)
private def box17503_6_gram845_run16 : Option (Grid 11) := box17503_6_gram845_run16Rows.map Grid.ofRows
private theorem box17503_6_gram845_run16_eq : (box17503_6_gram845_run8.bind (run row17503Orientation.signs 7 0x105350929582905292a1a9819081)) = box17503_6_gram845_run16 := by decide +kernel

private theorem box17503_6_gram845_run : box17503_6_gram844_left.bind (run row17503Orientation.signs 23 0x105350929582905292a1a981908182a021a0a92053a850a8928591849084954384a1a38193814381a08140818031) = box17503_6_gram845_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0x105350929582905292a1a981908182a021a0a92053a850a8928591849084954384a1a38193814381a08140818031 box17503_6_gram845_run0_eq (run_from_eq row17503Orientation.signs 8 7 0x105350929582905292a1a981908182a021a0a92053a850a8928591849084 box17503_6_gram845_run8_eq (box17503_6_gram845_run16_eq))

def box17503_6_gram845 : Tree 11 := .close 23 0x105350929582905292a1a981908182a021a0a92053a850a8928591849084954384a1a38193814381a08140818031
private theorem box17503_6_gram845_checked : box17503_6_gram845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram844_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram845_run (by decide +kernel)

private def box17503_6_gram846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram844_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0918484a1a0818031))).map Grid.toRows)
private def box17503_6_gram846_run0 : Option (Grid 11) := box17503_6_gram846_run0Rows.map Grid.ofRows
private theorem box17503_6_gram846_run0_eq : (box17503_6_gram844_right.bind (run row17503Orientation.signs 8 0x8094905292a1a981408121a0918484a1a0818031)) = box17503_6_gram846_run0 := by decide +kernel

private def box17503_6_gram846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram846_run0.bind (run row17503Orientation.signs 2 0x80949052))).map Grid.toRows)
private def box17503_6_gram846_run8 : Option (Grid 11) := box17503_6_gram846_run8Rows.map Grid.ofRows
private theorem box17503_6_gram846_run8_eq : (box17503_6_gram846_run0.bind (run row17503Orientation.signs 2 0x80949052)) = box17503_6_gram846_run8 := by decide +kernel

private theorem box17503_6_gram846_run : box17503_6_gram844_right.bind (run row17503Orientation.signs 10 0x8094905292a1a981408121a0918484a1a0818031) = box17503_6_gram846_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0x8094905292a1a981408121a0918484a1a0818031 box17503_6_gram846_run0_eq (box17503_6_gram846_run8_eq)

def box17503_6_gram846 : Tree 11 := .close 10 0x8094905292a1a981408121a0918484a1a0818031
private theorem box17503_6_gram846_checked : box17503_6_gram846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram844_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram846_run (by decide +kernel)

def box17503_6_gram844 : Tree 11 := .split 15 0x9062a285928582a0a28582a09543605254a1a25153a851a850a884a1a081 1 8 (135617603363148) box17503_6_gram845 box17503_6_gram846
private theorem box17503_6_gram844_checked : box17503_6_gram844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram840_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram844_run box17503_6_gram844_left_eq box17503_6_gram844_right_eq box17503_6_gram845_checked box17503_6_gram846_checked

def box17503_6_gram840 : Tree 11 := .split 7 0x90319381438191a484a1a371a041 8 10 (-82749342637074) box17503_6_gram841 box17503_6_gram844
private theorem box17503_6_gram840_checked : box17503_6_gram840.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram834_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram840_run box17503_6_gram840_left_eq box17503_6_gram840_right_eq box17503_6_gram841_checked box17503_6_gram844_checked

def box17503_6_gram834 : Tree 11 := .split 1 0x8031 1 10 (133628207861626) box17503_6_gram835 box17503_6_gram840
private theorem box17503_6_gram834_checked : box17503_6_gram834.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram828_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram834_run box17503_6_gram834_left_eq box17503_6_gram834_right_eq box17503_6_gram835_checked box17503_6_gram840_checked

def box17503_6_gram828 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram829 box17503_6_gram834
private theorem box17503_6_gram828_checked : box17503_6_gram828.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram827_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram828_run box17503_6_gram828_left_eq box17503_6_gram828_right_eq box17503_6_gram829_checked box17503_6_gram834_checked

private theorem box17503_6_gram847_run : box17503_6_gram827_right.bind (run row17503Orientation.signs 0 0x0) = box17503_6_gram827_right :=
  run_from_zero row17503Orientation.signs 0 box17503_6_gram827_right

private def box17503_6_gram847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram827_right 0 0 1 8 (123295766157314) false).map Grid.toRows)
private def box17503_6_gram847_left : Option (Grid 11) := box17503_6_gram847_leftRows.map Grid.ofRows
private theorem box17503_6_gram847_left_eq : splitChild? row17503Orientation.signs box17503_6_gram827_right 0 0 1 8 (123295766157314) false = box17503_6_gram847_left := by decide +kernel

private def box17503_6_gram847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram827_right 0 0 1 8 (123295766157314) true).map Grid.toRows)
private def box17503_6_gram847_right : Option (Grid 11) := box17503_6_gram847_rightRows.map Grid.ofRows
private theorem box17503_6_gram847_right_eq : splitChild? row17503Orientation.signs box17503_6_gram827_right 0 0 1 8 (123295766157314) true = box17503_6_gram847_right := by decide +kernel

private def box17503_6_gram848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram847_left.bind (run row17503Orientation.signs 8 0x9381918484a051a851834081904184a053a840a1a381a0818031))).map Grid.toRows)
private def box17503_6_gram848_run0 : Option (Grid 11) := box17503_6_gram848_run0Rows.map Grid.ofRows
private theorem box17503_6_gram848_run0_eq : (box17503_6_gram847_left.bind (run row17503Orientation.signs 8 0x9381918484a051a851834081904184a053a840a1a381a0818031)) = box17503_6_gram848_run0 := by decide +kernel

private def box17503_6_gram848_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram848_run0.bind (run row17503Orientation.signs 5 0x9381918484a051a85183))).map Grid.toRows)
private def box17503_6_gram848_run8 : Option (Grid 11) := box17503_6_gram848_run8Rows.map Grid.ofRows
private theorem box17503_6_gram848_run8_eq : (box17503_6_gram848_run0.bind (run row17503Orientation.signs 5 0x9381918484a051a85183)) = box17503_6_gram848_run8 := by decide +kernel

private theorem box17503_6_gram848_run : box17503_6_gram847_left.bind (run row17503Orientation.signs 13 0x9381918484a051a851834081904184a053a840a1a381a0818031) = box17503_6_gram848_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x9381918484a051a851834081904184a053a840a1a381a0818031 box17503_6_gram848_run0_eq (box17503_6_gram848_run8_eq)

private def box17503_6_gram848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram848_run8 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram848_left : Option (Grid 11) := box17503_6_gram848_leftRows.map Grid.ofRows
private theorem box17503_6_gram848_left_eq : splitChild? row17503Orientation.signs box17503_6_gram848_run8 0 0 1 10 (133628207861626) false = box17503_6_gram848_left := by decide +kernel

private def box17503_6_gram848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram848_run8 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram848_right : Option (Grid 11) := box17503_6_gram848_rightRows.map Grid.ofRows
private theorem box17503_6_gram848_right_eq : splitChild? row17503Orientation.signs box17503_6_gram848_run8 0 0 1 10 (133628207861626) true = box17503_6_gram848_right := by decide +kernel

private def box17503_6_gram849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram848_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285978387a175a1873182a075a851a887a3a981a381a081a251))).map Grid.toRows)
private def box17503_6_gram849_run0 : Option (Grid 11) := box17503_6_gram849_run0Rows.map Grid.ofRows
private theorem box17503_6_gram849_run0_eq : (box17503_6_gram848_left.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285978387a175a1873182a075a851a887a3a981a381a081a251)) = box17503_6_gram849_run0 := by decide +kernel

private def box17503_6_gram849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram849_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285978387a175a18731))).map Grid.toRows)
private def box17503_6_gram849_run8 : Option (Grid 11) := box17503_6_gram849_run8Rows.map Grid.ofRows
private theorem box17503_6_gram849_run8_eq : (box17503_6_gram849_run0.bind (run row17503Orientation.signs 8 0x93212130321021a99276a2857285978387a175a18731)) = box17503_6_gram849_run8 := by decide +kernel

private def box17503_6_gram849_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram849_run8.bind (run row17503Orientation.signs 3 0x932121303210))).map Grid.toRows)
private def box17503_6_gram849_run16 : Option (Grid 11) := box17503_6_gram849_run16Rows.map Grid.ofRows
private theorem box17503_6_gram849_run16_eq : (box17503_6_gram849_run8.bind (run row17503Orientation.signs 3 0x932121303210)) = box17503_6_gram849_run16 := by decide +kernel

private theorem box17503_6_gram849_run : box17503_6_gram848_left.bind (run row17503Orientation.signs 19 0x93212130321021a99276a2857285978387a175a1873182a075a851a887a3a981a381a081a251) = box17503_6_gram849_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x93212130321021a99276a2857285978387a175a1873182a075a851a887a3a981a381a081a251 box17503_6_gram849_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x93212130321021a99276a2857285978387a175a18731 box17503_6_gram849_run8_eq (box17503_6_gram849_run16_eq))

def box17503_6_gram849 : Tree 11 := .close 19 0x93212130321021a99276a2857285978387a175a1873182a075a851a887a3a981a381a081a251
private theorem box17503_6_gram849_checked : box17503_6_gram849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram848_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram849_run (by decide +kernel)

private def box17503_6_gram850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram848_right.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a2859184908484a082a050a8a381a251a041))).map Grid.toRows)
private def box17503_6_gram850_run0 : Option (Grid 11) := box17503_6_gram850_run0Rows.map Grid.ofRows
private theorem box17503_6_gram850_run0_eq : (box17503_6_gram848_right.bind (run row17503Orientation.signs 8 0x80949052923132a021a09580a2859184908484a082a050a8a381a251a041)) = box17503_6_gram850_run0 := by decide +kernel

private def box17503_6_gram850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram850_run0.bind (run row17503Orientation.signs 7 0x80949052923132a021a09580a285))).map Grid.toRows)
private def box17503_6_gram850_run8 : Option (Grid 11) := box17503_6_gram850_run8Rows.map Grid.ofRows
private theorem box17503_6_gram850_run8_eq : (box17503_6_gram850_run0.bind (run row17503Orientation.signs 7 0x80949052923132a021a09580a285)) = box17503_6_gram850_run8 := by decide +kernel

private theorem box17503_6_gram850_run : box17503_6_gram848_right.bind (run row17503Orientation.signs 15 0x80949052923132a021a09580a2859184908484a082a050a8a381a251a041) = box17503_6_gram850_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x80949052923132a021a09580a2859184908484a082a050a8a381a251a041 box17503_6_gram850_run0_eq (box17503_6_gram850_run8_eq)

def box17503_6_gram850 : Tree 11 := .close 15 0x80949052923132a021a09580a2859184908484a082a050a8a381a251a041
private theorem box17503_6_gram850_checked : box17503_6_gram850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram848_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram850_run (by decide +kernel)

def box17503_6_gram848 : Tree 11 := .split 13 0x9381918484a051a851834081904184a053a840a1a381a0818031 1 10 (133628207861626) box17503_6_gram849 box17503_6_gram850
private theorem box17503_6_gram848_checked : box17503_6_gram848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram847_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram848_run box17503_6_gram848_left_eq box17503_6_gram848_right_eq box17503_6_gram849_checked box17503_6_gram850_checked

private def box17503_6_gram851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram847_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031))).map Grid.toRows)
private def box17503_6_gram851_run0 : Option (Grid 11) := box17503_6_gram851_run0Rows.map Grid.ofRows
private theorem box17503_6_gram851_run0_eq : (box17503_6_gram847_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031)) = box17503_6_gram851_run0 := by decide +kernel

private theorem box17503_6_gram851_run : box17503_6_gram847_right.bind (run row17503Orientation.signs 4 0xa081a083a3818031) = box17503_6_gram851_run0 :=
  box17503_6_gram851_run0_eq

private def box17503_6_gram851_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram851_run0 0 0 1 10 (133628207861626) false).map Grid.toRows)
private def box17503_6_gram851_left : Option (Grid 11) := box17503_6_gram851_leftRows.map Grid.ofRows
private theorem box17503_6_gram851_left_eq : splitChild? row17503Orientation.signs box17503_6_gram851_run0 0 0 1 10 (133628207861626) false = box17503_6_gram851_left := by decide +kernel

private def box17503_6_gram851_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram851_run0 0 0 1 10 (133628207861626) true).map Grid.toRows)
private def box17503_6_gram851_right : Option (Grid 11) := box17503_6_gram851_rightRows.map Grid.ofRows
private theorem box17503_6_gram851_right_eq : splitChild? row17503Orientation.signs box17503_6_gram851_run0 0 0 1 10 (133628207861626) true = box17503_6_gram851_right := by decide +kernel

private def box17503_6_gram852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram851_left.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a28592a182a021a0a28582a0a285a98182a09184a251904184a051a884a140a1a081))).map Grid.toRows)
private def box17503_6_gram852_run0 : Option (Grid 11) := box17503_6_gram852_run0Rows.map Grid.ofRows
private theorem box17503_6_gram852_run0_eq : (box17503_6_gram851_left.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a28592a182a021a0a28582a0a285a98182a09184a251904184a051a884a140a1a081)) = box17503_6_gram852_run0 := by decide +kernel

private def box17503_6_gram852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram852_run0.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a28592a182a021a0a28582a0a285a98182a0))).map Grid.toRows)
private def box17503_6_gram852_run8 : Option (Grid 11) := box17503_6_gram852_run8Rows.map Grid.ofRows
private theorem box17503_6_gram852_run8_eq : (box17503_6_gram852_run0.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a28592a182a021a0a28582a0a285a98182a0)) = box17503_6_gram852_run8 := by decide +kernel

private def box17503_6_gram852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram852_run8.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a285))).map Grid.toRows)
private def box17503_6_gram852_run16 : Option (Grid 11) := box17503_6_gram852_run16Rows.map Grid.ofRows
private theorem box17503_6_gram852_run16_eq : (box17503_6_gram852_run8.bind (run row17503Orientation.signs 8 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a285)) = box17503_6_gram852_run16 := by decide +kernel

private def box17503_6_gram852_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram852_run16.bind (run row17503Orientation.signs 7 0x80949062603292a140a1a981a021))).map Grid.toRows)
private def box17503_6_gram852_run24 : Option (Grid 11) := box17503_6_gram852_run24Rows.map Grid.ofRows
private theorem box17503_6_gram852_run24_eq : (box17503_6_gram852_run16.bind (run row17503Orientation.signs 7 0x80949062603292a140a1a981a021)) = box17503_6_gram852_run24 := by decide +kernel

private theorem box17503_6_gram852_run : box17503_6_gram851_left.bind (run row17503Orientation.signs 31 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a28592a182a021a0a28582a0a285a98182a09184a251904184a051a884a140a1a081) = box17503_6_gram852_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a28592a182a021a0a28582a0a285a98182a09184a251904184a051a884a140a1a081 box17503_6_gram852_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a28592a182a021a0a28582a0a285a98182a0 box17503_6_gram852_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a285 box17503_6_gram852_run16_eq (box17503_6_gram852_run24_eq)))

def box17503_6_gram852 : Tree 11 := .close 31 0x80949062603292a140a1a981a021321091a421a4a98242a021a04298a28592a182a021a0a28582a0a285a98182a09184a251904184a051a884a140a1a081
private theorem box17503_6_gram852_checked : box17503_6_gram852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram851_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram852_run (by decide +kernel)

private def box17503_6_gram853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram851_right.bind (run row17503Orientation.signs 8 0x82a042a021a0a28582a0a28582a0a285904182a0a25151a851a4918484a140a1a041))).map Grid.toRows)
private def box17503_6_gram853_run0 : Option (Grid 11) := box17503_6_gram853_run0Rows.map Grid.ofRows
private theorem box17503_6_gram853_run0_eq : (box17503_6_gram851_right.bind (run row17503Orientation.signs 8 0x82a042a021a0a28582a0a28582a0a285904182a0a25151a851a4918484a140a1a041)) = box17503_6_gram853_run0 := by decide +kernel

private def box17503_6_gram853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram853_run0.bind (run row17503Orientation.signs 8 0x82a042a021a0a28582a0a28582a0a2859041))).map Grid.toRows)
private def box17503_6_gram853_run8 : Option (Grid 11) := box17503_6_gram853_run8Rows.map Grid.ofRows
private theorem box17503_6_gram853_run8_eq : (box17503_6_gram853_run0.bind (run row17503Orientation.signs 8 0x82a042a021a0a28582a0a28582a0a2859041)) = box17503_6_gram853_run8 := by decide +kernel

private def box17503_6_gram853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram853_run8.bind (run row17503Orientation.signs 1 0x82a0))).map Grid.toRows)
private def box17503_6_gram853_run16 : Option (Grid 11) := box17503_6_gram853_run16Rows.map Grid.ofRows
private theorem box17503_6_gram853_run16_eq : (box17503_6_gram853_run8.bind (run row17503Orientation.signs 1 0x82a0)) = box17503_6_gram853_run16 := by decide +kernel

private theorem box17503_6_gram853_run : box17503_6_gram851_right.bind (run row17503Orientation.signs 17 0x82a042a021a0a28582a0a28582a0a285904182a0a25151a851a4918484a140a1a041) = box17503_6_gram853_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0x82a042a021a0a28582a0a28582a0a285904182a0a25151a851a4918484a140a1a041 box17503_6_gram853_run0_eq (run_from_eq row17503Orientation.signs 8 1 0x82a042a021a0a28582a0a28582a0a2859041 box17503_6_gram853_run8_eq (box17503_6_gram853_run16_eq))

private def box17503_6_gram853_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram853_run16 0 0 8 10 (-57309910024797) false).map Grid.toRows)
private def box17503_6_gram853_left : Option (Grid 11) := box17503_6_gram853_leftRows.map Grid.ofRows
private theorem box17503_6_gram853_left_eq : splitChild? row17503Orientation.signs box17503_6_gram853_run16 0 0 8 10 (-57309910024797) false = box17503_6_gram853_left := by decide +kernel

private def box17503_6_gram853_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_6_gram853_run16 0 0 8 10 (-57309910024797) true).map Grid.toRows)
private def box17503_6_gram853_right : Option (Grid 11) := box17503_6_gram853_rightRows.map Grid.ofRows
private theorem box17503_6_gram853_right_eq : splitChild? row17503Orientation.signs box17503_6_gram853_run16 0 0 8 10 (-57309910024797) true = box17503_6_gram853_right := by decide +kernel

private def box17503_6_gram854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram853_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981a28591a4829495439243a93242a1a321321053a821a454a1938121a051a850a84298a285918492a1a981a381438184a0))).map Grid.toRows)
private def box17503_6_gram854_run0 : Option (Grid 11) := box17503_6_gram854_run0Rows.map Grid.ofRows
private theorem box17503_6_gram854_run0_eq : (box17503_6_gram853_left.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981a28591a4829495439243a93242a1a321321053a821a454a1938121a051a850a84298a285918492a1a981a381438184a0)) = box17503_6_gram854_run0 := by decide +kernel

private def box17503_6_gram854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram854_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981a28591a4829495439243a93242a1a321321053a821a454a1938121a051a850a8))).map Grid.toRows)
private def box17503_6_gram854_run8 : Option (Grid 11) := box17503_6_gram854_run8Rows.map Grid.ofRows
private theorem box17503_6_gram854_run8_eq : (box17503_6_gram854_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981a28591a4829495439243a93242a1a321321053a821a454a1938121a051a850a8)) = box17503_6_gram854_run8 := by decide +kernel

private def box17503_6_gram854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram854_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981a28591a4829495439243a93242a1a321))).map Grid.toRows)
private def box17503_6_gram854_run16 : Option (Grid 11) := box17503_6_gram854_run16Rows.map Grid.ofRows
private theorem box17503_6_gram854_run16_eq : (box17503_6_gram854_run8.bind (run row17503Orientation.signs 8 0x809490a2905292a1a981a28591a4829495439243a93242a1a321)) = box17503_6_gram854_run16 := by decide +kernel

private def box17503_6_gram854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram854_run16.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981))).map Grid.toRows)
private def box17503_6_gram854_run24 : Option (Grid 11) := box17503_6_gram854_run24Rows.map Grid.ofRows
private theorem box17503_6_gram854_run24_eq : (box17503_6_gram854_run16.bind (run row17503Orientation.signs 5 0x809490a2905292a1a981)) = box17503_6_gram854_run24 := by decide +kernel

private theorem box17503_6_gram854_run : box17503_6_gram853_left.bind (run row17503Orientation.signs 29 0x809490a2905292a1a981a28591a4829495439243a93242a1a321321053a821a454a1938121a051a850a84298a285918492a1a981a381438184a0) = box17503_6_gram854_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x809490a2905292a1a981a28591a4829495439243a93242a1a321321053a821a454a1938121a051a850a84298a285918492a1a981a381438184a0 box17503_6_gram854_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x809490a2905292a1a981a28591a4829495439243a93242a1a321321053a821a454a1938121a051a850a8 box17503_6_gram854_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x809490a2905292a1a981a28591a4829495439243a93242a1a321 box17503_6_gram854_run16_eq (box17503_6_gram854_run24_eq)))

def box17503_6_gram854 : Tree 11 := .close 29 0x809490a2905292a1a981a28591a4829495439243a93242a1a321321053a821a454a1938121a051a850a84298a285918492a1a981a381438184a0
private theorem box17503_6_gram854_checked : box17503_6_gram854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram853_left = true :=
  Tree.checkToFrom_close_eq box17503_6_gram854_run (by decide +kernel)

private def box17503_6_gram855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram853_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981958190819031a921a28591a4a98292a1a981938182a021a051a850a8a285918484a1a08182a0))).map Grid.toRows)
private def box17503_6_gram855_run0 : Option (Grid 11) := box17503_6_gram855_run0Rows.map Grid.ofRows
private theorem box17503_6_gram855_run0_eq : (box17503_6_gram853_right.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981958190819031a921a28591a4a98292a1a981938182a021a051a850a8a285918484a1a08182a0)) = box17503_6_gram855_run0 := by decide +kernel

private def box17503_6_gram855_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram855_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981958190819031a921a28591a4a98292a1a981938182a0))).map Grid.toRows)
private def box17503_6_gram855_run8 : Option (Grid 11) := box17503_6_gram855_run8Rows.map Grid.ofRows
private theorem box17503_6_gram855_run8_eq : (box17503_6_gram855_run0.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981958190819031a921a28591a4a98292a1a981938182a0)) = box17503_6_gram855_run8 := by decide +kernel

private def box17503_6_gram855_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_6_gram855_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981958190819031))).map Grid.toRows)
private def box17503_6_gram855_run16 : Option (Grid 11) := box17503_6_gram855_run16Rows.map Grid.ofRows
private theorem box17503_6_gram855_run16_eq : (box17503_6_gram855_run8.bind (run row17503Orientation.signs 8 0x90a2a092905292a1a981958190819031)) = box17503_6_gram855_run16 := by decide +kernel

private theorem box17503_6_gram855_run : box17503_6_gram853_right.bind (run row17503Orientation.signs 24 0x90a2a092905292a1a981958190819031a921a28591a4a98292a1a981938182a021a051a850a8a285918484a1a08182a0) = box17503_6_gram855_run16 :=
  run_from_eq row17503Orientation.signs 8 16 0x90a2a092905292a1a981958190819031a921a28591a4a98292a1a981938182a021a051a850a8a285918484a1a08182a0 box17503_6_gram855_run0_eq (run_from_eq row17503Orientation.signs 8 8 0x90a2a092905292a1a981958190819031a921a28591a4a98292a1a981938182a0 box17503_6_gram855_run8_eq (box17503_6_gram855_run16_eq))

def box17503_6_gram855 : Tree 11 := .close 24 0x90a2a092905292a1a981958190819031a921a28591a4a98292a1a981938182a021a051a850a8a285918484a1a08182a0
private theorem box17503_6_gram855_checked : box17503_6_gram855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram853_right = true :=
  Tree.checkToFrom_close_eq box17503_6_gram855_run (by decide +kernel)

def box17503_6_gram853 : Tree 11 := .split 17 0x82a042a021a0a28582a0a28582a0a285904182a0a25151a851a4918484a140a1a041 8 10 (-57309910024797) box17503_6_gram854 box17503_6_gram855
private theorem box17503_6_gram853_checked : box17503_6_gram853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram851_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram853_run box17503_6_gram853_left_eq box17503_6_gram853_right_eq box17503_6_gram854_checked box17503_6_gram855_checked

def box17503_6_gram851 : Tree 11 := .split 4 0xa081a083a3818031 1 10 (133628207861626) box17503_6_gram852 box17503_6_gram853
private theorem box17503_6_gram851_checked : box17503_6_gram851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram847_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram851_run box17503_6_gram851_left_eq box17503_6_gram851_right_eq box17503_6_gram852_checked box17503_6_gram853_checked

def box17503_6_gram847 : Tree 11 := .split 0 0x0 1 8 (123295766157314) box17503_6_gram848 box17503_6_gram851
private theorem box17503_6_gram847_checked : box17503_6_gram847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram827_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram847_run box17503_6_gram847_left_eq box17503_6_gram847_right_eq box17503_6_gram848_checked box17503_6_gram851_checked

def box17503_6_gram827 : Tree 11 := .split 2 0x51a4a041 8 10 (-70029626330935) box17503_6_gram828 box17503_6_gram847
private theorem box17503_6_gram827_checked : box17503_6_gram827.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram813_right = true :=
  Tree.checkToFrom_split_eq box17503_6_gram827_run box17503_6_gram827_left_eq box17503_6_gram827_right_eq box17503_6_gram828_checked box17503_6_gram847_checked

def box17503_6_gram813 : Tree 11 := .split 1 0x8031 1 10 (120908491555488) box17503_6_gram814 box17503_6_gram827
theorem box17503_6_gram813_checked : box17503_6_gram813.checkToFrom row17503Orientation.signs (fun _ => false) box17503_6_gram812_left = true :=
  Tree.checkToFrom_split_eq box17503_6_gram813_run box17503_6_gram813_left_eq box17503_6_gram813_right_eq box17503_6_gram814_checked box17503_6_gram827_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
