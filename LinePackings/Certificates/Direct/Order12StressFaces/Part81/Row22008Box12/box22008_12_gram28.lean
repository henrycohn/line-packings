module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part81.Row22008Box12.Bounds

/-! # Gram checks for row 22008 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box22008_12_gram28_run : box22008_12_gram27_left.bind (run row22008Orientation.signs 0 0x0) = box22008_12_gram27_left :=
  run_from_zero row22008Orientation.signs 0 box22008_12_gram27_left

private def box22008_12_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram27_left 0 0 3 11 (-99721014603215) false).map Grid.toRows)
private def box22008_12_gram28_left : Option (Grid 12) := box22008_12_gram28_leftRows.map Grid.ofRows
private theorem box22008_12_gram28_left_eq : splitChild? row22008Orientation.signs box22008_12_gram27_left 0 0 3 11 (-99721014603215) false = box22008_12_gram28_left := by decide +kernel

private def box22008_12_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram27_left 0 0 3 11 (-99721014603215) true).map Grid.toRows)
private def box22008_12_gram28_right : Option (Grid 12) := box22008_12_gram28_rightRows.map Grid.ofRows
private theorem box22008_12_gram28_right_eq : splitChild? row22008Orientation.signs box22008_12_gram27_left 0 0 3 11 (-99721014603215) true = box22008_12_gram28_right := by decide +kernel

private def box22008_12_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram28_left.bind (run row22008Orientation.signs 1 0xb083))).map Grid.toRows)
private def box22008_12_gram29_run0 : Option (Grid 12) := box22008_12_gram29_run0Rows.map Grid.ofRows
private theorem box22008_12_gram29_run0_eq : (box22008_12_gram28_left.bind (run row22008Orientation.signs 1 0xb083)) = box22008_12_gram29_run0 := by decide +kernel

private theorem box22008_12_gram29_run : box22008_12_gram28_left.bind (run row22008Orientation.signs 1 0xb083) = box22008_12_gram29_run0 :=
  box22008_12_gram29_run0_eq

private def box22008_12_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram29_run0 0 0 1 11 (49764393259728) false).map Grid.toRows)
private def box22008_12_gram29_left : Option (Grid 12) := box22008_12_gram29_leftRows.map Grid.ofRows
private theorem box22008_12_gram29_left_eq : splitChild? row22008Orientation.signs box22008_12_gram29_run0 0 0 1 11 (49764393259728) false = box22008_12_gram29_left := by decide +kernel

private def box22008_12_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram29_run0 0 0 1 11 (49764393259728) true).map Grid.toRows)
private def box22008_12_gram29_right : Option (Grid 12) := box22008_12_gram29_rightRows.map Grid.ofRows
private theorem box22008_12_gram29_right_eq : splitChild? row22008Orientation.signs box22008_12_gram29_run0 0 0 1 11 (49764393259728) true = box22008_12_gram29_right := by decide +kernel

private def box22008_12_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram29_left.bind (run row22008Orientation.signs 9 0x7120a2b5a5b170b1a1b8a1b571b554b1b251))).map Grid.toRows)
private def box22008_12_gram30_run0 : Option (Grid 12) := box22008_12_gram30_run0Rows.map Grid.ofRows
private theorem box22008_12_gram30_run0_eq : (box22008_12_gram29_left.bind (run row22008Orientation.signs 9 0x7120a2b5a5b170b1a1b8a1b571b554b1b251)) = box22008_12_gram30_run0 := by decide +kernel

private theorem box22008_12_gram30_run : box22008_12_gram29_left.bind (run row22008Orientation.signs 9 0x7120a2b5a5b170b1a1b8a1b571b554b1b251) = box22008_12_gram30_run0 :=
  box22008_12_gram30_run0_eq

private def box22008_12_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram30_run0 0 0 3 11 (-116461529334236) false).map Grid.toRows)
private def box22008_12_gram30_left : Option (Grid 12) := box22008_12_gram30_leftRows.map Grid.ofRows
private theorem box22008_12_gram30_left_eq : splitChild? row22008Orientation.signs box22008_12_gram30_run0 0 0 3 11 (-116461529334236) false = box22008_12_gram30_left := by decide +kernel

private def box22008_12_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram30_run0 0 0 3 11 (-116461529334236) true).map Grid.toRows)
private def box22008_12_gram30_right : Option (Grid 12) := box22008_12_gram30_rightRows.map Grid.ofRows
private theorem box22008_12_gram30_right_eq : splitChild? row22008Orientation.signs box22008_12_gram30_run0 0 0 3 11 (-116461529334236) true = box22008_12_gram30_right := by decide +kernel

private def box22008_12_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram30_left.bind (run row22008Orientation.signs 32 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b143b140b1b0614351a051603161b094a0a6909460b640a64063a9a1b461a4b4a354a3a04343a2a5b143b1b4a14391a051405194a0a6909460a640321063b9a1b4a253b4a154a15081a0514051b690a690213032102185a1b4b0839083a5b185b1a0b180b1b4a154a150818051a193819391b3a9b8a3b891b898b381b380b3b031))).map Grid.toRows)
private def box22008_12_gram31_run0 : Option (Grid 12) := box22008_12_gram31_run0Rows.map Grid.ofRows
private theorem box22008_12_gram31_run0_eq : (box22008_12_gram30_left.bind (run row22008Orientation.signs 32 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b143b140b1b0614351a051603161b094a0a6909460b640a64063a9a1b461a4b4a354a3a04343a2a5b143b1b4a14391a051405194a0a6909460a640321063b9a1b4a253b4a154a15081a0514051b690a690213032102185a1b4b0839083a5b185b1a0b180b1b4a154a150818051a193819391b3a9b8a3b891b898b381b380b3b031)) = box22008_12_gram31_run0 := by decide +kernel

private def box22008_12_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram31_run0.bind (run row22008Orientation.signs 32 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b143b140b1b0614351a051603161b094a0a6909460b640a64063a9a1b461a4b4a354a3a04343a2a5b143b1b4a14391a051405194a0a6909460a640321063b9a1b4))).map Grid.toRows)
private def box22008_12_gram31_run32 : Option (Grid 12) := box22008_12_gram31_run32Rows.map Grid.ofRows
private theorem box22008_12_gram31_run32_eq : (box22008_12_gram31_run0.bind (run row22008Orientation.signs 32 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b143b140b1b0614351a051603161b094a0a6909460b640a64063a9a1b461a4b4a354a3a04343a2a5b143b1b4a14391a051405194a0a6909460a640321063b9a1b4)) = box22008_12_gram31_run32 := by decide +kernel

private def box22008_12_gram31_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram31_run32.bind (run row22008Orientation.signs 30 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b1))).map Grid.toRows)
private def box22008_12_gram31_run64 : Option (Grid 12) := box22008_12_gram31_run64Rows.map Grid.ofRows
private theorem box22008_12_gram31_run64_eq : (box22008_12_gram31_run32.bind (run row22008Orientation.signs 30 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b1)) = box22008_12_gram31_run64 := by decide +kernel

private theorem box22008_12_gram31_run : box22008_12_gram30_left.bind (run row22008Orientation.signs 94 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b143b140b1b0614351a051603161b094a0a6909460b640a64063a9a1b461a4b4a354a3a04343a2a5b143b1b4a14391a051405194a0a6909460a640321063b9a1b4a253b4a154a15081a0514051b690a690213032102185a1b4b0839083a5b185b1a0b180b1b4a154a150818051a193819391b3a9b8a3b891b898b381b380b3b031) = box22008_12_gram31_run64 :=
  run_from_eq row22008Orientation.signs 32 62 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b143b140b1b0614351a051603161b094a0a6909460b640a64063a9a1b461a4b4a354a3a04343a2a5b143b1b4a14391a051405194a0a6909460a640321063b9a1b4a253b4a154a15081a0514051b690a690213032102185a1b4b0839083a5b185b1a0b180b1b4a154a150818051a193819391b3a9b8a3b891b898b381b380b3b031 box22008_12_gram31_run0_eq (run_from_eq row22008Orientation.signs 32 30 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b143b140b1b0614351a051603161b094a0a6909460b640a64063a9a1b461a4b4a354a3a04343a2a5b143b1b4a14391a051405194a0a6909460a640321063b9a1b4 box22008_12_gram31_run32_eq (box22008_12_gram31_run64_eq))

def box22008_12_gram31 : Tree 12 := .close 94 0xa24040a94296a094a06492a390a3a063a253a24340b1b0614351a051534194a0b690a69094604360a940a640324063a9a1b461a4b4a354a3a043a5b143b140b1b0614351a051603161b094a0a6909460b640a64063a9a1b461a4b4a354a3a04343a2a5b143b1b4a14391a051405194a0a6909460a640321063b9a1b4a253b4a154a15081a0514051b690a690213032102185a1b4b0839083a5b185b1a0b180b1b4a154a150818051a193819391b3a9b8a3b891b898b381b380b3b031
private theorem box22008_12_gram31_checked : box22008_12_gram31.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram30_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram31_run (by decide +kernel)

private def box22008_12_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram30_right.bind (run row22008Orientation.signs 32 0xb064b45343b14351405153415031b690b4a354a3908343a2b052a5b143b180b14391b271805121b0b4a09460b210321053baa1b8547691b371b3a0b38193a2532153b052a5b174b1b4a16581b271a051a541b21053ba73b9a3b8a1b891b898b391b381b371b3b031))).map Grid.toRows)
private def box22008_12_gram32_run0 : Option (Grid 12) := box22008_12_gram32_run0Rows.map Grid.ofRows
private theorem box22008_12_gram32_run0_eq : (box22008_12_gram30_right.bind (run row22008Orientation.signs 32 0xb064b45343b14351405153415031b690b4a354a3908343a2b052a5b143b180b14391b271805121b0b4a09460b210321053baa1b8547691b371b3a0b38193a2532153b052a5b174b1b4a16581b271a051a541b21053ba73b9a3b8a1b891b898b391b381b371b3b031)) = box22008_12_gram32_run0 := by decide +kernel

private def box22008_12_gram32_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram32_run0.bind (run row22008Orientation.signs 20 0xb064b45343b14351405153415031b690b4a354a3908343a2b052a5b143b180b14391b271805121b0))).map Grid.toRows)
private def box22008_12_gram32_run32 : Option (Grid 12) := box22008_12_gram32_run32Rows.map Grid.ofRows
private theorem box22008_12_gram32_run32_eq : (box22008_12_gram32_run0.bind (run row22008Orientation.signs 20 0xb064b45343b14351405153415031b690b4a354a3908343a2b052a5b143b180b14391b271805121b0)) = box22008_12_gram32_run32 := by decide +kernel

private theorem box22008_12_gram32_run : box22008_12_gram30_right.bind (run row22008Orientation.signs 52 0xb064b45343b14351405153415031b690b4a354a3908343a2b052a5b143b180b14391b271805121b0b4a09460b210321053baa1b8547691b371b3a0b38193a2532153b052a5b174b1b4a16581b271a051a541b21053ba73b9a3b8a1b891b898b391b381b371b3b031) = box22008_12_gram32_run32 :=
  run_from_eq row22008Orientation.signs 32 20 0xb064b45343b14351405153415031b690b4a354a3908343a2b052a5b143b180b14391b271805121b0b4a09460b210321053baa1b8547691b371b3a0b38193a2532153b052a5b174b1b4a16581b271a051a541b21053ba73b9a3b8a1b891b898b391b381b371b3b031 box22008_12_gram32_run0_eq (box22008_12_gram32_run32_eq)

def box22008_12_gram32 : Tree 12 := .close 52 0xb064b45343b14351405153415031b690b4a354a3908343a2b052a5b143b180b14391b271805121b0b4a09460b210321053baa1b8547691b371b3a0b38193a2532153b052a5b174b1b4a16581b271a051a541b21053ba73b9a3b8a1b891b898b391b381b371b3b031
private theorem box22008_12_gram32_checked : box22008_12_gram32.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram30_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram32_run (by decide +kernel)

def box22008_12_gram30 : Tree 12 := .split 9 0x7120a2b5a5b170b1a1b8a1b571b554b1b251 3 11 (-116461529334236) box22008_12_gram31 box22008_12_gram32
private theorem box22008_12_gram30_checked : box22008_12_gram30.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram29_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram30_run box22008_12_gram30_left_eq box22008_12_gram30_right_eq box22008_12_gram31_checked box22008_12_gram32_checked

private def box22008_12_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram29_right.bind (run row22008Orientation.signs 1 0xb051))).map Grid.toRows)
private def box22008_12_gram33_run0 : Option (Grid 12) := box22008_12_gram33_run0Rows.map Grid.ofRows
private theorem box22008_12_gram33_run0_eq : (box22008_12_gram29_right.bind (run row22008Orientation.signs 1 0xb051)) = box22008_12_gram33_run0 := by decide +kernel

private theorem box22008_12_gram33_run : box22008_12_gram29_right.bind (run row22008Orientation.signs 1 0xb051) = box22008_12_gram33_run0 :=
  box22008_12_gram33_run0_eq

private def box22008_12_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram33_run0 0 0 3 11 (-116461529334236) false).map Grid.toRows)
private def box22008_12_gram33_left : Option (Grid 12) := box22008_12_gram33_leftRows.map Grid.ofRows
private theorem box22008_12_gram33_left_eq : splitChild? row22008Orientation.signs box22008_12_gram33_run0 0 0 3 11 (-116461529334236) false = box22008_12_gram33_left := by decide +kernel

private def box22008_12_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram33_run0 0 0 3 11 (-116461529334236) true).map Grid.toRows)
private def box22008_12_gram33_right : Option (Grid 12) := box22008_12_gram33_rightRows.map Grid.ofRows
private theorem box22008_12_gram33_right_eq : splitChild? row22008Orientation.signs box22008_12_gram33_run0 0 0 3 11 (-116461529334236) true = box22008_12_gram33_right := by decide +kernel

private def box22008_12_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram33_left.bind (run row22008Orientation.signs 5 0x9183a9b8a3b898b3b083))).map Grid.toRows)
private def box22008_12_gram34_run0 : Option (Grid 12) := box22008_12_gram34_run0Rows.map Grid.ofRows
private theorem box22008_12_gram34_run0_eq : (box22008_12_gram33_left.bind (run row22008Orientation.signs 5 0x9183a9b8a3b898b3b083)) = box22008_12_gram34_run0 := by decide +kernel

private theorem box22008_12_gram34_run : box22008_12_gram33_left.bind (run row22008Orientation.signs 5 0x9183a9b8a3b898b3b083) = box22008_12_gram34_run0 :=
  box22008_12_gram34_run0_eq

private def box22008_12_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram34_run0 0 0 1 11 (60257408760237) false).map Grid.toRows)
private def box22008_12_gram34_left : Option (Grid 12) := box22008_12_gram34_leftRows.map Grid.ofRows
private theorem box22008_12_gram34_left_eq : splitChild? row22008Orientation.signs box22008_12_gram34_run0 0 0 1 11 (60257408760237) false = box22008_12_gram34_left := by decide +kernel

private def box22008_12_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram34_run0 0 0 1 11 (60257408760237) true).map Grid.toRows)
private def box22008_12_gram34_right : Option (Grid 12) := box22008_12_gram34_rightRows.map Grid.ofRows
private theorem box22008_12_gram34_right_eq : splitChild? row22008Orientation.signs box22008_12_gram34_run0 0 0 1 11 (60257408760237) true = box22008_12_gram34_right := by decide +kernel

private def box22008_12_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram34_left.bind (run row22008Orientation.signs 32 0xa094a064a06394a0a6909460a64063a9a06440b1b4a0a690a640a0b140b1b4a0a1b8a193819340b163b991b3a69391b0b4a09083a0b180b1b4a1a1b881b3a0b3a08380b1b051b031))).map Grid.toRows)
private def box22008_12_gram35_run0 : Option (Grid 12) := box22008_12_gram35_run0Rows.map Grid.ofRows
private theorem box22008_12_gram35_run0_eq : (box22008_12_gram34_left.bind (run row22008Orientation.signs 32 0xa094a064a06394a0a6909460a64063a9a06440b1b4a0a690a640a0b140b1b4a0a1b8a193819340b163b991b3a69391b0b4a09083a0b180b1b4a1a1b881b3a0b3a08380b1b051b031)) = box22008_12_gram35_run0 := by decide +kernel

private def box22008_12_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram35_run0.bind (run row22008Orientation.signs 4 0xa094a064a06394a0))).map Grid.toRows)
private def box22008_12_gram35_run32 : Option (Grid 12) := box22008_12_gram35_run32Rows.map Grid.ofRows
private theorem box22008_12_gram35_run32_eq : (box22008_12_gram35_run0.bind (run row22008Orientation.signs 4 0xa094a064a06394a0)) = box22008_12_gram35_run32 := by decide +kernel

private theorem box22008_12_gram35_run : box22008_12_gram34_left.bind (run row22008Orientation.signs 36 0xa094a064a06394a0a6909460a64063a9a06440b1b4a0a690a640a0b140b1b4a0a1b8a193819340b163b991b3a69391b0b4a09083a0b180b1b4a1a1b881b3a0b3a08380b1b051b031) = box22008_12_gram35_run32 :=
  run_from_eq row22008Orientation.signs 32 4 0xa094a064a06394a0a6909460a64063a9a06440b1b4a0a690a640a0b140b1b4a0a1b8a193819340b163b991b3a69391b0b4a09083a0b180b1b4a1a1b881b3a0b3a08380b1b051b031 box22008_12_gram35_run0_eq (box22008_12_gram35_run32_eq)

def box22008_12_gram35 : Tree 12 := .close 36 0xa094a064a06394a0a6909460a64063a9a06440b1b4a0a690a640a0b140b1b4a0a1b8a193819340b163b991b3a69391b0b4a09083a0b180b1b4a1a1b881b3a0b3a08380b1b051b031
private theorem box22008_12_gram35_checked : box22008_12_gram35.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram34_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram35_run (by decide +kernel)

private def box22008_12_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram34_right.bind (run row22008Orientation.signs 4 0x8091a1b891b3b051))).map Grid.toRows)
private def box22008_12_gram36_run0 : Option (Grid 12) := box22008_12_gram36_run0Rows.map Grid.ofRows
private theorem box22008_12_gram36_run0_eq : (box22008_12_gram34_right.bind (run row22008Orientation.signs 4 0x8091a1b891b3b051)) = box22008_12_gram36_run0 := by decide +kernel

private theorem box22008_12_gram36_run : box22008_12_gram34_right.bind (run row22008Orientation.signs 4 0x8091a1b891b3b051) = box22008_12_gram36_run0 :=
  box22008_12_gram36_run0_eq

private def box22008_12_gram36_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram36_run0 0 0 3 11 (-124831786699747) false).map Grid.toRows)
private def box22008_12_gram36_left : Option (Grid 12) := box22008_12_gram36_leftRows.map Grid.ofRows
private theorem box22008_12_gram36_left_eq : splitChild? row22008Orientation.signs box22008_12_gram36_run0 0 0 3 11 (-124831786699747) false = box22008_12_gram36_left := by decide +kernel

private def box22008_12_gram36_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram36_run0 0 0 3 11 (-124831786699747) true).map Grid.toRows)
private def box22008_12_gram36_right : Option (Grid 12) := box22008_12_gram36_rightRows.map Grid.ofRows
private theorem box22008_12_gram36_right_eq : splitChild? row22008Orientation.signs box22008_12_gram36_run0 0 0 3 11 (-124831786699747) true = box22008_12_gram36_right := by decide +kernel

private def box22008_12_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram36_left.bind (run row22008Orientation.signs 32 0xa094a064a690a064a690a064a690a064a690a064a690a064a690a064a690a0b3a064a693a690946063b9a0839083b690a1b8a0b380b381939183b0839083a2738091a9b8a3b898b3a7b391b3b031))).map Grid.toRows)
private def box22008_12_gram37_run0 : Option (Grid 12) := box22008_12_gram37_run0Rows.map Grid.ofRows
private theorem box22008_12_gram37_run0_eq : (box22008_12_gram36_left.bind (run row22008Orientation.signs 32 0xa094a064a690a064a690a064a690a064a690a064a690a064a690a064a690a0b3a064a693a690946063b9a0839083b690a1b8a0b380b381939183b0839083a2738091a9b8a3b898b3a7b391b3b031)) = box22008_12_gram37_run0 := by decide +kernel

private def box22008_12_gram37_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram37_run0.bind (run row22008Orientation.signs 7 0xa094a064a690a064a690a064a690))).map Grid.toRows)
private def box22008_12_gram37_run32 : Option (Grid 12) := box22008_12_gram37_run32Rows.map Grid.ofRows
private theorem box22008_12_gram37_run32_eq : (box22008_12_gram37_run0.bind (run row22008Orientation.signs 7 0xa094a064a690a064a690a064a690)) = box22008_12_gram37_run32 := by decide +kernel

private theorem box22008_12_gram37_run : box22008_12_gram36_left.bind (run row22008Orientation.signs 39 0xa094a064a690a064a690a064a690a064a690a064a690a064a690a064a690a0b3a064a693a690946063b9a0839083b690a1b8a0b380b381939183b0839083a2738091a9b8a3b898b3a7b391b3b031) = box22008_12_gram37_run32 :=
  run_from_eq row22008Orientation.signs 32 7 0xa094a064a690a064a690a064a690a064a690a064a690a064a690a064a690a0b3a064a693a690946063b9a0839083b690a1b8a0b380b381939183b0839083a2738091a9b8a3b898b3a7b391b3b031 box22008_12_gram37_run0_eq (box22008_12_gram37_run32_eq)

private def box22008_12_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram37_run32 0 0 1 11 (65503916510491) false).map Grid.toRows)
private def box22008_12_gram37_left : Option (Grid 12) := box22008_12_gram37_leftRows.map Grid.ofRows
private theorem box22008_12_gram37_left_eq : splitChild? row22008Orientation.signs box22008_12_gram37_run32 0 0 1 11 (65503916510491) false = box22008_12_gram37_left := by decide +kernel

private def box22008_12_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row22008Orientation.signs box22008_12_gram37_run32 0 0 1 11 (65503916510491) true).map Grid.toRows)
private def box22008_12_gram37_right : Option (Grid 12) := box22008_12_gram37_rightRows.map Grid.ofRows
private theorem box22008_12_gram37_right_eq : splitChild? row22008Orientation.signs box22008_12_gram37_run32 0 0 1 11 (65503916510491) true = box22008_12_gram37_right := by decide +kernel

private def box22008_12_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram37_left.bind (run row22008Orientation.signs 23 0x964191b061b094a0b6909460916061a4a06490a340b1b461b06161b0b4a0b690a690a1b861a481b3a0b3b031a690))).map Grid.toRows)
private def box22008_12_gram38_run0 : Option (Grid 12) := box22008_12_gram38_run0Rows.map Grid.ofRows
private theorem box22008_12_gram38_run0_eq : (box22008_12_gram37_left.bind (run row22008Orientation.signs 23 0x964191b061b094a0b6909460916061a4a06490a340b1b461b06161b0b4a0b690a690a1b861a481b3a0b3b031a690)) = box22008_12_gram38_run0 := by decide +kernel

private theorem box22008_12_gram38_run : box22008_12_gram37_left.bind (run row22008Orientation.signs 23 0x964191b061b094a0b6909460916061a4a06490a340b1b461b06161b0b4a0b690a690a1b861a481b3a0b3b031a690) = box22008_12_gram38_run0 :=
  box22008_12_gram38_run0_eq

def box22008_12_gram38 : Tree 12 := .close 23 0x964191b061b094a0b6909460916061a4a06490a340b1b461b06161b0b4a0b690a690a1b861a481b3a0b3b031a690
private theorem box22008_12_gram38_checked : box22008_12_gram38.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram37_left = true :=
  Tree.checkToFrom_close_eq box22008_12_gram38_run (by decide +kernel)

private def box22008_12_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram37_right.bind (run row22008Orientation.signs 32 0x76216190916021307120321071b6219691a461a492a39083a253a5b1b690a69061909460916021303210a1b8219661a4a094a16480b370b392a381939083a253a5b140919461b061b690a69061909460916021303210a1b8219661a4a16480b392a381939083a253a5b1b06161b0b69021303210a1b871b861a4a1b391b380b3215353b1b031a690))).map Grid.toRows)
private def box22008_12_gram39_run0 : Option (Grid 12) := box22008_12_gram39_run0Rows.map Grid.ofRows
private theorem box22008_12_gram39_run0_eq : (box22008_12_gram37_right.bind (run row22008Orientation.signs 32 0x76216190916021307120321071b6219691a461a492a39083a253a5b1b690a69061909460916021303210a1b8219661a4a094a16480b370b392a381939083a253a5b140919461b061b690a69061909460916021303210a1b8219661a4a16480b392a381939083a253a5b1b06161b0b69021303210a1b871b861a4a1b391b380b3215353b1b031a690)) = box22008_12_gram39_run0 := by decide +kernel

private def box22008_12_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram39_run0.bind (run row22008Orientation.signs 32 0x76216190916021307120321071b6219691a461a492a39083a253a5b1b690a69061909460916021303210a1b8219661a4a094a16480b370b392a381939083a253a5b140919461b061))).map Grid.toRows)
private def box22008_12_gram39_run32 : Option (Grid 12) := box22008_12_gram39_run32Rows.map Grid.ofRows
private theorem box22008_12_gram39_run32_eq : (box22008_12_gram39_run0.bind (run row22008Orientation.signs 32 0x76216190916021307120321071b6219691a461a492a39083a253a5b1b690a69061909460916021303210a1b8219661a4a094a16480b370b392a381939083a253a5b140919461b061)) = box22008_12_gram39_run32 := by decide +kernel

private def box22008_12_gram39_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram39_run32.bind (run row22008Orientation.signs 4 0x7621619091602130))).map Grid.toRows)
private def box22008_12_gram39_run64 : Option (Grid 12) := box22008_12_gram39_run64Rows.map Grid.ofRows
private theorem box22008_12_gram39_run64_eq : (box22008_12_gram39_run32.bind (run row22008Orientation.signs 4 0x7621619091602130)) = box22008_12_gram39_run64 := by decide +kernel

private theorem box22008_12_gram39_run : box22008_12_gram37_right.bind (run row22008Orientation.signs 68 0x76216190916021307120321071b6219691a461a492a39083a253a5b1b690a69061909460916021303210a1b8219661a4a094a16480b370b392a381939083a253a5b140919461b061b690a69061909460916021303210a1b8219661a4a16480b392a381939083a253a5b1b06161b0b69021303210a1b871b861a4a1b391b380b3215353b1b031a690) = box22008_12_gram39_run64 :=
  run_from_eq row22008Orientation.signs 32 36 0x76216190916021307120321071b6219691a461a492a39083a253a5b1b690a69061909460916021303210a1b8219661a4a094a16480b370b392a381939083a253a5b140919461b061b690a69061909460916021303210a1b8219661a4a16480b392a381939083a253a5b1b06161b0b69021303210a1b871b861a4a1b391b380b3215353b1b031a690 box22008_12_gram39_run0_eq (run_from_eq row22008Orientation.signs 32 4 0x76216190916021307120321071b6219691a461a492a39083a253a5b1b690a69061909460916021303210a1b8219661a4a094a16480b370b392a381939083a253a5b140919461b061 box22008_12_gram39_run32_eq (box22008_12_gram39_run64_eq))

def box22008_12_gram39 : Tree 12 := .close 68 0x76216190916021307120321071b6219691a461a492a39083a253a5b1b690a69061909460916021303210a1b8219661a4a094a16480b370b392a381939083a253a5b140919461b061b690a69061909460916021303210a1b8219661a4a16480b392a381939083a253a5b1b06161b0b69021303210a1b871b861a4a1b391b380b3215353b1b031a690
private theorem box22008_12_gram39_checked : box22008_12_gram39.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram37_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram39_run (by decide +kernel)

def box22008_12_gram37 : Tree 12 := .split 39 0xa094a064a690a064a690a064a690a064a690a064a690a064a690a064a690a0b3a064a693a690946063b9a0839083b690a1b8a0b380b381939183b0839083a2738091a9b8a3b898b3a7b391b3b031 1 11 (65503916510491) box22008_12_gram38 box22008_12_gram39
private theorem box22008_12_gram37_checked : box22008_12_gram37.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram36_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram37_run box22008_12_gram37_left_eq box22008_12_gram37_right_eq box22008_12_gram38_checked box22008_12_gram39_checked

private def box22008_12_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram36_right.bind (run row22008Orientation.signs 23 0x9064908340b1b4a094a0b4909460a0b380b39083a0b180b140b1b4a1a051b031a9b8a3b8a1b898b3a1b381b3b083))).map Grid.toRows)
private def box22008_12_gram40_run0 : Option (Grid 12) := box22008_12_gram40_run0Rows.map Grid.ofRows
private theorem box22008_12_gram40_run0_eq : (box22008_12_gram36_right.bind (run row22008Orientation.signs 23 0x9064908340b1b4a094a0b4909460a0b380b39083a0b180b140b1b4a1a051b031a9b8a3b8a1b898b3a1b381b3b083)) = box22008_12_gram40_run0 := by decide +kernel

private theorem box22008_12_gram40_run : box22008_12_gram36_right.bind (run row22008Orientation.signs 23 0x9064908340b1b4a094a0b4909460a0b380b39083a0b180b140b1b4a1a051b031a9b8a3b8a1b898b3a1b381b3b083) = box22008_12_gram40_run0 :=
  box22008_12_gram40_run0_eq

def box22008_12_gram40 : Tree 12 := .close 23 0x9064908340b1b4a094a0b4909460a0b380b39083a0b180b140b1b4a1a051b031a9b8a3b8a1b898b3a1b381b3b083
private theorem box22008_12_gram40_checked : box22008_12_gram40.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram36_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram40_run (by decide +kernel)

def box22008_12_gram36 : Tree 12 := .split 4 0x8091a1b891b3b051 3 11 (-124831786699747) box22008_12_gram37 box22008_12_gram40
private theorem box22008_12_gram36_checked : box22008_12_gram36.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram34_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram36_run box22008_12_gram36_left_eq box22008_12_gram36_right_eq box22008_12_gram37_checked box22008_12_gram40_checked

def box22008_12_gram34 : Tree 12 := .split 5 0x9183a9b8a3b898b3b083 1 11 (60257408760237) box22008_12_gram35 box22008_12_gram36
private theorem box22008_12_gram34_checked : box22008_12_gram34.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram33_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram34_run box22008_12_gram34_left_eq box22008_12_gram34_right_eq box22008_12_gram35_checked box22008_12_gram36_checked

private def box22008_12_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram33_right.bind (run row22008Orientation.signs 32 0x80648493804343b140b1b4a094a043a0b490946084baa064b4a390a3a04343b140b1b4a1439143a0b4909460a164a19340b161b0b4a0b690a69091b3a0b39083a0b191b08697a9b380b3a08390838051b031a3b8a1b898b381b3b083))).map Grid.toRows)
private def box22008_12_gram41_run0 : Option (Grid 12) := box22008_12_gram41_run0Rows.map Grid.ofRows
private theorem box22008_12_gram41_run0_eq : (box22008_12_gram33_right.bind (run row22008Orientation.signs 32 0x80648493804343b140b1b4a094a043a0b490946084baa064b4a390a3a04343b140b1b4a1439143a0b4909460a164a19340b161b0b4a0b690a69091b3a0b39083a0b191b08697a9b380b3a08390838051b031a3b8a1b898b381b3b083)) = box22008_12_gram41_run0 := by decide +kernel

private def box22008_12_gram41_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram41_run0.bind (run row22008Orientation.signs 14 0x80648493804343b140b1b4a094a043a0b490946084baa064b4a390a3))).map Grid.toRows)
private def box22008_12_gram41_run32 : Option (Grid 12) := box22008_12_gram41_run32Rows.map Grid.ofRows
private theorem box22008_12_gram41_run32_eq : (box22008_12_gram41_run0.bind (run row22008Orientation.signs 14 0x80648493804343b140b1b4a094a043a0b490946084baa064b4a390a3)) = box22008_12_gram41_run32 := by decide +kernel

private theorem box22008_12_gram41_run : box22008_12_gram33_right.bind (run row22008Orientation.signs 46 0x80648493804343b140b1b4a094a043a0b490946084baa064b4a390a3a04343b140b1b4a1439143a0b4909460a164a19340b161b0b4a0b690a69091b3a0b39083a0b191b08697a9b380b3a08390838051b031a3b8a1b898b381b3b083) = box22008_12_gram41_run32 :=
  run_from_eq row22008Orientation.signs 32 14 0x80648493804343b140b1b4a094a043a0b490946084baa064b4a390a3a04343b140b1b4a1439143a0b4909460a164a19340b161b0b4a0b690a69091b3a0b39083a0b191b08697a9b380b3a08390838051b031a3b8a1b898b381b3b083 box22008_12_gram41_run0_eq (box22008_12_gram41_run32_eq)

def box22008_12_gram41 : Tree 12 := .close 46 0x80648493804343b140b1b4a094a043a0b490946084baa064b4a390a3a04343b140b1b4a1439143a0b4909460a164a19340b161b0b4a0b690a69091b3a0b39083a0b191b08697a9b380b3a08390838051b031a3b8a1b898b381b3b083
private theorem box22008_12_gram41_checked : box22008_12_gram41.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram33_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram41_run (by decide +kernel)

def box22008_12_gram33 : Tree 12 := .split 1 0xb051 3 11 (-116461529334236) box22008_12_gram34 box22008_12_gram41
private theorem box22008_12_gram33_checked : box22008_12_gram33.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram29_right = true :=
  Tree.checkToFrom_split_eq box22008_12_gram33_run box22008_12_gram33_left_eq box22008_12_gram33_right_eq box22008_12_gram34_checked box22008_12_gram41_checked

def box22008_12_gram29 : Tree 12 := .split 1 0xb083 1 11 (49764393259728) box22008_12_gram30 box22008_12_gram33
private theorem box22008_12_gram29_checked : box22008_12_gram29.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram28_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram29_run box22008_12_gram29_left_eq box22008_12_gram29_right_eq box22008_12_gram30_checked box22008_12_gram33_checked

private def box22008_12_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box22008_12_gram28_right.bind (run row22008Orientation.signs 5 0x73b973b8b7a8a79898b3))).map Grid.toRows)
private def box22008_12_gram42_run0 : Option (Grid 12) := box22008_12_gram42_run0Rows.map Grid.ofRows
private theorem box22008_12_gram42_run0_eq : (box22008_12_gram28_right.bind (run row22008Orientation.signs 5 0x73b973b8b7a8a79898b3)) = box22008_12_gram42_run0 := by decide +kernel

private theorem box22008_12_gram42_run : box22008_12_gram28_right.bind (run row22008Orientation.signs 5 0x73b973b8b7a8a79898b3) = box22008_12_gram42_run0 :=
  box22008_12_gram42_run0_eq

def box22008_12_gram42 : Tree 12 := .close 5 0x73b973b8b7a8a79898b3
private theorem box22008_12_gram42_checked : box22008_12_gram42.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram28_right = true :=
  Tree.checkToFrom_close_eq box22008_12_gram42_run (by decide +kernel)

def box22008_12_gram28 : Tree 12 := .split 0 0x0 3 11 (-99721014603215) box22008_12_gram29 box22008_12_gram42
theorem box22008_12_gram28_checked : box22008_12_gram28.checkToFrom row22008Orientation.signs (fun _ => false) box22008_12_gram27_left = true :=
  Tree.checkToFrom_split_eq box22008_12_gram28_run box22008_12_gram28_left_eq box22008_12_gram28_right_eq box22008_12_gram29_checked box22008_12_gram42_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
