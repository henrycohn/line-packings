module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part140.Row30612Box08.Bounds

/-! # Gram checks for row 30612 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box30612_8_gram28_run : box30612_8_gram27_left.bind (run row30612Orientation.signs 0 0x0) = box30612_8_gram27_left :=
  run_from_zero row30612Orientation.signs 0 box30612_8_gram27_left

private def box30612_8_gram28_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram27_left 0 0 8 10 (-104660670382451) false).map Grid.toRows)
private def box30612_8_gram28_left : Option (Grid 12) := box30612_8_gram28_leftRows.map Grid.ofRows
private theorem box30612_8_gram28_left_eq : splitChild? row30612Orientation.signs box30612_8_gram27_left 0 0 8 10 (-104660670382451) false = box30612_8_gram28_left := by decide +kernel

private def box30612_8_gram28_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram27_left 0 0 8 10 (-104660670382451) true).map Grid.toRows)
private def box30612_8_gram28_right : Option (Grid 12) := box30612_8_gram28_rightRows.map Grid.ofRows
private theorem box30612_8_gram28_right_eq : splitChild? row30612Orientation.signs box30612_8_gram27_left 0 0 8 10 (-104660670382451) true = box30612_8_gram28_right := by decide +kernel

private def box30612_8_gram29_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram28_left.bind (run row30612Orientation.signs 4 0x86a7764374a873a8))).map Grid.toRows)
private def box30612_8_gram29_run0 : Option (Grid 12) := box30612_8_gram29_run0Rows.map Grid.ofRows
private theorem box30612_8_gram29_run0_eq : (box30612_8_gram28_left.bind (run row30612Orientation.signs 4 0x86a7764374a873a8)) = box30612_8_gram29_run0 := by decide +kernel

private theorem box30612_8_gram29_run : box30612_8_gram28_left.bind (run row30612Orientation.signs 4 0x86a7764374a873a8) = box30612_8_gram29_run0 :=
  box30612_8_gram29_run0_eq

private def box30612_8_gram29_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram29_run0 0 0 8 9 (82433318673010) false).map Grid.toRows)
private def box30612_8_gram29_left : Option (Grid 12) := box30612_8_gram29_leftRows.map Grid.ofRows
private theorem box30612_8_gram29_left_eq : splitChild? row30612Orientation.signs box30612_8_gram29_run0 0 0 8 9 (82433318673010) false = box30612_8_gram29_left := by decide +kernel

private def box30612_8_gram29_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram29_run0 0 0 8 9 (82433318673010) true).map Grid.toRows)
private def box30612_8_gram29_right : Option (Grid 12) := box30612_8_gram29_rightRows.map Grid.ofRows
private theorem box30612_8_gram29_right_eq : splitChild? row30612Orientation.signs box30612_8_gram29_run0 0 0 8 9 (82433318673010) true = box30612_8_gram29_right := by decide +kernel

private def box30612_8_gram30_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram29_left.bind (run row30612Orientation.signs 8 0x86b97398a2b7b68373b9b798b3988297))).map Grid.toRows)
private def box30612_8_gram30_run0 : Option (Grid 12) := box30612_8_gram30_run0Rows.map Grid.ofRows
private theorem box30612_8_gram30_run0_eq : (box30612_8_gram29_left.bind (run row30612Orientation.signs 8 0x86b97398a2b7b68373b9b798b3988297)) = box30612_8_gram30_run0 := by decide +kernel

private theorem box30612_8_gram30_run : box30612_8_gram29_left.bind (run row30612Orientation.signs 8 0x86b97398a2b7b68373b9b798b3988297) = box30612_8_gram30_run0 :=
  box30612_8_gram30_run0_eq

private def box30612_8_gram30_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram30_run0 0 0 8 10 (-110002405984512) false).map Grid.toRows)
private def box30612_8_gram30_left : Option (Grid 12) := box30612_8_gram30_leftRows.map Grid.ofRows
private theorem box30612_8_gram30_left_eq : splitChild? row30612Orientation.signs box30612_8_gram30_run0 0 0 8 10 (-110002405984512) false = box30612_8_gram30_left := by decide +kernel

private def box30612_8_gram30_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram30_run0 0 0 8 10 (-110002405984512) true).map Grid.toRows)
private def box30612_8_gram30_right : Option (Grid 12) := box30612_8_gram30_rightRows.map Grid.ofRows
private theorem box30612_8_gram30_right_eq : splitChild? row30612Orientation.signs box30612_8_gram30_run0 0 0 8 10 (-110002405984512) true = box30612_8_gram30_right := by decide +kernel

private def box30612_8_gram31_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram30_left.bind (run row30612Orientation.signs 32 0x731031b870a8b17581a471a4a184a084a163806370b2756271626042406142b08160213063b932b976a864a8b698b49842979486a38692863186a086b26571a4b683b08360838063806186a986a781a4a163764394a874a873a8a387))).map Grid.toRows)
private def box30612_8_gram31_run0 : Option (Grid 12) := box30612_8_gram31_run0Rows.map Grid.ofRows
private theorem box30612_8_gram31_run0_eq : (box30612_8_gram30_left.bind (run row30612Orientation.signs 32 0x731031b870a8b17581a471a4a184a084a163806370b2756271626042406142b08160213063b932b976a864a8b698b49842979486a38692863186a086b26571a4b683b08360838063806186a986a781a4a163764394a874a873a8a387)) = box30612_8_gram31_run0 := by decide +kernel

private def box30612_8_gram31_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram31_run0.bind (run row30612Orientation.signs 14 0x731031b870a8b17581a471a4a184a084a163806370b2756271626042))).map Grid.toRows)
private def box30612_8_gram31_run32 : Option (Grid 12) := box30612_8_gram31_run32Rows.map Grid.ofRows
private theorem box30612_8_gram31_run32_eq : (box30612_8_gram31_run0.bind (run row30612Orientation.signs 14 0x731031b870a8b17581a471a4a184a084a163806370b2756271626042)) = box30612_8_gram31_run32 := by decide +kernel

private theorem box30612_8_gram31_run : box30612_8_gram30_left.bind (run row30612Orientation.signs 46 0x731031b870a8b17581a471a4a184a084a163806370b2756271626042406142b08160213063b932b976a864a8b698b49842979486a38692863186a086b26571a4b683b08360838063806186a986a781a4a163764394a874a873a8a387) = box30612_8_gram31_run32 :=
  run_from_eq row30612Orientation.signs 32 14 0x731031b870a8b17581a471a4a184a084a163806370b2756271626042406142b08160213063b932b976a864a8b698b49842979486a38692863186a086b26571a4b683b08360838063806186a986a781a4a163764394a874a873a8a387 box30612_8_gram31_run0_eq (box30612_8_gram31_run32_eq)

def box30612_8_gram31 : Tree 12 := .close 46 0x731031b870a8b17581a471a4a184a084a163806370b2756271626042406142b08160213063b932b976a864a8b698b49842979486a38692863186a086b26571a4b683b08360838063806186a986a781a4a163764394a874a873a8a387
private theorem box30612_8_gram31_checked : box30612_8_gram31.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram30_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram31_run (by decide +kernel)

private def box30612_8_gram32_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram30_right.bind (run row30612Orientation.signs 26 0xa821213081ba32b921a8b298a2b7829792a6a2863186b17581a471a4a184a1638163756276b986a976a9b7a897a874a882a7a387))).map Grid.toRows)
private def box30612_8_gram32_run0 : Option (Grid 12) := box30612_8_gram32_run0Rows.map Grid.ofRows
private theorem box30612_8_gram32_run0_eq : (box30612_8_gram30_right.bind (run row30612Orientation.signs 26 0xa821213081ba32b921a8b298a2b7829792a6a2863186b17581a471a4a184a1638163756276b986a976a9b7a897a874a882a7a387)) = box30612_8_gram32_run0 := by decide +kernel

private theorem box30612_8_gram32_run : box30612_8_gram30_right.bind (run row30612Orientation.signs 26 0xa821213081ba32b921a8b298a2b7829792a6a2863186b17581a471a4a184a1638163756276b986a976a9b7a897a874a882a7a387) = box30612_8_gram32_run0 :=
  box30612_8_gram32_run0_eq

def box30612_8_gram32 : Tree 12 := .close 26 0xa821213081ba32b921a8b298a2b7829792a6a2863186b17581a471a4a184a1638163756276b986a976a9b7a897a874a882a7a387
private theorem box30612_8_gram32_checked : box30612_8_gram32.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram30_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram32_run (by decide +kernel)

def box30612_8_gram30 : Tree 12 := .split 8 0x86b97398a2b7b68373b9b798b3988297 8 10 (-110002405984512) box30612_8_gram31 box30612_8_gram32
private theorem box30612_8_gram30_checked : box30612_8_gram30.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram29_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram30_run box30612_8_gram30_left_eq box30612_8_gram30_right_eq box30612_8_gram31_checked box30612_8_gram32_checked

private def box30612_8_gram33_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram29_right.bind (run row30612Orientation.signs 11 0x86b963b9b68386a776a27398a28773b982b9b798b398))).map Grid.toRows)
private def box30612_8_gram33_run0 : Option (Grid 12) := box30612_8_gram33_run0Rows.map Grid.ofRows
private theorem box30612_8_gram33_run0_eq : (box30612_8_gram29_right.bind (run row30612Orientation.signs 11 0x86b963b9b68386a776a27398a28773b982b9b798b398)) = box30612_8_gram33_run0 := by decide +kernel

private theorem box30612_8_gram33_run : box30612_8_gram29_right.bind (run row30612Orientation.signs 11 0x86b963b9b68386a776a27398a28773b982b9b798b398) = box30612_8_gram33_run0 :=
  box30612_8_gram33_run0_eq

private def box30612_8_gram33_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram33_run0 0 0 8 10 (-110002405984512) false).map Grid.toRows)
private def box30612_8_gram33_left : Option (Grid 12) := box30612_8_gram33_leftRows.map Grid.ofRows
private theorem box30612_8_gram33_left_eq : splitChild? row30612Orientation.signs box30612_8_gram33_run0 0 0 8 10 (-110002405984512) false = box30612_8_gram33_left := by decide +kernel

private def box30612_8_gram33_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram33_run0 0 0 8 10 (-110002405984512) true).map Grid.toRows)
private def box30612_8_gram33_right : Option (Grid 12) := box30612_8_gram33_rightRows.map Grid.ofRows
private theorem box30612_8_gram33_right_eq : splitChild? row30612Orientation.signs box30612_8_gram33_run0 0 0 8 10 (-110002405984512) true = box30612_8_gram33_right := by decide +kernel

private def box30612_8_gram34_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram33_left.bind (run row30612Orientation.signs 28 0x82b992a6a28782b98297429792a6a28782b992a6a28782b98297b26571a4a1848160b698b683806386a781a4a16376a8b4a894a874a8a387))).map Grid.toRows)
private def box30612_8_gram34_run0 : Option (Grid 12) := box30612_8_gram34_run0Rows.map Grid.ofRows
private theorem box30612_8_gram34_run0_eq : (box30612_8_gram33_left.bind (run row30612Orientation.signs 28 0x82b992a6a28782b98297429792a6a28782b992a6a28782b98297b26571a4a1848160b698b683806386a781a4a16376a8b4a894a874a8a387)) = box30612_8_gram34_run0 := by decide +kernel

private theorem box30612_8_gram34_run : box30612_8_gram33_left.bind (run row30612Orientation.signs 28 0x82b992a6a28782b98297429792a6a28782b992a6a28782b98297b26571a4a1848160b698b683806386a781a4a16376a8b4a894a874a8a387) = box30612_8_gram34_run0 :=
  box30612_8_gram34_run0_eq

private def box30612_8_gram34_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram34_run0 0 0 8 9 (87689013344951) false).map Grid.toRows)
private def box30612_8_gram34_left : Option (Grid 12) := box30612_8_gram34_leftRows.map Grid.ofRows
private theorem box30612_8_gram34_left_eq : splitChild? row30612Orientation.signs box30612_8_gram34_run0 0 0 8 9 (87689013344951) false = box30612_8_gram34_left := by decide +kernel

private def box30612_8_gram34_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram34_run0 0 0 8 9 (87689013344951) true).map Grid.toRows)
private def box30612_8_gram34_right : Option (Grid 12) := box30612_8_gram34_rightRows.map Grid.ofRows
private theorem box30612_8_gram34_right_eq : splitChild? row30612Orientation.signs box30612_8_gram34_run0 0 0 8 9 (87689013344951) true = box30612_8_gram34_right := by decide +kernel

private def box30612_8_gram35_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram34_left.bind (run row30612Orientation.signs 32 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a471a4b09390837083a16370b295a290726052b0715071806171b0b170b42095b831b8b29850b785a782974297a28792a6b17581a471a4a184b09390837083a16370b2b0428061816082b9b798b29882974297a387a28792a63186908681a4b083a163806380618160316086b963b982b997a894a8b398a3987398b2988297a287))).map Grid.toRows)
private def box30612_8_gram35_run0 : Option (Grid 12) := box30612_8_gram35_run0Rows.map Grid.ofRows
private theorem box30612_8_gram35_run0_eq : (box30612_8_gram34_left.bind (run row30612Orientation.signs 32 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a471a4b09390837083a16370b295a290726052b0715071806171b0b170b42095b831b8b29850b785a782974297a28792a6b17581a471a4a184b09390837083a16370b2b0428061816082b9b798b29882974297a387a28792a63186908681a4b083a163806380618160316086b963b982b997a894a8b398a3987398b2988297a287)) = box30612_8_gram35_run0 := by decide +kernel

private def box30612_8_gram35_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram35_run0.bind (run row30612Orientation.signs 32 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a471a4b09390837083a16370b295a290726052b0715071806171b0b170b42095b831b8b29850b785a782974297a28792a6b17581a471a4a184b09390837083a163))).map Grid.toRows)
private def box30612_8_gram35_run32 : Option (Grid 12) := box30612_8_gram35_run32Rows.map Grid.ofRows
private theorem box30612_8_gram35_run32_eq : (box30612_8_gram35_run0.bind (run row30612Orientation.signs 32 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a471a4b09390837083a16370b295a290726052b0715071806171b0b170b42095b831b8b29850b785a782974297a28792a6b17581a471a4a184b09390837083a163)) = box30612_8_gram35_run32 := by decide +kernel

private def box30612_8_gram35_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram35_run32.bind (run row30612Orientation.signs 31 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a4))).map Grid.toRows)
private def box30612_8_gram35_run64 : Option (Grid 12) := box30612_8_gram35_run64Rows.map Grid.ofRows
private theorem box30612_8_gram35_run64_eq : (box30612_8_gram35_run32.bind (run row30612Orientation.signs 31 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a4)) = box30612_8_gram35_run64 := by decide +kernel

private theorem box30612_8_gram35_run : box30612_8_gram34_left.bind (run row30612Orientation.signs 95 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a471a4b09390837083a16370b295a290726052b0715071806171b0b170b42095b831b8b29850b785a782974297a28792a6b17581a471a4a184b09390837083a16370b2b0428061816082b9b798b29882974297a387a28792a63186908681a4b083a163806380618160316086b963b982b997a894a8b398a3987398b2988297a287) = box30612_8_gram35_run64 :=
  run_from_eq row30612Orientation.signs 32 63 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a471a4b09390837083a16370b295a290726052b0715071806171b0b170b42095b831b8b29850b785a782974297a28792a6b17581a471a4a184b09390837083a16370b2b0428061816082b9b798b29882974297a387a28792a63186908681a4b083a163806380618160316086b963b982b997a894a8b398a3987398b2988297a287 box30612_8_gram35_run0_eq (run_from_eq row30612Orientation.signs 32 31 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a471a4b09390837083a16370b295a290726052b0715071806171b0b170b42095b831b8b29850b785a782974297a28792a6b17581a471a4a184b09390837083a163 box30612_8_gram35_run32_eq (box30612_8_gram35_run64_eq))

def box30612_8_gram35 : Tree 12 := .close 95 0x718481748193918371439142314273814251543171b021b0b1708160316032409130312053ba32b954b843b8b4a821b785a7429792a6a5969186b17581a471a4b09390837083a16370b295a290726052b0715071806171b0b170b42095b831b8b29850b785a782974297a28792a6b17581a471a4a184b09390837083a16370b2b0428061816082b9b798b29882974297a387a28792a63186908681a4b083a163806380618160316086b963b982b997a894a8b398a3987398b2988297a287
private theorem box30612_8_gram35_checked : box30612_8_gram35.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram34_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram35_run (by decide +kernel)

private def box30612_8_gram36_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram34_right.bind (run row30612Orientation.signs 32 0x42314321324042302130312032b943b831b8b498b29821b782974297b17581a471a4a184b1a3a16381637153b492316053ba63b982b997a894a8ba98b798b398a398))).map Grid.toRows)
private def box30612_8_gram36_run0 : Option (Grid 12) := box30612_8_gram36_run0Rows.map Grid.ofRows
private theorem box30612_8_gram36_run0_eq : (box30612_8_gram34_right.bind (run row30612Orientation.signs 32 0x42314321324042302130312032b943b831b8b498b29821b782974297b17581a471a4a184b1a3a16381637153b492316053ba63b982b997a894a8ba98b798b398a398)) = box30612_8_gram36_run0 := by decide +kernel

private def box30612_8_gram36_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram36_run0.bind (run row30612Orientation.signs 1 0x4231))).map Grid.toRows)
private def box30612_8_gram36_run32 : Option (Grid 12) := box30612_8_gram36_run32Rows.map Grid.ofRows
private theorem box30612_8_gram36_run32_eq : (box30612_8_gram36_run0.bind (run row30612Orientation.signs 1 0x4231)) = box30612_8_gram36_run32 := by decide +kernel

private theorem box30612_8_gram36_run : box30612_8_gram34_right.bind (run row30612Orientation.signs 33 0x42314321324042302130312032b943b831b8b498b29821b782974297b17581a471a4a184b1a3a16381637153b492316053ba63b982b997a894a8ba98b798b398a398) = box30612_8_gram36_run32 :=
  run_from_eq row30612Orientation.signs 32 1 0x42314321324042302130312032b943b831b8b498b29821b782974297b17581a471a4a184b1a3a16381637153b492316053ba63b982b997a894a8ba98b798b398a398 box30612_8_gram36_run0_eq (box30612_8_gram36_run32_eq)

def box30612_8_gram36 : Tree 12 := .close 33 0x42314321324042302130312032b943b831b8b498b29821b782974297b17581a471a4a184b1a3a16381637153b492316053ba63b982b997a894a8ba98b798b398a398
private theorem box30612_8_gram36_checked : box30612_8_gram36.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram34_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram36_run (by decide +kernel)

def box30612_8_gram34 : Tree 12 := .split 28 0x82b992a6a28782b98297429792a6a28782b992a6a28782b98297b26571a4a1848160b698b683806386a781a4a16376a8b4a894a874a8a387 8 9 (87689013344951) box30612_8_gram35 box30612_8_gram36
private theorem box30612_8_gram34_checked : box30612_8_gram34.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram33_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram34_run box30612_8_gram34_left_eq box30612_8_gram34_right_eq box30612_8_gram35_checked box30612_8_gram36_checked

private def box30612_8_gram37_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram33_right.bind (run row30612Orientation.signs 19 0x82b9829792a6a28782b9829792a6a28782b9829792a6a287b265b698b68386a7829776a874a8))).map Grid.toRows)
private def box30612_8_gram37_run0 : Option (Grid 12) := box30612_8_gram37_run0Rows.map Grid.ofRows
private theorem box30612_8_gram37_run0_eq : (box30612_8_gram33_right.bind (run row30612Orientation.signs 19 0x82b9829792a6a28782b9829792a6a28782b9829792a6a287b265b698b68386a7829776a874a8)) = box30612_8_gram37_run0 := by decide +kernel

private theorem box30612_8_gram37_run : box30612_8_gram33_right.bind (run row30612Orientation.signs 19 0x82b9829792a6a28782b9829792a6a28782b9829792a6a287b265b698b68386a7829776a874a8) = box30612_8_gram37_run0 :=
  box30612_8_gram37_run0_eq

private def box30612_8_gram37_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram37_run0 0 0 8 9 (87689013344951) false).map Grid.toRows)
private def box30612_8_gram37_left : Option (Grid 12) := box30612_8_gram37_leftRows.map Grid.ofRows
private theorem box30612_8_gram37_left_eq : splitChild? row30612Orientation.signs box30612_8_gram37_run0 0 0 8 9 (87689013344951) false = box30612_8_gram37_left := by decide +kernel

private def box30612_8_gram37_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram37_run0 0 0 8 9 (87689013344951) true).map Grid.toRows)
private def box30612_8_gram37_right : Option (Grid 12) := box30612_8_gram37_rightRows.map Grid.ofRows
private theorem box30612_8_gram37_right_eq : splitChild? row30612Orientation.signs box30612_8_gram37_run0 0 0 8 9 (87689013344951) true = box30612_8_gram37_right := by decide +kernel

private def box30612_8_gram38_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram37_left.bind (run row30612Orientation.signs 32 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b0938093908370b29082806171b0816085b982b995b8b29885a78297a28792a6b17571a4a184b09380939083708370b295a290828061816082b9b2988297a28792a68093b0839082806182b9b2988297a28792a681a4a1637562816082b976a8b2988297a387a28792a68063316086b963b982b9b798b498b3987398b2988297a287))).map Grid.toRows)
private def box30612_8_gram38_run0 : Option (Grid 12) := box30612_8_gram38_run0Rows.map Grid.ofRows
private theorem box30612_8_gram38_run0_eq : (box30612_8_gram37_left.bind (run row30612Orientation.signs 32 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b0938093908370b29082806171b0816085b982b995b8b29885a78297a28792a6b17571a4a184b09380939083708370b295a290828061816082b9b2988297a28792a68093b0839082806182b9b2988297a28792a681a4a1637562816082b976a8b2988297a387a28792a68063316086b963b982b9b798b498b3987398b2988297a287)) = box30612_8_gram38_run0 := by decide +kernel

private def box30612_8_gram38_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram38_run0.bind (run row30612Orientation.signs 32 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b0938093908370b29082806171b0816085b982b995b8b29885a78297a28792a6b17571a4a184b09380939083708370b295a290828061816082b9b2988297a28792a6))).map Grid.toRows)
private def box30612_8_gram38_run32 : Option (Grid 12) := box30612_8_gram38_run32Rows.map Grid.ofRows
private theorem box30612_8_gram38_run32_eq : (box30612_8_gram38_run0.bind (run row30612Orientation.signs 32 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b0938093908370b29082806171b0816085b982b995b8b29885a78297a28792a6b17571a4a184b09380939083708370b295a290828061816082b9b2988297a28792a6)) = box30612_8_gram38_run32 := by decide +kernel

private def box30612_8_gram38_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram38_run32.bind (run row30612Orientation.signs 32 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b093))).map Grid.toRows)
private def box30612_8_gram38_run64 : Option (Grid 12) := box30612_8_gram38_run64Rows.map Grid.ofRows
private theorem box30612_8_gram38_run64_eq : (box30612_8_gram38_run32.bind (run row30612Orientation.signs 32 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b093)) = box30612_8_gram38_run64 := by decide +kernel

private def box30612_8_gram38_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram38_run64.bind (run row30612Orientation.signs 32 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a7))).map Grid.toRows)
private def box30612_8_gram38_run96 : Option (Grid 12) := box30612_8_gram38_run96Rows.map Grid.ofRows
private theorem box30612_8_gram38_run96_eq : (box30612_8_gram38_run64.bind (run row30612Orientation.signs 32 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a7)) = box30612_8_gram38_run96 := by decide +kernel

private def box30612_8_gram38_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram38_run96.bind (run row30612Orientation.signs 5 0x32414231324021303120))).map Grid.toRows)
private def box30612_8_gram38_run128 : Option (Grid 12) := box30612_8_gram38_run128Rows.map Grid.ofRows
private theorem box30612_8_gram38_run128_eq : (box30612_8_gram38_run96.bind (run row30612Orientation.signs 5 0x32414231324021303120)) = box30612_8_gram38_run128 := by decide +kernel

private theorem box30612_8_gram38_run : box30612_8_gram37_left.bind (run row30612Orientation.signs 133 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b0938093908370b29082806171b0816085b982b995b8b29885a78297a28792a6b17571a4a184b09380939083708370b295a290828061816082b9b2988297a28792a68093b0839082806182b9b2988297a28792a681a4a1637562816082b976a8b2988297a387a28792a68063316086b963b982b9b798b498b3987398b2988297a287) = box30612_8_gram38_run128 :=
  run_from_eq row30612Orientation.signs 32 101 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b0938093908370b29082806171b0816085b982b995b8b29885a78297a28792a6b17571a4a184b09380939083708370b295a290828061816082b9b2988297a28792a68093b0839082806182b9b2988297a28792a681a4a1637562816082b976a8b2988297a387a28792a68063316086b963b982b9b798b498b3987398b2988297a287 box30612_8_gram38_run0_eq (run_from_eq row30612Orientation.signs 32 69 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b0938093908370b29082806171b0816085b982b995b8b29885a78297a28792a6b17571a4a184b09380939083708370b295a290828061816082b9b2988297a28792a6 box30612_8_gram38_run32_eq (run_from_eq row30612Orientation.signs 32 37 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b093 box30612_8_gram38_run64_eq (run_from_eq row30612Orientation.signs 32 5 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a7 box30612_8_gram38_run96_eq (box30612_8_gram38_run128_eq))))

def box30612_8_gram38 : Tree 12 := .close 133 0x3241423132402130312032b931b8b298428792a6b17581a471a4a184a16340632143605250714251543121b0b17081603240312053ba82b932b954b843b831b8b4a8b29821b750b785a78297a287428792a6a596b17571a4a184b09380939083708370b295a29082b071806171b0b1708160b42082b995b8b2988297a287428792a6b17571a4a184b0938093908370b29082806171b0816085b982b995b8b29885a78297a28792a6b17571a4a184b09380939083708370b295a290828061816082b9b2988297a28792a68093b0839082806182b9b2988297a28792a681a4a1637562816082b976a8b2988297a387a28792a68063316086b963b982b9b798b498b3987398b2988297a287
private theorem box30612_8_gram38_checked : box30612_8_gram38.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram37_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram38_run (by decide +kernel)

private def box30612_8_gram39_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram37_right.bind (run row30612Orientation.signs 32 0x3241423121303120321032b931b8b29821b7429792a6b17581a471a4a184b1a3a1638160a387a287318681a4a184a16381638063316086b963b982b994a8b798b398a3987398))).map Grid.toRows)
private def box30612_8_gram39_run0 : Option (Grid 12) := box30612_8_gram39_run0Rows.map Grid.ofRows
private theorem box30612_8_gram39_run0_eq : (box30612_8_gram37_right.bind (run row30612Orientation.signs 32 0x3241423121303120321032b931b8b29821b7429792a6b17581a471a4a184b1a3a1638160a387a287318681a4a184a16381638063316086b963b982b994a8b798b398a3987398)) = box30612_8_gram39_run0 := by decide +kernel

private def box30612_8_gram39_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram39_run0.bind (run row30612Orientation.signs 3 0x324142312130))).map Grid.toRows)
private def box30612_8_gram39_run32 : Option (Grid 12) := box30612_8_gram39_run32Rows.map Grid.ofRows
private theorem box30612_8_gram39_run32_eq : (box30612_8_gram39_run0.bind (run row30612Orientation.signs 3 0x324142312130)) = box30612_8_gram39_run32 := by decide +kernel

private theorem box30612_8_gram39_run : box30612_8_gram37_right.bind (run row30612Orientation.signs 35 0x3241423121303120321032b931b8b29821b7429792a6b17581a471a4a184b1a3a1638160a387a287318681a4a184a16381638063316086b963b982b994a8b798b398a3987398) = box30612_8_gram39_run32 :=
  run_from_eq row30612Orientation.signs 32 3 0x3241423121303120321032b931b8b29821b7429792a6b17581a471a4a184b1a3a1638160a387a287318681a4a184a16381638063316086b963b982b994a8b798b398a3987398 box30612_8_gram39_run0_eq (box30612_8_gram39_run32_eq)

def box30612_8_gram39 : Tree 12 := .close 35 0x3241423121303120321032b931b8b29821b7429792a6b17581a471a4a184b1a3a1638160a387a287318681a4a184a16381638063316086b963b982b994a8b798b398a3987398
private theorem box30612_8_gram39_checked : box30612_8_gram39.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram37_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram39_run (by decide +kernel)

def box30612_8_gram37 : Tree 12 := .split 19 0x82b9829792a6a28782b9829792a6a28782b9829792a6a287b265b698b68386a7829776a874a8 8 9 (87689013344951) box30612_8_gram38 box30612_8_gram39
private theorem box30612_8_gram37_checked : box30612_8_gram37.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram33_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram37_run box30612_8_gram37_left_eq box30612_8_gram37_right_eq box30612_8_gram38_checked box30612_8_gram39_checked

def box30612_8_gram33 : Tree 12 := .split 11 0x86b963b9b68386a776a27398a28773b982b9b798b398 8 10 (-110002405984512) box30612_8_gram34 box30612_8_gram37
private theorem box30612_8_gram33_checked : box30612_8_gram33.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram29_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram33_run box30612_8_gram33_left_eq box30612_8_gram33_right_eq box30612_8_gram34_checked box30612_8_gram37_checked

def box30612_8_gram29 : Tree 12 := .split 4 0x86a7764374a873a8 8 9 (82433318673010) box30612_8_gram30 box30612_8_gram33
private theorem box30612_8_gram29_checked : box30612_8_gram29.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram28_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram29_run box30612_8_gram29_left_eq box30612_8_gram29_right_eq box30612_8_gram30_checked box30612_8_gram33_checked

private def box30612_8_gram40_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram28_right.bind (run row30612Orientation.signs 3 0x764374a873a8))).map Grid.toRows)
private def box30612_8_gram40_run0 : Option (Grid 12) := box30612_8_gram40_run0Rows.map Grid.ofRows
private theorem box30612_8_gram40_run0_eq : (box30612_8_gram28_right.bind (run row30612Orientation.signs 3 0x764374a873a8)) = box30612_8_gram40_run0 := by decide +kernel

private theorem box30612_8_gram40_run : box30612_8_gram28_right.bind (run row30612Orientation.signs 3 0x764374a873a8) = box30612_8_gram40_run0 :=
  box30612_8_gram40_run0_eq

private def box30612_8_gram40_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram40_run0 0 0 8 9 (82433318673010) false).map Grid.toRows)
private def box30612_8_gram40_left : Option (Grid 12) := box30612_8_gram40_leftRows.map Grid.ofRows
private theorem box30612_8_gram40_left_eq : splitChild? row30612Orientation.signs box30612_8_gram40_run0 0 0 8 9 (82433318673010) false = box30612_8_gram40_left := by decide +kernel

private def box30612_8_gram40_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram40_run0 0 0 8 9 (82433318673010) true).map Grid.toRows)
private def box30612_8_gram40_right : Option (Grid 12) := box30612_8_gram40_rightRows.map Grid.ofRows
private theorem box30612_8_gram40_right_eq : splitChild? row30612Orientation.signs box30612_8_gram40_run0 0 0 8 9 (82433318673010) true = box30612_8_gram40_right := by decide +kernel

private def box30612_8_gram41_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram40_left.bind (run row30612Orientation.signs 7 0xb69898a6b68386a9b39886a78693))).map Grid.toRows)
private def box30612_8_gram41_run0 : Option (Grid 12) := box30612_8_gram41_run0Rows.map Grid.ofRows
private theorem box30612_8_gram41_run0_eq : (box30612_8_gram40_left.bind (run row30612Orientation.signs 7 0xb69898a6b68386a9b39886a78693)) = box30612_8_gram41_run0 := by decide +kernel

private theorem box30612_8_gram41_run : box30612_8_gram40_left.bind (run row30612Orientation.signs 7 0xb69898a6b68386a9b39886a78693) = box30612_8_gram41_run0 :=
  box30612_8_gram41_run0_eq

def box30612_8_gram41 : Tree 12 := .close 7 0xb69898a6b68386a9b39886a78693
private theorem box30612_8_gram41_checked : box30612_8_gram41.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram40_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram41_run (by decide +kernel)

private def box30612_8_gram42_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram40_right.bind (run row30612Orientation.signs 11 0x86a7768486b9b68386b9739886a773b9b798b398a398))).map Grid.toRows)
private def box30612_8_gram42_run0 : Option (Grid 12) := box30612_8_gram42_run0Rows.map Grid.ofRows
private theorem box30612_8_gram42_run0_eq : (box30612_8_gram40_right.bind (run row30612Orientation.signs 11 0x86a7768486b9b68386b9739886a773b9b798b398a398)) = box30612_8_gram42_run0 := by decide +kernel

private theorem box30612_8_gram42_run : box30612_8_gram40_right.bind (run row30612Orientation.signs 11 0x86a7768486b9b68386b9739886a773b9b798b398a398) = box30612_8_gram42_run0 :=
  box30612_8_gram42_run0_eq

private def box30612_8_gram42_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram42_run0 0 0 8 10 (-99318934780391) false).map Grid.toRows)
private def box30612_8_gram42_left : Option (Grid 12) := box30612_8_gram42_leftRows.map Grid.ofRows
private theorem box30612_8_gram42_left_eq : splitChild? row30612Orientation.signs box30612_8_gram42_run0 0 0 8 10 (-99318934780391) false = box30612_8_gram42_left := by decide +kernel

private def box30612_8_gram42_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram42_run0 0 0 8 10 (-99318934780391) true).map Grid.toRows)
private def box30612_8_gram42_right : Option (Grid 12) := box30612_8_gram42_rightRows.map Grid.ofRows
private theorem box30612_8_gram42_right_eq : splitChild? row30612Orientation.signs box30612_8_gram42_run0 0 0 8 10 (-99318934780391) true = box30612_8_gram42_right := by decide +kernel

private def box30612_8_gram43_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram42_left.bind (run row30612Orientation.signs 30 0x82b9829792a6a28782b9829792a6a28782b9829792a6a28782b9829792a6a28782b9829792a6b68386a7a287768486b982b974a885a78297a387b683))).map Grid.toRows)
private def box30612_8_gram43_run0 : Option (Grid 12) := box30612_8_gram43_run0Rows.map Grid.ofRows
private theorem box30612_8_gram43_run0_eq : (box30612_8_gram42_left.bind (run row30612Orientation.signs 30 0x82b9829792a6a28782b9829792a6a28782b9829792a6a28782b9829792a6a28782b9829792a6b68386a7a287768486b982b974a885a78297a387b683)) = box30612_8_gram43_run0 := by decide +kernel

private theorem box30612_8_gram43_run : box30612_8_gram42_left.bind (run row30612Orientation.signs 30 0x82b9829792a6a28782b9829792a6a28782b9829792a6a28782b9829792a6a28782b9829792a6b68386a7a287768486b982b974a885a78297a387b683) = box30612_8_gram43_run0 :=
  box30612_8_gram43_run0_eq

private def box30612_8_gram43_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram43_run0 0 0 8 9 (87689013344951) false).map Grid.toRows)
private def box30612_8_gram43_left : Option (Grid 12) := box30612_8_gram43_leftRows.map Grid.ofRows
private theorem box30612_8_gram43_left_eq : splitChild? row30612Orientation.signs box30612_8_gram43_run0 0 0 8 9 (87689013344951) false = box30612_8_gram43_left := by decide +kernel

private def box30612_8_gram43_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row30612Orientation.signs box30612_8_gram43_run0 0 0 8 9 (87689013344951) true).map Grid.toRows)
private def box30612_8_gram43_right : Option (Grid 12) := box30612_8_gram43_rightRows.map Grid.ofRows
private theorem box30612_8_gram43_right_eq : splitChild? row30612Orientation.signs box30612_8_gram43_run0 0 0 8 9 (87689013344951) true = box30612_8_gram43_right := by decide +kernel

private def box30612_8_gram44_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram43_left.bind (run row30612Orientation.signs 9 0xb298829798a692a6a28686b982b986a997a8))).map Grid.toRows)
private def box30612_8_gram44_run0 : Option (Grid 12) := box30612_8_gram44_run0Rows.map Grid.ofRows
private theorem box30612_8_gram44_run0_eq : (box30612_8_gram43_left.bind (run row30612Orientation.signs 9 0xb298829798a692a6a28686b982b986a997a8)) = box30612_8_gram44_run0 := by decide +kernel

private theorem box30612_8_gram44_run : box30612_8_gram43_left.bind (run row30612Orientation.signs 9 0xb298829798a692a6a28686b982b986a997a8) = box30612_8_gram44_run0 :=
  box30612_8_gram44_run0_eq

def box30612_8_gram44 : Tree 12 := .close 9 0xb298829798a692a6a28686b982b986a997a8
private theorem box30612_8_gram44_checked : box30612_8_gram44.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram43_left = true :=
  Tree.checkToFrom_close_eq box30612_8_gram44_run (by decide +kernel)

private def box30612_8_gram45_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram43_right.bind (run row30612Orientation.signs 32 0xa265a584a284a563634242515341543121b032402130312085ba53ba32b954b831b8b29885a78297428792a6b17581a471a4b1a3b0939083a563a1634063a14321437562904260428061534181603240423053ba82b932b994b854b843b876a8b4a8b298b4a7a387a287428792a681a4a1638063316086b963b982b9b798b498b3987398b298a287))).map Grid.toRows)
private def box30612_8_gram45_run0 : Option (Grid 12) := box30612_8_gram45_run0Rows.map Grid.ofRows
private theorem box30612_8_gram45_run0_eq : (box30612_8_gram43_right.bind (run row30612Orientation.signs 32 0xa265a584a284a563634242515341543121b032402130312085ba53ba32b954b831b8b29885a78297428792a6b17581a471a4b1a3b0939083a563a1634063a14321437562904260428061534181603240423053ba82b932b994b854b843b876a8b4a8b298b4a7a387a287428792a681a4a1638063316086b963b982b9b798b498b3987398b298a287)) = box30612_8_gram45_run0 := by decide +kernel

private def box30612_8_gram45_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram45_run0.bind (run row30612Orientation.signs 32 0xa265a584a284a563634242515341543121b032402130312085ba53ba32b954b831b8b29885a78297428792a6b17581a471a4b1a3b0939083a563a1634063a1432143756290426042))).map Grid.toRows)
private def box30612_8_gram45_run32 : Option (Grid 12) := box30612_8_gram45_run32Rows.map Grid.ofRows
private theorem box30612_8_gram45_run32_eq : (box30612_8_gram45_run0.bind (run row30612Orientation.signs 32 0xa265a584a284a563634242515341543121b032402130312085ba53ba32b954b831b8b29885a78297428792a6b17581a471a4b1a3b0939083a563a1634063a1432143756290426042)) = box30612_8_gram45_run32 := by decide +kernel

private def box30612_8_gram45_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram45_run32.bind (run row30612Orientation.signs 4 0xa265a584a284a563))).map Grid.toRows)
private def box30612_8_gram45_run64 : Option (Grid 12) := box30612_8_gram45_run64Rows.map Grid.ofRows
private theorem box30612_8_gram45_run64_eq : (box30612_8_gram45_run32.bind (run row30612Orientation.signs 4 0xa265a584a284a563)) = box30612_8_gram45_run64 := by decide +kernel

private theorem box30612_8_gram45_run : box30612_8_gram43_right.bind (run row30612Orientation.signs 68 0xa265a584a284a563634242515341543121b032402130312085ba53ba32b954b831b8b29885a78297428792a6b17581a471a4b1a3b0939083a563a1634063a14321437562904260428061534181603240423053ba82b932b994b854b843b876a8b4a8b298b4a7a387a287428792a681a4a1638063316086b963b982b9b798b498b3987398b298a287) = box30612_8_gram45_run64 :=
  run_from_eq row30612Orientation.signs 32 36 0xa265a584a284a563634242515341543121b032402130312085ba53ba32b954b831b8b29885a78297428792a6b17581a471a4b1a3b0939083a563a1634063a14321437562904260428061534181603240423053ba82b932b994b854b843b876a8b4a8b298b4a7a387a287428792a681a4a1638063316086b963b982b9b798b498b3987398b298a287 box30612_8_gram45_run0_eq (run_from_eq row30612Orientation.signs 32 4 0xa265a584a284a563634242515341543121b032402130312085ba53ba32b954b831b8b29885a78297428792a6b17581a471a4b1a3b0939083a563a1634063a1432143756290426042 box30612_8_gram45_run32_eq (box30612_8_gram45_run64_eq))

def box30612_8_gram45 : Tree 12 := .close 68 0xa265a584a284a563634242515341543121b032402130312085ba53ba32b954b831b8b29885a78297428792a6b17581a471a4b1a3b0939083a563a1634063a14321437562904260428061534181603240423053ba82b932b994b854b843b876a8b4a8b298b4a7a387a287428792a681a4a1638063316086b963b982b9b798b498b3987398b298a287
private theorem box30612_8_gram45_checked : box30612_8_gram45.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram43_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram45_run (by decide +kernel)

def box30612_8_gram43 : Tree 12 := .split 30 0x82b9829792a6a28782b9829792a6a28782b9829792a6a28782b9829792a6a28782b9829792a6b68386a7a287768486b982b974a885a78297a387b683 8 9 (87689013344951) box30612_8_gram44 box30612_8_gram45
private theorem box30612_8_gram43_checked : box30612_8_gram43.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram42_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram43_run box30612_8_gram43_left_eq box30612_8_gram43_right_eq box30612_8_gram44_checked box30612_8_gram45_checked

private def box30612_8_gram46_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box30612_8_gram42_right.bind (run row30612Orientation.signs 17 0xb1a8ba9898a6b175a18471848163756286b976b986a976a9b7a897a881a4b683a163))).map Grid.toRows)
private def box30612_8_gram46_run0 : Option (Grid 12) := box30612_8_gram46_run0Rows.map Grid.ofRows
private theorem box30612_8_gram46_run0_eq : (box30612_8_gram42_right.bind (run row30612Orientation.signs 17 0xb1a8ba9898a6b175a18471848163756286b976b986a976a9b7a897a881a4b683a163)) = box30612_8_gram46_run0 := by decide +kernel

private theorem box30612_8_gram46_run : box30612_8_gram42_right.bind (run row30612Orientation.signs 17 0xb1a8ba9898a6b175a18471848163756286b976b986a976a9b7a897a881a4b683a163) = box30612_8_gram46_run0 :=
  box30612_8_gram46_run0_eq

def box30612_8_gram46 : Tree 12 := .close 17 0xb1a8ba9898a6b175a18471848163756286b976b986a976a9b7a897a881a4b683a163
private theorem box30612_8_gram46_checked : box30612_8_gram46.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram42_right = true :=
  Tree.checkToFrom_close_eq box30612_8_gram46_run (by decide +kernel)

def box30612_8_gram42 : Tree 12 := .split 11 0x86a7768486b9b68386b9739886a773b9b798b398a398 8 10 (-99318934780391) box30612_8_gram43 box30612_8_gram46
private theorem box30612_8_gram42_checked : box30612_8_gram42.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram40_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram42_run box30612_8_gram42_left_eq box30612_8_gram42_right_eq box30612_8_gram43_checked box30612_8_gram46_checked

def box30612_8_gram40 : Tree 12 := .split 3 0x764374a873a8 8 9 (82433318673010) box30612_8_gram41 box30612_8_gram42
private theorem box30612_8_gram40_checked : box30612_8_gram40.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram28_right = true :=
  Tree.checkToFrom_split_eq box30612_8_gram40_run box30612_8_gram40_left_eq box30612_8_gram40_right_eq box30612_8_gram41_checked box30612_8_gram42_checked

def box30612_8_gram28 : Tree 12 := .split 0 0x0 8 10 (-104660670382451) box30612_8_gram29 box30612_8_gram40
theorem box30612_8_gram28_checked : box30612_8_gram28.checkToFrom row30612Orientation.signs (fun _ => false) box30612_8_gram27_left = true :=
  Tree.checkToFrom_split_eq box30612_8_gram28_run box30612_8_gram28_left_eq box30612_8_gram28_right_eq box30612_8_gram29_checked box30612_8_gram40_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
