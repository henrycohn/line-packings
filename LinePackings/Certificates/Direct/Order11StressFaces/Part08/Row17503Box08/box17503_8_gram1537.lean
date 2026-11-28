module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box08.Bounds

/-! # Gram checks for row 17503 on coherence interval 8

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_8_gram1537_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1503_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8))).map Grid.toRows)
private def box17503_8_gram1537_run0 : Option (Grid 11) := box17503_8_gram1537_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1537_run0_eq : (box17503_8_gram1503_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8)) = box17503_8_gram1537_run0 := by decide +kernel

private theorem box17503_8_gram1537_run : box17503_8_gram1503_right.bind (run row17503Orientation.signs 4 0x84a554a151a451a8) = box17503_8_gram1537_run0 :=
  box17503_8_gram1537_run0_eq

private def box17503_8_gram1537_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1537_run0 0 0 1 8 (173611780115567) false).map Grid.toRows)
private def box17503_8_gram1537_left : Option (Grid 11) := box17503_8_gram1537_leftRows.map Grid.ofRows
private theorem box17503_8_gram1537_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1537_run0 0 0 1 8 (173611780115567) false = box17503_8_gram1537_left := by decide +kernel

private def box17503_8_gram1537_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1537_run0 0 0 1 8 (173611780115567) true).map Grid.toRows)
private def box17503_8_gram1537_right : Option (Grid 11) := box17503_8_gram1537_rightRows.map Grid.ofRows
private theorem box17503_8_gram1537_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1537_run0 0 0 1 8 (173611780115567) true = box17503_8_gram1537_right := by decide +kernel

private def box17503_8_gram1538_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1537_left.bind (run row17503Orientation.signs 4 0x9031918484a19381))).map Grid.toRows)
private def box17503_8_gram1538_run0 : Option (Grid 11) := box17503_8_gram1538_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1538_run0_eq : (box17503_8_gram1537_left.bind (run row17503Orientation.signs 4 0x9031918484a19381)) = box17503_8_gram1538_run0 := by decide +kernel

private theorem box17503_8_gram1538_run : box17503_8_gram1537_left.bind (run row17503Orientation.signs 4 0x9031918484a19381) = box17503_8_gram1538_run0 :=
  box17503_8_gram1538_run0_eq

private def box17503_8_gram1538_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1538_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1538_left : Option (Grid 11) := box17503_8_gram1538_leftRows.map Grid.ofRows
private theorem box17503_8_gram1538_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1538_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1538_left := by decide +kernel

private def box17503_8_gram1538_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1538_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1538_right : Option (Grid 11) := box17503_8_gram1538_rightRows.map Grid.ofRows
private theorem box17503_8_gram1538_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1538_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1538_right := by decide +kernel

private def box17503_8_gram1539_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1538_left.bind (run row17503Orientation.signs 2 0x95a8a285))).map Grid.toRows)
private def box17503_8_gram1539_run0 : Option (Grid 11) := box17503_8_gram1539_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1539_run0_eq : (box17503_8_gram1538_left.bind (run row17503Orientation.signs 2 0x95a8a285)) = box17503_8_gram1539_run0 := by decide +kernel

private theorem box17503_8_gram1539_run : box17503_8_gram1538_left.bind (run row17503Orientation.signs 2 0x95a8a285) = box17503_8_gram1539_run0 :=
  box17503_8_gram1539_run0_eq

private def box17503_8_gram1539_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1539_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1539_left : Option (Grid 11) := box17503_8_gram1539_leftRows.map Grid.ofRows
private theorem box17503_8_gram1539_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1539_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1539_left := by decide +kernel

private def box17503_8_gram1539_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1539_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1539_right : Option (Grid 11) := box17503_8_gram1539_rightRows.map Grid.ofRows
private theorem box17503_8_gram1539_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1539_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1539_right := by decide +kernel

private def box17503_8_gram1540_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1539_left.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a1938151a8918484a1a381))).map Grid.toRows)
private def box17503_8_gram1540_run0 : Option (Grid 11) := box17503_8_gram1540_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1540_run0_eq : (box17503_8_gram1539_left.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a1938151a8918484a1a381)) = box17503_8_gram1540_run0 := by decide +kernel

private def box17503_8_gram1540_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1540_run0.bind (run row17503Orientation.signs 3 0x93a8a251a941))).map Grid.toRows)
private def box17503_8_gram1540_run8 : Option (Grid 11) := box17503_8_gram1540_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1540_run8_eq : (box17503_8_gram1540_run0.bind (run row17503Orientation.signs 3 0x93a8a251a941)) = box17503_8_gram1540_run8 := by decide +kernel

private theorem box17503_8_gram1540_run : box17503_8_gram1539_left.bind (run row17503Orientation.signs 11 0x93a8a251a94151a4918354a1938151a8918484a1a381) = box17503_8_gram1540_run8 :=
  run_from_eq row17503Orientation.signs 8 3 0x93a8a251a94151a4918354a1938151a8918484a1a381 box17503_8_gram1540_run0_eq (box17503_8_gram1540_run8_eq)

private def box17503_8_gram1540_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1540_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1540_left : Option (Grid 11) := box17503_8_gram1540_leftRows.map Grid.ofRows
private theorem box17503_8_gram1540_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1540_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1540_left := by decide +kernel

private def box17503_8_gram1540_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1540_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1540_right : Option (Grid 11) := box17503_8_gram1540_rightRows.map Grid.ofRows
private theorem box17503_8_gram1540_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1540_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1540_right := by decide +kernel

private def box17503_8_gram1541_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1540_left.bind (run row17503Orientation.signs 8 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285328582a0a28591849183954384a082a093a853a8a94340a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1541_run0 : Option (Grid 11) := box17503_8_gram1541_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1541_run0_eq : (box17503_8_gram1540_left.bind (run row17503Orientation.signs 8 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285328582a0a28591849183954384a082a093a853a8a94340a1a3814381a0818031)) = box17503_8_gram1541_run0 := by decide +kernel

private def box17503_8_gram1541_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1541_run0.bind (run row17503Orientation.signs 8 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285328582a0a28591849183954384a082a0))).map Grid.toRows)
private def box17503_8_gram1541_run8 : Option (Grid 11) := box17503_8_gram1541_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1541_run8_eq : (box17503_8_gram1541_run0.bind (run row17503Orientation.signs 8 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285328582a0a28591849183954384a082a0)) = box17503_8_gram1541_run8 := by decide +kernel

private def box17503_8_gram1541_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1541_run8.bind (run row17503Orientation.signs 8 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285))).map Grid.toRows)
private def box17503_8_gram1541_run16 : Option (Grid 11) := box17503_8_gram1541_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1541_run16_eq : (box17503_8_gram1541_run8.bind (run row17503Orientation.signs 8 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285)) = box17503_8_gram1541_run16 := by decide +kernel

private def box17503_8_gram1541_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1541_run16.bind (run row17503Orientation.signs 7 0x21a4a29342932130321092a84298))).map Grid.toRows)
private def box17503_8_gram1541_run24 : Option (Grid 11) := box17503_8_gram1541_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1541_run24_eq : (box17503_8_gram1541_run16.bind (run row17503Orientation.signs 7 0x21a4a29342932130321092a84298)) = box17503_8_gram1541_run24 := by decide +kernel

private theorem box17503_8_gram1541_run : box17503_8_gram1540_left.bind (run row17503Orientation.signs 31 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285328582a0a28591849183954384a082a093a853a8a94340a1a3814381a0818031) = box17503_8_gram1541_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285328582a0a28591849183954384a082a093a853a8a94340a1a3814381a0818031 box17503_8_gram1541_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285328582a0a28591849183954384a082a0 box17503_8_gram1541_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285 box17503_8_gram1541_run16_eq (box17503_8_gram1541_run24_eq)))

def box17503_8_gram1541 : Tree 11 := .close 31 0x21a4a29342932130321092a84298a285219382a042a032a02130a2859285328582a0a28591849183954384a082a093a853a8a94340a1a3814381a0818031
private theorem box17503_8_gram1541_checked : box17503_8_gram1541.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1540_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1541_run (by decide +kernel)

private def box17503_8_gram1542_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1540_right.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8a285a94182a0a285918382a043814081a25153a851a8918484a1a381a0818031))).map Grid.toRows)
private def box17503_8_gram1542_run0 : Option (Grid 11) := box17503_8_gram1542_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1542_run0_eq : (box17503_8_gram1540_right.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8a285a94182a0a285918382a043814081a25153a851a8918484a1a381a0818031)) = box17503_8_gram1542_run0 := by decide +kernel

private def box17503_8_gram1542_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1542_run0.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8a285a94182a0a285918382a043814081))).map Grid.toRows)
private def box17503_8_gram1542_run8 : Option (Grid 11) := box17503_8_gram1542_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1542_run8_eq : (box17503_8_gram1542_run0.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8a285a94182a0a285918382a043814081)) = box17503_8_gram1542_run8 := by decide +kernel

private def box17503_8_gram1542_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1542_run8.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8))).map Grid.toRows)
private def box17503_8_gram1542_run16 : Option (Grid 11) := box17503_8_gram1542_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1542_run16_eq : (box17503_8_gram1542_run8.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8)) = box17503_8_gram1542_run16 := by decide +kernel

private def box17503_8_gram1542_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1542_run16.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0))).map Grid.toRows)
private def box17503_8_gram1542_run24 : Option (Grid 11) := box17503_8_gram1542_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1542_run24_eq : (box17503_8_gram1542_run16.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0)) = box17503_8_gram1542_run24 := by decide +kernel

private def box17503_8_gram1542_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1542_run24.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0))).map Grid.toRows)
private def box17503_8_gram1542_run32 : Option (Grid 11) := box17503_8_gram1542_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1542_run32_eq : (box17503_8_gram1542_run24.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0)) = box17503_8_gram1542_run32 := by decide +kernel

private def box17503_8_gram1542_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1542_run32.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298))).map Grid.toRows)
private def box17503_8_gram1542_run40 : Option (Grid 11) := box17503_8_gram1542_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1542_run40_eq : (box17503_8_gram1542_run32.bind (run row17503Orientation.signs 8 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298)) = box17503_8_gram1542_run40 := by decide +kernel

private def box17503_8_gram1542_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1542_run40.bind (run row17503Orientation.signs 7 0x21a4a293429342513240213093a8))).map Grid.toRows)
private def box17503_8_gram1542_run48 : Option (Grid 11) := box17503_8_gram1542_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1542_run48_eq : (box17503_8_gram1542_run40.bind (run row17503Orientation.signs 7 0x21a4a293429342513240213093a8)) = box17503_8_gram1542_run48 := by decide +kernel

private theorem box17503_8_gram1542_run : box17503_8_gram1540_right.bind (run row17503Orientation.signs 55 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8a285a94182a0a285918382a043814081a25153a851a8918484a1a381a0818031) = box17503_8_gram1542_run48 :=
  run_from_eq row17503Orientation.signs 8 47 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8a285a94182a0a285918382a043814081a25153a851a8918484a1a381a0818031 box17503_8_gram1542_run0_eq (run_from_eq row17503Orientation.signs 8 39 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8a285a94182a0a285918382a043814081 box17503_8_gram1542_run8_eq (run_from_eq row17503Orientation.signs 8 31 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8 box17503_8_gram1542_run16_eq (run_from_eq row17503Orientation.signs 8 23 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0 box17503_8_gram1542_run24_eq (run_from_eq row17503Orientation.signs 8 15 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0 box17503_8_gram1542_run32_eq (run_from_eq row17503Orientation.signs 8 7 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298 box17503_8_gram1542_run40_eq (box17503_8_gram1542_run48_eq))))))

private def box17503_8_gram1542_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1542_run48 0 0 1 10 (153906550489446) false).map Grid.toRows)
private def box17503_8_gram1542_left : Option (Grid 11) := box17503_8_gram1542_leftRows.map Grid.ofRows
private theorem box17503_8_gram1542_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1542_run48 0 0 1 10 (153906550489446) false = box17503_8_gram1542_left := by decide +kernel

private def box17503_8_gram1542_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1542_run48 0 0 1 10 (153906550489446) true).map Grid.toRows)
private def box17503_8_gram1542_right : Option (Grid 11) := box17503_8_gram1542_rightRows.map Grid.ofRows
private theorem box17503_8_gram1542_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1542_run48 0 0 1 10 (153906550489446) true = box17503_8_gram1542_right := by decide +kernel

private def box17503_8_gram1543_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1542_left.bind (run row17503Orientation.signs 4 0xa251a24121303210))).map Grid.toRows)
private def box17503_8_gram1543_run0 : Option (Grid 11) := box17503_8_gram1543_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1543_run0_eq : (box17503_8_gram1542_left.bind (run row17503Orientation.signs 4 0xa251a24121303210)) = box17503_8_gram1543_run0 := by decide +kernel

private theorem box17503_8_gram1543_run : box17503_8_gram1542_left.bind (run row17503Orientation.signs 4 0xa251a24121303210) = box17503_8_gram1543_run0 :=
  box17503_8_gram1543_run0_eq

def box17503_8_gram1543 : Tree 11 := .close 4 0xa251a24121303210
private theorem box17503_8_gram1543_checked : box17503_8_gram1543.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1542_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1543_run (by decide +kernel)

private def box17503_8_gram1544_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1542_right.bind (run row17503Orientation.signs 6 0x943292a142a1a25121303210))).map Grid.toRows)
private def box17503_8_gram1544_run0 : Option (Grid 11) := box17503_8_gram1544_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1544_run0_eq : (box17503_8_gram1542_right.bind (run row17503Orientation.signs 6 0x943292a142a1a25121303210)) = box17503_8_gram1544_run0 := by decide +kernel

private theorem box17503_8_gram1544_run : box17503_8_gram1542_right.bind (run row17503Orientation.signs 6 0x943292a142a1a25121303210) = box17503_8_gram1544_run0 :=
  box17503_8_gram1544_run0_eq

def box17503_8_gram1544 : Tree 11 := .close 6 0x943292a142a1a25121303210
private theorem box17503_8_gram1544_checked : box17503_8_gram1544.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1542_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1544_run (by decide +kernel)

def box17503_8_gram1542 : Tree 11 := .split 55 0x21a4a293429342513240213093a892a84298a28582a0324092a832a84298a2854251a94182a092a8a285918382a0a28582a093a8a285a94182a0a28582a0a285928551a49183954354a182a093a8a285a94182a0a285918382a043814081a25153a851a8918484a1a381a0818031 1 10 (153906550489446) box17503_8_gram1543 box17503_8_gram1544
private theorem box17503_8_gram1542_checked : box17503_8_gram1542.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1540_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1542_run box17503_8_gram1542_left_eq box17503_8_gram1542_right_eq box17503_8_gram1543_checked box17503_8_gram1544_checked

def box17503_8_gram1540 : Tree 11 := .split 11 0x93a8a251a94151a4918354a1938151a8918484a1a381 1 8 (161374410411196) box17503_8_gram1541 box17503_8_gram1542
private theorem box17503_8_gram1540_checked : box17503_8_gram1540.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1539_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1540_run box17503_8_gram1540_left_eq box17503_8_gram1540_right_eq box17503_8_gram1541_checked box17503_8_gram1542_checked

private def box17503_8_gram1545_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1539_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a1938151a851a4918484a154a1a341a041))).map Grid.toRows)
private def box17503_8_gram1545_run0 : Option (Grid 11) := box17503_8_gram1545_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1545_run0_eq : (box17503_8_gram1539_right.bind (run row17503Orientation.signs 8 0x93a8a251a94151a4918354a1938151a851a4918484a154a1a341a041)) = box17503_8_gram1545_run0 := by decide +kernel

private def box17503_8_gram1545_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1545_run0.bind (run row17503Orientation.signs 6 0x93a8a251a94151a4918354a1))).map Grid.toRows)
private def box17503_8_gram1545_run8 : Option (Grid 11) := box17503_8_gram1545_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1545_run8_eq : (box17503_8_gram1545_run0.bind (run row17503Orientation.signs 6 0x93a8a251a94151a4918354a1)) = box17503_8_gram1545_run8 := by decide +kernel

private theorem box17503_8_gram1545_run : box17503_8_gram1539_right.bind (run row17503Orientation.signs 14 0x93a8a251a94151a4918354a1938151a851a4918484a154a1a341a041) = box17503_8_gram1545_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a8a251a94151a4918354a1938151a851a4918484a154a1a341a041 box17503_8_gram1545_run0_eq (box17503_8_gram1545_run8_eq)

private def box17503_8_gram1545_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1545_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1545_left : Option (Grid 11) := box17503_8_gram1545_leftRows.map Grid.ofRows
private theorem box17503_8_gram1545_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1545_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1545_left := by decide +kernel

private def box17503_8_gram1545_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1545_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1545_right : Option (Grid 11) := box17503_8_gram1545_rightRows.map Grid.ofRows
private theorem box17503_8_gram1545_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1545_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1545_right := by decide +kernel

private def box17503_8_gram1546_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1545_left.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324092a84298a28582a0a28592859543425182a0a28582a093a853a8a94384a140a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1546_run0 : Option (Grid 11) := box17503_8_gram1546_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1546_run0_eq : (box17503_8_gram1545_left.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324092a84298a28582a0a28592859543425182a0a28582a093a853a8a94384a140a1a3814381a0818031)) = box17503_8_gram1546_run0 := by decide +kernel

private def box17503_8_gram1546_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1546_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324092a84298a28582a0a28592859543425182a0a28582a093a8))).map Grid.toRows)
private def box17503_8_gram1546_run8 : Option (Grid 11) := box17503_8_gram1546_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1546_run8_eq : (box17503_8_gram1546_run0.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324092a84298a28582a0a28592859543425182a0a28582a093a8)) = box17503_8_gram1546_run8 := by decide +kernel

private def box17503_8_gram1546_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1546_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324092a84298a28582a0))).map Grid.toRows)
private def box17503_8_gram1546_run16 : Option (Grid 11) := box17503_8_gram1546_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1546_run16_eq : (box17503_8_gram1546_run8.bind (run row17503Orientation.signs 8 0xa210a28521a4429382a042a0324092a84298a28582a0)) = box17503_8_gram1546_run16 := by decide +kernel

private def box17503_8_gram1546_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1546_run16.bind (run row17503Orientation.signs 3 0xa210a28521a4))).map Grid.toRows)
private def box17503_8_gram1546_run24 : Option (Grid 11) := box17503_8_gram1546_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1546_run24_eq : (box17503_8_gram1546_run16.bind (run row17503Orientation.signs 3 0xa210a28521a4)) = box17503_8_gram1546_run24 := by decide +kernel

private theorem box17503_8_gram1546_run : box17503_8_gram1545_left.bind (run row17503Orientation.signs 27 0xa210a28521a4429382a042a0324092a84298a28582a0a28592859543425182a0a28582a093a853a8a94384a140a1a3814381a0818031) = box17503_8_gram1546_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0xa210a28521a4429382a042a0324092a84298a28582a0a28592859543425182a0a28582a093a853a8a94384a140a1a3814381a0818031 box17503_8_gram1546_run0_eq (run_from_eq row17503Orientation.signs 8 11 0xa210a28521a4429382a042a0324092a84298a28582a0a28592859543425182a0a28582a093a8 box17503_8_gram1546_run8_eq (run_from_eq row17503Orientation.signs 8 3 0xa210a28521a4429382a042a0324092a84298a28582a0 box17503_8_gram1546_run16_eq (box17503_8_gram1546_run24_eq)))

def box17503_8_gram1546 : Tree 11 := .close 27 0xa210a28521a4429382a042a0324092a84298a28582a0a28592859543425182a0a28582a093a853a8a94384a140a1a3814381a0818031
private theorem box17503_8_gram1546_checked : box17503_8_gram1546.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1545_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1546_run (by decide +kernel)

private def box17503_8_gram1547_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1545_right.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a28554a182a090a89183a943a25193a853a851a850a8a943a3814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1547_run0 : Option (Grid 11) := box17503_8_gram1547_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1547_run0_eq : (box17503_8_gram1545_right.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a28554a182a090a89183a943a25193a853a851a850a8a943a3814381a08150818031)) = box17503_8_gram1547_run0 := by decide +kernel

private def box17503_8_gram1547_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1547_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a28554a182a090a89183a943a25193a853a8))).map Grid.toRows)
private def box17503_8_gram1547_run8 : Option (Grid 11) := box17503_8_gram1547_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1547_run8_eq : (box17503_8_gram1547_run0.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a28554a182a090a89183a943a25193a853a8)) = box17503_8_gram1547_run8 := by decide +kernel

private def box17503_8_gram1547_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1547_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_8_gram1547_run16 : Option (Grid 11) := box17503_8_gram1547_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1547_run16_eq : (box17503_8_gram1547_run8.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a285)) = box17503_8_gram1547_run16 := by decide +kernel

private def box17503_8_gram1547_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1547_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0))).map Grid.toRows)
private def box17503_8_gram1547_run24 : Option (Grid 11) := box17503_8_gram1547_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1547_run24_eq : (box17503_8_gram1547_run16.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0)) = box17503_8_gram1547_run24 := by decide +kernel

private def box17503_8_gram1547_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1547_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a0))).map Grid.toRows)
private def box17503_8_gram1547_run32 : Option (Grid 11) := box17503_8_gram1547_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1547_run32_eq : (box17503_8_gram1547_run24.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a0)) = box17503_8_gram1547_run32 := by decide +kernel

private def box17503_8_gram1547_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1547_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a285))).map Grid.toRows)
private def box17503_8_gram1547_run40 : Option (Grid 11) := box17503_8_gram1547_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1547_run40_eq : (box17503_8_gram1547_run32.bind (run row17503Orientation.signs 8 0x931093a890a891a49052a9419541a980918095a892a8a285)) = box17503_8_gram1547_run40 := by decide +kernel

private def box17503_8_gram1547_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1547_run40.bind (run row17503Orientation.signs 4 0x931093a890a891a4))).map Grid.toRows)
private def box17503_8_gram1547_run48 : Option (Grid 11) := box17503_8_gram1547_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1547_run48_eq : (box17503_8_gram1547_run40.bind (run row17503Orientation.signs 4 0x931093a890a891a4)) = box17503_8_gram1547_run48 := by decide +kernel

private theorem box17503_8_gram1547_run : box17503_8_gram1545_right.bind (run row17503Orientation.signs 52 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a28554a182a090a89183a943a25193a853a851a850a8a943a3814381a08150818031) = box17503_8_gram1547_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a28554a182a090a89183a943a25193a853a851a850a8a943a3814381a08150818031 box17503_8_gram1547_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a28554a182a090a89183a943a25193a853a8 box17503_8_gram1547_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a285 box17503_8_gram1547_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0 box17503_8_gram1547_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a0 box17503_8_gram1547_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x931093a890a891a49052a9419541a980918095a892a8a285 box17503_8_gram1547_run40_eq (box17503_8_gram1547_run48_eq))))))

def box17503_8_gram1547 : Tree 11 := .close 52 0x931093a890a891a49052a9419541a980918095a892a8a28591a4905282a0a98092a8a285905282a092a8a2859285954354a182a0a28582a0a28551a482a0a28582a0a28582a0a28554a182a090a89183a943a25193a853a851a850a8a943a3814381a08150818031
private theorem box17503_8_gram1547_checked : box17503_8_gram1547.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1545_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1547_run (by decide +kernel)

def box17503_8_gram1545 : Tree 11 := .split 14 0x93a8a251a94151a4918354a1938151a851a4918484a154a1a341a041 1 8 (161374410411196) box17503_8_gram1546 box17503_8_gram1547
private theorem box17503_8_gram1545_checked : box17503_8_gram1545.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1539_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1545_run box17503_8_gram1545_left_eq box17503_8_gram1545_right_eq box17503_8_gram1546_checked box17503_8_gram1547_checked

def box17503_8_gram1539 : Tree 11 := .split 2 0x95a8a285 1 10 (160217974637284) box17503_8_gram1540 box17503_8_gram1545
private theorem box17503_8_gram1539_checked : box17503_8_gram1539.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1538_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1539_run box17503_8_gram1539_left_eq box17503_8_gram1539_right_eq box17503_8_gram1540_checked box17503_8_gram1545_checked

private def box17503_8_gram1548_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1538_right.bind (run row17503Orientation.signs 2 0x938195a8))).map Grid.toRows)
private def box17503_8_gram1548_run0 : Option (Grid 11) := box17503_8_gram1548_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1548_run0_eq : (box17503_8_gram1538_right.bind (run row17503Orientation.signs 2 0x938195a8)) = box17503_8_gram1548_run0 := by decide +kernel

private theorem box17503_8_gram1548_run : box17503_8_gram1538_right.bind (run row17503Orientation.signs 2 0x938195a8) = box17503_8_gram1548_run0 :=
  box17503_8_gram1548_run0_eq

private def box17503_8_gram1548_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1548_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1548_left : Option (Grid 11) := box17503_8_gram1548_leftRows.map Grid.ofRows
private theorem box17503_8_gram1548_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1548_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1548_left := by decide +kernel

private def box17503_8_gram1548_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1548_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1548_right : Option (Grid 11) := box17503_8_gram1548_rightRows.map Grid.ofRows
private theorem box17503_8_gram1548_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1548_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1548_right := by decide +kernel

private def box17503_8_gram1549_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1548_left.bind (run row17503Orientation.signs 8 0x93a854a16571a94175a851a851a49184918384a154a1a381))).map Grid.toRows)
private def box17503_8_gram1549_run0 : Option (Grid 11) := box17503_8_gram1549_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1549_run0_eq : (box17503_8_gram1548_left.bind (run row17503Orientation.signs 8 0x93a854a16571a94175a851a851a49184918384a154a1a381)) = box17503_8_gram1549_run0 := by decide +kernel

private def box17503_8_gram1549_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1549_run0.bind (run row17503Orientation.signs 4 0x93a854a16571a941))).map Grid.toRows)
private def box17503_8_gram1549_run8 : Option (Grid 11) := box17503_8_gram1549_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1549_run8_eq : (box17503_8_gram1549_run0.bind (run row17503Orientation.signs 4 0x93a854a16571a941)) = box17503_8_gram1549_run8 := by decide +kernel

private theorem box17503_8_gram1549_run : box17503_8_gram1548_left.bind (run row17503Orientation.signs 12 0x93a854a16571a94175a851a851a49184918384a154a1a381) = box17503_8_gram1549_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x93a854a16571a94175a851a851a49184918384a154a1a381 box17503_8_gram1549_run0_eq (box17503_8_gram1549_run8_eq)

private def box17503_8_gram1549_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1549_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1549_left : Option (Grid 11) := box17503_8_gram1549_leftRows.map Grid.ofRows
private theorem box17503_8_gram1549_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1549_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1549_left := by decide +kernel

private def box17503_8_gram1549_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1549_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1549_right : Option (Grid 11) := box17503_8_gram1549_rightRows.map Grid.ofRows
private theorem box17503_8_gram1549_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1549_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1549_right := by decide +kernel

private def box17503_8_gram1550_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1549_left.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a8328586949184a94384a082a0a380645053a850a8a3814381a0814081a2518031))).map Grid.toRows)
private def box17503_8_gram1550_run0 : Option (Grid 11) := box17503_8_gram1550_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1550_run0_eq : (box17503_8_gram1549_left.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a8328586949184a94384a082a0a380645053a850a8a3814381a0814081a2518031)) = box17503_8_gram1550_run0 := by decide +kernel

private def box17503_8_gram1550_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1550_run0.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a8328586949184a94384a082a0a3806450))).map Grid.toRows)
private def box17503_8_gram1550_run8 : Option (Grid 11) := box17503_8_gram1550_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1550_run8_eq : (box17503_8_gram1550_run0.bind (run row17503Orientation.signs 8 0x90629231213093a890a860a8328586949184a94384a082a0a3806450)) = box17503_8_gram1550_run8 := by decide +kernel

private def box17503_8_gram1550_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1550_run8.bind (run row17503Orientation.signs 6 0x90629231213093a890a860a8))).map Grid.toRows)
private def box17503_8_gram1550_run16 : Option (Grid 11) := box17503_8_gram1550_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1550_run16_eq : (box17503_8_gram1550_run8.bind (run row17503Orientation.signs 6 0x90629231213093a890a860a8)) = box17503_8_gram1550_run16 := by decide +kernel

private theorem box17503_8_gram1550_run : box17503_8_gram1549_left.bind (run row17503Orientation.signs 22 0x90629231213093a890a860a8328586949184a94384a082a0a380645053a850a8a3814381a0814081a2518031) = box17503_8_gram1550_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x90629231213093a890a860a8328586949184a94384a082a0a380645053a850a8a3814381a0814081a2518031 box17503_8_gram1550_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x90629231213093a890a860a8328586949184a94384a082a0a3806450 box17503_8_gram1550_run8_eq (box17503_8_gram1550_run16_eq))

def box17503_8_gram1550 : Tree 11 := .close 22 0x90629231213093a890a860a8328586949184a94384a082a0a380645053a850a8a3814381a0814081a2518031
private theorem box17503_8_gram1550_checked : box17503_8_gram1550.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1549_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1550_run (by decide +kernel)

private def box17503_8_gram1551_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1549_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a16571403175a893a853a851a850a84398918487a3a94384a1a3814381a081508142518031))).map Grid.toRows)
private def box17503_8_gram1551_run0 : Option (Grid 11) := box17503_8_gram1551_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1551_run0_eq : (box17503_8_gram1549_right.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a16571403175a893a853a851a850a84398918487a3a94384a1a3814381a081508142518031)) = box17503_8_gram1551_run0 := by decide +kernel

private def box17503_8_gram1551_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1551_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a16571403175a893a853a851a850a84398918487a3))).map Grid.toRows)
private def box17503_8_gram1551_run8 : Option (Grid 11) := box17503_8_gram1551_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1551_run8_eq : (box17503_8_gram1551_run0.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a16571403175a893a853a851a850a84398918487a3)) = box17503_8_gram1551_run8 := by decide +kernel

private def box17503_8_gram1551_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1551_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a165714031))).map Grid.toRows)
private def box17503_8_gram1551_run16 : Option (Grid 11) := box17503_8_gram1551_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1551_run16_eq : (box17503_8_gram1551_run8.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a165714031)) = box17503_8_gram1551_run16 := by decide +kernel

private def box17503_8_gram1551_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1551_run16.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a84296869432544251a941))).map Grid.toRows)
private def box17503_8_gram1551_run24 : Option (Grid 11) := box17503_8_gram1551_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1551_run24_eq : (box17503_8_gram1551_run16.bind (run row17503Orientation.signs 8 0x906292313240213091a890a860a84296869432544251a941)) = box17503_8_gram1551_run24 := by decide +kernel

private def box17503_8_gram1551_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1551_run24.bind (run row17503Orientation.signs 4 0x9062923132402130))).map Grid.toRows)
private def box17503_8_gram1551_run32 : Option (Grid 11) := box17503_8_gram1551_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1551_run32_eq : (box17503_8_gram1551_run24.bind (run row17503Orientation.signs 4 0x9062923132402130)) = box17503_8_gram1551_run32 := by decide +kernel

private theorem box17503_8_gram1551_run : box17503_8_gram1549_right.bind (run row17503Orientation.signs 36 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a16571403175a893a853a851a850a84398918487a3a94384a1a3814381a081508142518031) = box17503_8_gram1551_run32 :=
  run_from_eq row17503Orientation.signs 8 28 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a16571403175a893a853a851a850a84398918487a3a94384a1a3814381a081508142518031 box17503_8_gram1551_run0_eq (run_from_eq row17503Orientation.signs 8 20 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a16571403175a893a853a851a850a84398918487a3 box17503_8_gram1551_run8_eq (run_from_eq row17503Orientation.signs 8 12 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a165714031 box17503_8_gram1551_run16_eq (run_from_eq row17503Orientation.signs 8 4 0x906292313240213091a890a860a84296869432544251a941 box17503_8_gram1551_run24_eq (box17503_8_gram1551_run32_eq))))

def box17503_8_gram1551 : Tree 11 := .close 36 0x906292313240213091a890a860a84296869432544251a9419231645021303254918354a16571403175a893a853a851a850a84398918487a3a94384a1a3814381a081508142518031
private theorem box17503_8_gram1551_checked : box17503_8_gram1551.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1549_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1551_run (by decide +kernel)

def box17503_8_gram1549 : Tree 11 := .split 12 0x93a854a16571a94175a851a851a49184918384a154a1a381 1 8 (161374410411196) box17503_8_gram1550 box17503_8_gram1551
private theorem box17503_8_gram1549_checked : box17503_8_gram1549.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1548_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1549_run box17503_8_gram1549_left_eq box17503_8_gram1549_right_eq box17503_8_gram1550_checked box17503_8_gram1551_checked

private def box17503_8_gram1552_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1548_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94151a4918354a151a851a4918484a1a341a041))).map Grid.toRows)
private def box17503_8_gram1552_run0 : Option (Grid 11) := box17503_8_gram1552_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1552_run0_eq : (box17503_8_gram1548_right.bind (run row17503Orientation.signs 8 0x93a851a454a1a251a94151a4918354a151a851a4918484a1a341a041)) = box17503_8_gram1552_run0 := by decide +kernel

private def box17503_8_gram1552_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1552_run0.bind (run row17503Orientation.signs 6 0x93a851a454a1a251a94151a4))).map Grid.toRows)
private def box17503_8_gram1552_run8 : Option (Grid 11) := box17503_8_gram1552_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1552_run8_eq : (box17503_8_gram1552_run0.bind (run row17503Orientation.signs 6 0x93a851a454a1a251a94151a4)) = box17503_8_gram1552_run8 := by decide +kernel

private theorem box17503_8_gram1552_run : box17503_8_gram1548_right.bind (run row17503Orientation.signs 14 0x93a851a454a1a251a94151a4918354a151a851a4918484a1a341a041) = box17503_8_gram1552_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x93a851a454a1a251a94151a4918354a151a851a4918484a1a341a041 box17503_8_gram1552_run0_eq (box17503_8_gram1552_run8_eq)

private def box17503_8_gram1552_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1552_run8 0 0 1 8 (161374410411196) false).map Grid.toRows)
private def box17503_8_gram1552_left : Option (Grid 11) := box17503_8_gram1552_leftRows.map Grid.ofRows
private theorem box17503_8_gram1552_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1552_run8 0 0 1 8 (161374410411196) false = box17503_8_gram1552_left := by decide +kernel

private def box17503_8_gram1552_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1552_run8 0 0 1 8 (161374410411196) true).map Grid.toRows)
private def box17503_8_gram1552_right : Option (Grid 11) := box17503_8_gram1552_rightRows.map Grid.ofRows
private theorem box17503_8_gram1552_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1552_run8 0 0 1 8 (161374410411196) true = box17503_8_gram1552_right := by decide +kernel

private def box17503_8_gram1553_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1552_left.bind (run row17503Orientation.signs 8 0x90626032923121303210219321303285918484a082a093a853a890a8a94340a1a3814381a0818031))).map Grid.toRows)
private def box17503_8_gram1553_run0 : Option (Grid 11) := box17503_8_gram1553_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1553_run0_eq : (box17503_8_gram1552_left.bind (run row17503Orientation.signs 8 0x90626032923121303210219321303285918484a082a093a853a890a8a94340a1a3814381a0818031)) = box17503_8_gram1553_run0 := by decide +kernel

private def box17503_8_gram1553_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1553_run0.bind (run row17503Orientation.signs 8 0x90626032923121303210219321303285918484a082a093a8))).map Grid.toRows)
private def box17503_8_gram1553_run8 : Option (Grid 11) := box17503_8_gram1553_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1553_run8_eq : (box17503_8_gram1553_run0.bind (run row17503Orientation.signs 8 0x90626032923121303210219321303285918484a082a093a8)) = box17503_8_gram1553_run8 := by decide +kernel

private def box17503_8_gram1553_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1553_run8.bind (run row17503Orientation.signs 4 0x9062603292312130))).map Grid.toRows)
private def box17503_8_gram1553_run16 : Option (Grid 11) := box17503_8_gram1553_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1553_run16_eq : (box17503_8_gram1553_run8.bind (run row17503Orientation.signs 4 0x9062603292312130)) = box17503_8_gram1553_run16 := by decide +kernel

private theorem box17503_8_gram1553_run : box17503_8_gram1552_left.bind (run row17503Orientation.signs 20 0x90626032923121303210219321303285918484a082a093a853a890a8a94340a1a3814381a0818031) = box17503_8_gram1553_run16 :=
  run_from_eq row17503Orientation.signs 8 12 0x90626032923121303210219321303285918484a082a093a853a890a8a94340a1a3814381a0818031 box17503_8_gram1553_run0_eq (run_from_eq row17503Orientation.signs 8 4 0x90626032923121303210219321303285918484a082a093a8 box17503_8_gram1553_run8_eq (box17503_8_gram1553_run16_eq))

def box17503_8_gram1553 : Tree 11 := .close 20 0x90626032923121303210219321303285918484a082a093a853a890a8a94340a1a3814381a0818031
private theorem box17503_8_gram1553_checked : box17503_8_gram1553.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1552_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1553_run (by decide +kernel)

private def box17503_8_gram1554_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1552_right.bind (run row17503Orientation.signs 8 0x84104098905250819251405195412150928551a49183954354a1538182a093a891a851a850a8a94384a1a3814381a08150818031))).map Grid.toRows)
private def box17503_8_gram1554_run0 : Option (Grid 11) := box17503_8_gram1554_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1554_run0_eq : (box17503_8_gram1552_right.bind (run row17503Orientation.signs 8 0x84104098905250819251405195412150928551a49183954354a1538182a093a891a851a850a8a94384a1a3814381a08150818031)) = box17503_8_gram1554_run0 := by decide +kernel

private def box17503_8_gram1554_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1554_run0.bind (run row17503Orientation.signs 8 0x84104098905250819251405195412150928551a49183954354a1538182a093a891a851a8))).map Grid.toRows)
private def box17503_8_gram1554_run8 : Option (Grid 11) := box17503_8_gram1554_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1554_run8_eq : (box17503_8_gram1554_run0.bind (run row17503Orientation.signs 8 0x84104098905250819251405195412150928551a49183954354a1538182a093a891a851a8)) = box17503_8_gram1554_run8 := by decide +kernel

private def box17503_8_gram1554_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1554_run8.bind (run row17503Orientation.signs 8 0x84104098905250819251405195412150928551a4))).map Grid.toRows)
private def box17503_8_gram1554_run16 : Option (Grid 11) := box17503_8_gram1554_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1554_run16_eq : (box17503_8_gram1554_run8.bind (run row17503Orientation.signs 8 0x84104098905250819251405195412150928551a4)) = box17503_8_gram1554_run16 := by decide +kernel

private def box17503_8_gram1554_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1554_run16.bind (run row17503Orientation.signs 2 0x84104098))).map Grid.toRows)
private def box17503_8_gram1554_run24 : Option (Grid 11) := box17503_8_gram1554_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1554_run24_eq : (box17503_8_gram1554_run16.bind (run row17503Orientation.signs 2 0x84104098)) = box17503_8_gram1554_run24 := by decide +kernel

private theorem box17503_8_gram1554_run : box17503_8_gram1552_right.bind (run row17503Orientation.signs 26 0x84104098905250819251405195412150928551a49183954354a1538182a093a891a851a850a8a94384a1a3814381a08150818031) = box17503_8_gram1554_run24 :=
  run_from_eq row17503Orientation.signs 8 18 0x84104098905250819251405195412150928551a49183954354a1538182a093a891a851a850a8a94384a1a3814381a08150818031 box17503_8_gram1554_run0_eq (run_from_eq row17503Orientation.signs 8 10 0x84104098905250819251405195412150928551a49183954354a1538182a093a891a851a8 box17503_8_gram1554_run8_eq (run_from_eq row17503Orientation.signs 8 2 0x84104098905250819251405195412150928551a4 box17503_8_gram1554_run16_eq (box17503_8_gram1554_run24_eq)))

def box17503_8_gram1554 : Tree 11 := .close 26 0x84104098905250819251405195412150928551a49183954354a1538182a093a891a851a850a8a94384a1a3814381a08150818031
private theorem box17503_8_gram1554_checked : box17503_8_gram1554.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1552_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1554_run (by decide +kernel)

def box17503_8_gram1552 : Tree 11 := .split 14 0x93a851a454a1a251a94151a4918354a151a851a4918484a1a341a041 1 8 (161374410411196) box17503_8_gram1553 box17503_8_gram1554
private theorem box17503_8_gram1552_checked : box17503_8_gram1552.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1548_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1552_run box17503_8_gram1552_left_eq box17503_8_gram1552_right_eq box17503_8_gram1553_checked box17503_8_gram1554_checked

def box17503_8_gram1548 : Tree 11 := .split 2 0x938195a8 1 10 (160217974637284) box17503_8_gram1549 box17503_8_gram1552
private theorem box17503_8_gram1548_checked : box17503_8_gram1548.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1538_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1548_run box17503_8_gram1548_left_eq box17503_8_gram1548_right_eq box17503_8_gram1549_checked box17503_8_gram1552_checked

def box17503_8_gram1538 : Tree 11 := .split 4 0x9031918484a19381 8 10 (-8743795089182) box17503_8_gram1539 box17503_8_gram1548
private theorem box17503_8_gram1538_checked : box17503_8_gram1538.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1537_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1538_run box17503_8_gram1538_left_eq box17503_8_gram1538_right_eq box17503_8_gram1539_checked box17503_8_gram1548_checked

private def box17503_8_gram1555_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1537_right.bind (run row17503Orientation.signs 3 0x938191a49183))).map Grid.toRows)
private def box17503_8_gram1555_run0 : Option (Grid 11) := box17503_8_gram1555_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1555_run0_eq : (box17503_8_gram1537_right.bind (run row17503Orientation.signs 3 0x938191a49183)) = box17503_8_gram1555_run0 := by decide +kernel

private theorem box17503_8_gram1555_run : box17503_8_gram1537_right.bind (run row17503Orientation.signs 3 0x938191a49183) = box17503_8_gram1555_run0 :=
  box17503_8_gram1555_run0_eq

private def box17503_8_gram1555_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1555_run0 0 0 8 10 (-8743795089182) false).map Grid.toRows)
private def box17503_8_gram1555_left : Option (Grid 11) := box17503_8_gram1555_leftRows.map Grid.ofRows
private theorem box17503_8_gram1555_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1555_run0 0 0 8 10 (-8743795089182) false = box17503_8_gram1555_left := by decide +kernel

private def box17503_8_gram1555_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1555_run0 0 0 8 10 (-8743795089182) true).map Grid.toRows)
private def box17503_8_gram1555_right : Option (Grid 11) := box17503_8_gram1555_rightRows.map Grid.ofRows
private theorem box17503_8_gram1555_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1555_run0 0 0 8 10 (-8743795089182) true = box17503_8_gram1555_right := by decide +kernel

private def box17503_8_gram1556_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1555_left.bind (run row17503Orientation.signs 1 0x95a8))).map Grid.toRows)
private def box17503_8_gram1556_run0 : Option (Grid 11) := box17503_8_gram1556_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1556_run0_eq : (box17503_8_gram1555_left.bind (run row17503Orientation.signs 1 0x95a8)) = box17503_8_gram1556_run0 := by decide +kernel

private theorem box17503_8_gram1556_run : box17503_8_gram1555_left.bind (run row17503Orientation.signs 1 0x95a8) = box17503_8_gram1556_run0 :=
  box17503_8_gram1556_run0_eq

private def box17503_8_gram1556_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1556_run0 0 0 1 10 (160217974637284) false).map Grid.toRows)
private def box17503_8_gram1556_left : Option (Grid 11) := box17503_8_gram1556_leftRows.map Grid.ofRows
private theorem box17503_8_gram1556_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1556_run0 0 0 1 10 (160217974637284) false = box17503_8_gram1556_left := by decide +kernel

private def box17503_8_gram1556_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1556_run0 0 0 1 10 (160217974637284) true).map Grid.toRows)
private def box17503_8_gram1556_right : Option (Grid 11) := box17503_8_gram1556_rightRows.map Grid.ofRows
private theorem box17503_8_gram1556_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1556_run0 0 0 1 10 (160217974637284) true = box17503_8_gram1556_right := by decide +kernel

private def box17503_8_gram1557_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1556_left.bind (run row17503Orientation.signs 8 0x93a8a94151a4918354a193a8a94151a891a451a4918384a154a1a371a941))).map Grid.toRows)
private def box17503_8_gram1557_run0 : Option (Grid 11) := box17503_8_gram1557_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1557_run0_eq : (box17503_8_gram1556_left.bind (run row17503Orientation.signs 8 0x93a8a94151a4918354a193a8a94151a891a451a4918384a154a1a371a941)) = box17503_8_gram1557_run0 := by decide +kernel

private def box17503_8_gram1557_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1557_run0.bind (run row17503Orientation.signs 7 0x93a8a94151a4918354a193a8a941))).map Grid.toRows)
private def box17503_8_gram1557_run8 : Option (Grid 11) := box17503_8_gram1557_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1557_run8_eq : (box17503_8_gram1557_run0.bind (run row17503Orientation.signs 7 0x93a8a94151a4918354a193a8a941)) = box17503_8_gram1557_run8 := by decide +kernel

private theorem box17503_8_gram1557_run : box17503_8_gram1556_left.bind (run row17503Orientation.signs 15 0x93a8a94151a4918354a193a8a94151a891a451a4918384a154a1a371a941) = box17503_8_gram1557_run8 :=
  run_from_eq row17503Orientation.signs 8 7 0x93a8a94151a4918354a193a8a94151a891a451a4918384a154a1a371a941 box17503_8_gram1557_run0_eq (box17503_8_gram1557_run8_eq)

private def box17503_8_gram1557_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1557_run8 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1557_left : Option (Grid 11) := box17503_8_gram1557_leftRows.map Grid.ofRows
private theorem box17503_8_gram1557_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1557_run8 0 0 1 8 (185849149819938) false = box17503_8_gram1557_left := by decide +kernel

private def box17503_8_gram1557_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1557_run8 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1557_right : Option (Grid 11) := box17503_8_gram1557_rightRows.map Grid.ofRows
private theorem box17503_8_gram1557_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1557_run8 0 0 1 8 (185849149819938) true = box17503_8_gram1557_right := by decide +kernel

private def box17503_8_gram1558_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1557_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4918354a1a251a94193a851a891849183a94384a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_8_gram1558_run0 : Option (Grid 11) := box17503_8_gram1558_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1558_run0_eq : (box17503_8_gram1557_left.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4918354a1a251a94193a851a891849183a94384a1a3814381a081508190318031)) = box17503_8_gram1558_run0 := by decide +kernel

private def box17503_8_gram1558_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1558_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4918354a1a251a94193a851a891849183))).map Grid.toRows)
private def box17503_8_gram1558_run8 : Option (Grid 11) := box17503_8_gram1558_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1558_run8_eq : (box17503_8_gram1558_run0.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4918354a1a251a94193a851a891849183)) = box17503_8_gram1558_run8 := by decide +kernel

private def box17503_8_gram1558_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1558_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4))).map Grid.toRows)
private def box17503_8_gram1558_run16 : Option (Grid 11) := box17503_8_gram1558_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1558_run16_eq : (box17503_8_gram1558_run8.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4)) = box17503_8_gram1558_run16 := by decide +kernel

private def box17503_8_gram1558_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1558_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a941))).map Grid.toRows)
private def box17503_8_gram1558_run24 : Option (Grid 11) := box17503_8_gram1558_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1558_run24_eq : (box17503_8_gram1558_run16.bind (run row17503Orientation.signs 8 0x93a891a89183a94193a891a8a94191a89183a941)) = box17503_8_gram1558_run24 := by decide +kernel

private def box17503_8_gram1558_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1558_run24.bind (run row17503Orientation.signs 2 0x93a891a8))).map Grid.toRows)
private def box17503_8_gram1558_run32 : Option (Grid 11) := box17503_8_gram1558_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1558_run32_eq : (box17503_8_gram1558_run24.bind (run row17503Orientation.signs 2 0x93a891a8)) = box17503_8_gram1558_run32 := by decide +kernel

private theorem box17503_8_gram1558_run : box17503_8_gram1557_left.bind (run row17503Orientation.signs 34 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4918354a1a251a94193a851a891849183a94384a1a3814381a081508190318031) = box17503_8_gram1558_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4918354a1a251a94193a851a891849183a94384a1a3814381a081508190318031 box17503_8_gram1558_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4918354a1a251a94193a851a891849183 box17503_8_gram1558_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4 box17503_8_gram1558_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x93a891a89183a94193a891a8a94191a89183a941 box17503_8_gram1558_run24_eq (box17503_8_gram1558_run32_eq))))

private def box17503_8_gram1558_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1558_run32 0 0 1 10 (153906550489446) false).map Grid.toRows)
private def box17503_8_gram1558_left : Option (Grid 11) := box17503_8_gram1558_leftRows.map Grid.ofRows
private theorem box17503_8_gram1558_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1558_run32 0 0 1 10 (153906550489446) false = box17503_8_gram1558_left := by decide +kernel

private def box17503_8_gram1558_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1558_run32 0 0 1 10 (153906550489446) true).map Grid.toRows)
private def box17503_8_gram1558_right : Option (Grid 11) := box17503_8_gram1558_rightRows.map Grid.ofRows
private theorem box17503_8_gram1558_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1558_run32 0 0 1 10 (153906550489446) true = box17503_8_gram1558_right := by decide +kernel

private def box17503_8_gram1559_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1558_left.bind (run row17503Orientation.signs 8 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a941954182a091a851a850a84398928551a4918384a154a140a1a381a081a251a9419541))).map Grid.toRows)
private def box17503_8_gram1559_run0 : Option (Grid 11) := box17503_8_gram1559_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1559_run0_eq : (box17503_8_gram1558_left.bind (run row17503Orientation.signs 8 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a941954182a091a851a850a84398928551a4918384a154a140a1a381a081a251a9419541)) = box17503_8_gram1559_run0 := by decide +kernel

private def box17503_8_gram1559_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1559_run0.bind (run row17503Orientation.signs 8 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a941954182a091a851a850a84398928551a49183))).map Grid.toRows)
private def box17503_8_gram1559_run8 : Option (Grid 11) := box17503_8_gram1559_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1559_run8_eq : (box17503_8_gram1559_run0.bind (run row17503Orientation.signs 8 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a941954182a091a851a850a84398928551a49183)) = box17503_8_gram1559_run8 := by decide +kernel

private def box17503_8_gram1559_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1559_run8.bind (run row17503Orientation.signs 8 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a9419541))).map Grid.toRows)
private def box17503_8_gram1559_run16 : Option (Grid 11) := box17503_8_gram1559_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1559_run16_eq : (box17503_8_gram1559_run8.bind (run row17503Orientation.signs 8 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a9419541)) = box17503_8_gram1559_run16 := by decide +kernel

private def box17503_8_gram1559_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1559_run16.bind (run row17503Orientation.signs 8 0x80944093905240a1438195418490918093a891a890a8))).map Grid.toRows)
private def box17503_8_gram1559_run24 : Option (Grid 11) := box17503_8_gram1559_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1559_run24_eq : (box17503_8_gram1559_run16.bind (run row17503Orientation.signs 8 0x80944093905240a1438195418490918093a891a890a8)) = box17503_8_gram1559_run24 := by decide +kernel

private def box17503_8_gram1559_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1559_run24.bind (run row17503Orientation.signs 3 0x809440939052))).map Grid.toRows)
private def box17503_8_gram1559_run32 : Option (Grid 11) := box17503_8_gram1559_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1559_run32_eq : (box17503_8_gram1559_run24.bind (run row17503Orientation.signs 3 0x809440939052)) = box17503_8_gram1559_run32 := by decide +kernel

private theorem box17503_8_gram1559_run : box17503_8_gram1558_left.bind (run row17503Orientation.signs 35 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a941954182a091a851a850a84398928551a4918384a154a140a1a381a081a251a9419541) = box17503_8_gram1559_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a941954182a091a851a850a84398928551a4918384a154a140a1a381a081a251a9419541 box17503_8_gram1559_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a941954182a091a851a850a84398928551a49183 box17503_8_gram1559_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a9419541 box17503_8_gram1559_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x80944093905240a1438195418490918093a891a890a8 box17503_8_gram1559_run24_eq (box17503_8_gram1559_run32_eq))))

def box17503_8_gram1559 : Tree 11 := .close 35 0x80944093905240a1438195418490918093a891a890a850a8a098928551a4905254a1a941954182a091a851a850a84398928551a4918384a154a140a1a381a081a251a9419541
private theorem box17503_8_gram1559_checked : box17503_8_gram1559.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1558_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1559_run (by decide +kernel)

private def box17503_8_gram1560_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1558_right.bind (run row17503Orientation.signs 8 0x905295419180905254a15081954190a850a8928551a454a1a9419541))).map Grid.toRows)
private def box17503_8_gram1560_run0 : Option (Grid 11) := box17503_8_gram1560_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1560_run0_eq : (box17503_8_gram1558_right.bind (run row17503Orientation.signs 8 0x905295419180905254a15081954190a850a8928551a454a1a9419541)) = box17503_8_gram1560_run0 := by decide +kernel

private def box17503_8_gram1560_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1560_run0.bind (run row17503Orientation.signs 6 0x905295419180905254a15081))).map Grid.toRows)
private def box17503_8_gram1560_run8 : Option (Grid 11) := box17503_8_gram1560_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1560_run8_eq : (box17503_8_gram1560_run0.bind (run row17503Orientation.signs 6 0x905295419180905254a15081)) = box17503_8_gram1560_run8 := by decide +kernel

private theorem box17503_8_gram1560_run : box17503_8_gram1558_right.bind (run row17503Orientation.signs 14 0x905295419180905254a15081954190a850a8928551a454a1a9419541) = box17503_8_gram1560_run8 :=
  run_from_eq row17503Orientation.signs 8 6 0x905295419180905254a15081954190a850a8928551a454a1a9419541 box17503_8_gram1560_run0_eq (box17503_8_gram1560_run8_eq)

def box17503_8_gram1560 : Tree 11 := .close 14 0x905295419180905254a15081954190a850a8928551a454a1a9419541
private theorem box17503_8_gram1560_checked : box17503_8_gram1560.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1558_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1560_run (by decide +kernel)

def box17503_8_gram1558 : Tree 11 := .split 34 0x93a891a89183a94193a891a8a94191a89183a94193a891a8a94191a8a94182a091a851a4918354a1a251a94193a851a891849183a94384a1a3814381a081508190318031 1 10 (153906550489446) box17503_8_gram1559 box17503_8_gram1560
private theorem box17503_8_gram1558_checked : box17503_8_gram1558.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1557_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1558_run box17503_8_gram1558_left_eq box17503_8_gram1558_right_eq box17503_8_gram1559_checked box17503_8_gram1560_checked

private def box17503_8_gram1561_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1557_right.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031))).map Grid.toRows)
private def box17503_8_gram1561_run0 : Option (Grid 11) := box17503_8_gram1561_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1561_run0_eq : (box17503_8_gram1557_right.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031)) = box17503_8_gram1561_run0 := by decide +kernel

private def box17503_8_gram1561_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1561_run0.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a943))).map Grid.toRows)
private def box17503_8_gram1561_run8 : Option (Grid 11) := box17503_8_gram1561_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1561_run8_eq : (box17503_8_gram1561_run0.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a943)) = box17503_8_gram1561_run8 := by decide +kernel

private def box17503_8_gram1561_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1561_run8.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a9419541))).map Grid.toRows)
private def box17503_8_gram1561_run16 : Option (Grid 11) := box17503_8_gram1561_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1561_run16_eq : (box17503_8_gram1561_run8.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a9419541)) = box17503_8_gram1561_run16 := by decide +kernel

private def box17503_8_gram1561_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1561_run16.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8))).map Grid.toRows)
private def box17503_8_gram1561_run24 : Option (Grid 11) := box17503_8_gram1561_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1561_run24_eq : (box17503_8_gram1561_run16.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8)) = box17503_8_gram1561_run24 := by decide +kernel

private def box17503_8_gram1561_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1561_run24.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a0415041))).map Grid.toRows)
private def box17503_8_gram1561_run32 : Option (Grid 11) := box17503_8_gram1561_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1561_run32_eq : (box17503_8_gram1561_run24.bind (run row17503Orientation.signs 8 0x90844093905240a192519541a0415041)) = box17503_8_gram1561_run32 := by decide +kernel

private theorem box17503_8_gram1561_run : box17503_8_gram1557_right.bind (run row17503Orientation.signs 40 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031) = box17503_8_gram1561_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031 box17503_8_gram1561_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a943 box17503_8_gram1561_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a9419541 box17503_8_gram1561_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x90844093905240a192519541a04150418490918021509130431093a892a890a8 box17503_8_gram1561_run24_eq (box17503_8_gram1561_run32_eq))))

def box17503_8_gram1561 : Tree 11 := .close 40 0x90844093905240a192519541a04150418490918021509130431093a892a890a8409882a5905254a192a1a251a94195415031215053a851a850a891a49183a94384a140a1a3814381a081508190318031
private theorem box17503_8_gram1561_checked : box17503_8_gram1561.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1557_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1561_run (by decide +kernel)

def box17503_8_gram1557 : Tree 11 := .split 15 0x93a8a94151a4918354a193a8a94151a891a451a4918384a154a1a371a941 1 8 (185849149819938) box17503_8_gram1558 box17503_8_gram1561
private theorem box17503_8_gram1557_checked : box17503_8_gram1557.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1556_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1557_run box17503_8_gram1557_left_eq box17503_8_gram1557_right_eq box17503_8_gram1558_checked box17503_8_gram1561_checked

private def box17503_8_gram1562_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1556_right.bind (run row17503Orientation.signs 8 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a1508151a4918354a1503193a884a591a451a454a1a941903153a851a851a49183a371))).map Grid.toRows)
private def box17503_8_gram1562_run0 : Option (Grid 11) := box17503_8_gram1562_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1562_run0_eq : (box17503_8_gram1556_right.bind (run row17503Orientation.signs 8 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a1508151a4918354a1503193a884a591a451a454a1a941903153a851a851a49183a371)) = box17503_8_gram1562_run0 := by decide +kernel

private def box17503_8_gram1562_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1562_run0.bind (run row17503Orientation.signs 8 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a1508151a4918354a1503193a884a591a451a4))).map Grid.toRows)
private def box17503_8_gram1562_run8 : Option (Grid 11) := box17503_8_gram1562_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1562_run8_eq : (box17503_8_gram1562_run0.bind (run row17503Orientation.signs 8 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a1508151a4918354a1503193a884a591a451a4)) = box17503_8_gram1562_run8 := by decide +kernel

private def box17503_8_gram1562_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1562_run8.bind (run row17503Orientation.signs 8 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a15081))).map Grid.toRows)
private def box17503_8_gram1562_run16 : Option (Grid 11) := box17503_8_gram1562_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1562_run16_eq : (box17503_8_gram1562_run8.bind (run row17503Orientation.signs 8 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a15081)) = box17503_8_gram1562_run16 := by decide +kernel

private def box17503_8_gram1562_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1562_run16.bind (run row17503Orientation.signs 7 0x928591a49183954193a8a94191a4))).map Grid.toRows)
private def box17503_8_gram1562_run24 : Option (Grid 11) := box17503_8_gram1562_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1562_run24_eq : (box17503_8_gram1562_run16.bind (run row17503Orientation.signs 7 0x928591a49183954193a8a94191a4)) = box17503_8_gram1562_run24 := by decide +kernel

private theorem box17503_8_gram1562_run : box17503_8_gram1556_right.bind (run row17503Orientation.signs 31 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a1508151a4918354a1503193a884a591a451a454a1a941903153a851a851a49183a371) = box17503_8_gram1562_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a1508151a4918354a1503193a884a591a451a454a1a941903153a851a851a49183a371 box17503_8_gram1562_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a1508151a4918354a1503193a884a591a451a4 box17503_8_gram1562_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a15081 box17503_8_gram1562_run16_eq (box17503_8_gram1562_run24_eq)))

private def box17503_8_gram1562_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1562_run24 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1562_left : Option (Grid 11) := box17503_8_gram1562_leftRows.map Grid.ofRows
private theorem box17503_8_gram1562_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1562_run24 0 0 1 8 (185849149819938) false = box17503_8_gram1562_left := by decide +kernel

private def box17503_8_gram1562_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1562_run24 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1562_right : Option (Grid 11) := box17503_8_gram1562_rightRows.map Grid.ofRows
private theorem box17503_8_gram1562_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1562_run24 0 0 1 8 (185849149819938) true = box17503_8_gram1562_right := by decide +kernel

private def box17503_8_gram1563_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1562_left.bind (run row17503Orientation.signs 8 0x409880944093905240a19541a04150319180913093a891a851a890a840989285a943905284a1a3814381a081508195418031))).map Grid.toRows)
private def box17503_8_gram1563_run0 : Option (Grid 11) := box17503_8_gram1563_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1563_run0_eq : (box17503_8_gram1562_left.bind (run row17503Orientation.signs 8 0x409880944093905240a19541a04150319180913093a891a851a890a840989285a943905284a1a3814381a081508195418031)) = box17503_8_gram1563_run0 := by decide +kernel

private def box17503_8_gram1563_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1563_run0.bind (run row17503Orientation.signs 8 0x409880944093905240a19541a04150319180913093a891a851a890a840989285a943))).map Grid.toRows)
private def box17503_8_gram1563_run8 : Option (Grid 11) := box17503_8_gram1563_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1563_run8_eq : (box17503_8_gram1563_run0.bind (run row17503Orientation.signs 8 0x409880944093905240a19541a04150319180913093a891a851a890a840989285a943)) = box17503_8_gram1563_run8 := by decide +kernel

private def box17503_8_gram1563_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1563_run8.bind (run row17503Orientation.signs 8 0x409880944093905240a19541a04150319180))).map Grid.toRows)
private def box17503_8_gram1563_run16 : Option (Grid 11) := box17503_8_gram1563_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1563_run16_eq : (box17503_8_gram1563_run8.bind (run row17503Orientation.signs 8 0x409880944093905240a19541a04150319180)) = box17503_8_gram1563_run16 := by decide +kernel

private def box17503_8_gram1563_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1563_run16.bind (run row17503Orientation.signs 1 0x4098))).map Grid.toRows)
private def box17503_8_gram1563_run24 : Option (Grid 11) := box17503_8_gram1563_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1563_run24_eq : (box17503_8_gram1563_run16.bind (run row17503Orientation.signs 1 0x4098)) = box17503_8_gram1563_run24 := by decide +kernel

private theorem box17503_8_gram1563_run : box17503_8_gram1562_left.bind (run row17503Orientation.signs 25 0x409880944093905240a19541a04150319180913093a891a851a890a840989285a943905284a1a3814381a081508195418031) = box17503_8_gram1563_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x409880944093905240a19541a04150319180913093a891a851a890a840989285a943905284a1a3814381a081508195418031 box17503_8_gram1563_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x409880944093905240a19541a04150319180913093a891a851a890a840989285a943 box17503_8_gram1563_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x409880944093905240a19541a04150319180 box17503_8_gram1563_run16_eq (box17503_8_gram1563_run24_eq)))

def box17503_8_gram1563 : Tree 11 := .close 25 0x409880944093905240a19541a04150319180913093a891a851a890a840989285a943905284a1a3814381a081508195418031
private theorem box17503_8_gram1563_checked : box17503_8_gram1563.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1562_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1563_run (by decide +kernel)

private def box17503_8_gram1564_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1562_right.bind (run row17503Orientation.signs 1 0x8051))).map Grid.toRows)
private def box17503_8_gram1564_run0 : Option (Grid 11) := box17503_8_gram1564_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1564_run0_eq : (box17503_8_gram1562_right.bind (run row17503Orientation.signs 1 0x8051)) = box17503_8_gram1564_run0 := by decide +kernel

private theorem box17503_8_gram1564_run : box17503_8_gram1562_right.bind (run row17503Orientation.signs 1 0x8051) = box17503_8_gram1564_run0 :=
  box17503_8_gram1564_run0_eq

def box17503_8_gram1564 : Tree 11 := .close 1 0x8051
private theorem box17503_8_gram1564_checked : box17503_8_gram1564.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1562_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1564_run (by decide +kernel)

def box17503_8_gram1562 : Tree 11 := .split 31 0x928591a49183954193a8a94191a4918393a882a5a251a941215054a1508151a4918354a1503193a884a591a451a454a1a941903153a851a851a49183a371 1 8 (185849149819938) box17503_8_gram1563 box17503_8_gram1564
private theorem box17503_8_gram1562_checked : box17503_8_gram1562.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1556_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1562_run box17503_8_gram1562_left_eq box17503_8_gram1562_right_eq box17503_8_gram1563_checked box17503_8_gram1564_checked

def box17503_8_gram1556 : Tree 11 := .split 1 0x95a8 1 10 (160217974637284) box17503_8_gram1557 box17503_8_gram1562
private theorem box17503_8_gram1556_checked : box17503_8_gram1556.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1555_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1556_run box17503_8_gram1556_left_eq box17503_8_gram1556_right_eq box17503_8_gram1557_checked box17503_8_gram1562_checked

private def box17503_8_gram1565_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1555_right.bind (run row17503Orientation.signs 3 0x95a851a89031))).map Grid.toRows)
private def box17503_8_gram1565_run0 : Option (Grid 11) := box17503_8_gram1565_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1565_run0_eq : (box17503_8_gram1555_right.bind (run row17503Orientation.signs 3 0x95a851a89031)) = box17503_8_gram1565_run0 := by decide +kernel

private theorem box17503_8_gram1565_run : box17503_8_gram1555_right.bind (run row17503Orientation.signs 3 0x95a851a89031) = box17503_8_gram1565_run0 :=
  box17503_8_gram1565_run0_eq

private def box17503_8_gram1565_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1565_run0 0 0 1 8 (185849149819938) false).map Grid.toRows)
private def box17503_8_gram1565_left : Option (Grid 11) := box17503_8_gram1565_leftRows.map Grid.ofRows
private theorem box17503_8_gram1565_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1565_run0 0 0 1 8 (185849149819938) false = box17503_8_gram1565_left := by decide +kernel

private def box17503_8_gram1565_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1565_run0 0 0 1 8 (185849149819938) true).map Grid.toRows)
private def box17503_8_gram1565_right : Option (Grid 11) := box17503_8_gram1565_rightRows.map Grid.ofRows
private theorem box17503_8_gram1565_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1565_run0 0 0 1 8 (185849149819938) true = box17503_8_gram1565_right := by decide +kernel

private def box17503_8_gram1566_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1565_left.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a851a8a941a154918354a193a8a94151a851a49184a154918384a154a1a3818031))).map Grid.toRows)
private def box17503_8_gram1566_run0 : Option (Grid 11) := box17503_8_gram1566_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1566_run0_eq : (box17503_8_gram1565_left.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a851a8a941a154918354a193a8a94151a851a49184a154918384a154a1a3818031)) = box17503_8_gram1566_run0 := by decide +kernel

private def box17503_8_gram1566_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1566_run0.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a851a8a941a154918354a193a8a94151a8))).map Grid.toRows)
private def box17503_8_gram1566_run8 : Option (Grid 11) := box17503_8_gram1566_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1566_run8_eq : (box17503_8_gram1566_run0.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a851a8a941a154918354a193a8a94151a8)) = box17503_8_gram1566_run8 := by decide +kernel

private def box17503_8_gram1566_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1566_run8.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a8))).map Grid.toRows)
private def box17503_8_gram1566_run16 : Option (Grid 11) := box17503_8_gram1566_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1566_run16_eq : (box17503_8_gram1566_run8.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a8)) = box17503_8_gram1566_run16 := by decide +kernel

private def box17503_8_gram1566_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1566_run16.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a8))).map Grid.toRows)
private def box17503_8_gram1566_run24 : Option (Grid 11) := box17503_8_gram1566_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1566_run24_eq : (box17503_8_gram1566_run16.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a8)) = box17503_8_gram1566_run24 := by decide +kernel

private def box17503_8_gram1566_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1566_run24.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a8))).map Grid.toRows)
private def box17503_8_gram1566_run32 : Option (Grid 11) := box17503_8_gram1566_run32Rows.map Grid.ofRows
private theorem box17503_8_gram1566_run32_eq : (box17503_8_gram1566_run24.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a8)) = box17503_8_gram1566_run32 := by decide +kernel

private def box17503_8_gram1566_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1566_run32.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8))).map Grid.toRows)
private def box17503_8_gram1566_run40 : Option (Grid 11) := box17503_8_gram1566_run40Rows.map Grid.ofRows
private theorem box17503_8_gram1566_run40_eq : (box17503_8_gram1566_run32.bind (run row17503Orientation.signs 8 0x93a853a891a851a851a4a154918354a1a94193a891a851a8)) = box17503_8_gram1566_run40 := by decide +kernel

private def box17503_8_gram1566_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1566_run40.bind (run row17503Orientation.signs 4 0x93a853a891a851a8))).map Grid.toRows)
private def box17503_8_gram1566_run48 : Option (Grid 11) := box17503_8_gram1566_run48Rows.map Grid.ofRows
private theorem box17503_8_gram1566_run48_eq : (box17503_8_gram1566_run40.bind (run row17503Orientation.signs 4 0x93a853a891a851a8)) = box17503_8_gram1566_run48 := by decide +kernel

private theorem box17503_8_gram1566_run : box17503_8_gram1565_left.bind (run row17503Orientation.signs 52 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a851a8a941a154918354a193a8a94151a851a49184a154918384a154a1a3818031) = box17503_8_gram1566_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a851a8a941a154918354a193a8a94151a851a49184a154918384a154a1a3818031 box17503_8_gram1566_run0_eq (run_from_eq row17503Orientation.signs 8 36 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a851a8a941a154918354a193a8a94151a8 box17503_8_gram1566_run8_eq (run_from_eq row17503Orientation.signs 8 28 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a8 box17503_8_gram1566_run16_eq (run_from_eq row17503Orientation.signs 8 20 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a8 box17503_8_gram1566_run24_eq (run_from_eq row17503Orientation.signs 8 12 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a8 box17503_8_gram1566_run32_eq (run_from_eq row17503Orientation.signs 8 4 0x93a853a891a851a851a4a154918354a1a94193a891a851a8 box17503_8_gram1566_run40_eq (box17503_8_gram1566_run48_eq))))))

private def box17503_8_gram1566_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1566_run48 0 0 1 10 (158745720300847) false).map Grid.toRows)
private def box17503_8_gram1566_left : Option (Grid 11) := box17503_8_gram1566_leftRows.map Grid.ofRows
private theorem box17503_8_gram1566_left_eq : splitChild? row17503Orientation.signs box17503_8_gram1566_run48 0 0 1 10 (158745720300847) false = box17503_8_gram1566_left := by decide +kernel

private def box17503_8_gram1566_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_8_gram1566_run48 0 0 1 10 (158745720300847) true).map Grid.toRows)
private def box17503_8_gram1566_right : Option (Grid 11) := box17503_8_gram1566_rightRows.map Grid.ofRows
private theorem box17503_8_gram1566_right_eq : splitChild? row17503Orientation.signs box17503_8_gram1566_run48 0 0 1 10 (158745720300847) true = box17503_8_gram1566_right := by decide +kernel

private def box17503_8_gram1567_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1566_left.bind (run row17503Orientation.signs 8 0x809484934093905250819251405195419231215093a891a851a890a850a8439851a43254918384a154a1a3814381a08150814251a941))).map Grid.toRows)
private def box17503_8_gram1567_run0 : Option (Grid 11) := box17503_8_gram1567_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1567_run0_eq : (box17503_8_gram1566_left.bind (run row17503Orientation.signs 8 0x809484934093905250819251405195419231215093a891a851a890a850a8439851a43254918384a154a1a3814381a08150814251a941)) = box17503_8_gram1567_run0 := by decide +kernel

private def box17503_8_gram1567_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1567_run0.bind (run row17503Orientation.signs 8 0x809484934093905250819251405195419231215093a891a851a890a850a8439851a432549183))).map Grid.toRows)
private def box17503_8_gram1567_run8 : Option (Grid 11) := box17503_8_gram1567_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1567_run8_eq : (box17503_8_gram1567_run0.bind (run row17503Orientation.signs 8 0x809484934093905250819251405195419231215093a891a851a890a850a8439851a432549183)) = box17503_8_gram1567_run8 := by decide +kernel

private def box17503_8_gram1567_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1567_run8.bind (run row17503Orientation.signs 8 0x809484934093905250819251405195419231215093a8))).map Grid.toRows)
private def box17503_8_gram1567_run16 : Option (Grid 11) := box17503_8_gram1567_run16Rows.map Grid.ofRows
private theorem box17503_8_gram1567_run16_eq : (box17503_8_gram1567_run8.bind (run row17503Orientation.signs 8 0x809484934093905250819251405195419231215093a8)) = box17503_8_gram1567_run16 := by decide +kernel

private def box17503_8_gram1567_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1567_run16.bind (run row17503Orientation.signs 3 0x809484934093))).map Grid.toRows)
private def box17503_8_gram1567_run24 : Option (Grid 11) := box17503_8_gram1567_run24Rows.map Grid.ofRows
private theorem box17503_8_gram1567_run24_eq : (box17503_8_gram1567_run16.bind (run row17503Orientation.signs 3 0x809484934093)) = box17503_8_gram1567_run24 := by decide +kernel

private theorem box17503_8_gram1567_run : box17503_8_gram1566_left.bind (run row17503Orientation.signs 27 0x809484934093905250819251405195419231215093a891a851a890a850a8439851a43254918384a154a1a3814381a08150814251a941) = box17503_8_gram1567_run24 :=
  run_from_eq row17503Orientation.signs 8 19 0x809484934093905250819251405195419231215093a891a851a890a850a8439851a43254918384a154a1a3814381a08150814251a941 box17503_8_gram1567_run0_eq (run_from_eq row17503Orientation.signs 8 11 0x809484934093905250819251405195419231215093a891a851a890a850a8439851a432549183 box17503_8_gram1567_run8_eq (run_from_eq row17503Orientation.signs 8 3 0x809484934093905250819251405195419231215093a8 box17503_8_gram1567_run16_eq (box17503_8_gram1567_run24_eq)))

def box17503_8_gram1567 : Tree 11 := .close 27 0x809484934093905250819251405195419231215093a891a851a890a850a8439851a43254918384a154a1a3814381a08150814251a941
private theorem box17503_8_gram1567_checked : box17503_8_gram1567.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1566_left = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1567_run (by decide +kernel)

private def box17503_8_gram1568_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1566_right.bind (run row17503Orientation.signs 8 0x8094905284a192a15081a2514051954151a850a851a454a1a081))).map Grid.toRows)
private def box17503_8_gram1568_run0 : Option (Grid 11) := box17503_8_gram1568_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1568_run0_eq : (box17503_8_gram1566_right.bind (run row17503Orientation.signs 8 0x8094905284a192a15081a2514051954151a850a851a454a1a081)) = box17503_8_gram1568_run0 := by decide +kernel

private def box17503_8_gram1568_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1568_run0.bind (run row17503Orientation.signs 5 0x8094905284a192a15081))).map Grid.toRows)
private def box17503_8_gram1568_run8 : Option (Grid 11) := box17503_8_gram1568_run8Rows.map Grid.ofRows
private theorem box17503_8_gram1568_run8_eq : (box17503_8_gram1568_run0.bind (run row17503Orientation.signs 5 0x8094905284a192a15081)) = box17503_8_gram1568_run8 := by decide +kernel

private theorem box17503_8_gram1568_run : box17503_8_gram1566_right.bind (run row17503Orientation.signs 13 0x8094905284a192a15081a2514051954151a850a851a454a1a081) = box17503_8_gram1568_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0x8094905284a192a15081a2514051954151a850a851a454a1a081 box17503_8_gram1568_run0_eq (box17503_8_gram1568_run8_eq)

def box17503_8_gram1568 : Tree 11 := .close 13 0x8094905284a192a15081a2514051954151a850a851a454a1a081
private theorem box17503_8_gram1568_checked : box17503_8_gram1568.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1566_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1568_run (by decide +kernel)

def box17503_8_gram1566 : Tree 11 := .split 52 0x93a853a891a851a851a4a154918354a1a94193a891a851a8a154918354a1a381a94193a891a851a851a4a154918354a1a381a94193a891a851a8a154918354a1a381a94193a891a851a8a941a154918354a193a8a94151a851a49184a154918384a154a1a3818031 1 10 (158745720300847) box17503_8_gram1567 box17503_8_gram1568
private theorem box17503_8_gram1566_checked : box17503_8_gram1566.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1565_left = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1566_run box17503_8_gram1566_left_eq box17503_8_gram1566_right_eq box17503_8_gram1567_checked box17503_8_gram1568_checked

private def box17503_8_gram1569_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_8_gram1565_right.bind (run row17503Orientation.signs 8 0xa18551a4a15454a151a8a18551a454a1))).map Grid.toRows)
private def box17503_8_gram1569_run0 : Option (Grid 11) := box17503_8_gram1569_run0Rows.map Grid.ofRows
private theorem box17503_8_gram1569_run0_eq : (box17503_8_gram1565_right.bind (run row17503Orientation.signs 8 0xa18551a4a15454a151a8a18551a454a1)) = box17503_8_gram1569_run0 := by decide +kernel

private theorem box17503_8_gram1569_run : box17503_8_gram1565_right.bind (run row17503Orientation.signs 8 0xa18551a4a15454a151a8a18551a454a1) = box17503_8_gram1569_run0 :=
  box17503_8_gram1569_run0_eq

def box17503_8_gram1569 : Tree 11 := .close 8 0xa18551a4a15454a151a8a18551a454a1
private theorem box17503_8_gram1569_checked : box17503_8_gram1569.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1565_right = true :=
  Tree.checkToFrom_close_eq box17503_8_gram1569_run (by decide +kernel)

def box17503_8_gram1565 : Tree 11 := .split 3 0x95a851a89031 1 8 (185849149819938) box17503_8_gram1566 box17503_8_gram1569
private theorem box17503_8_gram1565_checked : box17503_8_gram1565.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1555_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1565_run box17503_8_gram1565_left_eq box17503_8_gram1565_right_eq box17503_8_gram1566_checked box17503_8_gram1569_checked

def box17503_8_gram1555 : Tree 11 := .split 3 0x938191a49183 8 10 (-8743795089182) box17503_8_gram1556 box17503_8_gram1565
private theorem box17503_8_gram1555_checked : box17503_8_gram1555.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1537_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1555_run box17503_8_gram1555_left_eq box17503_8_gram1555_right_eq box17503_8_gram1556_checked box17503_8_gram1565_checked

def box17503_8_gram1537 : Tree 11 := .split 4 0x84a554a151a451a8 1 8 (173611780115567) box17503_8_gram1538 box17503_8_gram1555
theorem box17503_8_gram1537_checked : box17503_8_gram1537.checkToFrom row17503Orientation.signs (fun _ => false) box17503_8_gram1503_right = true :=
  Tree.checkToFrom_split_eq box17503_8_gram1537_run box17503_8_gram1537_left_eq box17503_8_gram1537_right_eq box17503_8_gram1538_checked box17503_8_gram1555_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
