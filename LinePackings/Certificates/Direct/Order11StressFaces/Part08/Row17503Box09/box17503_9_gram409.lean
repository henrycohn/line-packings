module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box09.Bounds

/-! # Gram checks for row 17503 on coherence interval 9

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_9_gram409_run : box17503_9_gram408_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram408_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram408_left

private def box17503_9_gram409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram408_left 0 0 8 10 (-72774703502951) false).map Grid.toRows)
private def box17503_9_gram409_left : Option (Grid 11) := box17503_9_gram409_leftRows.map Grid.ofRows
private theorem box17503_9_gram409_left_eq : splitChild? row17503Orientation.signs box17503_9_gram408_left 0 0 8 10 (-72774703502951) false = box17503_9_gram409_left := by decide +kernel

private def box17503_9_gram409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram408_left 0 0 8 10 (-72774703502951) true).map Grid.toRows)
private def box17503_9_gram409_right : Option (Grid 11) := box17503_9_gram409_rightRows.map Grid.ofRows
private theorem box17503_9_gram409_right_eq : splitChild? row17503Orientation.signs box17503_9_gram408_left 0 0 8 10 (-72774703502951) true = box17503_9_gram409_right := by decide +kernel

private theorem box17503_9_gram410_run : box17503_9_gram409_left.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram409_left :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram409_left

private def box17503_9_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram409_left 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram410_left : Option (Grid 11) := box17503_9_gram410_leftRows.map Grid.ofRows
private theorem box17503_9_gram410_left_eq : splitChild? row17503Orientation.signs box17503_9_gram409_left 0 0 1 8 (174126806918569) false = box17503_9_gram410_left := by decide +kernel

private def box17503_9_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram409_left 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram410_right : Option (Grid 11) := box17503_9_gram410_rightRows.map Grid.ofRows
private theorem box17503_9_gram410_right_eq : splitChild? row17503Orientation.signs box17503_9_gram409_left 0 0 1 8 (174126806918569) true = box17503_9_gram410_right := by decide +kernel

private def box17503_9_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram410_left.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187a087918371835183708387a140a19381a08175a853a887a39183a083a3818031))).map Grid.toRows)
private def box17503_9_gram411_run0 : Option (Grid 11) := box17503_9_gram411_run0Rows.map Grid.ofRows
private theorem box17503_9_gram411_run0_eq : (box17503_9_gram410_left.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187a087918371835183708387a140a19381a08175a853a887a39183a083a3818031)) = box17503_9_gram411_run0 := by decide +kernel

private def box17503_9_gram411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram411_run0.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187a087918371835183708387a140a19381))).map Grid.toRows)
private def box17503_9_gram411_run8 : Option (Grid 11) := box17503_9_gram411_run8Rows.map Grid.ofRows
private theorem box17503_9_gram411_run8_eq : (box17503_9_gram411_run0.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187a087918371835183708387a140a19381)) = box17503_9_gram411_run8 := by decide +kernel

private def box17503_9_gram411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram411_run8.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187))).map Grid.toRows)
private def box17503_9_gram411_run16 : Option (Grid 11) := box17503_9_gram411_run16Rows.map Grid.ofRows
private theorem box17503_9_gram411_run16_eq : (box17503_9_gram411_run8.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187)) = box17503_9_gram411_run16 := by decide +kernel

private def box17503_9_gram411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram411_run16.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a1))).map Grid.toRows)
private def box17503_9_gram411_run24 : Option (Grid 11) := box17503_9_gram411_run24Rows.map Grid.ofRows
private theorem box17503_9_gram411_run24_eq : (box17503_9_gram411_run16.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a1)) = box17503_9_gram411_run24 := by decide +kernel

private def box17503_9_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram411_run24.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a285))).map Grid.toRows)
private def box17503_9_gram411_run32 : Option (Grid 11) := box17503_9_gram411_run32Rows.map Grid.ofRows
private theorem box17503_9_gram411_run32_eq : (box17503_9_gram411_run24.bind (run row17503Orientation.signs 8 0xa52121a0a1205120a21021a9518750879276a285)) = box17503_9_gram411_run32 := by decide +kernel

private def box17503_9_gram411_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram411_run32.bind (run row17503Orientation.signs 2 0xa52121a0))).map Grid.toRows)
private def box17503_9_gram411_run40 : Option (Grid 11) := box17503_9_gram411_run40Rows.map Grid.ofRows
private theorem box17503_9_gram411_run40_eq : (box17503_9_gram411_run32.bind (run row17503Orientation.signs 2 0xa52121a0)) = box17503_9_gram411_run40 := by decide +kernel

private theorem box17503_9_gram411_run : box17503_9_gram410_left.bind (run row17503Orientation.signs 42 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187a087918371835183708387a140a19381a08175a853a887a39183a083a3818031) = box17503_9_gram411_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187a087918371835183708387a140a19381a08175a853a887a39183a083a3818031 box17503_9_gram411_run0_eq (run_from_eq row17503Orientation.signs 8 26 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187a087918371835183708387a140a19381 box17503_9_gram411_run8_eq (run_from_eq row17503Orientation.signs 8 18 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187 box17503_9_gram411_run16_eq (run_from_eq row17503Orientation.signs 8 10 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a1 box17503_9_gram411_run24_eq (run_from_eq row17503Orientation.signs 8 2 0xa52121a0a1205120a21021a9518750879276a285 box17503_9_gram411_run32_eq (box17503_9_gram411_run40_eq)))))

def box17503_9_gram411 : Tree 11 := .close 42 0xa52121a0a1205120a21021a9518750879276a2857285918484a082a0a97475a184a174a140a197817481a25184a071a851a85187a087918371835183708387a140a19381a08175a853a887a39183a083a3818031
private theorem box17503_9_gram411_checked : box17503_9_gram411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram410_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram411_run (by decide +kernel)

private def box17503_9_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram410_right.bind (run row17503Orientation.signs 8 0x40315183438153a884a1a38184318031))).map Grid.toRows)
private def box17503_9_gram412_run0 : Option (Grid 11) := box17503_9_gram412_run0Rows.map Grid.ofRows
private theorem box17503_9_gram412_run0_eq : (box17503_9_gram410_right.bind (run row17503Orientation.signs 8 0x40315183438153a884a1a38184318031)) = box17503_9_gram412_run0 := by decide +kernel

private theorem box17503_9_gram412_run : box17503_9_gram410_right.bind (run row17503Orientation.signs 8 0x40315183438153a884a1a38184318031) = box17503_9_gram412_run0 :=
  box17503_9_gram412_run0_eq

private def box17503_9_gram412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram412_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram412_left : Option (Grid 11) := box17503_9_gram412_leftRows.map Grid.ofRows
private theorem box17503_9_gram412_left_eq : splitChild? row17503Orientation.signs box17503_9_gram412_run0 0 0 1 10 (60200535394214) false = box17503_9_gram412_left := by decide +kernel

private def box17503_9_gram412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram412_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram412_right : Option (Grid 11) := box17503_9_gram412_rightRows.map Grid.ofRows
private theorem box17503_9_gram412_right_eq : splitChild? row17503Orientation.signs box17503_9_gram412_run0 0 0 1 10 (60200535394214) true = box17503_9_gram412_right := by decide +kernel

private def box17503_9_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram412_left.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a175a175a887a3a381a081a041))).map Grid.toRows)
private def box17503_9_gram413_run0 : Option (Grid 11) := box17503_9_gram413_run0Rows.map Grid.ofRows
private theorem box17503_9_gram413_run0_eq : (box17503_9_gram412_left.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a175a175a887a3a381a081a041)) = box17503_9_gram413_run0 := by decide +kernel

private def box17503_9_gram413_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram413_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087))).map Grid.toRows)
private def box17503_9_gram413_run8 : Option (Grid 11) := box17503_9_gram413_run8Rows.map Grid.ofRows
private theorem box17503_9_gram413_run8_eq : (box17503_9_gram413_run0.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087)) = box17503_9_gram413_run8 := by decide +kernel

private def box17503_9_gram413_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram413_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a05187))).map Grid.toRows)
private def box17503_9_gram413_run16 : Option (Grid 11) := box17503_9_gram413_run16Rows.map Grid.ofRows
private theorem box17503_9_gram413_run16_eq : (box17503_9_gram413_run8.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a05187)) = box17503_9_gram413_run16 := by decide +kernel

private def box17503_9_gram413_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram413_run16.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a0))).map Grid.toRows)
private def box17503_9_gram413_run24 : Option (Grid 11) := box17503_9_gram413_run24Rows.map Grid.ofRows
private theorem box17503_9_gram413_run24_eq : (box17503_9_gram413_run16.bind (run row17503Orientation.signs 8 0x91a491a2a251a941a92121a0927691a2a251725121a0)) = box17503_9_gram413_run24 := by decide +kernel

private def box17503_9_gram413_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram413_run24.bind (run row17503Orientation.signs 3 0x91a491a2a251))).map Grid.toRows)
private def box17503_9_gram413_run32 : Option (Grid 11) := box17503_9_gram413_run32Rows.map Grid.ofRows
private theorem box17503_9_gram413_run32_eq : (box17503_9_gram413_run24.bind (run row17503Orientation.signs 3 0x91a491a2a251)) = box17503_9_gram413_run32 := by decide +kernel

private theorem box17503_9_gram413_run : box17503_9_gram412_left.bind (run row17503Orientation.signs 35 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a175a175a887a3a381a081a041) = box17503_9_gram413_run32 :=
  run_from_eq row17503Orientation.signs 8 27 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a175a175a887a3a381a081a041 box17503_9_gram413_run0_eq (run_from_eq row17503Orientation.signs 8 19 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087 box17503_9_gram413_run8_eq (run_from_eq row17503Orientation.signs 8 11 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a05187 box17503_9_gram413_run16_eq (run_from_eq row17503Orientation.signs 8 3 0x91a491a2a251a941a92121a0927691a2a251725121a0 box17503_9_gram413_run24_eq (box17503_9_gram413_run32_eq))))

def box17503_9_gram413 : Tree 11 := .close 35 0x91a491a2a251a941a92121a0927691a2a251725121a051879276a97475a1a251725121a0518797a475a174a17481a25151a85187a087708387a175a175a887a3a381a081a041
private theorem box17503_9_gram413_checked : box17503_9_gram413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram412_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram413_run (by decide +kernel)

private def box17503_9_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram412_right.bind (run row17503Orientation.signs 2 0xa083a371))).map Grid.toRows)
private def box17503_9_gram414_run0 : Option (Grid 11) := box17503_9_gram414_run0Rows.map Grid.ofRows
private theorem box17503_9_gram414_run0_eq : (box17503_9_gram412_right.bind (run row17503Orientation.signs 2 0xa083a371)) = box17503_9_gram414_run0 := by decide +kernel

private theorem box17503_9_gram414_run : box17503_9_gram412_right.bind (run row17503Orientation.signs 2 0xa083a371) = box17503_9_gram414_run0 :=
  box17503_9_gram414_run0_eq

private def box17503_9_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram414_run0 0 0 8 10 (-85348871611687) false).map Grid.toRows)
private def box17503_9_gram414_left : Option (Grid 11) := box17503_9_gram414_leftRows.map Grid.ofRows
private theorem box17503_9_gram414_left_eq : splitChild? row17503Orientation.signs box17503_9_gram414_run0 0 0 8 10 (-85348871611687) false = box17503_9_gram414_left := by decide +kernel

private def box17503_9_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram414_run0 0 0 8 10 (-85348871611687) true).map Grid.toRows)
private def box17503_9_gram414_right : Option (Grid 11) := box17503_9_gram414_rightRows.map Grid.ofRows
private theorem box17503_9_gram414_right_eq : splitChild? row17503Orientation.signs box17503_9_gram414_run0 0 0 8 10 (-85348871611687) true = box17503_9_gram414_right := by decide +kernel

private def box17503_9_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram414_left.bind (run row17503Orientation.signs 7 0x87a187a575a1a25151a8518353a8))).map Grid.toRows)
private def box17503_9_gram415_run0 : Option (Grid 11) := box17503_9_gram415_run0Rows.map Grid.ofRows
private theorem box17503_9_gram415_run0_eq : (box17503_9_gram414_left.bind (run row17503Orientation.signs 7 0x87a187a575a1a25151a8518353a8)) = box17503_9_gram415_run0 := by decide +kernel

private theorem box17503_9_gram415_run : box17503_9_gram414_left.bind (run row17503Orientation.signs 7 0x87a187a575a1a25151a8518353a8) = box17503_9_gram415_run0 :=
  box17503_9_gram415_run0_eq

private def box17503_9_gram415_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram415_run0 0 0 1 8 (186321595754437) false).map Grid.toRows)
private def box17503_9_gram415_left : Option (Grid 11) := box17503_9_gram415_leftRows.map Grid.ofRows
private theorem box17503_9_gram415_left_eq : splitChild? row17503Orientation.signs box17503_9_gram415_run0 0 0 1 8 (186321595754437) false = box17503_9_gram415_left := by decide +kernel

private def box17503_9_gram415_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram415_run0 0 0 1 8 (186321595754437) true).map Grid.toRows)
private def box17503_9_gram415_right : Option (Grid 11) := box17503_9_gram415_rightRows.map Grid.ofRows
private theorem box17503_9_gram415_right_eq : splitChild? row17503Orientation.signs box17503_9_gram415_run0 0 0 1 8 (186321595754437) true = box17503_9_gram415_right := by decide +kernel

private def box17503_9_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram415_left.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a1a981a251725182a021a05187a087918487a184a1a0818031))).map Grid.toRows)
private def box17503_9_gram416_run0 : Option (Grid 11) := box17503_9_gram416_run0Rows.map Grid.ofRows
private theorem box17503_9_gram416_run0_eq : (box17503_9_gram415_left.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a1a981a251725182a021a05187a087918487a184a1a0818031)) = box17503_9_gram416_run0 := by decide +kernel

private def box17503_9_gram416_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram416_run0.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a1a981a251725182a0))).map Grid.toRows)
private def box17503_9_gram416_run8 : Option (Grid 11) := box17503_9_gram416_run8Rows.map Grid.ofRows
private theorem box17503_9_gram416_run8_eq : (box17503_9_gram416_run0.bind (run row17503Orientation.signs 8 0x92767285976297a175a192a1a981a251725182a0)) = box17503_9_gram416_run8 := by decide +kernel

private def box17503_9_gram416_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram416_run8.bind (run row17503Orientation.signs 2 0x92767285))).map Grid.toRows)
private def box17503_9_gram416_run16 : Option (Grid 11) := box17503_9_gram416_run16Rows.map Grid.ofRows
private theorem box17503_9_gram416_run16_eq : (box17503_9_gram416_run8.bind (run row17503Orientation.signs 2 0x92767285)) = box17503_9_gram416_run16 := by decide +kernel

private theorem box17503_9_gram416_run : box17503_9_gram415_left.bind (run row17503Orientation.signs 18 0x92767285976297a175a192a1a981a251725182a021a05187a087918487a184a1a0818031) = box17503_9_gram416_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x92767285976297a175a192a1a981a251725182a021a05187a087918487a184a1a0818031 box17503_9_gram416_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x92767285976297a175a192a1a981a251725182a0 box17503_9_gram416_run8_eq (box17503_9_gram416_run16_eq))

def box17503_9_gram416 : Tree 11 := .close 18 0x92767285976297a175a192a1a981a251725182a021a05187a087918487a184a1a0818031
private theorem box17503_9_gram416_checked : box17503_9_gram416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram415_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram416_run (by decide +kernel)

private def box17503_9_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram415_right.bind (run row17503Orientation.signs 8 0x512021a9518792769785a285954354a1a9814381725182a021a051a850a89384918484a14381a0818031))).map Grid.toRows)
private def box17503_9_gram417_run0 : Option (Grid 11) := box17503_9_gram417_run0Rows.map Grid.ofRows
private theorem box17503_9_gram417_run0_eq : (box17503_9_gram415_right.bind (run row17503Orientation.signs 8 0x512021a9518792769785a285954354a1a9814381725182a021a051a850a89384918484a14381a0818031)) = box17503_9_gram417_run0 := by decide +kernel

private def box17503_9_gram417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram417_run0.bind (run row17503Orientation.signs 8 0x512021a9518792769785a285954354a1a9814381725182a021a0))).map Grid.toRows)
private def box17503_9_gram417_run8 : Option (Grid 11) := box17503_9_gram417_run8Rows.map Grid.ofRows
private theorem box17503_9_gram417_run8_eq : (box17503_9_gram417_run0.bind (run row17503Orientation.signs 8 0x512021a9518792769785a285954354a1a9814381725182a021a0)) = box17503_9_gram417_run8 := by decide +kernel

private def box17503_9_gram417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram417_run8.bind (run row17503Orientation.signs 5 0x512021a9518792769785))).map Grid.toRows)
private def box17503_9_gram417_run16 : Option (Grid 11) := box17503_9_gram417_run16Rows.map Grid.ofRows
private theorem box17503_9_gram417_run16_eq : (box17503_9_gram417_run8.bind (run row17503Orientation.signs 5 0x512021a9518792769785)) = box17503_9_gram417_run16 := by decide +kernel

private theorem box17503_9_gram417_run : box17503_9_gram415_right.bind (run row17503Orientation.signs 21 0x512021a9518792769785a285954354a1a9814381725182a021a051a850a89384918484a14381a0818031) = box17503_9_gram417_run16 :=
  run_from_eq row17503Orientation.signs 8 13 0x512021a9518792769785a285954354a1a9814381725182a021a051a850a89384918484a14381a0818031 box17503_9_gram417_run0_eq (run_from_eq row17503Orientation.signs 8 5 0x512021a9518792769785a285954354a1a9814381725182a021a0 box17503_9_gram417_run8_eq (box17503_9_gram417_run16_eq))

def box17503_9_gram417 : Tree 11 := .close 21 0x512021a9518792769785a285954354a1a9814381725182a021a051a850a89384918484a14381a0818031
private theorem box17503_9_gram417_checked : box17503_9_gram417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram415_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram417_run (by decide +kernel)

def box17503_9_gram415 : Tree 11 := .split 7 0x87a187a575a1a25151a8518353a8 1 8 (186321595754437) box17503_9_gram416 box17503_9_gram417
private theorem box17503_9_gram415_checked : box17503_9_gram415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram414_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram415_run box17503_9_gram415_left_eq box17503_9_gram415_right_eq box17503_9_gram416_checked box17503_9_gram417_checked

private def box17503_9_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram414_right.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4918375a174a17481a25151a85187a087708387a175a8918487a384a1a381a081))).map Grid.toRows)
private def box17503_9_gram418_run0 : Option (Grid 11) := box17503_9_gram418_run0Rows.map Grid.ofRows
private theorem box17503_9_gram418_run0_eq : (box17503_9_gram414_right.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4918375a174a17481a25151a85187a087708387a175a8918487a384a1a381a081)) = box17503_9_gram418_run0 := by decide +kernel

private def box17503_9_gram418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram418_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4918375a174a17481a25151a85187a087))).map Grid.toRows)
private def box17503_9_gram418_run8 : Option (Grid 11) := box17503_9_gram418_run8Rows.map Grid.ofRows
private theorem box17503_9_gram418_run8_eq : (box17503_9_gram418_run0.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4918375a174a17481a25151a85187a087)) = box17503_9_gram418_run8 := by decide +kernel

private def box17503_9_gram418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram418_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4))).map Grid.toRows)
private def box17503_9_gram418_run16 : Option (Grid 11) := box17503_9_gram418_run16Rows.map Grid.ofRows
private theorem box17503_9_gram418_run16_eq : (box17503_9_gram418_run8.bind (run row17503Orientation.signs 8 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4)) = box17503_9_gram418_run16 := by decide +kernel

private def box17503_9_gram418_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram418_run16.bind (run row17503Orientation.signs 6 0x729697a492a1a92121a09276))).map Grid.toRows)
private def box17503_9_gram418_run24 : Option (Grid 11) := box17503_9_gram418_run24Rows.map Grid.ofRows
private theorem box17503_9_gram418_run24_eq : (box17503_9_gram418_run16.bind (run row17503Orientation.signs 6 0x729697a492a1a92121a09276)) = box17503_9_gram418_run24 := by decide +kernel

private theorem box17503_9_gram418_run : box17503_9_gram414_right.bind (run row17503Orientation.signs 30 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4918375a174a17481a25151a85187a087708387a175a8918487a384a1a381a081) = box17503_9_gram418_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4918375a174a17481a25151a85187a087708387a175a8918487a384a1a381a081 box17503_9_gram418_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4918375a174a17481a25151a85187a087 box17503_9_gram418_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4 box17503_9_gram418_run16_eq (box17503_9_gram418_run24_eq)))

def box17503_9_gram418 : Tree 11 := .close 30 0x729697a492a1a92121a09276a285725182a021a0a285a97482a097a4918375a174a17481a25151a85187a087708387a175a8918487a384a1a381a081
private theorem box17503_9_gram418_checked : box17503_9_gram418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram414_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram418_run (by decide +kernel)

def box17503_9_gram414 : Tree 11 := .split 2 0xa083a371 8 10 (-85348871611687) box17503_9_gram415 box17503_9_gram418
private theorem box17503_9_gram414_checked : box17503_9_gram414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram412_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram414_run box17503_9_gram414_left_eq box17503_9_gram414_right_eq box17503_9_gram415_checked box17503_9_gram418_checked

def box17503_9_gram412 : Tree 11 := .split 8 0x40315183438153a884a1a38184318031 1 10 (60200535394214) box17503_9_gram413 box17503_9_gram414
private theorem box17503_9_gram412_checked : box17503_9_gram412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram410_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram412_run box17503_9_gram412_left_eq box17503_9_gram412_right_eq box17503_9_gram413_checked box17503_9_gram414_checked

def box17503_9_gram410 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram411 box17503_9_gram412
private theorem box17503_9_gram410_checked : box17503_9_gram410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram409_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram410_run box17503_9_gram410_left_eq box17503_9_gram410_right_eq box17503_9_gram411_checked box17503_9_gram412_checked

private theorem box17503_9_gram419_run : box17503_9_gram409_right.bind (run row17503Orientation.signs 0 0x0) = box17503_9_gram409_right :=
  run_from_zero row17503Orientation.signs 0 box17503_9_gram409_right

private def box17503_9_gram419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram409_right 0 0 1 8 (174126806918569) false).map Grid.toRows)
private def box17503_9_gram419_left : Option (Grid 11) := box17503_9_gram419_leftRows.map Grid.ofRows
private theorem box17503_9_gram419_left_eq : splitChild? row17503Orientation.signs box17503_9_gram409_right 0 0 1 8 (174126806918569) false = box17503_9_gram419_left := by decide +kernel

private def box17503_9_gram419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram409_right 0 0 1 8 (174126806918569) true).map Grid.toRows)
private def box17503_9_gram419_right : Option (Grid 11) := box17503_9_gram419_rightRows.map Grid.ofRows
private theorem box17503_9_gram419_right_eq : splitChild? row17503Orientation.signs box17503_9_gram409_right 0 0 1 8 (174126806918569) true = box17503_9_gram419_right := by decide +kernel

private def box17503_9_gram420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram419_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381))).map Grid.toRows)
private def box17503_9_gram420_run0 : Option (Grid 11) := box17503_9_gram420_run0Rows.map Grid.ofRows
private theorem box17503_9_gram420_run0_eq : (box17503_9_gram419_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381)) = box17503_9_gram420_run0 := by decide +kernel

private theorem box17503_9_gram420_run : box17503_9_gram419_left.bind (run row17503Orientation.signs 4 0x817387a187a3a381) = box17503_9_gram420_run0 :=
  box17503_9_gram420_run0_eq

def box17503_9_gram420 : Tree 11 := .close 4 0x817387a187a3a381
private theorem box17503_9_gram420_checked : box17503_9_gram420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram419_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram420_run (by decide +kernel)

private def box17503_9_gram421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram419_right.bind (run row17503Orientation.signs 8 0x75a1518375a853a851a887a3a3818431))).map Grid.toRows)
private def box17503_9_gram421_run0 : Option (Grid 11) := box17503_9_gram421_run0Rows.map Grid.ofRows
private theorem box17503_9_gram421_run0_eq : (box17503_9_gram419_right.bind (run row17503Orientation.signs 8 0x75a1518375a853a851a887a3a3818431)) = box17503_9_gram421_run0 := by decide +kernel

private theorem box17503_9_gram421_run : box17503_9_gram419_right.bind (run row17503Orientation.signs 8 0x75a1518375a853a851a887a3a3818431) = box17503_9_gram421_run0 :=
  box17503_9_gram421_run0_eq

private def box17503_9_gram421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram421_run0 0 0 1 10 (60200535394214) false).map Grid.toRows)
private def box17503_9_gram421_left : Option (Grid 11) := box17503_9_gram421_leftRows.map Grid.ofRows
private theorem box17503_9_gram421_left_eq : splitChild? row17503Orientation.signs box17503_9_gram421_run0 0 0 1 10 (60200535394214) false = box17503_9_gram421_left := by decide +kernel

private def box17503_9_gram421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_9_gram421_run0 0 0 1 10 (60200535394214) true).map Grid.toRows)
private def box17503_9_gram421_right : Option (Grid 11) := box17503_9_gram421_rightRows.map Grid.ofRows
private theorem box17503_9_gram421_right_eq : splitChild? row17503Orientation.signs box17503_9_gram421_run0 0 0 1 10 (60200535394214) true = box17503_9_gram421_right := by decide +kernel

private def box17503_9_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram421_left.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183a083708387a175a184a174819381a871a371a251873171a851a887a39183a381))).map Grid.toRows)
private def box17503_9_gram422_run0 : Option (Grid 11) := box17503_9_gram422_run0Rows.map Grid.ofRows
private theorem box17503_9_gram422_run0_eq : (box17503_9_gram421_left.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183a083708387a175a184a174819381a871a371a251873171a851a887a39183a381)) = box17503_9_gram422_run0 := by decide +kernel

private def box17503_9_gram422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram422_run0.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183a083708387a175a184a174819381a871))).map Grid.toRows)
private def box17503_9_gram422_run8 : Option (Grid 11) := box17503_9_gram422_run8Rows.map Grid.ofRows
private theorem box17503_9_gram422_run8_eq : (box17503_9_gram422_run0.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183a083708387a175a184a174819381a871)) = box17503_9_gram422_run8 := by decide +kernel

private def box17503_9_gram422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram422_run8.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183))).map Grid.toRows)
private def box17503_9_gram422_run16 : Option (Grid 11) := box17503_9_gram422_run16Rows.map Grid.ofRows
private theorem box17503_9_gram422_run16_eq : (box17503_9_gram422_run8.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183)) = box17503_9_gram422_run16 := by decide +kernel

private def box17503_9_gram422_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram422_run16.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978182a0))).map Grid.toRows)
private def box17503_9_gram422_run24 : Option (Grid 11) := box17503_9_gram422_run24Rows.map Grid.ofRows
private theorem box17503_9_gram422_run24_eq : (box17503_9_gram422_run16.bind (run row17503Orientation.signs 8 0x7296978592857285957475a174a154a1978182a0)) = box17503_9_gram422_run24 := by decide +kernel

private def box17503_9_gram422_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram422_run24.bind (run row17503Orientation.signs 2 0x72969785))).map Grid.toRows)
private def box17503_9_gram422_run32 : Option (Grid 11) := box17503_9_gram422_run32Rows.map Grid.ofRows
private theorem box17503_9_gram422_run32_eq : (box17503_9_gram422_run24.bind (run row17503Orientation.signs 2 0x72969785)) = box17503_9_gram422_run32 := by decide +kernel

private theorem box17503_9_gram422_run : box17503_9_gram421_left.bind (run row17503Orientation.signs 34 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183a083708387a175a184a174819381a871a371a251873171a851a887a39183a381) = box17503_9_gram422_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183a083708387a175a184a174819381a871a371a251873171a851a887a39183a381 box17503_9_gram422_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183a083708387a175a184a174819381a871 box17503_9_gram422_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183 box17503_9_gram422_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x7296978592857285957475a174a154a1978182a0 box17503_9_gram422_run24_eq (box17503_9_gram422_run32_eq))))

def box17503_9_gram422 : Tree 11 := .close 34 0x7296978592857285957475a174a154a1978182a075a871a851a881a75187a08791849183a083708387a175a184a174819381a871a371a251873171a851a887a39183a381
private theorem box17503_9_gram422_checked : box17503_9_gram422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram421_left = true :=
  Tree.checkToFrom_close_eq box17503_9_gram422_run (by decide +kernel)

private def box17503_9_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram421_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381a371a25175a871a851a85187a0879183708387a19381918487a3918384a1a371))).map Grid.toRows)
private def box17503_9_gram423_run0 : Option (Grid 11) := box17503_9_gram423_run0Rows.map Grid.ofRows
private theorem box17503_9_gram423_run0_eq : (box17503_9_gram421_right.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381a371a25175a871a851a85187a0879183708387a19381918487a3918384a1a371)) = box17503_9_gram423_run0 := by decide +kernel

private def box17503_9_gram423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram423_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381a371a25175a871a851a85187a0879183))).map Grid.toRows)
private def box17503_9_gram423_run8 : Option (Grid 11) := box17503_9_gram423_run8Rows.map Grid.ofRows
private theorem box17503_9_gram423_run8_eq : (box17503_9_gram423_run0.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381a371a25175a871a851a85187a0879183)) = box17503_9_gram423_run8 := by decide +kernel

private def box17503_9_gram423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram423_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381))).map Grid.toRows)
private def box17503_9_gram423_run16 : Option (Grid 11) := box17503_9_gram423_run16Rows.map Grid.ofRows
private theorem box17503_9_gram423_run16_eq : (box17503_9_gram423_run8.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381)) = box17503_9_gram423_run16 := by decide +kernel

private def box17503_9_gram423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram423_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a0))).map Grid.toRows)
private def box17503_9_gram423_run24 : Option (Grid 11) := box17503_9_gram423_run24Rows.map Grid.ofRows
private theorem box17503_9_gram423_run24_eq : (box17503_9_gram423_run16.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a0)) = box17503_9_gram423_run24 := by decide +kernel

private def box17503_9_gram423_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram423_run24.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184))).map Grid.toRows)
private def box17503_9_gram423_run32 : Option (Grid 11) := box17503_9_gram423_run32Rows.map Grid.ofRows
private theorem box17503_9_gram423_run32_eq : (box17503_9_gram423_run24.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184)) = box17503_9_gram423_run32 := by decide +kernel

private def box17503_9_gram423_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram423_run32.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781))).map Grid.toRows)
private def box17503_9_gram423_run40 : Option (Grid 11) := box17503_9_gram423_run40Rows.map Grid.ofRows
private theorem box17503_9_gram423_run40_eq : (box17503_9_gram423_run32.bind (run row17503Orientation.signs 8 0xa52121a05120a21021a992767285a974976275a192a19781)) = box17503_9_gram423_run40 := by decide +kernel

private def box17503_9_gram423_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_9_gram423_run40.bind (run row17503Orientation.signs 4 0xa52121a05120a210))).map Grid.toRows)
private def box17503_9_gram423_run48 : Option (Grid 11) := box17503_9_gram423_run48Rows.map Grid.ofRows
private theorem box17503_9_gram423_run48_eq : (box17503_9_gram423_run40.bind (run row17503Orientation.signs 4 0xa52121a05120a210)) = box17503_9_gram423_run48 := by decide +kernel

private theorem box17503_9_gram423_run : box17503_9_gram421_right.bind (run row17503Orientation.signs 52 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381a371a25175a871a851a85187a0879183708387a19381918487a3918384a1a371) = box17503_9_gram423_run48 :=
  run_from_eq row17503Orientation.signs 8 44 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381a371a25175a871a851a85187a0879183708387a19381918487a3918384a1a371 box17503_9_gram423_run0_eq (run_from_eq row17503Orientation.signs 8 36 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381a371a25175a871a851a85187a0879183 box17503_9_gram423_run8_eq (run_from_eq row17503Orientation.signs 8 28 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381 box17503_9_gram423_run16_eq (run_from_eq row17503Orientation.signs 8 20 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a0 box17503_9_gram423_run24_eq (run_from_eq row17503Orientation.signs 8 12 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184 box17503_9_gram423_run32_eq (run_from_eq row17503Orientation.signs 8 4 0xa52121a05120a21021a992767285a974976275a192a19781 box17503_9_gram423_run40_eq (box17503_9_gram423_run48_eq))))))

def box17503_9_gram423 : Tree 11 := .close 52 0xa52121a05120a21021a992767285a974976275a192a19781a251725182a021a05187508792769184a974918375a197819381a251725121a084a751879183a08375a174a174819381a371a25175a871a851a85187a0879183708387a19381918487a3918384a1a371
private theorem box17503_9_gram423_checked : box17503_9_gram423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram421_right = true :=
  Tree.checkToFrom_close_eq box17503_9_gram423_run (by decide +kernel)

def box17503_9_gram421 : Tree 11 := .split 8 0x75a1518375a853a851a887a3a3818431 1 10 (60200535394214) box17503_9_gram422 box17503_9_gram423
private theorem box17503_9_gram421_checked : box17503_9_gram421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram419_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram421_run box17503_9_gram421_left_eq box17503_9_gram421_right_eq box17503_9_gram422_checked box17503_9_gram423_checked

def box17503_9_gram419 : Tree 11 := .split 0 0x0 1 8 (174126806918569) box17503_9_gram420 box17503_9_gram421
private theorem box17503_9_gram419_checked : box17503_9_gram419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram409_right = true :=
  Tree.checkToFrom_split_eq box17503_9_gram419_run box17503_9_gram419_left_eq box17503_9_gram419_right_eq box17503_9_gram420_checked box17503_9_gram421_checked

def box17503_9_gram409 : Tree 11 := .split 0 0x0 8 10 (-72774703502951) box17503_9_gram410 box17503_9_gram419
theorem box17503_9_gram409_checked : box17503_9_gram409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_9_gram408_left = true :=
  Tree.checkToFrom_split_eq box17503_9_gram409_run box17503_9_gram409_left_eq box17503_9_gram409_right_eq box17503_9_gram410_checked box17503_9_gram419_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
