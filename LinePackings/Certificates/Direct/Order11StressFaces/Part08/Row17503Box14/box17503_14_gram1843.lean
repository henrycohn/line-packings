module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box14.Bounds

/-! # Gram checks for row 17503 on coherence interval 14

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box17503_14_gram1843_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1842_left.bind (run row17503Orientation.signs 1 0xa083))).map Grid.toRows)
private def box17503_14_gram1843_run0 : Option (Grid 11) := box17503_14_gram1843_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1843_run0_eq : (box17503_14_gram1842_left.bind (run row17503Orientation.signs 1 0xa083)) = box17503_14_gram1843_run0 := by decide +kernel

private theorem box17503_14_gram1843_run : box17503_14_gram1842_left.bind (run row17503Orientation.signs 1 0xa083) = box17503_14_gram1843_run0 :=
  box17503_14_gram1843_run0_eq

private def box17503_14_gram1843_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1843_run0 0 0 1 8 (128795131357800) false).map Grid.toRows)
private def box17503_14_gram1843_left : Option (Grid 11) := box17503_14_gram1843_leftRows.map Grid.ofRows
private theorem box17503_14_gram1843_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1843_run0 0 0 1 8 (128795131357800) false = box17503_14_gram1843_left := by decide +kernel

private def box17503_14_gram1843_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1843_run0 0 0 1 8 (128795131357800) true).map Grid.toRows)
private def box17503_14_gram1843_right : Option (Grid 11) := box17503_14_gram1843_rightRows.map Grid.ofRows
private theorem box17503_14_gram1843_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1843_run0 0 0 1 8 (128795131357800) true = box17503_14_gram1843_right := by decide +kernel

private def box17503_14_gram1844_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1843_left.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04381403184a043104381408184a050a840a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1844_run0 : Option (Grid 11) := box17503_14_gram1844_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1844_run0_eq : (box17503_14_gram1843_left.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04381403184a043104381408184a050a840a1a381a0818031)) = box17503_14_gram1844_run0 := by decide +kernel

private def box17503_14_gram1844_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1844_run0.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04381403184a04310))).map Grid.toRows)
private def box17503_14_gram1844_run8 : Option (Grid 11) := box17503_14_gram1844_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1844_run8_eq : (box17503_14_gram1844_run0.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04381403184a04310)) = box17503_14_gram1844_run8 := by decide +kernel

private def box17503_14_gram1844_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1844_run8.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_14_gram1844_run16 : Option (Grid 11) := box17503_14_gram1844_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1844_run16_eq : (box17503_14_gram1844_run8.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0)) = box17503_14_gram1844_run16 := by decide +kernel

private def box17503_14_gram1844_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1844_run16.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a0))).map Grid.toRows)
private def box17503_14_gram1844_run24 : Option (Grid 11) := box17503_14_gram1844_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1844_run24_eq : (box17503_14_gram1844_run16.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a0)) = box17503_14_gram1844_run24 := by decide +kernel

private def box17503_14_gram1844_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1844_run24.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a0))).map Grid.toRows)
private def box17503_14_gram1844_run32 : Option (Grid 11) := box17503_14_gram1844_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1844_run32_eq : (box17503_14_gram1844_run24.bind (run row17503Orientation.signs 8 0x5180518353a8a34143104381403184a0)) = box17503_14_gram1844_run32 := by decide +kernel

private theorem box17503_14_gram1844_run : box17503_14_gram1843_left.bind (run row17503Orientation.signs 40 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04381403184a043104381408184a050a840a1a381a0818031) = box17503_14_gram1844_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04381403184a043104381408184a050a840a1a381a0818031 box17503_14_gram1844_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04381403184a04310 box17503_14_gram1844_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a0 box17503_14_gram1844_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x5180518353a8a34143104381403184a043104381403184a043104381403184a0 box17503_14_gram1844_run24_eq (box17503_14_gram1844_run32_eq))))

private def box17503_14_gram1844_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1844_run32 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1844_left : Option (Grid 11) := box17503_14_gram1844_leftRows.map Grid.ofRows
private theorem box17503_14_gram1844_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1844_run32 0 0 1 10 (139024183135517) false = box17503_14_gram1844_left := by decide +kernel

private def box17503_14_gram1844_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1844_run32 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1844_right : Option (Grid 11) := box17503_14_gram1844_rightRows.map Grid.ofRows
private theorem box17503_14_gram1844_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1844_run32 0 0 1 10 (139024183135517) true = box17503_14_gram1844_right := by decide +kernel

private def box17503_14_gram1845_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1844_left.bind (run row17503Orientation.signs 8 0x43104098906260324381923121303210219332a021303210a28591849381a34184a082a021303210a2859184403182a04381a25184a021a051a8a081))).map Grid.toRows)
private def box17503_14_gram1845_run0 : Option (Grid 11) := box17503_14_gram1845_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1845_run0_eq : (box17503_14_gram1844_left.bind (run row17503Orientation.signs 8 0x43104098906260324381923121303210219332a021303210a28591849381a34184a082a021303210a2859184403182a04381a25184a021a051a8a081)) = box17503_14_gram1845_run0 := by decide +kernel

private def box17503_14_gram1845_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1845_run0.bind (run row17503Orientation.signs 8 0x43104098906260324381923121303210219332a021303210a28591849381a34184a082a021303210a2859184))).map Grid.toRows)
private def box17503_14_gram1845_run8 : Option (Grid 11) := box17503_14_gram1845_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1845_run8_eq : (box17503_14_gram1845_run0.bind (run row17503Orientation.signs 8 0x43104098906260324381923121303210219332a021303210a28591849381a34184a082a021303210a2859184)) = box17503_14_gram1845_run8 := by decide +kernel

private def box17503_14_gram1845_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1845_run8.bind (run row17503Orientation.signs 8 0x43104098906260324381923121303210219332a021303210a2859184))).map Grid.toRows)
private def box17503_14_gram1845_run16 : Option (Grid 11) := box17503_14_gram1845_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1845_run16_eq : (box17503_14_gram1845_run8.bind (run row17503Orientation.signs 8 0x43104098906260324381923121303210219332a021303210a2859184)) = box17503_14_gram1845_run16 := by decide +kernel

private def box17503_14_gram1845_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1845_run16.bind (run row17503Orientation.signs 6 0x431040989062603243819231))).map Grid.toRows)
private def box17503_14_gram1845_run24 : Option (Grid 11) := box17503_14_gram1845_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1845_run24_eq : (box17503_14_gram1845_run16.bind (run row17503Orientation.signs 6 0x431040989062603243819231)) = box17503_14_gram1845_run24 := by decide +kernel

private theorem box17503_14_gram1845_run : box17503_14_gram1844_left.bind (run row17503Orientation.signs 30 0x43104098906260324381923121303210219332a021303210a28591849381a34184a082a021303210a2859184403182a04381a25184a021a051a8a081) = box17503_14_gram1845_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0x43104098906260324381923121303210219332a021303210a28591849381a34184a082a021303210a2859184403182a04381a25184a021a051a8a081 box17503_14_gram1845_run0_eq (run_from_eq row17503Orientation.signs 8 14 0x43104098906260324381923121303210219332a021303210a28591849381a34184a082a021303210a2859184 box17503_14_gram1845_run8_eq (run_from_eq row17503Orientation.signs 8 6 0x43104098906260324381923121303210219332a021303210a2859184 box17503_14_gram1845_run16_eq (box17503_14_gram1845_run24_eq)))

def box17503_14_gram1845 : Tree 11 := .close 30 0x43104098906260324381923121303210219332a021303210a28591849381a34184a082a021303210a2859184403182a04381a25184a021a051a8a081
private theorem box17503_14_gram1845_checked : box17503_14_gram1845.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1844_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1845_run (by decide +kernel)

private def box17503_14_gram1846_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1844_right.bind (run row17503Orientation.signs 8 0x4098809490626032923121a0324043104298a28591849231403184a082a042a032a04310a2859381403182a0a285438184a082a0a285918482a0a25050a8a041))).map Grid.toRows)
private def box17503_14_gram1846_run0 : Option (Grid 11) := box17503_14_gram1846_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1846_run0_eq : (box17503_14_gram1844_right.bind (run row17503Orientation.signs 8 0x4098809490626032923121a0324043104298a28591849231403184a082a042a032a04310a2859381403182a0a285438184a082a0a285918482a0a25050a8a041)) = box17503_14_gram1846_run0 := by decide +kernel

private def box17503_14_gram1846_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1846_run0.bind (run row17503Orientation.signs 8 0x4098809490626032923121a0324043104298a28591849231403184a082a042a032a04310a2859381403182a0a2854381))).map Grid.toRows)
private def box17503_14_gram1846_run8 : Option (Grid 11) := box17503_14_gram1846_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1846_run8_eq : (box17503_14_gram1846_run0.bind (run row17503Orientation.signs 8 0x4098809490626032923121a0324043104298a28591849231403184a082a042a032a04310a2859381403182a0a2854381)) = box17503_14_gram1846_run8 := by decide +kernel

private def box17503_14_gram1846_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1846_run8.bind (run row17503Orientation.signs 8 0x4098809490626032923121a0324043104298a28591849231403184a082a042a0))).map Grid.toRows)
private def box17503_14_gram1846_run16 : Option (Grid 11) := box17503_14_gram1846_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1846_run16_eq : (box17503_14_gram1846_run8.bind (run row17503Orientation.signs 8 0x4098809490626032923121a0324043104298a28591849231403184a082a042a0)) = box17503_14_gram1846_run16 := by decide +kernel

private def box17503_14_gram1846_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1846_run16.bind (run row17503Orientation.signs 8 0x4098809490626032923121a032404310))).map Grid.toRows)
private def box17503_14_gram1846_run24 : Option (Grid 11) := box17503_14_gram1846_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1846_run24_eq : (box17503_14_gram1846_run16.bind (run row17503Orientation.signs 8 0x4098809490626032923121a032404310)) = box17503_14_gram1846_run24 := by decide +kernel

private theorem box17503_14_gram1846_run : box17503_14_gram1844_right.bind (run row17503Orientation.signs 32 0x4098809490626032923121a0324043104298a28591849231403184a082a042a032a04310a2859381403182a0a285438184a082a0a285918482a0a25050a8a041) = box17503_14_gram1846_run24 :=
  run_from_eq row17503Orientation.signs 8 24 0x4098809490626032923121a0324043104298a28591849231403184a082a042a032a04310a2859381403182a0a285438184a082a0a285918482a0a25050a8a041 box17503_14_gram1846_run0_eq (run_from_eq row17503Orientation.signs 8 16 0x4098809490626032923121a0324043104298a28591849231403184a082a042a032a04310a2859381403182a0a2854381 box17503_14_gram1846_run8_eq (run_from_eq row17503Orientation.signs 8 8 0x4098809490626032923121a0324043104298a28591849231403184a082a042a0 box17503_14_gram1846_run16_eq (box17503_14_gram1846_run24_eq)))

def box17503_14_gram1846 : Tree 11 := .close 32 0x4098809490626032923121a0324043104298a28591849231403184a082a042a032a04310a2859381403182a0a285438184a082a0a285918482a0a25050a8a041
private theorem box17503_14_gram1846_checked : box17503_14_gram1846.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1844_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1846_run (by decide +kernel)

def box17503_14_gram1844 : Tree 11 := .split 40 0x5180518353a8a34143104381403184a043104381403184a043104381403184a043104381403184a043104381403184a043104381403184a04381403184a043104381408184a050a840a1a381a0818031 1 10 (139024183135517) box17503_14_gram1845 box17503_14_gram1846
private theorem box17503_14_gram1844_checked : box17503_14_gram1844.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1843_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1844_run box17503_14_gram1844_left_eq box17503_14_gram1844_right_eq box17503_14_gram1845_checked box17503_14_gram1846_checked

private def box17503_14_gram1847_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1843_right.bind (run row17503Orientation.signs 2 0xa0818031))).map Grid.toRows)
private def box17503_14_gram1847_run0 : Option (Grid 11) := box17503_14_gram1847_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1847_run0_eq : (box17503_14_gram1843_right.bind (run row17503Orientation.signs 2 0xa0818031)) = box17503_14_gram1847_run0 := by decide +kernel

private theorem box17503_14_gram1847_run : box17503_14_gram1843_right.bind (run row17503Orientation.signs 2 0xa0818031) = box17503_14_gram1847_run0 :=
  box17503_14_gram1847_run0_eq

private def box17503_14_gram1847_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1847_run0 0 0 1 10 (139024183135517) false).map Grid.toRows)
private def box17503_14_gram1847_left : Option (Grid 11) := box17503_14_gram1847_leftRows.map Grid.ofRows
private theorem box17503_14_gram1847_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1847_run0 0 0 1 10 (139024183135517) false = box17503_14_gram1847_left := by decide +kernel

private def box17503_14_gram1847_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1847_run0 0 0 1 10 (139024183135517) true).map Grid.toRows)
private def box17503_14_gram1847_right : Option (Grid 11) := box17503_14_gram1847_rightRows.map Grid.ofRows
private theorem box17503_14_gram1847_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1847_run0 0 0 1 10 (139024183135517) true = box17503_14_gram1847_right := by decide +kernel

private def box17503_14_gram1848_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1847_left.bind (run row17503Orientation.signs 2 0x40a1a081))).map Grid.toRows)
private def box17503_14_gram1848_run0 : Option (Grid 11) := box17503_14_gram1848_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1848_run0_eq : (box17503_14_gram1847_left.bind (run row17503Orientation.signs 2 0x40a1a081)) = box17503_14_gram1848_run0 := by decide +kernel

private theorem box17503_14_gram1848_run : box17503_14_gram1847_left.bind (run row17503Orientation.signs 2 0x40a1a081) = box17503_14_gram1848_run0 :=
  box17503_14_gram1848_run0_eq

private def box17503_14_gram1848_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1848_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram1848_left : Option (Grid 11) := box17503_14_gram1848_leftRows.map Grid.ofRows
private theorem box17503_14_gram1848_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1848_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram1848_left := by decide +kernel

private def box17503_14_gram1848_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1848_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram1848_right : Option (Grid 11) := box17503_14_gram1848_rightRows.map Grid.ofRows
private theorem box17503_14_gram1848_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1848_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram1848_right := by decide +kernel

private def box17503_14_gram1849_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1848_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a884a0))).map Grid.toRows)
private def box17503_14_gram1849_run0 : Option (Grid 11) := box17503_14_gram1849_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1849_run0_eq : (box17503_14_gram1848_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a884a0)) = box17503_14_gram1849_run0 := by decide +kernel

private def box17503_14_gram1849_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1849_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1849_run8 : Option (Grid 11) := box17503_14_gram1849_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1849_run8_eq : (box17503_14_gram1849_run0.bind (run row17503Orientation.signs 5 0xa28582a0a28582a0a285)) = box17503_14_gram1849_run8 := by decide +kernel

private theorem box17503_14_gram1849_run : box17503_14_gram1848_left.bind (run row17503Orientation.signs 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a884a0) = box17503_14_gram1849_run8 :=
  run_from_eq row17503Orientation.signs 8 5 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a884a0 box17503_14_gram1849_run0_eq (box17503_14_gram1849_run8_eq)

private def box17503_14_gram1849_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1849_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1849_left : Option (Grid 11) := box17503_14_gram1849_leftRows.map Grid.ofRows
private theorem box17503_14_gram1849_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1849_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1849_left := by decide +kernel

private def box17503_14_gram1849_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1849_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1849_right : Option (Grid 11) := box17503_14_gram1849_rightRows.map Grid.ofRows
private theorem box17503_14_gram1849_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1849_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1849_right := by decide +kernel

private def box17503_14_gram1850_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1849_left.bind (run row17503Orientation.signs 8 0x4392934293814381923184a042a021a032404298a28591849243938143814081923184a082a042a032a0a285918484a1a3819381a0814081803182a021a0))).map Grid.toRows)
private def box17503_14_gram1850_run0 : Option (Grid 11) := box17503_14_gram1850_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1850_run0_eq : (box17503_14_gram1849_left.bind (run row17503Orientation.signs 8 0x4392934293814381923184a042a021a032404298a28591849243938143814081923184a082a042a032a0a285918484a1a3819381a0814081803182a021a0)) = box17503_14_gram1850_run0 := by decide +kernel

private def box17503_14_gram1850_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1850_run0.bind (run row17503Orientation.signs 8 0x4392934293814381923184a042a021a032404298a28591849243938143814081923184a082a042a032a0a2859184))).map Grid.toRows)
private def box17503_14_gram1850_run8 : Option (Grid 11) := box17503_14_gram1850_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1850_run8_eq : (box17503_14_gram1850_run0.bind (run row17503Orientation.signs 8 0x4392934293814381923184a042a021a032404298a28591849243938143814081923184a082a042a032a0a2859184)) = box17503_14_gram1850_run8 := by decide +kernel

private def box17503_14_gram1850_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1850_run8.bind (run row17503Orientation.signs 8 0x4392934293814381923184a042a021a032404298a2859184924393814381))).map Grid.toRows)
private def box17503_14_gram1850_run16 : Option (Grid 11) := box17503_14_gram1850_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1850_run16_eq : (box17503_14_gram1850_run8.bind (run row17503Orientation.signs 8 0x4392934293814381923184a042a021a032404298a2859184924393814381)) = box17503_14_gram1850_run16 := by decide +kernel

private def box17503_14_gram1850_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1850_run16.bind (run row17503Orientation.signs 7 0x4392934293814381923184a042a0))).map Grid.toRows)
private def box17503_14_gram1850_run24 : Option (Grid 11) := box17503_14_gram1850_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1850_run24_eq : (box17503_14_gram1850_run16.bind (run row17503Orientation.signs 7 0x4392934293814381923184a042a0)) = box17503_14_gram1850_run24 := by decide +kernel

private theorem box17503_14_gram1850_run : box17503_14_gram1849_left.bind (run row17503Orientation.signs 31 0x4392934293814381923184a042a021a032404298a28591849243938143814081923184a082a042a032a0a285918484a1a3819381a0814081803182a021a0) = box17503_14_gram1850_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x4392934293814381923184a042a021a032404298a28591849243938143814081923184a082a042a032a0a285918484a1a3819381a0814081803182a021a0 box17503_14_gram1850_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x4392934293814381923184a042a021a032404298a28591849243938143814081923184a082a042a032a0a2859184 box17503_14_gram1850_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x4392934293814381923184a042a021a032404298a2859184924393814381 box17503_14_gram1850_run16_eq (box17503_14_gram1850_run24_eq)))

def box17503_14_gram1850 : Tree 11 := .close 31 0x4392934293814381923184a042a021a032404298a28591849243938143814081923184a082a042a032a0a285918484a1a3819381a0814081803182a021a0
private theorem box17503_14_gram1850_checked : box17503_14_gram1850.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1849_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1850_run (by decide +kernel)

private def box17503_14_gram1851_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1849_right.bind (run row17503Orientation.signs 8 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381408184a082a042a021a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1851_run0 : Option (Grid 11) := box17503_14_gram1851_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1851_run0_eq : (box17503_14_gram1849_right.bind (run row17503Orientation.signs 8 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381408184a082a042a021a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_14_gram1851_run0 := by decide +kernel

private def box17503_14_gram1851_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1851_run0.bind (run row17503Orientation.signs 8 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381408184a082a042a021a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram1851_run8 : Option (Grid 11) := box17503_14_gram1851_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1851_run8_eq : (box17503_14_gram1851_run0.bind (run row17503Orientation.signs 8 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381408184a082a042a021a053a851a850a8)) = box17503_14_gram1851_run8 := by decide +kernel

private def box17503_14_gram1851_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1851_run8.bind (run row17503Orientation.signs 8 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381))).map Grid.toRows)
private def box17503_14_gram1851_run16 : Option (Grid 11) := box17503_14_gram1851_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1851_run16_eq : (box17503_14_gram1851_run8.bind (run row17503Orientation.signs 8 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381)) = box17503_14_gram1851_run16 := by decide +kernel

private def box17503_14_gram1851_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1851_run16.bind (run row17503Orientation.signs 8 0xa42121404210409821a442939052938184a042a032404298a2859285))).map Grid.toRows)
private def box17503_14_gram1851_run24 : Option (Grid 11) := box17503_14_gram1851_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1851_run24_eq : (box17503_14_gram1851_run16.bind (run row17503Orientation.signs 8 0xa42121404210409821a442939052938184a042a032404298a2859285)) = box17503_14_gram1851_run24 := by decide +kernel

private def box17503_14_gram1851_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1851_run24.bind (run row17503Orientation.signs 6 0xa42121404210409821a44293))).map Grid.toRows)
private def box17503_14_gram1851_run32 : Option (Grid 11) := box17503_14_gram1851_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1851_run32_eq : (box17503_14_gram1851_run24.bind (run row17503Orientation.signs 6 0xa42121404210409821a44293)) = box17503_14_gram1851_run32 := by decide +kernel

private theorem box17503_14_gram1851_run : box17503_14_gram1849_right.bind (run row17503Orientation.signs 38 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381408184a082a042a021a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_14_gram1851_run32 :=
  run_from_eq row17503Orientation.signs 8 30 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381408184a082a042a021a053a851a850a8a285918484a1a381a0814081803182a0 box17503_14_gram1851_run0_eq (run_from_eq row17503Orientation.signs 8 22 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381408184a082a042a021a053a851a850a8 box17503_14_gram1851_run8_eq (run_from_eq row17503Orientation.signs 8 14 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381 box17503_14_gram1851_run16_eq (run_from_eq row17503Orientation.signs 8 6 0xa42121404210409821a442939052938184a042a032404298a2859285 box17503_14_gram1851_run24_eq (box17503_14_gram1851_run32_eq))))

def box17503_14_gram1851 : Tree 11 := .close 38 0xa42121404210409821a442939052938184a042a032404298a285928591849543958254a192a1a98193814381408184a082a042a021a053a851a850a8a285918484a1a381a0814081803182a0
private theorem box17503_14_gram1851_checked : box17503_14_gram1851.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1849_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1851_run (by decide +kernel)

def box17503_14_gram1849 : Tree 11 := .split 13 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25151a884a0 1 8 (140773561118213) box17503_14_gram1850 box17503_14_gram1851
private theorem box17503_14_gram1849_checked : box17503_14_gram1849.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1848_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1849_run box17503_14_gram1849_left_eq box17503_14_gram1849_right_eq box17503_14_gram1850_checked box17503_14_gram1851_checked

private def box17503_14_gram1852_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1848_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081))).map Grid.toRows)
private def box17503_14_gram1852_run0 : Option (Grid 11) := box17503_14_gram1852_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1852_run0_eq : (box17503_14_gram1848_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081)) = box17503_14_gram1852_run0 := by decide +kernel

private def box17503_14_gram1852_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1852_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285))).map Grid.toRows)
private def box17503_14_gram1852_run8 : Option (Grid 11) := box17503_14_gram1852_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1852_run8_eq : (box17503_14_gram1852_run0.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a285)) = box17503_14_gram1852_run8 := by decide +kernel

private def box17503_14_gram1852_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1852_run8.bind (run row17503Orientation.signs 1 0xa285))).map Grid.toRows)
private def box17503_14_gram1852_run16 : Option (Grid 11) := box17503_14_gram1852_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1852_run16_eq : (box17503_14_gram1852_run8.bind (run row17503Orientation.signs 1 0xa285)) = box17503_14_gram1852_run16 := by decide +kernel

private theorem box17503_14_gram1852_run : box17503_14_gram1848_right.bind (run row17503Orientation.signs 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081) = box17503_14_gram1852_run16 :=
  run_from_eq row17503Orientation.signs 8 9 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081 box17503_14_gram1852_run0_eq (run_from_eq row17503Orientation.signs 8 1 0xa28582a0a28582a0a28582a0a28582a0a285 box17503_14_gram1852_run8_eq (box17503_14_gram1852_run16_eq))

private def box17503_14_gram1852_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1852_run16 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1852_left : Option (Grid 11) := box17503_14_gram1852_leftRows.map Grid.ofRows
private theorem box17503_14_gram1852_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1852_run16 0 0 1 8 (140773561118213) false = box17503_14_gram1852_left := by decide +kernel

private def box17503_14_gram1852_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1852_run16 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1852_right : Option (Grid 11) := box17503_14_gram1852_rightRows.map Grid.ofRows
private theorem box17503_14_gram1852_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1852_run16 0 0 1 8 (140773561118213) true = box17503_14_gram1852_right := by decide +kernel

private def box17503_14_gram1853_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1852_left.bind (run row17503Orientation.signs 8 0x431040989062603243819081923184a032a021a0a285918484a1a3819381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1853_run0 : Option (Grid 11) := box17503_14_gram1853_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1853_run0_eq : (box17503_14_gram1852_left.bind (run row17503Orientation.signs 8 0x431040989062603243819081923184a032a021a0a285918484a1a3819381a0814081803182a0)) = box17503_14_gram1853_run0 := by decide +kernel

private def box17503_14_gram1853_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1853_run0.bind (run row17503Orientation.signs 8 0x431040989062603243819081923184a032a021a0a285))).map Grid.toRows)
private def box17503_14_gram1853_run8 : Option (Grid 11) := box17503_14_gram1853_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1853_run8_eq : (box17503_14_gram1853_run0.bind (run row17503Orientation.signs 8 0x431040989062603243819081923184a032a021a0a285)) = box17503_14_gram1853_run8 := by decide +kernel

private def box17503_14_gram1853_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1853_run8.bind (run row17503Orientation.signs 3 0x431040989062))).map Grid.toRows)
private def box17503_14_gram1853_run16 : Option (Grid 11) := box17503_14_gram1853_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1853_run16_eq : (box17503_14_gram1853_run8.bind (run row17503Orientation.signs 3 0x431040989062)) = box17503_14_gram1853_run16 := by decide +kernel

private theorem box17503_14_gram1853_run : box17503_14_gram1852_left.bind (run row17503Orientation.signs 19 0x431040989062603243819081923184a032a021a0a285918484a1a3819381a0814081803182a0) = box17503_14_gram1853_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x431040989062603243819081923184a032a021a0a285918484a1a3819381a0814081803182a0 box17503_14_gram1853_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x431040989062603243819081923184a032a021a0a285 box17503_14_gram1853_run8_eq (box17503_14_gram1853_run16_eq))

def box17503_14_gram1853 : Tree 11 := .close 19 0x431040989062603243819081923184a032a021a0a285918484a1a3819381a0814081803182a0
private theorem box17503_14_gram1853_checked : box17503_14_gram1853.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1852_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1853_run (by decide +kernel)

private def box17503_14_gram1854_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1852_right.bind (run row17503Orientation.signs 8 0x8410409890626032923184a032402130429891849381438190814081923184a082a042a032a0a285918484a1a3819381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1854_run0 : Option (Grid 11) := box17503_14_gram1854_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1854_run0_eq : (box17503_14_gram1852_right.bind (run row17503Orientation.signs 8 0x8410409890626032923184a032402130429891849381438190814081923184a082a042a032a0a285918484a1a3819381a0814081803182a0)) = box17503_14_gram1854_run0 := by decide +kernel

private def box17503_14_gram1854_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1854_run0.bind (run row17503Orientation.signs 8 0x8410409890626032923184a032402130429891849381438190814081923184a082a042a032a0a285))).map Grid.toRows)
private def box17503_14_gram1854_run8 : Option (Grid 11) := box17503_14_gram1854_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1854_run8_eq : (box17503_14_gram1854_run0.bind (run row17503Orientation.signs 8 0x8410409890626032923184a032402130429891849381438190814081923184a082a042a032a0a285)) = box17503_14_gram1854_run8 := by decide +kernel

private def box17503_14_gram1854_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1854_run8.bind (run row17503Orientation.signs 8 0x8410409890626032923184a0324021304298918493814381))).map Grid.toRows)
private def box17503_14_gram1854_run16 : Option (Grid 11) := box17503_14_gram1854_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1854_run16_eq : (box17503_14_gram1854_run8.bind (run row17503Orientation.signs 8 0x8410409890626032923184a0324021304298918493814381)) = box17503_14_gram1854_run16 := by decide +kernel

private def box17503_14_gram1854_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1854_run16.bind (run row17503Orientation.signs 4 0x8410409890626032))).map Grid.toRows)
private def box17503_14_gram1854_run24 : Option (Grid 11) := box17503_14_gram1854_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1854_run24_eq : (box17503_14_gram1854_run16.bind (run row17503Orientation.signs 4 0x8410409890626032)) = box17503_14_gram1854_run24 := by decide +kernel

private theorem box17503_14_gram1854_run : box17503_14_gram1852_right.bind (run row17503Orientation.signs 28 0x8410409890626032923184a032402130429891849381438190814081923184a082a042a032a0a285918484a1a3819381a0814081803182a0) = box17503_14_gram1854_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0x8410409890626032923184a032402130429891849381438190814081923184a082a042a032a0a285918484a1a3819381a0814081803182a0 box17503_14_gram1854_run0_eq (run_from_eq row17503Orientation.signs 8 12 0x8410409890626032923184a032402130429891849381438190814081923184a082a042a032a0a285 box17503_14_gram1854_run8_eq (run_from_eq row17503Orientation.signs 8 4 0x8410409890626032923184a0324021304298918493814381 box17503_14_gram1854_run16_eq (box17503_14_gram1854_run24_eq)))

def box17503_14_gram1854 : Tree 11 := .close 28 0x8410409890626032923184a032402130429891849381438190814081923184a082a042a032a0a285918484a1a3819381a0814081803182a0
private theorem box17503_14_gram1854_checked : box17503_14_gram1854.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1852_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1854_run (by decide +kernel)

def box17503_14_gram1852 : Tree 11 := .split 17 0xa28582a0a28582a0a28582a0a28582a0a28582a0a25184a051a8918484a140a1a081 1 8 (140773561118213) box17503_14_gram1853 box17503_14_gram1854
private theorem box17503_14_gram1852_checked : box17503_14_gram1852.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1848_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1852_run box17503_14_gram1852_left_eq box17503_14_gram1852_right_eq box17503_14_gram1853_checked box17503_14_gram1854_checked

def box17503_14_gram1848 : Tree 11 := .split 2 0x40a1a081 8 10 (-40397740279893) box17503_14_gram1849 box17503_14_gram1852
private theorem box17503_14_gram1848_checked : box17503_14_gram1848.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1847_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1848_run box17503_14_gram1848_left_eq box17503_14_gram1848_right_eq box17503_14_gram1849_checked box17503_14_gram1852_checked

private def box17503_14_gram1855_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1847_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041))).map Grid.toRows)
private def box17503_14_gram1855_run0 : Option (Grid 11) := box17503_14_gram1855_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1855_run0_eq : (box17503_14_gram1847_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041)) = box17503_14_gram1855_run0 := by decide +kernel

private theorem box17503_14_gram1855_run : box17503_14_gram1847_right.bind (run row17503Orientation.signs 6 0x904151a4918484a140a1a041) = box17503_14_gram1855_run0 :=
  box17503_14_gram1855_run0_eq

private def box17503_14_gram1855_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1855_run0 0 0 8 10 (-40397740279893) false).map Grid.toRows)
private def box17503_14_gram1855_left : Option (Grid 11) := box17503_14_gram1855_leftRows.map Grid.ofRows
private theorem box17503_14_gram1855_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1855_run0 0 0 8 10 (-40397740279893) false = box17503_14_gram1855_left := by decide +kernel

private def box17503_14_gram1855_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1855_run0 0 0 8 10 (-40397740279893) true).map Grid.toRows)
private def box17503_14_gram1855_right : Option (Grid 11) := box17503_14_gram1855_rightRows.map Grid.ofRows
private theorem box17503_14_gram1855_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1855_run0 0 0 8 10 (-40397740279893) true = box17503_14_gram1855_right := by decide +kernel

private def box17503_14_gram1856_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1855_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8))).map Grid.toRows)
private def box17503_14_gram1856_run0 : Option (Grid 11) := box17503_14_gram1856_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1856_run0_eq : (box17503_14_gram1855_left.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25151a8)) = box17503_14_gram1856_run0 := by decide +kernel

private def box17503_14_gram1856_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1856_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_14_gram1856_run8 : Option (Grid 11) := box17503_14_gram1856_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1856_run8_eq : (box17503_14_gram1856_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_14_gram1856_run8 := by decide +kernel

private theorem box17503_14_gram1856_run : box17503_14_gram1855_left.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8) = box17503_14_gram1856_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a25151a8 box17503_14_gram1856_run0_eq (box17503_14_gram1856_run8_eq)

private def box17503_14_gram1856_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1856_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1856_left : Option (Grid 11) := box17503_14_gram1856_leftRows.map Grid.ofRows
private theorem box17503_14_gram1856_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1856_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1856_left := by decide +kernel

private def box17503_14_gram1856_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1856_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1856_right : Option (Grid 11) := box17503_14_gram1856_rightRows.map Grid.ofRows
private theorem box17503_14_gram1856_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1856_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1856_right := by decide +kernel

private def box17503_14_gram1857_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1856_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a8918484a140a1a381a0818031))).map Grid.toRows)
private def box17503_14_gram1857_run0 : Option (Grid 11) := box17503_14_gram1857_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1857_run0_eq : (box17503_14_gram1856_left.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a851a850a8918484a140a1a381a0818031)) = box17503_14_gram1857_run0 := by decide +kernel

private def box17503_14_gram1857_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1857_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a8))).map Grid.toRows)
private def box17503_14_gram1857_run8 : Option (Grid 11) := box17503_14_gram1857_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1857_run8_eq : (box17503_14_gram1857_run0.bind (run row17503Orientation.signs 8 0x809490529285954354a193814381408184a082a053a8)) = box17503_14_gram1857_run8 := by decide +kernel

private def box17503_14_gram1857_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1857_run8.bind (run row17503Orientation.signs 3 0x809490529285))).map Grid.toRows)
private def box17503_14_gram1857_run16 : Option (Grid 11) := box17503_14_gram1857_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1857_run16_eq : (box17503_14_gram1857_run8.bind (run row17503Orientation.signs 3 0x809490529285)) = box17503_14_gram1857_run16 := by decide +kernel

private theorem box17503_14_gram1857_run : box17503_14_gram1856_left.bind (run row17503Orientation.signs 19 0x809490529285954354a193814381408184a082a053a851a850a8918484a140a1a381a0818031) = box17503_14_gram1857_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x809490529285954354a193814381408184a082a053a851a850a8918484a140a1a381a0818031 box17503_14_gram1857_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x809490529285954354a193814381408184a082a053a8 box17503_14_gram1857_run8_eq (box17503_14_gram1857_run16_eq))

def box17503_14_gram1857 : Tree 11 := .close 19 0x809490529285954354a193814381408184a082a053a851a850a8918484a140a1a381a0818031
private theorem box17503_14_gram1857_checked : box17503_14_gram1857.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1856_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1857_run (by decide +kernel)

private def box17503_14_gram1858_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1856_right.bind (run row17503Orientation.signs 8 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a981938143819081408184a082a053a851a850a8a2859184908484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1858_run0 : Option (Grid 11) := box17503_14_gram1858_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1858_run0_eq : (box17503_14_gram1856_right.bind (run row17503Orientation.signs 8 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a981938143819081408184a082a053a851a850a8a2859184908484a1a381a0814081803182a0)) = box17503_14_gram1858_run0 := by decide +kernel

private def box17503_14_gram1858_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1858_run0.bind (run row17503Orientation.signs 8 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a981938143819081408184a082a053a851a850a8a285))).map Grid.toRows)
private def box17503_14_gram1858_run8 : Option (Grid 11) := box17503_14_gram1858_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1858_run8_eq : (box17503_14_gram1858_run0.bind (run row17503Orientation.signs 8 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a981938143819081408184a082a053a851a850a8a285)) = box17503_14_gram1858_run8 := by decide +kernel

private def box17503_14_gram1858_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1858_run8.bind (run row17503Orientation.signs 8 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a98193814381))).map Grid.toRows)
private def box17503_14_gram1858_run16 : Option (Grid 11) := box17503_14_gram1858_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1858_run16_eq : (box17503_14_gram1858_run8.bind (run row17503Orientation.signs 8 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a98193814381)) = box17503_14_gram1858_run16 := by decide +kernel

private def box17503_14_gram1858_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1858_run16.bind (run row17503Orientation.signs 8 0x908490a290524081a04192a08490a9404098a285))).map Grid.toRows)
private def box17503_14_gram1858_run24 : Option (Grid 11) := box17503_14_gram1858_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1858_run24_eq : (box17503_14_gram1858_run16.bind (run row17503Orientation.signs 8 0x908490a290524081a04192a08490a9404098a285)) = box17503_14_gram1858_run24 := by decide +kernel

private def box17503_14_gram1858_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1858_run24.bind (run row17503Orientation.signs 2 0x908490a2))).map Grid.toRows)
private def box17503_14_gram1858_run32 : Option (Grid 11) := box17503_14_gram1858_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1858_run32_eq : (box17503_14_gram1858_run24.bind (run row17503Orientation.signs 2 0x908490a2)) = box17503_14_gram1858_run32 := by decide +kernel

private theorem box17503_14_gram1858_run : box17503_14_gram1856_right.bind (run row17503Orientation.signs 34 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a981938143819081408184a082a053a851a850a8a2859184908484a1a381a0814081803182a0) = box17503_14_gram1858_run32 :=
  run_from_eq row17503Orientation.signs 8 26 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a981938143819081408184a082a053a851a850a8a2859184908484a1a381a0814081803182a0 box17503_14_gram1858_run0_eq (run_from_eq row17503Orientation.signs 8 18 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a981938143819081408184a082a053a851a850a8a285 box17503_14_gram1858_run8_eq (run_from_eq row17503Orientation.signs 8 10 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a98193814381 box17503_14_gram1858_run16_eq (run_from_eq row17503Orientation.signs 8 2 0x908490a290524081a04192a08490a9404098a285 box17503_14_gram1858_run24_eq (box17503_14_gram1858_run32_eq))))

def box17503_14_gram1858 : Tree 11 := .close 34 0x908490a290524081a04192a08490a9404098a285905284a09285954354a1a981938143819081408184a082a053a851a850a8a2859184908484a1a381a0814081803182a0
private theorem box17503_14_gram1858_checked : box17503_14_gram1858.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1856_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1858_run (by decide +kernel)

def box17503_14_gram1856 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a28582a0a25151a8 1 8 (140773561118213) box17503_14_gram1857 box17503_14_gram1858
private theorem box17503_14_gram1856_checked : box17503_14_gram1856.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1855_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1856_run box17503_14_gram1856_left_eq box17503_14_gram1856_right_eq box17503_14_gram1857_checked box17503_14_gram1858_checked

private def box17503_14_gram1859_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1855_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081))).map Grid.toRows)
private def box17503_14_gram1859_run0 : Option (Grid 11) := box17503_14_gram1859_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1859_run0_eq : (box17503_14_gram1855_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081)) = box17503_14_gram1859_run0 := by decide +kernel

private def box17503_14_gram1859_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1859_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0))).map Grid.toRows)
private def box17503_14_gram1859_run8 : Option (Grid 11) := box17503_14_gram1859_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1859_run8_eq : (box17503_14_gram1859_run0.bind (run row17503Orientation.signs 4 0xa28582a0a28582a0)) = box17503_14_gram1859_run8 := by decide +kernel

private theorem box17503_14_gram1859_run : box17503_14_gram1855_right.bind (run row17503Orientation.signs 12 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081) = box17503_14_gram1859_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081 box17503_14_gram1859_run0_eq (box17503_14_gram1859_run8_eq)

private def box17503_14_gram1859_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1859_run8 0 0 1 8 (140773561118213) false).map Grid.toRows)
private def box17503_14_gram1859_left : Option (Grid 11) := box17503_14_gram1859_leftRows.map Grid.ofRows
private theorem box17503_14_gram1859_left_eq : splitChild? row17503Orientation.signs box17503_14_gram1859_run8 0 0 1 8 (140773561118213) false = box17503_14_gram1859_left := by decide +kernel

private def box17503_14_gram1859_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_14_gram1859_run8 0 0 1 8 (140773561118213) true).map Grid.toRows)
private def box17503_14_gram1859_right : Option (Grid 11) := box17503_14_gram1859_rightRows.map Grid.ofRows
private theorem box17503_14_gram1859_right_eq : splitChild? row17503Orientation.signs box17503_14_gram1859_run8 0 0 1 8 (140773561118213) true = box17503_14_gram1859_right := by decide +kernel

private def box17503_14_gram1860_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1859_left.bind (run row17503Orientation.signs 8 0x8094906260329231324021304298918443814081923184a082a042a032a021a0918440a1a3819381a0818031))).map Grid.toRows)
private def box17503_14_gram1860_run0 : Option (Grid 11) := box17503_14_gram1860_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1860_run0_eq : (box17503_14_gram1859_left.bind (run row17503Orientation.signs 8 0x8094906260329231324021304298918443814081923184a082a042a032a021a0918440a1a3819381a0818031)) = box17503_14_gram1860_run0 := by decide +kernel

private def box17503_14_gram1860_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1860_run0.bind (run row17503Orientation.signs 8 0x8094906260329231324021304298918443814081923184a082a042a0))).map Grid.toRows)
private def box17503_14_gram1860_run8 : Option (Grid 11) := box17503_14_gram1860_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1860_run8_eq : (box17503_14_gram1860_run0.bind (run row17503Orientation.signs 8 0x8094906260329231324021304298918443814081923184a082a042a0)) = box17503_14_gram1860_run8 := by decide +kernel

private def box17503_14_gram1860_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1860_run8.bind (run row17503Orientation.signs 6 0x809490626032923132402130))).map Grid.toRows)
private def box17503_14_gram1860_run16 : Option (Grid 11) := box17503_14_gram1860_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1860_run16_eq : (box17503_14_gram1860_run8.bind (run row17503Orientation.signs 6 0x809490626032923132402130)) = box17503_14_gram1860_run16 := by decide +kernel

private theorem box17503_14_gram1860_run : box17503_14_gram1859_left.bind (run row17503Orientation.signs 22 0x8094906260329231324021304298918443814081923184a082a042a032a021a0918440a1a3819381a0818031) = box17503_14_gram1860_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x8094906260329231324021304298918443814081923184a082a042a032a021a0918440a1a3819381a0818031 box17503_14_gram1860_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x8094906260329231324021304298918443814081923184a082a042a0 box17503_14_gram1860_run8_eq (box17503_14_gram1860_run16_eq))

def box17503_14_gram1860 : Tree 11 := .close 22 0x8094906260329231324021304298918443814081923184a082a042a032a021a0918440a1a3819381a0818031
private theorem box17503_14_gram1860_checked : box17503_14_gram1860.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1859_left = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1860_run (by decide +kernel)

private def box17503_14_gram1861_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1859_right.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0))).map Grid.toRows)
private def box17503_14_gram1861_run0 : Option (Grid 11) := box17503_14_gram1861_run0Rows.map Grid.ofRows
private theorem box17503_14_gram1861_run0_eq : (box17503_14_gram1859_right.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0)) = box17503_14_gram1861_run0 := by decide +kernel

private def box17503_14_gram1861_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1861_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8))).map Grid.toRows)
private def box17503_14_gram1861_run8 : Option (Grid 11) := box17503_14_gram1861_run8Rows.map Grid.ofRows
private theorem box17503_14_gram1861_run8_eq : (box17503_14_gram1861_run0.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8)) = box17503_14_gram1861_run8 := by decide +kernel

private def box17503_14_gram1861_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1861_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a1))).map Grid.toRows)
private def box17503_14_gram1861_run16 : Option (Grid 11) := box17503_14_gram1861_run16Rows.map Grid.ofRows
private theorem box17503_14_gram1861_run16_eq : (box17503_14_gram1861_run8.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a1)) = box17503_14_gram1861_run16 := by decide +kernel

private def box17503_14_gram1861_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1861_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a0))).map Grid.toRows)
private def box17503_14_gram1861_run24 : Option (Grid 11) := box17503_14_gram1861_run24Rows.map Grid.ofRows
private theorem box17503_14_gram1861_run24_eq : (box17503_14_gram1861_run16.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a0)) = box17503_14_gram1861_run24 := by decide +kernel

private def box17503_14_gram1861_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1861_run24.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a8))).map Grid.toRows)
private def box17503_14_gram1861_run32 : Option (Grid 11) := box17503_14_gram1861_run32Rows.map Grid.ofRows
private theorem box17503_14_gram1861_run32_eq : (box17503_14_gram1861_run24.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a8)) = box17503_14_gram1861_run32 := by decide +kernel

private def box17503_14_gram1861_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1861_run32.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a49184))).map Grid.toRows)
private def box17503_14_gram1861_run40 : Option (Grid 11) := box17503_14_gram1861_run40Rows.map Grid.ofRows
private theorem box17503_14_gram1861_run40_eq : (box17503_14_gram1861_run32.bind (run row17503Orientation.signs 8 0x4392934292a142a14381a940a2402130a9203210a28521a49184)) = box17503_14_gram1861_run40 := by decide +kernel

private def box17503_14_gram1861_run48Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_14_gram1861_run40.bind (run row17503Orientation.signs 5 0x4392934292a142a14381))).map Grid.toRows)
private def box17503_14_gram1861_run48 : Option (Grid 11) := box17503_14_gram1861_run48Rows.map Grid.ofRows
private theorem box17503_14_gram1861_run48_eq : (box17503_14_gram1861_run40.bind (run row17503Orientation.signs 5 0x4392934292a142a14381)) = box17503_14_gram1861_run48 := by decide +kernel

private theorem box17503_14_gram1861_run : box17503_14_gram1859_right.bind (run row17503Orientation.signs 53 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0) = box17503_14_gram1861_run48 :=
  run_from_eq row17503Orientation.signs 8 45 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0 box17503_14_gram1861_run0_eq (run_from_eq row17503Orientation.signs 8 37 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8 box17503_14_gram1861_run8_eq (run_from_eq row17503Orientation.signs 8 29 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a1 box17503_14_gram1861_run16_eq (run_from_eq row17503Orientation.signs 8 21 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a0 box17503_14_gram1861_run24_eq (run_from_eq row17503Orientation.signs 8 13 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a8 box17503_14_gram1861_run32_eq (run_from_eq row17503Orientation.signs 8 5 0x4392934292a142a14381a940a2402130a9203210a28521a49184 box17503_14_gram1861_run40_eq (box17503_14_gram1861_run48_eq))))))

def box17503_14_gram1861 : Tree 11 := .close 53 0x4392934292a142a14381a940a2402130a9203210a28521a491844293905284a082a021a0324093a892a84298a2859582a98143819081408184a082a042a0a285928591849084954354a193814381408184a082a053a851a850a8a285918484a1a381a0814081803182a0
private theorem box17503_14_gram1861_checked : box17503_14_gram1861.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1859_right = true :=
  Tree.checkToFrom_close_eq box17503_14_gram1861_run (by decide +kernel)

def box17503_14_gram1859 : Tree 11 := .split 12 0xa28582a0a28582a0a28582a0a28582a0a25184a051a8a081 1 8 (140773561118213) box17503_14_gram1860 box17503_14_gram1861
private theorem box17503_14_gram1859_checked : box17503_14_gram1859.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1855_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1859_run box17503_14_gram1859_left_eq box17503_14_gram1859_right_eq box17503_14_gram1860_checked box17503_14_gram1861_checked

def box17503_14_gram1855 : Tree 11 := .split 6 0x904151a4918484a140a1a041 8 10 (-40397740279893) box17503_14_gram1856 box17503_14_gram1859
private theorem box17503_14_gram1855_checked : box17503_14_gram1855.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1847_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1855_run box17503_14_gram1855_left_eq box17503_14_gram1855_right_eq box17503_14_gram1856_checked box17503_14_gram1859_checked

def box17503_14_gram1847 : Tree 11 := .split 2 0xa0818031 1 10 (139024183135517) box17503_14_gram1848 box17503_14_gram1855
private theorem box17503_14_gram1847_checked : box17503_14_gram1847.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1843_right = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1847_run box17503_14_gram1847_left_eq box17503_14_gram1847_right_eq box17503_14_gram1848_checked box17503_14_gram1855_checked

def box17503_14_gram1843 : Tree 11 := .split 1 0xa083 1 8 (128795131357800) box17503_14_gram1844 box17503_14_gram1847
theorem box17503_14_gram1843_checked : box17503_14_gram1843.checkToFrom row17503Orientation.signs (fun _ => false) box17503_14_gram1842_left = true :=
  Tree.checkToFrom_split_eq box17503_14_gram1843_run box17503_14_gram1843_left_eq box17503_14_gram1843_right_eq box17503_14_gram1844_checked box17503_14_gram1847_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
