module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

public import LinePackings.Certificates.Direct.Order11StressFaces.Part08.Row17503Box15.Bounds

/-! # Gram checks for row 17503 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order11StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box17503_15_gram1402_run : box17503_15_gram1401_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1401_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1401_left

private def box17503_15_gram1402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1401_left 0 0 1 8 (57881936604164) false).map Grid.toRows)
private def box17503_15_gram1402_left : Option (Grid 11) := box17503_15_gram1402_leftRows.map Grid.ofRows
private theorem box17503_15_gram1402_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1401_left 0 0 1 8 (57881936604164) false = box17503_15_gram1402_left := by decide +kernel

private def box17503_15_gram1402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1401_left 0 0 1 8 (57881936604164) true).map Grid.toRows)
private def box17503_15_gram1402_right : Option (Grid 11) := box17503_15_gram1402_rightRows.map Grid.ofRows
private theorem box17503_15_gram1402_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1401_left 0 0 1 8 (57881936604164) true = box17503_15_gram1402_right := by decide +kernel

private def box17503_15_gram1403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1402_left.bind (run row17503Orientation.signs 1 0x7081))).map Grid.toRows)
private def box17503_15_gram1403_run0 : Option (Grid 11) := box17503_15_gram1403_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1403_run0_eq : (box17503_15_gram1402_left.bind (run row17503Orientation.signs 1 0x7081)) = box17503_15_gram1403_run0 := by decide +kernel

private theorem box17503_15_gram1403_run : box17503_15_gram1402_left.bind (run row17503Orientation.signs 1 0x7081) = box17503_15_gram1403_run0 :=
  box17503_15_gram1403_run0_eq

private def box17503_15_gram1403_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1403_run0 0 0 1 10 (176538294099918) false).map Grid.toRows)
private def box17503_15_gram1403_left : Option (Grid 11) := box17503_15_gram1403_leftRows.map Grid.ofRows
private theorem box17503_15_gram1403_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1403_run0 0 0 1 10 (176538294099918) false = box17503_15_gram1403_left := by decide +kernel

private def box17503_15_gram1403_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1403_run0 0 0 1 10 (176538294099918) true).map Grid.toRows)
private def box17503_15_gram1403_right : Option (Grid 11) := box17503_15_gram1403_rightRows.map Grid.ofRows
private theorem box17503_15_gram1403_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1403_run0 0 0 1 10 (176538294099918) true = box17503_15_gram1403_right := by decide +kernel

private def box17503_15_gram1404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1403_left.bind (run row17503Orientation.signs 6 0x804184a080a140a1a081a071))).map Grid.toRows)
private def box17503_15_gram1404_run0 : Option (Grid 11) := box17503_15_gram1404_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1404_run0_eq : (box17503_15_gram1403_left.bind (run row17503Orientation.signs 6 0x804184a080a140a1a081a071)) = box17503_15_gram1404_run0 := by decide +kernel

private theorem box17503_15_gram1404_run : box17503_15_gram1403_left.bind (run row17503Orientation.signs 6 0x804184a080a140a1a081a071) = box17503_15_gram1404_run0 :=
  box17503_15_gram1404_run0_eq

def box17503_15_gram1404 : Tree 11 := .close 6 0x804184a080a140a1a081a071
private theorem box17503_15_gram1404_checked : box17503_15_gram1404.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1403_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1404_run (by decide +kernel)

private def box17503_15_gram1405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1403_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081804184a040a1a081a071a041))).map Grid.toRows)
private def box17503_15_gram1405_run0 : Option (Grid 11) := box17503_15_gram1405_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1405_run0_eq : (box17503_15_gram1403_right.bind (run row17503Orientation.signs 8 0x8041403184a043104381a081804184a040a1a081a071a041)) = box17503_15_gram1405_run0 := by decide +kernel

private def box17503_15_gram1405_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1405_run0.bind (run row17503Orientation.signs 4 0x8041403184a04310))).map Grid.toRows)
private def box17503_15_gram1405_run8 : Option (Grid 11) := box17503_15_gram1405_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1405_run8_eq : (box17503_15_gram1405_run0.bind (run row17503Orientation.signs 4 0x8041403184a04310)) = box17503_15_gram1405_run8 := by decide +kernel

private theorem box17503_15_gram1405_run : box17503_15_gram1403_right.bind (run row17503Orientation.signs 12 0x8041403184a043104381a081804184a040a1a081a071a041) = box17503_15_gram1405_run8 :=
  run_from_eq row17503Orientation.signs 8 4 0x8041403184a043104381a081804184a040a1a081a071a041 box17503_15_gram1405_run0_eq (box17503_15_gram1405_run8_eq)

def box17503_15_gram1405 : Tree 11 := .close 12 0x8041403184a043104381a081804184a040a1a081a071a041
private theorem box17503_15_gram1405_checked : box17503_15_gram1405.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1403_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1405_run (by decide +kernel)

def box17503_15_gram1403 : Tree 11 := .split 1 0x7081 1 10 (176538294099918) box17503_15_gram1404 box17503_15_gram1405
private theorem box17503_15_gram1403_checked : box17503_15_gram1403.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1402_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1403_run box17503_15_gram1403_left_eq box17503_15_gram1403_right_eq box17503_15_gram1404_checked box17503_15_gram1405_checked

private def box17503_15_gram1406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1402_right.bind (run row17503Orientation.signs 1 0x8031))).map Grid.toRows)
private def box17503_15_gram1406_run0 : Option (Grid 11) := box17503_15_gram1406_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1406_run0_eq : (box17503_15_gram1402_right.bind (run row17503Orientation.signs 1 0x8031)) = box17503_15_gram1406_run0 := by decide +kernel

private theorem box17503_15_gram1406_run : box17503_15_gram1402_right.bind (run row17503Orientation.signs 1 0x8031) = box17503_15_gram1406_run0 :=
  box17503_15_gram1406_run0_eq

private def box17503_15_gram1406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1406_run0 0 0 1 10 (176538294099918) false).map Grid.toRows)
private def box17503_15_gram1406_left : Option (Grid 11) := box17503_15_gram1406_leftRows.map Grid.ofRows
private theorem box17503_15_gram1406_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1406_run0 0 0 1 10 (176538294099918) false = box17503_15_gram1406_left := by decide +kernel

private def box17503_15_gram1406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1406_run0 0 0 1 10 (176538294099918) true).map Grid.toRows)
private def box17503_15_gram1406_right : Option (Grid 11) := box17503_15_gram1406_rightRows.map Grid.ofRows
private theorem box17503_15_gram1406_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1406_run0 0 0 1 10 (176538294099918) true = box17503_15_gram1406_right := by decide +kernel

private def box17503_15_gram1407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1406_left.bind (run row17503Orientation.signs 1 0xa031))).map Grid.toRows)
private def box17503_15_gram1407_run0 : Option (Grid 11) := box17503_15_gram1407_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1407_run0_eq : (box17503_15_gram1406_left.bind (run row17503Orientation.signs 1 0xa031)) = box17503_15_gram1407_run0 := by decide +kernel

private theorem box17503_15_gram1407_run : box17503_15_gram1406_left.bind (run row17503Orientation.signs 1 0xa031) = box17503_15_gram1407_run0 :=
  box17503_15_gram1407_run0_eq

private def box17503_15_gram1407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1407_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram1407_left : Option (Grid 11) := box17503_15_gram1407_leftRows.map Grid.ofRows
private theorem box17503_15_gram1407_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1407_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram1407_left := by decide +kernel

private def box17503_15_gram1407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1407_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram1407_right : Option (Grid 11) := box17503_15_gram1407_rightRows.map Grid.ofRows
private theorem box17503_15_gram1407_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1407_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram1407_right := by decide +kernel

private theorem box17503_15_gram1408_run : box17503_15_gram1407_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1407_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1407_left

private def box17503_15_gram1408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1407_left 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1408_left : Option (Grid 11) := box17503_15_gram1408_leftRows.map Grid.ofRows
private theorem box17503_15_gram1408_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1407_left 0 0 1 8 (81750876334516) false = box17503_15_gram1408_left := by decide +kernel

private def box17503_15_gram1408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1407_left 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1408_right : Option (Grid 11) := box17503_15_gram1408_rightRows.map Grid.ofRows
private theorem box17503_15_gram1408_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1407_left 0 0 1 8 (81750876334516) true = box17503_15_gram1408_right := by decide +kernel

private def box17503_15_gram1409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1408_left.bind (run row17503Orientation.signs 8 0x4031431040314310403143104381403184a0a980431043814081904184a091a4a08140818031))).map Grid.toRows)
private def box17503_15_gram1409_run0 : Option (Grid 11) := box17503_15_gram1409_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1409_run0_eq : (box17503_15_gram1408_left.bind (run row17503Orientation.signs 8 0x4031431040314310403143104381403184a0a980431043814081904184a091a4a08140818031)) = box17503_15_gram1409_run0 := by decide +kernel

private def box17503_15_gram1409_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1409_run0.bind (run row17503Orientation.signs 8 0x4031431040314310403143104381403184a0a9804310))).map Grid.toRows)
private def box17503_15_gram1409_run8 : Option (Grid 11) := box17503_15_gram1409_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1409_run8_eq : (box17503_15_gram1409_run0.bind (run row17503Orientation.signs 8 0x4031431040314310403143104381403184a0a9804310)) = box17503_15_gram1409_run8 := by decide +kernel

private def box17503_15_gram1409_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1409_run8.bind (run row17503Orientation.signs 3 0x403143104031))).map Grid.toRows)
private def box17503_15_gram1409_run16 : Option (Grid 11) := box17503_15_gram1409_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1409_run16_eq : (box17503_15_gram1409_run8.bind (run row17503Orientation.signs 3 0x403143104031)) = box17503_15_gram1409_run16 := by decide +kernel

private theorem box17503_15_gram1409_run : box17503_15_gram1408_left.bind (run row17503Orientation.signs 19 0x4031431040314310403143104381403184a0a980431043814081904184a091a4a08140818031) = box17503_15_gram1409_run16 :=
  run_from_eq row17503Orientation.signs 8 11 0x4031431040314310403143104381403184a0a980431043814081904184a091a4a08140818031 box17503_15_gram1409_run0_eq (run_from_eq row17503Orientation.signs 8 3 0x4031431040314310403143104381403184a0a9804310 box17503_15_gram1409_run8_eq (box17503_15_gram1409_run16_eq))

private def box17503_15_gram1409_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1409_run16 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram1409_left : Option (Grid 11) := box17503_15_gram1409_leftRows.map Grid.ofRows
private theorem box17503_15_gram1409_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1409_run16 0 0 1 10 (164259653656738) false = box17503_15_gram1409_left := by decide +kernel

private def box17503_15_gram1409_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1409_run16 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram1409_right : Option (Grid 11) := box17503_15_gram1409_rightRows.map Grid.ofRows
private theorem box17503_15_gram1409_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1409_run16 0 0 1 10 (164259653656738) true = box17503_15_gram1409_right := by decide +kernel

private def box17503_15_gram1410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1409_left.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431923184a082a032a021a0a250431053a850a893849184a081a341843140314310))).map Grid.toRows)
private def box17503_15_gram1410_run0 : Option (Grid 11) := box17503_15_gram1410_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1410_run0_eq : (box17503_15_gram1409_left.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431923184a082a032a021a0a250431053a850a893849184a081a341843140314310)) = box17503_15_gram1410_run0 := by decide +kernel

private def box17503_15_gram1410_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1410_run0.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431923184a082a032a021a0a250431053a8))).map Grid.toRows)
private def box17503_15_gram1410_run8 : Option (Grid 11) := box17503_15_gram1410_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1410_run8_eq : (box17503_15_gram1410_run0.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431923184a082a032a021a0a250431053a8)) = box17503_15_gram1410_run8 := by decide +kernel

private def box17503_15_gram1410_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1410_run8.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431))).map Grid.toRows)
private def box17503_15_gram1410_run16 : Option (Grid 11) := box17503_15_gram1410_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1410_run16_eq : (box17503_15_gram1410_run8.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431)) = box17503_15_gram1410_run16 := by decide +kernel

private def box17503_15_gram1410_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1410_run16.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3))).map Grid.toRows)
private def box17503_15_gram1410_run24 : Option (Grid 11) := box17503_15_gram1410_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1410_run24_eq : (box17503_15_gram1410_run16.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3)) = box17503_15_gram1410_run24 := by decide +kernel

private def box17503_15_gram1410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1410_run24.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940))).map Grid.toRows)
private def box17503_15_gram1410_run32 : Option (Grid 11) := box17503_15_gram1410_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1410_run32_eq : (box17503_15_gram1410_run24.bind (run row17503Orientation.signs 8 0x953232919381923132a091a021a0a2909580a940)) = box17503_15_gram1410_run32 := by decide +kernel

private def box17503_15_gram1410_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1410_run32.bind (run row17503Orientation.signs 2 0x95323291))).map Grid.toRows)
private def box17503_15_gram1410_run40 : Option (Grid 11) := box17503_15_gram1410_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1410_run40_eq : (box17503_15_gram1410_run32.bind (run row17503Orientation.signs 2 0x95323291)) = box17503_15_gram1410_run40 := by decide +kernel

private theorem box17503_15_gram1410_run : box17503_15_gram1409_left.bind (run row17503Orientation.signs 42 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431923184a082a032a021a0a250431053a850a893849184a081a341843140314310) = box17503_15_gram1410_run40 :=
  run_from_eq row17503Orientation.signs 8 34 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431923184a082a032a021a0a250431053a850a893849184a081a341843140314310 box17503_15_gram1410_run0_eq (run_from_eq row17503Orientation.signs 8 26 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431923184a082a032a021a0a250431053a8 box17503_15_gram1410_run8_eq (run_from_eq row17503Orientation.signs 8 18 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431 box17503_15_gram1410_run16_eq (run_from_eq row17503Orientation.signs 8 10 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3 box17503_15_gram1410_run24_eq (run_from_eq row17503Orientation.signs 8 2 0x953232919381923132a091a021a0a2909580a940 box17503_15_gram1410_run32_eq (box17503_15_gram1410_run40_eq)))))

def box17503_15_gram1410 : Tree 11 := .close 42 0x953232919381923132a091a021a0a2909580a940a92021a950a8a28593849184908492a3a253a943906260526032438180418431923184a082a032a021a0a250431053a850a893849184a081a341843140314310
private theorem box17503_15_gram1410_checked : box17503_15_gram1410.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1409_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1410_run (by decide +kernel)

private def box17503_15_gram1411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1409_right.bind (run row17503Orientation.signs 8 0x905292a121a09580a92021a9a2859184908492a382a3a253a943a341843184a032a0a250431053a850a893849081a341a041))).map Grid.toRows)
private def box17503_15_gram1411_run0 : Option (Grid 11) := box17503_15_gram1411_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1411_run0_eq : (box17503_15_gram1409_right.bind (run row17503Orientation.signs 8 0x905292a121a09580a92021a9a2859184908492a382a3a253a943a341843184a032a0a250431053a850a893849081a341a041)) = box17503_15_gram1411_run0 := by decide +kernel

private def box17503_15_gram1411_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1411_run0.bind (run row17503Orientation.signs 8 0x905292a121a09580a92021a9a2859184908492a382a3a253a943a341843184a032a0))).map Grid.toRows)
private def box17503_15_gram1411_run8 : Option (Grid 11) := box17503_15_gram1411_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1411_run8_eq : (box17503_15_gram1411_run0.bind (run row17503Orientation.signs 8 0x905292a121a09580a92021a9a2859184908492a382a3a253a943a341843184a032a0)) = box17503_15_gram1411_run8 := by decide +kernel

private def box17503_15_gram1411_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1411_run8.bind (run row17503Orientation.signs 8 0x905292a121a09580a92021a9a28591849084))).map Grid.toRows)
private def box17503_15_gram1411_run16 : Option (Grid 11) := box17503_15_gram1411_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1411_run16_eq : (box17503_15_gram1411_run8.bind (run row17503Orientation.signs 8 0x905292a121a09580a92021a9a28591849084)) = box17503_15_gram1411_run16 := by decide +kernel

private def box17503_15_gram1411_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1411_run16.bind (run row17503Orientation.signs 1 0x9052))).map Grid.toRows)
private def box17503_15_gram1411_run24 : Option (Grid 11) := box17503_15_gram1411_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1411_run24_eq : (box17503_15_gram1411_run16.bind (run row17503Orientation.signs 1 0x9052)) = box17503_15_gram1411_run24 := by decide +kernel

private theorem box17503_15_gram1411_run : box17503_15_gram1409_right.bind (run row17503Orientation.signs 25 0x905292a121a09580a92021a9a2859184908492a382a3a253a943a341843184a032a0a250431053a850a893849081a341a041) = box17503_15_gram1411_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0x905292a121a09580a92021a9a2859184908492a382a3a253a943a341843184a032a0a250431053a850a893849081a341a041 box17503_15_gram1411_run0_eq (run_from_eq row17503Orientation.signs 8 9 0x905292a121a09580a92021a9a2859184908492a382a3a253a943a341843184a032a0 box17503_15_gram1411_run8_eq (run_from_eq row17503Orientation.signs 8 1 0x905292a121a09580a92021a9a28591849084 box17503_15_gram1411_run16_eq (box17503_15_gram1411_run24_eq)))

def box17503_15_gram1411 : Tree 11 := .close 25 0x905292a121a09580a92021a9a2859184908492a382a3a253a943a341843184a032a0a250431053a850a893849081a341a041
private theorem box17503_15_gram1411_checked : box17503_15_gram1411.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1409_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1411_run (by decide +kernel)

def box17503_15_gram1409 : Tree 11 := .split 19 0x4031431040314310403143104381403184a0a980431043814081904184a091a4a08140818031 1 10 (164259653656738) box17503_15_gram1410 box17503_15_gram1411
private theorem box17503_15_gram1409_checked : box17503_15_gram1409.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1408_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1409_run box17503_15_gram1409_left_eq box17503_15_gram1409_right_eq box17503_15_gram1410_checked box17503_15_gram1411_checked

private def box17503_15_gram1412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1408_right.bind (run row17503Orientation.signs 7 0x904191a4408184a0a08140818031))).map Grid.toRows)
private def box17503_15_gram1412_run0 : Option (Grid 11) := box17503_15_gram1412_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1412_run0_eq : (box17503_15_gram1408_right.bind (run row17503Orientation.signs 7 0x904191a4408184a0a08140818031)) = box17503_15_gram1412_run0 := by decide +kernel

private theorem box17503_15_gram1412_run : box17503_15_gram1408_right.bind (run row17503Orientation.signs 7 0x904191a4408184a0a08140818031) = box17503_15_gram1412_run0 :=
  box17503_15_gram1412_run0_eq

private def box17503_15_gram1412_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1412_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram1412_left : Option (Grid 11) := box17503_15_gram1412_leftRows.map Grid.ofRows
private theorem box17503_15_gram1412_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1412_run0 0 0 1 10 (164259653656738) false = box17503_15_gram1412_left := by decide +kernel

private def box17503_15_gram1412_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1412_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram1412_right : Option (Grid 11) := box17503_15_gram1412_rightRows.map Grid.ofRows
private theorem box17503_15_gram1412_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1412_run0 0 0 1 10 (164259653656738) true = box17503_15_gram1412_right := by decide +kernel

private def box17503_15_gram1413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1412_left.bind (run row17503Orientation.signs 1 0xa081))).map Grid.toRows)
private def box17503_15_gram1413_run0 : Option (Grid 11) := box17503_15_gram1413_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1413_run0_eq : (box17503_15_gram1412_left.bind (run row17503Orientation.signs 1 0xa081)) = box17503_15_gram1413_run0 := by decide +kernel

private theorem box17503_15_gram1413_run : box17503_15_gram1412_left.bind (run row17503Orientation.signs 1 0xa081) = box17503_15_gram1413_run0 :=
  box17503_15_gram1413_run0_eq

private def box17503_15_gram1413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1413_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1413_left : Option (Grid 11) := box17503_15_gram1413_leftRows.map Grid.ofRows
private theorem box17503_15_gram1413_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1413_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1413_left := by decide +kernel

private def box17503_15_gram1413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1413_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1413_right : Option (Grid 11) := box17503_15_gram1413_rightRows.map Grid.ofRows
private theorem box17503_15_gram1413_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1413_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1413_right := by decide +kernel

private def box17503_15_gram1414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1413_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8))).map Grid.toRows)
private def box17503_15_gram1414_run0 : Option (Grid 11) := box17503_15_gram1414_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1414_run0_eq : (box17503_15_gram1413_left.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8)) = box17503_15_gram1414_run0 := by decide +kernel

private def box17503_15_gram1414_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1414_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285))).map Grid.toRows)
private def box17503_15_gram1414_run8 : Option (Grid 11) := box17503_15_gram1414_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1414_run8_eq : (box17503_15_gram1414_run0.bind (run row17503Orientation.signs 8 0x809490a2905292a121a0a9809580a285)) = box17503_15_gram1414_run8 := by decide +kernel

private theorem box17503_15_gram1414_run : box17503_15_gram1413_left.bind (run row17503Orientation.signs 16 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8) = box17503_15_gram1414_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8 box17503_15_gram1414_run0_eq (box17503_15_gram1414_run8_eq)

def box17503_15_gram1414 : Tree 11 := .close 16 0x809490a2905292a121a0a9809580a285908182a0a285918484a082a0a25050a8
private theorem box17503_15_gram1414_checked : box17503_15_gram1414.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1413_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1414_run (by decide +kernel)

private def box17503_15_gram1415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1413_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98184a021a0a28582a09580a25050a891849084a081408184a0))).map Grid.toRows)
private def box17503_15_gram1415_run0 : Option (Grid 11) := box17503_15_gram1415_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1415_run0_eq : (box17503_15_gram1413_right.bind (run row17503Orientation.signs 8 0x8094905292a1a98184a021a0a28582a09580a25050a891849084a081408184a0)) = box17503_15_gram1415_run0 := by decide +kernel

private def box17503_15_gram1415_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1415_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98184a021a0a28582a0))).map Grid.toRows)
private def box17503_15_gram1415_run8 : Option (Grid 11) := box17503_15_gram1415_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1415_run8_eq : (box17503_15_gram1415_run0.bind (run row17503Orientation.signs 8 0x8094905292a1a98184a021a0a28582a0)) = box17503_15_gram1415_run8 := by decide +kernel

private theorem box17503_15_gram1415_run : box17503_15_gram1413_right.bind (run row17503Orientation.signs 16 0x8094905292a1a98184a021a0a28582a09580a25050a891849084a081408184a0) = box17503_15_gram1415_run8 :=
  run_from_eq row17503Orientation.signs 8 8 0x8094905292a1a98184a021a0a28582a09580a25050a891849084a081408184a0 box17503_15_gram1415_run0_eq (box17503_15_gram1415_run8_eq)

def box17503_15_gram1415 : Tree 11 := .close 16 0x8094905292a1a98184a021a0a28582a09580a25050a891849084a081408184a0
private theorem box17503_15_gram1415_checked : box17503_15_gram1415.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1413_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1415_run (by decide +kernel)

def box17503_15_gram1413 : Tree 11 := .split 1 0xa081 8 10 (-90587810997658) box17503_15_gram1414 box17503_15_gram1415
private theorem box17503_15_gram1413_checked : box17503_15_gram1413.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1412_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1413_run box17503_15_gram1413_left_eq box17503_15_gram1413_right_eq box17503_15_gram1414_checked box17503_15_gram1415_checked

private def box17503_15_gram1416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1412_right.bind (run row17503Orientation.signs 1 0xa041))).map Grid.toRows)
private def box17503_15_gram1416_run0 : Option (Grid 11) := box17503_15_gram1416_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1416_run0_eq : (box17503_15_gram1412_right.bind (run row17503Orientation.signs 1 0xa041)) = box17503_15_gram1416_run0 := by decide +kernel

private theorem box17503_15_gram1416_run : box17503_15_gram1412_right.bind (run row17503Orientation.signs 1 0xa041) = box17503_15_gram1416_run0 :=
  box17503_15_gram1416_run0_eq

private def box17503_15_gram1416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1416_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1416_left : Option (Grid 11) := box17503_15_gram1416_leftRows.map Grid.ofRows
private theorem box17503_15_gram1416_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1416_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1416_left := by decide +kernel

private def box17503_15_gram1416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1416_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1416_right : Option (Grid 11) := box17503_15_gram1416_rightRows.map Grid.ofRows
private theorem box17503_15_gram1416_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1416_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1416_right := by decide +kernel

private def box17503_15_gram1417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1416_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0a9809580a2859184908184a082a0a28591846052408184a082a0a25050a882a5))).map Grid.toRows)
private def box17503_15_gram1417_run0 : Option (Grid 11) := box17503_15_gram1417_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1417_run0_eq : (box17503_15_gram1416_left.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0a9809580a2859184908184a082a0a28591846052408184a082a0a25050a882a5)) = box17503_15_gram1417_run0 := by decide +kernel

private def box17503_15_gram1417_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1417_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0a9809580a2859184908184a082a0a285))).map Grid.toRows)
private def box17503_15_gram1417_run8 : Option (Grid 11) := box17503_15_gram1417_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1417_run8_eq : (box17503_15_gram1417_run0.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0a9809580a2859184908184a082a0a285)) = box17503_15_gram1417_run8 := by decide +kernel

private def box17503_15_gram1417_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1417_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0))).map Grid.toRows)
private def box17503_15_gram1417_run16 : Option (Grid 11) := box17503_15_gram1417_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1417_run16_eq : (box17503_15_gram1417_run8.bind (run row17503Orientation.signs 8 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0)) = box17503_15_gram1417_run16 := by decide +kernel

private def box17503_15_gram1417_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1417_run16.bind (run row17503Orientation.signs 7 0xa092905292a19081a94191a491a2))).map Grid.toRows)
private def box17503_15_gram1417_run24 : Option (Grid 11) := box17503_15_gram1417_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1417_run24_eq : (box17503_15_gram1417_run16.bind (run row17503Orientation.signs 7 0xa092905292a19081a94191a491a2)) = box17503_15_gram1417_run24 := by decide +kernel

private theorem box17503_15_gram1417_run : box17503_15_gram1416_left.bind (run row17503Orientation.signs 31 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0a9809580a2859184908184a082a0a28591846052408184a082a0a25050a882a5) = box17503_15_gram1417_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0a9809580a2859184908184a082a0a28591846052408184a082a0a25050a882a5 box17503_15_gram1417_run0_eq (run_from_eq row17503Orientation.signs 8 15 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0a9809580a2859184908184a082a0a285 box17503_15_gram1417_run8_eq (run_from_eq row17503Orientation.signs 8 7 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0 box17503_15_gram1417_run16_eq (box17503_15_gram1417_run24_eq)))

def box17503_15_gram1417 : Tree 11 := .close 31 0xa092905292a19081a94191a491a221a0a920a285906292a1908182a021a0a9809580a2859184908184a082a0a28591846052408184a082a0a25050a882a5
private theorem box17503_15_gram1417_checked : box17503_15_gram1417.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1416_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1417_run (by decide +kernel)

private def box17503_15_gram1418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1416_right.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25050a8a081))).map Grid.toRows)
private def box17503_15_gram1418_run0 : Option (Grid 11) := box17503_15_gram1418_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1418_run0_eq : (box17503_15_gram1416_right.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25050a8a081)) = box17503_15_gram1418_run0 := by decide +kernel

private def box17503_15_gram1418_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1418_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a940a920a285905292a182a021a0a9809580a285))).map Grid.toRows)
private def box17503_15_gram1418_run8 : Option (Grid 11) := box17503_15_gram1418_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1418_run8_eq : (box17503_15_gram1418_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a0a940a920a285905292a182a021a0a9809580a285)) = box17503_15_gram1418_run8 := by decide +kernel

private def box17503_15_gram1418_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1418_run8.bind (run row17503Orientation.signs 7 0xa092905292a1908121a0a940a920))).map Grid.toRows)
private def box17503_15_gram1418_run16 : Option (Grid 11) := box17503_15_gram1418_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1418_run16_eq : (box17503_15_gram1418_run8.bind (run row17503Orientation.signs 7 0xa092905292a1908121a0a940a920)) = box17503_15_gram1418_run16 := by decide +kernel

private theorem box17503_15_gram1418_run : box17503_15_gram1416_right.bind (run row17503Orientation.signs 23 0xa092905292a1908121a0a940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25050a8a081) = box17503_15_gram1418_run16 :=
  run_from_eq row17503Orientation.signs 8 15 0xa092905292a1908121a0a940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25050a8a081 box17503_15_gram1418_run0_eq (run_from_eq row17503Orientation.signs 8 7 0xa092905292a1908121a0a940a920a285905292a182a021a0a9809580a285 box17503_15_gram1418_run8_eq (box17503_15_gram1418_run16_eq))

def box17503_15_gram1418 : Tree 11 := .close 23 0xa092905292a1908121a0a940a920a285905292a182a021a0a9809580a28591849084408184a082a0a25050a8a081
private theorem box17503_15_gram1418_checked : box17503_15_gram1418.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1416_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1418_run (by decide +kernel)

def box17503_15_gram1416 : Tree 11 := .split 1 0xa041 8 10 (-90587810997658) box17503_15_gram1417 box17503_15_gram1418
private theorem box17503_15_gram1416_checked : box17503_15_gram1416.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1412_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1416_run box17503_15_gram1416_left_eq box17503_15_gram1416_right_eq box17503_15_gram1417_checked box17503_15_gram1418_checked

def box17503_15_gram1412 : Tree 11 := .split 7 0x904191a4408184a0a08140818031 1 10 (164259653656738) box17503_15_gram1413 box17503_15_gram1416
private theorem box17503_15_gram1412_checked : box17503_15_gram1412.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1408_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1412_run box17503_15_gram1412_left_eq box17503_15_gram1412_right_eq box17503_15_gram1413_checked box17503_15_gram1416_checked

def box17503_15_gram1408 : Tree 11 := .split 0 0x0 1 8 (81750876334516) box17503_15_gram1409 box17503_15_gram1412
private theorem box17503_15_gram1408_checked : box17503_15_gram1408.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1407_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1408_run box17503_15_gram1408_left_eq box17503_15_gram1408_right_eq box17503_15_gram1409_checked box17503_15_gram1412_checked

private def box17503_15_gram1419_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1407_right.bind (run row17503Orientation.signs 8 0x904140319184438184a0431040a1a081))).map Grid.toRows)
private def box17503_15_gram1419_run0 : Option (Grid 11) := box17503_15_gram1419_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1419_run0_eq : (box17503_15_gram1407_right.bind (run row17503Orientation.signs 8 0x904140319184438184a0431040a1a081)) = box17503_15_gram1419_run0 := by decide +kernel

private theorem box17503_15_gram1419_run : box17503_15_gram1407_right.bind (run row17503Orientation.signs 8 0x904140319184438184a0431040a1a081) = box17503_15_gram1419_run0 :=
  box17503_15_gram1419_run0_eq

private def box17503_15_gram1419_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1419_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1419_left : Option (Grid 11) := box17503_15_gram1419_leftRows.map Grid.ofRows
private theorem box17503_15_gram1419_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1419_run0 0 0 1 8 (81750876334516) false = box17503_15_gram1419_left := by decide +kernel

private def box17503_15_gram1419_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1419_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1419_right : Option (Grid 11) := box17503_15_gram1419_rightRows.map Grid.ofRows
private theorem box17503_15_gram1419_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1419_run0 0 0 1 8 (81750876334516) true = box17503_15_gram1419_right := by decide +kernel

private def box17503_15_gram1420_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1419_left.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980a180a250a140a310431050a89384918490844381a08140818431803184a04310))).map Grid.toRows)
private def box17503_15_gram1420_run0 : Option (Grid 11) := box17503_15_gram1420_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1420_run0_eq : (box17503_15_gram1419_left.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980a180a250a140a310431050a89384918490844381a08140818431803184a04310)) = box17503_15_gram1420_run0 := by decide +kernel

private def box17503_15_gram1420_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1420_run0.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980a180a250a140a310431050a893849184))).map Grid.toRows)
private def box17503_15_gram1420_run8 : Option (Grid 11) := box17503_15_gram1420_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1420_run8_eq : (box17503_15_gram1420_run0.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980a180a250a140a310431050a893849184)) = box17503_15_gram1420_run8 := by decide +kernel

private def box17503_15_gram1420_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1420_run8.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980))).map Grid.toRows)
private def box17503_15_gram1420_run16 : Option (Grid 11) := box17503_15_gram1420_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1420_run16_eq : (box17503_15_gram1420_run8.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980)) = box17503_15_gram1420_run16 := by decide +kernel

private def box17503_15_gram1420_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1420_run16.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a0418041))).map Grid.toRows)
private def box17503_15_gram1420_run24 : Option (Grid 11) := box17503_15_gram1420_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1420_run24_eq : (box17503_15_gram1420_run16.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a0418041)) = box17503_15_gram1420_run24 := by decide +kernel

private def box17503_15_gram1420_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1420_run24.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140))).map Grid.toRows)
private def box17503_15_gram1420_run32 : Option (Grid 11) := box17503_15_gram1420_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1420_run32_eq : (box17503_15_gram1420_run24.bind (run row17503Orientation.signs 8 0x932132a021a0a290a3809380a940a140)) = box17503_15_gram1420_run32 := by decide +kernel

private theorem box17503_15_gram1420_run : box17503_15_gram1419_left.bind (run row17503Orientation.signs 40 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980a180a250a140a310431050a89384918490844381a08140818431803184a04310) = box17503_15_gram1420_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980a180a250a140a310431050a89384918490844381a08140818431803184a04310 box17503_15_gram1420_run0_eq (run_from_eq row17503Orientation.signs 8 24 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980a180a250a140a310431050a893849184 box17503_15_gram1420_run8_eq (run_from_eq row17503Orientation.signs 8 16 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980 box17503_15_gram1420_run16_eq (run_from_eq row17503Orientation.signs 8 8 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a0418041 box17503_15_gram1420_run24_eq (box17503_15_gram1420_run32_eq))))

def box17503_15_gram1420 : Tree 11 := .close 40 0x932132a021a0a290a3809380a940a140a2859184908490626032a081a041804184319231403184a082a032a021a0a980a180a250a140a310431050a89384918490844381a08140818431803184a04310
private theorem box17503_15_gram1420_checked : box17503_15_gram1420.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1419_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1420_run (by decide +kernel)

private def box17503_15_gram1421_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1419_right.bind (run row17503Orientation.signs 8 0x4381403184a04381a0814081803184a0))).map Grid.toRows)
private def box17503_15_gram1421_run0 : Option (Grid 11) := box17503_15_gram1421_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1421_run0_eq : (box17503_15_gram1419_right.bind (run row17503Orientation.signs 8 0x4381403184a04381a0814081803184a0)) = box17503_15_gram1421_run0 := by decide +kernel

private theorem box17503_15_gram1421_run : box17503_15_gram1419_right.bind (run row17503Orientation.signs 8 0x4381403184a04381a0814081803184a0) = box17503_15_gram1421_run0 :=
  box17503_15_gram1421_run0_eq

private def box17503_15_gram1421_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1421_run0 0 0 1 10 (164259653656738) false).map Grid.toRows)
private def box17503_15_gram1421_left : Option (Grid 11) := box17503_15_gram1421_leftRows.map Grid.ofRows
private theorem box17503_15_gram1421_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1421_run0 0 0 1 10 (164259653656738) false = box17503_15_gram1421_left := by decide +kernel

private def box17503_15_gram1421_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1421_run0 0 0 1 10 (164259653656738) true).map Grid.toRows)
private def box17503_15_gram1421_right : Option (Grid 11) := box17503_15_gram1421_rightRows.map Grid.ofRows
private theorem box17503_15_gram1421_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1421_run0 0 0 1 10 (164259653656738) true = box17503_15_gram1421_right := by decide +kernel

private def box17503_15_gram1422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1421_left.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a2859184908493814381403184a082a0a250a310431050a89184a081))).map Grid.toRows)
private def box17503_15_gram1422_run0 : Option (Grid 11) := box17503_15_gram1422_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1422_run0_eq : (box17503_15_gram1421_left.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a2859184908493814381403184a082a0a250a310431050a89184a081)) = box17503_15_gram1422_run0 := by decide +kernel

private def box17503_15_gram1422_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1422_run0.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a28591849084938143814031))).map Grid.toRows)
private def box17503_15_gram1422_run8 : Option (Grid 11) := box17503_15_gram1422_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1422_run8_eq : (box17503_15_gram1422_run0.bind (run row17503Orientation.signs 8 0x809490529231403132a021a095804310a28591849084938143814031)) = box17503_15_gram1422_run8 := by decide +kernel

private def box17503_15_gram1422_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1422_run8.bind (run row17503Orientation.signs 6 0x809490529231403132a021a0))).map Grid.toRows)
private def box17503_15_gram1422_run16 : Option (Grid 11) := box17503_15_gram1422_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1422_run16_eq : (box17503_15_gram1422_run8.bind (run row17503Orientation.signs 6 0x809490529231403132a021a0)) = box17503_15_gram1422_run16 := by decide +kernel

private theorem box17503_15_gram1422_run : box17503_15_gram1421_left.bind (run row17503Orientation.signs 22 0x809490529231403132a021a095804310a2859184908493814381403184a082a0a250a310431050a89184a081) = box17503_15_gram1422_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x809490529231403132a021a095804310a2859184908493814381403184a082a0a250a310431050a89184a081 box17503_15_gram1422_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x809490529231403132a021a095804310a28591849084938143814031 box17503_15_gram1422_run8_eq (box17503_15_gram1422_run16_eq))

def box17503_15_gram1422 : Tree 11 := .close 22 0x809490529231403132a021a095804310a2859184908493814381403184a082a0a250a310431050a89184a081
private theorem box17503_15_gram1422_checked : box17503_15_gram1422.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1421_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1422_run (by decide +kernel)

private def box17503_15_gram1423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1421_right.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a032a021a095804310a2859184938143819081403184a082a0a250a310431050a89184a041403184a0a9804310))).map Grid.toRows)
private def box17503_15_gram1423_run0 : Option (Grid 11) := box17503_15_gram1423_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1423_run0_eq : (box17503_15_gram1421_right.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a032a021a095804310a2859184938143819081403184a082a0a250a310431050a89184a041403184a0a9804310)) = box17503_15_gram1423_run0 := by decide +kernel

private def box17503_15_gram1423_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1423_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a032a021a095804310a2859184938143819081403184a082a0a250a310))).map Grid.toRows)
private def box17503_15_gram1423_run8 : Option (Grid 11) := box17503_15_gram1423_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1423_run8_eq : (box17503_15_gram1423_run0.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a032a021a095804310a2859184938143819081403184a082a0a250a310)) = box17503_15_gram1423_run8 := by decide +kernel

private def box17503_15_gram1423_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1423_run8.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a032a021a095804310a2859184))).map Grid.toRows)
private def box17503_15_gram1423_run16 : Option (Grid 11) := box17503_15_gram1423_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1423_run16_eq : (box17503_15_gram1423_run8.bind (run row17503Orientation.signs 8 0xa940a920a285905290819231403182a032a021a095804310a2859184)) = box17503_15_gram1423_run16 := by decide +kernel

private def box17503_15_gram1423_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1423_run16.bind (run row17503Orientation.signs 6 0xa940a920a285905290819231))).map Grid.toRows)
private def box17503_15_gram1423_run24 : Option (Grid 11) := box17503_15_gram1423_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1423_run24_eq : (box17503_15_gram1423_run16.bind (run row17503Orientation.signs 6 0xa940a920a285905290819231)) = box17503_15_gram1423_run24 := by decide +kernel

private theorem box17503_15_gram1423_run : box17503_15_gram1421_right.bind (run row17503Orientation.signs 30 0xa940a920a285905290819231403182a032a021a095804310a2859184938143819081403184a082a0a250a310431050a89184a041403184a0a9804310) = box17503_15_gram1423_run24 :=
  run_from_eq row17503Orientation.signs 8 22 0xa940a920a285905290819231403182a032a021a095804310a2859184938143819081403184a082a0a250a310431050a89184a041403184a0a9804310 box17503_15_gram1423_run0_eq (run_from_eq row17503Orientation.signs 8 14 0xa940a920a285905290819231403182a032a021a095804310a2859184938143819081403184a082a0a250a310 box17503_15_gram1423_run8_eq (run_from_eq row17503Orientation.signs 8 6 0xa940a920a285905290819231403182a032a021a095804310a2859184 box17503_15_gram1423_run16_eq (box17503_15_gram1423_run24_eq)))

def box17503_15_gram1423 : Tree 11 := .close 30 0xa940a920a285905290819231403182a032a021a095804310a2859184938143819081403184a082a0a250a310431050a89184a041403184a0a9804310
private theorem box17503_15_gram1423_checked : box17503_15_gram1423.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1421_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1423_run (by decide +kernel)

def box17503_15_gram1421 : Tree 11 := .split 8 0x4381403184a04381a0814081803184a0 1 10 (164259653656738) box17503_15_gram1422 box17503_15_gram1423
private theorem box17503_15_gram1421_checked : box17503_15_gram1421.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1419_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1421_run box17503_15_gram1421_left_eq box17503_15_gram1421_right_eq box17503_15_gram1422_checked box17503_15_gram1423_checked

def box17503_15_gram1419 : Tree 11 := .split 8 0x904140319184438184a0431040a1a081 1 8 (81750876334516) box17503_15_gram1420 box17503_15_gram1421
private theorem box17503_15_gram1419_checked : box17503_15_gram1419.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1407_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1419_run box17503_15_gram1419_left_eq box17503_15_gram1419_right_eq box17503_15_gram1420_checked box17503_15_gram1421_checked

def box17503_15_gram1407 : Tree 11 := .split 1 0xa031 8 10 (-78309170554478) box17503_15_gram1408 box17503_15_gram1419
private theorem box17503_15_gram1407_checked : box17503_15_gram1407.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1406_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1407_run box17503_15_gram1407_left_eq box17503_15_gram1407_right_eq box17503_15_gram1408_checked box17503_15_gram1419_checked

private def box17503_15_gram1424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1406_right.bind (run row17503Orientation.signs 2 0xa041a031))).map Grid.toRows)
private def box17503_15_gram1424_run0 : Option (Grid 11) := box17503_15_gram1424_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1424_run0_eq : (box17503_15_gram1406_right.bind (run row17503Orientation.signs 2 0xa041a031)) = box17503_15_gram1424_run0 := by decide +kernel

private theorem box17503_15_gram1424_run : box17503_15_gram1406_right.bind (run row17503Orientation.signs 2 0xa041a031) = box17503_15_gram1424_run0 :=
  box17503_15_gram1424_run0_eq

private def box17503_15_gram1424_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1424_run0 0 0 8 10 (-78309170554478) false).map Grid.toRows)
private def box17503_15_gram1424_left : Option (Grid 11) := box17503_15_gram1424_leftRows.map Grid.ofRows
private theorem box17503_15_gram1424_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1424_run0 0 0 8 10 (-78309170554478) false = box17503_15_gram1424_left := by decide +kernel

private def box17503_15_gram1424_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1424_run0 0 0 8 10 (-78309170554478) true).map Grid.toRows)
private def box17503_15_gram1424_right : Option (Grid 11) := box17503_15_gram1424_rightRows.map Grid.ofRows
private theorem box17503_15_gram1424_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1424_run0 0 0 8 10 (-78309170554478) true = box17503_15_gram1424_right := by decide +kernel

private theorem box17503_15_gram1425_run : box17503_15_gram1424_left.bind (run row17503Orientation.signs 0 0x0) = box17503_15_gram1424_left :=
  run_from_zero row17503Orientation.signs 0 box17503_15_gram1424_left

private def box17503_15_gram1425_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1424_left 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1425_left : Option (Grid 11) := box17503_15_gram1425_leftRows.map Grid.ofRows
private theorem box17503_15_gram1425_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1424_left 0 0 1 8 (81750876334516) false = box17503_15_gram1425_left := by decide +kernel

private def box17503_15_gram1425_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1424_left 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1425_right : Option (Grid 11) := box17503_15_gram1425_rightRows.map Grid.ofRows
private theorem box17503_15_gram1425_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1424_left 0 0 1 8 (81750876334516) true = box17503_15_gram1425_right := by decide +kernel

private def box17503_15_gram1426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1425_left.bind (run row17503Orientation.signs 8 0x91a440818431a98043109081408184314310a28591844081843182a04310a2854081904184a082a0a28591a460524381408184a082a050a8a08140818031))).map Grid.toRows)
private def box17503_15_gram1426_run0 : Option (Grid 11) := box17503_15_gram1426_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1426_run0_eq : (box17503_15_gram1425_left.bind (run row17503Orientation.signs 8 0x91a440818431a98043109081408184314310a28591844081843182a04310a2854081904184a082a0a28591a460524381408184a082a050a8a08140818031)) = box17503_15_gram1426_run0 := by decide +kernel

private def box17503_15_gram1426_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1426_run0.bind (run row17503Orientation.signs 8 0x91a440818431a98043109081408184314310a28591844081843182a04310a2854081904184a082a0a28591a46052))).map Grid.toRows)
private def box17503_15_gram1426_run8 : Option (Grid 11) := box17503_15_gram1426_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1426_run8_eq : (box17503_15_gram1426_run0.bind (run row17503Orientation.signs 8 0x91a440818431a98043109081408184314310a28591844081843182a04310a2854081904184a082a0a28591a46052)) = box17503_15_gram1426_run8 := by decide +kernel

private def box17503_15_gram1426_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1426_run8.bind (run row17503Orientation.signs 8 0x91a440818431a98043109081408184314310a28591844081843182a04310))).map Grid.toRows)
private def box17503_15_gram1426_run16 : Option (Grid 11) := box17503_15_gram1426_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1426_run16_eq : (box17503_15_gram1426_run8.bind (run row17503Orientation.signs 8 0x91a440818431a98043109081408184314310a28591844081843182a04310)) = box17503_15_gram1426_run16 := by decide +kernel

private def box17503_15_gram1426_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1426_run16.bind (run row17503Orientation.signs 7 0x91a440818431a980431090814081))).map Grid.toRows)
private def box17503_15_gram1426_run24 : Option (Grid 11) := box17503_15_gram1426_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1426_run24_eq : (box17503_15_gram1426_run16.bind (run row17503Orientation.signs 7 0x91a440818431a980431090814081)) = box17503_15_gram1426_run24 := by decide +kernel

private theorem box17503_15_gram1426_run : box17503_15_gram1425_left.bind (run row17503Orientation.signs 31 0x91a440818431a98043109081408184314310a28591844081843182a04310a2854081904184a082a0a28591a460524381408184a082a050a8a08140818031) = box17503_15_gram1426_run24 :=
  run_from_eq row17503Orientation.signs 8 23 0x91a440818431a98043109081408184314310a28591844081843182a04310a2854081904184a082a0a28591a460524381408184a082a050a8a08140818031 box17503_15_gram1426_run0_eq (run_from_eq row17503Orientation.signs 8 15 0x91a440818431a98043109081408184314310a28591844081843182a04310a2854081904184a082a0a28591a46052 box17503_15_gram1426_run8_eq (run_from_eq row17503Orientation.signs 8 7 0x91a440818431a98043109081408184314310a28591844081843182a04310 box17503_15_gram1426_run16_eq (box17503_15_gram1426_run24_eq)))

private def box17503_15_gram1426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1426_run24 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram1426_left : Option (Grid 11) := box17503_15_gram1426_leftRows.map Grid.ofRows
private theorem box17503_15_gram1426_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1426_run24 0 0 1 10 (188816934543098) false = box17503_15_gram1426_left := by decide +kernel

private def box17503_15_gram1426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1426_run24 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram1426_right : Option (Grid 11) := box17503_15_gram1426_rightRows.map Grid.ofRows
private theorem box17503_15_gram1426_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1426_run24 0 0 1 10 (188816934543098) true = box17503_15_gram1426_right := by decide +kernel

private def box17503_15_gram1427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1426_left.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09580a940a920a2859184908490626052603292a184a082a032a021a0a31050a8a081))).map Grid.toRows)
private def box17503_15_gram1427_run0 : Option (Grid 11) := box17503_15_gram1427_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1427_run0_eq : (box17503_15_gram1426_left.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09580a940a920a2859184908490626052603292a184a082a032a021a0a31050a8a081)) = box17503_15_gram1427_run0 := by decide +kernel

private def box17503_15_gram1427_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1427_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09580a940a920a28591849084906260526032))).map Grid.toRows)
private def box17503_15_gram1427_run8 : Option (Grid 11) := box17503_15_gram1427_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1427_run8_eq : (box17503_15_gram1427_run0.bind (run row17503Orientation.signs 8 0xa092905292a1908121a09580a940a920a28591849084906260526032)) = box17503_15_gram1427_run8 := by decide +kernel

private def box17503_15_gram1427_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1427_run8.bind (run row17503Orientation.signs 6 0xa092905292a1908121a09580))).map Grid.toRows)
private def box17503_15_gram1427_run16 : Option (Grid 11) := box17503_15_gram1427_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1427_run16_eq : (box17503_15_gram1427_run8.bind (run row17503Orientation.signs 6 0xa092905292a1908121a09580)) = box17503_15_gram1427_run16 := by decide +kernel

private theorem box17503_15_gram1427_run : box17503_15_gram1426_left.bind (run row17503Orientation.signs 22 0xa092905292a1908121a09580a940a920a2859184908490626052603292a184a082a032a021a0a31050a8a081) = box17503_15_gram1427_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0xa092905292a1908121a09580a940a920a2859184908490626052603292a184a082a032a021a0a31050a8a081 box17503_15_gram1427_run0_eq (run_from_eq row17503Orientation.signs 8 6 0xa092905292a1908121a09580a940a920a28591849084906260526032 box17503_15_gram1427_run8_eq (box17503_15_gram1427_run16_eq))

def box17503_15_gram1427 : Tree 11 := .close 22 0xa092905292a1908121a09580a940a920a2859184908490626052603292a184a082a032a021a0a31050a8a081
private theorem box17503_15_gram1427_checked : box17503_15_gram1427.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1426_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1427_run (by decide +kernel)

private def box17503_15_gram1428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1426_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a94393814081843184a082a042a032a06480a310431086a791a4a94387a193814081a341a04184314310))).map Grid.toRows)
private def box17503_15_gram1428_run0 : Option (Grid 11) := box17503_15_gram1428_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1428_run0_eq : (box17503_15_gram1426_right.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a94393814081843184a082a042a032a06480a310431086a791a4a94387a193814081a341a04184314310)) = box17503_15_gram1428_run0 := by decide +kernel

private def box17503_15_gram1428_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1428_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a94393814081843184a082a042a032a06480a310431086a791a4))).map Grid.toRows)
private def box17503_15_gram1428_run8 : Option (Grid 11) := box17503_15_gram1428_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1428_run8_eq : (box17503_15_gram1428_run0.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a94393814081843184a082a042a032a06480a310431086a791a4)) = box17503_15_gram1428_run8 := by decide +kernel

private def box17503_15_gram1428_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1428_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a94393814081843184a0))).map Grid.toRows)
private def box17503_15_gram1428_run16 : Option (Grid 11) := box17503_15_gram1428_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1428_run16_eq : (box17503_15_gram1428_run8.bind (run row17503Orientation.signs 8 0xa2404296a28592a3a94393814081843184a0)) = box17503_15_gram1428_run16 := by decide +kernel

private def box17503_15_gram1428_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1428_run16.bind (run row17503Orientation.signs 1 0xa240))).map Grid.toRows)
private def box17503_15_gram1428_run24 : Option (Grid 11) := box17503_15_gram1428_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1428_run24_eq : (box17503_15_gram1428_run16.bind (run row17503Orientation.signs 1 0xa240)) = box17503_15_gram1428_run24 := by decide +kernel

private theorem box17503_15_gram1428_run : box17503_15_gram1426_right.bind (run row17503Orientation.signs 25 0xa2404296a28592a3a94393814081843184a082a042a032a06480a310431086a791a4a94387a193814081a341a04184314310) = box17503_15_gram1428_run24 :=
  run_from_eq row17503Orientation.signs 8 17 0xa2404296a28592a3a94393814081843184a082a042a032a06480a310431086a791a4a94387a193814081a341a04184314310 box17503_15_gram1428_run0_eq (run_from_eq row17503Orientation.signs 8 9 0xa2404296a28592a3a94393814081843184a082a042a032a06480a310431086a791a4 box17503_15_gram1428_run8_eq (run_from_eq row17503Orientation.signs 8 1 0xa2404296a28592a3a94393814081843184a0 box17503_15_gram1428_run16_eq (box17503_15_gram1428_run24_eq)))

def box17503_15_gram1428 : Tree 11 := .close 25 0xa2404296a28592a3a94393814081843184a082a042a032a06480a310431086a791a4a94387a193814081a341a04184314310
private theorem box17503_15_gram1428_checked : box17503_15_gram1428.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1426_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1428_run (by decide +kernel)

def box17503_15_gram1426 : Tree 11 := .split 31 0x91a440818431a98043109081408184314310a28591844081843182a04310a2854081904184a082a0a28591a460524381408184a082a050a8a08140818031 1 10 (188816934543098) box17503_15_gram1427 box17503_15_gram1428
private theorem box17503_15_gram1426_checked : box17503_15_gram1426.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1425_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1426_run box17503_15_gram1426_left_eq box17503_15_gram1426_right_eq box17503_15_gram1427_checked box17503_15_gram1428_checked

private def box17503_15_gram1429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1425_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a487a18031))).map Grid.toRows)
private def box17503_15_gram1429_run0 : Option (Grid 11) := box17503_15_gram1429_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1429_run0_eq : (box17503_15_gram1425_right.bind (run row17503Orientation.signs 8 0x91a4a98191a4a98191a4a98191a487a18031)) = box17503_15_gram1429_run0 := by decide +kernel

private def box17503_15_gram1429_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1429_run0.bind (run row17503Orientation.signs 1 0x91a4))).map Grid.toRows)
private def box17503_15_gram1429_run8 : Option (Grid 11) := box17503_15_gram1429_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1429_run8_eq : (box17503_15_gram1429_run0.bind (run row17503Orientation.signs 1 0x91a4)) = box17503_15_gram1429_run8 := by decide +kernel

private theorem box17503_15_gram1429_run : box17503_15_gram1425_right.bind (run row17503Orientation.signs 9 0x91a4a98191a4a98191a4a98191a487a18031) = box17503_15_gram1429_run8 :=
  run_from_eq row17503Orientation.signs 8 1 0x91a4a98191a4a98191a4a98191a487a18031 box17503_15_gram1429_run0_eq (box17503_15_gram1429_run8_eq)

private def box17503_15_gram1429_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1429_run8 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram1429_left : Option (Grid 11) := box17503_15_gram1429_leftRows.map Grid.ofRows
private theorem box17503_15_gram1429_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1429_run8 0 0 1 10 (188816934543098) false = box17503_15_gram1429_left := by decide +kernel

private def box17503_15_gram1429_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1429_run8 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram1429_right : Option (Grid 11) := box17503_15_gram1429_rightRows.map Grid.ofRows
private theorem box17503_15_gram1429_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1429_run8 0 0 1 10 (188816934543098) true = box17503_15_gram1429_right := by decide +kernel

private def box17503_15_gram1430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1429_left.bind (run row17503Orientation.signs 4 0x9081904140a1a081))).map Grid.toRows)
private def box17503_15_gram1430_run0 : Option (Grid 11) := box17503_15_gram1430_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1430_run0_eq : (box17503_15_gram1429_left.bind (run row17503Orientation.signs 4 0x9081904140a1a081)) = box17503_15_gram1430_run0 := by decide +kernel

private theorem box17503_15_gram1430_run : box17503_15_gram1429_left.bind (run row17503Orientation.signs 4 0x9081904140a1a081) = box17503_15_gram1430_run0 :=
  box17503_15_gram1430_run0_eq

private def box17503_15_gram1430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1430_run0 0 0 8 10 (-90587810997658) false).map Grid.toRows)
private def box17503_15_gram1430_left : Option (Grid 11) := box17503_15_gram1430_leftRows.map Grid.ofRows
private theorem box17503_15_gram1430_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1430_run0 0 0 8 10 (-90587810997658) false = box17503_15_gram1430_left := by decide +kernel

private def box17503_15_gram1430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1430_run0 0 0 8 10 (-90587810997658) true).map Grid.toRows)
private def box17503_15_gram1430_right : Option (Grid 11) := box17503_15_gram1430_rightRows.map Grid.ofRows
private theorem box17503_15_gram1430_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1430_run0 0 0 8 10 (-90587810997658) true = box17503_15_gram1430_right := by decide +kernel

private def box17503_15_gram1431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1430_left.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4608482a0a9806480a28560529081408182a0a25091a850a886a791a487a184a1))).map Grid.toRows)
private def box17503_15_gram1431_run0 : Option (Grid 11) := box17503_15_gram1431_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1431_run0_eq : (box17503_15_gram1430_left.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4608482a0a9806480a28560529081408182a0a25091a850a886a791a487a184a1)) = box17503_15_gram1431_run0 := by decide +kernel

private def box17503_15_gram1431_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1431_run0.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4608482a0a9806480a285605290814081))).map Grid.toRows)
private def box17503_15_gram1431_run8 : Option (Grid 11) := box17503_15_gram1431_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1431_run8_eq : (box17503_15_gram1431_run0.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4608482a0a9806480a285605290814081)) = box17503_15_gram1431_run8 := by decide +kernel

private def box17503_15_gram1431_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1431_run8.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4))).map Grid.toRows)
private def box17503_15_gram1431_run16 : Option (Grid 11) := box17503_15_gram1431_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1431_run16_eq : (box17503_15_gram1431_run8.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4)) = box17503_15_gram1431_run16 := by decide +kernel

private def box17503_15_gram1431_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1431_run16.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180))).map Grid.toRows)
private def box17503_15_gram1431_run24 : Option (Grid 11) := box17503_15_gram1431_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1431_run24_eq : (box17503_15_gram1431_run16.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180)) = box17503_15_gram1431_run24 := by decide +kernel

private def box17503_15_gram1431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1431_run24.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240))).map Grid.toRows)
private def box17503_15_gram1431_run32 : Option (Grid 11) := box17503_15_gram1431_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1431_run32_eq : (box17503_15_gram1431_run24.bind (run row17503Orientation.signs 8 0x809490a240a2a0424081a94184909180a240)) = box17503_15_gram1431_run32 := by decide +kernel

private def box17503_15_gram1431_run40Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1431_run32.bind (run row17503Orientation.signs 1 0x8094))).map Grid.toRows)
private def box17503_15_gram1431_run40 : Option (Grid 11) := box17503_15_gram1431_run40Rows.map Grid.ofRows
private theorem box17503_15_gram1431_run40_eq : (box17503_15_gram1431_run32.bind (run row17503Orientation.signs 1 0x8094)) = box17503_15_gram1431_run40 := by decide +kernel

private theorem box17503_15_gram1431_run : box17503_15_gram1430_left.bind (run row17503Orientation.signs 41 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4608482a0a9806480a28560529081408182a0a25091a850a886a791a487a184a1) = box17503_15_gram1431_run40 :=
  run_from_eq row17503Orientation.signs 8 33 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4608482a0a9806480a28560529081408182a0a25091a850a886a791a487a184a1 box17503_15_gram1431_run0_eq (run_from_eq row17503Orientation.signs 8 25 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4608482a0a9806480a285605290814081 box17503_15_gram1431_run8_eq (run_from_eq row17503Orientation.signs 8 17 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4 box17503_15_gram1431_run16_eq (run_from_eq row17503Orientation.signs 8 9 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180 box17503_15_gram1431_run24_eq (run_from_eq row17503Orientation.signs 8 1 0x809490a240a2a0424081a94184909180a240 box17503_15_gram1431_run32_eq (box17503_15_gram1431_run40_eq)))))

def box17503_15_gram1431 : Tree 11 := .close 41 0x809490a240a2a0424081a94184909180a240429691a4906292a142a021a0a9809180a285906292a1908182a021a0a28591a4608482a0a9806480a28560529081408182a0a25091a850a886a791a487a184a1
private theorem box17503_15_gram1431_checked : box17503_15_gram1431.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1430_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1431_run (by decide +kernel)

private def box17503_15_gram1432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1430_right.bind (run row17503Orientation.signs 8 0x312032a882a521a4a321a24042966480642084a042a0a2859285408184a082a09580a28560529081408184a082a0a25050a886a791a4a081a980))).map Grid.toRows)
private def box17503_15_gram1432_run0 : Option (Grid 11) := box17503_15_gram1432_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1432_run0_eq : (box17503_15_gram1430_right.bind (run row17503Orientation.signs 8 0x312032a882a521a4a321a24042966480642084a042a0a2859285408184a082a09580a28560529081408184a082a0a25050a886a791a4a081a980)) = box17503_15_gram1432_run0 := by decide +kernel

private def box17503_15_gram1432_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1432_run0.bind (run row17503Orientation.signs 8 0x312032a882a521a4a321a24042966480642084a042a0a2859285408184a082a09580a285605290814081))).map Grid.toRows)
private def box17503_15_gram1432_run8 : Option (Grid 11) := box17503_15_gram1432_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1432_run8_eq : (box17503_15_gram1432_run0.bind (run row17503Orientation.signs 8 0x312032a882a521a4a321a24042966480642084a042a0a2859285408184a082a09580a285605290814081)) = box17503_15_gram1432_run8 := by decide +kernel

private def box17503_15_gram1432_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1432_run8.bind (run row17503Orientation.signs 8 0x312032a882a521a4a321a24042966480642084a042a0a2859285))).map Grid.toRows)
private def box17503_15_gram1432_run16 : Option (Grid 11) := box17503_15_gram1432_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1432_run16_eq : (box17503_15_gram1432_run8.bind (run row17503Orientation.signs 8 0x312032a882a521a4a321a24042966480642084a042a0a2859285)) = box17503_15_gram1432_run16 := by decide +kernel

private def box17503_15_gram1432_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1432_run16.bind (run row17503Orientation.signs 5 0x312032a882a521a4a321))).map Grid.toRows)
private def box17503_15_gram1432_run24 : Option (Grid 11) := box17503_15_gram1432_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1432_run24_eq : (box17503_15_gram1432_run16.bind (run row17503Orientation.signs 5 0x312032a882a521a4a321)) = box17503_15_gram1432_run24 := by decide +kernel

private theorem box17503_15_gram1432_run : box17503_15_gram1430_right.bind (run row17503Orientation.signs 29 0x312032a882a521a4a321a24042966480642084a042a0a2859285408184a082a09580a28560529081408184a082a0a25050a886a791a4a081a980) = box17503_15_gram1432_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0x312032a882a521a4a321a24042966480642084a042a0a2859285408184a082a09580a28560529081408184a082a0a25050a886a791a4a081a980 box17503_15_gram1432_run0_eq (run_from_eq row17503Orientation.signs 8 13 0x312032a882a521a4a321a24042966480642084a042a0a2859285408184a082a09580a285605290814081 box17503_15_gram1432_run8_eq (run_from_eq row17503Orientation.signs 8 5 0x312032a882a521a4a321a24042966480642084a042a0a2859285 box17503_15_gram1432_run16_eq (box17503_15_gram1432_run24_eq)))

def box17503_15_gram1432 : Tree 11 := .close 29 0x312032a882a521a4a321a24042966480642084a042a0a2859285408184a082a09580a28560529081408184a082a0a25050a886a791a4a081a980
private theorem box17503_15_gram1432_checked : box17503_15_gram1432.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1430_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1432_run (by decide +kernel)

def box17503_15_gram1430 : Tree 11 := .split 4 0x9081904140a1a081 8 10 (-90587810997658) box17503_15_gram1431 box17503_15_gram1432
private theorem box17503_15_gram1430_checked : box17503_15_gram1430.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1429_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1430_run box17503_15_gram1430_left_eq box17503_15_gram1430_right_eq box17503_15_gram1431_checked box17503_15_gram1432_checked

private def box17503_15_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1429_right.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052a9819781908184a082a050a886a791a490a4718387a140a1a981a271a041a031))).map Grid.toRows)
private def box17503_15_gram1433_run0 : Option (Grid 11) := box17503_15_gram1433_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1433_run0_eq : (box17503_15_gram1429_right.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052a9819781908184a082a050a886a791a490a4718387a140a1a981a271a041a031)) = box17503_15_gram1433_run0 := by decide +kernel

private def box17503_15_gram1433_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1433_run0.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052a9819781908184a082a050a886a791a4))).map Grid.toRows)
private def box17503_15_gram1433_run8 : Option (Grid 11) := box17503_15_gram1433_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1433_run8_eq : (box17503_15_gram1433_run0.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052a9819781908184a082a050a886a791a4)) = box17503_15_gram1433_run8 := by decide +kernel

private def box17503_15_gram1433_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1433_run8.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052))).map Grid.toRows)
private def box17503_15_gram1433_run16 : Option (Grid 11) := box17503_15_gram1433_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1433_run16_eq : (box17503_15_gram1433_run8.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052)) = box17503_15_gram1433_run16 := by decide +kernel

private def box17503_15_gram1433_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1433_run16.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490a940a2404296a2856094906290819271))).map Grid.toRows)
private def box17503_15_gram1433_run24 : Option (Grid 11) := box17503_15_gram1433_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1433_run24_eq : (box17503_15_gram1433_run16.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490a940a2404296a2856094906290819271)) = box17503_15_gram1433_run24 := by decide +kernel

private def box17503_15_gram1433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1433_run24.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490))).map Grid.toRows)
private def box17503_15_gram1433_run32 : Option (Grid 11) := box17503_15_gram1433_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1433_run32_eq : (box17503_15_gram1433_run24.bind (run row17503Orientation.signs 8 0xa14040989062a042408192a042a08490)) = box17503_15_gram1433_run32 := by decide +kernel

private theorem box17503_15_gram1433_run : box17503_15_gram1429_right.bind (run row17503Orientation.signs 40 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052a9819781908184a082a050a886a791a490a4718387a140a1a981a271a041a031) = box17503_15_gram1433_run32 :=
  run_from_eq row17503Orientation.signs 8 32 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052a9819781908184a082a050a886a791a490a4718387a140a1a981a271a041a031 box17503_15_gram1433_run0_eq (run_from_eq row17503Orientation.signs 8 24 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052a9819781908184a082a050a886a791a4 box17503_15_gram1433_run8_eq (run_from_eq row17503Orientation.signs 8 16 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052 box17503_15_gram1433_run16_eq (run_from_eq row17503Orientation.signs 8 8 0xa14040989062a042408192a042a08490a940a2404296a2856094906290819271 box17503_15_gram1433_run24_eq (box17503_15_gram1433_run32_eq))))

def box17503_15_gram1433 : Tree 11 := .close 40 0xa14040989062a042408192a042a08490a940a2404296a285609490629081927182a021a0a9806480a28591a460846052a9819781908184a082a050a886a791a490a4718387a140a1a981a271a041a031
private theorem box17503_15_gram1433_checked : box17503_15_gram1433.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1429_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1433_run (by decide +kernel)

def box17503_15_gram1429 : Tree 11 := .split 9 0x91a4a98191a4a98191a4a98191a487a18031 1 10 (188816934543098) box17503_15_gram1430 box17503_15_gram1433
private theorem box17503_15_gram1429_checked : box17503_15_gram1429.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1425_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1429_run box17503_15_gram1429_left_eq box17503_15_gram1429_right_eq box17503_15_gram1430_checked box17503_15_gram1433_checked

def box17503_15_gram1425 : Tree 11 := .split 0 0x0 1 8 (81750876334516) box17503_15_gram1426 box17503_15_gram1429
private theorem box17503_15_gram1425_checked : box17503_15_gram1425.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1424_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1425_run box17503_15_gram1425_left_eq box17503_15_gram1425_right_eq box17503_15_gram1426_checked box17503_15_gram1429_checked

private def box17503_15_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1424_right.bind (run row17503Orientation.signs 4 0x431084a140a1a081))).map Grid.toRows)
private def box17503_15_gram1434_run0 : Option (Grid 11) := box17503_15_gram1434_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1434_run0_eq : (box17503_15_gram1424_right.bind (run row17503Orientation.signs 4 0x431084a140a1a081)) = box17503_15_gram1434_run0 := by decide +kernel

private theorem box17503_15_gram1434_run : box17503_15_gram1424_right.bind (run row17503Orientation.signs 4 0x431084a140a1a081) = box17503_15_gram1434_run0 :=
  box17503_15_gram1434_run0_eq

private def box17503_15_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1434_run0 0 0 1 8 (81750876334516) false).map Grid.toRows)
private def box17503_15_gram1434_left : Option (Grid 11) := box17503_15_gram1434_leftRows.map Grid.ofRows
private theorem box17503_15_gram1434_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1434_run0 0 0 1 8 (81750876334516) false = box17503_15_gram1434_left := by decide +kernel

private def box17503_15_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1434_run0 0 0 1 8 (81750876334516) true).map Grid.toRows)
private def box17503_15_gram1434_right : Option (Grid 11) := box17503_15_gram1434_rightRows.map Grid.ofRows
private theorem box17503_15_gram1434_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1434_run0 0 0 1 8 (81750876334516) true = box17503_15_gram1434_right := by decide +kernel

private def box17503_15_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1434_left.bind (run row17503Orientation.signs 8 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a28593849184908443814081843184a082a0a250a310431050a890a4a081408184318031))).map Grid.toRows)
private def box17503_15_gram1435_run0 : Option (Grid 11) := box17503_15_gram1435_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1435_run0_eq : (box17503_15_gram1434_left.bind (run row17503Orientation.signs 8 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a28593849184908443814081843184a082a0a250a310431050a890a4a081408184318031)) = box17503_15_gram1435_run0 := by decide +kernel

private def box17503_15_gram1435_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1435_run0.bind (run row17503Orientation.signs 8 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a28593849184908443814081843184a082a0a250))).map Grid.toRows)
private def box17503_15_gram1435_run8 : Option (Grid 11) := box17503_15_gram1435_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1435_run8_eq : (box17503_15_gram1435_run0.bind (run row17503Orientation.signs 8 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a28593849184908443814081843184a082a0a250)) = box17503_15_gram1435_run8 := by decide +kernel

private def box17503_15_gram1435_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1435_run8.bind (run row17503Orientation.signs 8 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a2859384))).map Grid.toRows)
private def box17503_15_gram1435_run16 : Option (Grid 11) := box17503_15_gram1435_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1435_run16_eq : (box17503_15_gram1435_run8.bind (run row17503Orientation.signs 8 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a2859384)) = box17503_15_gram1435_run16 := by decide +kernel

private def box17503_15_gram1435_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1435_run16.bind (run row17503Orientation.signs 8 0xa940a920a28592a3a9439062605260329081))).map Grid.toRows)
private def box17503_15_gram1435_run24 : Option (Grid 11) := box17503_15_gram1435_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1435_run24_eq : (box17503_15_gram1435_run16.bind (run row17503Orientation.signs 8 0xa940a920a28592a3a9439062605260329081)) = box17503_15_gram1435_run24 := by decide +kernel

private def box17503_15_gram1435_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1435_run24.bind (run row17503Orientation.signs 1 0xa940))).map Grid.toRows)
private def box17503_15_gram1435_run32 : Option (Grid 11) := box17503_15_gram1435_run32Rows.map Grid.ofRows
private theorem box17503_15_gram1435_run32_eq : (box17503_15_gram1435_run24.bind (run row17503Orientation.signs 1 0xa940)) = box17503_15_gram1435_run32 := by decide +kernel

private theorem box17503_15_gram1435_run : box17503_15_gram1434_left.bind (run row17503Orientation.signs 33 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a28593849184908443814081843184a082a0a250a310431050a890a4a081408184318031) = box17503_15_gram1435_run32 :=
  run_from_eq row17503Orientation.signs 8 25 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a28593849184908443814081843184a082a0a250a310431050a890a4a081408184318031 box17503_15_gram1435_run0_eq (run_from_eq row17503Orientation.signs 8 17 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a28593849184908443814081843184a082a0a250 box17503_15_gram1435_run8_eq (run_from_eq row17503Orientation.signs 8 9 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a2859384 box17503_15_gram1435_run16_eq (run_from_eq row17503Orientation.signs 8 1 0xa940a920a28592a3a9439062605260329081 box17503_15_gram1435_run24_eq (box17503_15_gram1435_run32_eq))))

def box17503_15_gram1435 : Tree 11 := .close 33 0xa940a920a28592a3a94390626052603290819231403182a032a021a0a980a28593849184908443814081843184a082a0a250a310431050a890a4a081408184318031
private theorem box17503_15_gram1435_checked : box17503_15_gram1435.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1434_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1435_run (by decide +kernel)

private def box17503_15_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1434_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a0818031))).map Grid.toRows)
private def box17503_15_gram1436_run0 : Option (Grid 11) := box17503_15_gram1436_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1436_run0_eq : (box17503_15_gram1434_right.bind (run row17503Orientation.signs 8 0xa28582a0a28582a0a28582a0a28582a0a0818031)) = box17503_15_gram1436_run0 := by decide +kernel

private def box17503_15_gram1436_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1436_run0.bind (run row17503Orientation.signs 2 0xa28582a0))).map Grid.toRows)
private def box17503_15_gram1436_run8 : Option (Grid 11) := box17503_15_gram1436_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1436_run8_eq : (box17503_15_gram1436_run0.bind (run row17503Orientation.signs 2 0xa28582a0)) = box17503_15_gram1436_run8 := by decide +kernel

private theorem box17503_15_gram1436_run : box17503_15_gram1434_right.bind (run row17503Orientation.signs 10 0xa28582a0a28582a0a28582a0a28582a0a0818031) = box17503_15_gram1436_run8 :=
  run_from_eq row17503Orientation.signs 8 2 0xa28582a0a28582a0a28582a0a28582a0a0818031 box17503_15_gram1436_run0_eq (box17503_15_gram1436_run8_eq)

private def box17503_15_gram1436_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1436_run8 0 0 1 10 (188816934543098) false).map Grid.toRows)
private def box17503_15_gram1436_left : Option (Grid 11) := box17503_15_gram1436_leftRows.map Grid.ofRows
private theorem box17503_15_gram1436_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1436_run8 0 0 1 10 (188816934543098) false = box17503_15_gram1436_left := by decide +kernel

private def box17503_15_gram1436_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1436_run8 0 0 1 10 (188816934543098) true).map Grid.toRows)
private def box17503_15_gram1436_right : Option (Grid 11) := box17503_15_gram1436_rightRows.map Grid.ofRows
private theorem box17503_15_gram1436_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1436_run8 0 0 1 10 (188816934543098) true = box17503_15_gram1436_right := by decide +kernel

private def box17503_15_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1436_left.bind (run row17503Orientation.signs 8 0xa91091a490a4905292a0a940a9209052958092a3a94393819081a980a285918490844381904184a082a032a0a310431050a891a440a1a081))).map Grid.toRows)
private def box17503_15_gram1437_run0 : Option (Grid 11) := box17503_15_gram1437_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1437_run0_eq : (box17503_15_gram1436_left.bind (run row17503Orientation.signs 8 0xa91091a490a4905292a0a940a9209052958092a3a94393819081a980a285918490844381904184a082a032a0a310431050a891a440a1a081)) = box17503_15_gram1437_run0 := by decide +kernel

private def box17503_15_gram1437_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1437_run0.bind (run row17503Orientation.signs 8 0xa91091a490a4905292a0a940a9209052958092a3a94393819081a980a285918490844381904184a0))).map Grid.toRows)
private def box17503_15_gram1437_run8 : Option (Grid 11) := box17503_15_gram1437_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1437_run8_eq : (box17503_15_gram1437_run0.bind (run row17503Orientation.signs 8 0xa91091a490a4905292a0a940a9209052958092a3a94393819081a980a285918490844381904184a0)) = box17503_15_gram1437_run8 := by decide +kernel

private def box17503_15_gram1437_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1437_run8.bind (run row17503Orientation.signs 8 0xa91091a490a4905292a0a940a9209052958092a3a9439381))).map Grid.toRows)
private def box17503_15_gram1437_run16 : Option (Grid 11) := box17503_15_gram1437_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1437_run16_eq : (box17503_15_gram1437_run8.bind (run row17503Orientation.signs 8 0xa91091a490a4905292a0a940a9209052958092a3a9439381)) = box17503_15_gram1437_run16 := by decide +kernel

private def box17503_15_gram1437_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1437_run16.bind (run row17503Orientation.signs 4 0xa91091a490a49052))).map Grid.toRows)
private def box17503_15_gram1437_run24 : Option (Grid 11) := box17503_15_gram1437_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1437_run24_eq : (box17503_15_gram1437_run16.bind (run row17503Orientation.signs 4 0xa91091a490a49052)) = box17503_15_gram1437_run24 := by decide +kernel

private theorem box17503_15_gram1437_run : box17503_15_gram1436_left.bind (run row17503Orientation.signs 28 0xa91091a490a4905292a0a940a9209052958092a3a94393819081a980a285918490844381904184a082a032a0a310431050a891a440a1a081) = box17503_15_gram1437_run24 :=
  run_from_eq row17503Orientation.signs 8 20 0xa91091a490a4905292a0a940a9209052958092a3a94393819081a980a285918490844381904184a082a032a0a310431050a891a440a1a081 box17503_15_gram1437_run0_eq (run_from_eq row17503Orientation.signs 8 12 0xa91091a490a4905292a0a940a9209052958092a3a94393819081a980a285918490844381904184a0 box17503_15_gram1437_run8_eq (run_from_eq row17503Orientation.signs 8 4 0xa91091a490a4905292a0a940a9209052958092a3a9439381 box17503_15_gram1437_run16_eq (box17503_15_gram1437_run24_eq)))

def box17503_15_gram1437 : Tree 11 := .close 28 0xa91091a490a4905292a0a940a9209052958092a3a94393819081a980a285918490844381904184a082a032a0a310431050a891a440a1a081
private theorem box17503_15_gram1437_checked : box17503_15_gram1437.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1436_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1437_run (by decide +kernel)

private def box17503_15_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1436_right.bind (run row17503Orientation.signs 8 0x91a4a980904191a4a98071a360524381904184a082a032a0a31050a891a487a140a1a041))).map Grid.toRows)
private def box17503_15_gram1438_run0 : Option (Grid 11) := box17503_15_gram1438_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1438_run0_eq : (box17503_15_gram1436_right.bind (run row17503Orientation.signs 8 0x91a4a980904191a4a98071a360524381904184a082a032a0a31050a891a487a140a1a041)) = box17503_15_gram1438_run0 := by decide +kernel

private def box17503_15_gram1438_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1438_run0.bind (run row17503Orientation.signs 8 0x91a4a980904191a4a98071a360524381904184a0))).map Grid.toRows)
private def box17503_15_gram1438_run8 : Option (Grid 11) := box17503_15_gram1438_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1438_run8_eq : (box17503_15_gram1438_run0.bind (run row17503Orientation.signs 8 0x91a4a980904191a4a98071a360524381904184a0)) = box17503_15_gram1438_run8 := by decide +kernel

private def box17503_15_gram1438_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1438_run8.bind (run row17503Orientation.signs 2 0x91a4a980))).map Grid.toRows)
private def box17503_15_gram1438_run16 : Option (Grid 11) := box17503_15_gram1438_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1438_run16_eq : (box17503_15_gram1438_run8.bind (run row17503Orientation.signs 2 0x91a4a980)) = box17503_15_gram1438_run16 := by decide +kernel

private theorem box17503_15_gram1438_run : box17503_15_gram1436_right.bind (run row17503Orientation.signs 18 0x91a4a980904191a4a98071a360524381904184a082a032a0a31050a891a487a140a1a041) = box17503_15_gram1438_run16 :=
  run_from_eq row17503Orientation.signs 8 10 0x91a4a980904191a4a98071a360524381904184a082a032a0a31050a891a487a140a1a041 box17503_15_gram1438_run0_eq (run_from_eq row17503Orientation.signs 8 2 0x91a4a980904191a4a98071a360524381904184a0 box17503_15_gram1438_run8_eq (box17503_15_gram1438_run16_eq))

private def box17503_15_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1438_run16 0 0 8 10 (-66030530111298) false).map Grid.toRows)
private def box17503_15_gram1438_left : Option (Grid 11) := box17503_15_gram1438_leftRows.map Grid.ofRows
private theorem box17503_15_gram1438_left_eq : splitChild? row17503Orientation.signs box17503_15_gram1438_run16 0 0 8 10 (-66030530111298) false = box17503_15_gram1438_left := by decide +kernel

private def box17503_15_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row17503Orientation.signs box17503_15_gram1438_run16 0 0 8 10 (-66030530111298) true).map Grid.toRows)
private def box17503_15_gram1438_right : Option (Grid 11) := box17503_15_gram1438_rightRows.map Grid.ofRows
private theorem box17503_15_gram1438_right_eq : splitChild? row17503Orientation.signs box17503_15_gram1438_run16 0 0 8 10 (-66030530111298) true = box17503_15_gram1438_right := by decide +kernel

private def box17503_15_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1438_left.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a382a390629381a9806480324042966084605290819271904142a021a0648072a850a886a7a285918487a1978184a0))).map Grid.toRows)
private def box17503_15_gram1439_run0 : Option (Grid 11) := box17503_15_gram1439_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1439_run0_eq : (box17503_15_gram1438_left.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a382a390629381a9806480324042966084605290819271904142a021a0648072a850a886a7a285918487a1978184a0)) = box17503_15_gram1439_run0 := by decide +kernel

private def box17503_15_gram1439_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1439_run0.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a382a390629381a9806480324042966084605290819271904142a021a06480))).map Grid.toRows)
private def box17503_15_gram1439_run8 : Option (Grid 11) := box17503_15_gram1439_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1439_run8_eq : (box17503_15_gram1439_run0.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a382a390629381a9806480324042966084605290819271904142a021a06480)) = box17503_15_gram1439_run8 := by decide +kernel

private def box17503_15_gram1439_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1439_run8.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a382a390629381a980648032404296))).map Grid.toRows)
private def box17503_15_gram1439_run16 : Option (Grid 11) := box17503_15_gram1439_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1439_run16_eq : (box17503_15_gram1439_run8.bind (run row17503Orientation.signs 8 0xa042408184904296a28592a382a390629381a980648032404296)) = box17503_15_gram1439_run16 := by decide +kernel

private def box17503_15_gram1439_run24Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1439_run16.bind (run row17503Orientation.signs 5 0xa042408184904296a285))).map Grid.toRows)
private def box17503_15_gram1439_run24 : Option (Grid 11) := box17503_15_gram1439_run24Rows.map Grid.ofRows
private theorem box17503_15_gram1439_run24_eq : (box17503_15_gram1439_run16.bind (run row17503Orientation.signs 5 0xa042408184904296a285)) = box17503_15_gram1439_run24 := by decide +kernel

private theorem box17503_15_gram1439_run : box17503_15_gram1438_left.bind (run row17503Orientation.signs 29 0xa042408184904296a28592a382a390629381a9806480324042966084605290819271904142a021a0648072a850a886a7a285918487a1978184a0) = box17503_15_gram1439_run24 :=
  run_from_eq row17503Orientation.signs 8 21 0xa042408184904296a28592a382a390629381a9806480324042966084605290819271904142a021a0648072a850a886a7a285918487a1978184a0 box17503_15_gram1439_run0_eq (run_from_eq row17503Orientation.signs 8 13 0xa042408184904296a28592a382a390629381a9806480324042966084605290819271904142a021a06480 box17503_15_gram1439_run8_eq (run_from_eq row17503Orientation.signs 8 5 0xa042408184904296a28592a382a390629381a980648032404296 box17503_15_gram1439_run16_eq (box17503_15_gram1439_run24_eq)))

def box17503_15_gram1439 : Tree 11 := .close 29 0xa042408184904296a28592a382a390629381a9806480324042966084605290819271904142a021a0648072a850a886a7a285918487a1978184a0
private theorem box17503_15_gram1439_checked : box17503_15_gram1439.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1438_left = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1439_run (by decide +kernel)

private def box17503_15_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1438_right.bind (run row17503Orientation.signs 8 0x432032a993a8429692a3a943a9819381648086a7a285918487a36052438184a082a0a310431050a840a1a081))).map Grid.toRows)
private def box17503_15_gram1440_run0 : Option (Grid 11) := box17503_15_gram1440_run0Rows.map Grid.ofRows
private theorem box17503_15_gram1440_run0_eq : (box17503_15_gram1438_right.bind (run row17503Orientation.signs 8 0x432032a993a8429692a3a943a9819381648086a7a285918487a36052438184a082a0a310431050a840a1a081)) = box17503_15_gram1440_run0 := by decide +kernel

private def box17503_15_gram1440_run8Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1440_run0.bind (run row17503Orientation.signs 8 0x432032a993a8429692a3a943a9819381648086a7a285918487a36052))).map Grid.toRows)
private def box17503_15_gram1440_run8 : Option (Grid 11) := box17503_15_gram1440_run8Rows.map Grid.ofRows
private theorem box17503_15_gram1440_run8_eq : (box17503_15_gram1440_run0.bind (run row17503Orientation.signs 8 0x432032a993a8429692a3a943a9819381648086a7a285918487a36052)) = box17503_15_gram1440_run8 := by decide +kernel

private def box17503_15_gram1440_run16Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box17503_15_gram1440_run8.bind (run row17503Orientation.signs 6 0x432032a993a8429692a3a943))).map Grid.toRows)
private def box17503_15_gram1440_run16 : Option (Grid 11) := box17503_15_gram1440_run16Rows.map Grid.ofRows
private theorem box17503_15_gram1440_run16_eq : (box17503_15_gram1440_run8.bind (run row17503Orientation.signs 6 0x432032a993a8429692a3a943)) = box17503_15_gram1440_run16 := by decide +kernel

private theorem box17503_15_gram1440_run : box17503_15_gram1438_right.bind (run row17503Orientation.signs 22 0x432032a993a8429692a3a943a9819381648086a7a285918487a36052438184a082a0a310431050a840a1a081) = box17503_15_gram1440_run16 :=
  run_from_eq row17503Orientation.signs 8 14 0x432032a993a8429692a3a943a9819381648086a7a285918487a36052438184a082a0a310431050a840a1a081 box17503_15_gram1440_run0_eq (run_from_eq row17503Orientation.signs 8 6 0x432032a993a8429692a3a943a9819381648086a7a285918487a36052 box17503_15_gram1440_run8_eq (box17503_15_gram1440_run16_eq))

def box17503_15_gram1440 : Tree 11 := .close 22 0x432032a993a8429692a3a943a9819381648086a7a285918487a36052438184a082a0a310431050a840a1a081
private theorem box17503_15_gram1440_checked : box17503_15_gram1440.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1438_right = true :=
  Tree.checkToFrom_close_eq box17503_15_gram1440_run (by decide +kernel)

def box17503_15_gram1438 : Tree 11 := .split 18 0x91a4a980904191a4a98071a360524381904184a082a032a0a31050a891a487a140a1a041 8 10 (-66030530111298) box17503_15_gram1439 box17503_15_gram1440
private theorem box17503_15_gram1438_checked : box17503_15_gram1438.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1436_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1438_run box17503_15_gram1438_left_eq box17503_15_gram1438_right_eq box17503_15_gram1439_checked box17503_15_gram1440_checked

def box17503_15_gram1436 : Tree 11 := .split 10 0xa28582a0a28582a0a28582a0a28582a0a0818031 1 10 (188816934543098) box17503_15_gram1437 box17503_15_gram1438
private theorem box17503_15_gram1436_checked : box17503_15_gram1436.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1434_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1436_run box17503_15_gram1436_left_eq box17503_15_gram1436_right_eq box17503_15_gram1437_checked box17503_15_gram1438_checked

def box17503_15_gram1434 : Tree 11 := .split 4 0x431084a140a1a081 1 8 (81750876334516) box17503_15_gram1435 box17503_15_gram1436
private theorem box17503_15_gram1434_checked : box17503_15_gram1434.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1424_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1434_run box17503_15_gram1434_left_eq box17503_15_gram1434_right_eq box17503_15_gram1435_checked box17503_15_gram1436_checked

def box17503_15_gram1424 : Tree 11 := .split 2 0xa041a031 8 10 (-78309170554478) box17503_15_gram1425 box17503_15_gram1434
private theorem box17503_15_gram1424_checked : box17503_15_gram1424.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1406_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1424_run box17503_15_gram1424_left_eq box17503_15_gram1424_right_eq box17503_15_gram1425_checked box17503_15_gram1434_checked

def box17503_15_gram1406 : Tree 11 := .split 1 0x8031 1 10 (176538294099918) box17503_15_gram1407 box17503_15_gram1424
private theorem box17503_15_gram1406_checked : box17503_15_gram1406.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1402_right = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1406_run box17503_15_gram1406_left_eq box17503_15_gram1406_right_eq box17503_15_gram1407_checked box17503_15_gram1424_checked

def box17503_15_gram1402 : Tree 11 := .split 0 0x0 1 8 (57881936604164) box17503_15_gram1403 box17503_15_gram1406
theorem box17503_15_gram1402_checked : box17503_15_gram1402.checkToFrom row17503Orientation.signs (fun _ => false) box17503_15_gram1401_left = true :=
  Tree.checkToFrom_split_eq box17503_15_gram1402_run box17503_15_gram1402_left_eq box17503_15_gram1402_right_eq box17503_15_gram1403_checked box17503_15_gram1406_checked

end LinePackings.DirectSubgraphs.Order11StressFaces
