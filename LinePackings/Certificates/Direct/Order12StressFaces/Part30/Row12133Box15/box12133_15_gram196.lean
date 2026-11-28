module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part30.Row12133Box15.Bounds

/-! # Gram checks for row 12133 on coherence interval 15

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box12133_15_gram196_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram180_right.bind (run row12133Orientation.signs 12 0x43b1b38443b1b38443b190414031b198b384918443814081))).map Grid.toRows)
private def box12133_15_gram196_run0 : Option (Grid 12) := box12133_15_gram196_run0Rows.map Grid.ofRows
private theorem box12133_15_gram196_run0_eq : (box12133_15_gram180_right.bind (run row12133Orientation.signs 12 0x43b1b38443b1b38443b190414031b198b384918443814081)) = box12133_15_gram196_run0 := by decide +kernel

private theorem box12133_15_gram196_run : box12133_15_gram180_right.bind (run row12133Orientation.signs 12 0x43b1b38443b1b38443b190414031b198b384918443814081) = box12133_15_gram196_run0 :=
  box12133_15_gram196_run0_eq

private def box12133_15_gram196_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram196_run0 0 0 4 8 (87531001520567) false).map Grid.toRows)
private def box12133_15_gram196_left : Option (Grid 12) := box12133_15_gram196_leftRows.map Grid.ofRows
private theorem box12133_15_gram196_left_eq : splitChild? row12133Orientation.signs box12133_15_gram196_run0 0 0 4 8 (87531001520567) false = box12133_15_gram196_left := by decide +kernel

private def box12133_15_gram196_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram196_run0 0 0 4 8 (87531001520567) true).map Grid.toRows)
private def box12133_15_gram196_right : Option (Grid 12) := box12133_15_gram196_rightRows.map Grid.ofRows
private theorem box12133_15_gram196_right_eq : splitChild? row12133Orientation.signs box12133_15_gram196_run0 0 0 4 8 (87531001520567) true = box12133_15_gram196_right := by decide +kernel

private def box12133_15_gram197_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram196_left.bind (run row12133Orientation.signs 32 0xb09880b4908490b340b3b043b0626032b23140312130321021b363b2b2312130321021b3324021304210b198b3849384908442b34083814343b180314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b198b3844083814343b180314031b198b384814343b1b498b198b38491848143))).map Grid.toRows)
private def box12133_15_gram197_run0 : Option (Grid 12) := box12133_15_gram197_run0Rows.map Grid.ofRows
private theorem box12133_15_gram197_run0_eq : (box12133_15_gram196_left.bind (run row12133Orientation.signs 32 0xb09880b4908490b340b3b043b0626032b23140312130321021b363b2b2312130321021b3324021304210b198b3849384908442b34083814343b180314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b198b3844083814343b180314031b198b384814343b1b498b198b38491848143)) = box12133_15_gram197_run0 := by decide +kernel

private def box12133_15_gram197_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram197_run0.bind (run row12133Orientation.signs 32 0xb09880b4908490b340b3b043b0626032b23140312130321021b363b2b2312130321021b3324021304210b198b3849384908442b34083814343b180314031324021304210b198b38440838143))).map Grid.toRows)
private def box12133_15_gram197_run32 : Option (Grid 12) := box12133_15_gram197_run32Rows.map Grid.ofRows
private theorem box12133_15_gram197_run32_eq : (box12133_15_gram197_run0.bind (run row12133Orientation.signs 32 0xb09880b4908490b340b3b043b0626032b23140312130321021b363b2b2312130321021b3324021304210b198b3849384908442b34083814343b180314031324021304210b198b38440838143)) = box12133_15_gram197_run32 := by decide +kernel

private def box12133_15_gram197_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram197_run32.bind (run row12133Orientation.signs 6 0xb09880b4908490b340b3b043))).map Grid.toRows)
private def box12133_15_gram197_run64 : Option (Grid 12) := box12133_15_gram197_run64Rows.map Grid.ofRows
private theorem box12133_15_gram197_run64_eq : (box12133_15_gram197_run32.bind (run row12133Orientation.signs 6 0xb09880b4908490b340b3b043)) = box12133_15_gram197_run64 := by decide +kernel

private theorem box12133_15_gram197_run : box12133_15_gram196_left.bind (run row12133Orientation.signs 70 0xb09880b4908490b340b3b043b0626032b23140312130321021b363b2b2312130321021b3324021304210b198b3849384908442b34083814343b180314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b198b3844083814343b180314031b198b384814343b1b498b198b38491848143) = box12133_15_gram197_run64 :=
  run_from_eq row12133Orientation.signs 32 38 0xb09880b4908490b340b3b043b0626032b23140312130321021b363b2b2312130321021b3324021304210b198b3849384908442b34083814343b180314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b198b3844083814343b180314031b198b384814343b1b498b198b38491848143 box12133_15_gram197_run0_eq (run_from_eq row12133Orientation.signs 32 6 0xb09880b4908490b340b3b043b0626032b23140312130321021b363b2b2312130321021b3324021304210b198b3849384908442b34083814343b180314031324021304210b198b38440838143 box12133_15_gram197_run32_eq (box12133_15_gram197_run64_eq))

def box12133_15_gram197 : Tree 12 := .close 70 0xb09880b4908490b340b3b043b0626032b23140312130321021b363b2b2312130321021b3324021304210b198b3849384908442b34083814343b180314031324021304210b198b3844083814343b142a180314031324021304210b198b3844083814343b18031403132404210b198b3844083814343b180314031b198b384814343b1b498b198b38491848143
private theorem box12133_15_gram197_checked : box12133_15_gram197.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram196_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram197_run (by decide +kernel)

private def box12133_15_gram198_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram196_right.bind (run row12133Orientation.signs 7 0x4031b38443b1b384b498b1989184))).map Grid.toRows)
private def box12133_15_gram198_run0 : Option (Grid 12) := box12133_15_gram198_run0Rows.map Grid.ofRows
private theorem box12133_15_gram198_run0_eq : (box12133_15_gram196_right.bind (run row12133Orientation.signs 7 0x4031b38443b1b384b498b1989184)) = box12133_15_gram198_run0 := by decide +kernel

private theorem box12133_15_gram198_run : box12133_15_gram196_right.bind (run row12133Orientation.signs 7 0x4031b38443b1b384b498b1989184) = box12133_15_gram198_run0 :=
  box12133_15_gram198_run0_eq

private def box12133_15_gram198_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram198_run0 0 0 1 10 (41115277309591) false).map Grid.toRows)
private def box12133_15_gram198_left : Option (Grid 12) := box12133_15_gram198_leftRows.map Grid.ofRows
private theorem box12133_15_gram198_left_eq : splitChild? row12133Orientation.signs box12133_15_gram198_run0 0 0 1 10 (41115277309591) false = box12133_15_gram198_left := by decide +kernel

private def box12133_15_gram198_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram198_run0 0 0 1 10 (41115277309591) true).map Grid.toRows)
private def box12133_15_gram198_right : Option (Grid 12) := box12133_15_gram198_rightRows.map Grid.ofRows
private theorem box12133_15_gram198_right_eq : splitChild? row12133Orientation.signs box12133_15_gram198_run0 0 0 1 10 (41115277309591) true = box12133_15_gram198_right := by decide +kernel

private def box12133_15_gram199_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram198_left.bind (run row12133Orientation.signs 1 0x42a1))).map Grid.toRows)
private def box12133_15_gram199_run0 : Option (Grid 12) := box12133_15_gram199_run0Rows.map Grid.ofRows
private theorem box12133_15_gram199_run0_eq : (box12133_15_gram198_left.bind (run row12133Orientation.signs 1 0x42a1)) = box12133_15_gram199_run0 := by decide +kernel

private theorem box12133_15_gram199_run : box12133_15_gram198_left.bind (run row12133Orientation.signs 1 0x42a1) = box12133_15_gram199_run0 :=
  box12133_15_gram199_run0_eq

private def box12133_15_gram199_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram199_run0 0 0 1 8 (198702296769904) false).map Grid.toRows)
private def box12133_15_gram199_left : Option (Grid 12) := box12133_15_gram199_leftRows.map Grid.ofRows
private theorem box12133_15_gram199_left_eq : splitChild? row12133Orientation.signs box12133_15_gram199_run0 0 0 1 8 (198702296769904) false = box12133_15_gram199_left := by decide +kernel

private def box12133_15_gram199_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram199_run0 0 0 1 8 (198702296769904) true).map Grid.toRows)
private def box12133_15_gram199_right : Option (Grid 12) := box12133_15_gram199_rightRows.map Grid.ofRows
private theorem box12133_15_gram199_right_eq : splitChild? row12133Orientation.signs box12133_15_gram199_run0 0 0 1 8 (198702296769904) true = box12133_15_gram199_right := by decide +kernel

private def box12133_15_gram200_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram199_left.bind (run row12133Orientation.signs 32 0x40b8b0626032b2312130321021b3324021402130421042b332402130421042b332402130421042b33240213042b343b142a1b23132402130421040313240213042103295b384938443b142a14031958092802130539850983295b3849384908443b1b0314031958092805398b1985098b384938491849084438140818031))).map Grid.toRows)
private def box12133_15_gram200_run0 : Option (Grid 12) := box12133_15_gram200_run0Rows.map Grid.ofRows
private theorem box12133_15_gram200_run0_eq : (box12133_15_gram199_left.bind (run row12133Orientation.signs 32 0x40b8b0626032b2312130321021b3324021402130421042b332402130421042b332402130421042b33240213042b343b142a1b23132402130421040313240213042103295b384938443b142a14031958092802130539850983295b3849384908443b1b0314031958092805398b1985098b384938491849084438140818031)) = box12133_15_gram200_run0 := by decide +kernel

private def box12133_15_gram200_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram200_run0.bind (run row12133Orientation.signs 31 0x40b8b0626032b2312130321021b3324021402130421042b332402130421042b332402130421042b33240213042b343b142a1b23132402130421040313240))).map Grid.toRows)
private def box12133_15_gram200_run32 : Option (Grid 12) := box12133_15_gram200_run32Rows.map Grid.ofRows
private theorem box12133_15_gram200_run32_eq : (box12133_15_gram200_run0.bind (run row12133Orientation.signs 31 0x40b8b0626032b2312130321021b3324021402130421042b332402130421042b332402130421042b33240213042b343b142a1b23132402130421040313240)) = box12133_15_gram200_run32 := by decide +kernel

private theorem box12133_15_gram200_run : box12133_15_gram199_left.bind (run row12133Orientation.signs 63 0x40b8b0626032b2312130321021b3324021402130421042b332402130421042b332402130421042b33240213042b343b142a1b23132402130421040313240213042103295b384938443b142a14031958092802130539850983295b3849384908443b1b0314031958092805398b1985098b384938491849084438140818031) = box12133_15_gram200_run32 :=
  run_from_eq row12133Orientation.signs 32 31 0x40b8b0626032b2312130321021b3324021402130421042b332402130421042b332402130421042b33240213042b343b142a1b23132402130421040313240213042103295b384938443b142a14031958092802130539850983295b3849384908443b1b0314031958092805398b1985098b384938491849084438140818031 box12133_15_gram200_run0_eq (box12133_15_gram200_run32_eq)

def box12133_15_gram200 : Tree 12 := .close 63 0x40b8b0626032b2312130321021b3324021402130421042b332402130421042b332402130421042b33240213042b343b142a1b23132402130421040313240213042103295b384938443b142a14031958092802130539850983295b3849384908443b1b0314031958092805398b1985098b384938491849084438140818031
private theorem box12133_15_gram200_checked : box12133_15_gram200.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram199_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram200_run (by decide +kernel)

private def box12133_15_gram201_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram199_right.bind (run row12133Orientation.signs 32 0xb08440b3b0626032b2312130321063b421b36432324021304210321064a7b38442b321b33240743021304210321042b321b370a1a051a041403132402130421042b370b35183b04343b140313240213042105398519863b4b384938443b19580538021503240421064a8b19851985098918490844083a8418031))).map Grid.toRows)
private def box12133_15_gram201_run0 : Option (Grid 12) := box12133_15_gram201_run0Rows.map Grid.ofRows
private theorem box12133_15_gram201_run0_eq : (box12133_15_gram199_right.bind (run row12133Orientation.signs 32 0xb08440b3b0626032b2312130321063b421b36432324021304210321064a7b38442b321b33240743021304210321042b321b370a1a051a041403132402130421042b370b35183b04343b140313240213042105398519863b4b384938443b19580538021503240421064a8b19851985098918490844083a8418031)) = box12133_15_gram201_run0 := by decide +kernel

private def box12133_15_gram201_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram201_run0.bind (run row12133Orientation.signs 29 0xb08440b3b0626032b2312130321063b421b36432324021304210321064a7b38442b321b33240743021304210321042b321b370a1a051a0414031))).map Grid.toRows)
private def box12133_15_gram201_run32 : Option (Grid 12) := box12133_15_gram201_run32Rows.map Grid.ofRows
private theorem box12133_15_gram201_run32_eq : (box12133_15_gram201_run0.bind (run row12133Orientation.signs 29 0xb08440b3b0626032b2312130321063b421b36432324021304210321064a7b38442b321b33240743021304210321042b321b370a1a051a0414031)) = box12133_15_gram201_run32 := by decide +kernel

private theorem box12133_15_gram201_run : box12133_15_gram199_right.bind (run row12133Orientation.signs 61 0xb08440b3b0626032b2312130321063b421b36432324021304210321064a7b38442b321b33240743021304210321042b321b370a1a051a041403132402130421042b370b35183b04343b140313240213042105398519863b4b384938443b19580538021503240421064a8b19851985098918490844083a8418031) = box12133_15_gram201_run32 :=
  run_from_eq row12133Orientation.signs 32 29 0xb08440b3b0626032b2312130321063b421b36432324021304210321064a7b38442b321b33240743021304210321042b321b370a1a051a041403132402130421042b370b35183b04343b140313240213042105398519863b4b384938443b19580538021503240421064a8b19851985098918490844083a8418031 box12133_15_gram201_run0_eq (box12133_15_gram201_run32_eq)

def box12133_15_gram201 : Tree 12 := .close 61 0xb08440b3b0626032b2312130321063b421b36432324021304210321064a7b38442b321b33240743021304210321042b321b370a1a051a041403132402130421042b370b35183b04343b140313240213042105398519863b4b384938443b19580538021503240421064a8b19851985098918490844083a8418031
private theorem box12133_15_gram201_checked : box12133_15_gram201.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram199_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram201_run (by decide +kernel)

def box12133_15_gram199 : Tree 12 := .split 1 0x42a1 1 8 (198702296769904) box12133_15_gram200 box12133_15_gram201
private theorem box12133_15_gram199_checked : box12133_15_gram199.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram198_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram199_run box12133_15_gram199_left_eq box12133_15_gram199_right_eq box12133_15_gram200_checked box12133_15_gram201_checked

private theorem box12133_15_gram202_run : box12133_15_gram198_right.bind (run row12133Orientation.signs 0 0x0) = box12133_15_gram198_right :=
  run_from_zero row12133Orientation.signs 0 box12133_15_gram198_right

private def box12133_15_gram202_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram198_right 0 0 1 8 (198702296769904) false).map Grid.toRows)
private def box12133_15_gram202_left : Option (Grid 12) := box12133_15_gram202_leftRows.map Grid.ofRows
private theorem box12133_15_gram202_left_eq : splitChild? row12133Orientation.signs box12133_15_gram198_right 0 0 1 8 (198702296769904) false = box12133_15_gram202_left := by decide +kernel

private def box12133_15_gram202_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram198_right 0 0 1 8 (198702296769904) true).map Grid.toRows)
private def box12133_15_gram202_right : Option (Grid 12) := box12133_15_gram202_rightRows.map Grid.ofRows
private theorem box12133_15_gram202_right_eq : splitChild? row12133Orientation.signs box12133_15_gram198_right 0 0 1 8 (198702296769904) true = box12133_15_gram202_right := by decide +kernel

private def box12133_15_gram203_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram202_left.bind (run row12133Orientation.signs 32 0x96ba54b8b5a1a951324051a4421054b8b5a1ba51213051a454b85198b5a1ba5195809280324051a49084421054b8b59853985198403195809384908443b1ba414031b580b1985098ba84b38491849084b04343814081a8418031))).map Grid.toRows)
private def box12133_15_gram203_run0 : Option (Grid 12) := box12133_15_gram203_run0Rows.map Grid.ofRows
private theorem box12133_15_gram203_run0_eq : (box12133_15_gram202_left.bind (run row12133Orientation.signs 32 0x96ba54b8b5a1a951324051a4421054b8b5a1ba51213051a454b85198b5a1ba5195809280324051a49084421054b8b59853985198403195809384908443b1ba414031b580b1985098ba84b38491849084b04343814081a8418031)) = box12133_15_gram203_run0 := by decide +kernel

private def box12133_15_gram203_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram203_run0.bind (run row12133Orientation.signs 13 0x96ba54b8b5a1a951324051a4421054b8b5a1ba51213051a454b8))).map Grid.toRows)
private def box12133_15_gram203_run32 : Option (Grid 12) := box12133_15_gram203_run32Rows.map Grid.ofRows
private theorem box12133_15_gram203_run32_eq : (box12133_15_gram203_run0.bind (run row12133Orientation.signs 13 0x96ba54b8b5a1a951324051a4421054b8b5a1ba51213051a454b8)) = box12133_15_gram203_run32 := by decide +kernel

private theorem box12133_15_gram203_run : box12133_15_gram202_left.bind (run row12133Orientation.signs 45 0x96ba54b8b5a1a951324051a4421054b8b5a1ba51213051a454b85198b5a1ba5195809280324051a49084421054b8b59853985198403195809384908443b1ba414031b580b1985098ba84b38491849084b04343814081a8418031) = box12133_15_gram203_run32 :=
  run_from_eq row12133Orientation.signs 32 13 0x96ba54b8b5a1a951324051a4421054b8b5a1ba51213051a454b85198b5a1ba5195809280324051a49084421054b8b59853985198403195809384908443b1ba414031b580b1985098ba84b38491849084b04343814081a8418031 box12133_15_gram203_run0_eq (box12133_15_gram203_run32_eq)

private def box12133_15_gram203_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram203_run32 0 0 4 8 (96116395207313) false).map Grid.toRows)
private def box12133_15_gram203_left : Option (Grid 12) := box12133_15_gram203_leftRows.map Grid.ofRows
private theorem box12133_15_gram203_left_eq : splitChild? row12133Orientation.signs box12133_15_gram203_run32 0 0 4 8 (96116395207313) false = box12133_15_gram203_left := by decide +kernel

private def box12133_15_gram203_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row12133Orientation.signs box12133_15_gram203_run32 0 0 4 8 (96116395207313) true).map Grid.toRows)
private def box12133_15_gram203_right : Option (Grid 12) := box12133_15_gram203_rightRows.map Grid.ofRows
private theorem box12133_15_gram203_right_eq : splitChild? row12133Orientation.signs box12133_15_gram203_run32 0 0 4 8 (96116395207313) true = box12133_15_gram203_right := by decide +kernel

private def box12133_15_gram204_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram203_left.bind (run row12133Orientation.signs 32 0xb062b2313240213060a996b8a6b7b7a6329586b4a0b4b3849384b18442b3b043b05243b1b7a1b5a1a9514251ba41a941a041b23192803240421064ba86b964b954b8b498b19851985098ba8551a4b38491849084408342a1a8412130))).map Grid.toRows)
private def box12133_15_gram204_run0 : Option (Grid 12) := box12133_15_gram204_run0Rows.map Grid.ofRows
private theorem box12133_15_gram204_run0_eq : (box12133_15_gram203_left.bind (run row12133Orientation.signs 32 0xb062b2313240213060a996b8a6b7b7a6329586b4a0b4b3849384b18442b3b043b05243b1b7a1b5a1a9514251ba41a941a041b23192803240421064ba86b964b954b8b498b19851985098ba8551a4b38491849084408342a1a8412130)) = box12133_15_gram204_run0 := by decide +kernel

private def box12133_15_gram204_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram204_run0.bind (run row12133Orientation.signs 14 0xb062b2313240213060a996b8a6b7b7a6329586b4a0b4b3849384b184))).map Grid.toRows)
private def box12133_15_gram204_run32 : Option (Grid 12) := box12133_15_gram204_run32Rows.map Grid.ofRows
private theorem box12133_15_gram204_run32_eq : (box12133_15_gram204_run0.bind (run row12133Orientation.signs 14 0xb062b2313240213060a996b8a6b7b7a6329586b4a0b4b3849384b184)) = box12133_15_gram204_run32 := by decide +kernel

private theorem box12133_15_gram204_run : box12133_15_gram203_left.bind (run row12133Orientation.signs 46 0xb062b2313240213060a996b8a6b7b7a6329586b4a0b4b3849384b18442b3b043b05243b1b7a1b5a1a9514251ba41a941a041b23192803240421064ba86b964b954b8b498b19851985098ba8551a4b38491849084408342a1a8412130) = box12133_15_gram204_run32 :=
  run_from_eq row12133Orientation.signs 32 14 0xb062b2313240213060a996b8a6b7b7a6329586b4a0b4b3849384b18442b3b043b05243b1b7a1b5a1a9514251ba41a941a041b23192803240421064ba86b964b954b8b498b19851985098ba8551a4b38491849084408342a1a8412130 box12133_15_gram204_run0_eq (box12133_15_gram204_run32_eq)

def box12133_15_gram204 : Tree 12 := .close 46 0xb062b2313240213060a996b8a6b7b7a6329586b4a0b4b3849384b18442b3b043b05243b1b7a1b5a1a9514251ba41a941a041b23192803240421064ba86b964b954b8b498b19851985098ba8551a4b38491849084408342a1a8412130
private theorem box12133_15_gram204_checked : box12133_15_gram204.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram203_left = true :=
  Tree.checkToFrom_close_eq box12133_15_gram204_run (by decide +kernel)

private def box12133_15_gram205_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram203_right.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b23140312130321060a9a6b721b772b6b7a69085a0b4b384b05243b1b7a1b5a1ba51a951a051ba41a941b23132502130b4985398b19851985098a6b7b7a6329551a4b384938491849084b7a1))).map Grid.toRows)
private def box12133_15_gram205_run0 : Option (Grid 12) := box12133_15_gram205_run0Rows.map Grid.ofRows
private theorem box12133_15_gram205_run0_eq : (box12133_15_gram203_right.bind (run row12133Orientation.signs 32 0x40b880b4b08440b3b062b23140312130321060a9a6b721b772b6b7a69085a0b4b384b05243b1b7a1b5a1ba51a951a051ba41a941b23132502130b4985398b19851985098a6b7b7a6329551a4b384938491849084b7a1)) = box12133_15_gram205_run0 := by decide +kernel

private def box12133_15_gram205_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram205_run0.bind (run row12133Orientation.signs 11 0x40b880b4b08440b3b062b23140312130321060a9a6b7))).map Grid.toRows)
private def box12133_15_gram205_run32 : Option (Grid 12) := box12133_15_gram205_run32Rows.map Grid.ofRows
private theorem box12133_15_gram205_run32_eq : (box12133_15_gram205_run0.bind (run row12133Orientation.signs 11 0x40b880b4b08440b3b062b23140312130321060a9a6b7)) = box12133_15_gram205_run32 := by decide +kernel

private theorem box12133_15_gram205_run : box12133_15_gram203_right.bind (run row12133Orientation.signs 43 0x40b880b4b08440b3b062b23140312130321060a9a6b721b772b6b7a69085a0b4b384b05243b1b7a1b5a1ba51a951a051ba41a941b23132502130b4985398b19851985098a6b7b7a6329551a4b384938491849084b7a1) = box12133_15_gram205_run32 :=
  run_from_eq row12133Orientation.signs 32 11 0x40b880b4b08440b3b062b23140312130321060a9a6b721b772b6b7a69085a0b4b384b05243b1b7a1b5a1ba51a951a051ba41a941b23132502130b4985398b19851985098a6b7b7a6329551a4b384938491849084b7a1 box12133_15_gram205_run0_eq (box12133_15_gram205_run32_eq)

def box12133_15_gram205 : Tree 12 := .close 43 0x40b880b4b08440b3b062b23140312130321060a9a6b721b772b6b7a69085a0b4b384b05243b1b7a1b5a1ba51a951a051ba41a941b23132502130b4985398b19851985098a6b7b7a6329551a4b384938491849084b7a1
private theorem box12133_15_gram205_checked : box12133_15_gram205.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram203_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram205_run (by decide +kernel)

def box12133_15_gram203 : Tree 12 := .split 45 0x96ba54b8b5a1a951324051a4421054b8b5a1ba51213051a454b85198b5a1ba5195809280324051a49084421054b8b59853985198403195809384908443b1ba414031b580b1985098ba84b38491849084b04343814081a8418031 4 8 (96116395207313) box12133_15_gram204 box12133_15_gram205
private theorem box12133_15_gram203_checked : box12133_15_gram203.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram202_left = true :=
  Tree.checkToFrom_split_eq box12133_15_gram203_run box12133_15_gram203_left_eq box12133_15_gram203_right_eq box12133_15_gram204_checked box12133_15_gram205_checked

private def box12133_15_gram206_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram202_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321063b4b38421b3b043643243b121304210321042b321b332402130421064ba63b4b1a442b3ba51ba4132402130421051a4b3844031425021503240421054b8b598519843b1b5809580215064a8b19851985098ba849184b08490844083a8418031))).map Grid.toRows)
private def box12133_15_gram206_run0 : Option (Grid 12) := box12133_15_gram206_run0Rows.map Grid.ofRows
private theorem box12133_15_gram206_run0_eq : (box12133_15_gram202_right.bind (run row12133Orientation.signs 32 0xb0626032b2312130321063b4b38421b3b043643243b121304210321042b321b332402130421064ba63b4b1a442b3ba51ba4132402130421051a4b3844031425021503240421054b8b598519843b1b5809580215064a8b19851985098ba849184b08490844083a8418031)) = box12133_15_gram206_run0 := by decide +kernel

private def box12133_15_gram206_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box12133_15_gram206_run0.bind (run row12133Orientation.signs 21 0xb0626032b2312130321063b4b38421b3b043643243b121304210321042b321b332402130421064ba63b4))).map Grid.toRows)
private def box12133_15_gram206_run32 : Option (Grid 12) := box12133_15_gram206_run32Rows.map Grid.ofRows
private theorem box12133_15_gram206_run32_eq : (box12133_15_gram206_run0.bind (run row12133Orientation.signs 21 0xb0626032b2312130321063b4b38421b3b043643243b121304210321042b321b332402130421064ba63b4)) = box12133_15_gram206_run32 := by decide +kernel

private theorem box12133_15_gram206_run : box12133_15_gram202_right.bind (run row12133Orientation.signs 53 0xb0626032b2312130321063b4b38421b3b043643243b121304210321042b321b332402130421064ba63b4b1a442b3ba51ba4132402130421051a4b3844031425021503240421054b8b598519843b1b5809580215064a8b19851985098ba849184b08490844083a8418031) = box12133_15_gram206_run32 :=
  run_from_eq row12133Orientation.signs 32 21 0xb0626032b2312130321063b4b38421b3b043643243b121304210321042b321b332402130421064ba63b4b1a442b3ba51ba4132402130421051a4b3844031425021503240421054b8b598519843b1b5809580215064a8b19851985098ba849184b08490844083a8418031 box12133_15_gram206_run0_eq (box12133_15_gram206_run32_eq)

def box12133_15_gram206 : Tree 12 := .close 53 0xb0626032b2312130321063b4b38421b3b043643243b121304210321042b321b332402130421064ba63b4b1a442b3ba51ba4132402130421051a4b3844031425021503240421054b8b598519843b1b5809580215064a8b19851985098ba849184b08490844083a8418031
private theorem box12133_15_gram206_checked : box12133_15_gram206.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram202_right = true :=
  Tree.checkToFrom_close_eq box12133_15_gram206_run (by decide +kernel)

def box12133_15_gram202 : Tree 12 := .split 0 0x0 1 8 (198702296769904) box12133_15_gram203 box12133_15_gram206
private theorem box12133_15_gram202_checked : box12133_15_gram202.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram198_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram202_run box12133_15_gram202_left_eq box12133_15_gram202_right_eq box12133_15_gram203_checked box12133_15_gram206_checked

def box12133_15_gram198 : Tree 12 := .split 7 0x4031b38443b1b384b498b1989184 1 10 (41115277309591) box12133_15_gram199 box12133_15_gram202
private theorem box12133_15_gram198_checked : box12133_15_gram198.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram196_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram198_run box12133_15_gram198_left_eq box12133_15_gram198_right_eq box12133_15_gram199_checked box12133_15_gram202_checked

def box12133_15_gram196 : Tree 12 := .split 12 0x43b1b38443b1b38443b190414031b198b384918443814081 4 8 (87531001520567) box12133_15_gram197 box12133_15_gram198
theorem box12133_15_gram196_checked : box12133_15_gram196.checkToFrom row12133Orientation.signs (fun _ => false) box12133_15_gram180_right = true :=
  Tree.checkToFrom_split_eq box12133_15_gram196_run box12133_15_gram196_left_eq box12133_15_gram196_right_eq box12133_15_gram197_checked box12133_15_gram198_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
