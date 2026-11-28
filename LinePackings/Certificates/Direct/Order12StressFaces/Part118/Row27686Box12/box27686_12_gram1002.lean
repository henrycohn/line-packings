module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box12.Bounds

/-! # Gram checks for row 27686 on coherence interval 12

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_12_gram1002_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram928_right.bind (run row27686Orientation.signs 3 0xa471a9319230))).map Grid.toRows)
private def box27686_12_gram1002_run0 : Option (Grid 12) := box27686_12_gram1002_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1002_run0_eq : (box27686_12_gram928_right.bind (run row27686Orientation.signs 3 0xa471a9319230)) = box27686_12_gram1002_run0 := by decide +kernel

private theorem box27686_12_gram1002_run : box27686_12_gram928_right.bind (run row27686Orientation.signs 3 0xa471a9319230) = box27686_12_gram1002_run0 :=
  box27686_12_gram1002_run0_eq

private def box27686_12_gram1002_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1002_run0 0 0 3 7 (38275011048465) false).map Grid.toRows)
private def box27686_12_gram1002_left : Option (Grid 12) := box27686_12_gram1002_leftRows.map Grid.ofRows
private theorem box27686_12_gram1002_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1002_run0 0 0 3 7 (38275011048465) false = box27686_12_gram1002_left := by decide +kernel

private def box27686_12_gram1002_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1002_run0 0 0 3 7 (38275011048465) true).map Grid.toRows)
private def box27686_12_gram1002_right : Option (Grid 12) := box27686_12_gram1002_rightRows.map Grid.ofRows
private theorem box27686_12_gram1002_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1002_run0 0 0 3 7 (38275011048465) true = box27686_12_gram1002_right := by decide +kernel

private def box27686_12_gram1003_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1002_left.bind (run row27686Orientation.signs 32 0x61a5a65376a2635232a02130a273527332a0a273a3715371a03132a0a9406320321075a371a3a273a173217332a021303210a072607287a1a3715371a03170314031213043a775a371a3a273a173a371))).map Grid.toRows)
private def box27686_12_gram1003_run0 : Option (Grid 12) := box27686_12_gram1003_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1003_run0_eq : (box27686_12_gram1002_left.bind (run row27686Orientation.signs 32 0x61a5a65376a2635232a02130a273527332a0a273a3715371a03132a0a9406320321075a371a3a273a173217332a021303210a072607287a1a3715371a03170314031213043a775a371a3a273a173a371)) = box27686_12_gram1003_run0 := by decide +kernel

private def box27686_12_gram1003_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1003_run0.bind (run row27686Orientation.signs 8 0x61a5a65376a2635232a02130a2735273))).map Grid.toRows)
private def box27686_12_gram1003_run32 : Option (Grid 12) := box27686_12_gram1003_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1003_run32_eq : (box27686_12_gram1003_run0.bind (run row27686Orientation.signs 8 0x61a5a65376a2635232a02130a2735273)) = box27686_12_gram1003_run32 := by decide +kernel

private theorem box27686_12_gram1003_run : box27686_12_gram1002_left.bind (run row27686Orientation.signs 40 0x61a5a65376a2635232a02130a273527332a0a273a3715371a03132a0a9406320321075a371a3a273a173217332a021303210a072607287a1a3715371a03170314031213043a775a371a3a273a173a371) = box27686_12_gram1003_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x61a5a65376a2635232a02130a273527332a0a273a3715371a03132a0a9406320321075a371a3a273a173217332a021303210a072607287a1a3715371a03170314031213043a775a371a3a273a173a371 box27686_12_gram1003_run0_eq (box27686_12_gram1003_run32_eq)

private def box27686_12_gram1003_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1003_run32 0 0 1 7 (-54393306039483) false).map Grid.toRows)
private def box27686_12_gram1003_left : Option (Grid 12) := box27686_12_gram1003_leftRows.map Grid.ofRows
private theorem box27686_12_gram1003_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1003_run32 0 0 1 7 (-54393306039483) false = box27686_12_gram1003_left := by decide +kernel

private def box27686_12_gram1003_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1003_run32 0 0 1 7 (-54393306039483) true).map Grid.toRows)
private def box27686_12_gram1003_right : Option (Grid 12) := box27686_12_gram1003_rightRows.map Grid.ofRows
private theorem box27686_12_gram1003_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1003_run32 0 0 1 7 (-54393306039483) true = box27686_12_gram1003_right := by decide +kernel

private def box27686_12_gram1004_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1003_left.bind (run row27686Orientation.signs 32 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0a9409840914086b942a7617597a321a390a382735273217396718471762132a0a9409840914081a761a5a67597a387a375a392a321a390a380a350a3a27321738073a6536352a4718471547153719741a341a0315031403132a0a940914084a743a787a375a381a390a3a2735273a173914376a2a072a471a371537143717031))).map Grid.toRows)
private def box27686_12_gram1004_run0 : Option (Grid 12) := box27686_12_gram1004_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1004_run0_eq : (box27686_12_gram1003_left.bind (run row27686Orientation.signs 32 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0a9409840914086b942a7617597a321a390a382735273217396718471762132a0a9409840914081a761a5a67597a387a375a392a321a390a380a350a3a27321738073a6536352a4718471547153719741a341a0315031403132a0a940914084a743a787a375a381a390a3a2735273a173914376a2a072a471a371537143717031)) = box27686_12_gram1004_run0 := by decide +kernel

private def box27686_12_gram1004_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1004_run0.bind (run row27686Orientation.signs 32 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0a9409840914086b942a7617597a321a390a382735273217396718471762132a0a9409840914081a761a5a67597a387a375a392a321a390a380a350a3a2732173))).map Grid.toRows)
private def box27686_12_gram1004_run32 : Option (Grid 12) := box27686_12_gram1004_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1004_run32_eq : (box27686_12_gram1004_run0.bind (run row27686Orientation.signs 32 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0a9409840914086b942a7617597a321a390a382735273217396718471762132a0a9409840914081a761a5a67597a387a375a392a321a390a380a350a3a2732173)) = box27686_12_gram1004_run32 := by decide +kernel

private def box27686_12_gram1004_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1004_run32.bind (run row27686Orientation.signs 16 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0))).map Grid.toRows)
private def box27686_12_gram1004_run64 : Option (Grid 12) := box27686_12_gram1004_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1004_run64_eq : (box27686_12_gram1004_run32.bind (run row27686Orientation.signs 16 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0)) = box27686_12_gram1004_run64 := by decide +kernel

private theorem box27686_12_gram1004_run : box27686_12_gram1003_left.bind (run row27686Orientation.signs 80 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0a9409840914086b942a7617597a321a390a382735273217396718471762132a0a9409840914081a761a5a67597a387a375a392a321a390a380a350a3a27321738073a6536352a4718471547153719741a341a0315031403132a0a940914084a743a787a375a381a390a3a2735273a173914376a2a072a471a371537143717031) = box27686_12_gram1004_run64 :=
  run_from_eq row27686Orientation.signs 32 48 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0a9409840914086b942a7617597a321a390a382735273217396718471762132a0a9409840914081a761a5a67597a387a375a392a321a390a380a350a3a27321738073a6536352a4718471547153719741a341a0315031403132a0a940914084a743a787a375a381a390a3a2735273a173914376a2a072a471a371537143717031 box27686_12_gram1004_run0_eq (run_from_eq row27686Orientation.signs 32 16 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0a9409840914086b942a7617597a321a390a382735273217396718471762132a0a9409840914081a761a5a67597a387a375a392a321a390a380a350a3a2732173 box27686_12_gram1004_run32_eq (box27686_12_gram1004_run64_eq))

def box27686_12_gram1004 : Tree 12 := .close 80 0x7641649096b898b6617590a364926052967164519741a34142318621762192a0a9409840914086b942a7617597a321a390a382735273217396718471762132a0a9409840914081a761a5a67597a387a375a392a321a390a380a350a3a27321738073a6536352a4718471547153719741a341a0315031403132a0a940914084a743a787a375a381a390a3a2735273a173914376a2a072a471a371537143717031
private theorem box27686_12_gram1004_checked : box27686_12_gram1004.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1003_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1004_run (by decide +kernel)

private def box27686_12_gram1005_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1003_right.bind (run row27686Orientation.signs 32 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273975395439562b16287a173a196715471a37153714371762192a032a0a94091402130321081a721a7b375b79497a387a375a352a371a390a3b783a2735273a1739143a07287a173a1a471a371537143717031))).map Grid.toRows)
private def box27686_12_gram1005_run0 : Option (Grid 12) := box27686_12_gram1005_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1005_run0_eq : (box27686_12_gram1003_right.bind (run row27686Orientation.signs 32 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273975395439562b16287a173a196715471a37153714371762192a032a0a94091402130321081a721a7b375b79497a387a375a352a371a390a3b783a2735273a1739143a07287a173a1a471a371537143717031)) = box27686_12_gram1005_run0 := by decide +kernel

private def box27686_12_gram1005_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1005_run0.bind (run row27686Orientation.signs 23 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273975395439562b16287a173a196715471a371))).map Grid.toRows)
private def box27686_12_gram1005_run32 : Option (Grid 12) := box27686_12_gram1005_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1005_run32_eq : (box27686_12_gram1005_run0.bind (run row27686Orientation.signs 23 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273975395439562b16287a173a196715471a371)) = box27686_12_gram1005_run32 := by decide +kernel

private theorem box27686_12_gram1005_run : box27686_12_gram1003_right.bind (run row27686Orientation.signs 55 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273975395439562b16287a173a196715471a37153714371762192a032a0a94091402130321081a721a7b375b79497a387a375a352a371a390a3b783a2735273a1739143a07287a173a1a471a371537143717031) = box27686_12_gram1005_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273975395439562b16287a173a196715471a37153714371762192a032a0a94091402130321081a721a7b375b79497a387a375a352a371a390a3b783a2735273a1739143a07287a173a1a471a371537143717031 box27686_12_gram1005_run0_eq (box27686_12_gram1005_run32_eq)

def box27686_12_gram1005 : Tree 12 := .close 55 0x21b6b176b1756175b765b265b79475a3b593b193b783b283b5738273975395439562b16287a173a196715471a37153714371762192a032a0a94091402130321081a721a7b375b79497a387a375a352a371a390a3b783a2735273a1739143a07287a173a1a471a371537143717031
private theorem box27686_12_gram1005_checked : box27686_12_gram1005.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1003_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1005_run (by decide +kernel)

def box27686_12_gram1003 : Tree 12 := .split 40 0x61a5a65376a2635232a02130a273527332a0a273a3715371a03132a0a9406320321075a371a3a273a173217332a021303210a072607287a1a3715371a03170314031213043a775a371a3a273a173a371 1 7 (-54393306039483) box27686_12_gram1004 box27686_12_gram1005
private theorem box27686_12_gram1003_checked : box27686_12_gram1003.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1002_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1003_run box27686_12_gram1003_left_eq box27686_12_gram1003_right_eq box27686_12_gram1004_checked box27686_12_gram1005_checked

private def box27686_12_gram1006_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1002_right.bind (run row27686Orientation.signs 16 0xa27332a0a27332a0a27332a0a27332a0a273a03171a5a17575a3a072a3717031))).map Grid.toRows)
private def box27686_12_gram1006_run0 : Option (Grid 12) := box27686_12_gram1006_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1006_run0_eq : (box27686_12_gram1002_right.bind (run row27686Orientation.signs 16 0xa27332a0a27332a0a27332a0a27332a0a273a03171a5a17575a3a072a3717031)) = box27686_12_gram1006_run0 := by decide +kernel

private theorem box27686_12_gram1006_run : box27686_12_gram1002_right.bind (run row27686Orientation.signs 16 0xa27332a0a27332a0a27332a0a27332a0a273a03171a5a17575a3a072a3717031) = box27686_12_gram1006_run0 :=
  box27686_12_gram1006_run0_eq

private def box27686_12_gram1006_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1006_run0 0 0 1 7 (-45685617438530) false).map Grid.toRows)
private def box27686_12_gram1006_left : Option (Grid 12) := box27686_12_gram1006_leftRows.map Grid.ofRows
private theorem box27686_12_gram1006_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1006_run0 0 0 1 7 (-45685617438530) false = box27686_12_gram1006_left := by decide +kernel

private def box27686_12_gram1006_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1006_run0 0 0 1 7 (-45685617438530) true).map Grid.toRows)
private def box27686_12_gram1006_right : Option (Grid 12) := box27686_12_gram1006_rightRows.map Grid.ofRows
private theorem box27686_12_gram1006_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1006_run0 0 0 1 7 (-45685617438530) true = box27686_12_gram1006_right := by decide +kernel

private def box27686_12_gram1007_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1006_left.bind (run row27686Orientation.signs 3 0x32a06372a371))).map Grid.toRows)
private def box27686_12_gram1007_run0 : Option (Grid 12) := box27686_12_gram1007_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1007_run0_eq : (box27686_12_gram1006_left.bind (run row27686Orientation.signs 3 0x32a06372a371)) = box27686_12_gram1007_run0 := by decide +kernel

private theorem box27686_12_gram1007_run : box27686_12_gram1006_left.bind (run row27686Orientation.signs 3 0x32a06372a371) = box27686_12_gram1007_run0 :=
  box27686_12_gram1007_run0_eq

private def box27686_12_gram1007_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1007_run0 0 0 1 10 (173829051344595) false).map Grid.toRows)
private def box27686_12_gram1007_left : Option (Grid 12) := box27686_12_gram1007_leftRows.map Grid.ofRows
private theorem box27686_12_gram1007_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1007_run0 0 0 1 10 (173829051344595) false = box27686_12_gram1007_left := by decide +kernel

private def box27686_12_gram1007_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1007_run0 0 0 1 10 (173829051344595) true).map Grid.toRows)
private def box27686_12_gram1007_right : Option (Grid 12) := box27686_12_gram1007_rightRows.map Grid.ofRows
private theorem box27686_12_gram1007_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1007_run0 0 0 1 10 (173829051344595) true = box27686_12_gram1007_right := by decide +kernel

private def box27686_12_gram1008_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1007_left.bind (run row27686Orientation.signs 2 0x43a787a1))).map Grid.toRows)
private def box27686_12_gram1008_run0 : Option (Grid 12) := box27686_12_gram1008_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1008_run0_eq : (box27686_12_gram1007_left.bind (run row27686Orientation.signs 2 0x43a787a1)) = box27686_12_gram1008_run0 := by decide +kernel

private theorem box27686_12_gram1008_run : box27686_12_gram1007_left.bind (run row27686Orientation.signs 2 0x43a787a1) = box27686_12_gram1008_run0 :=
  box27686_12_gram1008_run0_eq

private def box27686_12_gram1008_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1008_run0 0 0 3 7 (50268882868830) false).map Grid.toRows)
private def box27686_12_gram1008_left : Option (Grid 12) := box27686_12_gram1008_leftRows.map Grid.ofRows
private theorem box27686_12_gram1008_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1008_run0 0 0 3 7 (50268882868830) false = box27686_12_gram1008_left := by decide +kernel

private def box27686_12_gram1008_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1008_run0 0 0 3 7 (50268882868830) true).map Grid.toRows)
private def box27686_12_gram1008_right : Option (Grid 12) := box27686_12_gram1008_rightRows.map Grid.ofRows
private theorem box27686_12_gram1008_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1008_run0 0 0 3 7 (50268882868830) true = box27686_12_gram1008_right := by decide +kernel

private def box27686_12_gram1009_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1008_left.bind (run row27686Orientation.signs 32 0x61a5a6518621984084a761a581a287a1a651a621a94061a582a1a62132a061a590a3a27382732173807381a2a62132a0a940914021a761a590a3a2738273217332a0a94075a380a3a273914376a25371a031403132a043a7a67587a375a3a273a072a371537143717031))).map Grid.toRows)
private def box27686_12_gram1009_run0 : Option (Grid 12) := box27686_12_gram1009_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1009_run0_eq : (box27686_12_gram1008_left.bind (run row27686Orientation.signs 32 0x61a5a6518621984084a761a581a287a1a651a621a94061a582a1a62132a061a590a3a27382732173807381a2a62132a0a940914021a761a590a3a2738273217332a0a94075a380a3a273914376a25371a031403132a043a7a67587a375a3a273a072a371537143717031)) = box27686_12_gram1009_run0 := by decide +kernel

private def box27686_12_gram1009_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1009_run0.bind (run row27686Orientation.signs 21 0x61a5a6518621984084a761a581a287a1a651a621a94061a582a1a62132a061a590a3a273827321738073))).map Grid.toRows)
private def box27686_12_gram1009_run32 : Option (Grid 12) := box27686_12_gram1009_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1009_run32_eq : (box27686_12_gram1009_run0.bind (run row27686Orientation.signs 21 0x61a5a6518621984084a761a581a287a1a651a621a94061a582a1a62132a061a590a3a273827321738073)) = box27686_12_gram1009_run32 := by decide +kernel

private theorem box27686_12_gram1009_run : box27686_12_gram1008_left.bind (run row27686Orientation.signs 53 0x61a5a6518621984084a761a581a287a1a651a621a94061a582a1a62132a061a590a3a27382732173807381a2a62132a0a940914021a761a590a3a2738273217332a0a94075a380a3a273914376a25371a031403132a043a7a67587a375a3a273a072a371537143717031) = box27686_12_gram1009_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x61a5a6518621984084a761a581a287a1a651a621a94061a582a1a62132a061a590a3a27382732173807381a2a62132a0a940914021a761a590a3a2738273217332a0a94075a380a3a273914376a25371a031403132a043a7a67587a375a3a273a072a371537143717031 box27686_12_gram1009_run0_eq (box27686_12_gram1009_run32_eq)

private def box27686_12_gram1009_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1009_run32 0 0 1 7 (-56140501318204) false).map Grid.toRows)
private def box27686_12_gram1009_left : Option (Grid 12) := box27686_12_gram1009_leftRows.map Grid.ofRows
private theorem box27686_12_gram1009_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1009_run32 0 0 1 7 (-56140501318204) false = box27686_12_gram1009_left := by decide +kernel

private def box27686_12_gram1009_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1009_run32 0 0 1 7 (-56140501318204) true).map Grid.toRows)
private def box27686_12_gram1009_right : Option (Grid 12) := box27686_12_gram1009_rightRows.map Grid.ofRows
private theorem box27686_12_gram1009_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1009_run32 0 0 1 7 (-56140501318204) true = box27686_12_gram1009_right := by decide +kernel

private def box27686_12_gram1010_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1009_left.bind (run row27686Orientation.signs 17 0x96b898b69671862176219840914086b998b621739143967184714371974197317621))).map Grid.toRows)
private def box27686_12_gram1010_run0 : Option (Grid 12) := box27686_12_gram1010_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1010_run0_eq : (box27686_12_gram1009_left.bind (run row27686Orientation.signs 17 0x96b898b69671862176219840914086b998b621739143967184714371974197317621)) = box27686_12_gram1010_run0 := by decide +kernel

private theorem box27686_12_gram1010_run : box27686_12_gram1009_left.bind (run row27686Orientation.signs 17 0x96b898b69671862176219840914086b998b621739143967184714371974197317621) = box27686_12_gram1010_run0 :=
  box27686_12_gram1010_run0_eq

def box27686_12_gram1010 : Tree 12 := .close 17 0x96b898b69671862176219840914086b998b621739143967184714371974197317621
private theorem box27686_12_gram1010_checked : box27686_12_gram1010.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1009_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1010_run (by decide +kernel)

private def box27686_12_gram1011_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1009_right.bind (run row27686Orientation.signs 32 0x61b8b19881a798b681b661a5967595749174975487a375a3a693b1939753a3729562b1627632a13287a19671547153719731a62186217621632192a032a0a9409840914086b963b984a781a721a798b6b37563756175b79487a375a352a390a380a3b783a2735273217380739143a07287a19671a471a371537143719741973170317621))).map Grid.toRows)
private def box27686_12_gram1011_run0 : Option (Grid 12) := box27686_12_gram1011_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1011_run0_eq : (box27686_12_gram1009_right.bind (run row27686Orientation.signs 32 0x61b8b19881a798b681b661a5967595749174975487a375a3a693b1939753a3729562b1627632a13287a19671547153719731a62186217621632192a032a0a9409840914086b963b984a781a721a798b6b37563756175b79487a375a352a390a380a3b783a2735273217380739143a07287a19671a471a371537143719741973170317621)) = box27686_12_gram1011_run0 := by decide +kernel

private def box27686_12_gram1011_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1011_run0.bind (run row27686Orientation.signs 32 0x61b8b19881a798b681b661a5967595749174975487a375a3a693b1939753a3729562b1627632a13287a19671547153719731a62186217621632192a032a0a94098409140))).map Grid.toRows)
private def box27686_12_gram1011_run32 : Option (Grid 12) := box27686_12_gram1011_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1011_run32_eq : (box27686_12_gram1011_run0.bind (run row27686Orientation.signs 32 0x61b8b19881a798b681b661a5967595749174975487a375a3a693b1939753a3729562b1627632a13287a19671547153719731a62186217621632192a032a0a94098409140)) = box27686_12_gram1011_run32 := by decide +kernel

private def box27686_12_gram1011_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1011_run32.bind (run row27686Orientation.signs 2 0x61b8b198))).map Grid.toRows)
private def box27686_12_gram1011_run64 : Option (Grid 12) := box27686_12_gram1011_run64Rows.map Grid.ofRows
private theorem box27686_12_gram1011_run64_eq : (box27686_12_gram1011_run32.bind (run row27686Orientation.signs 2 0x61b8b198)) = box27686_12_gram1011_run64 := by decide +kernel

private theorem box27686_12_gram1011_run : box27686_12_gram1009_right.bind (run row27686Orientation.signs 66 0x61b8b19881a798b681b661a5967595749174975487a375a3a693b1939753a3729562b1627632a13287a19671547153719731a62186217621632192a032a0a9409840914086b963b984a781a721a798b6b37563756175b79487a375a352a390a380a3b783a2735273217380739143a07287a19671a471a371537143719741973170317621) = box27686_12_gram1011_run64 :=
  run_from_eq row27686Orientation.signs 32 34 0x61b8b19881a798b681b661a5967595749174975487a375a3a693b1939753a3729562b1627632a13287a19671547153719731a62186217621632192a032a0a9409840914086b963b984a781a721a798b6b37563756175b79487a375a352a390a380a3b783a2735273217380739143a07287a19671a471a371537143719741973170317621 box27686_12_gram1011_run0_eq (run_from_eq row27686Orientation.signs 32 2 0x61b8b19881a798b681b661a5967595749174975487a375a3a693b1939753a3729562b1627632a13287a19671547153719731a62186217621632192a032a0a94098409140 box27686_12_gram1011_run32_eq (box27686_12_gram1011_run64_eq))

def box27686_12_gram1011 : Tree 12 := .close 66 0x61b8b19881a798b681b661a5967595749174975487a375a3a693b1939753a3729562b1627632a13287a19671547153719731a62186217621632192a032a0a9409840914086b963b984a781a721a798b6b37563756175b79487a375a352a390a380a3b783a2735273217380739143a07287a19671a471a371537143719741973170317621
private theorem box27686_12_gram1011_checked : box27686_12_gram1011.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1009_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1011_run (by decide +kernel)

def box27686_12_gram1009 : Tree 12 := .split 53 0x61a5a6518621984084a761a581a287a1a651a621a94061a582a1a62132a061a590a3a27382732173807381a2a62132a0a940914021a761a590a3a2738273217332a0a94075a380a3a273914376a25371a031403132a043a7a67587a375a3a273a072a371537143717031 1 7 (-56140501318204) box27686_12_gram1010 box27686_12_gram1011
private theorem box27686_12_gram1009_checked : box27686_12_gram1009.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1008_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1009_run box27686_12_gram1009_left_eq box27686_12_gram1009_right_eq box27686_12_gram1010_checked box27686_12_gram1011_checked

private def box27686_12_gram1012_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1008_right.bind (run row27686Orientation.signs 29 0x61a5a62161a58273217382a1a62132a061a5a273a62132a021a761a5a273217376a232a0a940a273a031403132a043a787a3a072a37143717031))).map Grid.toRows)
private def box27686_12_gram1012_run0 : Option (Grid 12) := box27686_12_gram1012_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1012_run0_eq : (box27686_12_gram1008_right.bind (run row27686Orientation.signs 29 0x61a5a62161a58273217382a1a62132a061a5a273a62132a021a761a5a273217376a232a0a940a273a031403132a043a787a3a072a37143717031)) = box27686_12_gram1012_run0 := by decide +kernel

private theorem box27686_12_gram1012_run : box27686_12_gram1008_right.bind (run row27686Orientation.signs 29 0x61a5a62161a58273217382a1a62132a061a5a273a62132a021a761a5a273217376a232a0a940a273a031403132a043a787a3a072a37143717031) = box27686_12_gram1012_run0 :=
  box27686_12_gram1012_run0_eq

private def box27686_12_gram1012_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1012_run0 0 0 1 7 (-56140501318204) false).map Grid.toRows)
private def box27686_12_gram1012_left : Option (Grid 12) := box27686_12_gram1012_leftRows.map Grid.ofRows
private theorem box27686_12_gram1012_left_eq : splitChild? row27686Orientation.signs box27686_12_gram1012_run0 0 0 1 7 (-56140501318204) false = box27686_12_gram1012_left := by decide +kernel

private def box27686_12_gram1012_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_12_gram1012_run0 0 0 1 7 (-56140501318204) true).map Grid.toRows)
private def box27686_12_gram1012_right : Option (Grid 12) := box27686_12_gram1012_rightRows.map Grid.ofRows
private theorem box27686_12_gram1012_right_eq : splitChild? row27686Orientation.signs box27686_12_gram1012_run0 0 0 1 7 (-56140501318204) true = box27686_12_gram1012_right := by decide +kernel

private def box27686_12_gram1013_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1012_left.bind (run row27686Orientation.signs 32 0x63212130321063b996b8b39821a798b66175a2732173a3729671974197318621762132a0984091402130321084a732a721a7617587a390a380a3a2732173a07380739143a07275a1a471a371437170317621))).map Grid.toRows)
private def box27686_12_gram1013_run0 : Option (Grid 12) := box27686_12_gram1013_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1013_run0_eq : (box27686_12_gram1012_left.bind (run row27686Orientation.signs 32 0x63212130321063b996b8b39821a798b66175a2732173a3729671974197318621762132a0984091402130321084a732a721a7617587a390a380a3a2732173a07380739143a07275a1a471a371437170317621)) = box27686_12_gram1013_run0 := by decide +kernel

private def box27686_12_gram1013_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1013_run0.bind (run row27686Orientation.signs 9 0x63212130321063b996b8b39821a798b66175))).map Grid.toRows)
private def box27686_12_gram1013_run32 : Option (Grid 12) := box27686_12_gram1013_run32Rows.map Grid.ofRows
private theorem box27686_12_gram1013_run32_eq : (box27686_12_gram1013_run0.bind (run row27686Orientation.signs 9 0x63212130321063b996b8b39821a798b66175)) = box27686_12_gram1013_run32 := by decide +kernel

private theorem box27686_12_gram1013_run : box27686_12_gram1012_left.bind (run row27686Orientation.signs 41 0x63212130321063b996b8b39821a798b66175a2732173a3729671974197318621762132a0984091402130321084a732a721a7617587a390a380a3a2732173a07380739143a07275a1a471a371437170317621) = box27686_12_gram1013_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x63212130321063b996b8b39821a798b66175a2732173a3729671974197318621762132a0984091402130321084a732a721a7617587a390a380a3a2732173a07380739143a07275a1a471a371437170317621 box27686_12_gram1013_run0_eq (box27686_12_gram1013_run32_eq)

def box27686_12_gram1013 : Tree 12 := .close 41 0x63212130321063b996b8b39821a798b66175a2732173a3729671974197318621762132a0984091402130321084a732a721a7617587a390a380a3a2732173a07380739143a07275a1a471a371437170317621
private theorem box27686_12_gram1013_checked : box27686_12_gram1013.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1012_left = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1013_run (by decide +kernel)

private def box27686_12_gram1014_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1012_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371))).map Grid.toRows)
private def box27686_12_gram1014_run0 : Option (Grid 12) := box27686_12_gram1014_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1014_run0_eq : (box27686_12_gram1012_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371)) = box27686_12_gram1014_run0 := by decide +kernel

private theorem box27686_12_gram1014_run : box27686_12_gram1012_right.bind (run row27686Orientation.signs 4 0x312032a721a7a371) = box27686_12_gram1014_run0 :=
  box27686_12_gram1014_run0_eq

def box27686_12_gram1014 : Tree 12 := .close 4 0x312032a721a7a371
private theorem box27686_12_gram1014_checked : box27686_12_gram1014.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1012_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1014_run (by decide +kernel)

def box27686_12_gram1012 : Tree 12 := .split 29 0x61a5a62161a58273217382a1a62132a061a5a273a62132a021a761a5a273217376a232a0a940a273a031403132a043a787a3a072a37143717031 1 7 (-56140501318204) box27686_12_gram1013 box27686_12_gram1014
private theorem box27686_12_gram1012_checked : box27686_12_gram1012.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1008_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1012_run box27686_12_gram1012_left_eq box27686_12_gram1012_right_eq box27686_12_gram1013_checked box27686_12_gram1014_checked

def box27686_12_gram1008 : Tree 12 := .split 2 0x43a787a1 3 7 (50268882868830) box27686_12_gram1009 box27686_12_gram1012
private theorem box27686_12_gram1008_checked : box27686_12_gram1008.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1007_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1008_run box27686_12_gram1008_left_eq box27686_12_gram1008_right_eq box27686_12_gram1009_checked box27686_12_gram1012_checked

private def box27686_12_gram1015_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1007_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371))).map Grid.toRows)
private def box27686_12_gram1015_run0 : Option (Grid 12) := box27686_12_gram1015_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1015_run0_eq : (box27686_12_gram1007_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371)) = box27686_12_gram1015_run0 := by decide +kernel

private theorem box27686_12_gram1015_run : box27686_12_gram1007_right.bind (run row27686Orientation.signs 7 0x321032a721a721a3a27373a1a371) = box27686_12_gram1015_run0 :=
  box27686_12_gram1015_run0_eq

def box27686_12_gram1015 : Tree 12 := .close 7 0x321032a721a721a3a27373a1a371
private theorem box27686_12_gram1015_checked : box27686_12_gram1015.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1007_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1015_run (by decide +kernel)

def box27686_12_gram1007 : Tree 12 := .split 3 0x32a06372a371 1 10 (173829051344595) box27686_12_gram1008 box27686_12_gram1015
private theorem box27686_12_gram1007_checked : box27686_12_gram1007.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1006_left = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1007_run box27686_12_gram1007_left_eq box27686_12_gram1007_right_eq box27686_12_gram1008_checked box27686_12_gram1015_checked

private def box27686_12_gram1016_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_12_gram1006_right.bind (run row27686Orientation.signs 21 0x312032a721a7a273a372a3212130321021a721a3a273a37132a071a575a3a273a072a3715371703132a0))).map Grid.toRows)
private def box27686_12_gram1016_run0 : Option (Grid 12) := box27686_12_gram1016_run0Rows.map Grid.ofRows
private theorem box27686_12_gram1016_run0_eq : (box27686_12_gram1006_right.bind (run row27686Orientation.signs 21 0x312032a721a7a273a372a3212130321021a721a3a273a37132a071a575a3a273a072a3715371703132a0)) = box27686_12_gram1016_run0 := by decide +kernel

private theorem box27686_12_gram1016_run : box27686_12_gram1006_right.bind (run row27686Orientation.signs 21 0x312032a721a7a273a372a3212130321021a721a3a273a37132a071a575a3a273a072a3715371703132a0) = box27686_12_gram1016_run0 :=
  box27686_12_gram1016_run0_eq

def box27686_12_gram1016 : Tree 12 := .close 21 0x312032a721a7a273a372a3212130321021a721a3a273a37132a071a575a3a273a072a3715371703132a0
private theorem box27686_12_gram1016_checked : box27686_12_gram1016.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1006_right = true :=
  Tree.checkToFrom_close_eq box27686_12_gram1016_run (by decide +kernel)

def box27686_12_gram1006 : Tree 12 := .split 16 0xa27332a0a27332a0a27332a0a27332a0a273a03171a5a17575a3a072a3717031 1 7 (-45685617438530) box27686_12_gram1007 box27686_12_gram1016
private theorem box27686_12_gram1006_checked : box27686_12_gram1006.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram1002_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1006_run box27686_12_gram1006_left_eq box27686_12_gram1006_right_eq box27686_12_gram1007_checked box27686_12_gram1016_checked

def box27686_12_gram1002 : Tree 12 := .split 3 0xa471a9319230 3 7 (38275011048465) box27686_12_gram1003 box27686_12_gram1006
theorem box27686_12_gram1002_checked : box27686_12_gram1002.checkToFrom row27686Orientation.signs (fun _ => false) box27686_12_gram928_right = true :=
  Tree.checkToFrom_split_eq box27686_12_gram1002_run box27686_12_gram1002_left_eq box27686_12_gram1002_right_eq box27686_12_gram1003_checked box27686_12_gram1006_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
