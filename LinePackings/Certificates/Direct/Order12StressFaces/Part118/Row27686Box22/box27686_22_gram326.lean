module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box22.Bounds

/-! # Gram checks for row 27686 on coherence interval 22

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_22_gram326_run : box27686_22_gram325_left.bind (run row27686Orientation.signs 0 0x0) = box27686_22_gram325_left :=
  run_from_zero row27686Orientation.signs 0 box27686_22_gram325_left

private def box27686_22_gram326_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram325_left 0 0 1 10 (93948630028776) false).map Grid.toRows)
private def box27686_22_gram326_left : Option (Grid 12) := box27686_22_gram326_leftRows.map Grid.ofRows
private theorem box27686_22_gram326_left_eq : splitChild? row27686Orientation.signs box27686_22_gram325_left 0 0 1 10 (93948630028776) false = box27686_22_gram326_left := by decide +kernel

private def box27686_22_gram326_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram325_left 0 0 1 10 (93948630028776) true).map Grid.toRows)
private def box27686_22_gram326_right : Option (Grid 12) := box27686_22_gram326_rightRows.map Grid.ofRows
private theorem box27686_22_gram326_right_eq : splitChild? row27686Orientation.signs box27686_22_gram325_left 0 0 1 10 (93948630028776) true = box27686_22_gram326_right := by decide +kernel

private def box27686_22_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram326_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram327_run0 : Option (Grid 12) := box27686_22_gram327_run0Rows.map Grid.ofRows
private theorem box27686_22_gram327_run0_eq : (box27686_22_gram326_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_22_gram327_run0 := by decide +kernel

private theorem box27686_22_gram327_run : box27686_22_gram326_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_22_gram327_run0 :=
  box27686_22_gram327_run0_eq

private def box27686_22_gram327_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram327_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram327_left : Option (Grid 12) := box27686_22_gram327_leftRows.map Grid.ofRows
private theorem box27686_22_gram327_left_eq : splitChild? row27686Orientation.signs box27686_22_gram327_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram327_left := by decide +kernel

private def box27686_22_gram327_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram327_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram327_right : Option (Grid 12) := box27686_22_gram327_rightRows.map Grid.ofRows
private theorem box27686_22_gram327_right_eq : splitChild? row27686Orientation.signs box27686_22_gram327_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram327_right := by decide +kernel

private def box27686_22_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram327_left.bind (run row27686Orientation.signs 19 0x8174849387a1439198109174817484939783981084a7807387a187a39143a471a37143717031))).map Grid.toRows)
private def box27686_22_gram328_run0 : Option (Grid 12) := box27686_22_gram328_run0Rows.map Grid.ofRows
private theorem box27686_22_gram328_run0_eq : (box27686_22_gram327_left.bind (run row27686Orientation.signs 19 0x8174849387a1439198109174817484939783981084a7807387a187a39143a471a37143717031)) = box27686_22_gram328_run0 := by decide +kernel

private theorem box27686_22_gram328_run : box27686_22_gram327_left.bind (run row27686Orientation.signs 19 0x8174849387a1439198109174817484939783981084a7807387a187a39143a471a37143717031) = box27686_22_gram328_run0 :=
  box27686_22_gram328_run0_eq

def box27686_22_gram328 : Tree 12 := .close 19 0x8174849387a1439198109174817484939783981084a7807387a187a39143a471a37143717031
private theorem box27686_22_gram328_checked : box27686_22_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram327_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram328_run (by decide +kernel)

private def box27686_22_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram327_right.bind (run row27686Orientation.signs 32 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391847187417184917484939783817387a14391847187417031327070947184917484939783b08390839173817387a143918091847187419174b19397839173817387a18741b39897839873817387a187419731917484939783817387a198408173807387a184719831403184738173914387a14371437587a35471a37153717031))).map Grid.toRows)
private def box27686_22_gram329_run0 : Option (Grid 12) := box27686_22_gram329_run0Rows.map Grid.ofRows
private theorem box27686_22_gram329_run0_eq : (box27686_22_gram327_right.bind (run row27686Orientation.signs 32 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391847187417184917484939783817387a14391847187417031327070947184917484939783b08390839173817387a143918091847187419174b19397839173817387a18741b39897839873817387a187419731917484939783817387a198408173807387a184719831403184738173914387a14371437587a35471a37153717031)) = box27686_22_gram329_run0 := by decide +kernel

private def box27686_22_gram329_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram329_run0.bind (run row27686Orientation.signs 32 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391847187417184917484939783817387a14391847187417031327070947184917484939783b08390839173817387a143918091847187419174b193978391738173))).map Grid.toRows)
private def box27686_22_gram329_run32 : Option (Grid 12) := box27686_22_gram329_run32Rows.map Grid.ofRows
private theorem box27686_22_gram329_run32_eq : (box27686_22_gram329_run0.bind (run row27686Orientation.signs 32 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391847187417184917484939783817387a14391847187417031327070947184917484939783b08390839173817387a143918091847187419174b193978391738173)) = box27686_22_gram329_run32 := by decide +kernel

private def box27686_22_gram329_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram329_run32.bind (run row27686Orientation.signs 32 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391))).map Grid.toRows)
private def box27686_22_gram329_run64 : Option (Grid 12) := box27686_22_gram329_run64Rows.map Grid.ofRows
private theorem box27686_22_gram329_run64_eq : (box27686_22_gram329_run32.bind (run row27686Orientation.signs 32 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391)) = box27686_22_gram329_run64 := by decide +kernel

private def box27686_22_gram329_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram329_run64.bind (run row27686Orientation.signs 32 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b4818471874197317031403182302130))).map Grid.toRows)
private def box27686_22_gram329_run96 : Option (Grid 12) := box27686_22_gram329_run96Rows.map Grid.ofRows
private theorem box27686_22_gram329_run96_eq : (box27686_22_gram329_run64.bind (run row27686Orientation.signs 32 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b4818471874197317031403182302130)) = box27686_22_gram329_run96 := by decide +kernel

private def box27686_22_gram329_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram329_run96.bind (run row27686Orientation.signs 23 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398))).map Grid.toRows)
private def box27686_22_gram329_run128 : Option (Grid 12) := box27686_22_gram329_run128Rows.map Grid.ofRows
private theorem box27686_22_gram329_run128_eq : (box27686_22_gram329_run96.bind (run row27686Orientation.signs 23 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398)) = box27686_22_gram329_run128 := by decide +kernel

private theorem box27686_22_gram329_run : box27686_22_gram327_right.bind (run row27686Orientation.signs 151 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391847187417184917484939783817387a14391847187417031327070947184917484939783b08390839173817387a143918091847187419174b19397839173817387a18741b39897839873817387a187419731917484939783817387a198408173807387a184719831403184738173914387a14371437587a35471a37153717031) = box27686_22_gram329_run128 :=
  run_from_eq row27686Orientation.signs 32 119 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391847187417184917484939783817387a14391847187417031327070947184917484939783b08390839173817387a143918091847187419174b19397839173817387a18741b39897839873817387a187419731917484939783817387a198408173807387a184719831403184738173914387a14371437587a35471a37153717031 box27686_22_gram329_run0_eq (run_from_eq row27686Orientation.signs 32 87 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391847187417184917484939783817387a14391847187417031327070947184917484939783b08390839173817387a143918091847187419174b193978391738173 box27686_22_gram329_run32_eq (run_from_eq row27686Orientation.signs 32 55 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391 box27686_22_gram329_run64_eq (run_from_eq row27686Orientation.signs 32 23 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b4818471874197317031403182302130 box27686_22_gram329_run96_eq (box27686_22_gram329_run128_eq))))

private def box27686_22_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram329_run128 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram329_left : Option (Grid 12) := box27686_22_gram329_leftRows.map Grid.ofRows
private theorem box27686_22_gram329_left_eq : splitChild? row27686Orientation.signs box27686_22_gram329_run128 0 0 3 7 (-17129694464417) false = box27686_22_gram329_left := by decide +kernel

private def box27686_22_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram329_run128 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram329_right : Option (Grid 12) := box27686_22_gram329_rightRows.map Grid.ofRows
private theorem box27686_22_gram329_right_eq : splitChild? row27686Orientation.signs box27686_22_gram329_run128 0 0 3 7 (-17129694464417) true = box27686_22_gram329_right := by decide +kernel

private def box27686_22_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram329_left.bind (run row27686Orientation.signs 3 0x537275a13270))).map Grid.toRows)
private def box27686_22_gram330_run0 : Option (Grid 12) := box27686_22_gram330_run0Rows.map Grid.ofRows
private theorem box27686_22_gram330_run0_eq : (box27686_22_gram329_left.bind (run row27686Orientation.signs 3 0x537275a13270)) = box27686_22_gram330_run0 := by decide +kernel

private theorem box27686_22_gram330_run : box27686_22_gram329_left.bind (run row27686Orientation.signs 3 0x537275a13270) = box27686_22_gram330_run0 :=
  box27686_22_gram330_run0_eq

def box27686_22_gram330 : Tree 12 := .close 3 0x537275a13270
private theorem box27686_22_gram330_checked : box27686_22_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram330_run (by decide +kernel)

private def box27686_22_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram329_right.bind (run row27686Orientation.signs 2 0x73527532))).map Grid.toRows)
private def box27686_22_gram331_run0 : Option (Grid 12) := box27686_22_gram331_run0Rows.map Grid.ofRows
private theorem box27686_22_gram331_run0_eq : (box27686_22_gram329_right.bind (run row27686Orientation.signs 2 0x73527532)) = box27686_22_gram331_run0 := by decide +kernel

private theorem box27686_22_gram331_run : box27686_22_gram329_right.bind (run row27686Orientation.signs 2 0x73527532) = box27686_22_gram331_run0 :=
  box27686_22_gram331_run0_eq

def box27686_22_gram331 : Tree 12 := .close 2 0x73527532
private theorem box27686_22_gram331_checked : box27686_22_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram329_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram331_run (by decide +kernel)

def box27686_22_gram329 : Tree 12 := .split 151 0x52b6b2657094b284718484939783b573827387a175a14391b78142818471537187417031b490823021303210b398b198b098428752b6b2847184b08491748493978390839873b57382735273917381732173807387a175a143918091b781b48184718741973170314031823021303210b398b198b1847184917484939783987391738173217387a143918091847187419731327021304287b7947094718491748493978382739173817387a14391847187417184917484939783817387a14391847187417031327070947184917484939783b08390839173817387a143918091847187419174b19397839173817387a18741b39897839873817387a187419731917484939783817387a198408173807387a184719831403184738173914387a14371437587a35471a37153717031 3 7 (-17129694464417) box27686_22_gram330 box27686_22_gram331
private theorem box27686_22_gram329_checked : box27686_22_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram327_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram329_run box27686_22_gram329_left_eq box27686_22_gram329_right_eq box27686_22_gram330_checked box27686_22_gram331_checked

def box27686_22_gram327 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-93948630028777) box27686_22_gram328 box27686_22_gram329
private theorem box27686_22_gram327_checked : box27686_22_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram326_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram327_run box27686_22_gram327_left_eq box27686_22_gram327_right_eq box27686_22_gram328_checked box27686_22_gram329_checked

private def box27686_22_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram326_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_22_gram332_run0 : Option (Grid 12) := box27686_22_gram332_run0Rows.map Grid.ofRows
private theorem box27686_22_gram332_run0_eq : (box27686_22_gram326_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_22_gram332_run0 := by decide +kernel

private theorem box27686_22_gram332_run : box27686_22_gram326_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_22_gram332_run0 :=
  box27686_22_gram332_run0_eq

private def box27686_22_gram332_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram332_run0 0 0 1 7 (-93948630028777) false).map Grid.toRows)
private def box27686_22_gram332_left : Option (Grid 12) := box27686_22_gram332_leftRows.map Grid.ofRows
private theorem box27686_22_gram332_left_eq : splitChild? row27686Orientation.signs box27686_22_gram332_run0 0 0 1 7 (-93948630028777) false = box27686_22_gram332_left := by decide +kernel

private def box27686_22_gram332_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram332_run0 0 0 1 7 (-93948630028777) true).map Grid.toRows)
private def box27686_22_gram332_right : Option (Grid 12) := box27686_22_gram332_rightRows.map Grid.ofRows
private theorem box27686_22_gram332_right_eq : splitChild? row27686Orientation.signs box27686_22_gram332_run0 0 0 1 7 (-93948630028777) true = box27686_22_gram332_right := by decide +kernel

private def box27686_22_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram332_left.bind (run row27686Orientation.signs 4 0x9140403191434371))).map Grid.toRows)
private def box27686_22_gram333_run0 : Option (Grid 12) := box27686_22_gram333_run0Rows.map Grid.ofRows
private theorem box27686_22_gram333_run0_eq : (box27686_22_gram332_left.bind (run row27686Orientation.signs 4 0x9140403191434371)) = box27686_22_gram333_run0 := by decide +kernel

private theorem box27686_22_gram333_run : box27686_22_gram332_left.bind (run row27686Orientation.signs 4 0x9140403191434371) = box27686_22_gram333_run0 :=
  box27686_22_gram333_run0_eq

private def box27686_22_gram333_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram333_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram333_left : Option (Grid 12) := box27686_22_gram333_leftRows.map Grid.ofRows
private theorem box27686_22_gram333_left_eq : splitChild? row27686Orientation.signs box27686_22_gram333_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram333_left := by decide +kernel

private def box27686_22_gram333_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram333_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram333_right : Option (Grid 12) := box27686_22_gram333_rightRows.map Grid.ofRows
private theorem box27686_22_gram333_right_eq : splitChild? row27686Orientation.signs box27686_22_gram333_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram333_right := by decide +kernel

private def box27686_22_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram333_left.bind (run row27686Orientation.signs 32 0xa084a4938493a983a083a073807387a143918091a971a4718471a371703171a8a38791749783817387a18741817387a184718741817387a184718741817387a187938493987381738793978398719740914087a19741403187a39143a37143717031))).map Grid.toRows)
private def box27686_22_gram334_run0 : Option (Grid 12) := box27686_22_gram334_run0Rows.map Grid.ofRows
private theorem box27686_22_gram334_run0_eq : (box27686_22_gram333_left.bind (run row27686Orientation.signs 32 0xa084a4938493a983a083a073807387a143918091a971a4718471a371703171a8a38791749783817387a18741817387a184718741817387a184718741817387a187938493987381738793978398719740914087a19741403187a39143a37143717031)) = box27686_22_gram334_run0 := by decide +kernel

private def box27686_22_gram334_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram334_run0.bind (run row27686Orientation.signs 17 0xa084a4938493a983a083a073807387a143918091a971a4718471a371703171a8a387))).map Grid.toRows)
private def box27686_22_gram334_run32 : Option (Grid 12) := box27686_22_gram334_run32Rows.map Grid.ofRows
private theorem box27686_22_gram334_run32_eq : (box27686_22_gram334_run0.bind (run row27686Orientation.signs 17 0xa084a4938493a983a083a073807387a143918091a971a4718471a371703171a8a387)) = box27686_22_gram334_run32 := by decide +kernel

private theorem box27686_22_gram334_run : box27686_22_gram333_left.bind (run row27686Orientation.signs 49 0xa084a4938493a983a083a073807387a143918091a971a4718471a371703171a8a38791749783817387a18741817387a184718741817387a184718741817387a187938493987381738793978398719740914087a19741403187a39143a37143717031) = box27686_22_gram334_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0xa084a4938493a983a083a073807387a143918091a971a4718471a371703171a8a38791749783817387a18741817387a184718741817387a184718741817387a187938493987381738793978398719740914087a19741403187a39143a37143717031 box27686_22_gram334_run0_eq (box27686_22_gram334_run32_eq)

def box27686_22_gram334 : Tree 12 := .close 49 0xa084a4938493a983a083a073807387a143918091a971a4718471a371703171a8a38791749783817387a18741817387a184718741817387a184718741817387a187938493987381738793978398719740914087a19741403187a39143a37143717031
private theorem box27686_22_gram334_checked : box27686_22_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram333_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram334_run (by decide +kernel)

private def box27686_22_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram333_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_22_gram335_run0 : Option (Grid 12) := box27686_22_gram335_run0Rows.map Grid.ofRows
private theorem box27686_22_gram335_run0_eq : (box27686_22_gram333_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_22_gram335_run0 := by decide +kernel

private theorem box27686_22_gram335_run : box27686_22_gram333_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_22_gram335_run0 :=
  box27686_22_gram335_run0_eq

private def box27686_22_gram335_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram335_run0 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram335_left : Option (Grid 12) := box27686_22_gram335_leftRows.map Grid.ofRows
private theorem box27686_22_gram335_left_eq : splitChild? row27686Orientation.signs box27686_22_gram335_run0 0 0 1 10 (105357406632722) false = box27686_22_gram335_left := by decide +kernel

private def box27686_22_gram335_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram335_run0 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram335_right : Option (Grid 12) := box27686_22_gram335_rightRows.map Grid.ofRows
private theorem box27686_22_gram335_right_eq : splitChild? row27686Orientation.signs box27686_22_gram335_run0 0 0 1 10 (105357406632722) true = box27686_22_gram335_right := by decide +kernel

private def box27686_22_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram335_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1))).map Grid.toRows)
private def box27686_22_gram336_run0 : Option (Grid 12) := box27686_22_gram336_run0Rows.map Grid.ofRows
private theorem box27686_22_gram336_run0_eq : (box27686_22_gram335_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1)) = box27686_22_gram336_run0 := by decide +kernel

private theorem box27686_22_gram336_run : box27686_22_gram335_left.bind (run row27686Orientation.signs 8 0x97319174978387a198108173807387a1) = box27686_22_gram336_run0 :=
  box27686_22_gram336_run0_eq

def box27686_22_gram336 : Tree 12 := .close 8 0x97319174978387a198108173807387a1
private theorem box27686_22_gram336_checked : box27686_22_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram335_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram336_run (by decide +kernel)

private def box27686_22_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram335_right.bind (run row27686Orientation.signs 32 0x7193978387a181909810719491749783908398739173807387a180919740709491749783908398739173817387a1809187419731917484939783817387a1874198408493817387a18471981084738173807387a1))).map Grid.toRows)
private def box27686_22_gram337_run0 : Option (Grid 12) := box27686_22_gram337_run0Rows.map Grid.ofRows
private theorem box27686_22_gram337_run0_eq : (box27686_22_gram335_right.bind (run row27686Orientation.signs 32 0x7193978387a181909810719491749783908398739173807387a180919740709491749783908398739173817387a1809187419731917484939783817387a1874198408493817387a18471981084738173807387a1)) = box27686_22_gram337_run0 := by decide +kernel

private def box27686_22_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram337_run0.bind (run row27686Orientation.signs 10 0x7193978387a18190981071949174978390839873))).map Grid.toRows)
private def box27686_22_gram337_run32 : Option (Grid 12) := box27686_22_gram337_run32Rows.map Grid.ofRows
private theorem box27686_22_gram337_run32_eq : (box27686_22_gram337_run0.bind (run row27686Orientation.signs 10 0x7193978387a18190981071949174978390839873)) = box27686_22_gram337_run32 := by decide +kernel

private theorem box27686_22_gram337_run : box27686_22_gram335_right.bind (run row27686Orientation.signs 42 0x7193978387a181909810719491749783908398739173807387a180919740709491749783908398739173817387a1809187419731917484939783817387a1874198408493817387a18471981084738173807387a1) = box27686_22_gram337_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x7193978387a181909810719491749783908398739173807387a180919740709491749783908398739173817387a1809187419731917484939783817387a1874198408493817387a18471981084738173807387a1 box27686_22_gram337_run0_eq (box27686_22_gram337_run32_eq)

def box27686_22_gram337 : Tree 12 := .close 42 0x7193978387a181909810719491749783908398739173807387a180919740709491749783908398739173817387a1809187419731917484939783817387a1874198408493817387a18471981084738173807387a1
private theorem box27686_22_gram337_checked : box27686_22_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram335_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram337_run (by decide +kernel)

def box27686_22_gram335 : Tree 12 := .split 3 0x87a3a3717031 1 10 (105357406632722) box27686_22_gram336 box27686_22_gram337
private theorem box27686_22_gram335_checked : box27686_22_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram333_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram335_run box27686_22_gram335_left_eq box27686_22_gram335_right_eq box27686_22_gram336_checked box27686_22_gram337_checked

def box27686_22_gram333 : Tree 12 := .split 4 0x9140403191434371 3 7 (-17129694464417) box27686_22_gram334 box27686_22_gram335
private theorem box27686_22_gram333_checked : box27686_22_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram332_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram333_run box27686_22_gram333_left_eq box27686_22_gram333_right_eq box27686_22_gram334_checked box27686_22_gram335_checked

private def box27686_22_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram332_right.bind (run row27686Orientation.signs 10 0x9230a93198319531327087a39143a37143717031))).map Grid.toRows)
private def box27686_22_gram338_run0 : Option (Grid 12) := box27686_22_gram338_run0Rows.map Grid.ofRows
private theorem box27686_22_gram338_run0_eq : (box27686_22_gram332_right.bind (run row27686Orientation.signs 10 0x9230a93198319531327087a39143a37143717031)) = box27686_22_gram338_run0 := by decide +kernel

private theorem box27686_22_gram338_run : box27686_22_gram332_right.bind (run row27686Orientation.signs 10 0x9230a93198319531327087a39143a37143717031) = box27686_22_gram338_run0 :=
  box27686_22_gram338_run0_eq

private def box27686_22_gram338_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram338_run0 0 0 3 7 (-17129694464417) false).map Grid.toRows)
private def box27686_22_gram338_left : Option (Grid 12) := box27686_22_gram338_leftRows.map Grid.ofRows
private theorem box27686_22_gram338_left_eq : splitChild? row27686Orientation.signs box27686_22_gram338_run0 0 0 3 7 (-17129694464417) false = box27686_22_gram338_left := by decide +kernel

private def box27686_22_gram338_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram338_run0 0 0 3 7 (-17129694464417) true).map Grid.toRows)
private def box27686_22_gram338_right : Option (Grid 12) := box27686_22_gram338_rightRows.map Grid.ofRows
private theorem box27686_22_gram338_right_eq : splitChild? row27686Orientation.signs box27686_22_gram338_run0 0 0 3 7 (-17129694464417) true = box27686_22_gram338_right := by decide +kernel

private def box27686_22_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram338_left.bind (run row27686Orientation.signs 18 0x213032102173213032102173914021303210217340312130321075a32173a37143713270))).map Grid.toRows)
private def box27686_22_gram339_run0 : Option (Grid 12) := box27686_22_gram339_run0Rows.map Grid.ofRows
private theorem box27686_22_gram339_run0_eq : (box27686_22_gram338_left.bind (run row27686Orientation.signs 18 0x213032102173213032102173914021303210217340312130321075a32173a37143713270)) = box27686_22_gram339_run0 := by decide +kernel

private theorem box27686_22_gram339_run : box27686_22_gram338_left.bind (run row27686Orientation.signs 18 0x213032102173213032102173914021303210217340312130321075a32173a37143713270) = box27686_22_gram339_run0 :=
  box27686_22_gram339_run0_eq

private def box27686_22_gram339_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram339_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram339_left : Option (Grid 12) := box27686_22_gram339_leftRows.map Grid.ofRows
private theorem box27686_22_gram339_left_eq : splitChild? row27686Orientation.signs box27686_22_gram339_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram339_left := by decide +kernel

private def box27686_22_gram339_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram339_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram339_right : Option (Grid 12) := box27686_22_gram339_rightRows.map Grid.ofRows
private theorem box27686_22_gram339_right_eq : splitChild? row27686Orientation.signs box27686_22_gram339_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram339_right := by decide +kernel

private def box27686_22_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram339_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b781b398b198b79497839873b57387a1b193b783817387a18741b398b79484939783987381738471874197408493817390439871847153719741403187a38493914375a1a37143717031))).map Grid.toRows)
private def box27686_22_gram340_run0 : Option (Grid 12) := box27686_22_gram340_run0Rows.map Grid.ofRows
private theorem box27686_22_gram340_run0_eq : (box27686_22_gram339_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b781b398b198b79497839873b57387a1b193b783817387a18741b398b79484939783987381738471874197408493817390439871847153719741403187a38493914375a1a37143717031)) = box27686_22_gram340_run0 := by decide +kernel

private def box27686_22_gram340_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram340_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b2735273b753b781b398b198b7949783))).map Grid.toRows)
private def box27686_22_gram340_run32 : Option (Grid 12) := box27686_22_gram340_run32Rows.map Grid.ofRows
private theorem box27686_22_gram340_run32_eq : (box27686_22_gram340_run0.bind (run row27686Orientation.signs 11 0x52b6b265b573b2735273b753b781b398b198b7949783)) = box27686_22_gram340_run32 := by decide +kernel

private theorem box27686_22_gram340_run : box27686_22_gram339_left.bind (run row27686Orientation.signs 43 0x52b6b265b573b2735273b753b781b398b198b79497839873b57387a1b193b783817387a18741b398b79484939783987381738471874197408493817390439871847153719741403187a38493914375a1a37143717031) = box27686_22_gram340_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x52b6b265b573b2735273b753b781b398b198b79497839873b57387a1b193b783817387a18741b398b79484939783987381738471874197408493817390439871847153719741403187a38493914375a1a37143717031 box27686_22_gram340_run0_eq (box27686_22_gram340_run32_eq)

def box27686_22_gram340 : Tree 12 := .close 43 0x52b6b265b573b2735273b753b781b398b198b79497839873b57387a1b193b783817387a18741b398b79484939783987381738471874197408493817390439871847153719741403187a38493914375a1a37143717031
private theorem box27686_22_gram340_checked : box27686_22_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram339_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram340_run (by decide +kernel)

private def box27686_22_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram339_right.bind (run row27686Orientation.signs 32 0x527321736352321082a3a27352732173213032102130321082738173217387412130321081732173874121303210849321736152a9409840213063203210849352738173217380736052847153719741a0415041983140312130321087a375a38473527321739143a07287a175a1a4715471a37153714371703121303210))).map Grid.toRows)
private def box27686_22_gram341_run0 : Option (Grid 12) := box27686_22_gram341_run0Rows.map Grid.ofRows
private theorem box27686_22_gram341_run0_eq : (box27686_22_gram339_right.bind (run row27686Orientation.signs 32 0x527321736352321082a3a27352732173213032102130321082738173217387412130321081732173874121303210849321736152a9409840213063203210849352738173217380736052847153719741a0415041983140312130321087a375a38473527321739143a07287a175a1a4715471a37153714371703121303210)) = box27686_22_gram341_run0 := by decide +kernel

private def box27686_22_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram341_run0.bind (run row27686Orientation.signs 31 0x527321736352321082a3a27352732173213032102130321082738173217387412130321081732173874121303210849321736152a9409840213063203210))).map Grid.toRows)
private def box27686_22_gram341_run32 : Option (Grid 12) := box27686_22_gram341_run32Rows.map Grid.ofRows
private theorem box27686_22_gram341_run32_eq : (box27686_22_gram341_run0.bind (run row27686Orientation.signs 31 0x527321736352321082a3a27352732173213032102130321082738173217387412130321081732173874121303210849321736152a9409840213063203210)) = box27686_22_gram341_run32 := by decide +kernel

private theorem box27686_22_gram341_run : box27686_22_gram339_right.bind (run row27686Orientation.signs 63 0x527321736352321082a3a27352732173213032102130321082738173217387412130321081732173874121303210849321736152a9409840213063203210849352738173217380736052847153719741a0415041983140312130321087a375a38473527321739143a07287a175a1a4715471a37153714371703121303210) = box27686_22_gram341_run32 :=
  run_from_eq row27686Orientation.signs 32 31 0x527321736352321082a3a27352732173213032102130321082738173217387412130321081732173874121303210849321736152a9409840213063203210849352738173217380736052847153719741a0415041983140312130321087a375a38473527321739143a07287a175a1a4715471a37153714371703121303210 box27686_22_gram341_run0_eq (box27686_22_gram341_run32_eq)

private def box27686_22_gram341_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram341_run32 0 0 1 10 (105357406632722) false).map Grid.toRows)
private def box27686_22_gram341_left : Option (Grid 12) := box27686_22_gram341_leftRows.map Grid.ofRows
private theorem box27686_22_gram341_left_eq : splitChild? row27686Orientation.signs box27686_22_gram341_run32 0 0 1 10 (105357406632722) false = box27686_22_gram341_left := by decide +kernel

private def box27686_22_gram341_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram341_run32 0 0 1 10 (105357406632722) true).map Grid.toRows)
private def box27686_22_gram341_right : Option (Grid 12) := box27686_22_gram341_rightRows.map Grid.ofRows
private theorem box27686_22_gram341_right_eq : splitChild? row27686Orientation.signs box27686_22_gram341_run32 0 0 1 10 (105357406632722) true = box27686_22_gram341_right := by decide +kernel

private def box27686_22_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram341_left.bind (run row27686Orientation.signs 32 0x98b696a5a685957498a395a397838573a653635287a196a185715471537187418621a94096b861a5a67598a382a3a983987352738173a073a653763287a175a1a471a3718621))).map Grid.toRows)
private def box27686_22_gram342_run0 : Option (Grid 12) := box27686_22_gram342_run0Rows.map Grid.ofRows
private theorem box27686_22_gram342_run0_eq : (box27686_22_gram341_left.bind (run row27686Orientation.signs 32 0x98b696a5a685957498a395a397838573a653635287a196a185715471537187418621a94096b861a5a67598a382a3a983987352738173a073a653763287a175a1a471a3718621)) = box27686_22_gram342_run0 := by decide +kernel

private def box27686_22_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram342_run0.bind (run row27686Orientation.signs 3 0x98b696a5a685))).map Grid.toRows)
private def box27686_22_gram342_run32 : Option (Grid 12) := box27686_22_gram342_run32Rows.map Grid.ofRows
private theorem box27686_22_gram342_run32_eq : (box27686_22_gram342_run0.bind (run row27686Orientation.signs 3 0x98b696a5a685)) = box27686_22_gram342_run32 := by decide +kernel

private theorem box27686_22_gram342_run : box27686_22_gram341_left.bind (run row27686Orientation.signs 35 0x98b696a5a685957498a395a397838573a653635287a196a185715471537187418621a94096b861a5a67598a382a3a983987352738173a073a653763287a175a1a471a3718621) = box27686_22_gram342_run32 :=
  run_from_eq row27686Orientation.signs 32 3 0x98b696a5a685957498a395a397838573a653635287a196a185715471537187418621a94096b861a5a67598a382a3a983987352738173a073a653763287a175a1a471a3718621 box27686_22_gram342_run0_eq (box27686_22_gram342_run32_eq)

def box27686_22_gram342 : Tree 12 := .close 35 0x98b696a5a685957498a395a397838573a653635287a196a185715471537187418621a94096b861a5a67598a382a3a983987352738173a073a653763287a175a1a471a3718621
private theorem box27686_22_gram342_checked : box27686_22_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram341_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram342_run (by decide +kernel)

private def box27686_22_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram341_right.bind (run row27686Orientation.signs 32 0xa1656174a654765476a3a6936493549396839873a953649295626352763287a196a14231a621632161906450a940321086b996b864a561a592a390a39873a273527381735073a65395436352605296a1547153719741a04150418621a94091402130321061a5a67587a382a390a3a983a2735273817321735073a653635287a175a154a1a471a371a04121303210))).map Grid.toRows)
private def box27686_22_gram343_run0 : Option (Grid 12) := box27686_22_gram343_run0Rows.map Grid.ofRows
private theorem box27686_22_gram343_run0_eq : (box27686_22_gram341_right.bind (run row27686Orientation.signs 32 0xa1656174a654765476a3a6936493549396839873a953649295626352763287a196a14231a621632161906450a940321086b996b864a561a592a390a39873a273527381735073a65395436352605296a1547153719741a04150418621a94091402130321061a5a67587a382a390a3a983a2735273817321735073a653635287a175a154a1a471a371a04121303210)) = box27686_22_gram343_run0 := by decide +kernel

private def box27686_22_gram343_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram343_run0.bind (run row27686Orientation.signs 32 0xa1656174a654765476a3a6936493549396839873a953649295626352763287a196a14231a621632161906450a940321086b996b864a561a592a390a39873a273527381735073a653954363526052))).map Grid.toRows)
private def box27686_22_gram343_run32 : Option (Grid 12) := box27686_22_gram343_run32Rows.map Grid.ofRows
private theorem box27686_22_gram343_run32_eq : (box27686_22_gram343_run0.bind (run row27686Orientation.signs 32 0xa1656174a654765476a3a6936493549396839873a953649295626352763287a196a14231a621632161906450a940321086b996b864a561a592a390a39873a273527381735073a653954363526052)) = box27686_22_gram343_run32 := by decide +kernel

private def box27686_22_gram343_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram343_run32.bind (run row27686Orientation.signs 7 0xa1656174a654765476a3a6936493))).map Grid.toRows)
private def box27686_22_gram343_run64 : Option (Grid 12) := box27686_22_gram343_run64Rows.map Grid.ofRows
private theorem box27686_22_gram343_run64_eq : (box27686_22_gram343_run32.bind (run row27686Orientation.signs 7 0xa1656174a654765476a3a6936493)) = box27686_22_gram343_run64 := by decide +kernel

private theorem box27686_22_gram343_run : box27686_22_gram341_right.bind (run row27686Orientation.signs 71 0xa1656174a654765476a3a6936493549396839873a953649295626352763287a196a14231a621632161906450a940321086b996b864a561a592a390a39873a273527381735073a65395436352605296a1547153719741a04150418621a94091402130321061a5a67587a382a390a3a983a2735273817321735073a653635287a175a154a1a471a371a04121303210) = box27686_22_gram343_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0xa1656174a654765476a3a6936493549396839873a953649295626352763287a196a14231a621632161906450a940321086b996b864a561a592a390a39873a273527381735073a65395436352605296a1547153719741a04150418621a94091402130321061a5a67587a382a390a3a983a2735273817321735073a653635287a175a154a1a471a371a04121303210 box27686_22_gram343_run0_eq (run_from_eq row27686Orientation.signs 32 7 0xa1656174a654765476a3a6936493549396839873a953649295626352763287a196a14231a621632161906450a940321086b996b864a561a592a390a39873a273527381735073a653954363526052 box27686_22_gram343_run32_eq (box27686_22_gram343_run64_eq))

def box27686_22_gram343 : Tree 12 := .close 71 0xa1656174a654765476a3a6936493549396839873a953649295626352763287a196a14231a621632161906450a940321086b996b864a561a592a390a39873a273527381735073a65395436352605296a1547153719741a04150418621a94091402130321061a5a67587a382a390a3a983a2735273817321735073a653635287a175a154a1a471a371a04121303210
private theorem box27686_22_gram343_checked : box27686_22_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram341_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram343_run (by decide +kernel)

def box27686_22_gram341 : Tree 12 := .split 63 0x527321736352321082a3a27352732173213032102130321082738173217387412130321081732173874121303210849321736152a9409840213063203210849352738173217380736052847153719741a0415041983140312130321087a375a38473527321739143a07287a175a1a4715471a37153714371703121303210 1 10 (105357406632722) box27686_22_gram342 box27686_22_gram343
private theorem box27686_22_gram341_checked : box27686_22_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram339_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram341_run box27686_22_gram341_left_eq box27686_22_gram341_right_eq box27686_22_gram342_checked box27686_22_gram343_checked

def box27686_22_gram339 : Tree 12 := .split 18 0x213032102173213032102173914021303210217340312130321075a32173a37143713270 1 7 (-82539853424831) box27686_22_gram340 box27686_22_gram341
private theorem box27686_22_gram339_checked : box27686_22_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram338_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram339_run box27686_22_gram339_left_eq box27686_22_gram339_right_eq box27686_22_gram340_checked box27686_22_gram341_checked

private def box27686_22_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram338_right.bind (run row27686Orientation.signs 2 0x21732130))).map Grid.toRows)
private def box27686_22_gram344_run0 : Option (Grid 12) := box27686_22_gram344_run0Rows.map Grid.ofRows
private theorem box27686_22_gram344_run0_eq : (box27686_22_gram338_right.bind (run row27686Orientation.signs 2 0x21732130)) = box27686_22_gram344_run0 := by decide +kernel

private theorem box27686_22_gram344_run : box27686_22_gram338_right.bind (run row27686Orientation.signs 2 0x21732130) = box27686_22_gram344_run0 :=
  box27686_22_gram344_run0_eq

private def box27686_22_gram344_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram344_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram344_left : Option (Grid 12) := box27686_22_gram344_leftRows.map Grid.ofRows
private theorem box27686_22_gram344_left_eq : splitChild? row27686Orientation.signs box27686_22_gram344_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram344_left := by decide +kernel

private def box27686_22_gram344_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram344_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram344_right : Option (Grid 12) := box27686_22_gram344_rightRows.map Grid.ofRows
private theorem box27686_22_gram344_right_eq : splitChild? row27686Orientation.signs box27686_22_gram344_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram344_right := by decide +kernel

private def box27686_22_gram345_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram344_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b7813270b398b198b794b1939783987387a19731b398917497839873817387a187419731917484939783817387a1874198408493817384715371981087a384738073914387a175a1a37143717031))).map Grid.toRows)
private def box27686_22_gram345_run0 : Option (Grid 12) := box27686_22_gram345_run0Rows.map Grid.ofRows
private theorem box27686_22_gram345_run0_eq : (box27686_22_gram344_left.bind (run row27686Orientation.signs 32 0x52b6b573b2735273b753b7813270b398b198b794b1939783987387a19731b398917497839873817387a187419731917484939783817387a1874198408493817384715371981087a384738073914387a175a1a37143717031)) = box27686_22_gram345_run0 := by decide +kernel

private def box27686_22_gram345_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram345_run0.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b753b7813270b398b198b794b1939783))).map Grid.toRows)
private def box27686_22_gram345_run32 : Option (Grid 12) := box27686_22_gram345_run32Rows.map Grid.ofRows
private theorem box27686_22_gram345_run32_eq : (box27686_22_gram345_run0.bind (run row27686Orientation.signs 12 0x52b6b573b2735273b753b7813270b398b198b794b1939783)) = box27686_22_gram345_run32 := by decide +kernel

private theorem box27686_22_gram345_run : box27686_22_gram344_left.bind (run row27686Orientation.signs 44 0x52b6b573b2735273b753b7813270b398b198b794b1939783987387a19731b398917497839873817387a187419731917484939783817387a1874198408493817384715371981087a384738073914387a175a1a37143717031) = box27686_22_gram345_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b573b2735273b753b7813270b398b198b794b1939783987387a19731b398917497839873817387a187419731917484939783817387a1874198408493817384715371981087a384738073914387a175a1a37143717031 box27686_22_gram345_run0_eq (box27686_22_gram345_run32_eq)

def box27686_22_gram345 : Tree 12 := .close 44 0x52b6b573b2735273b753b7813270b398b198b794b1939783987387a19731b398917497839873817387a187419731917484939783817387a1874198408493817384715371981087a384738073914387a175a1a37143717031
private theorem box27686_22_gram345_checked : box27686_22_gram345.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram344_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram345_run (by decide +kernel)

private def box27686_22_gram346_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram344_right.bind (run row27686Orientation.signs 32 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a1809184718741984021303210917497835273917381732173807387a187412130321097838173217387a184718741213032108173217387a184718741213032108173217387a1847187412130632032108493a98381732173605287a184715031984052738173807384715471537140312130321087a375a3849384732173a07387a175a1a471a3714371703121303210))).map Grid.toRows)
private def box27686_22_gram346_run0 : Option (Grid 12) := box27686_22_gram346_run0Rows.map Grid.ofRows
private theorem box27686_22_gram346_run0_eq : (box27686_22_gram344_right.bind (run row27686Orientation.signs 32 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a1809184718741984021303210917497835273917381732173807387a187412130321097838173217387a184718741213032108173217387a184718741213032108173217387a1847187412130632032108493a98381732173605287a184715031984052738173807384715471537140312130321087a375a3849384732173a07387a175a1a471a3714371703121303210)) = box27686_22_gram346_run0 := by decide +kernel

private def box27686_22_gram346_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram346_run0.bind (run row27686Orientation.signs 32 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a1809184718741984021303210917497835273917381732173807387a187412130321097838173217387a184718741213032108173217387a184718741213032108173217387a184718741213063203210))).map Grid.toRows)
private def box27686_22_gram346_run32 : Option (Grid 12) := box27686_22_gram346_run32Rows.map Grid.ofRows
private theorem box27686_22_gram346_run32_eq : (box27686_22_gram346_run0.bind (run row27686Orientation.signs 32 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a1809184718741984021303210917497835273917381732173807387a187412130321097838173217387a184718741213032108173217387a184718741213032108173217387a184718741213063203210)) = box27686_22_gram346_run32 := by decide +kernel

private def box27686_22_gram346_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram346_run32.bind (run row27686Orientation.signs 32 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a180918471874198402130321091749783))).map Grid.toRows)
private def box27686_22_gram346_run64 : Option (Grid 12) := box27686_22_gram346_run64Rows.map Grid.ofRows
private theorem box27686_22_gram346_run64_eq : (box27686_22_gram346_run32.bind (run row27686Orientation.signs 32 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a180918471874198402130321091749783)) = box27686_22_gram346_run64 := by decide +kernel

private def box27686_22_gram346_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram346_run64.bind (run row27686Orientation.signs 32 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a653))).map Grid.toRows)
private def box27686_22_gram346_run96 : Option (Grid 12) := box27686_22_gram346_run96Rows.map Grid.ofRows
private theorem box27686_22_gram346_run96_eq : (box27686_22_gram346_run64.bind (run row27686Orientation.signs 32 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a653)) = box27686_22_gram346_run96 := by decide +kernel

private def box27686_22_gram346_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram346_run96.bind (run row27686Orientation.signs 10 0x9653964364926472637295627691967197314231))).map Grid.toRows)
private def box27686_22_gram346_run128 : Option (Grid 12) := box27686_22_gram346_run128Rows.map Grid.ofRows
private theorem box27686_22_gram346_run128_eq : (box27686_22_gram346_run96.bind (run row27686Orientation.signs 10 0x9653964364926472637295627691967197314231)) = box27686_22_gram346_run128 := by decide +kernel

private theorem box27686_22_gram346_run : box27686_22_gram344_right.bind (run row27686Orientation.signs 138 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a1809184718741984021303210917497835273917381732173807387a187412130321097838173217387a184718741213032108173217387a184718741213032108173217387a1847187412130632032108493a98381732173605287a184715031984052738173807384715471537140312130321087a375a3849384732173a07387a175a1a471a3714371703121303210) = box27686_22_gram346_run128 :=
  run_from_eq row27686Orientation.signs 32 106 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a1809184718741984021303210917497835273917381732173807387a187412130321097838173217387a184718741213032108173217387a184718741213032108173217387a1847187412130632032108493a98381732173605287a184715031984052738173807384715471537140312130321087a375a3849384732173a07387a175a1a471a3714371703121303210 box27686_22_gram346_run0_eq (run_from_eq row27686Orientation.signs 32 74 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a1809184718741984021303210917497835273917381732173807387a187412130321097838173217387a184718741213032108173217387a184718741213032108173217387a184718741213063203210 box27686_22_gram346_run32_eq (run_from_eq row27686Orientation.signs 32 42 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a180918471874198402130321091749783 box27686_22_gram346_run64_eq (run_from_eq row27686Orientation.signs 32 10 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a653 box27686_22_gram346_run96_eq (box27686_22_gram346_run128_eq))))

def box27686_22_gram346 : Tree 12 := .close 138 0x965396436492647263729562769196719731423163b996b8b398619761a595749174a69397839283827352739173763287a187419731862198402130321063b996b8b39861a5917497838273817321738073a6537653635287a18091847187418621a94098402130321061a5917497839083827352739173817321738073a653635287a1809184718741984021303210917497835273917381732173807387a187412130321097838173217387a184718741213032108173217387a184718741213032108173217387a1847187412130632032108493a98381732173605287a184715031984052738173807384715471537140312130321087a375a3849384732173a07387a175a1a471a3714371703121303210
private theorem box27686_22_gram346_checked : box27686_22_gram346.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram344_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram346_run (by decide +kernel)

def box27686_22_gram344 : Tree 12 := .split 2 0x21732130 1 7 (-82539853424831) box27686_22_gram345 box27686_22_gram346
private theorem box27686_22_gram344_checked : box27686_22_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram338_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram344_run box27686_22_gram344_left_eq box27686_22_gram344_right_eq box27686_22_gram345_checked box27686_22_gram346_checked

def box27686_22_gram338 : Tree 12 := .split 10 0x9230a93198319531327087a39143a37143717031 3 7 (-17129694464417) box27686_22_gram339 box27686_22_gram344
private theorem box27686_22_gram338_checked : box27686_22_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram332_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram338_run box27686_22_gram338_left_eq box27686_22_gram338_right_eq box27686_22_gram339_checked box27686_22_gram344_checked

def box27686_22_gram332 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-93948630028777) box27686_22_gram333 box27686_22_gram338
private theorem box27686_22_gram332_checked : box27686_22_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram326_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram332_run box27686_22_gram332_left_eq box27686_22_gram332_right_eq box27686_22_gram333_checked box27686_22_gram338_checked

def box27686_22_gram326 : Tree 12 := .split 0 0x0 1 10 (93948630028776) box27686_22_gram327 box27686_22_gram332
theorem box27686_22_gram326_checked : box27686_22_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram325_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram326_run box27686_22_gram326_left_eq box27686_22_gram326_right_eq box27686_22_gram327_checked box27686_22_gram332_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
