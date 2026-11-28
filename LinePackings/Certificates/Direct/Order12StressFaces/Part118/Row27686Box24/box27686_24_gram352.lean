module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box24.Bounds

/-! # Gram checks for row 27686 on coherence interval 24

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_24_gram352_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram342_right.bind (run row27686Orientation.signs 6 0x9230327087a3a471a3717031))).map Grid.toRows)
private def box27686_24_gram352_run0 : Option (Grid 12) := box27686_24_gram352_run0Rows.map Grid.ofRows
private theorem box27686_24_gram352_run0_eq : (box27686_24_gram342_right.bind (run row27686Orientation.signs 6 0x9230327087a3a471a3717031)) = box27686_24_gram352_run0 := by decide +kernel

private theorem box27686_24_gram352_run : box27686_24_gram342_right.bind (run row27686Orientation.signs 6 0x9230327087a3a471a3717031) = box27686_24_gram352_run0 :=
  box27686_24_gram352_run0_eq

private def box27686_24_gram352_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram352_run0 0 0 1 10 (94769787918475) false).map Grid.toRows)
private def box27686_24_gram352_left : Option (Grid 12) := box27686_24_gram352_leftRows.map Grid.ofRows
private theorem box27686_24_gram352_left_eq : splitChild? row27686Orientation.signs box27686_24_gram352_run0 0 0 1 10 (94769787918475) false = box27686_24_gram352_left := by decide +kernel

private def box27686_24_gram352_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram352_run0 0 0 1 10 (94769787918475) true).map Grid.toRows)
private def box27686_24_gram352_right : Option (Grid 12) := box27686_24_gram352_rightRows.map Grid.ofRows
private theorem box27686_24_gram352_right_eq : splitChild? row27686Orientation.signs box27686_24_gram352_run0 0 0 1 10 (94769787918475) true = box27686_24_gram352_right := by decide +kernel

private def box27686_24_gram353_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram352_left.bind (run row27686Orientation.signs 32 0x9174978391738173217387a1817387a18741817387a1b193b083817387a18741b39870949873817387a187419731917484939783817387a197414031984084938173807398539543914387a185718471537143719541504184a74375817387a175a154a1a471))).map Grid.toRows)
private def box27686_24_gram353_run0 : Option (Grid 12) := box27686_24_gram353_run0Rows.map Grid.ofRows
private theorem box27686_24_gram353_run0_eq : (box27686_24_gram352_left.bind (run row27686Orientation.signs 32 0x9174978391738173217387a1817387a18741817387a1b193b083817387a18741b39870949873817387a187419731917484939783817387a197414031984084938173807398539543914387a185718471537143719541504184a74375817387a175a154a1a471)) = box27686_24_gram353_run0 := by decide +kernel

private def box27686_24_gram353_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram353_run0.bind (run row27686Orientation.signs 19 0x9174978391738173217387a1817387a18741817387a1b193b083817387a18741b39870949873))).map Grid.toRows)
private def box27686_24_gram353_run32 : Option (Grid 12) := box27686_24_gram353_run32Rows.map Grid.ofRows
private theorem box27686_24_gram353_run32_eq : (box27686_24_gram353_run0.bind (run row27686Orientation.signs 19 0x9174978391738173217387a1817387a18741817387a1b193b083817387a18741b39870949873)) = box27686_24_gram353_run32 := by decide +kernel

private theorem box27686_24_gram353_run : box27686_24_gram352_left.bind (run row27686Orientation.signs 51 0x9174978391738173217387a1817387a18741817387a1b193b083817387a18741b39870949873817387a187419731917484939783817387a197414031984084938173807398539543914387a185718471537143719541504184a74375817387a175a154a1a471) = box27686_24_gram353_run32 :=
  run_from_eq row27686Orientation.signs 32 19 0x9174978391738173217387a1817387a18741817387a1b193b083817387a18741b39870949873817387a187419731917484939783817387a197414031984084938173807398539543914387a185718471537143719541504184a74375817387a175a154a1a471 box27686_24_gram353_run0_eq (box27686_24_gram353_run32_eq)

private def box27686_24_gram353_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram353_run32 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram353_left : Option (Grid 12) := box27686_24_gram353_leftRows.map Grid.ofRows
private theorem box27686_24_gram353_left_eq : splitChild? row27686Orientation.signs box27686_24_gram353_run32 0 0 3 7 (-16201502563272) false = box27686_24_gram353_left := by decide +kernel

private def box27686_24_gram353_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram353_run32 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram353_right : Option (Grid 12) := box27686_24_gram353_rightRows.map Grid.ofRows
private theorem box27686_24_gram353_right_eq : splitChild? row27686Orientation.signs box27686_24_gram353_run32 0 0 3 7 (-16201502563272) true = box27686_24_gram353_right := by decide +kernel

private def box27686_24_gram354_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram353_left.bind (run row27686Orientation.signs 32 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b573b27382739173817321738073703287a143918091b781b4814281847187419731403182703270823021303210b398b1984287b7947094b184917484939783908398738273917381732173807387a180914281847153714371874197317031327082302130))).map Grid.toRows)
private def box27686_24_gram354_run0 : Option (Grid 12) := box27686_24_gram354_run0Rows.map Grid.ofRows
private theorem box27686_24_gram354_run0_eq : (box27686_24_gram353_left.bind (run row27686Orientation.signs 32 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b573b27382739173817321738073703287a143918091b781b4814281847187419731403182703270823021303210b398b1984287b7947094b184917484939783908398738273917381732173807387a180914281847153714371874197317031327082302130)) = box27686_24_gram354_run0 := by decide +kernel

private def box27686_24_gram354_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram354_run0.bind (run row27686Orientation.signs 32 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b573b27382739173817321738073703287a143918091b781b481428184718741973140318270))).map Grid.toRows)
private def box27686_24_gram354_run32 : Option (Grid 12) := box27686_24_gram354_run32Rows.map Grid.ofRows
private theorem box27686_24_gram354_run32_eq : (box27686_24_gram354_run0.bind (run row27686Orientation.signs 32 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b573b27382739173817321738073703287a143918091b781b481428184718741973140318270)) = box27686_24_gram354_run32 := by decide +kernel

private def box27686_24_gram354_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram354_run32.bind (run row27686Orientation.signs 32 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398))).map Grid.toRows)
private def box27686_24_gram354_run64 : Option (Grid 12) := box27686_24_gram354_run64Rows.map Grid.ofRows
private theorem box27686_24_gram354_run64_eq : (box27686_24_gram354_run32.bind (run row27686Orientation.signs 32 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398)) = box27686_24_gram354_run64 := by decide +kernel

private def box27686_24_gram354_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram354_run64.bind (run row27686Orientation.signs 4 0x753275a153713270))).map Grid.toRows)
private def box27686_24_gram354_run96 : Option (Grid 12) := box27686_24_gram354_run96Rows.map Grid.ofRows
private theorem box27686_24_gram354_run96_eq : (box27686_24_gram354_run64.bind (run row27686Orientation.signs 4 0x753275a153713270)) = box27686_24_gram354_run96 := by decide +kernel

private theorem box27686_24_gram354_run : box27686_24_gram353_left.bind (run row27686Orientation.signs 100 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b573b27382739173817321738073703287a143918091b781b4814281847187419731403182703270823021303210b398b1984287b7947094b184917484939783908398738273917381732173807387a180914281847153714371874197317031327082302130) = box27686_24_gram354_run96 :=
  run_from_eq row27686Orientation.signs 32 68 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b573b27382739173817321738073703287a143918091b781b4814281847187419731403182703270823021303210b398b1984287b7947094b184917484939783908398738273917381732173807387a180914281847153714371874197317031327082302130 box27686_24_gram354_run0_eq (run_from_eq row27686Orientation.signs 32 36 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b573b27382739173817321738073703287a143918091b781b481428184718741973140318270 box27686_24_gram354_run32_eq (run_from_eq row27686Orientation.signs 32 4 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398 box27686_24_gram354_run64_eq (box27686_24_gram354_run96_eq)))

def box27686_24_gram354 : Tree 12 := .close 100 0x753275a153713270752050a952b6b2657094b284718484939783b573957382735273703287a195a175a14391a091a981b7814281a9718471537187419731b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b573b27382739173817321738073703287a143918091b781b4814281847187419731403182703270823021303210b398b1984287b7947094b184917484939783908398738273917381732173807387a180914281847153714371874197317031327082302130
private theorem box27686_24_gram354_checked : box27686_24_gram354.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram353_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram354_run (by decide +kernel)

private def box27686_24_gram355_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram353_right.bind (run row27686Orientation.signs 12 0x93a8a3989873a981a971a371973171949174978391738173))).map Grid.toRows)
private def box27686_24_gram355_run0 : Option (Grid 12) := box27686_24_gram355_run0Rows.map Grid.ofRows
private theorem box27686_24_gram355_run0_eq : (box27686_24_gram353_right.bind (run row27686Orientation.signs 12 0x93a8a3989873a981a971a371973171949174978391738173)) = box27686_24_gram355_run0 := by decide +kernel

private theorem box27686_24_gram355_run : box27686_24_gram353_right.bind (run row27686Orientation.signs 12 0x93a8a3989873a981a971a371973171949174978391738173) = box27686_24_gram355_run0 :=
  box27686_24_gram355_run0_eq

def box27686_24_gram355 : Tree 12 := .close 12 0x93a8a3989873a981a971a371973171949174978391738173
private theorem box27686_24_gram355_checked : box27686_24_gram355.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram353_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram355_run (by decide +kernel)

def box27686_24_gram353 : Tree 12 := .split 51 0x9174978391738173217387a1817387a18741817387a1b193b083817387a18741b39870949873817387a187419731917484939783817387a197414031984084938173807398539543914387a185718471537143719541504184a74375817387a175a154a1a471 3 7 (-16201502563272) box27686_24_gram354 box27686_24_gram355
private theorem box27686_24_gram353_checked : box27686_24_gram353.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram352_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram353_run box27686_24_gram353_left_eq box27686_24_gram353_right_eq box27686_24_gram354_checked box27686_24_gram355_checked

private def box27686_24_gram356_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram352_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941))).map Grid.toRows)
private def box27686_24_gram356_run0 : Option (Grid 12) := box27686_24_gram356_run0Rows.map Grid.ofRows
private theorem box27686_24_gram356_run0_eq : (box27686_24_gram352_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941)) = box27686_24_gram356_run0 := by decide +kernel

private theorem box27686_24_gram356_run : box27686_24_gram352_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a941) = box27686_24_gram356_run0 :=
  box27686_24_gram356_run0_eq

private def box27686_24_gram356_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram356_run0 0 0 3 7 (-16201502563272) false).map Grid.toRows)
private def box27686_24_gram356_left : Option (Grid 12) := box27686_24_gram356_leftRows.map Grid.ofRows
private theorem box27686_24_gram356_left_eq : splitChild? row27686Orientation.signs box27686_24_gram356_run0 0 0 3 7 (-16201502563272) false = box27686_24_gram356_left := by decide +kernel

private def box27686_24_gram356_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram356_run0 0 0 3 7 (-16201502563272) true).map Grid.toRows)
private def box27686_24_gram356_right : Option (Grid 12) := box27686_24_gram356_rightRows.map Grid.ofRows
private theorem box27686_24_gram356_right_eq : splitChild? row27686Orientation.signs box27686_24_gram356_run0 0 0 3 7 (-16201502563272) true = box27686_24_gram356_right := by decide +kernel

private def box27686_24_gram357_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram356_left.bind (run row27686Orientation.signs 5 0x91404031327087a34371))).map Grid.toRows)
private def box27686_24_gram357_run0 : Option (Grid 12) := box27686_24_gram357_run0Rows.map Grid.ofRows
private theorem box27686_24_gram357_run0_eq : (box27686_24_gram356_left.bind (run row27686Orientation.signs 5 0x91404031327087a34371)) = box27686_24_gram357_run0 := by decide +kernel

private theorem box27686_24_gram357_run : box27686_24_gram356_left.bind (run row27686Orientation.signs 5 0x91404031327087a34371) = box27686_24_gram357_run0 :=
  box27686_24_gram357_run0_eq

private def box27686_24_gram357_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram357_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram357_left : Option (Grid 12) := box27686_24_gram357_leftRows.map Grid.ofRows
private theorem box27686_24_gram357_left_eq : splitChild? row27686Orientation.signs box27686_24_gram357_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram357_left := by decide +kernel

private def box27686_24_gram357_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram357_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram357_right : Option (Grid 12) := box27686_24_gram357_rightRows.map Grid.ofRows
private theorem box27686_24_gram357_right_eq : splitChild? row27686Orientation.signs box27686_24_gram357_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram357_right := by decide +kernel

private def box27686_24_gram358_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram357_left.bind (run row27686Orientation.signs 32 0x7052753252b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1b781b398b1989873817387a18741817387a184718741b794b1939783817387a18741b3989873817387a18471874197408493987381739741874150419840914090a38493a98352738173809198718471547153719741a04140313270a94087a38493a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram358_run0 : Option (Grid 12) := box27686_24_gram358_run0Rows.map Grid.ofRows
private theorem box27686_24_gram358_run0_eq : (box27686_24_gram357_left.bind (run row27686Orientation.signs 32 0x7052753252b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1b781b398b1989873817387a18741817387a184718741b794b1939783817387a18741b3989873817387a18471874197408493987381739741874150419840914090a38493a98352738173809198718471547153719741a04140313270a94087a38493a073914375a1a471a37143717031)) = box27686_24_gram358_run0 := by decide +kernel

private def box27686_24_gram358_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram358_run0.bind (run row27686Orientation.signs 32 0x7052753252b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1b781b398b1989873817387a18741817387a184718741b794b1939783817387a18741b3989873817387a1847187419740))).map Grid.toRows)
private def box27686_24_gram358_run32 : Option (Grid 12) := box27686_24_gram358_run32Rows.map Grid.ofRows
private theorem box27686_24_gram358_run32_eq : (box27686_24_gram358_run0.bind (run row27686Orientation.signs 32 0x7052753252b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1b781b398b1989873817387a18741817387a184718741b794b1939783817387a18741b3989873817387a1847187419740)) = box27686_24_gram358_run32 := by decide +kernel

private def box27686_24_gram358_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram358_run32.bind (run row27686Orientation.signs 10 0x7052753252b6b265b573b273b753b7818741b398))).map Grid.toRows)
private def box27686_24_gram358_run64 : Option (Grid 12) := box27686_24_gram358_run64Rows.map Grid.ofRows
private theorem box27686_24_gram358_run64_eq : (box27686_24_gram358_run32.bind (run row27686Orientation.signs 10 0x7052753252b6b265b573b273b753b7818741b398)) = box27686_24_gram358_run64 := by decide +kernel

private theorem box27686_24_gram358_run : box27686_24_gram357_left.bind (run row27686Orientation.signs 74 0x7052753252b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1b781b398b1989873817387a18741817387a184718741b794b1939783817387a18741b3989873817387a18471874197408493987381739741874150419840914090a38493a98352738173809198718471547153719741a04140313270a94087a38493a073914375a1a471a37143717031) = box27686_24_gram358_run64 :=
  run_from_eq row27686Orientation.signs 32 42 0x7052753252b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1b781b398b1989873817387a18741817387a184718741b794b1939783817387a18741b3989873817387a18471874197408493987381739741874150419840914090a38493a98352738173809198718471547153719741a04140313270a94087a38493a073914375a1a471a37143717031 box27686_24_gram358_run0_eq (run_from_eq row27686Orientation.signs 32 10 0x7052753252b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1b781b398b1989873817387a18741817387a184718741b794b1939783817387a18741b3989873817387a1847187419740 box27686_24_gram358_run32_eq (box27686_24_gram358_run64_eq))

def box27686_24_gram358 : Tree 12 := .close 74 0x7052753252b6b265b573b273b753b7818741b398b198b794917497839873b573817387a1b781b398b1989873817387a18741817387a184718741b794b1939783817387a18741b3989873817387a18471874197408493987381739741874150419840914090a38493a98352738173809198718471547153719741a04140313270a94087a38493a073914375a1a471a37143717031
private theorem box27686_24_gram358_checked : box27686_24_gram358.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram357_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram358_run (by decide +kernel)

private def box27686_24_gram359_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram357_right.bind (run row27686Orientation.signs 32 0x63525273321021732130321081732173874121303210213063203210849321736052984021303210849352732173807350739853954385718471537140312130321087a375a3847321739143a07287a175a1a471a371437170312130))).map Grid.toRows)
private def box27686_24_gram359_run0 : Option (Grid 12) := box27686_24_gram359_run0Rows.map Grid.ofRows
private theorem box27686_24_gram359_run0_eq : (box27686_24_gram357_right.bind (run row27686Orientation.signs 32 0x63525273321021732130321081732173874121303210213063203210849321736052984021303210849352732173807350739853954385718471537140312130321087a375a3847321739143a07287a175a1a471a371437170312130)) = box27686_24_gram359_run0 := by decide +kernel

private def box27686_24_gram359_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram359_run0.bind (run row27686Orientation.signs 14 0x63525273321021732130321081732173874121303210213063203210))).map Grid.toRows)
private def box27686_24_gram359_run32 : Option (Grid 12) := box27686_24_gram359_run32Rows.map Grid.ofRows
private theorem box27686_24_gram359_run32_eq : (box27686_24_gram359_run0.bind (run row27686Orientation.signs 14 0x63525273321021732130321081732173874121303210213063203210)) = box27686_24_gram359_run32 := by decide +kernel

private theorem box27686_24_gram359_run : box27686_24_gram357_right.bind (run row27686Orientation.signs 46 0x63525273321021732130321081732173874121303210213063203210849321736052984021303210849352732173807350739853954385718471537140312130321087a375a3847321739143a07287a175a1a471a371437170312130) = box27686_24_gram359_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x63525273321021732130321081732173874121303210213063203210849321736052984021303210849352732173807350739853954385718471537140312130321087a375a3847321739143a07287a175a1a471a371437170312130 box27686_24_gram359_run0_eq (box27686_24_gram359_run32_eq)

private def box27686_24_gram359_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram359_run32 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram359_left : Option (Grid 12) := box27686_24_gram359_leftRows.map Grid.ofRows
private theorem box27686_24_gram359_left_eq : splitChild? row27686Orientation.signs box27686_24_gram359_run32 0 0 1 10 (106133392324145) false = box27686_24_gram359_left := by decide +kernel

private def box27686_24_gram359_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram359_run32 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram359_right : Option (Grid 12) := box27686_24_gram359_rightRows.map Grid.ofRows
private theorem box27686_24_gram359_right_eq : splitChild? row27686Orientation.signs box27686_24_gram359_run32 0 0 1 10 (106133392324145) true = box27686_24_gram359_right := by decide +kernel

private def box27686_24_gram360_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram359_left.bind (run row27686Orientation.signs 32 0xa691a6819681a651862186b961a996b861a5917498a39783987382738173a653635287a196a15371974187418621a9409140213061a5a67582a3a983a273827352738173a653763287a175a184a1a471a371a041))).map Grid.toRows)
private def box27686_24_gram360_run0 : Option (Grid 12) := box27686_24_gram360_run0Rows.map Grid.ofRows
private theorem box27686_24_gram360_run0_eq : (box27686_24_gram359_left.bind (run row27686Orientation.signs 32 0xa691a6819681a651862186b961a996b861a5917498a39783987382738173a653635287a196a15371974187418621a9409140213061a5a67582a3a983a273827352738173a653763287a175a184a1a471a371a041)) = box27686_24_gram360_run0 := by decide +kernel

private def box27686_24_gram360_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram360_run0.bind (run row27686Orientation.signs 10 0xa691a6819681a651862186b961a996b861a59174))).map Grid.toRows)
private def box27686_24_gram360_run32 : Option (Grid 12) := box27686_24_gram360_run32Rows.map Grid.ofRows
private theorem box27686_24_gram360_run32_eq : (box27686_24_gram360_run0.bind (run row27686Orientation.signs 10 0xa691a6819681a651862186b961a996b861a59174)) = box27686_24_gram360_run32 := by decide +kernel

private theorem box27686_24_gram360_run : box27686_24_gram359_left.bind (run row27686Orientation.signs 42 0xa691a6819681a651862186b961a996b861a5917498a39783987382738173a653635287a196a15371974187418621a9409140213061a5a67582a3a983a273827352738173a653763287a175a184a1a471a371a041) = box27686_24_gram360_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0xa691a6819681a651862186b961a996b861a5917498a39783987382738173a653635287a196a15371974187418621a9409140213061a5a67582a3a983a273827352738173a653763287a175a184a1a471a371a041 box27686_24_gram360_run0_eq (box27686_24_gram360_run32_eq)

def box27686_24_gram360 : Tree 12 := .close 42 0xa691a6819681a651862186b961a996b861a5917498a39783987382738173a653635287a196a15371974187418621a9409140213061a5a67582a3a983a273827352738173a653763287a175a184a1a471a371a041
private theorem box27686_24_gram360_checked : box27686_24_gram360.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram359_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram360_run (by decide +kernel)

private def box27686_24_gram361_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram359_right.bind (run row27686Orientation.signs 32 0xa9659574a693968397539562635286b996b892a3987396a19741a62186216321a940914061a582a390a3a27352738173a653635254715371a041a9402130321087a3a98382735273217375a1a471a371a041))).map Grid.toRows)
private def box27686_24_gram361_run0 : Option (Grid 12) := box27686_24_gram361_run0Rows.map Grid.ofRows
private theorem box27686_24_gram361_run0_eq : (box27686_24_gram359_right.bind (run row27686Orientation.signs 32 0xa9659574a693968397539562635286b996b892a3987396a19741a62186216321a940914061a582a390a3a27352738173a653635254715371a041a9402130321087a3a98382735273217375a1a471a371a041)) = box27686_24_gram361_run0 := by decide +kernel

private def box27686_24_gram361_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram361_run0.bind (run row27686Orientation.signs 9 0xa9659574a693968397539562635286b996b8))).map Grid.toRows)
private def box27686_24_gram361_run32 : Option (Grid 12) := box27686_24_gram361_run32Rows.map Grid.ofRows
private theorem box27686_24_gram361_run32_eq : (box27686_24_gram361_run0.bind (run row27686Orientation.signs 9 0xa9659574a693968397539562635286b996b8)) = box27686_24_gram361_run32 := by decide +kernel

private theorem box27686_24_gram361_run : box27686_24_gram359_right.bind (run row27686Orientation.signs 41 0xa9659574a693968397539562635286b996b892a3987396a19741a62186216321a940914061a582a390a3a27352738173a653635254715371a041a9402130321087a3a98382735273217375a1a471a371a041) = box27686_24_gram361_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0xa9659574a693968397539562635286b996b892a3987396a19741a62186216321a940914061a582a390a3a27352738173a653635254715371a041a9402130321087a3a98382735273217375a1a471a371a041 box27686_24_gram361_run0_eq (box27686_24_gram361_run32_eq)

def box27686_24_gram361 : Tree 12 := .close 41 0xa9659574a693968397539562635286b996b892a3987396a19741a62186216321a940914061a582a390a3a27352738173a653635254715371a041a9402130321087a3a98382735273217375a1a471a371a041
private theorem box27686_24_gram361_checked : box27686_24_gram361.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram359_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram361_run (by decide +kernel)

def box27686_24_gram359 : Tree 12 := .split 46 0x63525273321021732130321081732173874121303210213063203210849321736052984021303210849352732173807350739853954385718471537140312130321087a375a3847321739143a07287a175a1a471a371437170312130 1 10 (106133392324145) box27686_24_gram360 box27686_24_gram361
private theorem box27686_24_gram359_checked : box27686_24_gram359.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram357_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram359_run box27686_24_gram359_left_eq box27686_24_gram359_right_eq box27686_24_gram360_checked box27686_24_gram361_checked

def box27686_24_gram357 : Tree 12 := .split 5 0x91404031327087a34371 1 7 (-83406183512807) box27686_24_gram358 box27686_24_gram359
private theorem box27686_24_gram357_checked : box27686_24_gram357.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram356_left = true :=
  Tree.checkToFrom_split_eq box27686_24_gram357_run box27686_24_gram357_left_eq box27686_24_gram357_right_eq box27686_24_gram358_checked box27686_24_gram359_checked

private def box27686_24_gram362_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram356_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_24_gram362_run0 : Option (Grid 12) := box27686_24_gram362_run0Rows.map Grid.ofRows
private theorem box27686_24_gram362_run0_eq : (box27686_24_gram356_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_24_gram362_run0 := by decide +kernel

private theorem box27686_24_gram362_run : box27686_24_gram356_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_24_gram362_run0 :=
  box27686_24_gram362_run0_eq

private def box27686_24_gram362_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram362_run0 0 0 1 7 (-83406183512807) false).map Grid.toRows)
private def box27686_24_gram362_left : Option (Grid 12) := box27686_24_gram362_leftRows.map Grid.ofRows
private theorem box27686_24_gram362_left_eq : splitChild? row27686Orientation.signs box27686_24_gram362_run0 0 0 1 7 (-83406183512807) false = box27686_24_gram362_left := by decide +kernel

private def box27686_24_gram362_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram362_run0 0 0 1 7 (-83406183512807) true).map Grid.toRows)
private def box27686_24_gram362_right : Option (Grid 12) := box27686_24_gram362_rightRows.map Grid.ofRows
private theorem box27686_24_gram362_right_eq : splitChild? row27686Orientation.signs box27686_24_gram362_run0 0 0 1 7 (-83406183512807) true = box27686_24_gram362_right := by decide +kernel

private def box27686_24_gram363_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram362_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b198b7949174b193978398739173817387a18741973191749783817387a18741817387a1847187418173874184939840981052738173807384714031327087a384739143a371537143717031))).map Grid.toRows)
private def box27686_24_gram363_run0 : Option (Grid 12) := box27686_24_gram363_run0Rows.map Grid.ofRows
private theorem box27686_24_gram363_run0_eq : (box27686_24_gram362_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b198b7949174b193978398739173817387a18741973191749783817387a18741817387a1847187418173874184939840981052738173807384714031327087a384739143a371537143717031)) = box27686_24_gram363_run0 := by decide +kernel

private def box27686_24_gram363_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram363_run0.bind (run row27686Orientation.signs 13 0x52b6b265b573b273b753b781b398b198b7949174b19397839873))).map Grid.toRows)
private def box27686_24_gram363_run32 : Option (Grid 12) := box27686_24_gram363_run32Rows.map Grid.ofRows
private theorem box27686_24_gram363_run32_eq : (box27686_24_gram363_run0.bind (run row27686Orientation.signs 13 0x52b6b265b573b273b753b781b398b198b7949174b19397839873)) = box27686_24_gram363_run32 := by decide +kernel

private theorem box27686_24_gram363_run : box27686_24_gram362_left.bind (run row27686Orientation.signs 45 0x52b6b265b573b273b753b781b398b198b7949174b193978398739173817387a18741973191749783817387a18741817387a1847187418173874184939840981052738173807384714031327087a384739143a371537143717031) = box27686_24_gram363_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x52b6b265b573b273b753b781b398b198b7949174b193978398739173817387a18741973191749783817387a18741817387a1847187418173874184939840981052738173807384714031327087a384739143a371537143717031 box27686_24_gram363_run0_eq (box27686_24_gram363_run32_eq)

def box27686_24_gram363 : Tree 12 := .close 45 0x52b6b265b573b273b753b781b398b198b7949174b193978398739173817387a18741973191749783817387a18741817387a1847187418173874184939840981052738173807384714031327087a384739143a371537143717031
private theorem box27686_24_gram363_checked : box27686_24_gram363.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram362_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram363_run (by decide +kernel)

private def box27686_24_gram364_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram362_right.bind (run row27686Orientation.signs 32 0x8173217387a184718741817387a15273817387a184718741817387a1847187413210817387a184718173217387a18741817387a1817387a18741213063203210817321736052874121303210849352732173984021303210849381732173807350739853954385718471547153714031327087a375a38473a07287a175a1a471a37143717031))).map Grid.toRows)
private def box27686_24_gram364_run0 : Option (Grid 12) := box27686_24_gram364_run0Rows.map Grid.ofRows
private theorem box27686_24_gram364_run0_eq : (box27686_24_gram362_right.bind (run row27686Orientation.signs 32 0x8173217387a184718741817387a15273817387a184718741817387a1847187413210817387a184718173217387a18741817387a1817387a18741213063203210817321736052874121303210849352732173984021303210849381732173807350739853954385718471547153714031327087a375a38473a07287a175a1a471a37143717031)) = box27686_24_gram364_run0 := by decide +kernel

private def box27686_24_gram364_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram364_run0.bind (run row27686Orientation.signs 32 0x8173217387a184718741817387a15273817387a184718741817387a1847187413210817387a184718173217387a18741817387a1817387a18741213063203210817321736052))).map Grid.toRows)
private def box27686_24_gram364_run32 : Option (Grid 12) := box27686_24_gram364_run32Rows.map Grid.ofRows
private theorem box27686_24_gram364_run32_eq : (box27686_24_gram364_run0.bind (run row27686Orientation.signs 32 0x8173217387a184718741817387a15273817387a184718741817387a1847187413210817387a184718173217387a18741817387a1817387a18741213063203210817321736052)) = box27686_24_gram364_run32 := by decide +kernel

private def box27686_24_gram364_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram364_run32.bind (run row27686Orientation.signs 3 0x8173217387a1))).map Grid.toRows)
private def box27686_24_gram364_run64 : Option (Grid 12) := box27686_24_gram364_run64Rows.map Grid.ofRows
private theorem box27686_24_gram364_run64_eq : (box27686_24_gram364_run32.bind (run row27686Orientation.signs 3 0x8173217387a1)) = box27686_24_gram364_run64 := by decide +kernel

private theorem box27686_24_gram364_run : box27686_24_gram362_right.bind (run row27686Orientation.signs 67 0x8173217387a184718741817387a15273817387a184718741817387a1847187413210817387a184718173217387a18741817387a1817387a18741213063203210817321736052874121303210849352732173984021303210849381732173807350739853954385718471547153714031327087a375a38473a07287a175a1a471a37143717031) = box27686_24_gram364_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x8173217387a184718741817387a15273817387a184718741817387a1847187413210817387a184718173217387a18741817387a1817387a18741213063203210817321736052874121303210849352732173984021303210849381732173807350739853954385718471547153714031327087a375a38473a07287a175a1a471a37143717031 box27686_24_gram364_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x8173217387a184718741817387a15273817387a184718741817387a1847187413210817387a184718173217387a18741817387a1817387a18741213063203210817321736052 box27686_24_gram364_run32_eq (box27686_24_gram364_run64_eq))

private def box27686_24_gram364_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram364_run64 0 0 1 10 (106133392324145) false).map Grid.toRows)
private def box27686_24_gram364_left : Option (Grid 12) := box27686_24_gram364_leftRows.map Grid.ofRows
private theorem box27686_24_gram364_left_eq : splitChild? row27686Orientation.signs box27686_24_gram364_run64 0 0 1 10 (106133392324145) false = box27686_24_gram364_left := by decide +kernel

private def box27686_24_gram364_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_24_gram364_run64 0 0 1 10 (106133392324145) true).map Grid.toRows)
private def box27686_24_gram364_right : Option (Grid 12) := box27686_24_gram364_rightRows.map Grid.ofRows
private theorem box27686_24_gram364_right_eq : splitChild? row27686Orientation.signs box27686_24_gram364_run64 0 0 1 10 (106133392324145) true = box27686_24_gram364_right := by decide +kernel

private def box27686_24_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram364_left.bind (run row27686Orientation.signs 32 0x98b696a5a685a97495749783987395738573a653635287a196a185a1547197318621a94061a5a6759174a9839783827352738173a073a653635287a175a1a471a371))).map Grid.toRows)
private def box27686_24_gram365_run0 : Option (Grid 12) := box27686_24_gram365_run0Rows.map Grid.ofRows
private theorem box27686_24_gram365_run0_eq : (box27686_24_gram364_left.bind (run row27686Orientation.signs 32 0x98b696a5a685a97495749783987395738573a653635287a196a185a1547197318621a94061a5a6759174a9839783827352738173a073a653635287a175a1a471a371)) = box27686_24_gram365_run0 := by decide +kernel

private def box27686_24_gram365_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram365_run0.bind (run row27686Orientation.signs 1 0x98b6))).map Grid.toRows)
private def box27686_24_gram365_run32 : Option (Grid 12) := box27686_24_gram365_run32Rows.map Grid.ofRows
private theorem box27686_24_gram365_run32_eq : (box27686_24_gram365_run0.bind (run row27686Orientation.signs 1 0x98b6)) = box27686_24_gram365_run32 := by decide +kernel

private theorem box27686_24_gram365_run : box27686_24_gram364_left.bind (run row27686Orientation.signs 33 0x98b696a5a685a97495749783987395738573a653635287a196a185a1547197318621a94061a5a6759174a9839783827352738173a073a653635287a175a1a471a371) = box27686_24_gram365_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x98b696a5a685a97495749783987395738573a653635287a196a185a1547197318621a94061a5a6759174a9839783827352738173a073a653635287a175a1a471a371 box27686_24_gram365_run0_eq (box27686_24_gram365_run32_eq)

def box27686_24_gram365 : Tree 12 := .close 33 0x98b696a5a685a97495749783987395738573a653635287a196a185a1547197318621a94061a5a6759174a9839783827352738173a073a653635287a175a1a471a371
private theorem box27686_24_gram365_checked : box27686_24_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram364_left = true :=
  Tree.checkToFrom_close_eq box27686_24_gram365_run (by decide +kernel)

private def box27686_24_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram364_right.bind (run row27686Orientation.signs 32 0x529696a5a675957492a3a693978395626352763287a196a1a94096b861a5a675917492a390a39783a27352738173a6536352763287a15471637153718741a0418621a94098402130321061a5a98382735273817321738073a653635287a175a184a1a471a3718741a041804121303210))).map Grid.toRows)
private def box27686_24_gram366_run0 : Option (Grid 12) := box27686_24_gram366_run0Rows.map Grid.ofRows
private theorem box27686_24_gram366_run0_eq : (box27686_24_gram364_right.bind (run row27686Orientation.signs 32 0x529696a5a675957492a3a693978395626352763287a196a1a94096b861a5a675917492a390a39783a27352738173a6536352763287a15471637153718741a0418621a94098402130321061a5a98382735273817321738073a653635287a175a184a1a471a3718741a041804121303210)) = box27686_24_gram366_run0 := by decide +kernel

private def box27686_24_gram366_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_24_gram366_run0.bind (run row27686Orientation.signs 24 0x529696a5a675957492a3a693978395626352763287a196a1a94096b861a5a675917492a390a39783a27352738173a653))).map Grid.toRows)
private def box27686_24_gram366_run32 : Option (Grid 12) := box27686_24_gram366_run32Rows.map Grid.ofRows
private theorem box27686_24_gram366_run32_eq : (box27686_24_gram366_run0.bind (run row27686Orientation.signs 24 0x529696a5a675957492a3a693978395626352763287a196a1a94096b861a5a675917492a390a39783a27352738173a653)) = box27686_24_gram366_run32 := by decide +kernel

private theorem box27686_24_gram366_run : box27686_24_gram364_right.bind (run row27686Orientation.signs 56 0x529696a5a675957492a3a693978395626352763287a196a1a94096b861a5a675917492a390a39783a27352738173a6536352763287a15471637153718741a0418621a94098402130321061a5a98382735273817321738073a653635287a175a184a1a471a3718741a041804121303210) = box27686_24_gram366_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x529696a5a675957492a3a693978395626352763287a196a1a94096b861a5a675917492a390a39783a27352738173a6536352763287a15471637153718741a0418621a94098402130321061a5a98382735273817321738073a653635287a175a184a1a471a3718741a041804121303210 box27686_24_gram366_run0_eq (box27686_24_gram366_run32_eq)

def box27686_24_gram366 : Tree 12 := .close 56 0x529696a5a675957492a3a693978395626352763287a196a1a94096b861a5a675917492a390a39783a27352738173a6536352763287a15471637153718741a0418621a94098402130321061a5a98382735273817321738073a653635287a175a184a1a471a3718741a041804121303210
private theorem box27686_24_gram366_checked : box27686_24_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram364_right = true :=
  Tree.checkToFrom_close_eq box27686_24_gram366_run (by decide +kernel)

def box27686_24_gram364 : Tree 12 := .split 67 0x8173217387a184718741817387a15273817387a184718741817387a1847187413210817387a184718173217387a18741817387a1817387a18741213063203210817321736052874121303210849352732173984021303210849381732173807350739853954385718471547153714031327087a375a38473a07287a175a1a471a37143717031 1 10 (106133392324145) box27686_24_gram365 box27686_24_gram366
private theorem box27686_24_gram364_checked : box27686_24_gram364.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram362_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram364_run box27686_24_gram364_left_eq box27686_24_gram364_right_eq box27686_24_gram365_checked box27686_24_gram366_checked

def box27686_24_gram362 : Tree 12 := .split 2 0x87a3a371 1 7 (-83406183512807) box27686_24_gram363 box27686_24_gram364
private theorem box27686_24_gram362_checked : box27686_24_gram362.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram356_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram362_run box27686_24_gram362_left_eq box27686_24_gram362_right_eq box27686_24_gram363_checked box27686_24_gram364_checked

def box27686_24_gram356 : Tree 12 := .split 5 0x9541437575a154a1a941 3 7 (-16201502563272) box27686_24_gram357 box27686_24_gram362
private theorem box27686_24_gram356_checked : box27686_24_gram356.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram352_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram356_run box27686_24_gram356_left_eq box27686_24_gram356_right_eq box27686_24_gram357_checked box27686_24_gram362_checked

def box27686_24_gram352 : Tree 12 := .split 6 0x9230327087a3a471a3717031 1 10 (94769787918475) box27686_24_gram353 box27686_24_gram356
theorem box27686_24_gram352_checked : box27686_24_gram352.checkToFrom row27686Orientation.signs (fun _ => false) box27686_24_gram342_right = true :=
  Tree.checkToFrom_split_eq box27686_24_gram352_run box27686_24_gram352_left_eq box27686_24_gram352_right_eq box27686_24_gram353_checked box27686_24_gram356_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
