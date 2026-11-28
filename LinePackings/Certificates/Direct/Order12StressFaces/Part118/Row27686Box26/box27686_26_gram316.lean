module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box26.Bounds

/-! # Gram checks for row 27686 on coherence interval 26

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_26_gram316_run : box27686_26_gram304_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram304_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram304_right

private def box27686_26_gram316_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram304_right 0 0 3 7 (-50643487233730) false).map Grid.toRows)
private def box27686_26_gram316_left : Option (Grid 12) := box27686_26_gram316_leftRows.map Grid.ofRows
private theorem box27686_26_gram316_left_eq : splitChild? row27686Orientation.signs box27686_26_gram304_right 0 0 3 7 (-50643487233730) false = box27686_26_gram316_left := by decide +kernel

private def box27686_26_gram316_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram304_right 0 0 3 7 (-50643487233730) true).map Grid.toRows)
private def box27686_26_gram316_right : Option (Grid 12) := box27686_26_gram316_rightRows.map Grid.ofRows
private theorem box27686_26_gram316_right_eq : splitChild? row27686Orientation.signs box27686_26_gram304_right 0 0 3 7 (-50643487233730) true = box27686_26_gram316_right := by decide +kernel

private theorem box27686_26_gram317_run : box27686_26_gram316_left.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram316_left :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram316_left

private def box27686_26_gram317_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram316_left 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram317_left : Option (Grid 12) := box27686_26_gram317_leftRows.map Grid.ofRows
private theorem box27686_26_gram317_left_eq : splitChild? row27686Orientation.signs box27686_26_gram316_left 0 0 1 10 (95592158019744) false = box27686_26_gram317_left := by decide +kernel

private def box27686_26_gram317_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram316_left 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram317_right : Option (Grid 12) := box27686_26_gram317_rightRows.map Grid.ofRows
private theorem box27686_26_gram317_right_eq : splitChild? row27686Orientation.signs box27686_26_gram316_left 0 0 1 10 (95592158019744) true = box27686_26_gram317_right := by decide +kernel

private def box27686_26_gram318_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram317_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_26_gram318_run0 : Option (Grid 12) := box27686_26_gram318_run0Rows.map Grid.ofRows
private theorem box27686_26_gram318_run0_eq : (box27686_26_gram317_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_26_gram318_run0 := by decide +kernel

private theorem box27686_26_gram318_run : box27686_26_gram317_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_26_gram318_run0 :=
  box27686_26_gram318_run0_eq

private def box27686_26_gram318_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram318_run0 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram318_left : Option (Grid 12) := box27686_26_gram318_leftRows.map Grid.ofRows
private theorem box27686_26_gram318_left_eq : splitChild? row27686Orientation.signs box27686_26_gram318_run0 0 0 1 7 (-95592158019745) false = box27686_26_gram318_left := by decide +kernel

private def box27686_26_gram318_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram318_run0 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram318_right : Option (Grid 12) := box27686_26_gram318_rightRows.map Grid.ofRows
private theorem box27686_26_gram318_right_eq : splitChild? row27686Orientation.signs box27686_26_gram318_run0 0 0 1 7 (-95592158019745) true = box27686_26_gram318_right := by decide +kernel

private def box27686_26_gram319_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram318_left.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_26_gram319_run0 : Option (Grid 12) := box27686_26_gram319_run0Rows.map Grid.ofRows
private theorem box27686_26_gram319_run0_eq : (box27686_26_gram318_left.bind (run row27686Orientation.signs 1 0x7341)) = box27686_26_gram319_run0 := by decide +kernel

private theorem box27686_26_gram319_run : box27686_26_gram318_left.bind (run row27686Orientation.signs 1 0x7341) = box27686_26_gram319_run0 :=
  box27686_26_gram319_run0_eq

def box27686_26_gram319 : Tree 12 := .close 1 0x7341
private theorem box27686_26_gram319_checked : box27686_26_gram319.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram318_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram319_run (by decide +kernel)

private def box27686_26_gram320_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram318_right.bind (run row27686Orientation.signs 1 0x7341))).map Grid.toRows)
private def box27686_26_gram320_run0 : Option (Grid 12) := box27686_26_gram320_run0Rows.map Grid.ofRows
private theorem box27686_26_gram320_run0_eq : (box27686_26_gram318_right.bind (run row27686Orientation.signs 1 0x7341)) = box27686_26_gram320_run0 := by decide +kernel

private theorem box27686_26_gram320_run : box27686_26_gram318_right.bind (run row27686Orientation.signs 1 0x7341) = box27686_26_gram320_run0 :=
  box27686_26_gram320_run0_eq

def box27686_26_gram320 : Tree 12 := .close 1 0x7341
private theorem box27686_26_gram320_checked : box27686_26_gram320.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram318_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram320_run (by decide +kernel)

def box27686_26_gram318 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-95592158019745) box27686_26_gram319 box27686_26_gram320
private theorem box27686_26_gram318_checked : box27686_26_gram318.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram317_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram318_run box27686_26_gram318_left_eq box27686_26_gram318_right_eq box27686_26_gram319_checked box27686_26_gram320_checked

private def box27686_26_gram321_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram317_right.bind (run row27686Orientation.signs 7 0x317471434371437575a154a1a471))).map Grid.toRows)
private def box27686_26_gram321_run0 : Option (Grid 12) := box27686_26_gram321_run0Rows.map Grid.ofRows
private theorem box27686_26_gram321_run0_eq : (box27686_26_gram317_right.bind (run row27686Orientation.signs 7 0x317471434371437575a154a1a471)) = box27686_26_gram321_run0 := by decide +kernel

private theorem box27686_26_gram321_run : box27686_26_gram317_right.bind (run row27686Orientation.signs 7 0x317471434371437575a154a1a471) = box27686_26_gram321_run0 :=
  box27686_26_gram321_run0_eq

def box27686_26_gram321 : Tree 12 := .close 7 0x317471434371437575a154a1a471
private theorem box27686_26_gram321_checked : box27686_26_gram321.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram317_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram321_run (by decide +kernel)

def box27686_26_gram317 : Tree 12 := .split 0 0x0 1 10 (95592158019744) box27686_26_gram318 box27686_26_gram321
private theorem box27686_26_gram317_checked : box27686_26_gram317.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram316_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram317_run box27686_26_gram317_left_eq box27686_26_gram317_right_eq box27686_26_gram318_checked box27686_26_gram321_checked

private theorem box27686_26_gram322_run : box27686_26_gram316_right.bind (run row27686Orientation.signs 0 0x0) = box27686_26_gram316_right :=
  run_from_zero row27686Orientation.signs 0 box27686_26_gram316_right

private def box27686_26_gram322_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram316_right 0 0 1 10 (95592158019744) false).map Grid.toRows)
private def box27686_26_gram322_left : Option (Grid 12) := box27686_26_gram322_leftRows.map Grid.ofRows
private theorem box27686_26_gram322_left_eq : splitChild? row27686Orientation.signs box27686_26_gram316_right 0 0 1 10 (95592158019744) false = box27686_26_gram322_left := by decide +kernel

private def box27686_26_gram322_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram316_right 0 0 1 10 (95592158019744) true).map Grid.toRows)
private def box27686_26_gram322_right : Option (Grid 12) := box27686_26_gram322_rightRows.map Grid.ofRows
private theorem box27686_26_gram322_right_eq : splitChild? row27686Orientation.signs box27686_26_gram316_right 0 0 1 10 (95592158019744) true = box27686_26_gram322_right := by decide +kernel

private def box27686_26_gram323_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram322_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371))).map Grid.toRows)
private def box27686_26_gram323_run0 : Option (Grid 12) := box27686_26_gram323_run0Rows.map Grid.ofRows
private theorem box27686_26_gram323_run0_eq : (box27686_26_gram322_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371)) = box27686_26_gram323_run0 := by decide +kernel

private theorem box27686_26_gram323_run : box27686_26_gram322_left.bind (run row27686Orientation.signs 6 0x437587a375a154a1a471a371) = box27686_26_gram323_run0 :=
  box27686_26_gram323_run0_eq

private def box27686_26_gram323_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram323_run0 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram323_left : Option (Grid 12) := box27686_26_gram323_leftRows.map Grid.ofRows
private theorem box27686_26_gram323_left_eq : splitChild? row27686Orientation.signs box27686_26_gram323_run0 0 0 1 7 (-95592158019745) false = box27686_26_gram323_left := by decide +kernel

private def box27686_26_gram323_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram323_run0 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram323_right : Option (Grid 12) := box27686_26_gram323_rightRows.map Grid.ofRows
private theorem box27686_26_gram323_right_eq : splitChild? row27686Orientation.signs box27686_26_gram323_run0 0 0 1 7 (-95592158019745) true = box27686_26_gram323_right := by decide +kernel

private def box27686_26_gram324_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram323_left.bind (run row27686Orientation.signs 17 0x87a1874171848174849387a1987197419140817387a17341403187a39143a3714371))).map Grid.toRows)
private def box27686_26_gram324_run0 : Option (Grid 12) := box27686_26_gram324_run0Rows.map Grid.ofRows
private theorem box27686_26_gram324_run0_eq : (box27686_26_gram323_left.bind (run row27686Orientation.signs 17 0x87a1874171848174849387a1987197419140817387a17341403187a39143a3714371)) = box27686_26_gram324_run0 := by decide +kernel

private theorem box27686_26_gram324_run : box27686_26_gram323_left.bind (run row27686Orientation.signs 17 0x87a1874171848174849387a1987197419140817387a17341403187a39143a3714371) = box27686_26_gram324_run0 :=
  box27686_26_gram324_run0_eq

def box27686_26_gram324 : Tree 12 := .close 17 0x87a1874171848174849387a1987197419140817387a17341403187a39143a3714371
private theorem box27686_26_gram324_checked : box27686_26_gram324.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram323_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram324_run (by decide +kernel)

private def box27686_26_gram325_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram323_right.bind (run row27686Orientation.signs 32 0x817387a184718741817387a184718741817387a187418493817387a18471874198408493817387a1984084938173807387a1847198317031403184738173914387a1437173414375817387a175a1))).map Grid.toRows)
private def box27686_26_gram325_run0 : Option (Grid 12) := box27686_26_gram325_run0Rows.map Grid.ofRows
private theorem box27686_26_gram325_run0_eq : (box27686_26_gram323_right.bind (run row27686Orientation.signs 32 0x817387a184718741817387a184718741817387a187418493817387a18471874198408493817387a1984084938173807387a1847198317031403184738173914387a1437173414375817387a175a1)) = box27686_26_gram325_run0 := by decide +kernel

private def box27686_26_gram325_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram325_run0.bind (run row27686Orientation.signs 7 0x817387a184718741817387a18471))).map Grid.toRows)
private def box27686_26_gram325_run32 : Option (Grid 12) := box27686_26_gram325_run32Rows.map Grid.ofRows
private theorem box27686_26_gram325_run32_eq : (box27686_26_gram325_run0.bind (run row27686Orientation.signs 7 0x817387a184718741817387a18471)) = box27686_26_gram325_run32 := by decide +kernel

private theorem box27686_26_gram325_run : box27686_26_gram323_right.bind (run row27686Orientation.signs 39 0x817387a184718741817387a184718741817387a187418493817387a18471874198408493817387a1984084938173807387a1847198317031403184738173914387a1437173414375817387a175a1) = box27686_26_gram325_run32 :=
  run_from_eq row27686Orientation.signs 32 7 0x817387a184718741817387a184718741817387a187418493817387a18471874198408493817387a1984084938173807387a1847198317031403184738173914387a1437173414375817387a175a1 box27686_26_gram325_run0_eq (box27686_26_gram325_run32_eq)

private def box27686_26_gram325_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram325_run32 0 0 3 7 (-38473999629800) false).map Grid.toRows)
private def box27686_26_gram325_left : Option (Grid 12) := box27686_26_gram325_leftRows.map Grid.ofRows
private theorem box27686_26_gram325_left_eq : splitChild? row27686Orientation.signs box27686_26_gram325_run32 0 0 3 7 (-38473999629800) false = box27686_26_gram325_left := by decide +kernel

private def box27686_26_gram325_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram325_run32 0 0 3 7 (-38473999629800) true).map Grid.toRows)
private def box27686_26_gram325_right : Option (Grid 12) := box27686_26_gram325_rightRows.map Grid.ofRows
private theorem box27686_26_gram325_right_eq : splitChild? row27686Orientation.signs box27686_26_gram325_run32 0 0 3 7 (-38473999629800) true = box27686_26_gram325_right := by decide +kernel

private def box27686_26_gram326_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram325_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_26_gram326_run0 : Option (Grid 12) := box27686_26_gram326_run0Rows.map Grid.ofRows
private theorem box27686_26_gram326_run0_eq : (box27686_26_gram325_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_26_gram326_run0 := by decide +kernel

private theorem box27686_26_gram326_run : box27686_26_gram325_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_26_gram326_run0 :=
  box27686_26_gram326_run0_eq

def box27686_26_gram326 : Tree 12 := .close 1 0x3174
private theorem box27686_26_gram326_checked : box27686_26_gram326.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram325_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram326_run (by decide +kernel)

private def box27686_26_gram327_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram325_right.bind (run row27686Orientation.signs 32 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b1847184917484939783908398738273817321738073703287a175a18091847143719741874132709140b794709471849174b09397839083987381738073703287a180918471974187413270914070949174b19397839083987381738073703287a187413270b3987094978398738173703287a1974187413270914091749783817387a184718741))).map Grid.toRows)
private def box27686_26_gram327_run0 : Option (Grid 12) := box27686_26_gram327_run0Rows.map Grid.ofRows
private theorem box27686_26_gram327_run0_eq : (box27686_26_gram325_right.bind (run row27686Orientation.signs 32 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b1847184917484939783908398738273817321738073703287a175a18091847143719741874132709140b794709471849174b09397839083987381738073703287a180918471974187413270914070949174b19397839083987381738073703287a187413270b3987094978398738173703287a1974187413270914091749783817387a184718741)) = box27686_26_gram327_run0 := by decide +kernel

private def box27686_26_gram327_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram327_run0.bind (run row27686Orientation.signs 32 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b1847184917484939783908398738273817321738073703287a175a18091847143719741874132709140b794709471849174b09397839083987381738073703287a1809184719741))).map Grid.toRows)
private def box27686_26_gram327_run32 : Option (Grid 12) := box27686_26_gram327_run32Rows.map Grid.ofRows
private theorem box27686_26_gram327_run32_eq : (box27686_26_gram327_run0.bind (run row27686Orientation.signs 32 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b1847184917484939783908398738273817321738073703287a175a18091847143719741874132709140b794709471849174b09397839083987381738073703287a1809184719741)) = box27686_26_gram327_run32 := by decide +kernel

private def box27686_26_gram327_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram327_run32.bind (run row27686Orientation.signs 32 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b184718491748493))).map Grid.toRows)
private def box27686_26_gram327_run64 : Option (Grid 12) := box27686_26_gram327_run64Rows.map Grid.ofRows
private theorem box27686_26_gram327_run64_eq : (box27686_26_gram327_run32.bind (run row27686Orientation.signs 32 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b184718491748493)) = box27686_26_gram327_run64 := by decide +kernel

private def box27686_26_gram327_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram327_run64.bind (run row27686Orientation.signs 32 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b084917484939783))).map Grid.toRows)
private def box27686_26_gram327_run96 : Option (Grid 12) := box27686_26_gram327_run96Rows.map Grid.ofRows
private theorem box27686_26_gram327_run96_eq : (box27686_26_gram327_run64.bind (run row27686Orientation.signs 32 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b084917484939783)) = box27686_26_gram327_run96 := by decide +kernel

private def box27686_26_gram327_run128Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram327_run96.bind (run row27686Orientation.signs 23 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b2847184917484939783))).map Grid.toRows)
private def box27686_26_gram327_run128 : Option (Grid 12) := box27686_26_gram327_run128Rows.map Grid.ofRows
private theorem box27686_26_gram327_run128_eq : (box27686_26_gram327_run96.bind (run row27686Orientation.signs 23 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b2847184917484939783)) = box27686_26_gram327_run128 := by decide +kernel

private theorem box27686_26_gram327_run : box27686_26_gram325_right.bind (run row27686Orientation.signs 151 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b1847184917484939783908398738273817321738073703287a175a18091847143719741874132709140b794709471849174b09397839083987381738073703287a180918471974187413270914070949174b19397839083987381738073703287a187413270b3987094978398738173703287a1974187413270914091749783817387a184718741) = box27686_26_gram327_run128 :=
  run_from_eq row27686Orientation.signs 32 119 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b1847184917484939783908398738273817321738073703287a175a18091847143719741874132709140b794709471849174b09397839083987381738073703287a180918471974187413270914070949174b19397839083987381738073703287a187413270b3987094978398738173703287a1974187413270914091749783817387a184718741 box27686_26_gram327_run0_eq (run_from_eq row27686Orientation.signs 32 87 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b1847184917484939783908398738273817321738073703287a175a18091847143719741874132709140b794709471849174b09397839083987381738073703287a1809184719741 box27686_26_gram327_run32_eq (run_from_eq row27686Orientation.signs 32 55 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b184718491748493 box27686_26_gram327_run64_eq (run_from_eq row27686Orientation.signs 32 23 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b084917484939783 box27686_26_gram327_run96_eq (box27686_26_gram327_run128_eq))))

def box27686_26_gram327 : Tree 12 := .close 151 0xb265b5735273b753b253b562753275a1b781537187413210b398b198b38752b6b265b784b28471849174849397839873b573827352738173217387a175a1b781428184715371437197418741b490914021303210b398b198b098b387428752b6b794b2847184b08491748493978390839873b5738273817321738073703287a175a18091b781b4814281847153714371974187414031327091402130b398b198b38742877094b1847184917484939783908398738273817321738073703287a175a18091847143719741874132709140b794709471849174b09397839083987381738073703287a180918471974187413270914070949174b19397839083987381738073703287a187413270b3987094978398738173703287a1974187413270914091749783817387a184718741
private theorem box27686_26_gram327_checked : box27686_26_gram327.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram325_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram327_run (by decide +kernel)

def box27686_26_gram325 : Tree 12 := .split 39 0x817387a184718741817387a184718741817387a187418493817387a18471874198408493817387a1984084938173807387a1847198317031403184738173914387a1437173414375817387a175a1 3 7 (-38473999629800) box27686_26_gram326 box27686_26_gram327
private theorem box27686_26_gram325_checked : box27686_26_gram325.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram323_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram325_run box27686_26_gram325_left_eq box27686_26_gram325_right_eq box27686_26_gram326_checked box27686_26_gram327_checked

def box27686_26_gram323 : Tree 12 := .split 6 0x437587a375a154a1a471a371 1 7 (-95592158019745) box27686_26_gram324 box27686_26_gram325
private theorem box27686_26_gram323_checked : box27686_26_gram323.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram322_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram323_run box27686_26_gram323_left_eq box27686_26_gram323_right_eq box27686_26_gram324_checked box27686_26_gram325_checked

private def box27686_26_gram328_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram322_right.bind (run row27686Orientation.signs 7 0x914040314371437575a154a1a471))).map Grid.toRows)
private def box27686_26_gram328_run0 : Option (Grid 12) := box27686_26_gram328_run0Rows.map Grid.ofRows
private theorem box27686_26_gram328_run0_eq : (box27686_26_gram322_right.bind (run row27686Orientation.signs 7 0x914040314371437575a154a1a471)) = box27686_26_gram328_run0 := by decide +kernel

private theorem box27686_26_gram328_run : box27686_26_gram322_right.bind (run row27686Orientation.signs 7 0x914040314371437575a154a1a471) = box27686_26_gram328_run0 :=
  box27686_26_gram328_run0_eq

private def box27686_26_gram328_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram328_run0 0 0 1 7 (-95592158019745) false).map Grid.toRows)
private def box27686_26_gram328_left : Option (Grid 12) := box27686_26_gram328_leftRows.map Grid.ofRows
private theorem box27686_26_gram328_left_eq : splitChild? row27686Orientation.signs box27686_26_gram328_run0 0 0 1 7 (-95592158019745) false = box27686_26_gram328_left := by decide +kernel

private def box27686_26_gram328_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram328_run0 0 0 1 7 (-95592158019745) true).map Grid.toRows)
private def box27686_26_gram328_right : Option (Grid 12) := box27686_26_gram328_rightRows.map Grid.ofRows
private theorem box27686_26_gram328_right_eq : splitChild? row27686Orientation.signs box27686_26_gram328_run0 0 0 1 7 (-95592158019745) true = box27686_26_gram328_right := by decide +kernel

private def box27686_26_gram329_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram328_left.bind (run row27686Orientation.signs 13 0x84939831974087a39741a341703140319143a471a37143717341))).map Grid.toRows)
private def box27686_26_gram329_run0 : Option (Grid 12) := box27686_26_gram329_run0Rows.map Grid.ofRows
private theorem box27686_26_gram329_run0_eq : (box27686_26_gram328_left.bind (run row27686Orientation.signs 13 0x84939831974087a39741a341703140319143a471a37143717341)) = box27686_26_gram329_run0 := by decide +kernel

private theorem box27686_26_gram329_run : box27686_26_gram328_left.bind (run row27686Orientation.signs 13 0x84939831974087a39741a341703140319143a471a37143717341) = box27686_26_gram329_run0 :=
  box27686_26_gram329_run0_eq

private def box27686_26_gram329_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram329_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram329_left : Option (Grid 12) := box27686_26_gram329_leftRows.map Grid.ofRows
private theorem box27686_26_gram329_left_eq : splitChild? row27686Orientation.signs box27686_26_gram329_run0 0 0 1 10 (106910469005980) false = box27686_26_gram329_left := by decide +kernel

private def box27686_26_gram329_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram329_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram329_right : Option (Grid 12) := box27686_26_gram329_rightRows.map Grid.ofRows
private theorem box27686_26_gram329_right_eq : splitChild? row27686Orientation.signs box27686_26_gram329_run0 0 0 1 10 (106910469005980) true = box27686_26_gram329_right := by decide +kernel

private def box27686_26_gram330_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram329_left.bind (run row27686Orientation.signs 19 0x9074978387a1703173a871a8817387a1874173a881738741a341849384a19871847187a1a471))).map Grid.toRows)
private def box27686_26_gram330_run0 : Option (Grid 12) := box27686_26_gram330_run0Rows.map Grid.ofRows
private theorem box27686_26_gram330_run0_eq : (box27686_26_gram329_left.bind (run row27686Orientation.signs 19 0x9074978387a1703173a871a8817387a1874173a881738741a341849384a19871847187a1a471)) = box27686_26_gram330_run0 := by decide +kernel

private theorem box27686_26_gram330_run : box27686_26_gram329_left.bind (run row27686Orientation.signs 19 0x9074978387a1703173a871a8817387a1874173a881738741a341849384a19871847187a1a471) = box27686_26_gram330_run0 :=
  box27686_26_gram330_run0_eq

def box27686_26_gram330 : Tree 12 := .close 19 0x9074978387a1703173a871a8817387a1874173a881738741a341849384a19871847187a1a471
private theorem box27686_26_gram330_checked : box27686_26_gram330.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram329_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram330_run (by decide +kernel)

private def box27686_26_gram331_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram329_right.bind (run row27686Orientation.signs 12 0x8493984080918471a04180a3a07387a1a471a371a341a041))).map Grid.toRows)
private def box27686_26_gram331_run0 : Option (Grid 12) := box27686_26_gram331_run0Rows.map Grid.ofRows
private theorem box27686_26_gram331_run0_eq : (box27686_26_gram329_right.bind (run row27686Orientation.signs 12 0x8493984080918471a04180a3a07387a1a471a371a341a041)) = box27686_26_gram331_run0 := by decide +kernel

private theorem box27686_26_gram331_run : box27686_26_gram329_right.bind (run row27686Orientation.signs 12 0x8493984080918471a04180a3a07387a1a471a371a341a041) = box27686_26_gram331_run0 :=
  box27686_26_gram331_run0_eq

private def box27686_26_gram331_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram331_run0 0 0 1 7 (-106910469005981) false).map Grid.toRows)
private def box27686_26_gram331_left : Option (Grid 12) := box27686_26_gram331_leftRows.map Grid.ofRows
private theorem box27686_26_gram331_left_eq : splitChild? row27686Orientation.signs box27686_26_gram331_run0 0 0 1 7 (-106910469005981) false = box27686_26_gram331_left := by decide +kernel

private def box27686_26_gram331_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram331_run0 0 0 1 7 (-106910469005981) true).map Grid.toRows)
private def box27686_26_gram331_right : Option (Grid 12) := box27686_26_gram331_rightRows.map Grid.ofRows
private theorem box27686_26_gram331_right_eq : splitChild? row27686Orientation.signs box27686_26_gram331_run0 0 0 1 7 (-106910469005981) true = box27686_26_gram331_right := by decide +kernel

private def box27686_26_gram332_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram331_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a9839873a073807387a1a471a3714371874173417031))).map Grid.toRows)
private def box27686_26_gram332_run0 : Option (Grid 12) := box27686_26_gram332_run0Rows.map Grid.ofRows
private theorem box27686_26_gram332_run0_eq : (box27686_26_gram331_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a9839873a073807387a1a471a3714371874173417031)) = box27686_26_gram332_run0 := by decide +kernel

private theorem box27686_26_gram332_run : box27686_26_gram331_left.bind (run row27686Orientation.signs 15 0xa094a08480a38493a9839873a073807387a1a471a3714371874173417031) = box27686_26_gram332_run0 :=
  box27686_26_gram332_run0_eq

def box27686_26_gram332 : Tree 12 := .close 15 0xa094a08480a38493a9839873a073807387a1a471a3714371874173417031
private theorem box27686_26_gram332_checked : box27686_26_gram332.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram331_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram332_run (by decide +kernel)

private def box27686_26_gram333_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram331_right.bind (run row27686Orientation.signs 16 0x40a880a4a09480a3a98398718471a341a0418041403184939143a471a3714371))).map Grid.toRows)
private def box27686_26_gram333_run0 : Option (Grid 12) := box27686_26_gram333_run0Rows.map Grid.ofRows
private theorem box27686_26_gram333_run0_eq : (box27686_26_gram331_right.bind (run row27686Orientation.signs 16 0x40a880a4a09480a3a98398718471a341a0418041403184939143a471a3714371)) = box27686_26_gram333_run0 := by decide +kernel

private theorem box27686_26_gram333_run : box27686_26_gram331_right.bind (run row27686Orientation.signs 16 0x40a880a4a09480a3a98398718471a341a0418041403184939143a471a3714371) = box27686_26_gram333_run0 :=
  box27686_26_gram333_run0_eq

def box27686_26_gram333 : Tree 12 := .close 16 0x40a880a4a09480a3a98398718471a341a0418041403184939143a471a3714371
private theorem box27686_26_gram333_checked : box27686_26_gram333.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram331_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram333_run (by decide +kernel)

def box27686_26_gram331 : Tree 12 := .split 12 0x8493984080918471a04180a3a07387a1a471a371a341a041 1 7 (-106910469005981) box27686_26_gram332 box27686_26_gram333
private theorem box27686_26_gram331_checked : box27686_26_gram331.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram329_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram331_run box27686_26_gram331_left_eq box27686_26_gram331_right_eq box27686_26_gram332_checked box27686_26_gram333_checked

def box27686_26_gram329 : Tree 12 := .split 13 0x84939831974087a39741a341703140319143a471a37143717341 1 10 (106910469005980) box27686_26_gram330 box27686_26_gram331
private theorem box27686_26_gram329_checked : box27686_26_gram329.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram328_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram329_run box27686_26_gram329_left_eq box27686_26_gram329_right_eq box27686_26_gram330_checked box27686_26_gram331_checked

private def box27686_26_gram334_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram328_right.bind (run row27686Orientation.signs 9 0x9140849398317031403187a39143a3714371))).map Grid.toRows)
private def box27686_26_gram334_run0 : Option (Grid 12) := box27686_26_gram334_run0Rows.map Grid.ofRows
private theorem box27686_26_gram334_run0_eq : (box27686_26_gram328_right.bind (run row27686Orientation.signs 9 0x9140849398317031403187a39143a3714371)) = box27686_26_gram334_run0 := by decide +kernel

private theorem box27686_26_gram334_run : box27686_26_gram328_right.bind (run row27686Orientation.signs 9 0x9140849398317031403187a39143a3714371) = box27686_26_gram334_run0 :=
  box27686_26_gram334_run0_eq

private def box27686_26_gram334_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram334_run0 0 0 3 7 (-38473999629800) false).map Grid.toRows)
private def box27686_26_gram334_left : Option (Grid 12) := box27686_26_gram334_leftRows.map Grid.ofRows
private theorem box27686_26_gram334_left_eq : splitChild? row27686Orientation.signs box27686_26_gram334_run0 0 0 3 7 (-38473999629800) false = box27686_26_gram334_left := by decide +kernel

private def box27686_26_gram334_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram334_run0 0 0 3 7 (-38473999629800) true).map Grid.toRows)
private def box27686_26_gram334_right : Option (Grid 12) := box27686_26_gram334_rightRows.map Grid.ofRows
private theorem box27686_26_gram334_right_eq : splitChild? row27686Orientation.signs box27686_26_gram334_run0 0 0 3 7 (-38473999629800) true = box27686_26_gram334_right := by decide +kernel

private def box27686_26_gram335_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram334_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_26_gram335_run0 : Option (Grid 12) := box27686_26_gram335_run0Rows.map Grid.ofRows
private theorem box27686_26_gram335_run0_eq : (box27686_26_gram334_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_26_gram335_run0 := by decide +kernel

private theorem box27686_26_gram335_run : box27686_26_gram334_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_26_gram335_run0 :=
  box27686_26_gram335_run0_eq

def box27686_26_gram335 : Tree 12 := .close 1 0x3174
private theorem box27686_26_gram335_checked : box27686_26_gram335.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram334_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram335_run (by decide +kernel)

private def box27686_26_gram336_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram334_right.bind (run row27686Orientation.signs 4 0x2130217370313270))).map Grid.toRows)
private def box27686_26_gram336_run0 : Option (Grid 12) := box27686_26_gram336_run0Rows.map Grid.ofRows
private theorem box27686_26_gram336_run0_eq : (box27686_26_gram334_right.bind (run row27686Orientation.signs 4 0x2130217370313270)) = box27686_26_gram336_run0 := by decide +kernel

private theorem box27686_26_gram336_run : box27686_26_gram334_right.bind (run row27686Orientation.signs 4 0x2130217370313270) = box27686_26_gram336_run0 :=
  box27686_26_gram336_run0_eq

private def box27686_26_gram336_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram336_run0 0 0 1 10 (106910469005980) false).map Grid.toRows)
private def box27686_26_gram336_left : Option (Grid 12) := box27686_26_gram336_leftRows.map Grid.ofRows
private theorem box27686_26_gram336_left_eq : splitChild? row27686Orientation.signs box27686_26_gram336_run0 0 0 1 10 (106910469005980) false = box27686_26_gram336_left := by decide +kernel

private def box27686_26_gram336_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram336_run0 0 0 1 10 (106910469005980) true).map Grid.toRows)
private def box27686_26_gram336_right : Option (Grid 12) := box27686_26_gram336_rightRows.map Grid.ofRows
private theorem box27686_26_gram336_right_eq : splitChild? row27686Orientation.signs box27686_26_gram336_run0 0 0 1 10 (106910469005980) true = box27686_26_gram336_right := by decide +kernel

private def box27686_26_gram337_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram336_left.bind (run row27686Orientation.signs 32 0x8173217387a184a18741213032108173217387a184a1874121303210817387a184a18741817387a184a187418173217387a1817387a184a18741213032108173217387a184a18741213032108173217387a184a18741213032108173217387a18741213032108493817387a19840213032108493817321738073703287a184a18471984032108473817321738073703287a175a1a47121303210))).map Grid.toRows)
private def box27686_26_gram337_run0 : Option (Grid 12) := box27686_26_gram337_run0Rows.map Grid.ofRows
private theorem box27686_26_gram337_run0_eq : (box27686_26_gram336_left.bind (run row27686Orientation.signs 32 0x8173217387a184a18741213032108173217387a184a1874121303210817387a184a18741817387a184a187418173217387a1817387a184a18741213032108173217387a184a18741213032108173217387a184a18741213032108173217387a18741213032108493817387a19840213032108493817321738073703287a184a18471984032108473817321738073703287a175a1a47121303210)) = box27686_26_gram337_run0 := by decide +kernel

private def box27686_26_gram337_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram337_run0.bind (run row27686Orientation.signs 32 0x8173217387a184a18741213032108173217387a184a1874121303210817387a184a18741817387a184a187418173217387a1817387a184a18741213032108173217387a184a18741213032108173217387a184a1874121303210))).map Grid.toRows)
private def box27686_26_gram337_run32 : Option (Grid 12) := box27686_26_gram337_run32Rows.map Grid.ofRows
private theorem box27686_26_gram337_run32_eq : (box27686_26_gram337_run0.bind (run row27686Orientation.signs 32 0x8173217387a184a18741213032108173217387a184a1874121303210817387a184a18741817387a184a187418173217387a1817387a184a18741213032108173217387a184a18741213032108173217387a184a1874121303210)) = box27686_26_gram337_run32 := by decide +kernel

private def box27686_26_gram337_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram337_run32.bind (run row27686Orientation.signs 13 0x8173217387a184a18741213032108173217387a184a187412130))).map Grid.toRows)
private def box27686_26_gram337_run64 : Option (Grid 12) := box27686_26_gram337_run64Rows.map Grid.ofRows
private theorem box27686_26_gram337_run64_eq : (box27686_26_gram337_run32.bind (run row27686Orientation.signs 13 0x8173217387a184a18741213032108173217387a184a187412130)) = box27686_26_gram337_run64 := by decide +kernel

private theorem box27686_26_gram337_run : box27686_26_gram336_left.bind (run row27686Orientation.signs 77 0x8173217387a184a18741213032108173217387a184a1874121303210817387a184a18741817387a184a187418173217387a1817387a184a18741213032108173217387a184a18741213032108173217387a184a18741213032108173217387a18741213032108493817387a19840213032108493817321738073703287a184a18471984032108473817321738073703287a175a1a47121303210) = box27686_26_gram337_run64 :=
  run_from_eq row27686Orientation.signs 32 45 0x8173217387a184a18741213032108173217387a184a1874121303210817387a184a18741817387a184a187418173217387a1817387a184a18741213032108173217387a184a18741213032108173217387a184a18741213032108173217387a18741213032108493817387a19840213032108493817321738073703287a184a18471984032108473817321738073703287a175a1a47121303210 box27686_26_gram337_run0_eq (run_from_eq row27686Orientation.signs 32 13 0x8173217387a184a18741213032108173217387a184a1874121303210817387a184a18741817387a184a187418173217387a1817387a184a18741213032108173217387a184a18741213032108173217387a184a1874121303210 box27686_26_gram337_run32_eq (box27686_26_gram337_run64_eq))

private def box27686_26_gram337_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram337_run64 0 0 1 7 (-84273847033509) false).map Grid.toRows)
private def box27686_26_gram337_left : Option (Grid 12) := box27686_26_gram337_leftRows.map Grid.ofRows
private theorem box27686_26_gram337_left_eq : splitChild? row27686Orientation.signs box27686_26_gram337_run64 0 0 1 7 (-84273847033509) false = box27686_26_gram337_left := by decide +kernel

private def box27686_26_gram337_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram337_run64 0 0 1 7 (-84273847033509) true).map Grid.toRows)
private def box27686_26_gram337_right : Option (Grid 12) := box27686_26_gram337_rightRows.map Grid.ofRows
private theorem box27686_26_gram337_right_eq : splitChild? row27686Orientation.signs box27686_26_gram337_run64 0 0 1 7 (-84273847033509) true = box27686_26_gram337_right := by decide +kernel

private def box27686_26_gram338_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram337_left.bind (run row27686Orientation.signs 10 0x718387a181a48174849387a184a1a481a4714371))).map Grid.toRows)
private def box27686_26_gram338_run0 : Option (Grid 12) := box27686_26_gram338_run0Rows.map Grid.ofRows
private theorem box27686_26_gram338_run0_eq : (box27686_26_gram337_left.bind (run row27686Orientation.signs 10 0x718387a181a48174849387a184a1a481a4714371)) = box27686_26_gram338_run0 := by decide +kernel

private theorem box27686_26_gram338_run : box27686_26_gram337_left.bind (run row27686Orientation.signs 10 0x718387a181a48174849387a184a1a481a4714371) = box27686_26_gram338_run0 :=
  box27686_26_gram338_run0_eq

def box27686_26_gram338 : Tree 12 := .close 10 0x718387a181a48174849387a184a1a481a4714371
private theorem box27686_26_gram338_checked : box27686_26_gram338.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram337_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram338_run (by decide +kernel)

private def box27686_26_gram339_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram337_right.bind (run row27686Orientation.signs 32 0x956296a1a691a981a651619096509140961096b861a59574917492a397839283908398739573a2738273527381738073a65363526052703287a1974187418621a9409140213063203210917497839083827352738173217380735073984361526052703287a184715471537197418741a041804150414031213032108493527381732173a07387a175a154a1a981a471a371537143718741703121303210))).map Grid.toRows)
private def box27686_26_gram339_run0 : Option (Grid 12) := box27686_26_gram339_run0Rows.map Grid.ofRows
private theorem box27686_26_gram339_run0_eq : (box27686_26_gram337_right.bind (run row27686Orientation.signs 32 0x956296a1a691a981a651619096509140961096b861a59574917492a397839283908398739573a2738273527381738073a65363526052703287a1974187418621a9409140213063203210917497839083827352738173217380735073984361526052703287a184715471537197418741a041804150414031213032108493527381732173a07387a175a154a1a981a471a371537143718741703121303210)) = box27686_26_gram339_run0 := by decide +kernel

private def box27686_26_gram339_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram339_run0.bind (run row27686Orientation.signs 32 0x956296a1a691a981a651619096509140961096b861a59574917492a397839283908398739573a2738273527381738073a65363526052703287a1974187418621a94091402130632032109174978390838273527381732173807350739843))).map Grid.toRows)
private def box27686_26_gram339_run32 : Option (Grid 12) := box27686_26_gram339_run32Rows.map Grid.ofRows
private theorem box27686_26_gram339_run32_eq : (box27686_26_gram339_run0.bind (run row27686Orientation.signs 32 0x956296a1a691a981a651619096509140961096b861a59574917492a397839283908398739573a2738273527381738073a65363526052703287a1974187418621a94091402130632032109174978390838273527381732173807350739843)) = box27686_26_gram339_run32 := by decide +kernel

private def box27686_26_gram339_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram339_run32.bind (run row27686Orientation.signs 15 0x956296a1a691a981a651619096509140961096b861a59574917492a39783))).map Grid.toRows)
private def box27686_26_gram339_run64 : Option (Grid 12) := box27686_26_gram339_run64Rows.map Grid.ofRows
private theorem box27686_26_gram339_run64_eq : (box27686_26_gram339_run32.bind (run row27686Orientation.signs 15 0x956296a1a691a981a651619096509140961096b861a59574917492a39783)) = box27686_26_gram339_run64 := by decide +kernel

private theorem box27686_26_gram339_run : box27686_26_gram337_right.bind (run row27686Orientation.signs 79 0x956296a1a691a981a651619096509140961096b861a59574917492a397839283908398739573a2738273527381738073a65363526052703287a1974187418621a9409140213063203210917497839083827352738173217380735073984361526052703287a184715471537197418741a041804150414031213032108493527381732173a07387a175a154a1a981a471a371537143718741703121303210) = box27686_26_gram339_run64 :=
  run_from_eq row27686Orientation.signs 32 47 0x956296a1a691a981a651619096509140961096b861a59574917492a397839283908398739573a2738273527381738073a65363526052703287a1974187418621a9409140213063203210917497839083827352738173217380735073984361526052703287a184715471537197418741a041804150414031213032108493527381732173a07387a175a154a1a981a471a371537143718741703121303210 box27686_26_gram339_run0_eq (run_from_eq row27686Orientation.signs 32 15 0x956296a1a691a981a651619096509140961096b861a59574917492a397839283908398739573a2738273527381738073a65363526052703287a1974187418621a94091402130632032109174978390838273527381732173807350739843 box27686_26_gram339_run32_eq (box27686_26_gram339_run64_eq))

def box27686_26_gram339 : Tree 12 := .close 79 0x956296a1a691a981a651619096509140961096b861a59574917492a397839283908398739573a2738273527381738073a65363526052703287a1974187418621a9409140213063203210917497839083827352738173217380735073984361526052703287a184715471537197418741a041804150414031213032108493527381732173a07387a175a154a1a981a471a371537143718741703121303210
private theorem box27686_26_gram339_checked : box27686_26_gram339.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram337_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram339_run (by decide +kernel)

def box27686_26_gram337 : Tree 12 := .split 77 0x8173217387a184a18741213032108173217387a184a1874121303210817387a184a18741817387a184a187418173217387a1817387a184a18741213032108173217387a184a18741213032108173217387a184a18741213032108173217387a18741213032108493817387a19840213032108493817321738073703287a184a18471984032108473817321738073703287a175a1a47121303210 1 7 (-84273847033509) box27686_26_gram338 box27686_26_gram339
private theorem box27686_26_gram337_checked : box27686_26_gram337.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram336_left = true :=
  Tree.checkToFrom_split_eq box27686_26_gram337_run box27686_26_gram337_left_eq box27686_26_gram337_right_eq box27686_26_gram338_checked box27686_26_gram339_checked

private def box27686_26_gram340_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram336_right.bind (run row27686Orientation.signs 18 0x213052732173321021732130321021732130321021735073537121303210217375a13210))).map Grid.toRows)
private def box27686_26_gram340_run0 : Option (Grid 12) := box27686_26_gram340_run0Rows.map Grid.ofRows
private theorem box27686_26_gram340_run0_eq : (box27686_26_gram336_right.bind (run row27686Orientation.signs 18 0x213052732173321021732130321021732130321021735073537121303210217375a13210)) = box27686_26_gram340_run0 := by decide +kernel

private theorem box27686_26_gram340_run : box27686_26_gram336_right.bind (run row27686Orientation.signs 18 0x213052732173321021732130321021732130321021735073537121303210217375a13210) = box27686_26_gram340_run0 :=
  box27686_26_gram340_run0_eq

private def box27686_26_gram340_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram340_run0 0 0 1 7 (-84273847033509) false).map Grid.toRows)
private def box27686_26_gram340_left : Option (Grid 12) := box27686_26_gram340_leftRows.map Grid.ofRows
private theorem box27686_26_gram340_left_eq : splitChild? row27686Orientation.signs box27686_26_gram340_run0 0 0 1 7 (-84273847033509) false = box27686_26_gram340_left := by decide +kernel

private def box27686_26_gram340_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram340_run0 0 0 1 7 (-84273847033509) true).map Grid.toRows)
private def box27686_26_gram340_right : Option (Grid 12) := box27686_26_gram340_rightRows.map Grid.ofRows
private theorem box27686_26_gram340_right_eq : splitChild? row27686Orientation.signs box27686_26_gram340_run0 0 0 1 7 (-84273847033509) true = box27686_26_gram340_right := by decide +kernel

private def box27686_26_gram341_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram340_left.bind (run row27686Orientation.signs 32 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90b490b7a8b265b065b084b093b483b573817384a1ba81b78187418041b398b198b79492a3b1939873817360528471874150419731503142a0a94097409140b39842a787a380a38493a9839873a2739273527381739043987154715371a341a04140319740321087a32173a0739143904375a1a471a37143719741703121303210))).map Grid.toRows)
private def box27686_26_gram341_run0 : Option (Grid 12) := box27686_26_gram341_run0Rows.map Grid.ofRows
private theorem box27686_26_gram341_run0_eq : (box27686_26_gram340_left.bind (run row27686Orientation.signs 32 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90b490b7a8b265b065b084b093b483b573817384a1ba81b78187418041b398b198b79492a3b1939873817360528471874150419731503142a0a94097409140b39842a787a380a38493a9839873a2739273527381739043987154715371a341a04140319740321087a32173a0739143904375a1a471a37143719741703121303210)) = box27686_26_gram341_run0 := by decide +kernel

private def box27686_26_gram341_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram341_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90b490b7a8b265b065b084b093b483b573817384a1ba81b78187418041b398b198b79492a3b1939873817360528471874150419731503142a0a94097409140b398))).map Grid.toRows)
private def box27686_26_gram341_run32 : Option (Grid 12) := box27686_26_gram341_run32Rows.map Grid.ofRows
private theorem box27686_26_gram341_run32_eq : (box27686_26_gram341_run0.bind (run row27686Orientation.signs 32 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90b490b7a8b265b065b084b093b483b573817384a1ba81b78187418041b398b198b79492a3b1939873817360528471874150419731503142a0a94097409140b398)) = box27686_26_gram341_run32 := by decide +kernel

private def box27686_26_gram341_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram341_run32.bind (run row27686Orientation.signs 24 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90))).map Grid.toRows)
private def box27686_26_gram341_run64 : Option (Grid 12) := box27686_26_gram341_run64Rows.map Grid.ofRows
private theorem box27686_26_gram341_run64_eq : (box27686_26_gram341_run32.bind (run row27686Orientation.signs 24 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90)) = box27686_26_gram341_run64 := by decide +kernel

private theorem box27686_26_gram341_run : box27686_26_gram340_left.bind (run row27686Orientation.signs 88 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90b490b7a8b265b065b084b093b483b573817384a1ba81b78187418041b398b198b79492a3b1939873817360528471874150419731503142a0a94097409140b39842a787a380a38493a9839873a2739273527381739043987154715371a341a04140319740321087a32173a0739143904375a1a471a37143719741703121303210) = box27686_26_gram341_run64 :=
  run_from_eq row27686Orientation.signs 32 56 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90b490b7a8b265b065b084b093b483b573817384a1ba81b78187418041b398b198b79492a3b1939873817360528471874150419731503142a0a94097409140b39842a787a380a38493a9839873a2739273527381739043987154715371a341a04140319740321087a32173a0739143904375a1a471a37143719741703121303210 box27686_26_gram341_run0_eq (run_from_eq row27686Orientation.signs 32 24 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90b490b7a8b265b065b084b093b483b573817384a1ba81b78187418041b398b198b79492a3b1939873817360528471874150419731503142a0a94097409140b398 box27686_26_gram341_run32_eq (box27686_26_gram341_run64_eq))

def box27686_26_gram341 : Tree 12 := .close 88 0xb562b532b281b190b3a852b6b175b265b065b284b184b08482a3b793b783b57382738173b792b35287a184a18741ba90b490b7a8b265b065b084b093b483b573817384a1ba81b78187418041b398b198b79492a3b1939873817360528471874150419731503142a0a94097409140b39842a787a380a38493a9839873a2739273527381739043987154715371a341a04140319740321087a32173a0739143904375a1a471a37143719741703121303210
private theorem box27686_26_gram341_checked : box27686_26_gram341.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram340_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram341_run (by decide +kernel)

private def box27686_26_gram342_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram340_right.bind (run row27686Orientation.signs 32 0xa675527321737632213032102173635221303210527321732130321096a19741a621a940984091402130321061a580a38493a983a2732173a653904363529871847153719741a04197314031914021306320321087a352732173a073807391439043605287a175a1a471a371537143713210))).map Grid.toRows)
private def box27686_26_gram342_run0 : Option (Grid 12) := box27686_26_gram342_run0Rows.map Grid.ofRows
private theorem box27686_26_gram342_run0_eq : (box27686_26_gram340_right.bind (run row27686Orientation.signs 32 0xa675527321737632213032102173635221303210527321732130321096a19741a621a940984091402130321061a580a38493a983a2732173a653904363529871847153719741a04197314031914021306320321087a352732173a073807391439043605287a175a1a471a371537143713210)) = box27686_26_gram342_run0 := by decide +kernel

private def box27686_26_gram342_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram342_run0.bind (run row27686Orientation.signs 25 0xa675527321737632213032102173635221303210527321732130321096a19741a621a940984091402130321061a580a38493))).map Grid.toRows)
private def box27686_26_gram342_run32 : Option (Grid 12) := box27686_26_gram342_run32Rows.map Grid.ofRows
private theorem box27686_26_gram342_run32_eq : (box27686_26_gram342_run0.bind (run row27686Orientation.signs 25 0xa675527321737632213032102173635221303210527321732130321096a19741a621a940984091402130321061a580a38493)) = box27686_26_gram342_run32 := by decide +kernel

private theorem box27686_26_gram342_run : box27686_26_gram340_right.bind (run row27686Orientation.signs 57 0xa675527321737632213032102173635221303210527321732130321096a19741a621a940984091402130321061a580a38493a983a2732173a653904363529871847153719741a04197314031914021306320321087a352732173a073807391439043605287a175a1a471a371537143713210) = box27686_26_gram342_run32 :=
  run_from_eq row27686Orientation.signs 32 25 0xa675527321737632213032102173635221303210527321732130321096a19741a621a940984091402130321061a580a38493a983a2732173a653904363529871847153719741a04197314031914021306320321087a352732173a073807391439043605287a175a1a471a371537143713210 box27686_26_gram342_run0_eq (box27686_26_gram342_run32_eq)

private def box27686_26_gram342_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram342_run32 0 0 3 7 (-32766981835591) false).map Grid.toRows)
private def box27686_26_gram342_left : Option (Grid 12) := box27686_26_gram342_leftRows.map Grid.ofRows
private theorem box27686_26_gram342_left_eq : splitChild? row27686Orientation.signs box27686_26_gram342_run32 0 0 3 7 (-32766981835591) false = box27686_26_gram342_left := by decide +kernel

private def box27686_26_gram342_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_26_gram342_run32 0 0 3 7 (-32766981835591) true).map Grid.toRows)
private def box27686_26_gram342_right : Option (Grid 12) := box27686_26_gram342_rightRows.map Grid.ofRows
private theorem box27686_26_gram342_right_eq : splitChild? row27686Orientation.signs box27686_26_gram342_run32 0 0 3 7 (-32766981835591) true = box27686_26_gram342_right := by decide +kernel

private def box27686_26_gram343_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram342_left.bind (run row27686Orientation.signs 1 0x3174))).map Grid.toRows)
private def box27686_26_gram343_run0 : Option (Grid 12) := box27686_26_gram343_run0Rows.map Grid.ofRows
private theorem box27686_26_gram343_run0_eq : (box27686_26_gram342_left.bind (run row27686Orientation.signs 1 0x3174)) = box27686_26_gram343_run0 := by decide +kernel

private theorem box27686_26_gram343_run : box27686_26_gram342_left.bind (run row27686Orientation.signs 1 0x3174) = box27686_26_gram343_run0 :=
  box27686_26_gram343_run0_eq

def box27686_26_gram343 : Tree 12 := .close 1 0x3174
private theorem box27686_26_gram343_checked : box27686_26_gram343.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram342_left = true :=
  Tree.checkToFrom_close_eq box27686_26_gram343_run (by decide +kernel)

private def box27686_26_gram344_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram342_right.bind (run row27686Orientation.signs 32 0x615363826182813282618621632161902130321086b996b861a596a382a39873a273827381732173a6536072635260527032537197418741a62186216321a94091402130321086b961a587a396a375a390a38493a9839873a2738273527381732173a0735073a65376536352a3717031632121303210))).map Grid.toRows)
private def box27686_26_gram344_run0 : Option (Grid 12) := box27686_26_gram344_run0Rows.map Grid.ofRows
private theorem box27686_26_gram344_run0_eq : (box27686_26_gram342_right.bind (run row27686Orientation.signs 32 0x615363826182813282618621632161902130321086b996b861a596a382a39873a273827381732173a6536072635260527032537197418741a62186216321a94091402130321086b961a587a396a375a390a38493a9839873a2738273527381732173a0735073a65376536352a3717031632121303210)) = box27686_26_gram344_run0 := by decide +kernel

private def box27686_26_gram344_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_26_gram344_run0.bind (run row27686Orientation.signs 27 0x615363826182813282618621632161902130321086b996b861a596a382a39873a273827381732173a653607263526052703253719741))).map Grid.toRows)
private def box27686_26_gram344_run32 : Option (Grid 12) := box27686_26_gram344_run32Rows.map Grid.ofRows
private theorem box27686_26_gram344_run32_eq : (box27686_26_gram344_run0.bind (run row27686Orientation.signs 27 0x615363826182813282618621632161902130321086b996b861a596a382a39873a273827381732173a653607263526052703253719741)) = box27686_26_gram344_run32 := by decide +kernel

private theorem box27686_26_gram344_run : box27686_26_gram342_right.bind (run row27686Orientation.signs 59 0x615363826182813282618621632161902130321086b996b861a596a382a39873a273827381732173a6536072635260527032537197418741a62186216321a94091402130321086b961a587a396a375a390a38493a9839873a2738273527381732173a0735073a65376536352a3717031632121303210) = box27686_26_gram344_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x615363826182813282618621632161902130321086b996b861a596a382a39873a273827381732173a6536072635260527032537197418741a62186216321a94091402130321086b961a587a396a375a390a38493a9839873a2738273527381732173a0735073a65376536352a3717031632121303210 box27686_26_gram344_run0_eq (box27686_26_gram344_run32_eq)

def box27686_26_gram344 : Tree 12 := .close 59 0x615363826182813282618621632161902130321086b996b861a596a382a39873a273827381732173a6536072635260527032537197418741a62186216321a94091402130321086b961a587a396a375a390a38493a9839873a2738273527381732173a0735073a65376536352a3717031632121303210
private theorem box27686_26_gram344_checked : box27686_26_gram344.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram342_right = true :=
  Tree.checkToFrom_close_eq box27686_26_gram344_run (by decide +kernel)

def box27686_26_gram342 : Tree 12 := .split 57 0xa675527321737632213032102173635221303210527321732130321096a19741a621a940984091402130321061a580a38493a983a2732173a653904363529871847153719741a04197314031914021306320321087a352732173a073807391439043605287a175a1a471a371537143713210 3 7 (-32766981835591) box27686_26_gram343 box27686_26_gram344
private theorem box27686_26_gram342_checked : box27686_26_gram342.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram340_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram342_run box27686_26_gram342_left_eq box27686_26_gram342_right_eq box27686_26_gram343_checked box27686_26_gram344_checked

def box27686_26_gram340 : Tree 12 := .split 18 0x213052732173321021732130321021732130321021735073537121303210217375a13210 1 7 (-84273847033509) box27686_26_gram341 box27686_26_gram342
private theorem box27686_26_gram340_checked : box27686_26_gram340.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram336_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram340_run box27686_26_gram340_left_eq box27686_26_gram340_right_eq box27686_26_gram341_checked box27686_26_gram342_checked

def box27686_26_gram336 : Tree 12 := .split 4 0x2130217370313270 1 10 (106910469005980) box27686_26_gram337 box27686_26_gram340
private theorem box27686_26_gram336_checked : box27686_26_gram336.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram334_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram336_run box27686_26_gram336_left_eq box27686_26_gram336_right_eq box27686_26_gram337_checked box27686_26_gram340_checked

def box27686_26_gram334 : Tree 12 := .split 9 0x9140849398317031403187a39143a3714371 3 7 (-38473999629800) box27686_26_gram335 box27686_26_gram336
private theorem box27686_26_gram334_checked : box27686_26_gram334.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram328_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram334_run box27686_26_gram334_left_eq box27686_26_gram334_right_eq box27686_26_gram335_checked box27686_26_gram336_checked

def box27686_26_gram328 : Tree 12 := .split 7 0x914040314371437575a154a1a471 1 7 (-95592158019745) box27686_26_gram329 box27686_26_gram334
private theorem box27686_26_gram328_checked : box27686_26_gram328.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram322_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram328_run box27686_26_gram328_left_eq box27686_26_gram328_right_eq box27686_26_gram329_checked box27686_26_gram334_checked

def box27686_26_gram322 : Tree 12 := .split 0 0x0 1 10 (95592158019744) box27686_26_gram323 box27686_26_gram328
private theorem box27686_26_gram322_checked : box27686_26_gram322.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram316_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram322_run box27686_26_gram322_left_eq box27686_26_gram322_right_eq box27686_26_gram323_checked box27686_26_gram328_checked

def box27686_26_gram316 : Tree 12 := .split 0 0x0 3 7 (-50643487233730) box27686_26_gram317 box27686_26_gram322
theorem box27686_26_gram316_checked : box27686_26_gram316.checkToFrom row27686Orientation.signs (fun _ => false) box27686_26_gram304_right = true :=
  Tree.checkToFrom_split_eq box27686_26_gram316_run box27686_26_gram316_left_eq box27686_26_gram316_right_eq box27686_26_gram317_checked box27686_26_gram322_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
