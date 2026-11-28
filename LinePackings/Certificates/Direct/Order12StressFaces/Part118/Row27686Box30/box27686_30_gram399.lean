module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box30.Bounds

/-! # Gram checks for row 27686 on coherence interval 30

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_30_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram398_left.bind (run row27686Orientation.signs 2 0x91434371))).map Grid.toRows)
private def box27686_30_gram399_run0 : Option (Grid 12) := box27686_30_gram399_run0Rows.map Grid.ofRows
private theorem box27686_30_gram399_run0_eq : (box27686_30_gram398_left.bind (run row27686Orientation.signs 2 0x91434371)) = box27686_30_gram399_run0 := by decide +kernel

private theorem box27686_30_gram399_run : box27686_30_gram398_left.bind (run row27686Orientation.signs 2 0x91434371) = box27686_30_gram399_run0 :=
  box27686_30_gram399_run0_eq

private def box27686_30_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram399_run0 0 0 3 7 (-13386241291612) false).map Grid.toRows)
private def box27686_30_gram399_left : Option (Grid 12) := box27686_30_gram399_leftRows.map Grid.ofRows
private theorem box27686_30_gram399_left_eq : splitChild? row27686Orientation.signs box27686_30_gram399_run0 0 0 3 7 (-13386241291612) false = box27686_30_gram399_left := by decide +kernel

private def box27686_30_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram399_run0 0 0 3 7 (-13386241291612) true).map Grid.toRows)
private def box27686_30_gram399_right : Option (Grid 12) := box27686_30_gram399_rightRows.map Grid.ofRows
private theorem box27686_30_gram399_right_eq : splitChild? row27686Orientation.signs box27686_30_gram399_run0 0 0 3 7 (-13386241291612) true = box27686_30_gram399_right := by decide +kernel

private def box27686_30_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram399_left.bind (run row27686Orientation.signs 7 0x9140403187a39143a37143717031))).map Grid.toRows)
private def box27686_30_gram400_run0 : Option (Grid 12) := box27686_30_gram400_run0Rows.map Grid.ofRows
private theorem box27686_30_gram400_run0_eq : (box27686_30_gram399_left.bind (run row27686Orientation.signs 7 0x9140403187a39143a37143717031)) = box27686_30_gram400_run0 := by decide +kernel

private theorem box27686_30_gram400_run : box27686_30_gram399_left.bind (run row27686Orientation.signs 7 0x9140403187a39143a37143717031) = box27686_30_gram400_run0 :=
  box27686_30_gram400_run0_eq

private def box27686_30_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram400_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram400_left : Option (Grid 12) := box27686_30_gram400_leftRows.map Grid.ofRows
private theorem box27686_30_gram400_left_eq : splitChild? row27686Orientation.signs box27686_30_gram400_run0 0 0 1 10 (108467895340888) false = box27686_30_gram400_left := by decide +kernel

private def box27686_30_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram400_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram400_right : Option (Grid 12) := box27686_30_gram400_rightRows.map Grid.ofRows
private theorem box27686_30_gram400_right_eq : splitChild? row27686Orientation.signs box27686_30_gram400_run0 0 0 1 10 (108467895340888) true = box27686_30_gram400_right := by decide +kernel

private def box27686_30_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram400_left.bind (run row27686Orientation.signs 32 0x7193978387a18190981071949174978390839873807387a197319173817387a180918741917484939783817387a184a1874198408493817387a184a18471981084738173807387a1a471))).map Grid.toRows)
private def box27686_30_gram401_run0 : Option (Grid 12) := box27686_30_gram401_run0Rows.map Grid.ofRows
private theorem box27686_30_gram401_run0_eq : (box27686_30_gram400_left.bind (run row27686Orientation.signs 32 0x7193978387a18190981071949174978390839873807387a197319173817387a180918741917484939783817387a184a1874198408493817387a184a18471981084738173807387a1a471)) = box27686_30_gram401_run0 := by decide +kernel

private def box27686_30_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram401_run0.bind (run row27686Orientation.signs 5 0x7193978387a181909810))).map Grid.toRows)
private def box27686_30_gram401_run32 : Option (Grid 12) := box27686_30_gram401_run32Rows.map Grid.ofRows
private theorem box27686_30_gram401_run32_eq : (box27686_30_gram401_run0.bind (run row27686Orientation.signs 5 0x7193978387a181909810)) = box27686_30_gram401_run32 := by decide +kernel

private theorem box27686_30_gram401_run : box27686_30_gram400_left.bind (run row27686Orientation.signs 37 0x7193978387a18190981071949174978390839873807387a197319173817387a180918741917484939783817387a184a1874198408493817387a184a18471981084738173807387a1a471) = box27686_30_gram401_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x7193978387a18190981071949174978390839873807387a197319173817387a180918741917484939783817387a184a1874198408493817387a184a18471981084738173807387a1a471 box27686_30_gram401_run0_eq (box27686_30_gram401_run32_eq)

def box27686_30_gram401 : Tree 12 := .close 37 0x7193978387a18190981071949174978390839873807387a197319173817387a180918741917484939783817387a184a1874198408493817387a184a18471981084738173807387a1a471
private theorem box27686_30_gram401_checked : box27686_30_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram400_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram401_run (by decide +kernel)

private theorem box27686_30_gram402_run : box27686_30_gram400_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram400_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram400_right

private def box27686_30_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram400_right 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram402_left : Option (Grid 12) := box27686_30_gram402_leftRows.map Grid.ofRows
private theorem box27686_30_gram402_left_eq : splitChild? row27686Orientation.signs box27686_30_gram400_right 0 0 1 7 (-108467895340889) false = box27686_30_gram402_left := by decide +kernel

private def box27686_30_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram400_right 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram402_right : Option (Grid 12) := box27686_30_gram402_rightRows.map Grid.ofRows
private theorem box27686_30_gram402_right_eq : splitChild? row27686Orientation.signs box27686_30_gram400_right 0 0 1 7 (-108467895340889) true = box27686_30_gram402_right := by decide +kernel

private def box27686_30_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram402_left.bind (run row27686Orientation.signs 22 0x40a880a4a0948493a98398738073809198717051a341a0415041974087a3a073914375a1a471a37143719741))).map Grid.toRows)
private def box27686_30_gram403_run0 : Option (Grid 12) := box27686_30_gram403_run0Rows.map Grid.ofRows
private theorem box27686_30_gram403_run0_eq : (box27686_30_gram402_left.bind (run row27686Orientation.signs 22 0x40a880a4a0948493a98398738073809198717051a341a0415041974087a3a073914375a1a471a37143719741)) = box27686_30_gram403_run0 := by decide +kernel

private theorem box27686_30_gram403_run : box27686_30_gram402_left.bind (run row27686Orientation.signs 22 0x40a880a4a0948493a98398738073809198717051a341a0415041974087a3a073914375a1a471a37143719741) = box27686_30_gram403_run0 :=
  box27686_30_gram403_run0_eq

def box27686_30_gram403 : Tree 12 := .close 22 0x40a880a4a0948493a98398738073809198717051a341a0415041974087a3a073914375a1a471a37143719741
private theorem box27686_30_gram403_checked : box27686_30_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram403_run (by decide +kernel)

private def box27686_30_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram402_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1817387a185718741b193b7838173847187419740b398b794849397839873527381739871537140313270974087a375a1a371437197417031))).map Grid.toRows)
private def box27686_30_gram404_run0 : Option (Grid 12) := box27686_30_gram404_run0Rows.map Grid.ofRows
private theorem box27686_30_gram404_run0_eq : (box27686_30_gram402_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1817387a185718741b193b7838173847187419740b398b794849397839873527381739871537140313270974087a375a1a371437197417031)) = box27686_30_gram404_run0 := by decide +kernel

private def box27686_30_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram404_run0.bind (run row27686Orientation.signs 12 0x52b6b265b573b273b753b781b398b198b785b79491749783))).map Grid.toRows)
private def box27686_30_gram404_run32 : Option (Grid 12) := box27686_30_gram404_run32Rows.map Grid.ofRows
private theorem box27686_30_gram404_run32_eq : (box27686_30_gram404_run0.bind (run row27686Orientation.signs 12 0x52b6b265b573b273b753b781b398b198b785b79491749783)) = box27686_30_gram404_run32 := by decide +kernel

private theorem box27686_30_gram404_run : box27686_30_gram402_right.bind (run row27686Orientation.signs 44 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1817387a185718741b193b7838173847187419740b398b794849397839873527381739871537140313270974087a375a1a371437197417031) = box27686_30_gram404_run32 :=
  run_from_eq row27686Orientation.signs 32 12 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1817387a185718741b193b7838173847187419740b398b794849397839873527381739871537140313270974087a375a1a371437197417031 box27686_30_gram404_run0_eq (box27686_30_gram404_run32_eq)

def box27686_30_gram404 : Tree 12 := .close 44 0x52b6b265b573b273b753b781b398b198b785b794917497839873b573857387a1817387a185718741b193b7838173847187419740b398b794849397839873527381739871537140313270974087a375a1a371437197417031
private theorem box27686_30_gram404_checked : box27686_30_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram402_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram404_run (by decide +kernel)

def box27686_30_gram402 : Tree 12 := .split 0 0x0 1 7 (-108467895340889) box27686_30_gram403 box27686_30_gram404
private theorem box27686_30_gram402_checked : box27686_30_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram402_run box27686_30_gram402_left_eq box27686_30_gram402_right_eq box27686_30_gram403_checked box27686_30_gram404_checked

def box27686_30_gram400 : Tree 12 := .split 7 0x9140403187a39143a37143717031 1 10 (108467895340888) box27686_30_gram401 box27686_30_gram402
private theorem box27686_30_gram400_checked : box27686_30_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram399_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram400_run box27686_30_gram400_left_eq box27686_30_gram400_right_eq box27686_30_gram401_checked box27686_30_gram402_checked

private def box27686_30_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram399_right.bind (run row27686Orientation.signs 1 0x7031))).map Grid.toRows)
private def box27686_30_gram405_run0 : Option (Grid 12) := box27686_30_gram405_run0Rows.map Grid.ofRows
private theorem box27686_30_gram405_run0_eq : (box27686_30_gram399_right.bind (run row27686Orientation.signs 1 0x7031)) = box27686_30_gram405_run0 := by decide +kernel

private theorem box27686_30_gram405_run : box27686_30_gram399_right.bind (run row27686Orientation.signs 1 0x7031) = box27686_30_gram405_run0 :=
  box27686_30_gram405_run0_eq

private def box27686_30_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram405_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram405_left : Option (Grid 12) := box27686_30_gram405_leftRows.map Grid.ofRows
private theorem box27686_30_gram405_left_eq : splitChild? row27686Orientation.signs box27686_30_gram405_run0 0 0 1 10 (108467895340888) false = box27686_30_gram405_left := by decide +kernel

private def box27686_30_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram405_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram405_right : Option (Grid 12) := box27686_30_gram405_rightRows.map Grid.ofRows
private theorem box27686_30_gram405_right_eq : splitChild? row27686Orientation.signs box27686_30_gram405_run0 0 0 1 10 (108467895340888) true = box27686_30_gram405_right := by decide +kernel

private def box27686_30_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram405_left.bind (run row27686Orientation.signs 32 0x987387a19731813071a881a77194917487938193978398739173807387a180919731917497839173817387a18741984084939783817387a184a18471981084738173807387a187a3a471a371))).map Grid.toRows)
private def box27686_30_gram406_run0 : Option (Grid 12) := box27686_30_gram406_run0Rows.map Grid.ofRows
private theorem box27686_30_gram406_run0_eq : (box27686_30_gram405_left.bind (run row27686Orientation.signs 32 0x987387a19731813071a881a77194917487938193978398739173807387a180919731917497839173817387a18741984084939783817387a184a18471981084738173807387a187a3a471a371)) = box27686_30_gram406_run0 := by decide +kernel

private def box27686_30_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram406_run0.bind (run row27686Orientation.signs 6 0x987387a19731813071a881a7))).map Grid.toRows)
private def box27686_30_gram406_run32 : Option (Grid 12) := box27686_30_gram406_run32Rows.map Grid.ofRows
private theorem box27686_30_gram406_run32_eq : (box27686_30_gram406_run0.bind (run row27686Orientation.signs 6 0x987387a19731813071a881a7)) = box27686_30_gram406_run32 := by decide +kernel

private theorem box27686_30_gram406_run : box27686_30_gram405_left.bind (run row27686Orientation.signs 38 0x987387a19731813071a881a77194917487938193978398739173807387a180919731917497839173817387a18741984084939783817387a184a18471981084738173807387a187a3a471a371) = box27686_30_gram406_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x987387a19731813071a881a77194917487938193978398739173807387a180919731917497839173817387a18741984084939783817387a184a18471981084738173807387a187a3a471a371 box27686_30_gram406_run0_eq (box27686_30_gram406_run32_eq)

def box27686_30_gram406 : Tree 12 := .close 38 0x987387a19731813071a881a77194917487938193978398739173807387a180919731917497839173817387a18741984084939783817387a184a18471981084738173807387a187a3a471a371
private theorem box27686_30_gram406_checked : box27686_30_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram405_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram406_run (by decide +kernel)

private theorem box27686_30_gram407_run : box27686_30_gram405_right.bind (run row27686Orientation.signs 0 0x0) = box27686_30_gram405_right :=
  run_from_zero row27686Orientation.signs 0 box27686_30_gram405_right

private def box27686_30_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram405_right 0 0 1 7 (-108467895340889) false).map Grid.toRows)
private def box27686_30_gram407_left : Option (Grid 12) := box27686_30_gram407_leftRows.map Grid.ofRows
private theorem box27686_30_gram407_left_eq : splitChild? row27686Orientation.signs box27686_30_gram405_right 0 0 1 7 (-108467895340889) false = box27686_30_gram407_left := by decide +kernel

private def box27686_30_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram405_right 0 0 1 7 (-108467895340889) true).map Grid.toRows)
private def box27686_30_gram407_right : Option (Grid 12) := box27686_30_gram407_rightRows.map Grid.ofRows
private theorem box27686_30_gram407_right_eq : splitChild? row27686Orientation.signs box27686_30_gram405_right 0 0 1 7 (-108467895340889) true = box27686_30_gram407_right := by decide +kernel

private def box27686_30_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram407_left.bind (run row27686Orientation.signs 18 0x40a880a7a09487938493a983987380739870974087a380a3a073a471a371437197417031))).map Grid.toRows)
private def box27686_30_gram408_run0 : Option (Grid 12) := box27686_30_gram408_run0Rows.map Grid.ofRows
private theorem box27686_30_gram408_run0_eq : (box27686_30_gram407_left.bind (run row27686Orientation.signs 18 0x40a880a7a09487938493a983987380739870974087a380a3a073a471a371437197417031)) = box27686_30_gram408_run0 := by decide +kernel

private theorem box27686_30_gram408_run : box27686_30_gram407_left.bind (run row27686Orientation.signs 18 0x40a880a7a09487938493a983987380739870974087a380a3a073a471a371437197417031) = box27686_30_gram408_run0 :=
  box27686_30_gram408_run0_eq

def box27686_30_gram408 : Tree 12 := .close 18 0x40a880a7a09487938493a983987380739870974087a380a3a073a471a371437197417031
private theorem box27686_30_gram408_checked : box27686_30_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram408_run (by decide +kernel)

private def box27686_30_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram407_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b732b781b398b198b785b265b794917497839873b573857387a1b781857197418741b198b183917381738741b398b794917498a38493978398738471a9409840974087a38493a9835273817380735371a341a041973140313270981087a380a3a073914375a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram409_run0 : Option (Grid 12) := box27686_30_gram409_run0Rows.map Grid.ofRows
private theorem box27686_30_gram409_run0_eq : (box27686_30_gram407_right.bind (run row27686Orientation.signs 32 0x52b6b573b273b753b732b781b398b198b785b265b794917497839873b573857387a1b781857197418741b198b183917381738741b398b794917498a38493978398738471a9409840974087a38493a9835273817380735371a341a041973140313270981087a380a3a073914375a1a471a37143717031)) = box27686_30_gram409_run0 := by decide +kernel

private def box27686_30_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram409_run0.bind (run row27686Orientation.signs 27 0x52b6b573b273b753b732b781b398b198b785b265b794917497839873b573857387a1b781857197418741b198b183917381738741b398))).map Grid.toRows)
private def box27686_30_gram409_run32 : Option (Grid 12) := box27686_30_gram409_run32Rows.map Grid.ofRows
private theorem box27686_30_gram409_run32_eq : (box27686_30_gram409_run0.bind (run row27686Orientation.signs 27 0x52b6b573b273b753b732b781b398b198b785b265b794917497839873b573857387a1b781857197418741b198b183917381738741b398)) = box27686_30_gram409_run32 := by decide +kernel

private theorem box27686_30_gram409_run : box27686_30_gram407_right.bind (run row27686Orientation.signs 59 0x52b6b573b273b753b732b781b398b198b785b265b794917497839873b573857387a1b781857197418741b198b183917381738741b398b794917498a38493978398738471a9409840974087a38493a9835273817380735371a341a041973140313270981087a380a3a073914375a1a471a37143717031) = box27686_30_gram409_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x52b6b573b273b753b732b781b398b198b785b265b794917497839873b573857387a1b781857197418741b198b183917381738741b398b794917498a38493978398738471a9409840974087a38493a9835273817380735371a341a041973140313270981087a380a3a073914375a1a471a37143717031 box27686_30_gram409_run0_eq (box27686_30_gram409_run32_eq)

def box27686_30_gram409 : Tree 12 := .close 59 0x52b6b573b273b753b732b781b398b198b785b265b794917497839873b573857387a1b781857197418741b198b183917381738741b398b794917498a38493978398738471a9409840974087a38493a9835273817380735371a341a041973140313270981087a380a3a073914375a1a471a37143717031
private theorem box27686_30_gram409_checked : box27686_30_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram407_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram409_run (by decide +kernel)

def box27686_30_gram407 : Tree 12 := .split 0 0x0 1 7 (-108467895340889) box27686_30_gram408 box27686_30_gram409
private theorem box27686_30_gram407_checked : box27686_30_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram405_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram407_run box27686_30_gram407_left_eq box27686_30_gram407_right_eq box27686_30_gram408_checked box27686_30_gram409_checked

def box27686_30_gram405 : Tree 12 := .split 1 0x7031 1 10 (108467895340888) box27686_30_gram406 box27686_30_gram407
private theorem box27686_30_gram405_checked : box27686_30_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram399_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram405_run box27686_30_gram405_left_eq box27686_30_gram405_right_eq box27686_30_gram406_checked box27686_30_gram407_checked

def box27686_30_gram399 : Tree 12 := .split 2 0x91434371 3 7 (-13386241291612) box27686_30_gram400 box27686_30_gram405
theorem box27686_30_gram399_checked : box27686_30_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram398_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram399_run box27686_30_gram399_left_eq box27686_30_gram399_right_eq box27686_30_gram400_checked box27686_30_gram405_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
