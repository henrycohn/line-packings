module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box25.Bounds

/-! # Gram checks for row 27686 on coherence interval 25

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_25_gram365_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram364_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram365_run0 : Option (Grid 12) := box27686_25_gram365_run0Rows.map Grid.ofRows
private theorem box27686_25_gram365_run0_eq : (box27686_25_gram364_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_25_gram365_run0 := by decide +kernel

private theorem box27686_25_gram365_run : box27686_25_gram364_left.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_25_gram365_run0 :=
  box27686_25_gram365_run0_eq

private def box27686_25_gram365_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram365_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram365_left : Option (Grid 12) := box27686_25_gram365_leftRows.map Grid.ofRows
private theorem box27686_25_gram365_left_eq : splitChild? row27686Orientation.signs box27686_25_gram365_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram365_left := by decide +kernel

private def box27686_25_gram365_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram365_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram365_right : Option (Grid 12) := box27686_25_gram365_rightRows.map Grid.ofRows
private theorem box27686_25_gram365_right_eq : splitChild? row27686Orientation.signs box27686_25_gram365_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram365_right := by decide +kernel

private def box27686_25_gram366_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram365_left.bind (run row27686Orientation.signs 21 0x87a1874171848174849387a1984098108173807387a184718473817387a187a3a3419143a47143717031))).map Grid.toRows)
private def box27686_25_gram366_run0 : Option (Grid 12) := box27686_25_gram366_run0Rows.map Grid.ofRows
private theorem box27686_25_gram366_run0_eq : (box27686_25_gram365_left.bind (run row27686Orientation.signs 21 0x87a1874171848174849387a1984098108173807387a184718473817387a187a3a3419143a47143717031)) = box27686_25_gram366_run0 := by decide +kernel

private theorem box27686_25_gram366_run : box27686_25_gram365_left.bind (run row27686Orientation.signs 21 0x87a1874171848174849387a1984098108173807387a184718473817387a187a3a3419143a47143717031) = box27686_25_gram366_run0 :=
  box27686_25_gram366_run0_eq

def box27686_25_gram366 : Tree 12 := .close 21 0x87a1874171848174849387a1984098108173807387a184718473817387a187a3a3419143a47143717031
private theorem box27686_25_gram366_checked : box27686_25_gram366.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram365_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram366_run (by decide +kernel)

private def box27686_25_gram367_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram365_right.bind (run row27686Orientation.signs 32 0xb1939783b083817387a1b39891749783817387a1874198408041973184938173807387a18471984084938173807387a184719831403184738173914387a14371437587a375a1a3717031))).map Grid.toRows)
private def box27686_25_gram367_run0 : Option (Grid 12) := box27686_25_gram367_run0Rows.map Grid.ofRows
private theorem box27686_25_gram367_run0_eq : (box27686_25_gram365_right.bind (run row27686Orientation.signs 32 0xb1939783b083817387a1b39891749783817387a1874198408041973184938173807387a18471984084938173807387a184719831403184738173914387a14371437587a375a1a3717031)) = box27686_25_gram367_run0 := by decide +kernel

private def box27686_25_gram367_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram367_run0.bind (run row27686Orientation.signs 5 0xb1939783b083817387a1))).map Grid.toRows)
private def box27686_25_gram367_run32 : Option (Grid 12) := box27686_25_gram367_run32Rows.map Grid.ofRows
private theorem box27686_25_gram367_run32_eq : (box27686_25_gram367_run0.bind (run row27686Orientation.signs 5 0xb1939783b083817387a1)) = box27686_25_gram367_run32 := by decide +kernel

private theorem box27686_25_gram367_run : box27686_25_gram365_right.bind (run row27686Orientation.signs 37 0xb1939783b083817387a1b39891749783817387a1874198408041973184938173807387a18471984084938173807387a184719831403184738173914387a14371437587a375a1a3717031) = box27686_25_gram367_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb1939783b083817387a1b39891749783817387a1874198408041973184938173807387a18471984084938173807387a184719831403184738173914387a14371437587a375a1a3717031 box27686_25_gram367_run0_eq (box27686_25_gram367_run32_eq)

private def box27686_25_gram367_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram367_run32 0 0 3 7 (-15735491598025) false).map Grid.toRows)
private def box27686_25_gram367_left : Option (Grid 12) := box27686_25_gram367_leftRows.map Grid.ofRows
private theorem box27686_25_gram367_left_eq : splitChild? row27686Orientation.signs box27686_25_gram367_run32 0 0 3 7 (-15735491598025) false = box27686_25_gram367_left := by decide +kernel

private def box27686_25_gram367_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram367_run32 0 0 3 7 (-15735491598025) true).map Grid.toRows)
private def box27686_25_gram367_right : Option (Grid 12) := box27686_25_gram367_rightRows.map Grid.ofRows
private theorem box27686_25_gram367_right_eq : splitChild? row27686Orientation.signs box27686_25_gram367_run32 0 0 3 7 (-15735491598025) true = box27686_25_gram367_right := by decide +kernel

private def box27686_25_gram368_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram367_left.bind (run row27686Orientation.signs 32 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b57382735273917381738073703287a175a143918091b781b481847153718741973132708230b398b1984287b79471947094b184917497839083987382739173817387a18091874197314231403191748493978391738173217387a143718741973170313270))).map Grid.toRows)
private def box27686_25_gram368_run0 : Option (Grid 12) := box27686_25_gram368_run0Rows.map Grid.ofRows
private theorem box27686_25_gram368_run0_eq : (box27686_25_gram367_left.bind (run row27686Orientation.signs 32 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b57382735273917381738073703287a175a143918091b781b481847153718741973132708230b398b1984287b79471947094b184917497839083987382739173817387a18091874197314231403191748493978391738173217387a143718741973170313270)) = box27686_25_gram368_run0 := by decide +kernel

private def box27686_25_gram368_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram368_run0.bind (run row27686Orientation.signs 32 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b57382735273917381738073703287a175a143918091b781b481847153718741973132708230))).map Grid.toRows)
private def box27686_25_gram368_run32 : Option (Grid 12) := box27686_25_gram368_run32Rows.map Grid.ofRows
private theorem box27686_25_gram368_run32_eq : (box27686_25_gram368_run0.bind (run row27686Orientation.signs 32 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b57382735273917381738073703287a175a143918091b781b481847153718741973132708230)) = box27686_25_gram368_run32 := by decide +kernel

private def box27686_25_gram368_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram368_run32.bind (run row27686Orientation.signs 21 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398))).map Grid.toRows)
private def box27686_25_gram368_run64 : Option (Grid 12) := box27686_25_gram368_run64Rows.map Grid.ofRows
private theorem box27686_25_gram368_run64_eq : (box27686_25_gram368_run32.bind (run row27686Orientation.signs 21 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398)) = box27686_25_gram368_run64 := by decide +kernel

private theorem box27686_25_gram368_run : box27686_25_gram367_left.bind (run row27686Orientation.signs 85 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b57382735273917381738073703287a175a143918091b781b481847153718741973132708230b398b1984287b79471947094b184917497839083987382739173817387a18091874197314231403191748493978391738173217387a143718741973170313270) = box27686_25_gram368_run64 :=
  run_from_eq row27686Orientation.signs 32 53 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b57382735273917381738073703287a175a143918091b781b481847153718741973132708230b398b1984287b79471947094b184917497839083987382739173817387a18091874197314231403191748493978391738173217387a143718741973170313270 box27686_25_gram368_run0_eq (run_from_eq row27686Orientation.signs 32 21 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b57382735273917381738073703287a175a143918091b781b481847153718741973132708230 box27686_25_gram368_run32_eq (box27686_25_gram368_run64_eq))

def box27686_25_gram368 : Tree 12 := .close 85 0x52b6b265b2848493b57382735273753287a175a14391b7814281847153718741b490327082302130b398b198b098428752b671947094b284b08491748493978390839873b57382735273917381738073703287a175a143918091b781b481847153718741973132708230b398b1984287b79471947094b184917497839083987382739173817387a18091874197314231403191748493978391738173217387a143718741973170313270
private theorem box27686_25_gram368_checked : box27686_25_gram368.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram367_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram368_run (by decide +kernel)

private def box27686_25_gram369_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram367_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b75375a1b78153713270b398b198b794719487939873917397317031719470949174978390839173817387a180919731))).map Grid.toRows)
private def box27686_25_gram369_run0 : Option (Grid 12) := box27686_25_gram369_run0Rows.map Grid.ofRows
private theorem box27686_25_gram369_run0_eq : (box27686_25_gram367_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b75375a1b78153713270b398b198b794719487939873917397317031719470949174978390839173817387a180919731)) = box27686_25_gram369_run0 := by decide +kernel

private theorem box27686_25_gram369_run : box27686_25_gram367_right.bind (run row27686Orientation.signs 29 0x52b6b265b573b2735273b75375a1b78153713270b398b198b794719487939873917397317031719470949174978390839173817387a180919731) = box27686_25_gram369_run0 :=
  box27686_25_gram369_run0_eq

def box27686_25_gram369 : Tree 12 := .close 29 0x52b6b265b573b2735273b75375a1b78153713270b398b198b794719487939873917397317031719470949174978390839173817387a180919731
private theorem box27686_25_gram369_checked : box27686_25_gram369.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram367_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram369_run (by decide +kernel)

def box27686_25_gram367 : Tree 12 := .split 37 0xb1939783b083817387a1b39891749783817387a1874198408041973184938173807387a18471984084938173807387a184719831403184738173914387a14371437587a375a1a3717031 3 7 (-15735491598025) box27686_25_gram368 box27686_25_gram369
private theorem box27686_25_gram367_checked : box27686_25_gram367.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram365_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram367_run box27686_25_gram367_left_eq box27686_25_gram367_right_eq box27686_25_gram368_checked box27686_25_gram369_checked

def box27686_25_gram365 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-95180821442664) box27686_25_gram366 box27686_25_gram367
theorem box27686_25_gram365_checked : box27686_25_gram365.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram364_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram365_run box27686_25_gram365_left_eq box27686_25_gram365_right_eq box27686_25_gram366_checked box27686_25_gram367_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
