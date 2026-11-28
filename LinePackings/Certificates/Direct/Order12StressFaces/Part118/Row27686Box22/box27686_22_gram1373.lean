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
private def box27686_22_gram1373_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1359_right.bind (run row27686Orientation.signs 4 0x9143403187a34371))).map Grid.toRows)
private def box27686_22_gram1373_run0 : Option (Grid 12) := box27686_22_gram1373_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1373_run0_eq : (box27686_22_gram1359_right.bind (run row27686Orientation.signs 4 0x9143403187a34371)) = box27686_22_gram1373_run0 := by decide +kernel

private theorem box27686_22_gram1373_run : box27686_22_gram1359_right.bind (run row27686Orientation.signs 4 0x9143403187a34371) = box27686_22_gram1373_run0 :=
  box27686_22_gram1373_run0_eq

private def box27686_22_gram1373_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1373_run0 0 0 1 7 (-82539853424831) false).map Grid.toRows)
private def box27686_22_gram1373_left : Option (Grid 12) := box27686_22_gram1373_leftRows.map Grid.ofRows
private theorem box27686_22_gram1373_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1373_run0 0 0 1 7 (-82539853424831) false = box27686_22_gram1373_left := by decide +kernel

private def box27686_22_gram1373_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1373_run0 0 0 1 7 (-82539853424831) true).map Grid.toRows)
private def box27686_22_gram1373_right : Option (Grid 12) := box27686_22_gram1373_rightRows.map Grid.ofRows
private theorem box27686_22_gram1373_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1373_run0 0 0 1 7 (-82539853424831) true = box27686_22_gram1373_right := by decide +kernel

private def box27686_22_gram1374_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1373_left.bind (run row27686Orientation.signs 27 0x9840847184a787939840849380739840974084a787a38493a3414031984084a784938073507398539543a47154715371437197317031))).map Grid.toRows)
private def box27686_22_gram1374_run0 : Option (Grid 12) := box27686_22_gram1374_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1374_run0_eq : (box27686_22_gram1373_left.bind (run row27686Orientation.signs 27 0x9840847184a787939840849380739840974084a787a38493a3414031984084a784938073507398539543a47154715371437197317031)) = box27686_22_gram1374_run0 := by decide +kernel

private theorem box27686_22_gram1374_run : box27686_22_gram1373_left.bind (run row27686Orientation.signs 27 0x9840847184a787939840849380739840974084a787a38493a3414031984084a784938073507398539543a47154715371437197317031) = box27686_22_gram1374_run0 :=
  box27686_22_gram1374_run0_eq

private def box27686_22_gram1374_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1374_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1374_left : Option (Grid 12) := box27686_22_gram1374_leftRows.map Grid.ofRows
private theorem box27686_22_gram1374_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1374_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1374_left := by decide +kernel

private def box27686_22_gram1374_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1374_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1374_right : Option (Grid 12) := box27686_22_gram1374_rightRows.map Grid.ofRows
private theorem box27686_22_gram1374_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1374_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1374_right := by decide +kernel

private def box27686_22_gram1375_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1374_left.bind (run row27686Orientation.signs 5 0xa940a67575a1a471a051))).map Grid.toRows)
private def box27686_22_gram1375_run0 : Option (Grid 12) := box27686_22_gram1375_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1375_run0_eq : (box27686_22_gram1374_left.bind (run row27686Orientation.signs 5 0xa940a67575a1a471a051)) = box27686_22_gram1375_run0 := by decide +kernel

private theorem box27686_22_gram1375_run : box27686_22_gram1374_left.bind (run row27686Orientation.signs 5 0xa940a67575a1a471a051) = box27686_22_gram1375_run0 :=
  box27686_22_gram1375_run0_eq

private def box27686_22_gram1375_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1375_run0 0 0 3 7 (36199116451212) false).map Grid.toRows)
private def box27686_22_gram1375_left : Option (Grid 12) := box27686_22_gram1375_leftRows.map Grid.ofRows
private theorem box27686_22_gram1375_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1375_run0 0 0 3 7 (36199116451212) false = box27686_22_gram1375_left := by decide +kernel

private def box27686_22_gram1375_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1375_run0 0 0 3 7 (36199116451212) true).map Grid.toRows)
private def box27686_22_gram1375_right : Option (Grid 12) := box27686_22_gram1375_rightRows.map Grid.ofRows
private theorem box27686_22_gram1375_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1375_run0 0 0 3 7 (36199116451212) true = box27686_22_gram1375_right := by decide +kernel

private def box27686_22_gram1376_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1375_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a59671a6218621762161a5a62161a5819398738273a65376929672635292a0a9409740914097a387a392a3a9839873a27352732173a0736372a34132709143537143717031))).map Grid.toRows)
private def box27686_22_gram1376_run0 : Option (Grid 12) := box27686_22_gram1376_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1376_run0_eq : (box27686_22_gram1375_left.bind (run row27686Orientation.signs 32 0x98b69671862186b996b861a59671a6218621762161a5a62161a5819398738273a65376929672635292a0a9409740914097a387a392a3a9839873a27352732173a0736372a34132709143537143717031)) = box27686_22_gram1376_run0 := by decide +kernel

private def box27686_22_gram1376_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1376_run0.bind (run row27686Orientation.signs 8 0x98b69671862186b996b861a59671a621))).map Grid.toRows)
private def box27686_22_gram1376_run32 : Option (Grid 12) := box27686_22_gram1376_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1376_run32_eq : (box27686_22_gram1376_run0.bind (run row27686Orientation.signs 8 0x98b69671862186b996b861a59671a621)) = box27686_22_gram1376_run32 := by decide +kernel

private theorem box27686_22_gram1376_run : box27686_22_gram1375_left.bind (run row27686Orientation.signs 40 0x98b69671862186b996b861a59671a6218621762161a5a62161a5819398738273a65376929672635292a0a9409740914097a387a392a3a9839873a27352732173a0736372a34132709143537143717031) = box27686_22_gram1376_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x98b69671862186b996b861a59671a6218621762161a5a62161a5819398738273a65376929672635292a0a9409740914097a387a392a3a9839873a27352732173a0736372a34132709143537143717031 box27686_22_gram1376_run0_eq (box27686_22_gram1376_run32_eq)

def box27686_22_gram1376 : Tree 12 := .close 40 0x98b69671862186b996b861a59671a6218621762161a5a62161a5819398738273a65376929672635292a0a9409740914097a387a392a3a9839873a27352732173a0736372a34132709143537143717031
private theorem box27686_22_gram1376_checked : box27686_22_gram1376.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1375_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1376_run (by decide +kernel)

private def box27686_22_gram1377_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1375_right.bind (run row27686Orientation.signs 32 0x9762769196719761762192a096b861a5a621862186b961a596a3819398738273a653769296726352a9409740914097a387a392a390a38793a9839873a2735273217376926372a341403192a03270a940974092a390a3a983a273a0739143a37163715371437170313270))).map Grid.toRows)
private def box27686_22_gram1377_run0 : Option (Grid 12) := box27686_22_gram1377_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1377_run0_eq : (box27686_22_gram1375_right.bind (run row27686Orientation.signs 32 0x9762769196719761762192a096b861a5a621862186b961a596a3819398738273a653769296726352a9409740914097a387a392a390a38793a9839873a2735273217376926372a341403192a03270a940974092a390a3a983a273a0739143a37163715371437170313270)) = box27686_22_gram1377_run0 := by decide +kernel

private def box27686_22_gram1377_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1377_run0.bind (run row27686Orientation.signs 21 0x9762769196719761762192a096b861a5a621862186b961a596a3819398738273a653769296726352a940))).map Grid.toRows)
private def box27686_22_gram1377_run32 : Option (Grid 12) := box27686_22_gram1377_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1377_run32_eq : (box27686_22_gram1377_run0.bind (run row27686Orientation.signs 21 0x9762769196719761762192a096b861a5a621862186b961a596a3819398738273a653769296726352a940)) = box27686_22_gram1377_run32 := by decide +kernel

private theorem box27686_22_gram1377_run : box27686_22_gram1375_right.bind (run row27686Orientation.signs 53 0x9762769196719761762192a096b861a5a621862186b961a596a3819398738273a653769296726352a9409740914097a387a392a390a38793a9839873a2735273217376926372a341403192a03270a940974092a390a3a983a273a0739143a37163715371437170313270) = box27686_22_gram1377_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x9762769196719761762192a096b861a5a621862186b961a596a3819398738273a653769296726352a9409740914097a387a392a390a38793a9839873a2735273217376926372a341403192a03270a940974092a390a3a983a273a0739143a37163715371437170313270 box27686_22_gram1377_run0_eq (box27686_22_gram1377_run32_eq)

def box27686_22_gram1377 : Tree 12 := .close 53 0x9762769196719761762192a096b861a5a621862186b961a596a3819398738273a653769296726352a9409740914097a387a392a390a38793a9839873a2735273217376926372a341403192a03270a940974092a390a3a983a273a0739143a37163715371437170313270
private theorem box27686_22_gram1377_checked : box27686_22_gram1377.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1375_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1377_run (by decide +kernel)

def box27686_22_gram1375 : Tree 12 := .split 5 0xa940a67575a1a471a051 3 7 (36199116451212) box27686_22_gram1376 box27686_22_gram1377
private theorem box27686_22_gram1375_checked : box27686_22_gram1375.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1374_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1375_run box27686_22_gram1375_left_eq box27686_22_gram1375_right_eq box27686_22_gram1376_checked box27686_22_gram1377_checked

private def box27686_22_gram1378_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1374_right.bind (run row27686Orientation.signs 15 0xa34132a043a790a3a27332a0a940a273537132a0a27375a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1378_run0 : Option (Grid 12) := box27686_22_gram1378_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1378_run0_eq : (box27686_22_gram1374_right.bind (run row27686Orientation.signs 15 0xa34132a043a790a3a27332a0a940a273537132a0a27375a1a471a051a341)) = box27686_22_gram1378_run0 := by decide +kernel

private theorem box27686_22_gram1378_run : box27686_22_gram1374_right.bind (run row27686Orientation.signs 15 0xa34132a043a790a3a27332a0a940a273537132a0a27375a1a471a051a341) = box27686_22_gram1378_run0 :=
  box27686_22_gram1378_run0_eq

private def box27686_22_gram1378_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1378_run0 0 0 3 7 (36199116451212) false).map Grid.toRows)
private def box27686_22_gram1378_left : Option (Grid 12) := box27686_22_gram1378_leftRows.map Grid.ofRows
private theorem box27686_22_gram1378_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1378_run0 0 0 3 7 (36199116451212) false = box27686_22_gram1378_left := by decide +kernel

private def box27686_22_gram1378_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1378_run0 0 0 3 7 (36199116451212) true).map Grid.toRows)
private def box27686_22_gram1378_right : Option (Grid 12) := box27686_22_gram1378_rightRows.map Grid.ofRows
private theorem box27686_22_gram1378_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1378_run0 0 0 3 7 (36199116451212) true = box27686_22_gram1378_right := by decide +kernel

private def box27686_22_gram1379_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1378_left.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a587a390a3819398738273914376a2a3414031a621a9409740914043a761a587a390a3a2732173a073a6536352a34140313270a94043a75273a073637270313270))).map Grid.toRows)
private def box27686_22_gram1379_run0 : Option (Grid 12) := box27686_22_gram1379_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1379_run0_eq : (box27686_22_gram1378_left.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a587a390a3819398738273914376a2a3414031a621a9409740914043a761a587a390a3a2732173a073a6536352a34140313270a94043a75273a073637270313270)) = box27686_22_gram1379_run0 := by decide +kernel

private def box27686_22_gram1379_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1379_run0.bind (run row27686Orientation.signs 10 0x86b996b898b698739671862176219740914061a5))).map Grid.toRows)
private def box27686_22_gram1379_run32 : Option (Grid 12) := box27686_22_gram1379_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1379_run32_eq : (box27686_22_gram1379_run0.bind (run row27686Orientation.signs 10 0x86b996b898b698739671862176219740914061a5)) = box27686_22_gram1379_run32 := by decide +kernel

private theorem box27686_22_gram1379_run : box27686_22_gram1378_left.bind (run row27686Orientation.signs 42 0x86b996b898b698739671862176219740914061a587a390a3819398738273914376a2a3414031a621a9409740914043a761a587a390a3a2732173a073a6536352a34140313270a94043a75273a073637270313270) = box27686_22_gram1379_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x86b996b898b698739671862176219740914061a587a390a3819398738273914376a2a3414031a621a9409740914043a761a587a390a3a2732173a073a6536352a34140313270a94043a75273a073637270313270 box27686_22_gram1379_run0_eq (box27686_22_gram1379_run32_eq)

def box27686_22_gram1379 : Tree 12 := .close 42 0x86b996b898b698739671862176219740914061a587a390a3819398738273914376a2a3414031a621a9409740914043a761a587a390a3a2732173a073a6536352a34140313270a94043a75273a073637270313270
private theorem box27686_22_gram1379_checked : box27686_22_gram1379.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1378_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1379_run (by decide +kernel)

private def box27686_22_gram1380_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1378_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a621a9409740914043a761a5a2732173a073a6536352a3414031327043a787a35273637253717031))).map Grid.toRows)
private def box27686_22_gram1380_run0 : Option (Grid 12) := box27686_22_gram1380_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1380_run0_eq : (box27686_22_gram1378_right.bind (run row27686Orientation.signs 32 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a621a9409740914043a761a5a2732173a073a6536352a3414031327043a787a35273637253717031)) = box27686_22_gram1380_run0 := by decide +kernel

private def box27686_22_gram1380_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1380_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69873))).map Grid.toRows)
private def box27686_22_gram1380_run32 : Option (Grid 12) := box27686_22_gram1380_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1380_run32_eq : (box27686_22_gram1380_run0.bind (run row27686Orientation.signs 4 0x86b996b898b69873)) = box27686_22_gram1380_run32 := by decide +kernel

private theorem box27686_22_gram1380_run : box27686_22_gram1378_right.bind (run row27686Orientation.signs 36 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a621a9409740914043a761a5a2732173a073a6536352a3414031327043a787a35273637253717031) = box27686_22_gram1380_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a621a9409740914043a761a5a2732173a073a6536352a3414031327043a787a35273637253717031 box27686_22_gram1380_run0_eq (box27686_22_gram1380_run32_eq)

def box27686_22_gram1380 : Tree 12 := .close 36 0x86b996b898b698739671862176219740914061a590a3819398738273914376a2a621a9409740914043a761a5a2732173a073a6536352a3414031327043a787a35273637253717031
private theorem box27686_22_gram1380_checked : box27686_22_gram1380.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1378_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1380_run (by decide +kernel)

def box27686_22_gram1378 : Tree 12 := .split 15 0xa34132a043a790a3a27332a0a940a273537132a0a27375a1a471a051a341 3 7 (36199116451212) box27686_22_gram1379 box27686_22_gram1380
private theorem box27686_22_gram1378_checked : box27686_22_gram1378.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1374_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1378_run box27686_22_gram1378_left_eq box27686_22_gram1378_right_eq box27686_22_gram1379_checked box27686_22_gram1380_checked

def box27686_22_gram1374 : Tree 12 := .split 27 0x9840847184a787939840849380739840974084a787a38493a3414031984084a784938073507398539543a47154715371437197317031 1 10 (150992513048507) box27686_22_gram1375 box27686_22_gram1378
private theorem box27686_22_gram1374_checked : box27686_22_gram1374.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1373_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1374_run box27686_22_gram1374_left_eq box27686_22_gram1374_right_eq box27686_22_gram1375_checked box27686_22_gram1378_checked

private def box27686_22_gram1381_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1373_right.bind (run row27686Orientation.signs 12 0x5073637253715031327075a1a47163715371437197317031))).map Grid.toRows)
private def box27686_22_gram1381_run0 : Option (Grid 12) := box27686_22_gram1381_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1381_run0_eq : (box27686_22_gram1373_right.bind (run row27686Orientation.signs 12 0x5073637253715031327075a1a47163715371437197317031)) = box27686_22_gram1381_run0 := by decide +kernel

private theorem box27686_22_gram1381_run : box27686_22_gram1373_right.bind (run row27686Orientation.signs 12 0x5073637253715031327075a1a47163715371437197317031) = box27686_22_gram1381_run0 :=
  box27686_22_gram1381_run0_eq

private def box27686_22_gram1381_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1381_run0 0 0 1 10 (150992513048507) false).map Grid.toRows)
private def box27686_22_gram1381_left : Option (Grid 12) := box27686_22_gram1381_leftRows.map Grid.ofRows
private theorem box27686_22_gram1381_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1381_run0 0 0 1 10 (150992513048507) false = box27686_22_gram1381_left := by decide +kernel

private def box27686_22_gram1381_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1381_run0 0 0 1 10 (150992513048507) true).map Grid.toRows)
private def box27686_22_gram1381_right : Option (Grid 12) := box27686_22_gram1381_rightRows.map Grid.ofRows
private theorem box27686_22_gram1381_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1381_run0 0 0 1 10 (150992513048507) true = box27686_22_gram1381_right := by decide +kernel

private def box27686_22_gram1382_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1381_left.bind (run row27686Orientation.signs 16 0x4031a94098405273a07380738471537184a787a387a175a1a471a371a051a341))).map Grid.toRows)
private def box27686_22_gram1382_run0 : Option (Grid 12) := box27686_22_gram1382_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1382_run0_eq : (box27686_22_gram1381_left.bind (run row27686Orientation.signs 16 0x4031a94098405273a07380738471537184a787a387a175a1a471a371a051a341)) = box27686_22_gram1382_run0 := by decide +kernel

private theorem box27686_22_gram1382_run : box27686_22_gram1381_left.bind (run row27686Orientation.signs 16 0x4031a94098405273a07380738471537184a787a387a175a1a471a371a051a341) = box27686_22_gram1382_run0 :=
  box27686_22_gram1382_run0_eq

private def box27686_22_gram1382_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1382_run0 0 0 3 7 (36199116451212) false).map Grid.toRows)
private def box27686_22_gram1382_left : Option (Grid 12) := box27686_22_gram1382_leftRows.map Grid.ofRows
private theorem box27686_22_gram1382_left_eq : splitChild? row27686Orientation.signs box27686_22_gram1382_run0 0 0 3 7 (36199116451212) false = box27686_22_gram1382_left := by decide +kernel

private def box27686_22_gram1382_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_22_gram1382_run0 0 0 3 7 (36199116451212) true).map Grid.toRows)
private def box27686_22_gram1382_right : Option (Grid 12) := box27686_22_gram1382_rightRows.map Grid.ofRows
private theorem box27686_22_gram1382_right_eq : splitChild? row27686Orientation.signs box27686_22_gram1382_run0 0 0 3 7 (36199116451212) true = box27686_22_gram1382_right := by decide +kernel

private def box27686_22_gram1383_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1382_left.bind (run row27686Orientation.signs 32 0x7062769160916081967197619731914086b996b898b661a590a398739671a62186217621974086b996a561a598738273914382a19671957197314031a621a9409740914043a761a587a390a3a2732173914376a2a051a34150314031a6213270a940984061a590a38493a2732173a0738073a6536352a3715371437170313270))).map Grid.toRows)
private def box27686_22_gram1383_run0 : Option (Grid 12) := box27686_22_gram1383_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1383_run0_eq : (box27686_22_gram1382_left.bind (run row27686Orientation.signs 32 0x7062769160916081967197619731914086b996b898b661a590a398739671a62186217621974086b996a561a598738273914382a19671957197314031a621a9409740914043a761a587a390a3a2732173914376a2a051a34150314031a6213270a940984061a590a38493a2732173a0738073a6536352a3715371437170313270)) = box27686_22_gram1383_run0 := by decide +kernel

private def box27686_22_gram1383_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1383_run0.bind (run row27686Orientation.signs 32 0x7062769160916081967197619731914086b996b898b661a590a398739671a62186217621974086b996a561a598738273914382a19671957197314031a621a940))).map Grid.toRows)
private def box27686_22_gram1383_run32 : Option (Grid 12) := box27686_22_gram1383_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1383_run32_eq : (box27686_22_gram1383_run0.bind (run row27686Orientation.signs 32 0x7062769160916081967197619731914086b996b898b661a590a398739671a62186217621974086b996a561a598738273914382a19671957197314031a621a940)) = box27686_22_gram1383_run32 := by decide +kernel

private theorem box27686_22_gram1383_run : box27686_22_gram1382_left.bind (run row27686Orientation.signs 64 0x7062769160916081967197619731914086b996b898b661a590a398739671a62186217621974086b996a561a598738273914382a19671957197314031a621a9409740914043a761a587a390a3a2732173914376a2a051a34150314031a6213270a940984061a590a38493a2732173a0738073a6536352a3715371437170313270) = box27686_22_gram1383_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0x7062769160916081967197619731914086b996b898b661a590a398739671a62186217621974086b996a561a598738273914382a19671957197314031a621a9409740914043a761a587a390a3a2732173914376a2a051a34150314031a6213270a940984061a590a38493a2732173a0738073a6536352a3715371437170313270 box27686_22_gram1383_run0_eq (box27686_22_gram1383_run32_eq)

def box27686_22_gram1383 : Tree 12 := .close 64 0x7062769160916081967197619731914086b996b898b661a590a398739671a62186217621974086b996a561a598738273914382a19671957197314031a621a9409740914043a761a587a390a3a2732173914376a2a051a34150314031a6213270a940984061a590a38493a2732173a0738073a6536352a3715371437170313270
private theorem box27686_22_gram1383_checked : box27686_22_gram1383.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1382_left = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1383_run (by decide +kernel)

private def box27686_22_gram1384_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1382_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a590a38193987382a196719731a6217621a9409740914061a5a27382732173914376a24031a6213270984043a761a587a38493a27321738073a6536352a371537170313270))).map Grid.toRows)
private def box27686_22_gram1384_run0 : Option (Grid 12) := box27686_22_gram1384_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1384_run0_eq : (box27686_22_gram1382_right.bind (run row27686Orientation.signs 32 0x96b898b6987396719731862176219740914086b961a590a38193987382a196719731a6217621a9409740914061a5a27382732173914376a24031a6213270984043a761a587a38493a27321738073a6536352a371537170313270)) = box27686_22_gram1384_run0 := by decide +kernel

private def box27686_22_gram1384_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1384_run0.bind (run row27686Orientation.signs 13 0x96b898b6987396719731862176219740914086b961a590a38193))).map Grid.toRows)
private def box27686_22_gram1384_run32 : Option (Grid 12) := box27686_22_gram1384_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1384_run32_eq : (box27686_22_gram1384_run0.bind (run row27686Orientation.signs 13 0x96b898b6987396719731862176219740914086b961a590a38193)) = box27686_22_gram1384_run32 := by decide +kernel

private theorem box27686_22_gram1384_run : box27686_22_gram1382_right.bind (run row27686Orientation.signs 45 0x96b898b6987396719731862176219740914086b961a590a38193987382a196719731a6217621a9409740914061a5a27382732173914376a24031a6213270984043a761a587a38493a27321738073a6536352a371537170313270) = box27686_22_gram1384_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x96b898b6987396719731862176219740914086b961a590a38193987382a196719731a6217621a9409740914061a5a27382732173914376a24031a6213270984043a761a587a38493a27321738073a6536352a371537170313270 box27686_22_gram1384_run0_eq (box27686_22_gram1384_run32_eq)

def box27686_22_gram1384 : Tree 12 := .close 45 0x96b898b6987396719731862176219740914086b961a590a38193987382a196719731a6217621a9409740914061a5a27382732173914376a24031a6213270984043a761a587a38493a27321738073a6536352a371537170313270
private theorem box27686_22_gram1384_checked : box27686_22_gram1384.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1382_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1384_run (by decide +kernel)

def box27686_22_gram1382 : Tree 12 := .split 16 0x4031a94098405273a07380738471537184a787a387a175a1a471a371a051a341 3 7 (36199116451212) box27686_22_gram1383 box27686_22_gram1384
private theorem box27686_22_gram1382_checked : box27686_22_gram1382.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1381_left = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1382_run box27686_22_gram1382_left_eq box27686_22_gram1382_right_eq box27686_22_gram1383_checked box27686_22_gram1384_checked

private def box27686_22_gram1385_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1381_right.bind (run row27686Orientation.signs 32 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a27382735273217391439671a621762132a0a9409740914043a761a587a390a3a273217391437692a3414031a62132a0a940974043a761a592a390a3a2732173a051a34150314031a62192a032a0a940984043a761a590a3a2732173a0738073a653635284715371a341403132a0a94084a743a7a67587a3a273527375a1a471a051a341))).map Grid.toRows)
private def box27686_22_gram1385_run0 : Option (Grid 12) := box27686_22_gram1385_run0Rows.map Grid.ofRows
private theorem box27686_22_gram1385_run0_eq : (box27686_22_gram1381_right.bind (run row27686Orientation.signs 32 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a27382735273217391439671a621762132a0a9409740914043a761a587a390a3a273217391437692a3414031a62132a0a940974043a761a592a390a3a2732173a051a34150314031a62192a032a0a940984043a761a590a3a2732173a0738073a653635284715371a341403132a0a94084a743a7a67587a3a273527375a1a471a051a341)) = box27686_22_gram1385_run0 := by decide +kernel

private def box27686_22_gram1385_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1385_run0.bind (run row27686Orientation.signs 32 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a27382735273217391439671a621762132a0a9409740914043a761a587a390a3a273217391437692a3414031a62132a0a940974043a761a592a390a3a2732173a051a341))).map Grid.toRows)
private def box27686_22_gram1385_run32 : Option (Grid 12) := box27686_22_gram1385_run32Rows.map Grid.ofRows
private theorem box27686_22_gram1385_run32_eq : (box27686_22_gram1385_run0.bind (run row27686Orientation.signs 32 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a27382735273217391439671a621762132a0a9409740914043a761a587a390a3a273217391437692a3414031a62132a0a940974043a761a592a390a3a2732173a051a341)) = box27686_22_gram1385_run32 := by decide +kernel

private def box27686_22_gram1385_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1385_run32.bind (run row27686Orientation.signs 32 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a2738273))).map Grid.toRows)
private def box27686_22_gram1385_run64 : Option (Grid 12) := box27686_22_gram1385_run64Rows.map Grid.ofRows
private theorem box27686_22_gram1385_run64_eq : (box27686_22_gram1385_run32.bind (run row27686Orientation.signs 32 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a2738273)) = box27686_22_gram1385_run64 := by decide +kernel

private def box27686_22_gram1385_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_22_gram1385_run64.bind (run row27686Orientation.signs 2 0xa096a695))).map Grid.toRows)
private def box27686_22_gram1385_run96 : Option (Grid 12) := box27686_22_gram1385_run96Rows.map Grid.ofRows
private theorem box27686_22_gram1385_run96_eq : (box27686_22_gram1385_run64.bind (run row27686Orientation.signs 2 0xa096a695)) = box27686_22_gram1385_run96 := by decide +kernel

private theorem box27686_22_gram1385_run : box27686_22_gram1381_right.bind (run row27686Orientation.signs 98 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a27382735273217391439671a621762132a0a9409740914043a761a587a390a3a273217391437692a3414031a62132a0a940974043a761a592a390a3a2732173a051a34150314031a62192a032a0a940984043a761a590a3a2732173a0738073a653635284715371a341403132a0a94084a743a7a67587a3a273527375a1a471a051a341) = box27686_22_gram1385_run96 :=
  run_from_eq row27686Orientation.signs 32 66 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a27382735273217391439671a621762132a0a9409740914043a761a587a390a3a273217391437692a3414031a62132a0a940974043a761a592a390a3a2732173a051a34150314031a62192a032a0a940984043a761a590a3a2732173a0738073a653635284715371a341403132a0a94084a743a7a67587a3a273527375a1a471a051a341 box27686_22_gram1385_run0_eq (run_from_eq row27686Orientation.signs 32 34 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a27382735273217391439671a621762132a0a9409740914043a761a587a390a3a273217391437692a3414031a62132a0a940974043a761a592a390a3a2732173a051a341 box27686_22_gram1385_run32_eq (run_from_eq row27686Orientation.signs 32 2 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a2738273 box27686_22_gram1385_run64_eq (box27686_22_gram1385_run96_eq)))

def box27686_22_gram1385 : Tree 12 := .close 98 0xa096a695a965a693a67363726072956276919740914096b898b661a592a390a39873967195714031a6218621762192a032a0a940974086b961a590a381939873a27382735273217391439671a621762132a0a9409740914043a761a587a390a3a273217391437692a3414031a62132a0a940974043a761a592a390a3a2732173a051a34150314031a62192a032a0a940984043a761a590a3a2732173a0738073a653635284715371a341403132a0a94084a743a7a67587a3a273527375a1a471a051a341
private theorem box27686_22_gram1385_checked : box27686_22_gram1385.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1381_right = true :=
  Tree.checkToFrom_close_eq box27686_22_gram1385_run (by decide +kernel)

def box27686_22_gram1381 : Tree 12 := .split 12 0x5073637253715031327075a1a47163715371437197317031 1 10 (150992513048507) box27686_22_gram1382 box27686_22_gram1385
private theorem box27686_22_gram1381_checked : box27686_22_gram1381.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1373_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1381_run box27686_22_gram1381_left_eq box27686_22_gram1381_right_eq box27686_22_gram1382_checked box27686_22_gram1385_checked

def box27686_22_gram1373 : Tree 12 := .split 4 0x9143403187a34371 1 7 (-82539853424831) box27686_22_gram1374 box27686_22_gram1381
theorem box27686_22_gram1373_checked : box27686_22_gram1373.checkToFrom row27686Orientation.signs (fun _ => false) box27686_22_gram1359_right = true :=
  Tree.checkToFrom_split_eq box27686_22_gram1373_run box27686_22_gram1373_left_eq box27686_22_gram1373_right_eq box27686_22_gram1374_checked box27686_22_gram1381_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
