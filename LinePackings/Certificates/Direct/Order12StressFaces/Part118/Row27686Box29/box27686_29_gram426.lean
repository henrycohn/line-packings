module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box29.Bounds

/-! # Gram checks for row 27686 on coherence interval 29

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_29_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram414_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031))).map Grid.toRows)
private def box27686_29_gram426_run0 : Option (Grid 12) := box27686_29_gram426_run0Rows.map Grid.ofRows
private theorem box27686_29_gram426_run0_eq : (box27686_29_gram414_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031)) = box27686_29_gram426_run0 := by decide +kernel

private theorem box27686_29_gram426_run : box27686_29_gram414_right.bind (run row27686Orientation.signs 4 0x327087a3a3717031) = box27686_29_gram426_run0 :=
  box27686_29_gram426_run0_eq

private def box27686_29_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram426_run0 0 0 1 10 (108078129635756) false).map Grid.toRows)
private def box27686_29_gram426_left : Option (Grid 12) := box27686_29_gram426_leftRows.map Grid.ofRows
private theorem box27686_29_gram426_left_eq : splitChild? row27686Orientation.signs box27686_29_gram426_run0 0 0 1 10 (108078129635756) false = box27686_29_gram426_left := by decide +kernel

private def box27686_29_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram426_run0 0 0 1 10 (108078129635756) true).map Grid.toRows)
private def box27686_29_gram426_right : Option (Grid 12) := box27686_29_gram426_rightRows.map Grid.ofRows
private theorem box27686_29_gram426_right_eq : splitChild? row27686Orientation.signs box27686_29_gram426_run0 0 0 1 10 (108078129635756) true = box27686_29_gram426_right := by decide +kernel

private def box27686_29_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram426_left.bind (run row27686Orientation.signs 30 0x917497839873817387a1973191749783817387a198408173807387a1817387a184a1847181739853954387a1537185738473817387a175a154a1a471))).map Grid.toRows)
private def box27686_29_gram427_run0 : Option (Grid 12) := box27686_29_gram427_run0Rows.map Grid.ofRows
private theorem box27686_29_gram427_run0_eq : (box27686_29_gram426_left.bind (run row27686Orientation.signs 30 0x917497839873817387a1973191749783817387a198408173807387a1817387a184a1847181739853954387a1537185738473817387a175a154a1a471)) = box27686_29_gram427_run0 := by decide +kernel

private theorem box27686_29_gram427_run : box27686_29_gram426_left.bind (run row27686Orientation.signs 30 0x917497839873817387a1973191749783817387a198408173807387a1817387a184a1847181739853954387a1537185738473817387a175a154a1a471) = box27686_29_gram427_run0 :=
  box27686_29_gram427_run0_eq

private def box27686_29_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram427_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram427_left : Option (Grid 12) := box27686_29_gram427_leftRows.map Grid.ofRows
private theorem box27686_29_gram427_left_eq : splitChild? row27686Orientation.signs box27686_29_gram427_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram427_left := by decide +kernel

private def box27686_29_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram427_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram427_right : Option (Grid 12) := box27686_29_gram427_rightRows.map Grid.ofRows
private theorem box27686_29_gram427_right_eq : splitChild? row27686Orientation.signs box27686_29_gram427_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram427_right := by decide +kernel

private def box27686_29_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram427_left.bind (run row27686Orientation.signs 12 0x93a8a3878793a9839873a971973191749783917387a1a371))).map Grid.toRows)
private def box27686_29_gram428_run0 : Option (Grid 12) := box27686_29_gram428_run0Rows.map Grid.ofRows
private theorem box27686_29_gram428_run0_eq : (box27686_29_gram427_left.bind (run row27686Orientation.signs 12 0x93a8a3878793a9839873a971973191749783917387a1a371)) = box27686_29_gram428_run0 := by decide +kernel

private theorem box27686_29_gram428_run : box27686_29_gram427_left.bind (run row27686Orientation.signs 12 0x93a8a3878793a9839873a971973191749783917387a1a371) = box27686_29_gram428_run0 :=
  box27686_29_gram428_run0_eq

def box27686_29_gram428 : Tree 12 := .close 12 0x93a8a3878793a9839873a971973191749783917387a1a371
private theorem box27686_29_gram428_checked : box27686_29_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram428_run (by decide +kernel)

private def box27686_29_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram427_right.bind (run row27686Orientation.signs 32 0x52b6b265b2735273b753b78187413210b598b398b1989574917497839873b573957385738173217387a185a1b781973121303210b398b198b7949174b193978398738173217387a154715371874197313270b39891748493978398739173817387a175a18471437197317031))).map Grid.toRows)
private def box27686_29_gram429_run0 : Option (Grid 12) := box27686_29_gram429_run0Rows.map Grid.ofRows
private theorem box27686_29_gram429_run0_eq : (box27686_29_gram427_right.bind (run row27686Orientation.signs 32 0x52b6b265b2735273b753b78187413210b598b398b1989574917497839873b573957385738173217387a185a1b781973121303210b398b198b7949174b193978398738173217387a154715371874197313270b39891748493978398739173817387a175a18471437197317031)) = box27686_29_gram429_run0 := by decide +kernel

private def box27686_29_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram429_run0.bind (run row27686Orientation.signs 22 0x52b6b265b2735273b753b78187413210b598b398b1989574917497839873b573957385738173217387a185a1))).map Grid.toRows)
private def box27686_29_gram429_run32 : Option (Grid 12) := box27686_29_gram429_run32Rows.map Grid.ofRows
private theorem box27686_29_gram429_run32_eq : (box27686_29_gram429_run0.bind (run row27686Orientation.signs 22 0x52b6b265b2735273b753b78187413210b598b398b1989574917497839873b573957385738173217387a185a1)) = box27686_29_gram429_run32 := by decide +kernel

private theorem box27686_29_gram429_run : box27686_29_gram427_right.bind (run row27686Orientation.signs 54 0x52b6b265b2735273b753b78187413210b598b398b1989574917497839873b573957385738173217387a185a1b781973121303210b398b198b7949174b193978398738173217387a154715371874197313270b39891748493978398739173817387a175a18471437197317031) = box27686_29_gram429_run32 :=
  run_from_eq row27686Orientation.signs 32 22 0x52b6b265b2735273b753b78187413210b598b398b1989574917497839873b573957385738173217387a185a1b781973121303210b398b198b7949174b193978398738173217387a154715371874197313270b39891748493978398739173817387a175a18471437197317031 box27686_29_gram429_run0_eq (box27686_29_gram429_run32_eq)

def box27686_29_gram429 : Tree 12 := .close 54 0x52b6b265b2735273b753b78187413210b598b398b1989574917497839873b573957385738173217387a185a1b781973121303210b398b198b7949174b193978398738173217387a154715371874197313270b39891748493978398739173817387a175a18471437197317031
private theorem box27686_29_gram429_checked : box27686_29_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram427_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram429_run (by decide +kernel)

def box27686_29_gram427 : Tree 12 := .split 30 0x917497839873817387a1973191749783817387a198408173807387a1817387a184a1847181739853954387a1537185738473817387a175a154a1a471 1 7 (-85577842500924) box27686_29_gram428 box27686_29_gram429
private theorem box27686_29_gram427_checked : box27686_29_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram426_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram427_run box27686_29_gram427_left_eq box27686_29_gram427_right_eq box27686_29_gram428_checked box27686_29_gram429_checked

private def box27686_29_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram426_right.bind (run row27686Orientation.signs 1 0x75a1))).map Grid.toRows)
private def box27686_29_gram430_run0 : Option (Grid 12) := box27686_29_gram430_run0Rows.map Grid.ofRows
private theorem box27686_29_gram430_run0_eq : (box27686_29_gram426_right.bind (run row27686Orientation.signs 1 0x75a1)) = box27686_29_gram430_run0 := by decide +kernel

private theorem box27686_29_gram430_run : box27686_29_gram426_right.bind (run row27686Orientation.signs 1 0x75a1) = box27686_29_gram430_run0 :=
  box27686_29_gram430_run0_eq

private def box27686_29_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram430_run0 0 0 1 7 (-85577842500924) false).map Grid.toRows)
private def box27686_29_gram430_left : Option (Grid 12) := box27686_29_gram430_leftRows.map Grid.ofRows
private theorem box27686_29_gram430_left_eq : splitChild? row27686Orientation.signs box27686_29_gram430_run0 0 0 1 7 (-85577842500924) false = box27686_29_gram430_left := by decide +kernel

private def box27686_29_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram430_run0 0 0 1 7 (-85577842500924) true).map Grid.toRows)
private def box27686_29_gram430_right : Option (Grid 12) := box27686_29_gram430_rightRows.map Grid.ofRows
private theorem box27686_29_gram430_right_eq : splitChild? row27686Orientation.signs box27686_29_gram430_run0 0 0 1 7 (-85577842500924) true = box27686_29_gram430_right := by decide +kernel

private def box27686_29_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram430_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b785917497839873b57385739173817387a1b781857187419731b398b1989174b193978398739173817387a187419731b398b79491749783817387a1874198408173807387a184a18741817387a184a187418173847187418493817387a18471981087a35273817380735371a3414031327087a38473914387a175a1a471a37143717031))).map Grid.toRows)
private def box27686_29_gram431_run0 : Option (Grid 12) := box27686_29_gram431_run0Rows.map Grid.ofRows
private theorem box27686_29_gram431_run0_eq : (box27686_29_gram430_left.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b785917497839873b57385739173817387a1b781857187419731b398b1989174b193978398739173817387a187419731b398b79491749783817387a1874198408173807387a184a18741817387a184a187418173847187418493817387a18471981087a35273817380735371a3414031327087a38473914387a175a1a471a37143717031)) = box27686_29_gram431_run0 := by decide +kernel

private def box27686_29_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram431_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b785917497839873b57385739173817387a1b781857187419731b398b1989174b193978398739173817387a187419731b398b79491749783817387a18741984081738073))).map Grid.toRows)
private def box27686_29_gram431_run32 : Option (Grid 12) := box27686_29_gram431_run32Rows.map Grid.ofRows
private theorem box27686_29_gram431_run32_eq : (box27686_29_gram431_run0.bind (run row27686Orientation.signs 32 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b785917497839873b57385739173817387a1b781857187419731b398b1989174b193978398739173817387a187419731b398b79491749783817387a18741984081738073)) = box27686_29_gram431_run32 := by decide +kernel

private def box27686_29_gram431_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram431_run32.bind (run row27686Orientation.signs 23 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b7859174))).map Grid.toRows)
private def box27686_29_gram431_run64 : Option (Grid 12) := box27686_29_gram431_run64Rows.map Grid.ofRows
private theorem box27686_29_gram431_run64_eq : (box27686_29_gram431_run32.bind (run row27686Orientation.signs 23 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b7859174)) = box27686_29_gram431_run64 := by decide +kernel

private theorem box27686_29_gram431_run : box27686_29_gram430_left.bind (run row27686Orientation.signs 87 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b785917497839873b57385739173817387a1b781857187419731b398b1989174b193978398739173817387a187419731b398b79491749783817387a1874198408173807387a184a18741817387a184a187418173847187418493817387a18471981087a35273817380735371a3414031327087a38473914387a175a1a471a37143717031) = box27686_29_gram431_run64 :=
  run_from_eq row27686Orientation.signs 32 55 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b785917497839873b57385739173817387a1b781857187419731b398b1989174b193978398739173817387a187419731b398b79491749783817387a1874198408173807387a184a18741817387a184a187418173847187418493817387a18471981087a35273817380735371a3414031327087a38473914387a175a1a471a37143717031 box27686_29_gram431_run0_eq (run_from_eq row27686Orientation.signs 32 23 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b785917497839873b57385739173817387a1b781857187419731b398b1989174b193978398739173817387a187419731b398b79491749783817387a18741984081738073 box27686_29_gram431_run32_eq (box27686_29_gram431_run64_eq))

def box27686_29_gram431 : Tree 12 := .close 87 0x52b6b573b273b732b7818741b398b198b265917497839873b573b273817387a1b78197418741b398b198b785917497839873b57385739173817387a1b781857187419731b398b1989174b193978398739173817387a187419731b398b79491749783817387a1874198408173807387a184a18741817387a184a187418173847187418493817387a18471981087a35273817380735371a3414031327087a38473914387a175a1a471a37143717031
private theorem box27686_29_gram431_checked : box27686_29_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram431_run (by decide +kernel)

private def box27686_29_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram430_right.bind (run row27686Orientation.signs 25 0x87a198406320527381738073605284715471537150314031327064a587a38473527387a175a1a4715471a371537143717031))).map Grid.toRows)
private def box27686_29_gram432_run0 : Option (Grid 12) := box27686_29_gram432_run0Rows.map Grid.ofRows
private theorem box27686_29_gram432_run0_eq : (box27686_29_gram430_right.bind (run row27686Orientation.signs 25 0x87a198406320527381738073605284715471537150314031327064a587a38473527387a175a1a4715471a371537143717031)) = box27686_29_gram432_run0 := by decide +kernel

private theorem box27686_29_gram432_run : box27686_29_gram430_right.bind (run row27686Orientation.signs 25 0x87a198406320527381738073605284715471537150314031327064a587a38473527387a175a1a4715471a371537143717031) = box27686_29_gram432_run0 :=
  box27686_29_gram432_run0_eq

private def box27686_29_gram432_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram432_run0 0 0 3 7 (-7985284099849) false).map Grid.toRows)
private def box27686_29_gram432_left : Option (Grid 12) := box27686_29_gram432_leftRows.map Grid.ofRows
private theorem box27686_29_gram432_left_eq : splitChild? row27686Orientation.signs box27686_29_gram432_run0 0 0 3 7 (-7985284099849) false = box27686_29_gram432_left := by decide +kernel

private def box27686_29_gram432_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram432_run0 0 0 3 7 (-7985284099849) true).map Grid.toRows)
private def box27686_29_gram432_right : Option (Grid 12) := box27686_29_gram432_rightRows.map Grid.ofRows
private theorem box27686_29_gram432_right_eq : splitChild? row27686Orientation.signs box27686_29_gram432_run0 0 0 3 7 (-7985284099849) true = box27686_29_gram432_right := by decide +kernel

private def box27686_29_gram433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram432_left.bind (run row27686Orientation.signs 32 0x409898b696a5a6939562635284718621321086b996b861a596a392a3a2738273527381732173a653635287a196a18621a9409840321061a5a6759574917490a3978382735273817321738073a6536352763287a18471637140313270a94087a38493a98352738173a0736352a3715371437170313270))).map Grid.toRows)
private def box27686_29_gram433_run0 : Option (Grid 12) := box27686_29_gram433_run0Rows.map Grid.ofRows
private theorem box27686_29_gram433_run0_eq : (box27686_29_gram432_left.bind (run row27686Orientation.signs 32 0x409898b696a5a6939562635284718621321086b996b861a596a392a3a2738273527381732173a653635287a196a18621a9409840321061a5a6759574917490a3978382735273817321738073a6536352763287a18471637140313270a94087a38493a98352738173a0736352a3715371437170313270)) = box27686_29_gram433_run0 := by decide +kernel

private def box27686_29_gram433_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram433_run0.bind (run row27686Orientation.signs 27 0x409898b696a5a6939562635284718621321086b996b861a596a392a3a2738273527381732173a653635287a196a18621a94098403210))).map Grid.toRows)
private def box27686_29_gram433_run32 : Option (Grid 12) := box27686_29_gram433_run32Rows.map Grid.ofRows
private theorem box27686_29_gram433_run32_eq : (box27686_29_gram433_run0.bind (run row27686Orientation.signs 27 0x409898b696a5a6939562635284718621321086b996b861a596a392a3a2738273527381732173a653635287a196a18621a94098403210)) = box27686_29_gram433_run32 := by decide +kernel

private theorem box27686_29_gram433_run : box27686_29_gram432_left.bind (run row27686Orientation.signs 59 0x409898b696a5a6939562635284718621321086b996b861a596a392a3a2738273527381732173a653635287a196a18621a9409840321061a5a6759574917490a3978382735273817321738073a6536352763287a18471637140313270a94087a38493a98352738173a0736352a3715371437170313270) = box27686_29_gram433_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x409898b696a5a6939562635284718621321086b996b861a596a392a3a2738273527381732173a653635287a196a18621a9409840321061a5a6759574917490a3978382735273817321738073a6536352763287a18471637140313270a94087a38493a98352738173a0736352a3715371437170313270 box27686_29_gram433_run0_eq (box27686_29_gram433_run32_eq)

def box27686_29_gram433 : Tree 12 := .close 59 0x409898b696a5a6939562635284718621321086b996b861a596a392a3a2738273527381732173a653635287a196a18621a9409840321061a5a6759574917490a3978382735273817321738073a6536352763287a18471637140313270a94087a38493a98352738173a0736352a3715371437170313270
private theorem box27686_29_gram433_checked : box27686_29_gram433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram432_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram433_run (by decide +kernel)

private def box27686_29_gram434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram432_right.bind (run row27686Orientation.signs 32 0xa1656184a69386936493968381736492635287a1321086b963b996b8b39842a798a396a18471874186216450a940984061a5a675917492a390a39783a27382735273817321738073a65360726352605276328471874140313270a94087a38493a98352738173a073507376536352a371437170313270))).map Grid.toRows)
private def box27686_29_gram434_run0 : Option (Grid 12) := box27686_29_gram434_run0Rows.map Grid.ofRows
private theorem box27686_29_gram434_run0_eq : (box27686_29_gram432_right.bind (run row27686Orientation.signs 32 0xa1656184a69386936493968381736492635287a1321086b963b996b8b39842a798a396a18471874186216450a940984061a5a675917492a390a39783a27382735273817321738073a65360726352605276328471874140313270a94087a38493a98352738173a073507376536352a371437170313270)) = box27686_29_gram434_run0 := by decide +kernel

private def box27686_29_gram434_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram434_run0.bind (run row27686Orientation.signs 27 0xa1656184a69386936493968381736492635287a1321086b963b996b8b39842a798a396a18471874186216450a940984061a5a6759174))).map Grid.toRows)
private def box27686_29_gram434_run32 : Option (Grid 12) := box27686_29_gram434_run32Rows.map Grid.ofRows
private theorem box27686_29_gram434_run32_eq : (box27686_29_gram434_run0.bind (run row27686Orientation.signs 27 0xa1656184a69386936493968381736492635287a1321086b963b996b8b39842a798a396a18471874186216450a940984061a5a6759174)) = box27686_29_gram434_run32 := by decide +kernel

private theorem box27686_29_gram434_run : box27686_29_gram432_right.bind (run row27686Orientation.signs 59 0xa1656184a69386936493968381736492635287a1321086b963b996b8b39842a798a396a18471874186216450a940984061a5a675917492a390a39783a27382735273817321738073a65360726352605276328471874140313270a94087a38493a98352738173a073507376536352a371437170313270) = box27686_29_gram434_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0xa1656184a69386936493968381736492635287a1321086b963b996b8b39842a798a396a18471874186216450a940984061a5a675917492a390a39783a27382735273817321738073a65360726352605276328471874140313270a94087a38493a98352738173a073507376536352a371437170313270 box27686_29_gram434_run0_eq (box27686_29_gram434_run32_eq)

def box27686_29_gram434 : Tree 12 := .close 59 0xa1656184a69386936493968381736492635287a1321086b963b996b8b39842a798a396a18471874186216450a940984061a5a675917492a390a39783a27382735273817321738073a65360726352605276328471874140313270a94087a38493a98352738173a073507376536352a371437170313270
private theorem box27686_29_gram434_checked : box27686_29_gram434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram432_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram434_run (by decide +kernel)

def box27686_29_gram432 : Tree 12 := .split 25 0x87a198406320527381738073605284715471537150314031327064a587a38473527387a175a1a4715471a371537143717031 3 7 (-7985284099849) box27686_29_gram433 box27686_29_gram434
private theorem box27686_29_gram432_checked : box27686_29_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram430_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram432_run box27686_29_gram432_left_eq box27686_29_gram432_right_eq box27686_29_gram433_checked box27686_29_gram434_checked

def box27686_29_gram430 : Tree 12 := .split 1 0x75a1 1 7 (-85577842500924) box27686_29_gram431 box27686_29_gram432
private theorem box27686_29_gram430_checked : box27686_29_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram426_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram430_run box27686_29_gram430_left_eq box27686_29_gram430_right_eq box27686_29_gram431_checked box27686_29_gram432_checked

def box27686_29_gram426 : Tree 12 := .split 4 0x327087a3a3717031 1 10 (108078129635756) box27686_29_gram427 box27686_29_gram430
theorem box27686_29_gram426_checked : box27686_29_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram414_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram426_run box27686_29_gram426_left_eq box27686_29_gram426_right_eq box27686_29_gram427_checked box27686_29_gram430_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
