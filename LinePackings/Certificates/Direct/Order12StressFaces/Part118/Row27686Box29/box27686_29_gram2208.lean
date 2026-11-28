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
private def box27686_29_gram2208_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2207_left.bind (run row27686Orientation.signs 3 0x923032707031))).map Grid.toRows)
private def box27686_29_gram2208_run0 : Option (Grid 12) := box27686_29_gram2208_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2208_run0_eq : (box27686_29_gram2207_left.bind (run row27686Orientation.signs 3 0x923032707031)) = box27686_29_gram2208_run0 := by decide +kernel

private theorem box27686_29_gram2208_run : box27686_29_gram2207_left.bind (run row27686Orientation.signs 3 0x923032707031) = box27686_29_gram2208_run0 :=
  box27686_29_gram2208_run0_eq

private def box27686_29_gram2208_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2208_run0 0 0 1 10 (130578416770589) false).map Grid.toRows)
private def box27686_29_gram2208_left : Option (Grid 12) := box27686_29_gram2208_leftRows.map Grid.ofRows
private theorem box27686_29_gram2208_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2208_run0 0 0 1 10 (130578416770589) false = box27686_29_gram2208_left := by decide +kernel

private def box27686_29_gram2208_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2208_run0 0 0 1 10 (130578416770589) true).map Grid.toRows)
private def box27686_29_gram2208_right : Option (Grid 12) := box27686_29_gram2208_rightRows.map Grid.ofRows
private theorem box27686_29_gram2208_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2208_run0 0 0 1 10 (130578416770589) true = box27686_29_gram2208_right := by decide +kernel

private theorem box27686_29_gram2209_run : box27686_29_gram2208_left.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2208_left :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2208_left

private def box27686_29_gram2209_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2208_left 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2209_left : Option (Grid 12) := box27686_29_gram2209_leftRows.map Grid.ofRows
private theorem box27686_29_gram2209_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2208_left 0 0 1 7 (-84480856542188) false = box27686_29_gram2209_left := by decide +kernel

private def box27686_29_gram2209_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2208_left 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2209_right : Option (Grid 12) := box27686_29_gram2209_rightRows.map Grid.ofRows
private theorem box27686_29_gram2209_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2208_left 0 0 1 7 (-84480856542188) true = box27686_29_gram2209_right := by decide +kernel

private def box27686_29_gram2210_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2209_left.bind (run row27686Orientation.signs 32 0x87a18791973181909180981091749783807387a1903181939173917498a38793a98397839873a9409840974087a38493a983a0738073a3414031984084a787a380a38493a073a471a371437197317031))).map Grid.toRows)
private def box27686_29_gram2210_run0 : Option (Grid 12) := box27686_29_gram2210_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2210_run0_eq : (box27686_29_gram2209_left.bind (run row27686Orientation.signs 32 0x87a18791973181909180981091749783807387a1903181939173917498a38793a98397839873a9409840974087a38493a983a0738073a3414031984084a787a380a38493a073a471a371437197317031)) = box27686_29_gram2210_run0 := by decide +kernel

private def box27686_29_gram2210_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2210_run0.bind (run row27686Orientation.signs 8 0x87a18791973181909180981091749783))).map Grid.toRows)
private def box27686_29_gram2210_run32 : Option (Grid 12) := box27686_29_gram2210_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2210_run32_eq : (box27686_29_gram2210_run0.bind (run row27686Orientation.signs 8 0x87a18791973181909180981091749783)) = box27686_29_gram2210_run32 := by decide +kernel

private theorem box27686_29_gram2210_run : box27686_29_gram2209_left.bind (run row27686Orientation.signs 40 0x87a18791973181909180981091749783807387a1903181939173917498a38793a98397839873a9409840974087a38493a983a0738073a3414031984084a787a380a38493a073a471a371437197317031) = box27686_29_gram2210_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x87a18791973181909180981091749783807387a1903181939173917498a38793a98397839873a9409840974087a38493a983a0738073a3414031984084a787a380a38493a073a471a371437197317031 box27686_29_gram2210_run0_eq (box27686_29_gram2210_run32_eq)

def box27686_29_gram2210 : Tree 12 := .close 40 0x87a18791973181909180981091749783807387a1903181939173917498a38793a98397839873a9409840974087a38493a983a0738073a3414031984084a787a380a38493a073a471a371437197317031
private theorem box27686_29_gram2210_checked : box27686_29_gram2210.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2209_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2210_run (by decide +kernel)

private def box27686_29_gram2211_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2209_right.bind (run row27686Orientation.signs 32 0x98a3978398408471807387a1819387419840807387a184a18193984080738471874184938193a98398738471a94098409740914084a787a38493a9838073a34197314031984084a7a67587a380a3a073914387a175a184a1a471a371637143717031))).map Grid.toRows)
private def box27686_29_gram2211_run0 : Option (Grid 12) := box27686_29_gram2211_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2211_run0_eq : (box27686_29_gram2209_right.bind (run row27686Orientation.signs 32 0x98a3978398408471807387a1819387419840807387a184a18193984080738471874184938193a98398738471a94098409740914084a787a38493a9838073a34197314031984084a7a67587a380a3a073914387a175a184a1a471a371637143717031)) = box27686_29_gram2211_run0 := by decide +kernel

private def box27686_29_gram2211_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2211_run0.bind (run row27686Orientation.signs 17 0x98a3978398408471807387a1819387419840807387a184a181939840807384718741))).map Grid.toRows)
private def box27686_29_gram2211_run32 : Option (Grid 12) := box27686_29_gram2211_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2211_run32_eq : (box27686_29_gram2211_run0.bind (run row27686Orientation.signs 17 0x98a3978398408471807387a1819387419840807387a184a181939840807384718741)) = box27686_29_gram2211_run32 := by decide +kernel

private theorem box27686_29_gram2211_run : box27686_29_gram2209_right.bind (run row27686Orientation.signs 49 0x98a3978398408471807387a1819387419840807387a184a18193984080738471874184938193a98398738471a94098409740914084a787a38493a9838073a34197314031984084a7a67587a380a3a073914387a175a184a1a471a371637143717031) = box27686_29_gram2211_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x98a3978398408471807387a1819387419840807387a184a18193984080738471874184938193a98398738471a94098409740914084a787a38493a9838073a34197314031984084a7a67587a380a3a073914387a175a184a1a471a371637143717031 box27686_29_gram2211_run0_eq (box27686_29_gram2211_run32_eq)

private def box27686_29_gram2211_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2211_run32 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2211_left : Option (Grid 12) := box27686_29_gram2211_leftRows.map Grid.ofRows
private theorem box27686_29_gram2211_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2211_run32 0 0 3 7 (50748420181868) false = box27686_29_gram2211_left := by decide +kernel

private def box27686_29_gram2211_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2211_run32 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2211_right : Option (Grid 12) := box27686_29_gram2211_rightRows.map Grid.ofRows
private theorem box27686_29_gram2211_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2211_run32 0 0 3 7 (50748420181868) true = box27686_29_gram2211_right := by decide +kernel

private def box27686_29_gram2212_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2211_left.bind (run row27686Orientation.signs 32 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265819397839873b5738273917387a1b781b2818741862192a086b996b8b398b198b184917496a392a3b79381939783b18398738273917387a18621a9409740b39861a59174819397839873827391739073a653635287a1847187419740819397839873a27352732173a073637287a1a34140313270849381939143537143717031))).map Grid.toRows)
private def box27686_29_gram2212_run0 : Option (Grid 12) := box27686_29_gram2212_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2212_run0_eq : (box27686_29_gram2211_left.bind (run row27686Orientation.signs 32 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265819397839873b5738273917387a1b781b2818741862192a086b996b8b398b198b184917496a392a3b79381939783b18398738273917387a18621a9409740b39861a59174819397839873827391739073a653635287a1847187419740819397839873a27352732173a073637287a1a34140313270849381939143537143717031)) = box27686_29_gram2212_run0 := by decide +kernel

private def box27686_29_gram2212_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2212_run0.bind (run row27686Orientation.signs 32 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265819397839873b5738273917387a1b781b2818741862192a086b996b8b398b198b184917496a392a3b79381939783b18398738273917387a18621a9409740b398))).map Grid.toRows)
private def box27686_29_gram2212_run32 : Option (Grid 12) := box27686_29_gram2212_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2212_run32_eq : (box27686_29_gram2212_run0.bind (run row27686Orientation.signs 32 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265819397839873b5738273917387a1b781b2818741862192a086b996b8b398b198b184917496a392a3b79381939783b18398738273917387a18621a9409740b398)) = box27686_29_gram2212_run32 := by decide +kernel

private def box27686_29_gram2212_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2212_run32.bind (run row27686Orientation.signs 14 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265))).map Grid.toRows)
private def box27686_29_gram2212_run64 : Option (Grid 12) := box27686_29_gram2212_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2212_run64_eq : (box27686_29_gram2212_run32.bind (run row27686Orientation.signs 14 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265)) = box27686_29_gram2212_run64 := by decide +kernel

private theorem box27686_29_gram2212_run : box27686_29_gram2211_left.bind (run row27686Orientation.signs 78 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265819397839873b5738273917387a1b781b2818741862192a086b996b8b398b198b184917496a392a3b79381939783b18398738273917387a18621a9409740b39861a59174819397839873827391739073a653635287a1847187419740819397839873a27352732173a073637287a1a34140313270849381939143537143717031) = box27686_29_gram2212_run64 :=
  run_from_eq row27686Orientation.signs 32 46 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265819397839873b5738273917387a1b781b2818741862192a086b996b8b398b198b184917496a392a3b79381939783b18398738273917387a18621a9409740b39861a59174819397839873827391739073a653635287a1847187419740819397839873a27352732173a073637287a1a34140313270849381939143537143717031 box27686_29_gram2212_run0_eq (run_from_eq row27686Orientation.signs 32 14 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265819397839873b5738273917387a1b781b2818741862192a086b996b8b398b198b184917496a392a3b79381939783b18398738273917387a18621a9409740b398 box27686_29_gram2212_run32_eq (box27686_29_gram2212_run64_eq))

def box27686_29_gram2212 : Tree 12 := .close 78 0x76b3b763b753b7927692b5626352b28163b996b8b398b19852b6b265819397839873b5738273917387a1b781b2818741862192a086b996b8b398b198b184917496a392a3b79381939783b18398738273917387a18621a9409740b39861a59174819397839873827391739073a653635287a1847187419740819397839873a27352732173a073637287a1a34140313270849381939143537143717031
private theorem box27686_29_gram2212_checked : box27686_29_gram2212.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2211_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2212_run (by decide +kernel)

private def box27686_29_gram2213_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2211_right.bind (run row27686Orientation.signs 32 0x52b6b573b781b2818741b398b198b1849174b7939783b1839873827387a1b39881939173847187419840974091749783527321738073904387a1403132708493819391739143537143717031))).map Grid.toRows)
private def box27686_29_gram2213_run0 : Option (Grid 12) := box27686_29_gram2213_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2213_run0_eq : (box27686_29_gram2211_right.bind (run row27686Orientation.signs 32 0x52b6b573b781b2818741b398b198b1849174b7939783b1839873827387a1b39881939173847187419840974091749783527321738073904387a1403132708493819391739143537143717031)) = box27686_29_gram2213_run0 := by decide +kernel

private def box27686_29_gram2213_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2213_run0.bind (run row27686Orientation.signs 6 0x52b6b573b781b2818741b398))).map Grid.toRows)
private def box27686_29_gram2213_run32 : Option (Grid 12) := box27686_29_gram2213_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2213_run32_eq : (box27686_29_gram2213_run0.bind (run row27686Orientation.signs 6 0x52b6b573b781b2818741b398)) = box27686_29_gram2213_run32 := by decide +kernel

private theorem box27686_29_gram2213_run : box27686_29_gram2211_right.bind (run row27686Orientation.signs 38 0x52b6b573b781b2818741b398b198b1849174b7939783b1839873827387a1b39881939173847187419840974091749783527321738073904387a1403132708493819391739143537143717031) = box27686_29_gram2213_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b573b781b2818741b398b198b1849174b7939783b1839873827387a1b39881939173847187419840974091749783527321738073904387a1403132708493819391739143537143717031 box27686_29_gram2213_run0_eq (box27686_29_gram2213_run32_eq)

def box27686_29_gram2213 : Tree 12 := .close 38 0x52b6b573b781b2818741b398b198b1849174b7939783b1839873827387a1b39881939173847187419840974091749783527321738073904387a1403132708493819391739143537143717031
private theorem box27686_29_gram2213_checked : box27686_29_gram2213.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2211_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2213_run (by decide +kernel)

def box27686_29_gram2211 : Tree 12 := .split 49 0x98a3978398408471807387a1819387419840807387a184a18193984080738471874184938193a98398738471a94098409740914084a787a38493a9838073a34197314031984084a7a67587a380a3a073914387a175a184a1a471a371637143717031 3 7 (50748420181868) box27686_29_gram2212 box27686_29_gram2213
private theorem box27686_29_gram2211_checked : box27686_29_gram2211.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2209_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2211_run box27686_29_gram2211_left_eq box27686_29_gram2211_right_eq box27686_29_gram2212_checked box27686_29_gram2213_checked

def box27686_29_gram2209 : Tree 12 := .split 0 0x0 1 7 (-84480856542188) box27686_29_gram2210 box27686_29_gram2211
private theorem box27686_29_gram2209_checked : box27686_29_gram2209.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2208_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2209_run box27686_29_gram2209_left_eq box27686_29_gram2209_right_eq box27686_29_gram2210_checked box27686_29_gram2211_checked

private theorem box27686_29_gram2214_run : box27686_29_gram2208_right.bind (run row27686Orientation.signs 0 0x0) = box27686_29_gram2208_right :=
  run_from_zero row27686Orientation.signs 0 box27686_29_gram2208_right

private def box27686_29_gram2214_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2208_right 0 0 1 7 (-84480856542188) false).map Grid.toRows)
private def box27686_29_gram2214_left : Option (Grid 12) := box27686_29_gram2214_leftRows.map Grid.ofRows
private theorem box27686_29_gram2214_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2208_right 0 0 1 7 (-84480856542188) false = box27686_29_gram2214_left := by decide +kernel

private def box27686_29_gram2214_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2208_right 0 0 1 7 (-84480856542188) true).map Grid.toRows)
private def box27686_29_gram2214_right : Option (Grid 12) := box27686_29_gram2214_rightRows.map Grid.ofRows
private theorem box27686_29_gram2214_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2208_right 0 0 1 7 (-84480856542188) true = box27686_29_gram2214_right := by decide +kernel

private def box27686_29_gram2215_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2214_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197317031))).map Grid.toRows)
private def box27686_29_gram2215_run0 : Option (Grid 12) := box27686_29_gram2215_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2215_run0_eq : (box27686_29_gram2214_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197317031)) = box27686_29_gram2215_run0 := by decide +kernel

private theorem box27686_29_gram2215_run : box27686_29_gram2214_left.bind (run row27686Orientation.signs 14 0x9840974084a787a380a3a051a3414031507375a1a471437197317031) = box27686_29_gram2215_run0 :=
  box27686_29_gram2215_run0_eq

private def box27686_29_gram2215_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2215_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2215_left : Option (Grid 12) := box27686_29_gram2215_leftRows.map Grid.ofRows
private theorem box27686_29_gram2215_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2215_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2215_left := by decide +kernel

private def box27686_29_gram2215_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2215_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2215_right : Option (Grid 12) := box27686_29_gram2215_rightRows.map Grid.ofRows
private theorem box27686_29_gram2215_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2215_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2215_right := by decide +kernel

private def box27686_29_gram2216_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2215_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b398b19852b6b175b2659873b573b792b28192a0a9409740b7a8b265b1848193b573827391739073ba81b7818471b398b19892a3b793879381939783b1839873a27397409140b39898a387a38193a98352732173a073a341403132a03270a940914084939873a07390739143537143717031))).map Grid.toRows)
private def box27686_29_gram2216_run0 : Option (Grid 12) := box27686_29_gram2216_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2216_run0_eq : (box27686_29_gram2215_left.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b398b19852b6b175b2659873b573b792b28192a0a9409740b7a8b265b1848193b573827391739073ba81b7818471b398b19892a3b793879381939783b1839873a27397409140b39898a387a38193a98352732173a073a341403132a03270a940914084939873a07390739143537143717031)) = box27686_29_gram2216_run0 := by decide +kernel

private def box27686_29_gram2216_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2216_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b398b19852b6b175b2659873b573b792b28192a0a9409740b7a8b265b1848193b573827391739073ba81b7818471b398b198))).map Grid.toRows)
private def box27686_29_gram2216_run32 : Option (Grid 12) := box27686_29_gram2216_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2216_run32_eq : (box27686_29_gram2216_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b281b398b19852b6b175b2659873b573b792b28192a0a9409740b7a8b265b1848193b573827391739073ba81b7818471b398b198)) = box27686_29_gram2216_run32 := by decide +kernel

private theorem box27686_29_gram2216_run : box27686_29_gram2215_left.bind (run row27686Orientation.signs 64 0xb265b573b273b753b562b732b281b398b19852b6b175b2659873b573b792b28192a0a9409740b7a8b265b1848193b573827391739073ba81b7818471b398b19892a3b793879381939783b1839873a27397409140b39898a387a38193a98352732173a073a341403132a03270a940914084939873a07390739143537143717031) = box27686_29_gram2216_run32 :=
  run_from_eq row27686Orientation.signs 32 32 0xb265b573b273b753b562b732b281b398b19852b6b175b2659873b573b792b28192a0a9409740b7a8b265b1848193b573827391739073ba81b7818471b398b19892a3b793879381939783b1839873a27397409140b39898a387a38193a98352732173a073a341403132a03270a940914084939873a07390739143537143717031 box27686_29_gram2216_run0_eq (box27686_29_gram2216_run32_eq)

def box27686_29_gram2216 : Tree 12 := .close 64 0xb265b573b273b753b562b732b281b398b19852b6b175b2659873b573b792b28192a0a9409740b7a8b265b1848193b573827391739073ba81b7818471b398b19892a3b793879381939783b1839873a27397409140b39898a387a38193a98352732173a073a341403132a03270a940914084939873a07390739143537143717031
private theorem box27686_29_gram2216_checked : box27686_29_gram2216.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2215_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2216_run (by decide +kernel)

private def box27686_29_gram2217_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2215_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265b573b792b398b26598a3b573b792b28192a0a9409740b7a8b398b265b1849873b57382739073ba81b7819740b398b198b79387938193b18398739173907384719740b39881939783987391739073974087a392a3a9839783a27352732173a0739073a34140313270a940974087a3849397839873a07391435371437132717031))).map Grid.toRows)
private def box27686_29_gram2217_run0 : Option (Grid 12) := box27686_29_gram2217_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2217_run0_eq : (box27686_29_gram2215_right.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265b573b792b398b26598a3b573b792b28192a0a9409740b7a8b398b265b1849873b57382739073ba81b7819740b398b198b79387938193b18398739173907384719740b39881939783987391739073974087a392a3a9839783a27352732173a0739073a34140313270a940974087a3849397839873a07391435371437132717031)) = box27686_29_gram2217_run0 := by decide +kernel

private def box27686_29_gram2217_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2217_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265b573b792b398b26598a3b573b792b28192a0a9409740b7a8b398b265b1849873b57382739073ba81b7819740b398b198b79387938193b1839873917390738471))).map Grid.toRows)
private def box27686_29_gram2217_run32 : Option (Grid 12) := box27686_29_gram2217_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2217_run32_eq : (box27686_29_gram2217_run0.bind (run row27686Orientation.signs 32 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265b573b792b398b26598a3b573b792b28192a0a9409740b7a8b398b265b1849873b57382739073ba81b7819740b398b198b79387938193b1839873917390738471)) = box27686_29_gram2217_run32 := by decide +kernel

private def box27686_29_gram2217_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2217_run32.bind (run row27686Orientation.signs 29 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265))).map Grid.toRows)
private def box27686_29_gram2217_run64 : Option (Grid 12) := box27686_29_gram2217_run64Rows.map Grid.ofRows
private theorem box27686_29_gram2217_run64_eq : (box27686_29_gram2217_run32.bind (run row27686Orientation.signs 29 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265)) = box27686_29_gram2217_run64 := by decide +kernel

private theorem box27686_29_gram2217_run : box27686_29_gram2215_right.bind (run row27686Orientation.signs 93 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265b573b792b398b26598a3b573b792b28192a0a9409740b7a8b398b265b1849873b57382739073ba81b7819740b398b198b79387938193b18398739173907384719740b39881939783987391739073974087a392a3a9839783a27352732173a0739073a34140313270a940974087a3849397839873a07391435371437132717031) = box27686_29_gram2217_run64 :=
  run_from_eq row27686Orientation.signs 32 61 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265b573b792b398b26598a3b573b792b28192a0a9409740b7a8b398b265b1849873b57382739073ba81b7819740b398b198b79387938193b18398739173907384719740b39881939783987391739073974087a392a3a9839783a27352732173a0739073a34140313270a940974087a3849397839873a07391435371437132717031 box27686_29_gram2217_run0_eq (run_from_eq row27686Orientation.signs 32 29 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265b573b792b398b26598a3b573b792b28192a0a9409740b7a8b398b265b1849873b57382739073ba81b7819740b398b198b79387938193b1839873917390738471 box27686_29_gram2217_run32_eq (box27686_29_gram2217_run64_eq))

def box27686_29_gram2217 : Tree 12 := .close 93 0xb265b573b273b753b562b732b28152b6b175b265b573b792b281b7a852b6b175b265b573ba92b792b281b265b573b792b198b265b573b792b265b573b792b398b26598a3b573b792b28192a0a9409740b7a8b398b265b1849873b57382739073ba81b7819740b398b198b79387938193b18398739173907384719740b39881939783987391739073974087a392a3a9839783a27352732173a0739073a34140313270a940974087a3849397839873a07391435371437132717031
private theorem box27686_29_gram2217_checked : box27686_29_gram2217.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2215_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2217_run (by decide +kernel)

def box27686_29_gram2215 : Tree 12 := .split 14 0x9840974084a787a380a3a051a3414031507375a1a471437197317031 3 7 (50748420181868) box27686_29_gram2216 box27686_29_gram2217
private theorem box27686_29_gram2215_checked : box27686_29_gram2215.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2214_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2215_run box27686_29_gram2215_left_eq box27686_29_gram2215_right_eq box27686_29_gram2216_checked box27686_29_gram2217_checked

private def box27686_29_gram2218_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2214_right.bind (run row27686Orientation.signs 12 0xa34197314031a67587a3507387a175a1a471a37163714371))).map Grid.toRows)
private def box27686_29_gram2218_run0 : Option (Grid 12) := box27686_29_gram2218_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2218_run0_eq : (box27686_29_gram2214_right.bind (run row27686Orientation.signs 12 0xa34197314031a67587a3507387a175a1a471a37163714371)) = box27686_29_gram2218_run0 := by decide +kernel

private theorem box27686_29_gram2218_run : box27686_29_gram2214_right.bind (run row27686Orientation.signs 12 0xa34197314031a67587a3507387a175a1a471a37163714371) = box27686_29_gram2218_run0 :=
  box27686_29_gram2218_run0_eq

private def box27686_29_gram2218_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2218_run0 0 0 3 7 (50748420181868) false).map Grid.toRows)
private def box27686_29_gram2218_left : Option (Grid 12) := box27686_29_gram2218_leftRows.map Grid.ofRows
private theorem box27686_29_gram2218_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2218_run0 0 0 3 7 (50748420181868) false = box27686_29_gram2218_left := by decide +kernel

private def box27686_29_gram2218_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2218_run0 0 0 3 7 (50748420181868) true).map Grid.toRows)
private def box27686_29_gram2218_right : Option (Grid 12) := box27686_29_gram2218_rightRows.map Grid.ofRows
private theorem box27686_29_gram2218_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2218_run0 0 0 3 7 (50748420181868) true = box27686_29_gram2218_right := by decide +kernel

private def box27686_29_gram2219_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2218_left.bind (run row27686Orientation.signs 20 0x6352974052732173637240313270a940984084a787a380a3a073807391439043a371537143717031))).map Grid.toRows)
private def box27686_29_gram2219_run0 : Option (Grid 12) := box27686_29_gram2219_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2219_run0_eq : (box27686_29_gram2218_left.bind (run row27686Orientation.signs 20 0x6352974052732173637240313270a940984084a787a380a3a073807391439043a371537143717031)) = box27686_29_gram2219_run0 := by decide +kernel

private theorem box27686_29_gram2219_run : box27686_29_gram2218_left.bind (run row27686Orientation.signs 20 0x6352974052732173637240313270a940984084a787a380a3a073807391439043a371537143717031) = box27686_29_gram2219_run0 :=
  box27686_29_gram2219_run0_eq

private def box27686_29_gram2219_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2219_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2219_left : Option (Grid 12) := box27686_29_gram2219_leftRows.map Grid.ofRows
private theorem box27686_29_gram2219_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2219_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2219_left := by decide +kernel

private def box27686_29_gram2219_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2219_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2219_right : Option (Grid 12) := box27686_29_gram2219_rightRows.map Grid.ofRows
private theorem box27686_29_gram2219_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2219_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2219_right := by decide +kernel

private def box27686_29_gram2220_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2219_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a3819382738261a6218621a940914086b961a598a387a396a390a38193a9839873a2738273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341))).map Grid.toRows)
private def box27686_29_gram2220_run0 : Option (Grid 12) := box27686_29_gram2220_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2220_run0_eq : (box27686_29_gram2219_left.bind (run row27686Orientation.signs 32 0x862186b996b861a598a396a3819382738261a6218621a940914086b961a598a387a396a390a38193a9839873a2738273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341)) = box27686_29_gram2220_run0 := by decide +kernel

private def box27686_29_gram2220_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2220_run0.bind (run row27686Orientation.signs 8 0x862186b996b861a598a396a381938273))).map Grid.toRows)
private def box27686_29_gram2220_run32 : Option (Grid 12) := box27686_29_gram2220_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2220_run32_eq : (box27686_29_gram2220_run0.bind (run row27686Orientation.signs 8 0x862186b996b861a598a396a381938273)) = box27686_29_gram2220_run32 := by decide +kernel

private theorem box27686_29_gram2220_run : box27686_29_gram2219_left.bind (run row27686Orientation.signs 40 0x862186b996b861a598a396a3819382738261a6218621a940914086b961a598a387a396a390a38193a9839873a2738273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341) = box27686_29_gram2220_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x862186b996b861a598a396a3819382738261a6218621a940914086b961a598a387a396a390a38193a9839873a2738273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341 box27686_29_gram2220_run0_eq (box27686_29_gram2220_run32_eq)

def box27686_29_gram2220 : Tree 12 := .close 40 0x862186b996b861a598a396a3819382738261a6218621a940914086b961a598a387a396a390a38193a9839873a2738273a073a65363525371a34132a0a940a67587a35273a07375a182a1a471a371a341
private theorem box27686_29_gram2220_checked : box27686_29_gram2220.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2219_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2220_run (by decide +kernel)

private def box27686_29_gram2221_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2219_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b861a581939873827380739671a621862176219740914086b961a597a387a396a382a390a38193a9839873a2738273a6539143769263525371a341403192a0a9409740914043a7a67587a396a392a390a3a983a2735273a07375a182a1a471a341))).map Grid.toRows)
private def box27686_29_gram2221_run0 : Option (Grid 12) := box27686_29_gram2221_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2221_run0_eq : (box27686_29_gram2219_right.bind (run row27686Orientation.signs 32 0x60828072607276816081826186b996b861a581939873827380739671a621862176219740914086b961a597a387a396a382a390a38193a9839873a2738273a6539143769263525371a341403192a0a9409740914043a7a67587a396a392a390a3a983a2735273a07375a182a1a471a341)) = box27686_29_gram2221_run0 := by decide +kernel

private def box27686_29_gram2221_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2221_run0.bind (run row27686Orientation.signs 24 0x60828072607276816081826186b996b861a581939873827380739671a621862176219740914086b961a597a387a396a3))).map Grid.toRows)
private def box27686_29_gram2221_run32 : Option (Grid 12) := box27686_29_gram2221_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2221_run32_eq : (box27686_29_gram2221_run0.bind (run row27686Orientation.signs 24 0x60828072607276816081826186b996b861a581939873827380739671a621862176219740914086b961a597a387a396a3)) = box27686_29_gram2221_run32 := by decide +kernel

private theorem box27686_29_gram2221_run : box27686_29_gram2219_right.bind (run row27686Orientation.signs 56 0x60828072607276816081826186b996b861a581939873827380739671a621862176219740914086b961a597a387a396a382a390a38193a9839873a2738273a6539143769263525371a341403192a0a9409740914043a7a67587a396a392a390a3a983a2735273a07375a182a1a471a341) = box27686_29_gram2221_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x60828072607276816081826186b996b861a581939873827380739671a621862176219740914086b961a597a387a396a382a390a38193a9839873a2738273a6539143769263525371a341403192a0a9409740914043a7a67587a396a392a390a3a983a2735273a07375a182a1a471a341 box27686_29_gram2221_run0_eq (box27686_29_gram2221_run32_eq)

def box27686_29_gram2221 : Tree 12 := .close 56 0x60828072607276816081826186b996b861a581939873827380739671a621862176219740914086b961a597a387a396a382a390a38193a9839873a2738273a6539143769263525371a341403192a0a9409740914043a7a67587a396a392a390a3a983a2735273a07375a182a1a471a341
private theorem box27686_29_gram2221_checked : box27686_29_gram2221.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2219_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2221_run (by decide +kernel)

def box27686_29_gram2219 : Tree 12 := .split 20 0x6352974052732173637240313270a940984084a787a380a3a073807391439043a371537143717031 1 10 (136203488554297) box27686_29_gram2220 box27686_29_gram2221
private theorem box27686_29_gram2219_checked : box27686_29_gram2219.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2218_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2219_run box27686_29_gram2219_left_eq box27686_29_gram2219_right_eq box27686_29_gram2220_checked box27686_29_gram2221_checked

private def box27686_29_gram2222_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2218_right.bind (run row27686Orientation.signs 18 0x2173637240313270a9409840974084a787a3a073807391439043a3716371537143717031))).map Grid.toRows)
private def box27686_29_gram2222_run0 : Option (Grid 12) := box27686_29_gram2222_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2222_run0_eq : (box27686_29_gram2218_right.bind (run row27686Orientation.signs 18 0x2173637240313270a9409840974084a787a3a073807391439043a3716371537143717031)) = box27686_29_gram2222_run0 := by decide +kernel

private theorem box27686_29_gram2222_run : box27686_29_gram2218_right.bind (run row27686Orientation.signs 18 0x2173637240313270a9409840974084a787a3a073807391439043a3716371537143717031) = box27686_29_gram2222_run0 :=
  box27686_29_gram2222_run0_eq

private def box27686_29_gram2222_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2222_run0 0 0 1 10 (136203488554297) false).map Grid.toRows)
private def box27686_29_gram2222_left : Option (Grid 12) := box27686_29_gram2222_leftRows.map Grid.ofRows
private theorem box27686_29_gram2222_left_eq : splitChild? row27686Orientation.signs box27686_29_gram2222_run0 0 0 1 10 (136203488554297) false = box27686_29_gram2222_left := by decide +kernel

private def box27686_29_gram2222_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_29_gram2222_run0 0 0 1 10 (136203488554297) true).map Grid.toRows)
private def box27686_29_gram2222_right : Option (Grid 12) := box27686_29_gram2222_rightRows.map Grid.ofRows
private theorem box27686_29_gram2222_right_eq : splitChild? row27686Orientation.signs box27686_29_gram2222_run0 0 0 1 10 (136203488554297) true = box27686_29_gram2222_right := by decide +kernel

private def box27686_29_gram2223_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2222_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67597a387a3a983527375a182a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2223_run0 : Option (Grid 12) := box27686_29_gram2223_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2223_run0_eq : (box27686_29_gram2222_left.bind (run row27686Orientation.signs 32 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67597a387a3a983527375a182a1a471a051a341)) = box27686_29_gram2223_run0 := by decide +kernel

private def box27686_29_gram2223_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2223_run0.bind (run row27686Orientation.signs 11 0x8162826186b996b861a598a396a3819382736352a621))).map Grid.toRows)
private def box27686_29_gram2223_run32 : Option (Grid 12) := box27686_29_gram2223_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2223_run32_eq : (box27686_29_gram2223_run0.bind (run row27686Orientation.signs 11 0x8162826186b996b861a598a396a3819382736352a621)) = box27686_29_gram2223_run32 := by decide +kernel

private theorem box27686_29_gram2223_run : box27686_29_gram2222_left.bind (run row27686Orientation.signs 43 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67597a387a3a983527375a182a1a471a051a341) = box27686_29_gram2223_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67597a387a3a983527375a182a1a471a051a341 box27686_29_gram2223_run0_eq (box27686_29_gram2223_run32_eq)

def box27686_29_gram2223 : Tree 12 := .close 43 0x8162826186b996b861a598a396a3819382736352a621862132a0a940914086b961a598a387a396a390a38193a9839873a27382735273a073a65363525371a341a940a67597a387a3a983527375a182a1a471a051a341
private theorem box27686_29_gram2223_checked : box27686_29_gram2223.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2222_left = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2223_run (by decide +kernel)

private def box27686_29_gram2224_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2222_right.bind (run row27686Orientation.signs 32 0xa963a653a38263826372763276818261862186b963a996b861a598a387a396a38193987382736352a341a6218621a940914086b943a761a587a396a382a38193a9839873a27382735273a073a6539143904363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341))).map Grid.toRows)
private def box27686_29_gram2224_run0 : Option (Grid 12) := box27686_29_gram2224_run0Rows.map Grid.ofRows
private theorem box27686_29_gram2224_run0_eq : (box27686_29_gram2222_right.bind (run row27686Orientation.signs 32 0xa963a653a38263826372763276818261862186b963a996b861a598a387a396a38193987382736352a341a6218621a940914086b943a761a587a396a382a38193a9839873a27382735273a073a6539143904363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341)) = box27686_29_gram2224_run0 := by decide +kernel

private def box27686_29_gram2224_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_29_gram2224_run0.bind (run row27686Orientation.signs 26 0xa963a653a38263826372763276818261862186b963a996b861a598a387a396a38193987382736352a341a6218621a940914086b9))).map Grid.toRows)
private def box27686_29_gram2224_run32 : Option (Grid 12) := box27686_29_gram2224_run32Rows.map Grid.ofRows
private theorem box27686_29_gram2224_run32_eq : (box27686_29_gram2224_run0.bind (run row27686Orientation.signs 26 0xa963a653a38263826372763276818261862186b963a996b861a598a387a396a38193987382736352a341a6218621a940914086b9)) = box27686_29_gram2224_run32 := by decide +kernel

private theorem box27686_29_gram2224_run : box27686_29_gram2222_right.bind (run row27686Orientation.signs 58 0xa963a653a38263826372763276818261862186b963a996b861a598a387a396a38193987382736352a341a6218621a940914086b943a761a587a396a382a38193a9839873a27382735273a073a6539143904363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341) = box27686_29_gram2224_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0xa963a653a38263826372763276818261862186b963a996b861a598a387a396a38193987382736352a341a6218621a940914086b943a761a587a396a382a38193a9839873a27382735273a073a6539143904363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341 box27686_29_gram2224_run0_eq (box27686_29_gram2224_run32_eq)

def box27686_29_gram2224 : Tree 12 := .close 58 0xa963a653a38263826372763276818261862186b963a996b861a598a387a396a38193987382736352a341a6218621a940914086b943a761a587a396a382a38193a9839873a27382735273a073a6539143904363525371a341403132a0a940974043a7a67587a35273a07375a182a1a471a051a341
private theorem box27686_29_gram2224_checked : box27686_29_gram2224.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2222_right = true :=
  Tree.checkToFrom_close_eq box27686_29_gram2224_run (by decide +kernel)

def box27686_29_gram2222 : Tree 12 := .split 18 0x2173637240313270a9409840974084a787a3a073807391439043a3716371537143717031 1 10 (136203488554297) box27686_29_gram2223 box27686_29_gram2224
private theorem box27686_29_gram2222_checked : box27686_29_gram2222.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2218_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2222_run box27686_29_gram2222_left_eq box27686_29_gram2222_right_eq box27686_29_gram2223_checked box27686_29_gram2224_checked

def box27686_29_gram2218 : Tree 12 := .split 12 0xa34197314031a67587a3507387a175a1a471a37163714371 3 7 (50748420181868) box27686_29_gram2219 box27686_29_gram2222
private theorem box27686_29_gram2218_checked : box27686_29_gram2218.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2214_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2218_run box27686_29_gram2218_left_eq box27686_29_gram2218_right_eq box27686_29_gram2219_checked box27686_29_gram2222_checked

def box27686_29_gram2214 : Tree 12 := .split 0 0x0 1 7 (-84480856542188) box27686_29_gram2215 box27686_29_gram2218
private theorem box27686_29_gram2214_checked : box27686_29_gram2214.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2208_right = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2214_run box27686_29_gram2214_left_eq box27686_29_gram2214_right_eq box27686_29_gram2215_checked box27686_29_gram2218_checked

def box27686_29_gram2208 : Tree 12 := .split 3 0x923032707031 1 10 (130578416770589) box27686_29_gram2209 box27686_29_gram2214
theorem box27686_29_gram2208_checked : box27686_29_gram2208.checkToFrom row27686Orientation.signs (fun _ => false) box27686_29_gram2207_left = true :=
  Tree.checkToFrom_split_eq box27686_29_gram2208_run box27686_29_gram2208_left_eq box27686_29_gram2208_right_eq box27686_29_gram2209_checked box27686_29_gram2214_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
