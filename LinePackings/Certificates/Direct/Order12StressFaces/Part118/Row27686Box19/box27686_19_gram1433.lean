module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box19.Bounds

/-! # Gram checks for row 27686 on coherence interval 19

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_19_gram1433_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1432_left.bind (run row27686Orientation.signs 3 0xa051507375a1))).map Grid.toRows)
private def box27686_19_gram1433_run0 : Option (Grid 12) := box27686_19_gram1433_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1433_run0_eq : (box27686_19_gram1432_left.bind (run row27686Orientation.signs 3 0xa051507375a1)) = box27686_19_gram1433_run0 := by decide +kernel

private theorem box27686_19_gram1433_run : box27686_19_gram1432_left.bind (run row27686Orientation.signs 3 0xa051507375a1) = box27686_19_gram1433_run0 :=
  box27686_19_gram1433_run0_eq

private def box27686_19_gram1433_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1433_run0 0 0 3 7 (76643224788993) false).map Grid.toRows)
private def box27686_19_gram1433_left : Option (Grid 12) := box27686_19_gram1433_leftRows.map Grid.ofRows
private theorem box27686_19_gram1433_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1433_run0 0 0 3 7 (76643224788993) false = box27686_19_gram1433_left := by decide +kernel

private def box27686_19_gram1433_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1433_run0 0 0 3 7 (76643224788993) true).map Grid.toRows)
private def box27686_19_gram1433_right : Option (Grid 12) := box27686_19_gram1433_rightRows.map Grid.ofRows
private theorem box27686_19_gram1433_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1433_run0 0 0 3 7 (76643224788993) true = box27686_19_gram1433_right := by decide +kernel

private def box27686_19_gram1434_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1433_left.bind (run row27686Orientation.signs 1 0x9230))).map Grid.toRows)
private def box27686_19_gram1434_run0 : Option (Grid 12) := box27686_19_gram1434_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1434_run0_eq : (box27686_19_gram1433_left.bind (run row27686Orientation.signs 1 0x9230)) = box27686_19_gram1434_run0 := by decide +kernel

private theorem box27686_19_gram1434_run : box27686_19_gram1433_left.bind (run row27686Orientation.signs 1 0x9230) = box27686_19_gram1434_run0 :=
  box27686_19_gram1434_run0_eq

private def box27686_19_gram1434_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1434_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1434_left : Option (Grid 12) := box27686_19_gram1434_leftRows.map Grid.ofRows
private theorem box27686_19_gram1434_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1434_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1434_left := by decide +kernel

private def box27686_19_gram1434_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1434_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1434_right : Option (Grid 12) := box27686_19_gram1434_rightRows.map Grid.ofRows
private theorem box27686_19_gram1434_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1434_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1434_right := by decide +kernel

private def box27686_19_gram1435_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1434_left.bind (run row27686Orientation.signs 28 0x81939840849384a0984084938073503184a09840974084a787a38493a0738073a341403187a391739143a471a37153714371327175317031))).map Grid.toRows)
private def box27686_19_gram1435_run0 : Option (Grid 12) := box27686_19_gram1435_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1435_run0_eq : (box27686_19_gram1434_left.bind (run row27686Orientation.signs 28 0x81939840849384a0984084938073503184a09840974084a787a38493a0738073a341403187a391739143a471a37153714371327175317031)) = box27686_19_gram1435_run0 := by decide +kernel

private theorem box27686_19_gram1435_run : box27686_19_gram1434_left.bind (run row27686Orientation.signs 28 0x81939840849384a0984084938073503184a09840974084a787a38493a0738073a341403187a391739143a471a37153714371327175317031) = box27686_19_gram1435_run0 :=
  box27686_19_gram1435_run0_eq

private def box27686_19_gram1435_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1435_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1435_left : Option (Grid 12) := box27686_19_gram1435_leftRows.map Grid.ofRows
private theorem box27686_19_gram1435_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1435_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1435_left := by decide +kernel

private def box27686_19_gram1435_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1435_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1435_right : Option (Grid 12) := box27686_19_gram1435_rightRows.map Grid.ofRows
private theorem box27686_19_gram1435_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1435_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1435_right := by decide +kernel

private def box27686_19_gram1436_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1435_left.bind (run row27686Orientation.signs 14 0x9174978387a18730913090a480a4a08487a380a3a983a471a051a341))).map Grid.toRows)
private def box27686_19_gram1436_run0 : Option (Grid 12) := box27686_19_gram1436_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1436_run0_eq : (box27686_19_gram1435_left.bind (run row27686Orientation.signs 14 0x9174978387a18730913090a480a4a08487a380a3a983a471a051a341)) = box27686_19_gram1436_run0 := by decide +kernel

private theorem box27686_19_gram1436_run : box27686_19_gram1435_left.bind (run row27686Orientation.signs 14 0x9174978387a18730913090a480a4a08487a380a3a983a471a051a341) = box27686_19_gram1436_run0 :=
  box27686_19_gram1436_run0_eq

def box27686_19_gram1436 : Tree 12 := .close 14 0x9174978387a18730913090a480a4a08487a380a3a983a471a051a341
private theorem box27686_19_gram1436_checked : box27686_19_gram1436.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1435_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1436_run (by decide +kernel)

private def box27686_19_gram1437_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1435_right.bind (run row27686Orientation.signs 32 0x52b6b573b792b562b781b2818271874192a082a021a08490a980a940974080a990a8b398b19852b6b265b184a084917498a3b2a381939783b573a2739173807387a1ba81b781874184a0a94090a8b398b198a084917498a3b79381939783b18352739173807387a1a341a4903270a940b39884a798a397a387a390a38193a9839873537170518741a341a94087a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1437_run0 : Option (Grid 12) := box27686_19_gram1437_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1437_run0_eq : (box27686_19_gram1435_right.bind (run row27686Orientation.signs 32 0x52b6b573b792b562b781b2818271874192a082a021a08490a980a940974080a990a8b398b19852b6b265b184a084917498a3b2a381939783b573a2739173807387a1ba81b781874184a0a94090a8b398b198a084917498a3b79381939783b18352739173807387a1a341a4903270a940b39884a798a397a387a390a38193a9839873537170518741a341a94087a3a07375a1a471a051a341)) = box27686_19_gram1437_run0 := by decide +kernel

private def box27686_19_gram1437_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1437_run0.bind (run row27686Orientation.signs 32 0x52b6b573b792b562b781b2818271874192a082a021a08490a980a940974080a990a8b398b19852b6b265b184a084917498a3b2a381939783b573a2739173807387a1ba81b781874184a0a94090a8b398b198a084917498a3))).map Grid.toRows)
private def box27686_19_gram1437_run32 : Option (Grid 12) := box27686_19_gram1437_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1437_run32_eq : (box27686_19_gram1437_run0.bind (run row27686Orientation.signs 32 0x52b6b573b792b562b781b2818271874192a082a021a08490a980a940974080a990a8b398b19852b6b265b184a084917498a3b2a381939783b573a2739173807387a1ba81b781874184a0a94090a8b398b198a084917498a3)) = box27686_19_gram1437_run32 := by decide +kernel

private def box27686_19_gram1437_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1437_run32.bind (run row27686Orientation.signs 12 0x52b6b573b792b562b781b2818271874192a082a021a08490))).map Grid.toRows)
private def box27686_19_gram1437_run64 : Option (Grid 12) := box27686_19_gram1437_run64Rows.map Grid.ofRows
private theorem box27686_19_gram1437_run64_eq : (box27686_19_gram1437_run32.bind (run row27686Orientation.signs 12 0x52b6b573b792b562b781b2818271874192a082a021a08490)) = box27686_19_gram1437_run64 := by decide +kernel

private theorem box27686_19_gram1437_run : box27686_19_gram1435_right.bind (run row27686Orientation.signs 76 0x52b6b573b792b562b781b2818271874192a082a021a08490a980a940974080a990a8b398b19852b6b265b184a084917498a3b2a381939783b573a2739173807387a1ba81b781874184a0a94090a8b398b198a084917498a3b79381939783b18352739173807387a1a341a4903270a940b39884a798a397a387a390a38193a9839873537170518741a341a94087a3a07375a1a471a051a341) = box27686_19_gram1437_run64 :=
  run_from_eq row27686Orientation.signs 32 44 0x52b6b573b792b562b781b2818271874192a082a021a08490a980a940974080a990a8b398b19852b6b265b184a084917498a3b2a381939783b573a2739173807387a1ba81b781874184a0a94090a8b398b198a084917498a3b79381939783b18352739173807387a1a341a4903270a940b39884a798a397a387a390a38193a9839873537170518741a341a94087a3a07375a1a471a051a341 box27686_19_gram1437_run0_eq (run_from_eq row27686Orientation.signs 32 12 0x52b6b573b792b562b781b2818271874192a082a021a08490a980a940974080a990a8b398b19852b6b265b184a084917498a3b2a381939783b573a2739173807387a1ba81b781874184a0a94090a8b398b198a084917498a3 box27686_19_gram1437_run32_eq (box27686_19_gram1437_run64_eq))

def box27686_19_gram1437 : Tree 12 := .close 76 0x52b6b573b792b562b781b2818271874192a082a021a08490a980a940974080a990a8b398b19852b6b265b184a084917498a3b2a381939783b573a2739173807387a1ba81b781874184a0a94090a8b398b198a084917498a3b79381939783b18352739173807387a1a341a4903270a940b39884a798a397a387a390a38193a9839873537170518741a341a94087a3a07375a1a471a051a341
private theorem box27686_19_gram1437_checked : box27686_19_gram1437.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1435_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1437_run (by decide +kernel)

def box27686_19_gram1435 : Tree 12 := .split 28 0x81939840849384a0984084938073503184a09840974084a787a38493a0738073a341403187a391739143a471a37153714371327175317031 1 10 (127148088925996) box27686_19_gram1436 box27686_19_gram1437
private theorem box27686_19_gram1435_checked : box27686_19_gram1435.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1434_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1435_run box27686_19_gram1435_left_eq box27686_19_gram1435_right_eq box27686_19_gram1436_checked box27686_19_gram1437_checked

private def box27686_19_gram1438_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1434_right.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a94098408073403184a787a38493a0739143a471a37143717031))).map Grid.toRows)
private def box27686_19_gram1438_run0 : Option (Grid 12) := box27686_19_gram1438_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1438_run0_eq : (box27686_19_gram1434_right.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a94098408073403184a787a38493a0739143a471a37143717031)) = box27686_19_gram1438_run0 := by decide +kernel

private theorem box27686_19_gram1438_run : box27686_19_gram1434_right.bind (run row27686Orientation.signs 18 0x81939840849398a084a0a94098408073403184a787a38493a0739143a471a37143717031) = box27686_19_gram1438_run0 :=
  box27686_19_gram1438_run0_eq

private def box27686_19_gram1438_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1438_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1438_left : Option (Grid 12) := box27686_19_gram1438_leftRows.map Grid.ofRows
private theorem box27686_19_gram1438_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1438_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1438_left := by decide +kernel

private def box27686_19_gram1438_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1438_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1438_right : Option (Grid 12) := box27686_19_gram1438_rightRows.map Grid.ofRows
private theorem box27686_19_gram1438_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1438_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1438_right := by decide +kernel

private def box27686_19_gram1439_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1438_left.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a19731917481939783917387a18741917481939783984387a18471874187a3a371))).map Grid.toRows)
private def box27686_19_gram1439_run0 : Option (Grid 12) := box27686_19_gram1439_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1439_run0_eq : (box27686_19_gram1438_left.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a19731917481939783917387a18741917481939783984387a18471874187a3a371)) = box27686_19_gram1439_run0 := by decide +kernel

private theorem box27686_19_gram1439_run : box27686_19_gram1438_left.bind (run row27686Orientation.signs 25 0x71a881a771948793819397839873917387a19731917481939783917387a18741917481939783984387a18471874187a3a371) = box27686_19_gram1439_run0 :=
  box27686_19_gram1439_run0_eq

def box27686_19_gram1439 : Tree 12 := .close 25 0x71a881a771948793819397839873917387a19731917481939783917387a18741917481939783984387a18471874187a3a371
private theorem box27686_19_gram1439_checked : box27686_19_gram1439.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1438_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1439_run (by decide +kernel)

private def box27686_19_gram1440_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1438_right.bind (run row27686Orientation.signs 13 0x87a19840819384a098408073847187a3a07375a1a471a051a341))).map Grid.toRows)
private def box27686_19_gram1440_run0 : Option (Grid 12) := box27686_19_gram1440_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1440_run0_eq : (box27686_19_gram1438_right.bind (run row27686Orientation.signs 13 0x87a19840819384a098408073847187a3a07375a1a471a051a341)) = box27686_19_gram1440_run0 := by decide +kernel

private theorem box27686_19_gram1440_run : box27686_19_gram1438_right.bind (run row27686Orientation.signs 13 0x87a19840819384a098408073847187a3a07375a1a471a051a341) = box27686_19_gram1440_run0 :=
  box27686_19_gram1440_run0_eq

private def box27686_19_gram1440_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1440_run0 0 0 3 7 (70695996724500) false).map Grid.toRows)
private def box27686_19_gram1440_left : Option (Grid 12) := box27686_19_gram1440_leftRows.map Grid.ofRows
private theorem box27686_19_gram1440_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1440_run0 0 0 3 7 (70695996724500) false = box27686_19_gram1440_left := by decide +kernel

private def box27686_19_gram1440_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1440_run0 0 0 3 7 (70695996724500) true).map Grid.toRows)
private def box27686_19_gram1440_right : Option (Grid 12) := box27686_19_gram1440_rightRows.map Grid.ofRows
private theorem box27686_19_gram1440_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1440_run0 0 0 3 7 (70695996724500) true = box27686_19_gram1440_right := by decide +kernel

private def box27686_19_gram1441_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1440_left.bind (run row27686Orientation.signs 32 0x21b66175b162b2817621b19861a5b184917481939783b18382739173a65376929672635287a19840b39884a7917492a38193a98397839873a2735273917321738073637287a18741a341403184a092a03270a9409740849381939783807376539143904363725371437170313270))).map Grid.toRows)
private def box27686_19_gram1441_run0 : Option (Grid 12) := box27686_19_gram1441_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1441_run0_eq : (box27686_19_gram1440_left.bind (run row27686Orientation.signs 32 0x21b66175b162b2817621b19861a5b184917481939783b18382739173a65376929672635287a19840b39884a7917492a38193a98397839873a2735273917321738073637287a18741a341403184a092a03270a9409740849381939783807376539143904363725371437170313270)) = box27686_19_gram1441_run0 := by decide +kernel

private def box27686_19_gram1441_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1441_run0.bind (run row27686Orientation.signs 23 0x21b66175b162b2817621b19861a5b184917481939783b18382739173a65376929672635287a19840b39884a79174))).map Grid.toRows)
private def box27686_19_gram1441_run32 : Option (Grid 12) := box27686_19_gram1441_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1441_run32_eq : (box27686_19_gram1441_run0.bind (run row27686Orientation.signs 23 0x21b66175b162b2817621b19861a5b184917481939783b18382739173a65376929672635287a19840b39884a79174)) = box27686_19_gram1441_run32 := by decide +kernel

private theorem box27686_19_gram1441_run : box27686_19_gram1440_left.bind (run row27686Orientation.signs 55 0x21b66175b162b2817621b19861a5b184917481939783b18382739173a65376929672635287a19840b39884a7917492a38193a98397839873a2735273917321738073637287a18741a341403184a092a03270a9409740849381939783807376539143904363725371437170313270) = box27686_19_gram1441_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x21b66175b162b2817621b19861a5b184917481939783b18382739173a65376929672635287a19840b39884a7917492a38193a98397839873a2735273917321738073637287a18741a341403184a092a03270a9409740849381939783807376539143904363725371437170313270 box27686_19_gram1441_run0_eq (box27686_19_gram1441_run32_eq)

def box27686_19_gram1441 : Tree 12 := .close 55 0x21b66175b162b2817621b19861a5b184917481939783b18382739173a65376929672635287a19840b39884a7917492a38193a98397839873a2735273917321738073637287a18741a341403184a092a03270a9409740849381939783807376539143904363725371437170313270
private theorem box27686_19_gram1441_checked : box27686_19_gram1441.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1440_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1441_run (by decide +kernel)

private def box27686_19_gram1442_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1440_right.bind (run row27686Orientation.signs 32 0x21b661a5b162b281a621b19861a5b1848193b18382739173a65363529840b398917498a39783a273527321738073637287a18741403184a03270a94084938193a983a07380737653914390436372a37153714371327170313270))).map Grid.toRows)
private def box27686_19_gram1442_run0 : Option (Grid 12) := box27686_19_gram1442_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1442_run0_eq : (box27686_19_gram1440_right.bind (run row27686Orientation.signs 32 0x21b661a5b162b281a621b19861a5b1848193b18382739173a65363529840b398917498a39783a273527321738073637287a18741403184a03270a94084938193a983a07380737653914390436372a37153714371327170313270)) = box27686_19_gram1442_run0 := by decide +kernel

private def box27686_19_gram1442_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1442_run0.bind (run row27686Orientation.signs 13 0x21b661a5b162b281a621b19861a5b1848193b18382739173a653))).map Grid.toRows)
private def box27686_19_gram1442_run32 : Option (Grid 12) := box27686_19_gram1442_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1442_run32_eq : (box27686_19_gram1442_run0.bind (run row27686Orientation.signs 13 0x21b661a5b162b281a621b19861a5b1848193b18382739173a653)) = box27686_19_gram1442_run32 := by decide +kernel

private theorem box27686_19_gram1442_run : box27686_19_gram1440_right.bind (run row27686Orientation.signs 45 0x21b661a5b162b281a621b19861a5b1848193b18382739173a65363529840b398917498a39783a273527321738073637287a18741403184a03270a94084938193a983a07380737653914390436372a37153714371327170313270) = box27686_19_gram1442_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x21b661a5b162b281a621b19861a5b1848193b18382739173a65363529840b398917498a39783a273527321738073637287a18741403184a03270a94084938193a983a07380737653914390436372a37153714371327170313270 box27686_19_gram1442_run0_eq (box27686_19_gram1442_run32_eq)

def box27686_19_gram1442 : Tree 12 := .close 45 0x21b661a5b162b281a621b19861a5b1848193b18382739173a65363529840b398917498a39783a273527321738073637287a18741403184a03270a94084938193a983a07380737653914390436372a37153714371327170313270
private theorem box27686_19_gram1442_checked : box27686_19_gram1442.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1440_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1442_run (by decide +kernel)

def box27686_19_gram1440 : Tree 12 := .split 13 0x87a19840819384a098408073847187a3a07375a1a471a051a341 3 7 (70695996724500) box27686_19_gram1441 box27686_19_gram1442
private theorem box27686_19_gram1440_checked : box27686_19_gram1440.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1438_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1440_run box27686_19_gram1440_left_eq box27686_19_gram1440_right_eq box27686_19_gram1441_checked box27686_19_gram1442_checked

def box27686_19_gram1438 : Tree 12 := .split 18 0x81939840849398a084a0a94098408073403184a787a38493a0739143a471a37143717031 1 10 (127148088925996) box27686_19_gram1439 box27686_19_gram1440
private theorem box27686_19_gram1438_checked : box27686_19_gram1438.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1434_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1438_run box27686_19_gram1438_left_eq box27686_19_gram1438_right_eq box27686_19_gram1439_checked box27686_19_gram1440_checked

def box27686_19_gram1434 : Tree 12 := .split 1 0x9230 1 7 (-81242858479229) box27686_19_gram1435 box27686_19_gram1438
private theorem box27686_19_gram1434_checked : box27686_19_gram1434.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1433_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1434_run box27686_19_gram1434_left_eq box27686_19_gram1434_right_eq box27686_19_gram1435_checked box27686_19_gram1438_checked

private def box27686_19_gram1443_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1433_right.bind (run row27686Orientation.signs 2 0x32717531))).map Grid.toRows)
private def box27686_19_gram1443_run0 : Option (Grid 12) := box27686_19_gram1443_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1443_run0_eq : (box27686_19_gram1433_right.bind (run row27686Orientation.signs 2 0x32717531)) = box27686_19_gram1443_run0 := by decide +kernel

private theorem box27686_19_gram1443_run : box27686_19_gram1433_right.bind (run row27686Orientation.signs 2 0x32717531) = box27686_19_gram1443_run0 :=
  box27686_19_gram1443_run0_eq

private def box27686_19_gram1443_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1443_run0 0 0 1 7 (-81242858479229) false).map Grid.toRows)
private def box27686_19_gram1443_left : Option (Grid 12) := box27686_19_gram1443_leftRows.map Grid.ofRows
private theorem box27686_19_gram1443_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1443_run0 0 0 1 7 (-81242858479229) false = box27686_19_gram1443_left := by decide +kernel

private def box27686_19_gram1443_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1443_run0 0 0 1 7 (-81242858479229) true).map Grid.toRows)
private def box27686_19_gram1443_right : Option (Grid 12) := box27686_19_gram1443_rightRows.map Grid.ofRows
private theorem box27686_19_gram1443_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1443_run0 0 0 1 7 (-81242858479229) true = box27686_19_gram1443_right := by decide +kernel

private def box27686_19_gram1444_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1443_left.bind (run row27686Orientation.signs 32 0x93a8a398a980a940984090a8a0848073403198a087a084a0a940849380734351984087a3403184a084a7a375a073807375a1a4715471a37153714371873175317031))).map Grid.toRows)
private def box27686_19_gram1444_run0 : Option (Grid 12) := box27686_19_gram1444_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1444_run0_eq : (box27686_19_gram1443_left.bind (run row27686Orientation.signs 32 0x93a8a398a980a940984090a8a0848073403198a087a084a0a940849380734351984087a3403184a084a7a375a073807375a1a4715471a37153714371873175317031)) = box27686_19_gram1444_run0 := by decide +kernel

private def box27686_19_gram1444_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1444_run0.bind (run row27686Orientation.signs 1 0x93a8))).map Grid.toRows)
private def box27686_19_gram1444_run32 : Option (Grid 12) := box27686_19_gram1444_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1444_run32_eq : (box27686_19_gram1444_run0.bind (run row27686Orientation.signs 1 0x93a8)) = box27686_19_gram1444_run32 := by decide +kernel

private theorem box27686_19_gram1444_run : box27686_19_gram1443_left.bind (run row27686Orientation.signs 33 0x93a8a398a980a940984090a8a0848073403198a087a084a0a940849380734351984087a3403184a084a7a375a073807375a1a4715471a37153714371873175317031) = box27686_19_gram1444_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x93a8a398a980a940984090a8a0848073403198a087a084a0a940849380734351984087a3403184a084a7a375a073807375a1a4715471a37153714371873175317031 box27686_19_gram1444_run0_eq (box27686_19_gram1444_run32_eq)

def box27686_19_gram1444 : Tree 12 := .close 33 0x93a8a398a980a940984090a8a0848073403198a087a084a0a940849380734351984087a3403184a084a7a375a073807375a1a4715471a37153714371873175317031
private theorem box27686_19_gram1444_checked : box27686_19_gram1444.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1443_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1444_run (by decide +kernel)

private def box27686_19_gram1445_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1443_right.bind (run row27686Orientation.signs 19 0x819398408493503184a09840403184a084a787a3a07380739143a471a3716371537143717031))).map Grid.toRows)
private def box27686_19_gram1445_run0 : Option (Grid 12) := box27686_19_gram1445_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1445_run0_eq : (box27686_19_gram1443_right.bind (run row27686Orientation.signs 19 0x819398408493503184a09840403184a084a787a3a07380739143a471a3716371537143717031)) = box27686_19_gram1445_run0 := by decide +kernel

private theorem box27686_19_gram1445_run : box27686_19_gram1443_right.bind (run row27686Orientation.signs 19 0x819398408493503184a09840403184a084a787a3a07380739143a471a3716371537143717031) = box27686_19_gram1445_run0 :=
  box27686_19_gram1445_run0_eq

private def box27686_19_gram1445_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1445_run0 0 0 1 10 (127148088925996) false).map Grid.toRows)
private def box27686_19_gram1445_left : Option (Grid 12) := box27686_19_gram1445_leftRows.map Grid.ofRows
private theorem box27686_19_gram1445_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1445_run0 0 0 1 10 (127148088925996) false = box27686_19_gram1445_left := by decide +kernel

private def box27686_19_gram1445_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1445_run0 0 0 1 10 (127148088925996) true).map Grid.toRows)
private def box27686_19_gram1445_right : Option (Grid 12) := box27686_19_gram1445_rightRows.map Grid.ofRows
private theorem box27686_19_gram1445_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1445_run0 0 0 1 10 (127148088925996) true = box27686_19_gram1445_right := by decide +kernel

private def box27686_19_gram1446_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1445_left.bind (run row27686Orientation.signs 24 0x41a881a48193917384a0a4908490a98090a8a0849174849397838073984387a184a0a940984087a380a3a471a371a051))).map Grid.toRows)
private def box27686_19_gram1446_run0 : Option (Grid 12) := box27686_19_gram1446_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1446_run0_eq : (box27686_19_gram1445_left.bind (run row27686Orientation.signs 24 0x41a881a48193917384a0a4908490a98090a8a0849174849397838073984387a184a0a940984087a380a3a471a371a051)) = box27686_19_gram1446_run0 := by decide +kernel

private theorem box27686_19_gram1446_run : box27686_19_gram1445_left.bind (run row27686Orientation.signs 24 0x41a881a48193917384a0a4908490a98090a8a0849174849397838073984387a184a0a940984087a380a3a471a371a051) = box27686_19_gram1446_run0 :=
  box27686_19_gram1446_run0_eq

def box27686_19_gram1446 : Tree 12 := .close 24 0x41a881a48193917384a0a4908490a98090a8a0849174849397838073984387a184a0a940984087a380a3a471a371a051
private theorem box27686_19_gram1446_checked : box27686_19_gram1446.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1445_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1446_run (by decide +kernel)

private def box27686_19_gram1447_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1445_right.bind (run row27686Orientation.signs 13 0x7653637284a0327080737051a67587a3a07375a1a471a371a051))).map Grid.toRows)
private def box27686_19_gram1447_run0 : Option (Grid 12) := box27686_19_gram1447_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1447_run0_eq : (box27686_19_gram1445_right.bind (run row27686Orientation.signs 13 0x7653637284a0327080737051a67587a3a07375a1a471a371a051)) = box27686_19_gram1447_run0 := by decide +kernel

private theorem box27686_19_gram1447_run : box27686_19_gram1445_right.bind (run row27686Orientation.signs 13 0x7653637284a0327080737051a67587a3a07375a1a471a371a051) = box27686_19_gram1447_run0 :=
  box27686_19_gram1447_run0_eq

private def box27686_19_gram1447_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1447_run0 0 0 3 7 (82590452853486) false).map Grid.toRows)
private def box27686_19_gram1447_left : Option (Grid 12) := box27686_19_gram1447_leftRows.map Grid.ofRows
private theorem box27686_19_gram1447_left_eq : splitChild? row27686Orientation.signs box27686_19_gram1447_run0 0 0 3 7 (82590452853486) false = box27686_19_gram1447_left := by decide +kernel

private def box27686_19_gram1447_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_19_gram1447_run0 0 0 3 7 (82590452853486) true).map Grid.toRows)
private def box27686_19_gram1447_right : Option (Grid 12) := box27686_19_gram1447_rightRows.map Grid.ofRows
private theorem box27686_19_gram1447_right_eq : splitChild? row27686Orientation.signs box27686_19_gram1447_run0 0 0 3 7 (82590452853486) true = box27686_19_gram1447_right := by decide +kernel

private def box27686_19_gram1448_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1447_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957398439571a621862184a0a980974086b982a761a5917498a396a39783a273827321738073a653635287a1a0518741503140313270a94084938193a9835273a073984391436372a3715371437170313270))).map Grid.toRows)
private def box27686_19_gram1448_run0 : Option (Grid 12) := box27686_19_gram1448_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1448_run0_eq : (box27686_19_gram1447_left.bind (run row27686Orientation.signs 32 0x86b996b898b696a5957398439571a621862184a0a980974086b982a761a5917498a396a39783a273827321738073a653635287a1a0518741503140313270a94084938193a9835273a073984391436372a3715371437170313270)) = box27686_19_gram1448_run0 := by decide +kernel

private def box27686_19_gram1448_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1448_run0.bind (run row27686Orientation.signs 13 0x86b996b898b696a5957398439571a621862184a0a980974086b9))).map Grid.toRows)
private def box27686_19_gram1448_run32 : Option (Grid 12) := box27686_19_gram1448_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1448_run32_eq : (box27686_19_gram1448_run0.bind (run row27686Orientation.signs 13 0x86b996b898b696a5957398439571a621862184a0a980974086b9)) = box27686_19_gram1448_run32 := by decide +kernel

private theorem box27686_19_gram1448_run : box27686_19_gram1447_left.bind (run row27686Orientation.signs 45 0x86b996b898b696a5957398439571a621862184a0a980974086b982a761a5917498a396a39783a273827321738073a653635287a1a0518741503140313270a94084938193a9835273a073984391436372a3715371437170313270) = box27686_19_gram1448_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0x86b996b898b696a5957398439571a621862184a0a980974086b982a761a5917498a396a39783a273827321738073a653635287a1a0518741503140313270a94084938193a9835273a073984391436372a3715371437170313270 box27686_19_gram1448_run0_eq (box27686_19_gram1448_run32_eq)

def box27686_19_gram1448 : Tree 12 := .close 45 0x86b996b898b696a5957398439571a621862184a0a980974086b982a761a5917498a396a39783a273827321738073a653635287a1a0518741503140313270a94084938193a9835273a073984391436372a3715371437170313270
private theorem box27686_19_gram1448_checked : box27686_19_gram1448.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1447_left = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1448_run (by decide +kernel)

private def box27686_19_gram1449_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1447_right.bind (run row27686Orientation.signs 32 0x98b6967595718621762182a09740213086b961a598a396a38193a983a2738073a653765398439543914363529571a351543140313270a94097405273a0735471a37163715371437132717051753170313270))).map Grid.toRows)
private def box27686_19_gram1449_run0 : Option (Grid 12) := box27686_19_gram1449_run0Rows.map Grid.ofRows
private theorem box27686_19_gram1449_run0_eq : (box27686_19_gram1447_right.bind (run row27686Orientation.signs 32 0x98b6967595718621762182a09740213086b961a598a396a38193a983a2738073a653765398439543914363529571a351543140313270a94097405273a0735471a37163715371437132717051753170313270)) = box27686_19_gram1449_run0 := by decide +kernel

private def box27686_19_gram1449_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_19_gram1449_run0.bind (run row27686Orientation.signs 9 0x98b6967595718621762182a09740213086b9))).map Grid.toRows)
private def box27686_19_gram1449_run32 : Option (Grid 12) := box27686_19_gram1449_run32Rows.map Grid.ofRows
private theorem box27686_19_gram1449_run32_eq : (box27686_19_gram1449_run0.bind (run row27686Orientation.signs 9 0x98b6967595718621762182a09740213086b9)) = box27686_19_gram1449_run32 := by decide +kernel

private theorem box27686_19_gram1449_run : box27686_19_gram1447_right.bind (run row27686Orientation.signs 41 0x98b6967595718621762182a09740213086b961a598a396a38193a983a2738073a653765398439543914363529571a351543140313270a94097405273a0735471a37163715371437132717051753170313270) = box27686_19_gram1449_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x98b6967595718621762182a09740213086b961a598a396a38193a983a2738073a653765398439543914363529571a351543140313270a94097405273a0735471a37163715371437132717051753170313270 box27686_19_gram1449_run0_eq (box27686_19_gram1449_run32_eq)

def box27686_19_gram1449 : Tree 12 := .close 41 0x98b6967595718621762182a09740213086b961a598a396a38193a983a2738073a653765398439543914363529571a351543140313270a94097405273a0735471a37163715371437132717051753170313270
private theorem box27686_19_gram1449_checked : box27686_19_gram1449.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1447_right = true :=
  Tree.checkToFrom_close_eq box27686_19_gram1449_run (by decide +kernel)

def box27686_19_gram1447 : Tree 12 := .split 13 0x7653637284a0327080737051a67587a3a07375a1a471a371a051 3 7 (82590452853486) box27686_19_gram1448 box27686_19_gram1449
private theorem box27686_19_gram1447_checked : box27686_19_gram1447.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1445_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1447_run box27686_19_gram1447_left_eq box27686_19_gram1447_right_eq box27686_19_gram1448_checked box27686_19_gram1449_checked

def box27686_19_gram1445 : Tree 12 := .split 19 0x819398408493503184a09840403184a084a787a3a07380739143a471a3716371537143717031 1 10 (127148088925996) box27686_19_gram1446 box27686_19_gram1447
private theorem box27686_19_gram1445_checked : box27686_19_gram1445.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1443_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1445_run box27686_19_gram1445_left_eq box27686_19_gram1445_right_eq box27686_19_gram1446_checked box27686_19_gram1447_checked

def box27686_19_gram1443 : Tree 12 := .split 2 0x32717531 1 7 (-81242858479229) box27686_19_gram1444 box27686_19_gram1445
private theorem box27686_19_gram1443_checked : box27686_19_gram1443.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1433_right = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1443_run box27686_19_gram1443_left_eq box27686_19_gram1443_right_eq box27686_19_gram1444_checked box27686_19_gram1445_checked

def box27686_19_gram1433 : Tree 12 := .split 3 0xa051507375a1 3 7 (76643224788993) box27686_19_gram1434 box27686_19_gram1443
theorem box27686_19_gram1433_checked : box27686_19_gram1433.checkToFrom row27686Orientation.signs (fun _ => false) box27686_19_gram1432_left = true :=
  Tree.checkToFrom_split_eq box27686_19_gram1433_run box27686_19_gram1433_left_eq box27686_19_gram1433_right_eq box27686_19_gram1434_checked box27686_19_gram1443_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
