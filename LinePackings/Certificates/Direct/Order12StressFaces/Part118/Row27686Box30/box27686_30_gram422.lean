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
private def box27686_30_gram422_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram410_right.bind (run row27686Orientation.signs 3 0x87a3a3717031))).map Grid.toRows)
private def box27686_30_gram422_run0 : Option (Grid 12) := box27686_30_gram422_run0Rows.map Grid.ofRows
private theorem box27686_30_gram422_run0_eq : (box27686_30_gram410_right.bind (run row27686Orientation.signs 3 0x87a3a3717031)) = box27686_30_gram422_run0 := by decide +kernel

private theorem box27686_30_gram422_run : box27686_30_gram410_right.bind (run row27686Orientation.signs 3 0x87a3a3717031) = box27686_30_gram422_run0 :=
  box27686_30_gram422_run0_eq

private def box27686_30_gram422_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram422_run0 0 0 1 10 (108467895340888) false).map Grid.toRows)
private def box27686_30_gram422_left : Option (Grid 12) := box27686_30_gram422_leftRows.map Grid.ofRows
private theorem box27686_30_gram422_left_eq : splitChild? row27686Orientation.signs box27686_30_gram422_run0 0 0 1 10 (108467895340888) false = box27686_30_gram422_left := by decide +kernel

private def box27686_30_gram422_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram422_run0 0 0 1 10 (108467895340888) true).map Grid.toRows)
private def box27686_30_gram422_right : Option (Grid 12) := box27686_30_gram422_rightRows.map Grid.ofRows
private theorem box27686_30_gram422_right_eq : splitChild? row27686Orientation.signs box27686_30_gram422_run0 0 0 1 10 (108467895340888) true = box27686_30_gram422_right := by decide +kernel

private def box27686_30_gram423_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram422_left.bind (run row27686Orientation.signs 28 0x817387a184a1817387a1817387a1817387a184939783817387a1984084938173807387a184a184718473817387a198108173807387a1a471))).map Grid.toRows)
private def box27686_30_gram423_run0 : Option (Grid 12) := box27686_30_gram423_run0Rows.map Grid.ofRows
private theorem box27686_30_gram423_run0_eq : (box27686_30_gram422_left.bind (run row27686Orientation.signs 28 0x817387a184a1817387a1817387a1817387a184939783817387a1984084938173807387a184a184718473817387a198108173807387a1a471)) = box27686_30_gram423_run0 := by decide +kernel

private theorem box27686_30_gram423_run : box27686_30_gram422_left.bind (run row27686Orientation.signs 28 0x817387a184a1817387a1817387a1817387a184939783817387a1984084938173807387a184a184718473817387a198108173807387a1a471) = box27686_30_gram423_run0 :=
  box27686_30_gram423_run0_eq

private def box27686_30_gram423_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram423_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram423_left : Option (Grid 12) := box27686_30_gram423_leftRows.map Grid.ofRows
private theorem box27686_30_gram423_left_eq : splitChild? row27686Orientation.signs box27686_30_gram423_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram423_left := by decide +kernel

private def box27686_30_gram423_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram423_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram423_right : Option (Grid 12) := box27686_30_gram423_rightRows.map Grid.ofRows
private theorem box27686_30_gram423_right_eq : splitChild? row27686Orientation.signs box27686_30_gram423_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram423_right := by decide +kernel

private def box27686_30_gram424_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram423_left.bind (run row27686Orientation.signs 20 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a187417031))).map Grid.toRows)
private def box27686_30_gram424_run0 : Option (Grid 12) := box27686_30_gram424_run0Rows.map Grid.ofRows
private theorem box27686_30_gram424_run0_eq : (box27686_30_gram423_left.bind (run row27686Orientation.signs 20 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a187417031)) = box27686_30_gram424_run0 := by decide +kernel

private theorem box27686_30_gram424_run : box27686_30_gram423_left.bind (run row27686Orientation.signs 20 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a187417031) = box27686_30_gram424_run0 :=
  box27686_30_gram424_run0_eq

def box27686_30_gram424 : Tree 12 := .close 20 0x7193978387a1819098109174978390839873807387a180919731917497839173817387a187417031
private theorem box27686_30_gram424_checked : box27686_30_gram424.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram423_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram424_run (by decide +kernel)

private def box27686_30_gram425_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram423_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b19891749783987387a187419731b7949174b1939783817387a18741b39898735273817387a15371874197313270917484939783817387a175a143717031))).map Grid.toRows)
private def box27686_30_gram425_run0 : Option (Grid 12) := box27686_30_gram425_run0Rows.map Grid.ofRows
private theorem box27686_30_gram425_run0_eq : (box27686_30_gram423_right.bind (run row27686Orientation.signs 32 0x52b6b265b573b273b753b781b398b19891749783987387a187419731b7949174b1939783817387a18741b39898735273817387a15371874197313270917484939783817387a175a143717031)) = box27686_30_gram425_run0 := by decide +kernel

private def box27686_30_gram425_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram425_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b753b781))).map Grid.toRows)
private def box27686_30_gram425_run32 : Option (Grid 12) := box27686_30_gram425_run32Rows.map Grid.ofRows
private theorem box27686_30_gram425_run32_eq : (box27686_30_gram425_run0.bind (run row27686Orientation.signs 6 0x52b6b265b573b273b753b781)) = box27686_30_gram425_run32 := by decide +kernel

private theorem box27686_30_gram425_run : box27686_30_gram423_right.bind (run row27686Orientation.signs 38 0x52b6b265b573b273b753b781b398b19891749783987387a187419731b7949174b1939783817387a18741b39898735273817387a15371874197313270917484939783817387a175a143717031) = box27686_30_gram425_run32 :=
  run_from_eq row27686Orientation.signs 32 6 0x52b6b265b573b273b753b781b398b19891749783987387a187419731b7949174b1939783817387a18741b39898735273817387a15371874197313270917484939783817387a175a143717031 box27686_30_gram425_run0_eq (box27686_30_gram425_run32_eq)

def box27686_30_gram425 : Tree 12 := .close 38 0x52b6b265b573b273b753b781b398b19891749783987387a187419731b7949174b1939783817387a18741b39898735273817387a15371874197313270917484939783817387a175a143717031
private theorem box27686_30_gram425_checked : box27686_30_gram425.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram423_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram425_run (by decide +kernel)

def box27686_30_gram423 : Tree 12 := .split 28 0x817387a184a1817387a1817387a1817387a184939783817387a1984084938173807387a184a184718473817387a198108173807387a1a471 1 7 (-86013174373093) box27686_30_gram424 box27686_30_gram425
private theorem box27686_30_gram423_checked : box27686_30_gram423.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram422_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram423_run box27686_30_gram423_left_eq box27686_30_gram423_right_eq box27686_30_gram424_checked box27686_30_gram425_checked

private def box27686_30_gram426_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram422_right.bind (run row27686Orientation.signs 1 0x85a1))).map Grid.toRows)
private def box27686_30_gram426_run0 : Option (Grid 12) := box27686_30_gram426_run0Rows.map Grid.ofRows
private theorem box27686_30_gram426_run0_eq : (box27686_30_gram422_right.bind (run row27686Orientation.signs 1 0x85a1)) = box27686_30_gram426_run0 := by decide +kernel

private theorem box27686_30_gram426_run : box27686_30_gram422_right.bind (run row27686Orientation.signs 1 0x85a1) = box27686_30_gram426_run0 :=
  box27686_30_gram426_run0_eq

private def box27686_30_gram426_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram426_run0 0 0 1 7 (-86013174373093) false).map Grid.toRows)
private def box27686_30_gram426_left : Option (Grid 12) := box27686_30_gram426_leftRows.map Grid.ofRows
private theorem box27686_30_gram426_left_eq : splitChild? row27686Orientation.signs box27686_30_gram426_run0 0 0 1 7 (-86013174373093) false = box27686_30_gram426_left := by decide +kernel

private def box27686_30_gram426_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram426_run0 0 0 1 7 (-86013174373093) true).map Grid.toRows)
private def box27686_30_gram426_right : Option (Grid 12) := box27686_30_gram426_rightRows.map Grid.ofRows
private theorem box27686_30_gram426_right_eq : splitChild? row27686Orientation.signs box27686_30_gram426_run0 0 0 1 7 (-86013174373093) true = box27686_30_gram426_right := by decide +kernel

private def box27686_30_gram427_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram426_left.bind (run row27686Orientation.signs 32 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b79491749783817387a1874198408173807387a184a18741817387a184a18741817387a184a18741817387a184a18741817387a184a1874181738471874190a38493a98381736152605287a184715031a940984087a3527381732173807384715371a341403132709810847587a380a38493a07387a175a154a1a471a37143717031))).map Grid.toRows)
private def box27686_30_gram427_run0 : Option (Grid 12) := box27686_30_gram427_run0Rows.map Grid.ofRows
private theorem box27686_30_gram427_run0_eq : (box27686_30_gram426_left.bind (run row27686Orientation.signs 32 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b79491749783817387a1874198408173807387a184a18741817387a184a18741817387a184a18741817387a184a18741817387a184a1874181738471874190a38493a98381736152605287a184715031a940984087a3527381732173807384715371a341403132709810847587a380a38493a07387a175a154a1a471a37143717031)) = box27686_30_gram427_run0 := by decide +kernel

private def box27686_30_gram427_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram427_run0.bind (run row27686Orientation.signs 32 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b79491749783817387a1874198408173807387a184a18741817387a184a18741817387a184a18741817387a184a18741817387a184a1874181738471874190a38493))).map Grid.toRows)
private def box27686_30_gram427_run32 : Option (Grid 12) := box27686_30_gram427_run32Rows.map Grid.ofRows
private theorem box27686_30_gram427_run32_eq : (box27686_30_gram427_run0.bind (run row27686Orientation.signs 32 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b79491749783817387a1874198408173807387a184a18741817387a184a18741817387a184a18741817387a184a18741817387a184a1874181738471874190a38493)) = box27686_30_gram427_run32 := by decide +kernel

private def box27686_30_gram427_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram427_run32.bind (run row27686Orientation.signs 17 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b794))).map Grid.toRows)
private def box27686_30_gram427_run64 : Option (Grid 12) := box27686_30_gram427_run64Rows.map Grid.ofRows
private theorem box27686_30_gram427_run64_eq : (box27686_30_gram427_run32.bind (run row27686Orientation.signs 17 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b794)) = box27686_30_gram427_run64 := by decide +kernel

private theorem box27686_30_gram427_run : box27686_30_gram426_left.bind (run row27686Orientation.signs 81 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b79491749783817387a1874198408173807387a184a18741817387a184a18741817387a184a18741817387a184a18741817387a184a1874181738471874190a38493a98381736152605287a184715031a940984087a3527381732173807384715371a341403132709810847587a380a38493a07387a175a154a1a471a37143717031) = box27686_30_gram427_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b79491749783817387a1874198408173807387a184a18741817387a184a18741817387a184a18741817387a184a18741817387a184a1874181738471874190a38493a98381736152605287a184715031a940984087a3527381732173807384715371a341403132709810847587a380a38493a07387a175a154a1a471a37143717031 box27686_30_gram427_run0_eq (run_from_eq row27686Orientation.signs 32 17 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b79491749783817387a1874198408173807387a184a18741817387a184a18741817387a184a18741817387a184a18741817387a184a1874181738471874190a38493 box27686_30_gram427_run32_eq (box27686_30_gram427_run64_eq))

private def box27686_30_gram427_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram427_run64 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram427_left : Option (Grid 12) := box27686_30_gram427_leftRows.map Grid.ofRows
private theorem box27686_30_gram427_left_eq : splitChild? row27686Orientation.signs box27686_30_gram427_run64 0 0 3 7 (-7520441791939) false = box27686_30_gram427_left := by decide +kernel

private def box27686_30_gram427_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram427_run64 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram427_right : Option (Grid 12) := box27686_30_gram427_rightRows.map Grid.ofRows
private theorem box27686_30_gram427_right_eq : splitChild? row27686Orientation.signs box27686_30_gram427_run64 0 0 3 7 (-7520441791939) true = box27686_30_gram427_right := by decide +kernel

private def box27686_30_gram428_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram427_left.bind (run row27686Orientation.signs 32 0x76b3b7537653b382b3526352b732b53263b8b39852b6b2659873b573b27382735273b35287a1b78187419731862132706320b598b398b198b785b265b79495749174849397839873b57395738573827352738173217387a1b7818571537143719741874170313270))).map Grid.toRows)
private def box27686_30_gram428_run0 : Option (Grid 12) := box27686_30_gram428_run0Rows.map Grid.ofRows
private theorem box27686_30_gram428_run0_eq : (box27686_30_gram427_left.bind (run row27686Orientation.signs 32 0x76b3b7537653b382b3526352b732b53263b8b39852b6b2659873b573b27382735273b35287a1b78187419731862132706320b598b398b198b785b265b79495749174849397839873b57395738573827352738173217387a1b7818571537143719741874170313270)) = box27686_30_gram428_run0 := by decide +kernel

private def box27686_30_gram428_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram428_run0.bind (run row27686Orientation.signs 20 0x76b3b7537653b382b3526352b732b53263b8b39852b6b2659873b573b27382735273b35287a1b781))).map Grid.toRows)
private def box27686_30_gram428_run32 : Option (Grid 12) := box27686_30_gram428_run32Rows.map Grid.ofRows
private theorem box27686_30_gram428_run32_eq : (box27686_30_gram428_run0.bind (run row27686Orientation.signs 20 0x76b3b7537653b382b3526352b732b53263b8b39852b6b2659873b573b27382735273b35287a1b781)) = box27686_30_gram428_run32 := by decide +kernel

private theorem box27686_30_gram428_run : box27686_30_gram427_left.bind (run row27686Orientation.signs 52 0x76b3b7537653b382b3526352b732b53263b8b39852b6b2659873b573b27382735273b35287a1b78187419731862132706320b598b398b198b785b265b79495749174849397839873b57395738573827352738173217387a1b7818571537143719741874170313270) = box27686_30_gram428_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x76b3b7537653b382b3526352b732b53263b8b39852b6b2659873b573b27382735273b35287a1b78187419731862132706320b598b398b198b785b265b79495749174849397839873b57395738573827352738173217387a1b7818571537143719741874170313270 box27686_30_gram428_run0_eq (box27686_30_gram428_run32_eq)

def box27686_30_gram428 : Tree 12 := .close 52 0x76b3b7537653b382b3526352b732b53263b8b39852b6b2659873b573b27382735273b35287a1b78187419731862132706320b598b398b198b785b265b79495749174849397839873b57395738573827352738173217387a1b7818571537143719741874170313270
private theorem box27686_30_gram428_checked : box27686_30_gram428.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram427_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram428_run (by decide +kernel)

private def box27686_30_gram429_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram427_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b2732173b753a6536352b732b781874132706320b598b398b198b785b265b794b18495749174849397839873b573957385735273817387a1b78185714371973170313270))).map Grid.toRows)
private def box27686_30_gram429_run0 : Option (Grid 12) := box27686_30_gram429_run0Rows.map Grid.ofRows
private theorem box27686_30_gram429_run0_eq : (box27686_30_gram427_right.bind (run row27686Orientation.signs 32 0x21b661a5b175b2732173b753a6536352b732b781874132706320b598b398b198b785b265b794b18495749174849397839873b573957385735273817387a1b78185714371973170313270)) = box27686_30_gram429_run0 := by decide +kernel

private def box27686_30_gram429_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram429_run0.bind (run row27686Orientation.signs 5 0x21b661a5b175b2732173))).map Grid.toRows)
private def box27686_30_gram429_run32 : Option (Grid 12) := box27686_30_gram429_run32Rows.map Grid.ofRows
private theorem box27686_30_gram429_run32_eq : (box27686_30_gram429_run0.bind (run row27686Orientation.signs 5 0x21b661a5b175b2732173)) = box27686_30_gram429_run32 := by decide +kernel

private theorem box27686_30_gram429_run : box27686_30_gram427_right.bind (run row27686Orientation.signs 37 0x21b661a5b175b2732173b753a6536352b732b781874132706320b598b398b198b785b265b794b18495749174849397839873b573957385735273817387a1b78185714371973170313270) = box27686_30_gram429_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x21b661a5b175b2732173b753a6536352b732b781874132706320b598b398b198b785b265b794b18495749174849397839873b573957385735273817387a1b78185714371973170313270 box27686_30_gram429_run0_eq (box27686_30_gram429_run32_eq)

def box27686_30_gram429 : Tree 12 := .close 37 0x21b661a5b175b2732173b753a6536352b732b781874132706320b598b398b198b785b265b794b18495749174849397839873b573957385735273817387a1b78185714371973170313270
private theorem box27686_30_gram429_checked : box27686_30_gram429.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram427_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram429_run (by decide +kernel)

def box27686_30_gram427 : Tree 12 := .split 81 0xb398b1989174978398739173817387a19741b19397839173817387a18741b398b79491749783817387a1874198408173807387a184a18741817387a184a18741817387a184a18741817387a184a18741817387a184a1874181738471874190a38493a98381736152605287a184715031a940984087a3527381732173807384715371a341403132709810847587a380a38493a07387a175a154a1a471a37143717031 3 7 (-7520441791939) box27686_30_gram428 box27686_30_gram429
private theorem box27686_30_gram427_checked : box27686_30_gram427.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram426_left = true :=
  Tree.checkToFrom_split_eq box27686_30_gram427_run box27686_30_gram427_left_eq box27686_30_gram427_right_eq box27686_30_gram428_checked box27686_30_gram429_checked

private def box27686_30_gram430_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram426_right.bind (run row27686Orientation.signs 19 0x98406320605287a18471503152738173807354715371327084a787a387a175a1a471a3717031))).map Grid.toRows)
private def box27686_30_gram430_run0 : Option (Grid 12) := box27686_30_gram430_run0Rows.map Grid.ofRows
private theorem box27686_30_gram430_run0_eq : (box27686_30_gram426_right.bind (run row27686Orientation.signs 19 0x98406320605287a18471503152738173807354715371327084a787a387a175a1a471a3717031)) = box27686_30_gram430_run0 := by decide +kernel

private theorem box27686_30_gram430_run : box27686_30_gram426_right.bind (run row27686Orientation.signs 19 0x98406320605287a18471503152738173807354715371327084a787a387a175a1a471a3717031) = box27686_30_gram430_run0 :=
  box27686_30_gram430_run0_eq

private def box27686_30_gram430_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram430_run0 0 0 3 7 (-7520441791939) false).map Grid.toRows)
private def box27686_30_gram430_left : Option (Grid 12) := box27686_30_gram430_leftRows.map Grid.ofRows
private theorem box27686_30_gram430_left_eq : splitChild? row27686Orientation.signs box27686_30_gram430_run0 0 0 3 7 (-7520441791939) false = box27686_30_gram430_left := by decide +kernel

private def box27686_30_gram430_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_30_gram430_run0 0 0 3 7 (-7520441791939) true).map Grid.toRows)
private def box27686_30_gram430_right : Option (Grid 12) := box27686_30_gram430_rightRows.map Grid.ofRows
private theorem box27686_30_gram430_right_eq : splitChild? row27686Orientation.signs box27686_30_gram430_run0 0 0 3 7 (-7520441791939) true = box27686_30_gram430_right := by decide +kernel

private def box27686_30_gram431_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram430_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a69395626352862186b996b896a392a3a273827352738173217387a196a1637186219840321061a5a6758273817321738073a6536352763287a18471a94032109574917490a3978352738173217340313270a94087a38493a983a0736352a371537143717031))).map Grid.toRows)
private def box27686_30_gram431_run0 : Option (Grid 12) := box27686_30_gram431_run0Rows.map Grid.ofRows
private theorem box27686_30_gram431_run0_eq : (box27686_30_gram430_left.bind (run row27686Orientation.signs 32 0x63b996b8b39898b696a5a69395626352862186b996b896a392a3a273827352738173217387a196a1637186219840321061a5a6758273817321738073a6536352763287a18471a94032109574917490a3978352738173217340313270a94087a38493a983a0736352a371537143717031)) = box27686_30_gram431_run0 := by decide +kernel

private def box27686_30_gram431_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram431_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696a5a69395626352862186b996b896a392a3a273827352738173217387a196a16371862198403210))).map Grid.toRows)
private def box27686_30_gram431_run32 : Option (Grid 12) := box27686_30_gram431_run32Rows.map Grid.ofRows
private theorem box27686_30_gram431_run32_eq : (box27686_30_gram431_run0.bind (run row27686Orientation.signs 24 0x63b996b8b39898b696a5a69395626352862186b996b896a392a3a273827352738173217387a196a16371862198403210)) = box27686_30_gram431_run32 := by decide +kernel

private theorem box27686_30_gram431_run : box27686_30_gram430_left.bind (run row27686Orientation.signs 56 0x63b996b8b39898b696a5a69395626352862186b996b896a392a3a273827352738173217387a196a1637186219840321061a5a6758273817321738073a6536352763287a18471a94032109574917490a3978352738173217340313270a94087a38493a983a0736352a371537143717031) = box27686_30_gram431_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x63b996b8b39898b696a5a69395626352862186b996b896a392a3a273827352738173217387a196a1637186219840321061a5a6758273817321738073a6536352763287a18471a94032109574917490a3978352738173217340313270a94087a38493a983a0736352a371537143717031 box27686_30_gram431_run0_eq (box27686_30_gram431_run32_eq)

def box27686_30_gram431 : Tree 12 := .close 56 0x63b996b8b39898b696a5a69395626352862186b996b896a392a3a273827352738173217387a196a1637186219840321061a5a6758273817321738073a6536352763287a18471a94032109574917490a3978352738173217340313270a94087a38493a983a0736352a371537143717031
private theorem box27686_30_gram431_checked : box27686_30_gram431.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram430_left = true :=
  Tree.checkToFrom_close_eq box27686_30_gram431_run (by decide +kernel)

private def box27686_30_gram432_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram430_right.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a9659574a693857397539562635287a18741321086b996b898a396a392a3a273527381732173a653635296a1637187418621a9409840321061a5a675917490a3978382735273817321738073a653635276328471874140313270a94087a38493a98352738173a0736352a371437170313270))).map Grid.toRows)
private def box27686_30_gram432_run0 : Option (Grid 12) := box27686_30_gram432_run0Rows.map Grid.ofRows
private theorem box27686_30_gram432_run0_eq : (box27686_30_gram430_right.bind (run row27686Orientation.signs 32 0xb98698a596a586a5a9659574a693857397539562635287a18741321086b996b898a396a392a3a273527381732173a653635296a1637187418621a9409840321061a5a675917490a3978382735273817321738073a653635276328471874140313270a94087a38493a98352738173a0736352a371437170313270)) = box27686_30_gram432_run0 := by decide +kernel

private def box27686_30_gram432_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_30_gram432_run0.bind (run row27686Orientation.signs 29 0xb98698a596a586a5a9659574a693857397539562635287a18741321086b996b898a396a392a3a273527381732173a653635296a1637187418621))).map Grid.toRows)
private def box27686_30_gram432_run32 : Option (Grid 12) := box27686_30_gram432_run32Rows.map Grid.ofRows
private theorem box27686_30_gram432_run32_eq : (box27686_30_gram432_run0.bind (run row27686Orientation.signs 29 0xb98698a596a586a5a9659574a693857397539562635287a18741321086b996b898a396a392a3a273527381732173a653635296a1637187418621)) = box27686_30_gram432_run32 := by decide +kernel

private theorem box27686_30_gram432_run : box27686_30_gram430_right.bind (run row27686Orientation.signs 61 0xb98698a596a586a5a9659574a693857397539562635287a18741321086b996b898a396a392a3a273527381732173a653635296a1637187418621a9409840321061a5a675917490a3978382735273817321738073a653635276328471874140313270a94087a38493a98352738173a0736352a371437170313270) = box27686_30_gram432_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0xb98698a596a586a5a9659574a693857397539562635287a18741321086b996b898a396a392a3a273527381732173a653635296a1637187418621a9409840321061a5a675917490a3978382735273817321738073a653635276328471874140313270a94087a38493a98352738173a0736352a371437170313270 box27686_30_gram432_run0_eq (box27686_30_gram432_run32_eq)

def box27686_30_gram432 : Tree 12 := .close 61 0xb98698a596a586a5a9659574a693857397539562635287a18741321086b996b898a396a392a3a273527381732173a653635296a1637187418621a9409840321061a5a675917490a3978382735273817321738073a653635276328471874140313270a94087a38493a98352738173a0736352a371437170313270
private theorem box27686_30_gram432_checked : box27686_30_gram432.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram430_right = true :=
  Tree.checkToFrom_close_eq box27686_30_gram432_run (by decide +kernel)

def box27686_30_gram430 : Tree 12 := .split 19 0x98406320605287a18471503152738173807354715371327084a787a387a175a1a471a3717031 3 7 (-7520441791939) box27686_30_gram431 box27686_30_gram432
private theorem box27686_30_gram430_checked : box27686_30_gram430.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram426_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram430_run box27686_30_gram430_left_eq box27686_30_gram430_right_eq box27686_30_gram431_checked box27686_30_gram432_checked

def box27686_30_gram426 : Tree 12 := .split 1 0x85a1 1 7 (-86013174373093) box27686_30_gram427 box27686_30_gram430
private theorem box27686_30_gram426_checked : box27686_30_gram426.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram422_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram426_run box27686_30_gram426_left_eq box27686_30_gram426_right_eq box27686_30_gram427_checked box27686_30_gram430_checked

def box27686_30_gram422 : Tree 12 := .split 3 0x87a3a3717031 1 10 (108467895340888) box27686_30_gram423 box27686_30_gram426
theorem box27686_30_gram422_checked : box27686_30_gram422.checkToFrom row27686Orientation.signs (fun _ => false) box27686_30_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_30_gram422_run box27686_30_gram422_left_eq box27686_30_gram422_right_eq box27686_30_gram423_checked box27686_30_gram426_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
