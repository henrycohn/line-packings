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
private theorem box27686_25_gram393_run : box27686_25_gram363_right.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram363_right :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram363_right

private def box27686_25_gram393_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram363_right 0 0 1 10 (95180821442663) false).map Grid.toRows)
private def box27686_25_gram393_left : Option (Grid 12) := box27686_25_gram393_leftRows.map Grid.ofRows
private theorem box27686_25_gram393_left_eq : splitChild? row27686Orientation.signs box27686_25_gram363_right 0 0 1 10 (95180821442663) false = box27686_25_gram393_left := by decide +kernel

private def box27686_25_gram393_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram363_right 0 0 1 10 (95180821442663) true).map Grid.toRows)
private def box27686_25_gram393_right : Option (Grid 12) := box27686_25_gram393_rightRows.map Grid.ofRows
private theorem box27686_25_gram393_right_eq : splitChild? row27686Orientation.signs box27686_25_gram363_right 0 0 1 10 (95180821442663) true = box27686_25_gram393_right := by decide +kernel

private theorem box27686_25_gram394_run : box27686_25_gram393_left.bind (run row27686Orientation.signs 0 0x0) = box27686_25_gram393_left :=
  run_from_zero row27686Orientation.signs 0 box27686_25_gram393_left

private def box27686_25_gram394_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram393_left 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram394_left : Option (Grid 12) := box27686_25_gram394_leftRows.map Grid.ofRows
private theorem box27686_25_gram394_left_eq : splitChild? row27686Orientation.signs box27686_25_gram393_left 0 0 1 7 (-95180821442664) false = box27686_25_gram394_left := by decide +kernel

private def box27686_25_gram394_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram393_left 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram394_right : Option (Grid 12) := box27686_25_gram394_rightRows.map Grid.ofRows
private theorem box27686_25_gram394_right_eq : splitChild? row27686Orientation.signs box27686_25_gram393_left 0 0 1 7 (-95180821442664) true = box27686_25_gram394_right := by decide +kernel

private def box27686_25_gram395_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram394_left.bind (run row27686Orientation.signs 25 0x91749783917387a181909810917497839840981084a7807387a187a3a3414031849391434371437575a154a1a471a3717031))).map Grid.toRows)
private def box27686_25_gram395_run0 : Option (Grid 12) := box27686_25_gram395_run0Rows.map Grid.ofRows
private theorem box27686_25_gram395_run0_eq : (box27686_25_gram394_left.bind (run row27686Orientation.signs 25 0x91749783917387a181909810917497839840981084a7807387a187a3a3414031849391434371437575a154a1a471a3717031)) = box27686_25_gram395_run0 := by decide +kernel

private theorem box27686_25_gram395_run : box27686_25_gram394_left.bind (run row27686Orientation.signs 25 0x91749783917387a181909810917497839840981084a7807387a187a3a3414031849391434371437575a154a1a471a3717031) = box27686_25_gram395_run0 :=
  box27686_25_gram395_run0_eq

def box27686_25_gram395 : Tree 12 := .close 25 0x91749783917387a181909810917497839840981084a7807387a187a3a3414031849391434371437575a154a1a471a3717031
private theorem box27686_25_gram395_checked : box27686_25_gram395.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram394_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram395_run (by decide +kernel)

private def box27686_25_gram396_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram394_right.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b48142818471973170314031849082308130b19871949174978398739173807387a197319031703181307194917497839173807387a143918091813091749783807387a18091813098109173807387a18091b794b19491749783b08382739173817387a19783817387a1984098108173807387a1847184a78173914387a143713270437587a375a154a1a471a3717031))).map Grid.toRows)
private def box27686_25_gram396_run0 : Option (Grid 12) := box27686_25_gram396_run0Rows.map Grid.ofRows
private theorem box27686_25_gram396_run0_eq : (box27686_25_gram394_right.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b48142818471973170314031849082308130b19871949174978398739173807387a197319031703181307194917497839173807387a143918091813091749783807387a18091813098109173807387a18091b794b19491749783b08382739173817387a19783817387a1984098108173807387a1847184a78173914387a143713270437587a375a154a1a471a3717031)) = box27686_25_gram396_run0 := by decide +kernel

private def box27686_25_gram396_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram396_run0.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b48142818471973170314031849082308130b19871949174978398739173807387a197319031703181307194917497839173807387a143918091813091749783807387a18091813098109173807387a1))).map Grid.toRows)
private def box27686_25_gram396_run32 : Option (Grid 12) := box27686_25_gram396_run32Rows.map Grid.ofRows
private theorem box27686_25_gram396_run32_eq : (box27686_25_gram396_run0.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b48142818471973170314031849082308130b19871949174978398739173807387a197319031703181307194917497839173807387a143918091813091749783807387a18091813098109173807387a1)) = box27686_25_gram396_run32 := by decide +kernel

private def box27686_25_gram396_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram396_run32.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b4814281847197317031403184908230))).map Grid.toRows)
private def box27686_25_gram396_run64 : Option (Grid 12) := box27686_25_gram396_run64Rows.map Grid.ofRows
private theorem box27686_25_gram396_run64_eq : (box27686_25_gram396_run32.bind (run row27686Orientation.signs 32 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b4814281847197317031403184908230)) = box27686_25_gram396_run64 := by decide +kernel

private def box27686_25_gram396_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram396_run64.bind (run row27686Orientation.signs 16 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b490))).map Grid.toRows)
private def box27686_25_gram396_run96 : Option (Grid 12) := box27686_25_gram396_run96Rows.map Grid.ofRows
private theorem box27686_25_gram396_run96_eq : (box27686_25_gram396_run64.bind (run row27686Orientation.signs 16 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b490)) = box27686_25_gram396_run96 := by decide +kernel

private theorem box27686_25_gram396_run : box27686_25_gram394_right.bind (run row27686Orientation.signs 112 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b48142818471973170314031849082308130b19871949174978398739173807387a197319031703181307194917497839173807387a143918091813091749783807387a18091813098109173807387a18091b794b19491749783b08382739173817387a19783817387a1984098108173807387a1847184a78173914387a143713270437587a375a154a1a471a3717031) = box27686_25_gram396_run96 :=
  run_from_eq row27686Orientation.signs 32 80 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b48142818471973170314031849082308130b19871949174978398739173807387a197319031703181307194917497839173807387a143918091813091749783807387a18091813098109173807387a18091b794b19491749783b08382739173817387a19783817387a1984098108173807387a1847184a78173914387a143713270437587a375a154a1a471a3717031 box27686_25_gram396_run0_eq (run_from_eq row27686Orientation.signs 32 48 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b48142818471973170314031849082308130b19871949174978398739173807387a197319031703181307194917497839173807387a143918091813091749783807387a18091813098109173807387a1 box27686_25_gram396_run32_eq (run_from_eq row27686Orientation.signs 32 16 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b4814281847197317031403184908230 box27686_25_gram396_run64_eq (box27686_25_gram396_run96_eq)))

def box27686_25_gram396 : Tree 12 := .close 112 0x52b6b265b284b5738273527387a175a17391b78197814281847153718741b4908490827032702170823081309810b398b198b09842877194b0849174819397839083708398739173807387a175a18091b48142818471973170314031849082308130b19871949174978398739173807387a197319031703181307194917497839173807387a143918091813091749783807387a18091813098109173807387a18091b794b19491749783b08382739173817387a19783817387a1984098108173807387a1847184a78173914387a143713270437587a375a154a1a471a3717031
private theorem box27686_25_gram396_checked : box27686_25_gram396.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram394_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram396_run (by decide +kernel)

def box27686_25_gram394 : Tree 12 := .split 0 0x0 1 7 (-95180821442664) box27686_25_gram395 box27686_25_gram396
private theorem box27686_25_gram394_checked : box27686_25_gram394.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram393_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram394_run box27686_25_gram394_left_eq box27686_25_gram394_right_eq box27686_25_gram395_checked box27686_25_gram396_checked

private def box27686_25_gram397_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram393_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471))).map Grid.toRows)
private def box27686_25_gram397_run0 : Option (Grid 12) := box27686_25_gram397_run0Rows.map Grid.ofRows
private theorem box27686_25_gram397_run0_eq : (box27686_25_gram393_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471)) = box27686_25_gram397_run0 := by decide +kernel

private theorem box27686_25_gram397_run : box27686_25_gram393_right.bind (run row27686Orientation.signs 4 0x437575a154a1a471) = box27686_25_gram397_run0 :=
  box27686_25_gram397_run0_eq

private def box27686_25_gram397_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram397_run0 0 0 1 7 (-95180821442664) false).map Grid.toRows)
private def box27686_25_gram397_left : Option (Grid 12) := box27686_25_gram397_leftRows.map Grid.ofRows
private theorem box27686_25_gram397_left_eq : splitChild? row27686Orientation.signs box27686_25_gram397_run0 0 0 1 7 (-95180821442664) false = box27686_25_gram397_left := by decide +kernel

private def box27686_25_gram397_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram397_run0 0 0 1 7 (-95180821442664) true).map Grid.toRows)
private def box27686_25_gram397_right : Option (Grid 12) := box27686_25_gram397_rightRows.map Grid.ofRows
private theorem box27686_25_gram397_right_eq : splitChild? row27686Orientation.signs box27686_25_gram397_run0 0 0 1 7 (-95180821442664) true = box27686_25_gram397_right := by decide +kernel

private def box27686_25_gram398_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram397_left.bind (run row27686Orientation.signs 2 0xa941a471))).map Grid.toRows)
private def box27686_25_gram398_run0 : Option (Grid 12) := box27686_25_gram398_run0Rows.map Grid.ofRows
private theorem box27686_25_gram398_run0_eq : (box27686_25_gram397_left.bind (run row27686Orientation.signs 2 0xa941a471)) = box27686_25_gram398_run0 := by decide +kernel

private theorem box27686_25_gram398_run : box27686_25_gram397_left.bind (run row27686Orientation.signs 2 0xa941a471) = box27686_25_gram398_run0 :=
  box27686_25_gram398_run0_eq

private def box27686_25_gram398_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram398_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram398_left : Option (Grid 12) := box27686_25_gram398_leftRows.map Grid.ofRows
private theorem box27686_25_gram398_left_eq : splitChild? row27686Orientation.signs box27686_25_gram398_run0 0 0 3 7 (7877775931097) false = box27686_25_gram398_left := by decide +kernel

private def box27686_25_gram398_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram398_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram398_right : Option (Grid 12) := box27686_25_gram398_rightRows.map Grid.ofRows
private theorem box27686_25_gram398_right_eq : splitChild? row27686Orientation.signs box27686_25_gram398_run0 0 0 3 7 (7877775931097) true = box27686_25_gram398_right := by decide +kernel

private def box27686_25_gram399_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram398_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031))).map Grid.toRows)
private def box27686_25_gram399_run0 : Option (Grid 12) := box27686_25_gram399_run0Rows.map Grid.ofRows
private theorem box27686_25_gram399_run0_eq : (box27686_25_gram398_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031)) = box27686_25_gram399_run0 := by decide +kernel

private theorem box27686_25_gram399_run : box27686_25_gram398_left.bind (run row27686Orientation.signs 5 0x87a39143a37143717031) = box27686_25_gram399_run0 :=
  box27686_25_gram399_run0_eq

private def box27686_25_gram399_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram399_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram399_left : Option (Grid 12) := box27686_25_gram399_leftRows.map Grid.ofRows
private theorem box27686_25_gram399_left_eq : splitChild? row27686Orientation.signs box27686_25_gram399_run0 0 0 1 10 (106521794291261) false = box27686_25_gram399_left := by decide +kernel

private def box27686_25_gram399_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram399_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram399_right : Option (Grid 12) := box27686_25_gram399_rightRows.map Grid.ofRows
private theorem box27686_25_gram399_right_eq : splitChild? row27686Orientation.signs box27686_25_gram399_run0 0 0 1 10 (106521794291261) true = box27686_25_gram399_right := by decide +kernel

private def box27686_25_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram399_left.bind (run row27686Orientation.signs 13 0xa981a97197318190918098109174978387a198108173807387a1))).map Grid.toRows)
private def box27686_25_gram400_run0 : Option (Grid 12) := box27686_25_gram400_run0Rows.map Grid.ofRows
private theorem box27686_25_gram400_run0_eq : (box27686_25_gram399_left.bind (run row27686Orientation.signs 13 0xa981a97197318190918098109174978387a198108173807387a1)) = box27686_25_gram400_run0 := by decide +kernel

private theorem box27686_25_gram400_run : box27686_25_gram399_left.bind (run row27686Orientation.signs 13 0xa981a97197318190918098109174978387a198108173807387a1) = box27686_25_gram400_run0 :=
  box27686_25_gram400_run0_eq

def box27686_25_gram400 : Tree 12 := .close 13 0xa981a97197318190918098109174978387a198108173807387a1
private theorem box27686_25_gram400_checked : box27686_25_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram399_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram400_run (by decide +kernel)

private def box27686_25_gram401_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram399_right.bind (run row27686Orientation.signs 32 0x91749783917387a181909174978390839873807387a181939873917387a180919741917497839173817387a187939783817387a197418741917381738741917484939783984084938471981084a58573807387a1537187a385a175a154a1a471a341))).map Grid.toRows)
private def box27686_25_gram401_run0 : Option (Grid 12) := box27686_25_gram401_run0Rows.map Grid.ofRows
private theorem box27686_25_gram401_run0_eq : (box27686_25_gram399_right.bind (run row27686Orientation.signs 32 0x91749783917387a181909174978390839873807387a181939873917387a180919741917497839173817387a187939783817387a197418741917381738741917484939783984084938471981084a58573807387a1537187a385a175a154a1a471a341)) = box27686_25_gram401_run0 := by decide +kernel

private def box27686_25_gram401_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram401_run0.bind (run row27686Orientation.signs 17 0x91749783917387a181909174978390839873807387a181939873917387a180919741))).map Grid.toRows)
private def box27686_25_gram401_run32 : Option (Grid 12) := box27686_25_gram401_run32Rows.map Grid.ofRows
private theorem box27686_25_gram401_run32_eq : (box27686_25_gram401_run0.bind (run row27686Orientation.signs 17 0x91749783917387a181909174978390839873807387a181939873917387a180919741)) = box27686_25_gram401_run32 := by decide +kernel

private theorem box27686_25_gram401_run : box27686_25_gram399_right.bind (run row27686Orientation.signs 49 0x91749783917387a181909174978390839873807387a181939873917387a180919741917497839173817387a187939783817387a197418741917381738741917484939783984084938471981084a58573807387a1537187a385a175a154a1a471a341) = box27686_25_gram401_run32 :=
  run_from_eq row27686Orientation.signs 32 17 0x91749783917387a181909174978390839873807387a181939873917387a180919741917497839173817387a187939783817387a197418741917381738741917484939783984084938471981084a58573807387a1537187a385a175a154a1a471a341 box27686_25_gram401_run0_eq (box27686_25_gram401_run32_eq)

def box27686_25_gram401 : Tree 12 := .close 49 0x91749783917387a181909174978390839873807387a181939873917387a180919741917497839173817387a187939783817387a197418741917381738741917484939783984084938471981084a58573807387a1537187a385a175a154a1a471a341
private theorem box27686_25_gram401_checked : box27686_25_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram399_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram401_run (by decide +kernel)

def box27686_25_gram399 : Tree 12 := .split 5 0x87a39143a37143717031 1 10 (106521794291261) box27686_25_gram400 box27686_25_gram401
private theorem box27686_25_gram399_checked : box27686_25_gram399.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram398_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram399_run box27686_25_gram399_left_eq box27686_25_gram399_right_eq box27686_25_gram400_checked box27686_25_gram401_checked

private def box27686_25_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram398_right.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031))).map Grid.toRows)
private def box27686_25_gram402_run0 : Option (Grid 12) := box27686_25_gram402_run0Rows.map Grid.ofRows
private theorem box27686_25_gram402_run0_eq : (box27686_25_gram398_right.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031)) = box27686_25_gram402_run0 := by decide +kernel

private theorem box27686_25_gram402_run : box27686_25_gram398_right.bind (run row27686Orientation.signs 7 0x87a3a34140319143a37143717031) = box27686_25_gram402_run0 :=
  box27686_25_gram402_run0_eq

private def box27686_25_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram402_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram402_left : Option (Grid 12) := box27686_25_gram402_leftRows.map Grid.ofRows
private theorem box27686_25_gram402_left_eq : splitChild? row27686Orientation.signs box27686_25_gram402_run0 0 0 1 10 (106521794291261) false = box27686_25_gram402_left := by decide +kernel

private def box27686_25_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram402_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram402_right : Option (Grid 12) := box27686_25_gram402_rightRows.map Grid.ofRows
private theorem box27686_25_gram402_right_eq : splitChild? row27686Orientation.signs box27686_25_gram402_run0 0 0 1 10 (106521794291261) true = box27686_25_gram402_right := by decide +kernel

private def box27686_25_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram402_left.bind (run row27686Orientation.signs 16 0x9731917497839873974198a09180a9409810a983a073807387a1a471a371a341))).map Grid.toRows)
private def box27686_25_gram403_run0 : Option (Grid 12) := box27686_25_gram403_run0Rows.map Grid.ofRows
private theorem box27686_25_gram403_run0_eq : (box27686_25_gram402_left.bind (run row27686Orientation.signs 16 0x9731917497839873974198a09180a9409810a983a073807387a1a471a371a341)) = box27686_25_gram403_run0 := by decide +kernel

private theorem box27686_25_gram403_run : box27686_25_gram402_left.bind (run row27686Orientation.signs 16 0x9731917497839873974198a09180a9409810a983a073807387a1a471a371a341) = box27686_25_gram403_run0 :=
  box27686_25_gram403_run0_eq

def box27686_25_gram403 : Tree 12 := .close 16 0x9731917497839873974198a09180a9409810a983a073807387a1a471a371a341
private theorem box27686_25_gram403_checked : box27686_25_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram403_run (by decide +kernel)

private def box27686_25_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram402_right.bind (run row27686Orientation.signs 26 0x981091749783807387a18091819398739173973191749783984098108493847184a58573807387a187a385a175a154a1a471a341))).map Grid.toRows)
private def box27686_25_gram404_run0 : Option (Grid 12) := box27686_25_gram404_run0Rows.map Grid.ofRows
private theorem box27686_25_gram404_run0_eq : (box27686_25_gram402_right.bind (run row27686Orientation.signs 26 0x981091749783807387a18091819398739173973191749783984098108493847184a58573807387a187a385a175a154a1a471a341)) = box27686_25_gram404_run0 := by decide +kernel

private theorem box27686_25_gram404_run : box27686_25_gram402_right.bind (run row27686Orientation.signs 26 0x981091749783807387a18091819398739173973191749783984098108493847184a58573807387a187a385a175a154a1a471a341) = box27686_25_gram404_run0 :=
  box27686_25_gram404_run0_eq

def box27686_25_gram404 : Tree 12 := .close 26 0x981091749783807387a18091819398739173973191749783984098108493847184a58573807387a187a385a175a154a1a471a341
private theorem box27686_25_gram404_checked : box27686_25_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram402_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram404_run (by decide +kernel)

def box27686_25_gram402 : Tree 12 := .split 7 0x87a3a34140319143a37143717031 1 10 (106521794291261) box27686_25_gram403 box27686_25_gram404
private theorem box27686_25_gram402_checked : box27686_25_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram398_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram402_run box27686_25_gram402_left_eq box27686_25_gram402_right_eq box27686_25_gram403_checked box27686_25_gram404_checked

def box27686_25_gram398 : Tree 12 := .split 2 0xa941a471 3 7 (7877775931097) box27686_25_gram399 box27686_25_gram402
private theorem box27686_25_gram398_checked : box27686_25_gram398.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram397_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram398_run box27686_25_gram398_left_eq box27686_25_gram398_right_eq box27686_25_gram399_checked box27686_25_gram402_checked

private def box27686_25_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram397_right.bind (run row27686Orientation.signs 9 0x9541a3419143547153714371437575a1a471))).map Grid.toRows)
private def box27686_25_gram405_run0 : Option (Grid 12) := box27686_25_gram405_run0Rows.map Grid.ofRows
private theorem box27686_25_gram405_run0_eq : (box27686_25_gram397_right.bind (run row27686Orientation.signs 9 0x9541a3419143547153714371437575a1a471)) = box27686_25_gram405_run0 := by decide +kernel

private theorem box27686_25_gram405_run : box27686_25_gram397_right.bind (run row27686Orientation.signs 9 0x9541a3419143547153714371437575a1a471) = box27686_25_gram405_run0 :=
  box27686_25_gram405_run0_eq

private def box27686_25_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram405_run0 0 0 3 7 (7877775931097) false).map Grid.toRows)
private def box27686_25_gram405_left : Option (Grid 12) := box27686_25_gram405_leftRows.map Grid.ofRows
private theorem box27686_25_gram405_left_eq : splitChild? row27686Orientation.signs box27686_25_gram405_run0 0 0 3 7 (7877775931097) false = box27686_25_gram405_left := by decide +kernel

private def box27686_25_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram405_run0 0 0 3 7 (7877775931097) true).map Grid.toRows)
private def box27686_25_gram405_right : Option (Grid 12) := box27686_25_gram405_rightRows.map Grid.ofRows
private theorem box27686_25_gram405_right_eq : splitChild? row27686Orientation.signs box27686_25_gram405_run0 0 0 3 7 (7877775931097) true = box27686_25_gram405_right := by decide +kernel

private def box27686_25_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram405_left.bind (run row27686Orientation.signs 4 0x327087a343717031))).map Grid.toRows)
private def box27686_25_gram406_run0 : Option (Grid 12) := box27686_25_gram406_run0Rows.map Grid.ofRows
private theorem box27686_25_gram406_run0_eq : (box27686_25_gram405_left.bind (run row27686Orientation.signs 4 0x327087a343717031)) = box27686_25_gram406_run0 := by decide +kernel

private theorem box27686_25_gram406_run : box27686_25_gram405_left.bind (run row27686Orientation.signs 4 0x327087a343717031) = box27686_25_gram406_run0 :=
  box27686_25_gram406_run0_eq

private def box27686_25_gram406_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram406_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram406_left : Option (Grid 12) := box27686_25_gram406_leftRows.map Grid.ofRows
private theorem box27686_25_gram406_left_eq : splitChild? row27686Orientation.signs box27686_25_gram406_run0 0 0 1 10 (106521794291261) false = box27686_25_gram406_left := by decide +kernel

private def box27686_25_gram406_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram406_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram406_right : Option (Grid 12) := box27686_25_gram406_rightRows.map Grid.ofRows
private theorem box27686_25_gram406_right_eq : splitChild? row27686Orientation.signs box27686_25_gram406_run0 0 0 1 10 (106521794291261) true = box27686_25_gram406_right := by decide +kernel

private def box27686_25_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram406_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b75375a1b78153713270b398b19871948793b19397839873917387a197317031b7947194917497839173817387a19783817387a19731984098108173807387a184718473817387a1))).map Grid.toRows)
private def box27686_25_gram407_run0 : Option (Grid 12) := box27686_25_gram407_run0Rows.map Grid.ofRows
private theorem box27686_25_gram407_run0_eq : (box27686_25_gram406_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b75375a1b78153713270b398b19871948793b19397839873917387a197317031b7947194917497839173817387a19783817387a19731984098108173807387a184718473817387a1)) = box27686_25_gram407_run0 := by decide +kernel

private def box27686_25_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram407_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b2735273b75375a1b7815371))).map Grid.toRows)
private def box27686_25_gram407_run32 : Option (Grid 12) := box27686_25_gram407_run32Rows.map Grid.ofRows
private theorem box27686_25_gram407_run32_eq : (box27686_25_gram407_run0.bind (run row27686Orientation.signs 9 0x52b6b265b573b2735273b75375a1b7815371)) = box27686_25_gram407_run32 := by decide +kernel

private theorem box27686_25_gram407_run : box27686_25_gram406_left.bind (run row27686Orientation.signs 41 0x52b6b265b573b2735273b75375a1b78153713270b398b19871948793b19397839873917387a197317031b7947194917497839173817387a19783817387a19731984098108173807387a184718473817387a1) = box27686_25_gram407_run32 :=
  run_from_eq row27686Orientation.signs 32 9 0x52b6b265b573b2735273b75375a1b78153713270b398b19871948793b19397839873917387a197317031b7947194917497839173817387a19783817387a19731984098108173807387a184718473817387a1 box27686_25_gram407_run0_eq (box27686_25_gram407_run32_eq)

def box27686_25_gram407 : Tree 12 := .close 41 0x52b6b265b573b2735273b75375a1b78153713270b398b19871948793b19397839873917387a197317031b7947194917497839173817387a19783817387a19731984098108173807387a184718473817387a1
private theorem box27686_25_gram407_checked : box27686_25_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram406_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram407_run (by decide +kernel)

private def box27686_25_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram406_right.bind (run row27686Orientation.signs 3 0xa34185a1a471))).map Grid.toRows)
private def box27686_25_gram408_run0 : Option (Grid 12) := box27686_25_gram408_run0Rows.map Grid.ofRows
private theorem box27686_25_gram408_run0_eq : (box27686_25_gram406_right.bind (run row27686Orientation.signs 3 0xa34185a1a471)) = box27686_25_gram408_run0 := by decide +kernel

private theorem box27686_25_gram408_run : box27686_25_gram406_right.bind (run row27686Orientation.signs 3 0xa34185a1a471) = box27686_25_gram408_run0 :=
  box27686_25_gram408_run0_eq

private def box27686_25_gram408_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram408_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram408_left : Option (Grid 12) := box27686_25_gram408_leftRows.map Grid.ofRows
private theorem box27686_25_gram408_left_eq : splitChild? row27686Orientation.signs box27686_25_gram408_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram408_left := by decide +kernel

private def box27686_25_gram408_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram408_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram408_right : Option (Grid 12) := box27686_25_gram408_rightRows.map Grid.ofRows
private theorem box27686_25_gram408_right_eq : splitChild? row27686Orientation.signs box27686_25_gram408_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram408_right := by decide +kernel

private def box27686_25_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram408_left.bind (run row27686Orientation.signs 32 0xb763b753765363527632b781874163b996b8b398b198b1839873817387a187419731862196706320b398b794917490a39783987382738173607261526052a091874197315031a9409140a094917487a38493a9839783527381732173a0737653637284715371a341403132709810847587a380a38493a0738073914375a154a1a471a37143717031))).map Grid.toRows)
private def box27686_25_gram409_run0 : Option (Grid 12) := box27686_25_gram409_run0Rows.map Grid.ofRows
private theorem box27686_25_gram409_run0_eq : (box27686_25_gram408_left.bind (run row27686Orientation.signs 32 0xb763b753765363527632b781874163b996b8b398b198b1839873817387a187419731862196706320b398b794917490a39783987382738173607261526052a091874197315031a9409140a094917487a38493a9839783527381732173a0737653637284715371a341403132709810847587a380a38493a0738073914375a154a1a471a37143717031)) = box27686_25_gram409_run0 := by decide +kernel

private def box27686_25_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram409_run0.bind (run row27686Orientation.signs 32 0xb763b753765363527632b781874163b996b8b398b198b1839873817387a187419731862196706320b398b794917490a39783987382738173607261526052a091874197315031a940))).map Grid.toRows)
private def box27686_25_gram409_run32 : Option (Grid 12) := box27686_25_gram409_run32Rows.map Grid.ofRows
private theorem box27686_25_gram409_run32_eq : (box27686_25_gram409_run0.bind (run row27686Orientation.signs 32 0xb763b753765363527632b781874163b996b8b398b198b1839873817387a187419731862196706320b398b794917490a39783987382738173607261526052a091874197315031a940)) = box27686_25_gram409_run32 := by decide +kernel

private def box27686_25_gram409_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram409_run32.bind (run row27686Orientation.signs 4 0xb763b75376536352))).map Grid.toRows)
private def box27686_25_gram409_run64 : Option (Grid 12) := box27686_25_gram409_run64Rows.map Grid.ofRows
private theorem box27686_25_gram409_run64_eq : (box27686_25_gram409_run32.bind (run row27686Orientation.signs 4 0xb763b75376536352)) = box27686_25_gram409_run64 := by decide +kernel

private theorem box27686_25_gram409_run : box27686_25_gram408_left.bind (run row27686Orientation.signs 68 0xb763b753765363527632b781874163b996b8b398b198b1839873817387a187419731862196706320b398b794917490a39783987382738173607261526052a091874197315031a9409140a094917487a38493a9839783527381732173a0737653637284715371a341403132709810847587a380a38493a0738073914375a154a1a471a37143717031) = box27686_25_gram409_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0xb763b753765363527632b781874163b996b8b398b198b1839873817387a187419731862196706320b398b794917490a39783987382738173607261526052a091874197315031a9409140a094917487a38493a9839783527381732173a0737653637284715371a341403132709810847587a380a38493a0738073914375a154a1a471a37143717031 box27686_25_gram409_run0_eq (run_from_eq row27686Orientation.signs 32 4 0xb763b753765363527632b781874163b996b8b398b198b1839873817387a187419731862196706320b398b794917490a39783987382738173607261526052a091874197315031a940 box27686_25_gram409_run32_eq (box27686_25_gram409_run64_eq))

def box27686_25_gram409 : Tree 12 := .close 68 0xb763b753765363527632b781874163b996b8b398b198b1839873817387a187419731862196706320b398b794917490a39783987382738173607261526052a091874197315031a9409140a094917487a38493a9839783527381732173a0737653637284715371a341403132709810847587a380a38493a0738073914375a154a1a471a37143717031
private theorem box27686_25_gram409_checked : box27686_25_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram408_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram409_run (by decide +kernel)

private def box27686_25_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram408_right.bind (run row27686Orientation.signs 32 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a598a397838273527381732173a653635287a196a187418621a9409840321061a5917490a38493a98397838273527381732173a6537653635287a1857184715031a9406320981032108493a9835273817321738073605287a1547153715031403132709810a67587a380a352738173a073914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_25_gram410_run0 : Option (Grid 12) := box27686_25_gram410_run0Rows.map Grid.ofRows
private theorem box27686_25_gram410_run0_eq : (box27686_25_gram408_right.bind (run row27686Orientation.signs 32 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a598a397838273527381732173a653635287a196a187418621a9409840321061a5917490a38493a98397838273527381732173a6537653635287a1857184715031a9406320981032108493a9835273817321738073605287a1547153715031403132709810a67587a380a352738173a073914387a175a1a471a371537143717031)) = box27686_25_gram410_run0 := by decide +kernel

private def box27686_25_gram410_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram410_run0.bind (run row27686Orientation.signs 32 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a598a397838273527381732173a653635287a196a187418621a9409840321061a5917490a38493a98397838273527381732173a6537653635287a1857184715031))).map Grid.toRows)
private def box27686_25_gram410_run32 : Option (Grid 12) := box27686_25_gram410_run32Rows.map Grid.ofRows
private theorem box27686_25_gram410_run32_eq : (box27686_25_gram410_run0.bind (run row27686Orientation.signs 32 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a598a397838273527381732173a653635287a196a187418621a9409840321061a5917490a38493a98397838273527381732173a6537653635287a1857184715031)) = box27686_25_gram410_run32 := by decide +kernel

private def box27686_25_gram410_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram410_run32.bind (run row27686Orientation.signs 26 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a5))).map Grid.toRows)
private def box27686_25_gram410_run64 : Option (Grid 12) := box27686_25_gram410_run64Rows.map Grid.ofRows
private theorem box27686_25_gram410_run64_eq : (box27686_25_gram410_run32.bind (run row27686Orientation.signs 26 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a5)) = box27686_25_gram410_run64 := by decide +kernel

private theorem box27686_25_gram410_run : box27686_25_gram408_right.bind (run row27686Orientation.signs 90 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a598a397838273527381732173a653635287a196a187418621a9409840321061a5917490a38493a98397838273527381732173a6537653635287a1857184715031a9406320981032108493a9835273817321738073605287a1547153715031403132709810a67587a380a352738173a073914387a175a1a471a371537143717031) = box27686_25_gram410_run64 :=
  run_from_eq row27686Orientation.signs 32 58 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a598a397838273527381732173a653635287a196a187418621a9409840321061a5917490a38493a98397838273527381732173a6537653635287a1857184715031a9406320981032108493a9835273817321738073605287a1547153715031403132709810a67587a380a352738173a073914387a175a1a471a371537143717031 box27686_25_gram410_run0_eq (run_from_eq row27686Orientation.signs 32 26 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a598a397838273527381732173a653635287a196a187418621a9409840321061a5917490a38493a98397838273527381732173a6537653635287a1857184715031 box27686_25_gram410_run32_eq (box27686_25_gram410_run64_eq))

def box27686_25_gram410 : Tree 12 := .close 90 0x961061a960a996b861a5a695a6859574917490a3a6939783957385736352605287a1967197318621321086b963b996b8b39861a598a397838273527381732173a653635287a196a187418621a9409840321061a5917490a38493a98397838273527381732173a6537653635287a1857184715031a9406320981032108493a9835273817321738073605287a1547153715031403132709810a67587a380a352738173a073914387a175a1a471a371537143717031
private theorem box27686_25_gram410_checked : box27686_25_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram408_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram410_run (by decide +kernel)

def box27686_25_gram408 : Tree 12 := .split 3 0xa34185a1a471 1 7 (-83839848594067) box27686_25_gram409 box27686_25_gram410
private theorem box27686_25_gram408_checked : box27686_25_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram406_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram408_run box27686_25_gram408_left_eq box27686_25_gram408_right_eq box27686_25_gram409_checked box27686_25_gram410_checked

def box27686_25_gram406 : Tree 12 := .split 4 0x327087a343717031 1 10 (106521794291261) box27686_25_gram407 box27686_25_gram408
private theorem box27686_25_gram406_checked : box27686_25_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram405_left = true :=
  Tree.checkToFrom_split_eq box27686_25_gram406_run box27686_25_gram406_left_eq box27686_25_gram406_right_eq box27686_25_gram407_checked box27686_25_gram408_checked

private def box27686_25_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram405_right.bind (run row27686Orientation.signs 7 0x857387a1403187a3a37143717031))).map Grid.toRows)
private def box27686_25_gram411_run0 : Option (Grid 12) := box27686_25_gram411_run0Rows.map Grid.ofRows
private theorem box27686_25_gram411_run0_eq : (box27686_25_gram405_right.bind (run row27686Orientation.signs 7 0x857387a1403187a3a37143717031)) = box27686_25_gram411_run0 := by decide +kernel

private theorem box27686_25_gram411_run : box27686_25_gram405_right.bind (run row27686Orientation.signs 7 0x857387a1403187a3a37143717031) = box27686_25_gram411_run0 :=
  box27686_25_gram411_run0_eq

private def box27686_25_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram411_run0 0 0 1 10 (106521794291261) false).map Grid.toRows)
private def box27686_25_gram411_left : Option (Grid 12) := box27686_25_gram411_leftRows.map Grid.ofRows
private theorem box27686_25_gram411_left_eq : splitChild? row27686Orientation.signs box27686_25_gram411_run0 0 0 1 10 (106521794291261) false = box27686_25_gram411_left := by decide +kernel

private def box27686_25_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram411_run0 0 0 1 10 (106521794291261) true).map Grid.toRows)
private def box27686_25_gram411_right : Option (Grid 12) := box27686_25_gram411_rightRows.map Grid.ofRows
private theorem box27686_25_gram411_right_eq : splitChild? row27686Orientation.signs box27686_25_gram411_run0 0 0 1 10 (106521794291261) true = box27686_25_gram411_right := by decide +kernel

private def box27686_25_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram411_left.bind (run row27686Orientation.signs 32 0xa9719731a980a098719491749783908398739173a073807387a1a0918091a981a971a3419731703171949174819397839873917387a1973191749783817387a198408173807387a1847184a58573817387a185a175a154a1a471))).map Grid.toRows)
private def box27686_25_gram412_run0 : Option (Grid 12) := box27686_25_gram412_run0Rows.map Grid.ofRows
private theorem box27686_25_gram412_run0_eq : (box27686_25_gram411_left.bind (run row27686Orientation.signs 32 0xa9719731a980a098719491749783908398739173a073807387a1a0918091a981a971a3419731703171949174819397839873917387a1973191749783817387a198408173807387a1847184a58573817387a185a175a154a1a471)) = box27686_25_gram412_run0 := by decide +kernel

private def box27686_25_gram412_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram412_run0.bind (run row27686Orientation.signs 13 0xa9719731a980a098719491749783908398739173a073807387a1))).map Grid.toRows)
private def box27686_25_gram412_run32 : Option (Grid 12) := box27686_25_gram412_run32Rows.map Grid.ofRows
private theorem box27686_25_gram412_run32_eq : (box27686_25_gram412_run0.bind (run row27686Orientation.signs 13 0xa9719731a980a098719491749783908398739173a073807387a1)) = box27686_25_gram412_run32 := by decide +kernel

private theorem box27686_25_gram412_run : box27686_25_gram411_left.bind (run row27686Orientation.signs 45 0xa9719731a980a098719491749783908398739173a073807387a1a0918091a981a971a3419731703171949174819397839873917387a1973191749783817387a198408173807387a1847184a58573817387a185a175a154a1a471) = box27686_25_gram412_run32 :=
  run_from_eq row27686Orientation.signs 32 13 0xa9719731a980a098719491749783908398739173a073807387a1a0918091a981a971a3419731703171949174819397839873917387a1973191749783817387a198408173807387a1847184a58573817387a185a175a154a1a471 box27686_25_gram412_run0_eq (box27686_25_gram412_run32_eq)

def box27686_25_gram412 : Tree 12 := .close 45 0xa9719731a980a098719491749783908398739173a073807387a1a0918091a981a971a3419731703171949174819397839873917387a1973191749783817387a198408173807387a1847184a58573817387a185a175a154a1a471
private theorem box27686_25_gram412_checked : box27686_25_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram411_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram412_run (by decide +kernel)

private def box27686_25_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram411_right.bind (run row27686Orientation.signs 13 0x8493984084938473807387a3a3419853954385a175a154a1a471))).map Grid.toRows)
private def box27686_25_gram413_run0 : Option (Grid 12) := box27686_25_gram413_run0Rows.map Grid.ofRows
private theorem box27686_25_gram413_run0_eq : (box27686_25_gram411_right.bind (run row27686Orientation.signs 13 0x8493984084938473807387a3a3419853954385a175a154a1a471)) = box27686_25_gram413_run0 := by decide +kernel

private theorem box27686_25_gram413_run : box27686_25_gram411_right.bind (run row27686Orientation.signs 13 0x8493984084938473807387a3a3419853954385a175a154a1a471) = box27686_25_gram413_run0 :=
  box27686_25_gram413_run0_eq

private def box27686_25_gram413_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram413_run0 0 0 1 7 (-83839848594067) false).map Grid.toRows)
private def box27686_25_gram413_left : Option (Grid 12) := box27686_25_gram413_leftRows.map Grid.ofRows
private theorem box27686_25_gram413_left_eq : splitChild? row27686Orientation.signs box27686_25_gram413_run0 0 0 1 7 (-83839848594067) false = box27686_25_gram413_left := by decide +kernel

private def box27686_25_gram413_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_25_gram413_run0 0 0 1 7 (-83839848594067) true).map Grid.toRows)
private def box27686_25_gram413_right : Option (Grid 12) := box27686_25_gram413_rightRows.map Grid.ofRows
private theorem box27686_25_gram413_right_eq : splitChild? row27686Orientation.signs box27686_25_gram413_run0 0 0 1 7 (-83839848594067) true = box27686_25_gram413_right := by decide +kernel

private def box27686_25_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram413_left.bind (run row27686Orientation.signs 32 0x80a4a084807387a184a18091a4908190a94090a4a09491748493a9839783a073807398438471a3414031984084a587a3849385738073a4715471a3715371437170319840))).map Grid.toRows)
private def box27686_25_gram414_run0 : Option (Grid 12) := box27686_25_gram414_run0Rows.map Grid.ofRows
private theorem box27686_25_gram414_run0_eq : (box27686_25_gram413_left.bind (run row27686Orientation.signs 32 0x80a4a084807387a184a18091a4908190a94090a4a09491748493a9839783a073807398438471a3414031984084a587a3849385738073a4715471a3715371437170319840)) = box27686_25_gram414_run0 := by decide +kernel

private def box27686_25_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram414_run0.bind (run row27686Orientation.signs 2 0x80a4a084))).map Grid.toRows)
private def box27686_25_gram414_run32 : Option (Grid 12) := box27686_25_gram414_run32Rows.map Grid.ofRows
private theorem box27686_25_gram414_run32_eq : (box27686_25_gram414_run0.bind (run row27686Orientation.signs 2 0x80a4a084)) = box27686_25_gram414_run32 := by decide +kernel

private theorem box27686_25_gram414_run : box27686_25_gram413_left.bind (run row27686Orientation.signs 34 0x80a4a084807387a184a18091a4908190a94090a4a09491748493a9839783a073807398438471a3414031984084a587a3849385738073a4715471a3715371437170319840) = box27686_25_gram414_run32 :=
  run_from_eq row27686Orientation.signs 32 2 0x80a4a084807387a184a18091a4908190a94090a4a09491748493a9839783a073807398438471a3414031984084a587a3849385738073a4715471a3715371437170319840 box27686_25_gram414_run0_eq (box27686_25_gram414_run32_eq)

def box27686_25_gram414 : Tree 12 := .close 34 0x80a4a084807387a184a18091a4908190a94090a4a09491748493a9839783a073807398438471a3414031984084a587a3849385738073a4715471a3715371437170319840
private theorem box27686_25_gram414_checked : box27686_25_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram413_left = true :=
  Tree.checkToFrom_close_eq box27686_25_gram414_run (by decide +kernel)

private def box27686_25_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram413_right.bind (run row27686Orientation.signs 32 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a18091ba8196718571874197318621b19861a5917498a39783b183827391738173a6537653635287a184a18741a9406320b39898a390a38493a9838173605284718741a940984087a38493a9839783527381732173a07384715371a341503140313270984084a587a384938573807387a175a154a1a471a3715371437170319840))).map Grid.toRows)
private def box27686_25_gram415_run0 : Option (Grid 12) := box27686_25_gram415_run0Rows.map Grid.ofRows
private theorem box27686_25_gram415_run0_eq : (box27686_25_gram413_right.bind (run row27686Orientation.signs 32 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a18091ba8196718571874197318621b19861a5917498a39783b183827391738173a6537653635287a184a18741a9406320b39898a390a38493a9838173605284718741a940984087a38493a9839783527381732173a07384715371a341503140313270984084a587a384938573807387a175a154a1a471a3715371437170319840)) = box27686_25_gram415_run0 := by decide +kernel

private def box27686_25_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram415_run0.bind (run row27686Orientation.signs 32 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a18091ba8196718571874197318621b19861a5917498a39783b183827391738173a6537653635287a184a18741a9406320b39898a390a38493a983817360528471))).map Grid.toRows)
private def box27686_25_gram415_run32 : Option (Grid 12) := box27686_25_gram415_run32Rows.map Grid.ofRows
private theorem box27686_25_gram415_run32_eq : (box27686_25_gram415_run0.bind (run row27686Orientation.signs 32 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a18091ba8196718571874197318621b19861a5917498a39783b183827391738173a6537653635287a184a18741a9406320b39898a390a38493a983817360528471)) = box27686_25_gram415_run32 := by decide +kernel

private def box27686_25_gram415_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_25_gram415_run32.bind (run row27686Orientation.signs 18 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a1))).map Grid.toRows)
private def box27686_25_gram415_run64 : Option (Grid 12) := box27686_25_gram415_run64Rows.map Grid.ofRows
private theorem box27686_25_gram415_run64_eq : (box27686_25_gram415_run32.bind (run row27686Orientation.signs 18 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a1)) = box27686_25_gram415_run64 := by decide +kernel

private theorem box27686_25_gram415_run : box27686_25_gram413_right.bind (run row27686Orientation.signs 82 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a18091ba8196718571874197318621b19861a5917498a39783b183827391738173a6537653635287a184a18741a9406320b39898a390a38493a9838173605284718741a940984087a38493a9839783527381732173a07384715371a341503140313270984084a587a384938573807387a175a154a1a471a3715371437170319840) = box27686_25_gram415_run64 :=
  run_from_eq row27686Orientation.signs 32 50 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a18091ba8196718571874197318621b19861a5917498a39783b183827391738173a6537653635287a184a18741a9406320b39898a390a38493a9838173605284718741a940984087a38493a9839783527381732173a07384715371a341503140313270984084a587a384938573807387a175a154a1a471a3715371437170319840 box27686_25_gram415_run0_eq (run_from_eq row27686Orientation.signs 32 18 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a18091ba8196718571874197318621b19861a5917498a39783b183827391738173a6537653635287a184a18741a9406320b39898a390a38493a983817360528471 box27686_25_gram415_run32_eq (box27686_25_gram415_run64_eq))

def box27686_25_gram415 : Tree 12 := .close 82 0x869196818621981086b961a9a6b896b8a6859174978398738573827391738173807387a18091ba8196718571874197318621b19861a5917498a39783b183827391738173a6537653635287a184a18741a9406320b39898a390a38493a9838173605284718741a940984087a38493a9839783527381732173a07384715371a341503140313270984084a587a384938573807387a175a154a1a471a3715371437170319840
private theorem box27686_25_gram415_checked : box27686_25_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram413_right = true :=
  Tree.checkToFrom_close_eq box27686_25_gram415_run (by decide +kernel)

def box27686_25_gram413 : Tree 12 := .split 13 0x8493984084938473807387a3a3419853954385a175a154a1a471 1 7 (-83839848594067) box27686_25_gram414 box27686_25_gram415
private theorem box27686_25_gram413_checked : box27686_25_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram411_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram413_run box27686_25_gram413_left_eq box27686_25_gram413_right_eq box27686_25_gram414_checked box27686_25_gram415_checked

def box27686_25_gram411 : Tree 12 := .split 7 0x857387a1403187a3a37143717031 1 10 (106521794291261) box27686_25_gram412 box27686_25_gram413
private theorem box27686_25_gram411_checked : box27686_25_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram405_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram411_run box27686_25_gram411_left_eq box27686_25_gram411_right_eq box27686_25_gram412_checked box27686_25_gram413_checked

def box27686_25_gram405 : Tree 12 := .split 9 0x9541a3419143547153714371437575a1a471 3 7 (7877775931097) box27686_25_gram406 box27686_25_gram411
private theorem box27686_25_gram405_checked : box27686_25_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram397_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram405_run box27686_25_gram405_left_eq box27686_25_gram405_right_eq box27686_25_gram406_checked box27686_25_gram411_checked

def box27686_25_gram397 : Tree 12 := .split 4 0x437575a154a1a471 1 7 (-95180821442664) box27686_25_gram398 box27686_25_gram405
private theorem box27686_25_gram397_checked : box27686_25_gram397.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram393_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram397_run box27686_25_gram397_left_eq box27686_25_gram397_right_eq box27686_25_gram398_checked box27686_25_gram405_checked

def box27686_25_gram393 : Tree 12 := .split 0 0x0 1 10 (95180821442663) box27686_25_gram394 box27686_25_gram397
theorem box27686_25_gram393_checked : box27686_25_gram393.checkToFrom row27686Orientation.signs (fun _ => false) box27686_25_gram363_right = true :=
  Tree.checkToFrom_split_eq box27686_25_gram393_run box27686_25_gram393_left_eq box27686_25_gram393_right_eq box27686_25_gram394_checked box27686_25_gram397_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
