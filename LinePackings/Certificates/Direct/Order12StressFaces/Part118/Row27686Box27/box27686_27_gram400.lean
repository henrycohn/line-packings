module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box27.Bounds

/-! # Gram checks for row 27686 on coherence interval 27

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_27_gram400_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram396_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471))).map Grid.toRows)
private def box27686_27_gram400_run0 : Option (Grid 12) := box27686_27_gram400_run0Rows.map Grid.ofRows
private theorem box27686_27_gram400_run0_eq : (box27686_27_gram396_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471)) = box27686_27_gram400_run0 := by decide +kernel

private theorem box27686_27_gram400_run : box27686_27_gram396_right.bind (run row27686Orientation.signs 5 0x9541437575a154a1a471) = box27686_27_gram400_run0 :=
  box27686_27_gram400_run0_eq

private def box27686_27_gram400_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram400_run0 0 0 3 7 (-14799633971490) false).map Grid.toRows)
private def box27686_27_gram400_left : Option (Grid 12) := box27686_27_gram400_leftRows.map Grid.ofRows
private theorem box27686_27_gram400_left_eq : splitChild? row27686Orientation.signs box27686_27_gram400_run0 0 0 3 7 (-14799633971490) false = box27686_27_gram400_left := by decide +kernel

private def box27686_27_gram400_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram400_run0 0 0 3 7 (-14799633971490) true).map Grid.toRows)
private def box27686_27_gram400_right : Option (Grid 12) := box27686_27_gram400_rightRows.map Grid.ofRows
private theorem box27686_27_gram400_right_eq : splitChild? row27686Orientation.signs box27686_27_gram400_run0 0 0 3 7 (-14799633971490) true = box27686_27_gram400_right := by decide +kernel

private theorem box27686_27_gram401_run : box27686_27_gram400_left.bind (run row27686Orientation.signs 0 0x0) = box27686_27_gram400_left :=
  run_from_zero row27686Orientation.signs 0 box27686_27_gram400_left

private def box27686_27_gram401_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram400_left 0 0 1 7 (-84708178831133) false).map Grid.toRows)
private def box27686_27_gram401_left : Option (Grid 12) := box27686_27_gram401_leftRows.map Grid.ofRows
private theorem box27686_27_gram401_left_eq : splitChild? row27686Orientation.signs box27686_27_gram400_left 0 0 1 7 (-84708178831133) false = box27686_27_gram401_left := by decide +kernel

private def box27686_27_gram401_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram400_left 0 0 1 7 (-84708178831133) true).map Grid.toRows)
private def box27686_27_gram401_right : Option (Grid 12) := box27686_27_gram401_rightRows.map Grid.ofRows
private theorem box27686_27_gram401_right_eq : splitChild? row27686Orientation.signs box27686_27_gram400_left 0 0 1 7 (-84708178831133) true = box27686_27_gram401_right := by decide +kernel

private def box27686_27_gram402_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram401_left.bind (run row27686Orientation.signs 25 0x97418741a94091408493a9839840817380738471a0414031327087a38493a073985395439143a4715471a371537143717031))).map Grid.toRows)
private def box27686_27_gram402_run0 : Option (Grid 12) := box27686_27_gram402_run0Rows.map Grid.ofRows
private theorem box27686_27_gram402_run0_eq : (box27686_27_gram401_left.bind (run row27686Orientation.signs 25 0x97418741a94091408493a9839840817380738471a0414031327087a38493a073985395439143a4715471a371537143717031)) = box27686_27_gram402_run0 := by decide +kernel

private theorem box27686_27_gram402_run : box27686_27_gram401_left.bind (run row27686Orientation.signs 25 0x97418741a94091408493a9839840817380738471a0414031327087a38493a073985395439143a4715471a371537143717031) = box27686_27_gram402_run0 :=
  box27686_27_gram402_run0_eq

private def box27686_27_gram402_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram402_run0 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram402_left : Option (Grid 12) := box27686_27_gram402_leftRows.map Grid.ofRows
private theorem box27686_27_gram402_left_eq : splitChild? row27686Orientation.signs box27686_27_gram402_run0 0 0 1 10 (107299416468302) false = box27686_27_gram402_left := by decide +kernel

private def box27686_27_gram402_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram402_run0 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram402_right : Option (Grid 12) := box27686_27_gram402_rightRows.map Grid.ofRows
private theorem box27686_27_gram402_right_eq : splitChild? row27686Orientation.signs box27686_27_gram402_run0 0 0 1 10 (107299416468302) true = box27686_27_gram402_right := by decide +kernel

private def box27686_27_gram403_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram402_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b781b5718741b398b198b794b1849174b193b78397839873817387a18471537187419740b39898a387a390a3a9839873817387a175a184a1a471a371a041))).map Grid.toRows)
private def box27686_27_gram403_run0 : Option (Grid 12) := box27686_27_gram403_run0Rows.map Grid.ofRows
private theorem box27686_27_gram403_run0_eq : (box27686_27_gram402_left.bind (run row27686Orientation.signs 32 0x52b6b265b573b2735273b753b781b5718741b398b198b794b1849174b193b78397839873817387a18471537187419740b39898a387a390a3a9839873817387a175a184a1a471a371a041)) = box27686_27_gram403_run0 := by decide +kernel

private def box27686_27_gram403_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram403_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b2735273))).map Grid.toRows)
private def box27686_27_gram403_run32 : Option (Grid 12) := box27686_27_gram403_run32Rows.map Grid.ofRows
private theorem box27686_27_gram403_run32_eq : (box27686_27_gram403_run0.bind (run row27686Orientation.signs 5 0x52b6b265b573b2735273)) = box27686_27_gram403_run32 := by decide +kernel

private theorem box27686_27_gram403_run : box27686_27_gram402_left.bind (run row27686Orientation.signs 37 0x52b6b265b573b2735273b753b781b5718741b398b198b794b1849174b193b78397839873817387a18471537187419740b39898a387a390a3a9839873817387a175a184a1a471a371a041) = box27686_27_gram403_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0x52b6b265b573b2735273b753b781b5718741b398b198b794b1849174b193b78397839873817387a18471537187419740b39898a387a390a3a9839873817387a175a184a1a471a371a041 box27686_27_gram403_run0_eq (box27686_27_gram403_run32_eq)

def box27686_27_gram403 : Tree 12 := .close 37 0x52b6b265b573b2735273b753b781b5718741b398b198b794b1849174b193b78397839873817387a18471537187419740b39898a387a390a3a9839873817387a175a184a1a471a371a041
private theorem box27686_27_gram403_checked : box27686_27_gram403.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram402_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram403_run (by decide +kernel)

private def box27686_27_gram404_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram402_right.bind (run row27686Orientation.signs 32 0x7052753252b6b265b284b573827387a18471b790b490b398b098b065b0849783b0839873b5738173807387a18091b781b4818741b398b198b794b1849174b19397839873817387a1817387a18741b39898738173605287a184a1874150415031914090a3527381738471547153718741a041974042a787a390a3a983a273817375a1a471a371a041))).map Grid.toRows)
private def box27686_27_gram404_run0 : Option (Grid 12) := box27686_27_gram404_run0Rows.map Grid.ofRows
private theorem box27686_27_gram404_run0_eq : (box27686_27_gram402_right.bind (run row27686Orientation.signs 32 0x7052753252b6b265b284b573827387a18471b790b490b398b098b065b0849783b0839873b5738173807387a18091b781b4818741b398b198b794b1849174b19397839873817387a1817387a18741b39898738173605287a184a1874150415031914090a3527381738471547153718741a041974042a787a390a3a983a273817375a1a471a371a041)) = box27686_27_gram404_run0 := by decide +kernel

private def box27686_27_gram404_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram404_run0.bind (run row27686Orientation.signs 32 0x7052753252b6b265b284b573827387a18471b790b490b398b098b065b0849783b0839873b5738173807387a18091b781b4818741b398b198b794b1849174b19397839873817387a1))).map Grid.toRows)
private def box27686_27_gram404_run32 : Option (Grid 12) := box27686_27_gram404_run32Rows.map Grid.ofRows
private theorem box27686_27_gram404_run32_eq : (box27686_27_gram404_run0.bind (run row27686Orientation.signs 32 0x7052753252b6b265b284b573827387a18471b790b490b398b098b065b0849783b0839873b5738173807387a18091b781b4818741b398b198b794b1849174b19397839873817387a1)) = box27686_27_gram404_run32 := by decide +kernel

private def box27686_27_gram404_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram404_run32.bind (run row27686Orientation.signs 4 0x7052753252b6b265))).map Grid.toRows)
private def box27686_27_gram404_run64 : Option (Grid 12) := box27686_27_gram404_run64Rows.map Grid.ofRows
private theorem box27686_27_gram404_run64_eq : (box27686_27_gram404_run32.bind (run row27686Orientation.signs 4 0x7052753252b6b265)) = box27686_27_gram404_run64 := by decide +kernel

private theorem box27686_27_gram404_run : box27686_27_gram402_right.bind (run row27686Orientation.signs 68 0x7052753252b6b265b284b573827387a18471b790b490b398b098b065b0849783b0839873b5738173807387a18091b781b4818741b398b198b794b1849174b19397839873817387a1817387a18741b39898738173605287a184a1874150415031914090a3527381738471547153718741a041974042a787a390a3a983a273817375a1a471a371a041) = box27686_27_gram404_run64 :=
  run_from_eq row27686Orientation.signs 32 36 0x7052753252b6b265b284b573827387a18471b790b490b398b098b065b0849783b0839873b5738173807387a18091b781b4818741b398b198b794b1849174b19397839873817387a1817387a18741b39898738173605287a184a1874150415031914090a3527381738471547153718741a041974042a787a390a3a983a273817375a1a471a371a041 box27686_27_gram404_run0_eq (run_from_eq row27686Orientation.signs 32 4 0x7052753252b6b265b284b573827387a18471b790b490b398b098b065b0849783b0839873b5738173807387a18091b781b4818741b398b198b794b1849174b19397839873817387a1 box27686_27_gram404_run32_eq (box27686_27_gram404_run64_eq))

def box27686_27_gram404 : Tree 12 := .close 68 0x7052753252b6b265b284b573827387a18471b790b490b398b098b065b0849783b0839873b5738173807387a18091b781b4818741b398b198b794b1849174b19397839873817387a1817387a18741b39898738173605287a184a1874150415031914090a3527381738471547153718741a041974042a787a390a3a983a273817375a1a471a371a041
private theorem box27686_27_gram404_checked : box27686_27_gram404.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram402_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram404_run (by decide +kernel)

def box27686_27_gram402 : Tree 12 := .split 25 0x97418741a94091408493a9839840817380738471a0414031327087a38493a073985395439143a4715471a371537143717031 1 10 (107299416468302) box27686_27_gram403 box27686_27_gram404
private theorem box27686_27_gram402_checked : box27686_27_gram402.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram401_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram402_run box27686_27_gram402_left_eq box27686_27_gram402_right_eq box27686_27_gram403_checked box27686_27_gram404_checked

private def box27686_27_gram405_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram401_right.bind (run row27686Orientation.signs 32 0x84932173213032102173984021306320321084932173605298402130321052732173321084932130321021738073507384719831843140312130321087a32173a073914375a1a3715371437170312130))).map Grid.toRows)
private def box27686_27_gram405_run0 : Option (Grid 12) := box27686_27_gram405_run0Rows.map Grid.ofRows
private theorem box27686_27_gram405_run0_eq : (box27686_27_gram401_right.bind (run row27686Orientation.signs 32 0x84932173213032102173984021306320321084932173605298402130321052732173321084932130321021738073507384719831843140312130321087a32173a073914375a1a3715371437170312130)) = box27686_27_gram405_run0 := by decide +kernel

private def box27686_27_gram405_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram405_run0.bind (run row27686Orientation.signs 8 0x84932173213032102173984021306320))).map Grid.toRows)
private def box27686_27_gram405_run32 : Option (Grid 12) := box27686_27_gram405_run32Rows.map Grid.ofRows
private theorem box27686_27_gram405_run32_eq : (box27686_27_gram405_run0.bind (run row27686Orientation.signs 8 0x84932173213032102173984021306320)) = box27686_27_gram405_run32 := by decide +kernel

private theorem box27686_27_gram405_run : box27686_27_gram401_right.bind (run row27686Orientation.signs 40 0x84932173213032102173984021306320321084932173605298402130321052732173321084932130321021738073507384719831843140312130321087a32173a073914375a1a3715371437170312130) = box27686_27_gram405_run32 :=
  run_from_eq row27686Orientation.signs 32 8 0x84932173213032102173984021306320321084932173605298402130321052732173321084932130321021738073507384719831843140312130321087a32173a073914375a1a3715371437170312130 box27686_27_gram405_run0_eq (box27686_27_gram405_run32_eq)

private def box27686_27_gram405_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram405_run32 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram405_left : Option (Grid 12) := box27686_27_gram405_leftRows.map Grid.ofRows
private theorem box27686_27_gram405_left_eq : splitChild? row27686Orientation.signs box27686_27_gram405_run32 0 0 1 10 (107299416468302) false = box27686_27_gram405_left := by decide +kernel

private def box27686_27_gram405_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram405_run32 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram405_right : Option (Grid 12) := box27686_27_gram405_rightRows.map Grid.ofRows
private theorem box27686_27_gram405_right_eq : splitChild? row27686Orientation.signs box27686_27_gram405_run32 0 0 1 10 (107299416468302) true = box27686_27_gram405_right := by decide +kernel

private def box27686_27_gram406_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram405_left.bind (run row27686Orientation.signs 32 0x98b696a5a675957498a3a693978395736352763287a196a1973186219840321086b996b861a591749783827381738073a653635287a196a187418621a9409840914061a5a67582a390a38493a983a27382735273817321738073a65363528471547153718741a0418041a9409840321087a38493a98352738173217387a175a184a1a471a371984021303210))).map Grid.toRows)
private def box27686_27_gram406_run0 : Option (Grid 12) := box27686_27_gram406_run0Rows.map Grid.ofRows
private theorem box27686_27_gram406_run0_eq : (box27686_27_gram405_left.bind (run row27686Orientation.signs 32 0x98b696a5a675957498a3a693978395736352763287a196a1973186219840321086b996b861a591749783827381738073a653635287a196a187418621a9409840914061a5a67582a390a38493a983a27382735273817321738073a65363528471547153718741a0418041a9409840321087a38493a98352738173217387a175a184a1a471a371984021303210)) = box27686_27_gram406_run0 := by decide +kernel

private def box27686_27_gram406_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram406_run0.bind (run row27686Orientation.signs 32 0x98b696a5a675957498a3a693978395736352763287a196a1973186219840321086b996b861a591749783827381738073a653635287a196a187418621a9409840914061a5a67582a390a38493))).map Grid.toRows)
private def box27686_27_gram406_run32 : Option (Grid 12) := box27686_27_gram406_run32Rows.map Grid.ofRows
private theorem box27686_27_gram406_run32_eq : (box27686_27_gram406_run0.bind (run row27686Orientation.signs 32 0x98b696a5a675957498a3a693978395736352763287a196a1973186219840321086b996b861a591749783827381738073a653635287a196a187418621a9409840914061a5a67582a390a38493)) = box27686_27_gram406_run32 := by decide +kernel

private def box27686_27_gram406_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram406_run32.bind (run row27686Orientation.signs 6 0x98b696a5a675957498a3a693))).map Grid.toRows)
private def box27686_27_gram406_run64 : Option (Grid 12) := box27686_27_gram406_run64Rows.map Grid.ofRows
private theorem box27686_27_gram406_run64_eq : (box27686_27_gram406_run32.bind (run row27686Orientation.signs 6 0x98b696a5a675957498a3a693)) = box27686_27_gram406_run64 := by decide +kernel

private theorem box27686_27_gram406_run : box27686_27_gram405_left.bind (run row27686Orientation.signs 70 0x98b696a5a675957498a3a693978395736352763287a196a1973186219840321086b996b861a591749783827381738073a653635287a196a187418621a9409840914061a5a67582a390a38493a983a27382735273817321738073a65363528471547153718741a0418041a9409840321087a38493a98352738173217387a175a184a1a471a371984021303210) = box27686_27_gram406_run64 :=
  run_from_eq row27686Orientation.signs 32 38 0x98b696a5a675957498a3a693978395736352763287a196a1973186219840321086b996b861a591749783827381738073a653635287a196a187418621a9409840914061a5a67582a390a38493a983a27382735273817321738073a65363528471547153718741a0418041a9409840321087a38493a98352738173217387a175a184a1a471a371984021303210 box27686_27_gram406_run0_eq (run_from_eq row27686Orientation.signs 32 6 0x98b696a5a675957498a3a693978395736352763287a196a1973186219840321086b996b861a591749783827381738073a653635287a196a187418621a9409840914061a5a67582a390a38493 box27686_27_gram406_run32_eq (box27686_27_gram406_run64_eq))

def box27686_27_gram406 : Tree 12 := .close 70 0x98b696a5a675957498a3a693978395736352763287a196a1973186219840321086b996b861a591749783827381738073a653635287a196a187418621a9409840914061a5a67582a390a38493a983a27382735273817321738073a65363528471547153718741a0418041a9409840321087a38493a98352738173217387a175a184a1a471a371984021303210
private theorem box27686_27_gram406_checked : box27686_27_gram406.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram405_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram406_run (by decide +kernel)

private def box27686_27_gram407_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram405_right.bind (run row27686Orientation.signs 32 0x96a161a5a6756352763287a1637152738173a6536352763287a121303210527381732173635287a121303210817321739741914021303210849352732173a94098402130321090a3217380735371a041a9402130321087a3a983217387a175a1a471a371a04121303210))).map Grid.toRows)
private def box27686_27_gram407_run0 : Option (Grid 12) := box27686_27_gram407_run0Rows.map Grid.ofRows
private theorem box27686_27_gram407_run0_eq : (box27686_27_gram405_right.bind (run row27686Orientation.signs 32 0x96a161a5a6756352763287a1637152738173a6536352763287a121303210527381732173635287a121303210817321739741914021303210849352732173a94098402130321090a3217380735371a041a9402130321087a3a983217387a175a1a471a371a04121303210)) = box27686_27_gram407_run0 := by decide +kernel

private def box27686_27_gram407_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram407_run0.bind (run row27686Orientation.signs 21 0x96a161a5a6756352763287a1637152738173a6536352763287a121303210527381732173635287a12130))).map Grid.toRows)
private def box27686_27_gram407_run32 : Option (Grid 12) := box27686_27_gram407_run32Rows.map Grid.ofRows
private theorem box27686_27_gram407_run32_eq : (box27686_27_gram407_run0.bind (run row27686Orientation.signs 21 0x96a161a5a6756352763287a1637152738173a6536352763287a121303210527381732173635287a12130)) = box27686_27_gram407_run32 := by decide +kernel

private theorem box27686_27_gram407_run : box27686_27_gram405_right.bind (run row27686Orientation.signs 53 0x96a161a5a6756352763287a1637152738173a6536352763287a121303210527381732173635287a121303210817321739741914021303210849352732173a94098402130321090a3217380735371a041a9402130321087a3a983217387a175a1a471a371a04121303210) = box27686_27_gram407_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0x96a161a5a6756352763287a1637152738173a6536352763287a121303210527381732173635287a121303210817321739741914021303210849352732173a94098402130321090a3217380735371a041a9402130321087a3a983217387a175a1a471a371a04121303210 box27686_27_gram407_run0_eq (box27686_27_gram407_run32_eq)

private def box27686_27_gram407_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram407_run32 0 0 3 7 (-20688045019044) false).map Grid.toRows)
private def box27686_27_gram407_left : Option (Grid 12) := box27686_27_gram407_leftRows.map Grid.ofRows
private theorem box27686_27_gram407_left_eq : splitChild? row27686Orientation.signs box27686_27_gram407_run32 0 0 3 7 (-20688045019044) false = box27686_27_gram407_left := by decide +kernel

private def box27686_27_gram407_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram407_run32 0 0 3 7 (-20688045019044) true).map Grid.toRows)
private def box27686_27_gram407_right : Option (Grid 12) := box27686_27_gram407_rightRows.map Grid.ofRows
private theorem box27686_27_gram407_right_eq : splitChild? row27686Orientation.signs box27686_27_gram407_run32 0 0 3 7 (-20688045019044) true = box27686_27_gram407_right := by decide +kernel

private def box27686_27_gram408_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram407_left.bind (run row27686Orientation.signs 32 0xa9659574a6939683975395626352321086b996b8a67596a392a39873a273527363525471537197418621a94091402130321086b987a396a375a382a390a3a9839873a273827381732173a07391436352a37153714371))).map Grid.toRows)
private def box27686_27_gram408_run0 : Option (Grid 12) := box27686_27_gram408_run0Rows.map Grid.ofRows
private theorem box27686_27_gram408_run0_eq : (box27686_27_gram407_left.bind (run row27686Orientation.signs 32 0xa9659574a6939683975395626352321086b996b8a67596a392a39873a273527363525471537197418621a94091402130321086b987a396a375a382a390a3a9839873a273827381732173a07391436352a37153714371)) = box27686_27_gram408_run0 := by decide +kernel

private def box27686_27_gram408_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram408_run0.bind (run row27686Orientation.signs 11 0xa9659574a6939683975395626352321086b996b8a675))).map Grid.toRows)
private def box27686_27_gram408_run32 : Option (Grid 12) := box27686_27_gram408_run32Rows.map Grid.ofRows
private theorem box27686_27_gram408_run32_eq : (box27686_27_gram408_run0.bind (run row27686Orientation.signs 11 0xa9659574a6939683975395626352321086b996b8a675)) = box27686_27_gram408_run32 := by decide +kernel

private theorem box27686_27_gram408_run : box27686_27_gram407_left.bind (run row27686Orientation.signs 43 0xa9659574a6939683975395626352321086b996b8a67596a392a39873a273527363525471537197418621a94091402130321086b987a396a375a382a390a3a9839873a273827381732173a07391436352a37153714371) = box27686_27_gram408_run32 :=
  run_from_eq row27686Orientation.signs 32 11 0xa9659574a6939683975395626352321086b996b8a67596a392a39873a273527363525471537197418621a94091402130321086b987a396a375a382a390a3a9839873a273827381732173a07391436352a37153714371 box27686_27_gram408_run0_eq (box27686_27_gram408_run32_eq)

def box27686_27_gram408 : Tree 12 := .close 43 0xa9659574a6939683975395626352321086b996b8a67596a392a39873a273527363525471537197418621a94091402130321086b987a396a375a382a390a3a9839873a273827381732173a07391436352a37153714371
private theorem box27686_27_gram408_checked : box27686_27_gram408.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram407_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram408_run (by decide +kernel)

private def box27686_27_gram409_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram407_right.bind (run row27686Orientation.signs 32 0x9265957492a39683a27352739753956263526371862198402130321086b996b861a596a392a39873a27382735273817321738073a6536352763287a1847154715371974180418621a94091402130321086b961a5a67587a396a375a382a390a3a9839873a2738273527381732173a073a653a371637197317031))).map Grid.toRows)
private def box27686_27_gram409_run0 : Option (Grid 12) := box27686_27_gram409_run0Rows.map Grid.ofRows
private theorem box27686_27_gram409_run0_eq : (box27686_27_gram407_right.bind (run row27686Orientation.signs 32 0x9265957492a39683a27352739753956263526371862198402130321086b996b861a596a392a39873a27382735273817321738073a6536352763287a1847154715371974180418621a94091402130321086b961a5a67587a396a375a382a390a3a9839873a2738273527381732173a073a653a371637197317031)) = box27686_27_gram409_run0 := by decide +kernel

private def box27686_27_gram409_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram409_run0.bind (run row27686Orientation.signs 29 0x9265957492a39683a27352739753956263526371862198402130321086b996b861a596a392a39873a27382735273817321738073a65363527632))).map Grid.toRows)
private def box27686_27_gram409_run32 : Option (Grid 12) := box27686_27_gram409_run32Rows.map Grid.ofRows
private theorem box27686_27_gram409_run32_eq : (box27686_27_gram409_run0.bind (run row27686Orientation.signs 29 0x9265957492a39683a27352739753956263526371862198402130321086b996b861a596a392a39873a27382735273817321738073a65363527632)) = box27686_27_gram409_run32 := by decide +kernel

private theorem box27686_27_gram409_run : box27686_27_gram407_right.bind (run row27686Orientation.signs 61 0x9265957492a39683a27352739753956263526371862198402130321086b996b861a596a392a39873a27382735273817321738073a6536352763287a1847154715371974180418621a94091402130321086b961a5a67587a396a375a382a390a3a9839873a2738273527381732173a073a653a371637197317031) = box27686_27_gram409_run32 :=
  run_from_eq row27686Orientation.signs 32 29 0x9265957492a39683a27352739753956263526371862198402130321086b996b861a596a392a39873a27382735273817321738073a6536352763287a1847154715371974180418621a94091402130321086b961a5a67587a396a375a382a390a3a9839873a2738273527381732173a073a653a371637197317031 box27686_27_gram409_run0_eq (box27686_27_gram409_run32_eq)

def box27686_27_gram409 : Tree 12 := .close 61 0x9265957492a39683a27352739753956263526371862198402130321086b996b861a596a392a39873a27382735273817321738073a6536352763287a1847154715371974180418621a94091402130321086b961a5a67587a396a375a382a390a3a9839873a2738273527381732173a073a653a371637197317031
private theorem box27686_27_gram409_checked : box27686_27_gram409.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram407_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram409_run (by decide +kernel)

def box27686_27_gram407 : Tree 12 := .split 53 0x96a161a5a6756352763287a1637152738173a6536352763287a121303210527381732173635287a121303210817321739741914021303210849352732173a94098402130321090a3217380735371a041a9402130321087a3a983217387a175a1a471a371a04121303210 3 7 (-20688045019044) box27686_27_gram408 box27686_27_gram409
private theorem box27686_27_gram407_checked : box27686_27_gram407.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram405_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram407_run box27686_27_gram407_left_eq box27686_27_gram407_right_eq box27686_27_gram408_checked box27686_27_gram409_checked

def box27686_27_gram405 : Tree 12 := .split 40 0x84932173213032102173984021306320321084932173605298402130321052732173321084932130321021738073507384719831843140312130321087a32173a073914375a1a3715371437170312130 1 10 (107299416468302) box27686_27_gram406 box27686_27_gram407
private theorem box27686_27_gram405_checked : box27686_27_gram405.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram401_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram405_run box27686_27_gram405_left_eq box27686_27_gram405_right_eq box27686_27_gram406_checked box27686_27_gram407_checked

def box27686_27_gram401 : Tree 12 := .split 0 0x0 1 7 (-84708178831133) box27686_27_gram402 box27686_27_gram405
private theorem box27686_27_gram401_checked : box27686_27_gram401.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram400_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram401_run box27686_27_gram401_left_eq box27686_27_gram401_right_eq box27686_27_gram402_checked box27686_27_gram405_checked

private def box27686_27_gram410_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram400_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_27_gram410_run0 : Option (Grid 12) := box27686_27_gram410_run0Rows.map Grid.ofRows
private theorem box27686_27_gram410_run0_eq : (box27686_27_gram400_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_27_gram410_run0 := by decide +kernel

private theorem box27686_27_gram410_run : box27686_27_gram400_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_27_gram410_run0 :=
  box27686_27_gram410_run0_eq

private def box27686_27_gram410_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram410_run0 0 0 1 7 (-84708178831133) false).map Grid.toRows)
private def box27686_27_gram410_left : Option (Grid 12) := box27686_27_gram410_leftRows.map Grid.ofRows
private theorem box27686_27_gram410_left_eq : splitChild? row27686Orientation.signs box27686_27_gram410_run0 0 0 1 7 (-84708178831133) false = box27686_27_gram410_left := by decide +kernel

private def box27686_27_gram410_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram410_run0 0 0 1 7 (-84708178831133) true).map Grid.toRows)
private def box27686_27_gram410_right : Option (Grid 12) := box27686_27_gram410_rightRows.map Grid.ofRows
private theorem box27686_27_gram410_right_eq : splitChild? row27686Orientation.signs box27686_27_gram410_run0 0 0 1 7 (-84708178831133) true = box27686_27_gram410_right := by decide +kernel

private def box27686_27_gram411_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram410_left.bind (run row27686Orientation.signs 32 0xb398b198b7949174978398739173817387a1874197319174b1939783817387a1b39891749783817387a1874198408173807387a184718741817387a184718741817387a184718741817387a18741817387a184718741817387418493984081738073847153714031327087a3849384739853954387a175a18571a371537143717031))).map Grid.toRows)
private def box27686_27_gram411_run0 : Option (Grid 12) := box27686_27_gram411_run0Rows.map Grid.ofRows
private theorem box27686_27_gram411_run0_eq : (box27686_27_gram410_left.bind (run row27686Orientation.signs 32 0xb398b198b7949174978398739173817387a1874197319174b1939783817387a1b39891749783817387a1874198408173807387a184718741817387a184718741817387a184718741817387a18741817387a184718741817387418493984081738073847153714031327087a3849384739853954387a175a18571a371537143717031)) = box27686_27_gram411_run0 := by decide +kernel

private def box27686_27_gram411_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram411_run0.bind (run row27686Orientation.signs 32 0xb398b198b7949174978398739173817387a1874197319174b1939783817387a1b39891749783817387a1874198408173807387a184718741817387a1847187418173))).map Grid.toRows)
private def box27686_27_gram411_run32 : Option (Grid 12) := box27686_27_gram411_run32Rows.map Grid.ofRows
private theorem box27686_27_gram411_run32_eq : (box27686_27_gram411_run0.bind (run row27686Orientation.signs 32 0xb398b198b7949174978398739173817387a1874197319174b1939783817387a1b39891749783817387a1874198408173807387a184718741817387a1847187418173)) = box27686_27_gram411_run32 := by decide +kernel

private def box27686_27_gram411_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram411_run32.bind (run row27686Orientation.signs 1 0xb398))).map Grid.toRows)
private def box27686_27_gram411_run64 : Option (Grid 12) := box27686_27_gram411_run64Rows.map Grid.ofRows
private theorem box27686_27_gram411_run64_eq : (box27686_27_gram411_run32.bind (run row27686Orientation.signs 1 0xb398)) = box27686_27_gram411_run64 := by decide +kernel

private theorem box27686_27_gram411_run : box27686_27_gram410_left.bind (run row27686Orientation.signs 65 0xb398b198b7949174978398739173817387a1874197319174b1939783817387a1b39891749783817387a1874198408173807387a184718741817387a184718741817387a184718741817387a18741817387a184718741817387418493984081738073847153714031327087a3849384739853954387a175a18571a371537143717031) = box27686_27_gram411_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0xb398b198b7949174978398739173817387a1874197319174b1939783817387a1b39891749783817387a1874198408173807387a184718741817387a184718741817387a184718741817387a18741817387a184718741817387418493984081738073847153714031327087a3849384739853954387a175a18571a371537143717031 box27686_27_gram411_run0_eq (run_from_eq row27686Orientation.signs 32 1 0xb398b198b7949174978398739173817387a1874197319174b1939783817387a1b39891749783817387a1874198408173807387a184718741817387a1847187418173 box27686_27_gram411_run32_eq (box27686_27_gram411_run64_eq))

private def box27686_27_gram411_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram411_run64 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram411_left : Option (Grid 12) := box27686_27_gram411_leftRows.map Grid.ofRows
private theorem box27686_27_gram411_left_eq : splitChild? row27686Orientation.signs box27686_27_gram411_run64 0 0 1 10 (107299416468302) false = box27686_27_gram411_left := by decide +kernel

private def box27686_27_gram411_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram411_run64 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram411_right : Option (Grid 12) := box27686_27_gram411_rightRows.map Grid.ofRows
private theorem box27686_27_gram411_right_eq : splitChild? row27686Orientation.signs box27686_27_gram411_run64 0 0 1 10 (107299416468302) true = box27686_27_gram411_right := by decide +kernel

private def box27686_27_gram412_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram411_left.bind (run row27686Orientation.signs 11 0xa981a971973181909180981091749783807387a18091))).map Grid.toRows)
private def box27686_27_gram412_run0 : Option (Grid 12) := box27686_27_gram412_run0Rows.map Grid.ofRows
private theorem box27686_27_gram412_run0_eq : (box27686_27_gram411_left.bind (run row27686Orientation.signs 11 0xa981a971973181909180981091749783807387a18091)) = box27686_27_gram412_run0 := by decide +kernel

private theorem box27686_27_gram412_run : box27686_27_gram411_left.bind (run row27686Orientation.signs 11 0xa981a971973181909180981091749783807387a18091) = box27686_27_gram412_run0 :=
  box27686_27_gram412_run0_eq

def box27686_27_gram412 : Tree 12 := .close 11 0xa981a971973181909180981091749783807387a18091
private theorem box27686_27_gram412_checked : box27686_27_gram412.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram411_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram412_run (by decide +kernel)

private def box27686_27_gram413_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram411_right.bind (run row27686Orientation.signs 25 0xb265b573b2735273b753b732b78153718741b398b198b785b265917497839873b57385735273817387a185a175a1b7819741))).map Grid.toRows)
private def box27686_27_gram413_run0 : Option (Grid 12) := box27686_27_gram413_run0Rows.map Grid.ofRows
private theorem box27686_27_gram413_run0_eq : (box27686_27_gram411_right.bind (run row27686Orientation.signs 25 0xb265b573b2735273b753b732b78153718741b398b198b785b265917497839873b57385735273817387a185a175a1b7819741)) = box27686_27_gram413_run0 := by decide +kernel

private theorem box27686_27_gram413_run : box27686_27_gram411_right.bind (run row27686Orientation.signs 25 0xb265b573b2735273b753b732b78153718741b398b198b785b265917497839873b57385735273817387a185a175a1b7819741) = box27686_27_gram413_run0 :=
  box27686_27_gram413_run0_eq

def box27686_27_gram413 : Tree 12 := .close 25 0xb265b573b2735273b753b732b78153718741b398b198b785b265917497839873b57385735273817387a185a175a1b7819741
private theorem box27686_27_gram413_checked : box27686_27_gram413.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram411_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram413_run (by decide +kernel)

def box27686_27_gram411 : Tree 12 := .split 65 0xb398b198b7949174978398739173817387a1874197319174b1939783817387a1b39891749783817387a1874198408173807387a184718741817387a184718741817387a184718741817387a18741817387a184718741817387418493984081738073847153714031327087a3849384739853954387a175a18571a371537143717031 1 10 (107299416468302) box27686_27_gram412 box27686_27_gram413
private theorem box27686_27_gram411_checked : box27686_27_gram411.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram410_left = true :=
  Tree.checkToFrom_split_eq box27686_27_gram411_run box27686_27_gram411_left_eq box27686_27_gram411_right_eq box27686_27_gram412_checked box27686_27_gram413_checked

private def box27686_27_gram414_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram410_right.bind (run row27686Orientation.signs 32 0x527321732130321021738741213032108173217387412130321081732173874121303210849321739840213032108493217384715031984021303210849384738173217380739853954353714031327087a375a375a18571a37143717031))).map Grid.toRows)
private def box27686_27_gram414_run0 : Option (Grid 12) := box27686_27_gram414_run0Rows.map Grid.ofRows
private theorem box27686_27_gram414_run0_eq : (box27686_27_gram410_right.bind (run row27686Orientation.signs 32 0x527321732130321021738741213032108173217387412130321081732173874121303210849321739840213032108493217384715031984021303210849384738173217380739853954353714031327087a375a375a18571a37143717031)) = box27686_27_gram414_run0 := by decide +kernel

private def box27686_27_gram414_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram414_run0.bind (run row27686Orientation.signs 15 0x527321732130321021738741213032108173217387412130321081732173))).map Grid.toRows)
private def box27686_27_gram414_run32 : Option (Grid 12) := box27686_27_gram414_run32Rows.map Grid.ofRows
private theorem box27686_27_gram414_run32_eq : (box27686_27_gram414_run0.bind (run row27686Orientation.signs 15 0x527321732130321021738741213032108173217387412130321081732173)) = box27686_27_gram414_run32 := by decide +kernel

private theorem box27686_27_gram414_run : box27686_27_gram410_right.bind (run row27686Orientation.signs 47 0x527321732130321021738741213032108173217387412130321081732173874121303210849321739840213032108493217384715031984021303210849384738173217380739853954353714031327087a375a375a18571a37143717031) = box27686_27_gram414_run32 :=
  run_from_eq row27686Orientation.signs 32 15 0x527321732130321021738741213032108173217387412130321081732173874121303210849321739840213032108493217384715031984021303210849384738173217380739853954353714031327087a375a375a18571a37143717031 box27686_27_gram414_run0_eq (box27686_27_gram414_run32_eq)

private def box27686_27_gram414_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram414_run32 0 0 1 10 (107299416468302) false).map Grid.toRows)
private def box27686_27_gram414_left : Option (Grid 12) := box27686_27_gram414_leftRows.map Grid.ofRows
private theorem box27686_27_gram414_left_eq : splitChild? row27686Orientation.signs box27686_27_gram414_run32 0 0 1 10 (107299416468302) false = box27686_27_gram414_left := by decide +kernel

private def box27686_27_gram414_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram414_run32 0 0 1 10 (107299416468302) true).map Grid.toRows)
private def box27686_27_gram414_right : Option (Grid 12) := box27686_27_gram414_rightRows.map Grid.ofRows
private theorem box27686_27_gram414_right_eq : splitChild? row27686Orientation.signs box27686_27_gram414_run32 0 0 1 10 (107299416468302) true = box27686_27_gram414_right := by decide +kernel

private def box27686_27_gram415_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram414_left.bind (run row27686Orientation.signs 32 0x876287a186a176a1a69176919681826186b961a996b861a5a6859174978398738573827391738173a653635287a196a185a1874197318621a9402130321061a5917497838273527381732173a653635287a15371874163203210a675a983527381732173a073605287a175a184a1a471a37121303210))).map Grid.toRows)
private def box27686_27_gram415_run0 : Option (Grid 12) := box27686_27_gram415_run0Rows.map Grid.ofRows
private theorem box27686_27_gram415_run0_eq : (box27686_27_gram414_left.bind (run row27686Orientation.signs 32 0x876287a186a176a1a69176919681826186b961a996b861a5a6859174978398738573827391738173a653635287a196a185a1874197318621a9402130321061a5917497838273527381732173a653635287a15371874163203210a675a983527381732173a073605287a175a184a1a471a37121303210)) = box27686_27_gram415_run0 := by decide +kernel

private def box27686_27_gram415_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram415_run0.bind (run row27686Orientation.signs 27 0x876287a186a176a1a69176919681826186b961a996b861a5a6859174978398738573827391738173a653635287a196a185a187419731))).map Grid.toRows)
private def box27686_27_gram415_run32 : Option (Grid 12) := box27686_27_gram415_run32Rows.map Grid.ofRows
private theorem box27686_27_gram415_run32_eq : (box27686_27_gram415_run0.bind (run row27686Orientation.signs 27 0x876287a186a176a1a69176919681826186b961a996b861a5a6859174978398738573827391738173a653635287a196a185a187419731)) = box27686_27_gram415_run32 := by decide +kernel

private theorem box27686_27_gram415_run : box27686_27_gram414_left.bind (run row27686Orientation.signs 59 0x876287a186a176a1a69176919681826186b961a996b861a5a6859174978398738573827391738173a653635287a196a185a1874197318621a9402130321061a5917497838273527381732173a653635287a15371874163203210a675a983527381732173a073605287a175a184a1a471a37121303210) = box27686_27_gram415_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x876287a186a176a1a69176919681826186b961a996b861a5a6859174978398738573827391738173a653635287a196a185a1874197318621a9402130321061a5917497838273527381732173a653635287a15371874163203210a675a983527381732173a073605287a175a184a1a471a37121303210 box27686_27_gram415_run0_eq (box27686_27_gram415_run32_eq)

def box27686_27_gram415 : Tree 12 := .close 59 0x876287a186a176a1a69176919681826186b961a996b861a5a6859174978398738573827391738173a653635287a196a185a1874197318621a9402130321061a5917497838273527381732173a653635287a15371874163203210a675a983527381732173a073605287a175a184a1a471a37121303210
private theorem box27686_27_gram415_checked : box27686_27_gram415.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram414_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram415_run (by decide +kernel)

private def box27686_27_gram416_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram414_right.bind (run row27686Orientation.signs 18 0xa6756352763287a1527381736352547153716320321087a35273605287a175a1a471a371))).map Grid.toRows)
private def box27686_27_gram416_run0 : Option (Grid 12) := box27686_27_gram416_run0Rows.map Grid.ofRows
private theorem box27686_27_gram416_run0_eq : (box27686_27_gram414_right.bind (run row27686Orientation.signs 18 0xa6756352763287a1527381736352547153716320321087a35273605287a175a1a471a371)) = box27686_27_gram416_run0 := by decide +kernel

private theorem box27686_27_gram416_run : box27686_27_gram414_right.bind (run row27686Orientation.signs 18 0xa6756352763287a1527381736352547153716320321087a35273605287a175a1a471a371) = box27686_27_gram416_run0 :=
  box27686_27_gram416_run0_eq

private def box27686_27_gram416_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram416_run0 0 0 3 7 (-8911222923936) false).map Grid.toRows)
private def box27686_27_gram416_left : Option (Grid 12) := box27686_27_gram416_leftRows.map Grid.ofRows
private theorem box27686_27_gram416_left_eq : splitChild? row27686Orientation.signs box27686_27_gram416_run0 0 0 3 7 (-8911222923936) false = box27686_27_gram416_left := by decide +kernel

private def box27686_27_gram416_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_27_gram416_run0 0 0 3 7 (-8911222923936) true).map Grid.toRows)
private def box27686_27_gram416_right : Option (Grid 12) := box27686_27_gram416_rightRows.map Grid.ofRows
private theorem box27686_27_gram416_right_eq : splitChild? row27686Orientation.signs box27686_27_gram416_run0 0 0 3 7 (-8911222923936) true = box27686_27_gram416_right := by decide +kernel

private def box27686_27_gram417_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram416_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696a5957498a3a69397839562635287a18621a9409840321086b996b861a596a392a390a39873a27382735273817321738073a653635296a184716371973140318621a9402130321061a5a67587a382a38493a983a2738273527381732173a073a653914363527632a371537143717031))).map Grid.toRows)
private def box27686_27_gram417_run0 : Option (Grid 12) := box27686_27_gram417_run0Rows.map Grid.ofRows
private theorem box27686_27_gram417_run0_eq : (box27686_27_gram416_left.bind (run row27686Orientation.signs 32 0x63b8b39898b696a5957498a3a69397839562635287a18621a9409840321086b996b861a596a392a390a39873a27382735273817321738073a653635296a184716371973140318621a9402130321061a5a67587a382a38493a983a2738273527381732173a073a653914363527632a371537143717031)) = box27686_27_gram417_run0 := by decide +kernel

private def box27686_27_gram417_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram417_run0.bind (run row27686Orientation.signs 27 0x63b8b39898b696a5957498a3a69397839562635287a18621a9409840321086b996b861a596a392a390a39873a2738273527381732173))).map Grid.toRows)
private def box27686_27_gram417_run32 : Option (Grid 12) := box27686_27_gram417_run32Rows.map Grid.ofRows
private theorem box27686_27_gram417_run32_eq : (box27686_27_gram417_run0.bind (run row27686Orientation.signs 27 0x63b8b39898b696a5957498a3a69397839562635287a18621a9409840321086b996b861a596a392a390a39873a2738273527381732173)) = box27686_27_gram417_run32 := by decide +kernel

private theorem box27686_27_gram417_run : box27686_27_gram416_left.bind (run row27686Orientation.signs 59 0x63b8b39898b696a5957498a3a69397839562635287a18621a9409840321086b996b861a596a392a390a39873a27382735273817321738073a653635296a184716371973140318621a9402130321061a5a67587a382a38493a983a2738273527381732173a073a653914363527632a371537143717031) = box27686_27_gram417_run32 :=
  run_from_eq row27686Orientation.signs 32 27 0x63b8b39898b696a5957498a3a69397839562635287a18621a9409840321086b996b861a596a392a390a39873a27382735273817321738073a653635296a184716371973140318621a9402130321061a5a67587a382a38493a983a2738273527381732173a073a653914363527632a371537143717031 box27686_27_gram417_run0_eq (box27686_27_gram417_run32_eq)

def box27686_27_gram417 : Tree 12 := .close 59 0x63b8b39898b696a5957498a3a69397839562635287a18621a9409840321086b996b861a596a392a390a39873a27382735273817321738073a653635296a184716371973140318621a9402130321061a5a67587a382a38493a983a2738273527381732173a073a653914363527632a371537143717031
private theorem box27686_27_gram417_checked : box27686_27_gram417.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram416_left = true :=
  Tree.checkToFrom_close_eq box27686_27_gram417_run (by decide +kernel)

private def box27686_27_gram418_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram416_right.bind (run row27686Orientation.signs 32 0xa19696a561a5a695a68595749174a693978385739562635287a16371a940321086b996b896a392a390a39873a273527381732173a6536352763296a18741973140318621a940321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031))).map Grid.toRows)
private def box27686_27_gram418_run0 : Option (Grid 12) := box27686_27_gram418_run0Rows.map Grid.ofRows
private theorem box27686_27_gram418_run0_eq : (box27686_27_gram416_right.bind (run row27686Orientation.signs 32 0xa19696a561a5a695a68595749174a693978385739562635287a16371a940321086b996b896a392a390a39873a273527381732173a6536352763296a18741973140318621a940321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031)) = box27686_27_gram418_run0 := by decide +kernel

private def box27686_27_gram418_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_27_gram418_run0.bind (run row27686Orientation.signs 21 0xa19696a561a5a695a68595749174a693978385739562635287a16371a940321086b996b896a392a390a3))).map Grid.toRows)
private def box27686_27_gram418_run32 : Option (Grid 12) := box27686_27_gram418_run32Rows.map Grid.ofRows
private theorem box27686_27_gram418_run32_eq : (box27686_27_gram418_run0.bind (run row27686Orientation.signs 21 0xa19696a561a5a695a68595749174a693978385739562635287a16371a940321086b996b896a392a390a3)) = box27686_27_gram418_run32 := by decide +kernel

private theorem box27686_27_gram418_run : box27686_27_gram416_right.bind (run row27686Orientation.signs 53 0xa19696a561a5a695a68595749174a693978385739562635287a16371a940321086b996b896a392a390a39873a273527381732173a6536352763296a18741973140318621a940321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031) = box27686_27_gram418_run32 :=
  run_from_eq row27686Orientation.signs 32 21 0xa19696a561a5a695a68595749174a693978385739562635287a16371a940321086b996b896a392a390a39873a273527381732173a6536352763296a18741973140318621a940321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031 box27686_27_gram418_run0_eq (box27686_27_gram418_run32_eq)

def box27686_27_gram418 : Tree 12 := .close 53 0xa19696a561a5a695a68595749174a693978385739562635287a16371a940321086b996b896a392a390a39873a273527381732173a6536352763296a18741973140318621a940321061a587a382a38493a983a2738273527381732173a073a6539143a371637143717031
private theorem box27686_27_gram418_checked : box27686_27_gram418.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram416_right = true :=
  Tree.checkToFrom_close_eq box27686_27_gram418_run (by decide +kernel)

def box27686_27_gram416 : Tree 12 := .split 18 0xa6756352763287a1527381736352547153716320321087a35273605287a175a1a471a371 3 7 (-8911222923936) box27686_27_gram417 box27686_27_gram418
private theorem box27686_27_gram416_checked : box27686_27_gram416.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram414_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram416_run box27686_27_gram416_left_eq box27686_27_gram416_right_eq box27686_27_gram417_checked box27686_27_gram418_checked

def box27686_27_gram414 : Tree 12 := .split 47 0x527321732130321021738741213032108173217387412130321081732173874121303210849321739840213032108493217384715031984021303210849384738173217380739853954353714031327087a375a375a18571a37143717031 1 10 (107299416468302) box27686_27_gram415 box27686_27_gram416
private theorem box27686_27_gram414_checked : box27686_27_gram414.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram410_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram414_run box27686_27_gram414_left_eq box27686_27_gram414_right_eq box27686_27_gram415_checked box27686_27_gram416_checked

def box27686_27_gram410 : Tree 12 := .split 2 0x87a3a371 1 7 (-84708178831133) box27686_27_gram411 box27686_27_gram414
private theorem box27686_27_gram410_checked : box27686_27_gram410.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram400_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram410_run box27686_27_gram410_left_eq box27686_27_gram410_right_eq box27686_27_gram411_checked box27686_27_gram414_checked

def box27686_27_gram400 : Tree 12 := .split 5 0x9541437575a154a1a471 3 7 (-14799633971490) box27686_27_gram401 box27686_27_gram410
theorem box27686_27_gram400_checked : box27686_27_gram400.checkToFrom row27686Orientation.signs (fun _ => false) box27686_27_gram396_right = true :=
  Tree.checkToFrom_split_eq box27686_27_gram400_run box27686_27_gram400_left_eq box27686_27_gram400_right_eq box27686_27_gram401_checked box27686_27_gram410_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
