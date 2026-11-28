module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box06.Bounds

/-! # Gram checks for row 27686 on coherence interval 6

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private def box27686_6_gram631_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram609_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371))).map Grid.toRows)
private def box27686_6_gram631_run0 : Option (Grid 12) := box27686_6_gram631_run0Rows.map Grid.ofRows
private theorem box27686_6_gram631_run0_eq : (box27686_6_gram609_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371)) = box27686_6_gram631_run0 := by decide +kernel

private theorem box27686_6_gram631_run : box27686_6_gram609_right.bind (run row27686Orientation.signs 7 0x92304371954143a7a4715471a371) = box27686_6_gram631_run0 :=
  box27686_6_gram631_run0_eq

private def box27686_6_gram631_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram631_run0 0 0 1 10 (134486167441727) false).map Grid.toRows)
private def box27686_6_gram631_left : Option (Grid 12) := box27686_6_gram631_leftRows.map Grid.ofRows
private theorem box27686_6_gram631_left_eq : splitChild? row27686Orientation.signs box27686_6_gram631_run0 0 0 1 10 (134486167441727) false = box27686_6_gram631_left := by decide +kernel

private def box27686_6_gram631_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram631_run0 0 0 1 10 (134486167441727) true).map Grid.toRows)
private def box27686_6_gram631_right : Option (Grid 12) := box27686_6_gram631_rightRows.map Grid.ofRows
private theorem box27686_6_gram631_right_eq : splitChild? row27686Orientation.signs box27686_6_gram631_run0 0 0 1 10 (134486167441727) true = box27686_6_gram631_right := by decide +kernel

private def box27686_6_gram632_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram631_left.bind (run row27686Orientation.signs 3 0xa34175a1a471))).map Grid.toRows)
private def box27686_6_gram632_run0 : Option (Grid 12) := box27686_6_gram632_run0Rows.map Grid.ofRows
private theorem box27686_6_gram632_run0_eq : (box27686_6_gram631_left.bind (run row27686Orientation.signs 3 0xa34175a1a471)) = box27686_6_gram632_run0 := by decide +kernel

private theorem box27686_6_gram632_run : box27686_6_gram631_left.bind (run row27686Orientation.signs 3 0xa34175a1a471) = box27686_6_gram632_run0 :=
  box27686_6_gram632_run0_eq

private def box27686_6_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram632_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram632_left : Option (Grid 12) := box27686_6_gram632_leftRows.map Grid.ofRows
private theorem box27686_6_gram632_left_eq : splitChild? row27686Orientation.signs box27686_6_gram632_run0 0 0 3 7 (23933542475792) false = box27686_6_gram632_left := by decide +kernel

private def box27686_6_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram632_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram632_right : Option (Grid 12) := box27686_6_gram632_rightRows.map Grid.ofRows
private theorem box27686_6_gram632_right_eq : splitChild? row27686Orientation.signs box27686_6_gram632_run0 0 0 3 7 (23933542475792) true = box27686_6_gram632_right := by decide +kernel

private def box27686_6_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram632_left.bind (run row27686Orientation.signs 2 0x32707031))).map Grid.toRows)
private def box27686_6_gram633_run0 : Option (Grid 12) := box27686_6_gram633_run0Rows.map Grid.ofRows
private theorem box27686_6_gram633_run0_eq : (box27686_6_gram632_left.bind (run row27686Orientation.signs 2 0x32707031)) = box27686_6_gram633_run0 := by decide +kernel

private theorem box27686_6_gram633_run : box27686_6_gram632_left.bind (run row27686Orientation.signs 2 0x32707031) = box27686_6_gram633_run0 :=
  box27686_6_gram633_run0_eq

private def box27686_6_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram633_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram633_left : Option (Grid 12) := box27686_6_gram633_leftRows.map Grid.ofRows
private theorem box27686_6_gram633_left_eq : splitChild? row27686Orientation.signs box27686_6_gram633_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram633_left := by decide +kernel

private def box27686_6_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram633_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram633_right : Option (Grid 12) := box27686_6_gram633_rightRows.map Grid.ofRows
private theorem box27686_6_gram633_right_eq : splitChild? row27686Orientation.signs box27686_6_gram633_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram633_right := by decide +kernel

private def box27686_6_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram633_left.bind (run row27686Orientation.signs 32 0xb753b562b732b781b398b19852b6b265b2a3b1939873b573a27387a18741a3419731a490b398b794917498a3a983b783978398738173a0738741a34184a0a490a940974087a38493a98352738173a0738073809198715371a34197314031327087a3914375a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram634_run0 : Option (Grid 12) := box27686_6_gram634_run0Rows.map Grid.ofRows
private theorem box27686_6_gram634_run0_eq : (box27686_6_gram633_left.bind (run row27686Orientation.signs 32 0xb753b562b732b781b398b19852b6b265b2a3b1939873b573a27387a18741a3419731a490b398b794917498a3a983b783978398738173a0738741a34184a0a490a940974087a38493a98352738173a0738073809198715371a34197314031327087a3914375a1a471a37143717031)) = box27686_6_gram634_run0 := by decide +kernel

private def box27686_6_gram634_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram634_run0.bind (run row27686Orientation.signs 23 0xb753b562b732b781b398b19852b6b265b2a3b1939873b573a27387a18741a3419731a490b398b794917498a3a983))).map Grid.toRows)
private def box27686_6_gram634_run32 : Option (Grid 12) := box27686_6_gram634_run32Rows.map Grid.ofRows
private theorem box27686_6_gram634_run32_eq : (box27686_6_gram634_run0.bind (run row27686Orientation.signs 23 0xb753b562b732b781b398b19852b6b265b2a3b1939873b573a27387a18741a3419731a490b398b794917498a3a983)) = box27686_6_gram634_run32 := by decide +kernel

private theorem box27686_6_gram634_run : box27686_6_gram633_left.bind (run row27686Orientation.signs 55 0xb753b562b732b781b398b19852b6b265b2a3b1939873b573a27387a18741a3419731a490b398b794917498a3a983b783978398738173a0738741a34184a0a490a940974087a38493a98352738173a0738073809198715371a34197314031327087a3914375a1a471a37143717031) = box27686_6_gram634_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0xb753b562b732b781b398b19852b6b265b2a3b1939873b573a27387a18741a3419731a490b398b794917498a3a983b783978398738173a0738741a34184a0a490a940974087a38493a98352738173a0738073809198715371a34197314031327087a3914375a1a471a37143717031 box27686_6_gram634_run0_eq (box27686_6_gram634_run32_eq)

def box27686_6_gram634 : Tree 12 := .close 55 0xb753b562b732b781b398b19852b6b265b2a3b1939873b573a27387a18741a3419731a490b398b794917498a3a983b783978398738173a0738741a34184a0a490a940974087a38493a98352738173a0738073809198715371a34197314031327087a3914375a1a471a37143717031
private theorem box27686_6_gram634_checked : box27686_6_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram633_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram634_run (by decide +kernel)

private def box27686_6_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram633_right.bind (run row27686Orientation.signs 32 0x7632769196819671973186219140321086b963b996b8b39861a58273817396a18741a6218621a940984061a591748493a9839783a2738273817321738073a65376536352847187419840321087a384938473527381732173a07380739871a3419731403121306320321087a321739143607287a175a1a471a3715371437170312130))).map Grid.toRows)
private def box27686_6_gram635_run0 : Option (Grid 12) := box27686_6_gram635_run0Rows.map Grid.ofRows
private theorem box27686_6_gram635_run0_eq : (box27686_6_gram633_right.bind (run row27686Orientation.signs 32 0x7632769196819671973186219140321086b963b996b8b39861a58273817396a18741a6218621a940984061a591748493a9839783a2738273817321738073a65376536352847187419840321087a384938473527381732173a07380739871a3419731403121306320321087a321739143607287a175a1a471a3715371437170312130)) = box27686_6_gram635_run0 := by decide +kernel

private def box27686_6_gram635_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram635_run0.bind (run row27686Orientation.signs 32 0x7632769196819671973186219140321086b963b996b8b39861a58273817396a18741a6218621a940984061a591748493a9839783a2738273817321738073a6537653))).map Grid.toRows)
private def box27686_6_gram635_run32 : Option (Grid 12) := box27686_6_gram635_run32Rows.map Grid.ofRows
private theorem box27686_6_gram635_run32_eq : (box27686_6_gram635_run0.bind (run row27686Orientation.signs 32 0x7632769196819671973186219140321086b963b996b8b39861a58273817396a18741a6218621a940984061a591748493a9839783a2738273817321738073a6537653)) = box27686_6_gram635_run32 := by decide +kernel

private def box27686_6_gram635_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram635_run32.bind (run row27686Orientation.signs 1 0x7632))).map Grid.toRows)
private def box27686_6_gram635_run64 : Option (Grid 12) := box27686_6_gram635_run64Rows.map Grid.ofRows
private theorem box27686_6_gram635_run64_eq : (box27686_6_gram635_run32.bind (run row27686Orientation.signs 1 0x7632)) = box27686_6_gram635_run64 := by decide +kernel

private theorem box27686_6_gram635_run : box27686_6_gram633_right.bind (run row27686Orientation.signs 65 0x7632769196819671973186219140321086b963b996b8b39861a58273817396a18741a6218621a940984061a591748493a9839783a2738273817321738073a65376536352847187419840321087a384938473527381732173a07380739871a3419731403121306320321087a321739143607287a175a1a471a3715371437170312130) = box27686_6_gram635_run64 :=
  run_from_eq row27686Orientation.signs 32 33 0x7632769196819671973186219140321086b963b996b8b39861a58273817396a18741a6218621a940984061a591748493a9839783a2738273817321738073a65376536352847187419840321087a384938473527381732173a07380739871a3419731403121306320321087a321739143607287a175a1a471a3715371437170312130 box27686_6_gram635_run0_eq (run_from_eq row27686Orientation.signs 32 1 0x7632769196819671973186219140321086b963b996b8b39861a58273817396a18741a6218621a940984061a591748493a9839783a2738273817321738073a6537653 box27686_6_gram635_run32_eq (box27686_6_gram635_run64_eq))

def box27686_6_gram635 : Tree 12 := .close 65 0x7632769196819671973186219140321086b963b996b8b39861a58273817396a18741a6218621a940984061a591748493a9839783a2738273817321738073a65376536352847187419840321087a384938473527381732173a07380739871a3419731403121306320321087a321739143607287a175a1a471a3715371437170312130
private theorem box27686_6_gram635_checked : box27686_6_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram633_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram635_run (by decide +kernel)

def box27686_6_gram633 : Tree 12 := .split 2 0x32707031 1 7 (-75657216299185) box27686_6_gram634 box27686_6_gram635
private theorem box27686_6_gram633_checked : box27686_6_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram632_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram633_run box27686_6_gram633_left_eq box27686_6_gram633_right_eq box27686_6_gram634_checked box27686_6_gram635_checked

private def box27686_6_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram632_right.bind (run row27686Orientation.signs 2 0x87a3a371))).map Grid.toRows)
private def box27686_6_gram636_run0 : Option (Grid 12) := box27686_6_gram636_run0Rows.map Grid.ofRows
private theorem box27686_6_gram636_run0_eq : (box27686_6_gram632_right.bind (run row27686Orientation.signs 2 0x87a3a371)) = box27686_6_gram636_run0 := by decide +kernel

private theorem box27686_6_gram636_run : box27686_6_gram632_right.bind (run row27686Orientation.signs 2 0x87a3a371) = box27686_6_gram636_run0 :=
  box27686_6_gram636_run0_eq

private def box27686_6_gram636_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram636_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram636_left : Option (Grid 12) := box27686_6_gram636_leftRows.map Grid.ofRows
private theorem box27686_6_gram636_left_eq : splitChild? row27686Orientation.signs box27686_6_gram636_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram636_left := by decide +kernel

private def box27686_6_gram636_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram636_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram636_right : Option (Grid 12) := box27686_6_gram636_rightRows.map Grid.ofRows
private theorem box27686_6_gram636_right_eq : splitChild? row27686Orientation.signs box27686_6_gram636_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram636_right := by decide +kernel

private def box27686_6_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram636_left.bind (run row27686Orientation.signs 29 0xa094a084a983908380918471a341a4908190a9409810917487a38493a9839783a0738073a3414031981087a38073914387a1a471a37143717031))).map Grid.toRows)
private def box27686_6_gram637_run0 : Option (Grid 12) := box27686_6_gram637_run0Rows.map Grid.ofRows
private theorem box27686_6_gram637_run0_eq : (box27686_6_gram636_left.bind (run row27686Orientation.signs 29 0xa094a084a983908380918471a341a4908190a9409810917487a38493a9839783a0738073a3414031981087a38073914387a1a471a37143717031)) = box27686_6_gram637_run0 := by decide +kernel

private theorem box27686_6_gram637_run : box27686_6_gram636_left.bind (run row27686Orientation.signs 29 0xa094a084a983908380918471a341a4908190a9409810917487a38493a9839783a0738073a3414031981087a38073914387a1a471a37143717031) = box27686_6_gram637_run0 :=
  box27686_6_gram637_run0_eq

def box27686_6_gram637 : Tree 12 := .close 29 0xa094a084a983908380918471a341a4908190a9409810917487a38493a9839783a0738073a3414031981087a38073914387a1a471a37143717031
private theorem box27686_6_gram637_checked : box27686_6_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram636_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram637_run (by decide +kernel)

private def box27686_6_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram636_right.bind (run row27686Orientation.signs 32 0x76327691967163b996b8b39861a591749783a62186219840321061a58273817321738073a6537653635284718741321087a384938473a27352738173217363729871a34197314031327087a3914387a175a1a471a371537143717031))).map Grid.toRows)
private def box27686_6_gram638_run0 : Option (Grid 12) := box27686_6_gram638_run0Rows.map Grid.ofRows
private theorem box27686_6_gram638_run0_eq : (box27686_6_gram636_right.bind (run row27686Orientation.signs 32 0x76327691967163b996b8b39861a591749783a62186219840321061a58273817321738073a6537653635284718741321087a384938473a27352738173217363729871a34197314031327087a3914387a175a1a471a371537143717031)) = box27686_6_gram638_run0 := by decide +kernel

private def box27686_6_gram638_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram638_run0.bind (run row27686Orientation.signs 14 0x76327691967163b996b8b39861a591749783a62186219840321061a5))).map Grid.toRows)
private def box27686_6_gram638_run32 : Option (Grid 12) := box27686_6_gram638_run32Rows.map Grid.ofRows
private theorem box27686_6_gram638_run32_eq : (box27686_6_gram638_run0.bind (run row27686Orientation.signs 14 0x76327691967163b996b8b39861a591749783a62186219840321061a5)) = box27686_6_gram638_run32 := by decide +kernel

private theorem box27686_6_gram638_run : box27686_6_gram636_right.bind (run row27686Orientation.signs 46 0x76327691967163b996b8b39861a591749783a62186219840321061a58273817321738073a6537653635284718741321087a384938473a27352738173217363729871a34197314031327087a3914387a175a1a471a371537143717031) = box27686_6_gram638_run32 :=
  run_from_eq row27686Orientation.signs 32 14 0x76327691967163b996b8b39861a591749783a62186219840321061a58273817321738073a6537653635284718741321087a384938473a27352738173217363729871a34197314031327087a3914387a175a1a471a371537143717031 box27686_6_gram638_run0_eq (box27686_6_gram638_run32_eq)

def box27686_6_gram638 : Tree 12 := .close 46 0x76327691967163b996b8b39861a591749783a62186219840321061a58273817321738073a6537653635284718741321087a384938473a27352738173217363729871a34197314031327087a3914387a175a1a471a371537143717031
private theorem box27686_6_gram638_checked : box27686_6_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram636_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram638_run (by decide +kernel)

def box27686_6_gram636 : Tree 12 := .split 2 0x87a3a371 1 7 (-75657216299185) box27686_6_gram637 box27686_6_gram638
private theorem box27686_6_gram636_checked : box27686_6_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram636_run box27686_6_gram636_left_eq box27686_6_gram636_right_eq box27686_6_gram637_checked box27686_6_gram638_checked

def box27686_6_gram632 : Tree 12 := .split 3 0xa34175a1a471 3 7 (23933542475792) box27686_6_gram633 box27686_6_gram636
private theorem box27686_6_gram632_checked : box27686_6_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram631_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram632_run box27686_6_gram632_left_eq box27686_6_gram632_right_eq box27686_6_gram633_checked box27686_6_gram636_checked

private def box27686_6_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram631_right.bind (run row27686Orientation.signs 3 0x61a575a1a941))).map Grid.toRows)
private def box27686_6_gram639_run0 : Option (Grid 12) := box27686_6_gram639_run0Rows.map Grid.ofRows
private theorem box27686_6_gram639_run0_eq : (box27686_6_gram631_right.bind (run row27686Orientation.signs 3 0x61a575a1a941)) = box27686_6_gram639_run0 := by decide +kernel

private theorem box27686_6_gram639_run : box27686_6_gram631_right.bind (run row27686Orientation.signs 3 0x61a575a1a941) = box27686_6_gram639_run0 :=
  box27686_6_gram639_run0_eq

private def box27686_6_gram639_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram639_run0 0 0 3 7 (23933542475792) false).map Grid.toRows)
private def box27686_6_gram639_left : Option (Grid 12) := box27686_6_gram639_leftRows.map Grid.ofRows
private theorem box27686_6_gram639_left_eq : splitChild? row27686Orientation.signs box27686_6_gram639_run0 0 0 3 7 (23933542475792) false = box27686_6_gram639_left := by decide +kernel

private def box27686_6_gram639_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram639_run0 0 0 3 7 (23933542475792) true).map Grid.toRows)
private def box27686_6_gram639_right : Option (Grid 12) := box27686_6_gram639_rightRows.map Grid.ofRows
private theorem box27686_6_gram639_right_eq : splitChild? row27686Orientation.signs box27686_6_gram639_run0 0 0 3 7 (23933542475792) true = box27686_6_gram639_right := by decide +kernel

private def box27686_6_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram639_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210217332102173213032707031))).map Grid.toRows)
private def box27686_6_gram640_run0 : Option (Grid 12) := box27686_6_gram640_run0Rows.map Grid.ofRows
private theorem box27686_6_gram640_run0_eq : (box27686_6_gram639_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210217332102173213032707031)) = box27686_6_gram640_run0 := by decide +kernel

private theorem box27686_6_gram640_run : box27686_6_gram639_left.bind (run row27686Orientation.signs 15 0x217321303210217321303210217321303210217332102173213032707031) = box27686_6_gram640_run0 :=
  box27686_6_gram640_run0_eq

private def box27686_6_gram640_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram640_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram640_left : Option (Grid 12) := box27686_6_gram640_leftRows.map Grid.ofRows
private theorem box27686_6_gram640_left_eq : splitChild? row27686Orientation.signs box27686_6_gram640_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram640_left := by decide +kernel

private def box27686_6_gram640_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram640_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram640_right : Option (Grid 12) := box27686_6_gram640_rightRows.map Grid.ofRows
private theorem box27686_6_gram640_right_eq : splitChild? row27686Orientation.signs box27686_6_gram640_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram640_right := by decide +kernel

private def box27686_6_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram640_left.bind (run row27686Orientation.signs 32 0x76a3a6937693a9839683a382637276918261a94086b996b898b6862186b9987382738741984084938471984084a787939671984084a761a5879376a2a621984084a761a58793a621984084a761a58793a621984084a761a5879384938073a6536352809198719740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031))).map Grid.toRows)
private def box27686_6_gram641_run0 : Option (Grid 12) := box27686_6_gram641_run0Rows.map Grid.ofRows
private theorem box27686_6_gram641_run0_eq : (box27686_6_gram640_left.bind (run row27686Orientation.signs 32 0x76a3a6937693a9839683a382637276918261a94086b996b898b6862186b9987382738741984084938471984084a787939671984084a761a5879376a2a621984084a761a58793a621984084a761a58793a621984084a761a5879384938073a6536352809198719740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031)) = box27686_6_gram641_run0 := by decide +kernel

private def box27686_6_gram641_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram641_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693a9839683a382637276918261a94086b996b898b6862186b9987382738741984084938471984084a787939671984084a761a5879376a2a621984084a761a58793a621984084a761a5))).map Grid.toRows)
private def box27686_6_gram641_run32 : Option (Grid 12) := box27686_6_gram641_run32Rows.map Grid.ofRows
private theorem box27686_6_gram641_run32_eq : (box27686_6_gram641_run0.bind (run row27686Orientation.signs 32 0x76a3a6937693a9839683a382637276918261a94086b996b898b6862186b9987382738741984084938471984084a787939671984084a761a5879376a2a621984084a761a58793a621984084a761a5)) = box27686_6_gram641_run32 := by decide +kernel

private def box27686_6_gram641_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram641_run32.bind (run row27686Orientation.signs 7 0x76a3a6937693a9839683a3826372))).map Grid.toRows)
private def box27686_6_gram641_run64 : Option (Grid 12) := box27686_6_gram641_run64Rows.map Grid.ofRows
private theorem box27686_6_gram641_run64_eq : (box27686_6_gram641_run32.bind (run row27686Orientation.signs 7 0x76a3a6937693a9839683a3826372)) = box27686_6_gram641_run64 := by decide +kernel

private theorem box27686_6_gram641_run : box27686_6_gram640_left.bind (run row27686Orientation.signs 71 0x76a3a6937693a9839683a382637276918261a94086b996b898b6862186b9987382738741984084938471984084a787939671984084a761a5879376a2a621984084a761a58793a621984084a761a58793a621984084a761a5879384938073a6536352809198719740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031) = box27686_6_gram641_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x76a3a6937693a9839683a382637276918261a94086b996b898b6862186b9987382738741984084938471984084a787939671984084a761a5879376a2a621984084a761a58793a621984084a761a58793a621984084a761a5879384938073a6536352809198719740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031 box27686_6_gram641_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x76a3a6937693a9839683a382637276918261a94086b996b898b6862186b9987382738741984084938471984084a787939671984084a761a5879376a2a621984084a761a58793a621984084a761a5 box27686_6_gram641_run32_eq (box27686_6_gram641_run64_eq))

def box27686_6_gram641 : Tree 12 := .close 71 0x76a3a6937693a9839683a382637276918261a94086b996b898b6862186b9987382738741984084938471984084a787939671984084a761a5879376a2a621984084a761a58793a621984084a761a58793a621984084a761a5879384938073a6536352809198719740914087a3a27352732173a07363725371a341973140313270914375a1a471a371637143717031
private theorem box27686_6_gram641_checked : box27686_6_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram640_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram641_run (by decide +kernel)

private def box27686_6_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram640_right.bind (run row27686Orientation.signs 32 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051a62186217621321098b661a5a2738273217350739671a621862176219840321061a575a38493a27382732173807376a297419731a621984091402130321084a761a587a38493a273217380739853a65395436352a3415031403121306320321087a3527321739143607287a175a18571a4715471a37153714371703121303210))).map Grid.toRows)
private def box27686_6_gram642_run0 : Option (Grid 12) := box27686_6_gram642_run0Rows.map Grid.ofRows
private theorem box27686_6_gram642_run0_eq : (box27686_6_gram640_right.bind (run row27686Orientation.signs 32 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051a62186217621321098b661a5a2738273217350739671a621862176219840321061a575a38493a27382732173807376a297419731a621984091402130321084a761a587a38493a273217380739853a65395436352a3415031403121306320321087a3527321739143607287a175a18571a4715471a37153714371703121303210)) = box27686_6_gram642_run0 := by decide +kernel

private def box27686_6_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram642_run0.bind (run row27686Orientation.signs 32 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051a62186217621321098b661a5a2738273217350739671a621862176219840321061a575a38493a27382732173807376a297419731a621984091402130321084a7))).map Grid.toRows)
private def box27686_6_gram642_run32 : Option (Grid 12) := box27686_6_gram642_run32Rows.map Grid.ofRows
private theorem box27686_6_gram642_run32_eq : (box27686_6_gram642_run0.bind (run row27686Orientation.signs 32 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051a62186217621321098b661a5a2738273217350739671a621862176219840321061a575a38493a27382732173807376a297419731a621984091402130321084a7)) = box27686_6_gram642_run32 := by decide +kernel

private def box27686_6_gram642_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram642_run32.bind (run row27686Orientation.signs 32 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051))).map Grid.toRows)
private def box27686_6_gram642_run64 : Option (Grid 12) := box27686_6_gram642_run64Rows.map Grid.ofRows
private theorem box27686_6_gram642_run64_eq : (box27686_6_gram642_run32.bind (run row27686Orientation.signs 32 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051)) = box27686_6_gram642_run64 := by decide +kernel

private def box27686_6_gram642_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram642_run64.bind (run row27686Orientation.signs 28 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9))).map Grid.toRows)
private def box27686_6_gram642_run96 : Option (Grid 12) := box27686_6_gram642_run96Rows.map Grid.ofRows
private theorem box27686_6_gram642_run96_eq : (box27686_6_gram642_run64.bind (run row27686Orientation.signs 28 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9)) = box27686_6_gram642_run96 := by decide +kernel

private theorem box27686_6_gram642_run : box27686_6_gram640_right.bind (run row27686Orientation.signs 124 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051a62186217621321098b661a5a2738273217350739671a621862176219840321061a575a38493a27382732173807376a297419731a621984091402130321084a761a587a38493a273217380739853a65395436352a3415031403121306320321087a3527321739143607287a175a18571a4715471a37153714371703121303210) = box27686_6_gram642_run96 :=
  run_from_eq row27686Orientation.signs 32 92 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051a62186217621321098b661a5a2738273217350739671a621862176219840321061a575a38493a27382732173807376a297419731a621984091402130321084a761a587a38493a273217380739853a65395436352a3415031403121306320321087a3527321739143607287a175a18571a4715471a37153714371703121303210 box27686_6_gram642_run0_eq (run_from_eq row27686Orientation.signs 32 60 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051a62186217621321098b661a5a2738273217350739671a621862176219840321061a575a38493a27382732173807376a297419731a621984091402130321084a7 box27686_6_gram642_run32_eq (run_from_eq row27686Orientation.signs 32 28 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051 box27686_6_gram642_run64_eq (box27686_6_gram642_run96_eq)))

def box27686_6_gram642 : Tree 12 := .close 124 0x9265957497a396a392a352a3a983a673a27375635263a653a3829562763296715471537182619741973176216321a9409140321086b963b9b39898b661a575a392a390a3a983a273827352732173a073a38296718261a62186217621a9409840321086b998b661a5a273827321738091967153718261a051a62186217621321098b661a5a2738273217350739671a621862176219840321061a575a38493a27382732173807376a297419731a621984091402130321084a761a587a38493a273217380739853a65395436352a3415031403121306320321087a3527321739143607287a175a18571a4715471a37153714371703121303210
private theorem box27686_6_gram642_checked : box27686_6_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram640_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram642_run (by decide +kernel)

def box27686_6_gram640 : Tree 12 := .split 15 0x217321303210217321303210217321303210217332102173213032707031 1 7 (-75657216299185) box27686_6_gram641 box27686_6_gram642
private theorem box27686_6_gram640_checked : box27686_6_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram639_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram640_run box27686_6_gram640_left_eq box27686_6_gram640_right_eq box27686_6_gram641_checked box27686_6_gram642_checked

private def box27686_6_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram639_right.bind (run row27686Orientation.signs 2 0x87a3a341))).map Grid.toRows)
private def box27686_6_gram643_run0 : Option (Grid 12) := box27686_6_gram643_run0Rows.map Grid.ofRows
private theorem box27686_6_gram643_run0_eq : (box27686_6_gram639_right.bind (run row27686Orientation.signs 2 0x87a3a341)) = box27686_6_gram643_run0 := by decide +kernel

private theorem box27686_6_gram643_run : box27686_6_gram639_right.bind (run row27686Orientation.signs 2 0x87a3a341) = box27686_6_gram643_run0 :=
  box27686_6_gram643_run0_eq

private def box27686_6_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram643_run0 0 0 1 7 (-75657216299185) false).map Grid.toRows)
private def box27686_6_gram643_left : Option (Grid 12) := box27686_6_gram643_leftRows.map Grid.ofRows
private theorem box27686_6_gram643_left_eq : splitChild? row27686Orientation.signs box27686_6_gram643_run0 0 0 1 7 (-75657216299185) false = box27686_6_gram643_left := by decide +kernel

private def box27686_6_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram643_run0 0 0 1 7 (-75657216299185) true).map Grid.toRows)
private def box27686_6_gram643_right : Option (Grid 12) := box27686_6_gram643_rightRows.map Grid.ofRows
private theorem box27686_6_gram643_right_eq : splitChild? row27686Orientation.signs box27686_6_gram643_run0 0 0 1 7 (-75657216299185) true = box27686_6_gram643_right := by decide +kernel

private def box27686_6_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram643_left.bind (run row27686Orientation.signs 31 0x8793984084a7879384939840974084a787a38493a2732173807350738091a3419731503140313270a940981087a3a07380739143a471a371537143717031))).map Grid.toRows)
private def box27686_6_gram644_run0 : Option (Grid 12) := box27686_6_gram644_run0Rows.map Grid.ofRows
private theorem box27686_6_gram644_run0_eq : (box27686_6_gram643_left.bind (run row27686Orientation.signs 31 0x8793984084a7879384939840974084a787a38493a2732173807350738091a3419731503140313270a940981087a3a07380739143a471a371537143717031)) = box27686_6_gram644_run0 := by decide +kernel

private theorem box27686_6_gram644_run : box27686_6_gram643_left.bind (run row27686Orientation.signs 31 0x8793984084a7879384939840974084a787a38493a2732173807350738091a3419731503140313270a940981087a3a07380739143a471a371537143717031) = box27686_6_gram644_run0 :=
  box27686_6_gram644_run0_eq

private def box27686_6_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram644_run0 0 0 1 10 (146251957670235) false).map Grid.toRows)
private def box27686_6_gram644_left : Option (Grid 12) := box27686_6_gram644_leftRows.map Grid.ofRows
private theorem box27686_6_gram644_left_eq : splitChild? row27686Orientation.signs box27686_6_gram644_run0 0 0 1 10 (146251957670235) false = box27686_6_gram644_left := by decide +kernel

private def box27686_6_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_6_gram644_run0 0 0 1 10 (146251957670235) true).map Grid.toRows)
private def box27686_6_gram644_right : Option (Grid 12) := box27686_6_gram644_rightRows.map Grid.ofRows
private theorem box27686_6_gram644_right_eq : splitChild? row27686Orientation.signs box27686_6_gram644_run0 0 0 1 10 (146251957670235) true = box27686_6_gram644_right := by decide +kernel

private def box27686_6_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram644_left.bind (run row27686Orientation.signs 32 0x826186b996b886a561a598a385738273817396725371a341a62192a0a490a940984084a761a587a392a390a380a3a983a273a07376a275a1a471a371a051a341a621))).map Grid.toRows)
private def box27686_6_gram645_run0 : Option (Grid 12) := box27686_6_gram645_run0Rows.map Grid.ofRows
private theorem box27686_6_gram645_run0_eq : (box27686_6_gram644_left.bind (run row27686Orientation.signs 32 0x826186b996b886a561a598a385738273817396725371a341a62192a0a490a940984084a761a587a392a390a380a3a983a273a07376a275a1a471a371a051a341a621)) = box27686_6_gram645_run0 := by decide +kernel

private def box27686_6_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram645_run0.bind (run row27686Orientation.signs 1 0x8261))).map Grid.toRows)
private def box27686_6_gram645_run32 : Option (Grid 12) := box27686_6_gram645_run32Rows.map Grid.ofRows
private theorem box27686_6_gram645_run32_eq : (box27686_6_gram645_run0.bind (run row27686Orientation.signs 1 0x8261)) = box27686_6_gram645_run32 := by decide +kernel

private theorem box27686_6_gram645_run : box27686_6_gram644_left.bind (run row27686Orientation.signs 33 0x826186b996b886a561a598a385738273817396725371a341a62192a0a490a940984084a761a587a392a390a380a3a983a273a07376a275a1a471a371a051a341a621) = box27686_6_gram645_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0x826186b996b886a561a598a385738273817396725371a341a62192a0a490a940984084a761a587a392a390a380a3a983a273a07376a275a1a471a371a051a341a621 box27686_6_gram645_run0_eq (box27686_6_gram645_run32_eq)

def box27686_6_gram645 : Tree 12 := .close 33 0x826186b996b886a561a598a385738273817396725371a341a62192a0a490a940984084a761a587a392a390a380a3a983a273a07376a275a1a471a371a051a341a621
private theorem box27686_6_gram645_checked : box27686_6_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram644_left = true :=
  Tree.checkToFrom_close_eq box27686_6_gram645_run (by decide +kernel)

private def box27686_6_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram644_right.bind (run row27686Orientation.signs 32 0x409696a564a5a695a9656094a693637260729562769196719571a6516451762192a032a0a940974096b861a592a390a39873a2735273217376929671a0515031a621862192a032a0a9409740914061a597a387a392a390a3a983a2738273217354715371a341a62132a061a5a67587a3a273a07375a1a471a051a341))).map Grid.toRows)
private def box27686_6_gram646_run0 : Option (Grid 12) := box27686_6_gram646_run0Rows.map Grid.ofRows
private theorem box27686_6_gram646_run0_eq : (box27686_6_gram644_right.bind (run row27686Orientation.signs 32 0x409696a564a5a695a9656094a693637260729562769196719571a6516451762192a032a0a940974096b861a592a390a39873a2735273217376929671a0515031a621862192a032a0a9409740914061a597a387a392a390a3a983a2738273217354715371a341a62132a061a5a67587a3a273a07375a1a471a051a341)) = box27686_6_gram646_run0 := by decide +kernel

private def box27686_6_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram646_run0.bind (run row27686Orientation.signs 30 0x409696a564a5a695a9656094a693637260729562769196719571a6516451762192a032a0a940974096b861a592a390a39873a2735273217376929671))).map Grid.toRows)
private def box27686_6_gram646_run32 : Option (Grid 12) := box27686_6_gram646_run32Rows.map Grid.ofRows
private theorem box27686_6_gram646_run32_eq : (box27686_6_gram646_run0.bind (run row27686Orientation.signs 30 0x409696a564a5a695a9656094a693637260729562769196719571a6516451762192a032a0a940974096b861a592a390a39873a2735273217376929671)) = box27686_6_gram646_run32 := by decide +kernel

private theorem box27686_6_gram646_run : box27686_6_gram644_right.bind (run row27686Orientation.signs 62 0x409696a564a5a695a9656094a693637260729562769196719571a6516451762192a032a0a940974096b861a592a390a39873a2735273217376929671a0515031a621862192a032a0a9409740914061a597a387a392a390a3a983a2738273217354715371a341a62132a061a5a67587a3a273a07375a1a471a051a341) = box27686_6_gram646_run32 :=
  run_from_eq row27686Orientation.signs 32 30 0x409696a564a5a695a9656094a693637260729562769196719571a6516451762192a032a0a940974096b861a592a390a39873a2735273217376929671a0515031a621862192a032a0a9409740914061a597a387a392a390a3a983a2738273217354715371a341a62132a061a5a67587a3a273a07375a1a471a051a341 box27686_6_gram646_run0_eq (box27686_6_gram646_run32_eq)

def box27686_6_gram646 : Tree 12 := .close 62 0x409696a564a5a695a9656094a693637260729562769196719571a6516451762192a032a0a940974096b861a592a390a39873a2735273217376929671a0515031a621862192a032a0a9409740914061a597a387a392a390a3a983a2738273217354715371a341a62132a061a5a67587a3a273a07375a1a471a051a341
private theorem box27686_6_gram646_checked : box27686_6_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram644_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram646_run (by decide +kernel)

def box27686_6_gram644 : Tree 12 := .split 31 0x8793984084a7879384939840974084a787a38493a2732173807350738091a3419731503140313270a940981087a3a07380739143a471a371537143717031 1 10 (146251957670235) box27686_6_gram645 box27686_6_gram646
private theorem box27686_6_gram644_checked : box27686_6_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram643_left = true :=
  Tree.checkToFrom_split_eq box27686_6_gram644_run box27686_6_gram644_left_eq box27686_6_gram644_right_eq box27686_6_gram645_checked box27686_6_gram646_checked

private def box27686_6_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram643_right.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732809196718261a6218621321086b998b661a5a27321739671a62186217621321061a5a27382732173a621321061a58493a273217376a2a6219840321061a5849321738073a653635253719741973198409140321084a787a38493a2735273217380736372a3414031327098539543914387a175a18571a4715471a37143717031))).map Grid.toRows)
private def box27686_6_gram647_run0 : Option (Grid 12) := box27686_6_gram647_run0Rows.map Grid.ofRows
private theorem box27686_6_gram647_run0_eq : (box27686_6_gram643_right.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732809196718261a6218621321086b998b661a5a27321739671a62186217621321061a5a27382732173a621321061a58493a273217376a2a6219840321061a5849321738073a653635253719741973198409140321084a787a38493a2735273217380736372a3414031327098539543914387a175a18571a4715471a37143717031)) = box27686_6_gram647_run0 := by decide +kernel

private def box27686_6_gram647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram647_run0.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732809196718261a6218621321086b998b661a5a27321739671a62186217621321061a5a27382732173a621321061a58493a273217376a2a6219840321061a58493))).map Grid.toRows)
private def box27686_6_gram647_run32 : Option (Grid 12) := box27686_6_gram647_run32Rows.map Grid.ofRows
private theorem box27686_6_gram647_run32_eq : (box27686_6_gram647_run0.bind (run row27686Orientation.signs 32 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732809196718261a6218621321086b998b661a5a27321739671a62186217621321061a5a27382732173a621321061a58493a273217376a2a6219840321061a58493)) = box27686_6_gram647_run32 := by decide +kernel

private def box27686_6_gram647_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_6_gram647_run32.bind (run row27686Orientation.signs 17 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732))).map Grid.toRows)
private def box27686_6_gram647_run64 : Option (Grid 12) := box27686_6_gram647_run64Rows.map Grid.ofRows
private theorem box27686_6_gram647_run64_eq : (box27686_6_gram647_run32.bind (run row27686Orientation.signs 17 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732)) = box27686_6_gram647_run64 := by decide +kernel

private theorem box27686_6_gram647_run : box27686_6_gram643_right.bind (run row27686Orientation.signs 81 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732809196718261a6218621321086b998b661a5a27321739671a62186217621321061a5a27382732173a621321061a58493a273217376a2a6219840321061a5849321738073a653635253719741973198409140321084a787a38493a2735273217380736372a3414031327098539543914387a175a18571a4715471a37143717031) = box27686_6_gram647_run64 :=
  run_from_eq row27686Orientation.signs 32 49 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732809196718261a6218621321086b998b661a5a27321739671a62186217621321061a5a27382732173a621321061a58493a273217376a2a6219840321061a5849321738073a653635253719741973198409140321084a787a38493a2735273217380736372a3414031327098539543914387a175a18571a4715471a37143717031 box27686_6_gram647_run0_eq (run_from_eq row27686Orientation.signs 32 17 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732809196718261a6218621321086b998b661a5a27321739671a62186217621321061a5a27382732173a621321061a58493a273217376a2a6219840321061a58493 box27686_6_gram647_run32_eq (box27686_6_gram647_run64_eq))

def box27686_6_gram647 : Tree 12 := .close 81 0x976196b898b661a59671a62186217621984086b984a798b661a5a273827321738732809196718261a6218621321086b998b661a5a27321739671a62186217621321061a5a27382732173a621321061a58493a273217376a2a6219840321061a5849321738073a653635253719741973198409140321084a787a38493a2735273217380736372a3414031327098539543914387a175a18571a4715471a37143717031
private theorem box27686_6_gram647_checked : box27686_6_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram643_right = true :=
  Tree.checkToFrom_close_eq box27686_6_gram647_run (by decide +kernel)

def box27686_6_gram643 : Tree 12 := .split 2 0x87a3a341 1 7 (-75657216299185) box27686_6_gram644 box27686_6_gram647
private theorem box27686_6_gram643_checked : box27686_6_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram639_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram643_run box27686_6_gram643_left_eq box27686_6_gram643_right_eq box27686_6_gram644_checked box27686_6_gram647_checked

def box27686_6_gram639 : Tree 12 := .split 3 0x61a575a1a941 3 7 (23933542475792) box27686_6_gram640 box27686_6_gram643
private theorem box27686_6_gram639_checked : box27686_6_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram631_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram639_run box27686_6_gram639_left_eq box27686_6_gram639_right_eq box27686_6_gram640_checked box27686_6_gram643_checked

def box27686_6_gram631 : Tree 12 := .split 7 0x92304371954143a7a4715471a371 1 10 (134486167441727) box27686_6_gram632 box27686_6_gram639
theorem box27686_6_gram631_checked : box27686_6_gram631.checkToFrom row27686Orientation.signs (fun _ => false) box27686_6_gram609_right = true :=
  Tree.checkToFrom_split_eq box27686_6_gram631_run box27686_6_gram631_left_eq box27686_6_gram631_right_eq box27686_6_gram632_checked box27686_6_gram639_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
