module

meta import Mathlib.Tactic.Eval
meta import LinePackings.Geometry.Gram.RankThreeCheckpoints
meta import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

public import LinePackings.Certificates.Direct.Order12StressFaces.Part118.Row27686Box04.Bounds

/-! # Gram checks for row 27686 on coherence interval 4

-/

@[expose] public section
namespace LinePackings.DirectSubgraphs.Order12StressFaces
open Census Census.PackedDisk RankThreeGram


set_option maxHeartbeats 2000000
set_option maxRecDepth 32000
private theorem box27686_4_gram632_run : box27686_4_gram631_left.bind (run row27686Orientation.signs 0 0x0) = box27686_4_gram631_left :=
  run_from_zero row27686Orientation.signs 0 box27686_4_gram631_left

private def box27686_4_gram632_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram631_left 0 0 1 7 (-86612758542121) false).map Grid.toRows)
private def box27686_4_gram632_left : Option (Grid 12) := box27686_4_gram632_leftRows.map Grid.ofRows
private theorem box27686_4_gram632_left_eq : splitChild? row27686Orientation.signs box27686_4_gram631_left 0 0 1 7 (-86612758542121) false = box27686_4_gram632_left := by decide +kernel

private def box27686_4_gram632_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram631_left 0 0 1 7 (-86612758542121) true).map Grid.toRows)
private def box27686_4_gram632_right : Option (Grid 12) := box27686_4_gram632_rightRows.map Grid.ofRows
private theorem box27686_4_gram632_right_eq : splitChild? row27686Orientation.signs box27686_4_gram631_left 0 0 1 7 (-86612758542121) true = box27686_4_gram632_right := by decide +kernel

private def box27686_4_gram633_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram632_left.bind (run row27686Orientation.signs 3 0xa93191434371))).map Grid.toRows)
private def box27686_4_gram633_run0 : Option (Grid 12) := box27686_4_gram633_run0Rows.map Grid.ofRows
private theorem box27686_4_gram633_run0_eq : (box27686_4_gram632_left.bind (run row27686Orientation.signs 3 0xa93191434371)) = box27686_4_gram633_run0 := by decide +kernel

private theorem box27686_4_gram633_run : box27686_4_gram632_left.bind (run row27686Orientation.signs 3 0xa93191434371) = box27686_4_gram633_run0 :=
  box27686_4_gram633_run0_eq

private def box27686_4_gram633_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram633_run0 0 0 1 10 (181091730033100) false).map Grid.toRows)
private def box27686_4_gram633_left : Option (Grid 12) := box27686_4_gram633_leftRows.map Grid.ofRows
private theorem box27686_4_gram633_left_eq : splitChild? row27686Orientation.signs box27686_4_gram633_run0 0 0 1 10 (181091730033100) false = box27686_4_gram633_left := by decide +kernel

private def box27686_4_gram633_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram633_run0 0 0 1 10 (181091730033100) true).map Grid.toRows)
private def box27686_4_gram633_right : Option (Grid 12) := box27686_4_gram633_rightRows.map Grid.ofRows
private theorem box27686_4_gram633_right_eq : splitChild? row27686Orientation.signs box27686_4_gram633_run0 0 0 1 10 (181091730033100) true = box27686_4_gram633_right := by decide +kernel

private def box27686_4_gram634_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram633_left.bind (run row27686Orientation.signs 1 0xa471))).map Grid.toRows)
private def box27686_4_gram634_run0 : Option (Grid 12) := box27686_4_gram634_run0Rows.map Grid.ofRows
private theorem box27686_4_gram634_run0_eq : (box27686_4_gram633_left.bind (run row27686Orientation.signs 1 0xa471)) = box27686_4_gram634_run0 := by decide +kernel

private theorem box27686_4_gram634_run : box27686_4_gram633_left.bind (run row27686Orientation.signs 1 0xa471) = box27686_4_gram634_run0 :=
  box27686_4_gram634_run0_eq

private def box27686_4_gram634_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram634_run0 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram634_left : Option (Grid 12) := box27686_4_gram634_leftRows.map Grid.ofRows
private theorem box27686_4_gram634_left_eq : splitChild? row27686Orientation.signs box27686_4_gram634_run0 0 0 3 7 (23158956529644) false = box27686_4_gram634_left := by decide +kernel

private def box27686_4_gram634_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram634_run0 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram634_right : Option (Grid 12) := box27686_4_gram634_rightRows.map Grid.ofRows
private theorem box27686_4_gram634_right_eq : splitChild? row27686Orientation.signs box27686_4_gram634_run0 0 0 3 7 (23158956529644) true = box27686_4_gram634_right := by decide +kernel

private def box27686_4_gram635_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram634_left.bind (run row27686Orientation.signs 3 0x75a387a3a341))).map Grid.toRows)
private def box27686_4_gram635_run0 : Option (Grid 12) := box27686_4_gram635_run0Rows.map Grid.ofRows
private theorem box27686_4_gram635_run0_eq : (box27686_4_gram634_left.bind (run row27686Orientation.signs 3 0x75a387a3a341)) = box27686_4_gram635_run0 := by decide +kernel

private theorem box27686_4_gram635_run : box27686_4_gram634_left.bind (run row27686Orientation.signs 3 0x75a387a3a341) = box27686_4_gram635_run0 :=
  box27686_4_gram635_run0_eq

private def box27686_4_gram635_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram635_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram635_left : Option (Grid 12) := box27686_4_gram635_leftRows.map Grid.ofRows
private theorem box27686_4_gram635_left_eq : splitChild? row27686Orientation.signs box27686_4_gram635_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram635_left := by decide +kernel

private def box27686_4_gram635_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram635_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram635_right : Option (Grid 12) := box27686_4_gram635_rightRows.map Grid.ofRows
private theorem box27686_4_gram635_right_eq : splitChild? row27686Orientation.signs box27686_4_gram635_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram635_right := by decide +kernel

private def box27686_4_gram636_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram635_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b762b562ba3252b6b265b2a3b783b57352735371b398b79475a38793b78397839873974087a38793a273a341403132709740981080739143a4715371437197417031))).map Grid.toRows)
private def box27686_4_gram636_run0 : Option (Grid 12) := box27686_4_gram636_run0Rows.map Grid.ofRows
private theorem box27686_4_gram636_run0_eq : (box27686_4_gram635_left.bind (run row27686Orientation.signs 32 0x52b6b2a3b573b762b562ba3252b6b265b2a3b783b57352735371b398b79475a38793b78397839873974087a38793a273a341403132709740981080739143a4715371437197417031)) = box27686_4_gram636_run0 := by decide +kernel

private def box27686_4_gram636_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram636_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573b762))).map Grid.toRows)
private def box27686_4_gram636_run32 : Option (Grid 12) := box27686_4_gram636_run32Rows.map Grid.ofRows
private theorem box27686_4_gram636_run32_eq : (box27686_4_gram636_run0.bind (run row27686Orientation.signs 4 0x52b6b2a3b573b762)) = box27686_4_gram636_run32 := by decide +kernel

private theorem box27686_4_gram636_run : box27686_4_gram635_left.bind (run row27686Orientation.signs 36 0x52b6b2a3b573b762b562ba3252b6b265b2a3b783b57352735371b398b79475a38793b78397839873974087a38793a273a341403132709740981080739143a4715371437197417031) = box27686_4_gram636_run32 :=
  run_from_eq row27686Orientation.signs 32 4 0x52b6b2a3b573b762b562ba3252b6b265b2a3b783b57352735371b398b79475a38793b78397839873974087a38793a273a341403132709740981080739143a4715371437197417031 box27686_4_gram636_run0_eq (box27686_4_gram636_run32_eq)

def box27686_4_gram636 : Tree 12 := .close 36 0x52b6b2a3b573b762b562ba3252b6b265b2a3b783b57352735371b398b79475a38793b78397839873974087a38793a273a341403132709740981080739143a4715371437197417031
private theorem box27686_4_gram636_checked : box27686_4_gram636.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram635_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram636_run (by decide +kernel)

private def box27686_4_gram637_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram635_right.bind (run row27686Orientation.signs 32 0x76909760762060a996b898b66072769196718621a94086b996b861a576a29671a651a621862161a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a07380736372809184715371a34197314031327084a775a384939143a471a371537143717031))).map Grid.toRows)
private def box27686_4_gram637_run0 : Option (Grid 12) := box27686_4_gram637_run0Rows.map Grid.ofRows
private theorem box27686_4_gram637_run0_eq : (box27686_4_gram635_right.bind (run row27686Orientation.signs 32 0x76909760762060a996b898b66072769196718621a94086b996b861a576a29671a651a621862161a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a07380736372809184715371a34197314031327084a775a384939143a471a371537143717031)) = box27686_4_gram637_run0 := by decide +kernel

private def box27686_4_gram637_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram637_run0.bind (run row27686Orientation.signs 26 0x76909760762060a996b898b66072769196718621a94086b996b861a576a29671a651a621862161a5827376a2a62161a5a6758793))).map Grid.toRows)
private def box27686_4_gram637_run32 : Option (Grid 12) := box27686_4_gram637_run32Rows.map Grid.ofRows
private theorem box27686_4_gram637_run32_eq : (box27686_4_gram637_run0.bind (run row27686Orientation.signs 26 0x76909760762060a996b898b66072769196718621a94086b996b861a576a29671a651a621862161a5827376a2a62161a5a6758793)) = box27686_4_gram637_run32 := by decide +kernel

private theorem box27686_4_gram637_run : box27686_4_gram635_right.bind (run row27686Orientation.signs 58 0x76909760762060a996b898b66072769196718621a94086b996b861a576a29671a651a621862161a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a07380736372809184715371a34197314031327084a775a384939143a471a371537143717031) = box27686_4_gram637_run32 :=
  run_from_eq row27686Orientation.signs 32 26 0x76909760762060a996b898b66072769196718621a94086b996b861a576a29671a651a621862161a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a07380736372809184715371a34197314031327084a775a384939143a471a371537143717031 box27686_4_gram637_run0_eq (box27686_4_gram637_run32_eq)

def box27686_4_gram637 : Tree 12 := .close 58 0x76909760762060a996b898b66072769196718621a94086b996b861a576a29671a651a621862161a5827376a2a62161a5a675879397839873a6536352537198409740914087a375a3a27352732173a07380736372809184715371a34197314031327084a775a384939143a471a371537143717031
private theorem box27686_4_gram637_checked : box27686_4_gram637.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram635_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram637_run (by decide +kernel)

def box27686_4_gram635 : Tree 12 := .split 3 0x75a387a3a341 1 7 (-98422629978494) box27686_4_gram636 box27686_4_gram637
private theorem box27686_4_gram635_checked : box27686_4_gram635.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram634_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram635_run box27686_4_gram635_left_eq box27686_4_gram635_right_eq box27686_4_gram636_checked box27686_4_gram637_checked

private def box27686_4_gram638_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram634_right.bind (run row27686Orientation.signs 9 0x97a387a375a3a3414031a940a07343717031))).map Grid.toRows)
private def box27686_4_gram638_run0 : Option (Grid 12) := box27686_4_gram638_run0Rows.map Grid.ofRows
private theorem box27686_4_gram638_run0_eq : (box27686_4_gram634_right.bind (run row27686Orientation.signs 9 0x97a387a375a3a3414031a940a07343717031)) = box27686_4_gram638_run0 := by decide +kernel

private theorem box27686_4_gram638_run : box27686_4_gram634_right.bind (run row27686Orientation.signs 9 0x97a387a375a3a3414031a940a07343717031) = box27686_4_gram638_run0 :=
  box27686_4_gram638_run0_eq

private def box27686_4_gram638_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram638_run0 0 0 1 7 (-98422629978494) false).map Grid.toRows)
private def box27686_4_gram638_left : Option (Grid 12) := box27686_4_gram638_leftRows.map Grid.ofRows
private theorem box27686_4_gram638_left_eq : splitChild? row27686Orientation.signs box27686_4_gram638_run0 0 0 1 7 (-98422629978494) false = box27686_4_gram638_left := by decide +kernel

private def box27686_4_gram638_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram638_run0 0 0 1 7 (-98422629978494) true).map Grid.toRows)
private def box27686_4_gram638_right : Option (Grid 12) := box27686_4_gram638_rightRows.map Grid.ofRows
private theorem box27686_4_gram638_right_eq : splitChild? row27686Orientation.signs box27686_4_gram638_run0 0 0 1 7 (-98422629978494) true = box27686_4_gram638_right := by decide +kernel

private def box27686_4_gram639_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram638_left.bind (run row27686Orientation.signs 32 0xb265b573b253b562b7a852b6b265b2a3ba83b783b5735273b7815371b7a8b39875a38793b193819398739740914087a3a2739073a341403132709740981080739143a471537143717031))).map Grid.toRows)
private def box27686_4_gram639_run0 : Option (Grid 12) := box27686_4_gram639_run0Rows.map Grid.ofRows
private theorem box27686_4_gram639_run0_eq : (box27686_4_gram638_left.bind (run row27686Orientation.signs 32 0xb265b573b253b562b7a852b6b265b2a3ba83b783b5735273b7815371b7a8b39875a38793b193819398739740914087a3a2739073a341403132709740981080739143a471537143717031)) = box27686_4_gram639_run0 := by decide +kernel

private def box27686_4_gram639_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram639_run0.bind (run row27686Orientation.signs 5 0xb265b573b253b562b7a8))).map Grid.toRows)
private def box27686_4_gram639_run32 : Option (Grid 12) := box27686_4_gram639_run32Rows.map Grid.ofRows
private theorem box27686_4_gram639_run32_eq : (box27686_4_gram639_run0.bind (run row27686Orientation.signs 5 0xb265b573b253b562b7a8)) = box27686_4_gram639_run32 := by decide +kernel

private theorem box27686_4_gram639_run : box27686_4_gram638_left.bind (run row27686Orientation.signs 37 0xb265b573b253b562b7a852b6b265b2a3ba83b783b5735273b7815371b7a8b39875a38793b193819398739740914087a3a2739073a341403132709740981080739143a471537143717031) = box27686_4_gram639_run32 :=
  run_from_eq row27686Orientation.signs 32 5 0xb265b573b253b562b7a852b6b265b2a3ba83b783b5735273b7815371b7a8b39875a38793b193819398739740914087a3a2739073a341403132709740981080739143a471537143717031 box27686_4_gram639_run0_eq (box27686_4_gram639_run32_eq)

def box27686_4_gram639 : Tree 12 := .close 37 0xb265b573b253b562b7a852b6b265b2a3ba83b783b5735273b7815371b7a8b39875a38793b193819398739740914087a3a2739073a341403132709740981080739143a471537143717031
private theorem box27686_4_gram639_checked : box27686_4_gram639.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram638_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram639_run (by decide +kernel)

private def box27686_4_gram640_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram638_right.bind (run row27686Orientation.signs 32 0x631063b960a996b8b39898b661a5607276919671a651a0515031a621862186b996b861a576a29671a651a62186219740914061a598738273907376a2a621a940974061a5a67575a3879398739073a65363525371a0519840974087a375a3a273527321738073637284715371a34150314031327084a775a350739143a471a371537143717031))).map Grid.toRows)
private def box27686_4_gram640_run0 : Option (Grid 12) := box27686_4_gram640_run0Rows.map Grid.ofRows
private theorem box27686_4_gram640_run0_eq : (box27686_4_gram638_right.bind (run row27686Orientation.signs 32 0x631063b960a996b8b39898b661a5607276919671a651a0515031a621862186b996b861a576a29671a651a62186219740914061a598738273907376a2a621a940974061a5a67575a3879398739073a65363525371a0519840974087a375a3a273527321738073637284715371a34150314031327084a775a350739143a471a371537143717031)) = box27686_4_gram640_run0 := by decide +kernel

private def box27686_4_gram640_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram640_run0.bind (run row27686Orientation.signs 32 0x631063b960a996b8b39898b661a5607276919671a651a0515031a621862186b996b861a576a29671a651a62186219740914061a598738273907376a2a621a940974061a5a675))).map Grid.toRows)
private def box27686_4_gram640_run32 : Option (Grid 12) := box27686_4_gram640_run32Rows.map Grid.ofRows
private theorem box27686_4_gram640_run32_eq : (box27686_4_gram640_run0.bind (run row27686Orientation.signs 32 0x631063b960a996b8b39898b661a5607276919671a651a0515031a621862186b996b861a576a29671a651a62186219740914061a598738273907376a2a621a940974061a5a675)) = box27686_4_gram640_run32 := by decide +kernel

private def box27686_4_gram640_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram640_run32.bind (run row27686Orientation.signs 3 0x631063b960a9))).map Grid.toRows)
private def box27686_4_gram640_run64 : Option (Grid 12) := box27686_4_gram640_run64Rows.map Grid.ofRows
private theorem box27686_4_gram640_run64_eq : (box27686_4_gram640_run32.bind (run row27686Orientation.signs 3 0x631063b960a9)) = box27686_4_gram640_run64 := by decide +kernel

private theorem box27686_4_gram640_run : box27686_4_gram638_right.bind (run row27686Orientation.signs 67 0x631063b960a996b8b39898b661a5607276919671a651a0515031a621862186b996b861a576a29671a651a62186219740914061a598738273907376a2a621a940974061a5a67575a3879398739073a65363525371a0519840974087a375a3a273527321738073637284715371a34150314031327084a775a350739143a471a371537143717031) = box27686_4_gram640_run64 :=
  run_from_eq row27686Orientation.signs 32 35 0x631063b960a996b8b39898b661a5607276919671a651a0515031a621862186b996b861a576a29671a651a62186219740914061a598738273907376a2a621a940974061a5a67575a3879398739073a65363525371a0519840974087a375a3a273527321738073637284715371a34150314031327084a775a350739143a471a371537143717031 box27686_4_gram640_run0_eq (run_from_eq row27686Orientation.signs 32 3 0x631063b960a996b8b39898b661a5607276919671a651a0515031a621862186b996b861a576a29671a651a62186219740914061a598738273907376a2a621a940974061a5a675 box27686_4_gram640_run32_eq (box27686_4_gram640_run64_eq))

def box27686_4_gram640 : Tree 12 := .close 67 0x631063b960a996b8b39898b661a5607276919671a651a0515031a621862186b996b861a576a29671a651a62186219740914061a598738273907376a2a621a940974061a5a67575a3879398739073a65363525371a0519840974087a375a3a273527321738073637284715371a34150314031327084a775a350739143a471a371537143717031
private theorem box27686_4_gram640_checked : box27686_4_gram640.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram638_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram640_run (by decide +kernel)

def box27686_4_gram638 : Tree 12 := .split 9 0x97a387a375a3a3414031a940a07343717031 1 7 (-98422629978494) box27686_4_gram639 box27686_4_gram640
private theorem box27686_4_gram638_checked : box27686_4_gram638.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram634_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram638_run box27686_4_gram638_left_eq box27686_4_gram638_right_eq box27686_4_gram639_checked box27686_4_gram640_checked

def box27686_4_gram634 : Tree 12 := .split 1 0xa471 3 7 (23158956529644) box27686_4_gram635 box27686_4_gram638
private theorem box27686_4_gram634_checked : box27686_4_gram634.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram633_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram634_run box27686_4_gram634_left_eq box27686_4_gram634_right_eq box27686_4_gram635_checked box27686_4_gram638_checked

private def box27686_4_gram641_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram633_right.bind (run row27686Orientation.signs 1 0xa531))).map Grid.toRows)
private def box27686_4_gram641_run0 : Option (Grid 12) := box27686_4_gram641_run0Rows.map Grid.ofRows
private theorem box27686_4_gram641_run0_eq : (box27686_4_gram633_right.bind (run row27686Orientation.signs 1 0xa531)) = box27686_4_gram641_run0 := by decide +kernel

private theorem box27686_4_gram641_run : box27686_4_gram633_right.bind (run row27686Orientation.signs 1 0xa531) = box27686_4_gram641_run0 :=
  box27686_4_gram641_run0_eq

def box27686_4_gram641 : Tree 12 := .close 1 0xa531
private theorem box27686_4_gram641_checked : box27686_4_gram641.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram633_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram641_run (by decide +kernel)

def box27686_4_gram633 : Tree 12 := .split 3 0xa93191434371 1 10 (181091730033100) box27686_4_gram634 box27686_4_gram641
private theorem box27686_4_gram633_checked : box27686_4_gram633.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram632_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram633_run box27686_4_gram633_left_eq box27686_4_gram633_right_eq box27686_4_gram634_checked box27686_4_gram641_checked

private def box27686_4_gram642_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram632_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a273a051504132a05471403143a775a3a273a341923043a7a4719541a341a931a031327043a7a1739143a072a4715471a37143717031))).map Grid.toRows)
private def box27686_4_gram642_run0 : Option (Grid 12) := box27686_4_gram642_run0Rows.map Grid.ofRows
private theorem box27686_4_gram642_run0_eq : (box27686_4_gram632_right.bind (run row27686Orientation.signs 32 0xa27332a0a27332a0a27332a0a273a051504132a05471403143a775a3a273a341923043a7a4719541a341a931a031327043a7a1739143a072a4715471a37143717031)) = box27686_4_gram642_run0 := by decide +kernel

private def box27686_4_gram642_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram642_run0.bind (run row27686Orientation.signs 1 0xa273))).map Grid.toRows)
private def box27686_4_gram642_run32 : Option (Grid 12) := box27686_4_gram642_run32Rows.map Grid.ofRows
private theorem box27686_4_gram642_run32_eq : (box27686_4_gram642_run0.bind (run row27686Orientation.signs 1 0xa273)) = box27686_4_gram642_run32 := by decide +kernel

private theorem box27686_4_gram642_run : box27686_4_gram632_right.bind (run row27686Orientation.signs 33 0xa27332a0a27332a0a27332a0a273a051504132a05471403143a775a3a273a341923043a7a4719541a341a931a031327043a7a1739143a072a4715471a37143717031) = box27686_4_gram642_run32 :=
  run_from_eq row27686Orientation.signs 32 1 0xa27332a0a27332a0a27332a0a273a051504132a05471403143a775a3a273a341923043a7a4719541a341a931a031327043a7a1739143a072a4715471a37143717031 box27686_4_gram642_run0_eq (box27686_4_gram642_run32_eq)

private def box27686_4_gram642_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram642_run32 0 0 1 10 (177028119177251) false).map Grid.toRows)
private def box27686_4_gram642_left : Option (Grid 12) := box27686_4_gram642_leftRows.map Grid.ofRows
private theorem box27686_4_gram642_left_eq : splitChild? row27686Orientation.signs box27686_4_gram642_run32 0 0 1 10 (177028119177251) false = box27686_4_gram642_left := by decide +kernel

private def box27686_4_gram642_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram642_run32 0 0 1 10 (177028119177251) true).map Grid.toRows)
private def box27686_4_gram642_right : Option (Grid 12) := box27686_4_gram642_rightRows.map Grid.ofRows
private theorem box27686_4_gram642_right_eq : splitChild? row27686Orientation.signs box27686_4_gram642_run32 0 0 1 10 (177028119177251) true = box27686_4_gram642_right := by decide +kernel

private def box27686_4_gram643_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram642_left.bind (run row27686Orientation.signs 9 0x32a0a273a341a03132a087a1a471a051a341))).map Grid.toRows)
private def box27686_4_gram643_run0 : Option (Grid 12) := box27686_4_gram643_run0Rows.map Grid.ofRows
private theorem box27686_4_gram643_run0_eq : (box27686_4_gram642_left.bind (run row27686Orientation.signs 9 0x32a0a273a341a03132a087a1a471a051a341)) = box27686_4_gram643_run0 := by decide +kernel

private theorem box27686_4_gram643_run : box27686_4_gram642_left.bind (run row27686Orientation.signs 9 0x32a0a273a341a03132a087a1a471a051a341) = box27686_4_gram643_run0 :=
  box27686_4_gram643_run0_eq

private def box27686_4_gram643_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram643_run0 0 0 3 7 (23158956529644) false).map Grid.toRows)
private def box27686_4_gram643_left : Option (Grid 12) := box27686_4_gram643_leftRows.map Grid.ofRows
private theorem box27686_4_gram643_left_eq : splitChild? row27686Orientation.signs box27686_4_gram643_run0 0 0 3 7 (23158956529644) false = box27686_4_gram643_left := by decide +kernel

private def box27686_4_gram643_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram643_run0 0 0 3 7 (23158956529644) true).map Grid.toRows)
private def box27686_4_gram643_right : Option (Grid 12) := box27686_4_gram643_rightRows.map Grid.ofRows
private theorem box27686_4_gram643_right_eq : splitChild? row27686Orientation.signs box27686_4_gram643_run0 0 0 3 7 (23158956529644) true = box27686_4_gram643_right := by decide +kernel

private def box27686_4_gram644_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram643_left.bind (run row27686Orientation.signs 32 0x61a5a65161a5a621213061a5a273827382a1a62132a061a5a273217376a24031a62132a09840213043a761a5a67587a375a380a38493a273a65363525371a341a031403132a0984084a743a787a380a3a27352732173637232a0a273a073807343717031))).map Grid.toRows)
private def box27686_4_gram644_run0 : Option (Grid 12) := box27686_4_gram644_run0Rows.map Grid.ofRows
private theorem box27686_4_gram644_run0_eq : (box27686_4_gram643_left.bind (run row27686Orientation.signs 32 0x61a5a65161a5a621213061a5a273827382a1a62132a061a5a273217376a24031a62132a09840213043a761a5a67587a375a380a38493a273a65363525371a341a031403132a0984084a743a787a380a3a27352732173637232a0a273a073807343717031)) = box27686_4_gram644_run0 := by decide +kernel

private def box27686_4_gram644_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram644_run0.bind (run row27686Orientation.signs 18 0x61a5a65161a5a621213061a5a273827382a1a62132a061a5a273217376a24031a62132a0))).map Grid.toRows)
private def box27686_4_gram644_run32 : Option (Grid 12) := box27686_4_gram644_run32Rows.map Grid.ofRows
private theorem box27686_4_gram644_run32_eq : (box27686_4_gram644_run0.bind (run row27686Orientation.signs 18 0x61a5a65161a5a621213061a5a273827382a1a62132a061a5a273217376a24031a62132a0)) = box27686_4_gram644_run32 := by decide +kernel

private theorem box27686_4_gram644_run : box27686_4_gram643_left.bind (run row27686Orientation.signs 50 0x61a5a65161a5a621213061a5a273827382a1a62132a061a5a273217376a24031a62132a09840213043a761a5a67587a375a380a38493a273a65363525371a341a031403132a0984084a743a787a380a3a27352732173637232a0a273a073807343717031) = box27686_4_gram644_run32 :=
  run_from_eq row27686Orientation.signs 32 18 0x61a5a65161a5a621213061a5a273827382a1a62132a061a5a273217376a24031a62132a09840213043a761a5a67587a375a380a38493a273a65363525371a341a031403132a0984084a743a787a380a3a27352732173637232a0a273a073807343717031 box27686_4_gram644_run0_eq (box27686_4_gram644_run32_eq)

private def box27686_4_gram644_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram644_run32 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram644_left : Option (Grid 12) := box27686_4_gram644_leftRows.map Grid.ofRows
private theorem box27686_4_gram644_left_eq : splitChild? row27686Orientation.signs box27686_4_gram644_run32 0 0 1 7 (-74802887105749) false = box27686_4_gram644_left := by decide +kernel

private def box27686_4_gram644_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram644_run32 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram644_right : Option (Grid 12) := box27686_4_gram644_rightRows.map Grid.ofRows
private theorem box27686_4_gram644_right_eq : splitChild? row27686Orientation.signs box27686_4_gram644_run32 0 0 1 7 (-74802887105749) true = box27686_4_gram644_right := by decide +kernel

private def box27686_4_gram645_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram644_left.bind (run row27686Orientation.signs 32 0x76a5a6957695a9659574a693a953975395626352967195715471762192a032a0a9409740914096b861a575a392a390a3a27352732173a073914376a25371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031))).map Grid.toRows)
private def box27686_4_gram645_run0 : Option (Grid 12) := box27686_4_gram645_run0Rows.map Grid.ofRows
private theorem box27686_4_gram645_run0_eq : (box27686_4_gram644_left.bind (run row27686Orientation.signs 32 0x76a5a6957695a9659574a693a953975395626352967195715471762192a032a0a9409740914096b861a575a392a390a3a27352732173a073914376a25371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031)) = box27686_4_gram645_run0 := by decide +kernel

private def box27686_4_gram645_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram645_run0.bind (run row27686Orientation.signs 23 0x76a5a6957695a9659574a693a953975395626352967195715471762192a032a0a9409740914096b861a575a392a3))).map Grid.toRows)
private def box27686_4_gram645_run32 : Option (Grid 12) := box27686_4_gram645_run32Rows.map Grid.ofRows
private theorem box27686_4_gram645_run32_eq : (box27686_4_gram645_run0.bind (run row27686Orientation.signs 23 0x76a5a6957695a9659574a693a953975395626352967195715471762192a032a0a9409740914096b861a575a392a3)) = box27686_4_gram645_run32 := by decide +kernel

private theorem box27686_4_gram645_run : box27686_4_gram644_left.bind (run row27686Orientation.signs 55 0x76a5a6957695a9659574a693a953975395626352967195715471762192a032a0a9409740914096b861a575a392a390a3a27352732173a073914376a25371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031) = box27686_4_gram645_run32 :=
  run_from_eq row27686Orientation.signs 32 23 0x76a5a6957695a9659574a693a953975395626352967195715471762192a032a0a9409740914096b861a575a392a390a3a27352732173a073914376a25371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031 box27686_4_gram645_run0_eq (box27686_4_gram645_run32_eq)

def box27686_4_gram645 : Tree 12 := .close 55 0x76a5a6957695a9659574a693a953975395626352967195715471762192a032a0a9409740914096b861a575a392a390a3a27352732173a073914376a25371a051a341973150314031a621862132a0a940984043a761a575a384932173a07380739143a471847153714371a6517031
private theorem box27686_4_gram645_checked : box27686_4_gram645.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram644_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram645_run (by decide +kernel)

private def box27686_4_gram646_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram644_right.bind (run row27686Orientation.signs 32 0x76919671976197419731914096b898b661a5a67575a390a3a693914363529671974140318621762132a0a940984091402130321043a78273527381732173a0738073914387a1a4718471a3716371537143717031))).map Grid.toRows)
private def box27686_4_gram646_run0 : Option (Grid 12) := box27686_4_gram646_run0Rows.map Grid.ofRows
private theorem box27686_4_gram646_run0_eq : (box27686_4_gram644_right.bind (run row27686Orientation.signs 32 0x76919671976197419731914096b898b661a5a67575a390a3a693914363529671974140318621762132a0a940984091402130321043a78273527381732173a0738073914387a1a4718471a3716371537143717031)) = box27686_4_gram646_run0 := by decide +kernel

private def box27686_4_gram646_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram646_run0.bind (run row27686Orientation.signs 10 0x76919671976197419731914096b898b661a5a675))).map Grid.toRows)
private def box27686_4_gram646_run32 : Option (Grid 12) := box27686_4_gram646_run32Rows.map Grid.ofRows
private theorem box27686_4_gram646_run32_eq : (box27686_4_gram646_run0.bind (run row27686Orientation.signs 10 0x76919671976197419731914096b898b661a5a675)) = box27686_4_gram646_run32 := by decide +kernel

private theorem box27686_4_gram646_run : box27686_4_gram644_right.bind (run row27686Orientation.signs 42 0x76919671976197419731914096b898b661a5a67575a390a3a693914363529671974140318621762132a0a940984091402130321043a78273527381732173a0738073914387a1a4718471a3716371537143717031) = box27686_4_gram646_run32 :=
  run_from_eq row27686Orientation.signs 32 10 0x76919671976197419731914096b898b661a5a67575a390a3a693914363529671974140318621762132a0a940984091402130321043a78273527381732173a0738073914387a1a4718471a3716371537143717031 box27686_4_gram646_run0_eq (box27686_4_gram646_run32_eq)

def box27686_4_gram646 : Tree 12 := .close 42 0x76919671976197419731914096b898b661a5a67575a390a3a693914363529671974140318621762132a0a940984091402130321043a78273527381732173a0738073914387a1a4718471a3716371537143717031
private theorem box27686_4_gram646_checked : box27686_4_gram646.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram644_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram646_run (by decide +kernel)

def box27686_4_gram644 : Tree 12 := .split 50 0x61a5a65161a5a621213061a5a273827382a1a62132a061a5a273217376a24031a62132a09840213043a761a5a67587a375a380a38493a273a65363525371a341a031403132a0984084a743a787a380a3a27352732173637232a0a273a073807343717031 1 7 (-74802887105749) box27686_4_gram645 box27686_4_gram646
private theorem box27686_4_gram644_checked : box27686_4_gram644.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram643_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram644_run box27686_4_gram644_left_eq box27686_4_gram644_right_eq box27686_4_gram645_checked box27686_4_gram646_checked

private def box27686_4_gram647_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram643_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a5a651a62161a5a2738273217382a1a651a62132a061a5a2732173a651a62132a061a5a651a62161a5a2732173a0515041a62132a0a94061a5a62161a5a2732173a3414031a62132a084a743a761a5a62161a5a67587a375a3a2732173a6539143635254715371a051a3415041403132a043a775a3a27352735371a34132a043a775a3a2736372))).map Grid.toRows)
private def box27686_4_gram647_run0 : Option (Grid 12) := box27686_4_gram647_run0Rows.map Grid.ofRows
private theorem box27686_4_gram647_run0_eq : (box27686_4_gram643_right.bind (run row27686Orientation.signs 32 0x61a5a651a62161a5a651a62161a5a2738273217382a1a651a62132a061a5a2732173a651a62132a061a5a651a62161a5a2732173a0515041a62132a0a94061a5a62161a5a2732173a3414031a62132a084a743a761a5a62161a5a67587a375a3a2732173a6539143635254715371a051a3415041403132a043a775a3a27352735371a34132a043a775a3a2736372)) = box27686_4_gram647_run0 := by decide +kernel

private def box27686_4_gram647_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram647_run0.bind (run row27686Orientation.signs 32 0x61a5a651a62161a5a651a62161a5a2738273217382a1a651a62132a061a5a2732173a651a62132a061a5a651a62161a5a2732173a0515041a62132a0a94061a5a62161a5a2732173a3414031a621))).map Grid.toRows)
private def box27686_4_gram647_run32 : Option (Grid 12) := box27686_4_gram647_run32Rows.map Grid.ofRows
private theorem box27686_4_gram647_run32_eq : (box27686_4_gram647_run0.bind (run row27686Orientation.signs 32 0x61a5a651a62161a5a651a62161a5a2738273217382a1a651a62132a061a5a2732173a651a62132a061a5a651a62161a5a2732173a0515041a62132a0a94061a5a62161a5a2732173a3414031a621)) = box27686_4_gram647_run32 := by decide +kernel

private def box27686_4_gram647_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram647_run32.bind (run row27686Orientation.signs 7 0x61a5a651a62161a5a651a62161a5))).map Grid.toRows)
private def box27686_4_gram647_run64 : Option (Grid 12) := box27686_4_gram647_run64Rows.map Grid.ofRows
private theorem box27686_4_gram647_run64_eq : (box27686_4_gram647_run32.bind (run row27686Orientation.signs 7 0x61a5a651a62161a5a651a62161a5)) = box27686_4_gram647_run64 := by decide +kernel

private theorem box27686_4_gram647_run : box27686_4_gram643_right.bind (run row27686Orientation.signs 71 0x61a5a651a62161a5a651a62161a5a2738273217382a1a651a62132a061a5a2732173a651a62132a061a5a651a62161a5a2732173a0515041a62132a0a94061a5a62161a5a2732173a3414031a62132a084a743a761a5a62161a5a67587a375a3a2732173a6539143635254715371a051a3415041403132a043a775a3a27352735371a34132a043a775a3a2736372) = box27686_4_gram647_run64 :=
  run_from_eq row27686Orientation.signs 32 39 0x61a5a651a62161a5a651a62161a5a2738273217382a1a651a62132a061a5a2732173a651a62132a061a5a651a62161a5a2732173a0515041a62132a0a94061a5a62161a5a2732173a3414031a62132a084a743a761a5a62161a5a67587a375a3a2732173a6539143635254715371a051a3415041403132a043a775a3a27352735371a34132a043a775a3a2736372 box27686_4_gram647_run0_eq (run_from_eq row27686Orientation.signs 32 7 0x61a5a651a62161a5a651a62161a5a2738273217382a1a651a62132a061a5a2732173a651a62132a061a5a651a62161a5a2732173a0515041a62132a0a94061a5a62161a5a2732173a3414031a621 box27686_4_gram647_run32_eq (box27686_4_gram647_run64_eq))

private def box27686_4_gram647_leftRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram647_run64 0 0 1 7 (-74802887105749) false).map Grid.toRows)
private def box27686_4_gram647_left : Option (Grid 12) := box27686_4_gram647_leftRows.map Grid.ofRows
private theorem box27686_4_gram647_left_eq : splitChild? row27686Orientation.signs box27686_4_gram647_run64 0 0 1 7 (-74802887105749) false = box27686_4_gram647_left := by decide +kernel

private def box27686_4_gram647_rightRows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% ((splitChild? row27686Orientation.signs box27686_4_gram647_run64 0 0 1 7 (-74802887105749) true).map Grid.toRows)
private def box27686_4_gram647_right : Option (Grid 12) := box27686_4_gram647_rightRows.map Grid.ofRows
private theorem box27686_4_gram647_right_eq : splitChild? row27686Orientation.signs box27686_4_gram647_run64 0 0 1 7 (-74802887105749) true = box27686_4_gram647_right := by decide +kernel

private def box27686_4_gram648_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram647_left.bind (run row27686Orientation.signs 32 0x76a3a6937693a953637297629562769196719571762192a032a0a9409740914096b861a592a390a39873a27352732173914376a2a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031a621))).map Grid.toRows)
private def box27686_4_gram648_run0 : Option (Grid 12) := box27686_4_gram648_run0Rows.map Grid.ofRows
private theorem box27686_4_gram648_run0_eq : (box27686_4_gram647_left.bind (run row27686Orientation.signs 32 0x76a3a6937693a953637297629562769196719571762192a032a0a9409740914096b861a592a390a39873a27352732173914376a2a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031a621)) = box27686_4_gram648_run0 := by decide +kernel

private def box27686_4_gram648_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram648_run0.bind (run row27686Orientation.signs 20 0x76a3a6937693a953637297629562769196719571762192a032a0a9409740914096b861a592a390a3))).map Grid.toRows)
private def box27686_4_gram648_run32 : Option (Grid 12) := box27686_4_gram648_run32Rows.map Grid.ofRows
private theorem box27686_4_gram648_run32_eq : (box27686_4_gram648_run0.bind (run row27686Orientation.signs 20 0x76a3a6937693a953637297629562769196719571762192a032a0a9409740914096b861a592a390a3)) = box27686_4_gram648_run32 := by decide +kernel

private theorem box27686_4_gram648_run : box27686_4_gram647_left.bind (run row27686Orientation.signs 52 0x76a3a6937693a953637297629562769196719571762192a032a0a9409740914096b861a592a390a39873a27352732173914376a2a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031a621) = box27686_4_gram648_run32 :=
  run_from_eq row27686Orientation.signs 32 20 0x76a3a6937693a953637297629562769196719571762192a032a0a9409740914096b861a592a390a39873a27352732173914376a2a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031a621 box27686_4_gram648_run0_eq (box27686_4_gram648_run32_eq)

def box27686_4_gram648 : Tree 12 := .close 52 0x76a3a6937693a953637297629562769196719571762192a032a0a9409740914096b861a592a390a39873a27352732173914376a2a651a051a34150314031a621862132a0a9409840974043a761a52173a0738073a072a4718471637153714371a65197317031a621
private theorem box27686_4_gram648_checked : box27686_4_gram648.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram647_left = true :=
  Tree.checkToFrom_close_eq box27686_4_gram648_run (by decide +kernel)

private def box27686_4_gram649_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram647_right.bind (run row27686Orientation.signs 32 0x76a5a69576959675a965976595749754a693a9539753956263529671957154719731762192a032a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a35273914376a2a072a4716371537143717031))).map Grid.toRows)
private def box27686_4_gram649_run0 : Option (Grid 12) := box27686_4_gram649_run0Rows.map Grid.ofRows
private theorem box27686_4_gram649_run0_eq : (box27686_4_gram647_right.bind (run row27686Orientation.signs 32 0x76a5a69576959675a965976595749754a693a9539753956263529671957154719731762192a032a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a35273914376a2a072a4716371537143717031)) = box27686_4_gram649_run0 := by decide +kernel

private def box27686_4_gram649_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram649_run0.bind (run row27686Orientation.signs 24 0x76a5a69576959675a965976595749754a693a9539753956263529671957154719731762192a032a0a9409740914061a5))).map Grid.toRows)
private def box27686_4_gram649_run32 : Option (Grid 12) := box27686_4_gram649_run32Rows.map Grid.ofRows
private theorem box27686_4_gram649_run32_eq : (box27686_4_gram649_run0.bind (run row27686Orientation.signs 24 0x76a5a69576959675a965976595749754a693a9539753956263529671957154719731762192a032a0a9409740914061a5)) = box27686_4_gram649_run32 := by decide +kernel

private theorem box27686_4_gram649_run : box27686_4_gram647_right.bind (run row27686Orientation.signs 56 0x76a5a69576959675a965976595749754a693a9539753956263529671957154719731762192a032a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a35273914376a2a072a4716371537143717031) = box27686_4_gram649_run32 :=
  run_from_eq row27686Orientation.signs 32 24 0x76a5a69576959675a965976595749754a693a9539753956263529671957154719731762192a032a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a35273914376a2a072a4716371537143717031 box27686_4_gram649_run0_eq (box27686_4_gram649_run32_eq)

def box27686_4_gram649 : Tree 12 := .close 56 0x76a5a69576959675a965976595749754a693a9539753956263529671957154719731762192a032a0a9409740914061a5a67575a392a390a3a693a273527321739143635296715371a0519741a34197315031403132a0a94043a775a390a35273914376a2a072a4716371537143717031
private theorem box27686_4_gram649_checked : box27686_4_gram649.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram647_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram649_run (by decide +kernel)

def box27686_4_gram647 : Tree 12 := .split 71 0x61a5a651a62161a5a651a62161a5a2738273217382a1a651a62132a061a5a2732173a651a62132a061a5a651a62161a5a2732173a0515041a62132a0a94061a5a62161a5a2732173a3414031a62132a084a743a761a5a62161a5a67587a375a3a2732173a6539143635254715371a051a3415041403132a043a775a3a27352735371a34132a043a775a3a2736372 1 7 (-74802887105749) box27686_4_gram648 box27686_4_gram649
private theorem box27686_4_gram647_checked : box27686_4_gram647.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram643_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram647_run box27686_4_gram647_left_eq box27686_4_gram647_right_eq box27686_4_gram648_checked box27686_4_gram649_checked

def box27686_4_gram643 : Tree 12 := .split 9 0x32a0a273a341a03132a087a1a471a051a341 3 7 (23158956529644) box27686_4_gram644 box27686_4_gram647
private theorem box27686_4_gram643_checked : box27686_4_gram643.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram642_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram643_run box27686_4_gram643_left_eq box27686_4_gram643_right_eq box27686_4_gram644_checked box27686_4_gram647_checked

private def box27686_4_gram650_run0Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram642_right.bind (run row27686Orientation.signs 32 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a742a721a761a5b485a675b375b79497a375a352a381a371a321a390a380a3b193b7838573a27382735273a173a943914370a260a26372a072605287a185a173a1a4718471547153714371a341a0317031403132a0a940b3a8b1a884a743a781a787a375a352a371a3a2735273a173a07387a173a153a1a471a341a431a03132a0))).map Grid.toRows)
private def box27686_4_gram650_run0 : Option (Grid 12) := box27686_4_gram650_run0Rows.map Grid.ofRows
private theorem box27686_4_gram650_run0_eq : (box27686_4_gram642_right.bind (run row27686Orientation.signs 32 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a742a721a761a5b485a675b375b79497a375a352a381a371a321a390a380a3b193b7838573a27382735273a173a943914370a260a26372a072605287a185a173a1a4718471547153714371a341a0317031403132a0a940b3a8b1a884a743a781a787a375a352a371a3a2735273a173a07387a173a153a1a471a341a431a03132a0)) = box27686_4_gram650_run0 := by decide +kernel

private def box27686_4_gram650_run32Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram650_run0.bind (run row27686Orientation.signs 32 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a742a721a761a5b485a675b375b79497a375a352a381a371a321a390a380a3b193b7838573a27382735273a173a943914370a260a26372a072605287a185a173a1))).map Grid.toRows)
private def box27686_4_gram650_run32 : Option (Grid 12) := box27686_4_gram650_run32Rows.map Grid.ofRows
private theorem box27686_4_gram650_run32_eq : (box27686_4_gram650_run0.bind (run row27686Orientation.signs 32 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a742a721a761a5b485a675b375b79497a375a352a381a371a321a390a380a3b193b7838573a27382735273a173a943914370a260a26372a072605287a185a173a1)) = box27686_4_gram650_run32 := by decide +kernel

private def box27686_4_gram650_run64Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram650_run32.bind (run row27686Orientation.signs 32 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a7))).map Grid.toRows)
private def box27686_4_gram650_run64 : Option (Grid 12) := box27686_4_gram650_run64Rows.map Grid.ofRows
private theorem box27686_4_gram650_run64_eq : (box27686_4_gram650_run32.bind (run row27686Orientation.signs 32 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a7)) = box27686_4_gram650_run64 := by decide +kernel

private def box27686_4_gram650_run96Rows : Option (Array (Array ScaledIntervals.Bounds)) :=
  eval% (((box27686_4_gram650_run64.bind (run row27686Orientation.signs 7 0x406560b4b094b08464a390a3a693))).map Grid.toRows)
private def box27686_4_gram650_run96 : Option (Grid 12) := box27686_4_gram650_run96Rows.map Grid.ofRows
private theorem box27686_4_gram650_run96_eq : (box27686_4_gram650_run64.bind (run row27686Orientation.signs 7 0x406560b4b094b08464a390a3a693)) = box27686_4_gram650_run96 := by decide +kernel

private theorem box27686_4_gram650_run : box27686_4_gram642_right.bind (run row27686Orientation.signs 103 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a742a721a761a5b485a675b375b79497a375a352a381a371a321a390a380a3b193b7838573a27382735273a173a943914370a260a26372a072605287a185a173a1a4718471547153714371a341a0317031403132a0a940b3a8b1a884a743a781a787a375a352a371a3a2735273a173a07387a173a153a1a471a341a431a03132a0) = box27686_4_gram650_run96 :=
  run_from_eq row27686Orientation.signs 32 71 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a742a721a761a5b485a675b375b79497a375a352a381a371a321a390a380a3b193b7838573a27382735273a173a943914370a260a26372a072605287a185a173a1a4718471547153714371a341a0317031403132a0a940b3a8b1a884a743a781a787a375a352a371a3a2735273a173a07387a173a153a1a471a341a431a03132a0 box27686_4_gram650_run0_eq (run_from_eq row27686Orientation.signs 32 39 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a742a721a761a5b485a675b375b79497a375a352a381a371a321a390a380a3b193b7838573a27382735273a173a943914370a260a26372a072605287a185a173a1 box27686_4_gram650_run32_eq (run_from_eq row27686Orientation.signs 32 7 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a7 box27686_4_gram650_run64_eq (box27686_4_gram650_run96_eq)))

def box27686_4_gram650 : Tree 12 := .close 103 0x406560b4b094b08464a390a3a693b4936493b0839673975360a2a6927692649264729562b0626352605273a1b2815471637153716051a341a431a031503196a092a042a032a0a9409740821043a742a721a761a5b485a675b375b79497a375a352a381a371a321a390a380a3b193b7838573a27382735273a173a943914370a260a26372a072605287a185a173a1a4718471547153714371a341a0317031403132a0a940b3a8b1a884a743a781a787a375a352a371a3a2735273a173a07387a173a153a1a471a341a431a03132a0
private theorem box27686_4_gram650_checked : box27686_4_gram650.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram642_right = true :=
  Tree.checkToFrom_close_eq box27686_4_gram650_run (by decide +kernel)

def box27686_4_gram642 : Tree 12 := .split 33 0xa27332a0a27332a0a27332a0a273a051504132a05471403143a775a3a273a341923043a7a4719541a341a931a031327043a7a1739143a072a4715471a37143717031 1 10 (177028119177251) box27686_4_gram643 box27686_4_gram650
private theorem box27686_4_gram642_checked : box27686_4_gram642.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram632_right = true :=
  Tree.checkToFrom_split_eq box27686_4_gram642_run box27686_4_gram642_left_eq box27686_4_gram642_right_eq box27686_4_gram643_checked box27686_4_gram650_checked

def box27686_4_gram632 : Tree 12 := .split 0 0x0 1 7 (-86612758542121) box27686_4_gram633 box27686_4_gram642
theorem box27686_4_gram632_checked : box27686_4_gram632.checkToFrom row27686Orientation.signs (fun _ => false) box27686_4_gram631_left = true :=
  Tree.checkToFrom_split_eq box27686_4_gram632_run box27686_4_gram632_left_eq box27686_4_gram632_right_eq box27686_4_gram633_checked box27686_4_gram642_checked

end LinePackings.DirectSubgraphs.Order12StressFaces
